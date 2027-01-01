module

public import PhysicsMath.CondensedMatter.HubbardModel.MottInsulator

/-!
# One hole at infinite repulsion

For `U = ∞` no site is doubly occupied. With `N - 1` electrons on `N` sites a basis state is
given by the site `x` of the hole and the spins `σ` of the electrons; it is taken with the sign

`Φ_{x,σ} = c_{x σ'} (product of c†_{y σ_y} over all sites)`.

In this basis the Hamiltonian moves the hole, `Φ_{x,σ} → Φ_{y,σ'}` with the matrix element
`t_xy`: for `t_xy ≤ 0` all matrix elements are `-|t_xy|`.

## Physical assumptions
Those of `HubbardModel/Basic.lean`. The limit `U = ∞` is taken as the restriction to the states
without doubly occupied sites; that it approximates the model with large `U` is not proved.

## Main definitions
- `HoleConfig N`: the site of the hole and the spins (`σ x = 0` at the hole, as a placeholder)
- `HoleConfig.move v`: the electron of the site `v` moves into the hole
- `holeEmbedding N`: the isometry onto the states `Φ_{x,σ}`
- `holeHopping t`: the Hamiltonian of the hole

## Main results
- `eq_holeEmbedding_mulVec`: these states are all states of `N - 1` electrons without doubly
  occupied sites
- `conjTranspose_mul_hubbard_mul_holeEmbedding`: `J† H J = holeHopping t`, for every `U`

## References
- Y. Nagaoka, *Ferromagnetism in a narrow, almost half-filled s band*, Phys. Rev. **147**, 392
  (1966)
- H. Tasaki, *Extension of Nagaoka's theorem on the large-U Hubbard model*, Phys. Rev. B **40**,
  9192 (1989)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics
open PhysicsMath.QuantumMechanics.ManyBody

variable {N : ℕ}

/-- The site of the hole and the spins of the electrons; at the hole `σ x = 0`. -/
abbrev HoleConfig (N : ℕ) := {c : Fin N × (Fin N → Fin 2) // c.2 c.1 = 0}

/-- The electron of the site `v` moves into the hole. -/
def HoleConfig.move (v : Fin N) (c : HoleConfig N) : HoleConfig N :=
  ⟨(v, c.1.2 ∘ Equiv.swap c.1.1 v), by
    change c.1.2 (Equiv.swap c.1.1 v v) = 0
    rw [Equiv.swap_apply_right]
    exact c.2⟩

theorem HoleConfig.move_move (v : Fin N) (c : HoleConfig N) :
    (c.move v).move c.1.1 = c := by
  refine Subtype.ext (Prod.ext rfl (funext fun u => ?_))
  change c.1.2 (Equiv.swap c.1.1 v (Equiv.swap v c.1.1 u)) = c.1.2 u
  rw [Equiv.swap_comm v, Equiv.swap_apply_self]

/-- The basis state without the electron of the site `x`. -/
def holeState (c : HoleConfig N) : ModeSet N := (singleState c.1.2).erase (mode (c.1.1, 0))

theorem mode_mem_holeState (c : HoleConfig N) (u : Fin N) (α : Fin 2) :
    mode (u, α) ∈ holeState c ↔ u ≠ c.1.1 ∧ α = c.1.2 u := by
  rw [holeState, mem_erase, mode_mem_singleState, Ne, finProdFinEquiv.injective.eq_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 ⟨h, h2.trans (h ▸ c.2)⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.1, h2⟩

theorem card_holeState (c : HoleConfig N) : (holeState c).card + 1 = N := by
  have h : mode (c.1.1, 0) ∈ singleState c.1.2 :=
    (mode_mem_singleState (c.1.1, 0) _).2 c.2.symm
  rw [holeState, card_erase_add_one h, card_singleState]

theorem doubleCount_holeState (c : HoleConfig N) : doubleCount (holeState c) = 0 := by
  rw [doubleCount, card_eq_zero, eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_inter, mem_spinSet, mem_spinSet, mode_mem_holeState, mode_mem_holeState] at hu
  exact zero_ne_one (hu.1.2.trans hu.2.2.symm)

theorem holeState_injective : Function.Injective (holeState (N := N)) := by
  intro c c' h
  have hx : c.1.1 = c'.1.1 := by
    by_contra hx
    have h1 := (mode_mem_holeState c c'.1.1 (c.1.2 c'.1.1)).2 ⟨Ne.symm hx, rfl⟩
    rw [h, mode_mem_holeState] at h1
    exact h1.1 rfl
  refine Subtype.ext (Prod.ext hx (funext fun u => ?_))
  rcases eq_or_ne u c.1.1 with hu | hu
  · rw [hu, c.2, hx, c'.2]
  · have h1 := (mode_mem_holeState c u (c.1.2 u)).2 ⟨hu, rfl⟩
    rw [h, mode_mem_holeState] at h1
    exact h1.2

/-- Every basis state of `N - 1` electrons without doubly occupied sites has one hole. -/
theorem exists_holeState {S : ModeSet N} (hN : S.card + 1 = N) (h : doubleCount S = 0) :
    ∃ c, S = holeState c := by
  have hdis : Disjoint (spinSet S 0) (spinSet S 1) :=
    disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h)
  have hcard : (spinSet S 0 ∪ spinSet S 1)ᶜ.card = 1 := by
    rw [card_compl, card_union_of_disjoint hdis, ← card_eq_card_spinSet, Fintype.card_fin]
    omega
  obtain ⟨x, hx⟩ := card_eq_one.1 hcard
  have hx' : ∀ u, u ∈ spinSet S 0 ∨ u ∈ spinSet S 1 ↔ u ≠ x := fun u => by
    rw [← mem_union, ne_eq, ← mem_singleton, ← hx, mem_compl, not_not]
  have hx0 : x ∉ spinSet S 1 := fun h => (hx' x).1 (Or.inr h) rfl
  refine ⟨⟨(x, fun u => if u ∈ spinSet S 1 then 1 else 0), ite_eq_right hx0⟩, ?_⟩
  ext j
  obtain ⟨⟨u, α⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [mode_mem_holeState, ← mem_spinSet, ← hx']
  dsimp only
  fin_cases α
  · simp only [Fin.zero_eta]
    split_ifs with h1
    · simp [disjoint_right.1 hdis h1]
    · simp [h1]
  · simp only [Fin.mk_one]
    split_ifs with h1
    · simp [h1]
    · simp [h1]

/-- The isometry onto the states `Φ_{x,σ} = (-1)^x |holeState⟩`. -/
def holeEmbedding (N : ℕ) : Matrix (ModeSet N) (HoleConfig N) ℂ :=
  Matrix.of fun S c => if S = holeState c then (-1) ^ (c.1.1 : ℕ) else 0

theorem holeEmbedding_mulVec_single (c : HoleConfig N) :
    holeEmbedding N *ᵥ Pi.single c 1 = (-1 : ℂ) ^ (c.1.1 : ℕ) • occupationKet (holeState c) := by
  funext S
  rw [mulVec_single_one, col_apply, holeEmbedding, of_apply, Pi.smul_apply, occupationKet,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem holeEmbedding_mulVec_holeState (v : HoleConfig N → ℂ) (c : HoleConfig N) :
    (holeEmbedding N *ᵥ v) (holeState c) = (-1) ^ (c.1.1 : ℕ) * v c := by
  simp only [mulVec, dotProduct, holeEmbedding, of_apply, holeState_injective.eq_iff, ite_mul,
    zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem holeEmbedding_mulVec_of_notMem (v : HoleConfig N → ℂ) {S : ModeSet N}
    (h : ∀ c, S ≠ holeState c) : (holeEmbedding N *ᵥ v) S = 0 := by
  simp only [mulVec, dotProduct, holeEmbedding, of_apply]
  exact sum_eq_zero fun c _ => by rw [ite_eq_right (h c), zero_mul]

private theorem neg_one_pow_mul_self' (n : ℕ) : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- **`J` is an isometry.** -/
theorem conjTranspose_mul_holeEmbedding : (holeEmbedding N)ᴴ * holeEmbedding N = 1 := by
  ext c c'
  simp only [Matrix.mul_apply, conjTranspose_apply, holeEmbedding, of_apply]
  rw [sum_eq_single (holeState c)]
  · simp only [ite_true, holeState_injective.eq_iff, Matrix.one_apply]
    split_ifs with h
    · rw [← h, star_pow, star_neg, star_one, neg_one_pow_mul_self']
    · rw [mul_zero]
  · intro S _ hS
    rw [ite_eq_right hS, star_zero, zero_mul]
  · simp

theorem sqNorm_holeEmbedding_mulVec (v : HoleConfig N → ℂ) :
    sqNorm (holeEmbedding N *ᵥ v) = sqNorm v := by
  rw [sqNorm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_mul_holeEmbedding,
    one_mulVec, sqNorm]

/-- **The states `Φ_{x,σ}` span the states of `N - 1` electrons without doubly occupied
sites.** -/
theorem eq_holeEmbedding_mulVec {ψ : ModeSet N → ℂ}
    (h : IsSupported (fun S => S.card + 1 = N ∧ doubleCount S = 0) ψ) :
    ψ = holeEmbedding N *ᵥ ((holeEmbedding N)ᴴ *ᵥ ψ) := by
  have hc : ∀ c, ((holeEmbedding N)ᴴ *ᵥ ψ) c = (-1) ^ (c.1.1 : ℕ) * ψ (holeState c) := by
    intro c
    simp only [mulVec, dotProduct, conjTranspose_apply, holeEmbedding, of_apply,
      apply_ite star, star_pow, star_neg, star_one, star_zero, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true]
  funext S
  by_cases hS : S.card + 1 = N ∧ doubleCount S = 0
  · obtain ⟨c, rfl⟩ := exists_holeState hS.1 hS.2
    rw [holeEmbedding_mulVec_holeState, hc, ← mul_assoc, neg_one_pow_mul_self', one_mul]
  · rw [h S hS, holeEmbedding_mulVec_of_notMem]
    rintro c rfl
    exact hS ⟨card_holeState c, doubleCount_holeState c⟩

/-- The states `Φ_{x,σ}` have no interaction energy. -/
theorem interaction_mul_holeEmbedding : interaction N * holeEmbedding N = 0 := by
  refine ext_iff_mulVec.2 fun v => funext fun S => ?_
  rw [← mulVec_mulVec, interaction_eq_diagonal, mulVec_diagonal, zero_mulVec, Pi.zero_apply]
  by_cases h : ∃ c, S = holeState c
  · obtain ⟨c, rfl⟩ := h
    rw [doubleCount_holeState, Nat.cast_zero, zero_mul]
  · rw [holeEmbedding_mulVec_of_notMem v (not_exists.1 h), mul_zero]

/-! ### The moves of the hole -/

/-- The number of occupied modes before `(u, α)` if every site except `x` holds one electron. -/
private theorem jwSign_holeState (c : HoleConfig N) (u : Fin N) (α : Fin 2)
    (hu : u ≠ c.1.1) (hα : α = c.1.2 u) :
    jwSign (mode (u, α)) (holeState c)
      = (-1) ^ ((univ.filter (· < u)).erase c.1.1).card := by
  refine congrArg (fun n => (-1 : ℂ) ^ n) ?_
  have h : (holeState c).filter (· < mode (u, α))
      = ((univ.filter (· < u)).erase c.1.1).image fun y => mode (y, c.1.2 y) := by
    ext j
    obtain ⟨⟨y, β⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [mem_filter, mem_image]
    have hlt : y ≠ u → (mode (y, β) < mode (u, α) ↔ y < u) := by
      intro h
      rw [Fin.lt_def, Fin.lt_def, mode, mode, finProdFinEquiv_apply_val,
        finProdFinEquiv_apply_val]
      have h1 := α.2
      have h2 := β.2
      have h3 : (y : ℕ) ≠ u := Fin.val_ne_of_ne h
      dsimp only
      omega
    rw [mode_mem_holeState]
    constructor
    · rintro ⟨⟨hy, hβ⟩, hl⟩
      have hyu : y ≠ u := fun e => by
        subst e
        rw [hβ, ← hα] at hl
        exact lt_irrefl _ hl
      refine ⟨y, mem_erase.2 ⟨hy, mem_filter.2 ⟨mem_univ _, (hlt hyu).1 hl⟩⟩, ?_⟩
      rw [hβ]
    · rintro ⟨z, hz, h⟩
      obtain ⟨rfl, hβ⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
      rw [mem_erase, mem_filter] at hz
      exact ⟨⟨hz.1, hβ.symm⟩, (hlt (ne_of_lt hz.2.2)).2 hz.2.2⟩
  rw [h, card_image_of_injective]
  exact fun a b h => (Prod.mk.inj (finProdFinEquiv.injective h)).1

private theorem card_erase_filter_lt (u x : Fin N) :
    ((univ.filter (· < u)).erase x).card + (if x < u then 1 else 0) = u := by
  have h : (univ.filter (· < u) : Finset (Fin N)).card = u := by
    have : (univ.filter (· < u) : Finset (Fin N)) = Iio u := by
      ext y
      simp
    rw [this, Fin.card_Iio]
  split_ifs with hx
  · rw [card_erase_add_one (s := univ.filter (· < u)) (a := x) (by simpa using hx), h]
  · rw [erase_eq_of_notMem (by simpa using hx), add_zero, h]

/-- **The move of the hole**: `c†_{xα} c_{vα} Φ_{x,σ} = -Φ_{v,σ'}` with `α = σ v`. -/
theorem hop_mulVec_holeState (c : HoleConfig N) {v : Fin N} (hv : v ≠ c.1.1) :
    ((electron (c.1.1, c.1.2 v))ᴴ * electron (v, c.1.2 v))
        *ᵥ (holeEmbedding N *ᵥ Pi.single c 1)
      = -(holeEmbedding N *ᵥ Pi.single (c.move v) 1) := by
  set x := c.1.1 with hx
  set α := c.1.2 v with hα
  have h1 : mode (v, α) ∈ holeState c := (mode_mem_holeState c v α).2 ⟨hv, hα⟩
  have h2 : mode (x, α) ∉ (holeState c).erase (mode (v, α)) := by
    rw [mem_erase, mode_mem_holeState]
    exact fun h => h.2.1 rfl
  have hset : insert (mode (x, α)) ((holeState c).erase (mode (v, α)))
      = holeState (c.move v) := by
    ext j
    obtain ⟨⟨y, β⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [mem_insert, mem_erase, mode_mem_holeState, mode_mem_holeState,
      finProdFinEquiv.injective.eq_iff, Ne, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
      Prod.mk.injEq]
    change _ ↔ y ≠ v ∧ β = c.1.2 (Equiv.swap x v y)
    rcases eq_or_ne y x with rfl | hyx
    · rw [Equiv.swap_apply_left, ← hα]
      exact ⟨fun h => h.elim (fun h => ⟨Ne.symm hv, h.2⟩) fun h => absurd rfl h.2.1,
        fun h => Or.inl ⟨rfl, h.2⟩⟩
    rcases eq_or_ne y v with rfl | hyv
    · constructor
      · rintro (h | ⟨h, -, hβ⟩)
        · exact absurd h.1 hyx
        · exact absurd ⟨rfl, hβ⟩ h
      · exact fun h => absurd rfl h.1
    · rw [Equiv.swap_apply_of_ne_of_ne hyx hyv]
      simp only [hyx, hyv, false_and, false_or, not_false_iff, true_and, ne_eq, ← hx]
  -- the signs
  have hs1 : jwSign (mode (v, α)) (holeState c)
      = (-1) ^ ((univ.filter (· < v)).erase x).card := jwSign_holeState c v α hv hα
  have hs2 : jwSign (mode (x, α)) ((holeState c).erase (mode (v, α)))
      = (-1) ^ ((univ.filter (· < x)).erase v).card := by
    have h : jwSign (mode (x, α)) ((holeState c).erase (mode (v, α)))
        = jwSign (mode (x, α)) (holeState (c.move v)) := by
      rw [← hset, jwSign_insert_self]
    rw [h]
    refine jwSign_holeState (c.move v) x α (Ne.symm hv) ?_
    change α = c.1.2 (Equiv.swap x v x)
    rw [Equiv.swap_apply_left]
  have hsign : (-1 : ℂ) ^ (x : ℕ) * ((-1) ^ ((univ.filter (· < v)).erase x).card
      * (-1) ^ ((univ.filter (· < x)).erase v).card) = -(-1) ^ (v : ℕ) := by
    have e1 := card_erase_filter_lt v x
    have e2 := card_erase_filter_lt x v
    have e3 : (if x < v then 1 else 0) + (if v < x then 1 else 0) = 1 := by
      rcases lt_or_gt_of_ne hv with h | h
      · rw [ite_eq_right h.not_gt, ite_eq_left h]
      · rw [ite_eq_left h, ite_eq_right h.not_gt]
    have hsum : (x : ℕ) + ((univ.filter (· < v)).erase x).card
        + ((univ.filter (· < x)).erase v).card + 1 = (v : ℕ) + 2 * x := by omega
    have h := congrArg (fun n => (-1 : ℂ) ^ n) hsum
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_one] at h
    linear_combination -h
  rw [holeEmbedding_mulVec_single, holeEmbedding_mulVec_single, mulVec_smul,
    hop_mulVec_occupationKet, ite_eq_left ⟨h1, h2⟩, hs1, hs2, hset, smul_smul, hsign, neg_smul]
  rfl

/-- **The Hamiltonian of the hole**: `(h ψ)(x, σ) = ∑_v t_{xv} ψ(v, σ')`. -/
def holeHopping (t : Matrix (Fin N) (Fin N) ℝ) : Matrix (HoleConfig N) (HoleConfig N) ℝ :=
  Matrix.of fun c d => ∑ v, if d = c.move v then t c.1.1 v else 0

/-- The hole can move back: the sum over the moves from `c` to `d` is the sum over the moves from
`d` to `c`. -/
theorem sum_move {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm) (c d : HoleConfig N) :
    (∑ y, if d = c.move y then t c.1.1 y else 0) = ∑ y, if c = d.move y then t d.1.1 y else 0 := by
  have h : ∀ c d : HoleConfig N, (∑ y, if d = c.move y then t c.1.1 y else 0)
      = if d = c.move d.1.1 then t c.1.1 d.1.1 else 0 := by
    intro c d
    refine sum_eq_single _ (fun y _ hy => ite_eq_right fun h => hy ?_) (by simp)
    rw [h]
    rfl
  have hiff : d = c.move d.1.1 ↔ c = d.move c.1.1 := by
    constructor
    · intro e
      conv_rhs => rw [e]
      exact (c.move_move _).symm
    · intro e
      conv_rhs => rw [e]
      exact (d.move_move _).symm
  rw [h c d, h d c, ht.apply d.1.1 c.1.1]
  exact if_congr hiff rfl rfl

private theorem holeEmbedding_star_dotProduct (c : HoleConfig N) (ψ : ModeSet N → ℂ) :
    star (holeEmbedding N *ᵥ Pi.single c 1) ⬝ᵥ ψ = (-1) ^ (c.1.1 : ℕ) * ψ (holeState c) := by
  rw [holeEmbedding_mulVec_single, star_smul, smul_dotProduct, star_occupationKet_dotProduct,
    star_pow, star_neg, star_one, smul_eq_mul]

/-- **`J† H J` is the Hamiltonian of the hole**, for every `U`: all its matrix elements are
`t_xy`. -/
theorem conjTranspose_mul_hubbard_mul_holeEmbedding {t : Matrix (Fin N) (Fin N) ℝ}
    (ht : t.IsSymm) (h0 : ∀ x, t x x = 0) (U : ℝ) :
    (holeEmbedding N)ᴴ * (hubbard t U * holeEmbedding N) = (holeHopping t).map Complex.ofReal := by
  have hI : (holeEmbedding N)ᴴ * (hubbard t U * holeEmbedding N)
      = (holeEmbedding N)ᴴ * (kinetic t * holeEmbedding N) := by
    rw [hubbard, Matrix.add_mul, Matrix.smul_mul, interaction_mul_holeEmbedding, smul_zero,
      add_zero]
  rw [hI]
  ext d c
  have hentry : ((holeEmbedding N)ᴴ * (kinetic t * holeEmbedding N)) d c
      = star (holeEmbedding N *ᵥ Pi.single d 1)
          ⬝ᵥ (kinetic t *ᵥ (holeEmbedding N *ᵥ Pi.single c 1)) := by
    rw [mulVec_mulVec, mulVec_single_one, mulVec_single_one, Matrix.mul_apply, dotProduct]
    rfl
  -- only the hops into the hole lead back to a state with one hole
  have hterm : ∀ (x y : Fin N) (α : Fin 2),
      (t x y : ℂ) * (star (holeEmbedding N *ᵥ Pi.single d 1)
          ⬝ᵥ (((electron (x, α))ᴴ * electron (y, α)) *ᵥ (holeEmbedding N *ᵥ Pi.single c 1)))
        = if x = c.1.1 then (if α = c.1.2 y then
            (if d = c.move y then -(t x y : ℂ) else 0) else 0) else 0 := by
    intro x y α
    rcases eq_or_ne x y with rfl | hxy
    · rw [h0, Complex.ofReal_zero, zero_mul, neg_zero]
      simp only [ite_self]
    have hz : ∀ h : ¬(mode (y, α) ∈ holeState c
          ∧ mode (x, α) ∉ (holeState c).erase (mode (y, α))),
        ((electron (x, α))ᴴ * electron (y, α)) *ᵥ (holeEmbedding N *ᵥ Pi.single c 1) = 0 := by
      intro h
      rw [holeEmbedding_mulVec_single, mulVec_smul, hop_mulVec_occupationKet, ite_eq_right h,
        smul_zero]
    rcases eq_or_ne y c.1.1 with hy | hy
    · rw [hz fun h => ((mode_mem_holeState c y α).1 h.1).1 hy, dotProduct_zero, mul_zero,
        ite_eq_right fun h : x = c.1.1 => hxy (h.trans hy.symm)]
    by_cases hα : α = c.1.2 y
    swap
    · rw [hz fun h => hα ((mode_mem_holeState c y α).1 h.1).2, dotProduct_zero, mul_zero,
        ite_eq_right hα, ite_self]
    rcases eq_or_ne x c.1.1 with hx | hx
    · rw [ite_eq_left hx, ite_eq_left hα, hx, hα, hop_mulVec_holeState c hy, dotProduct_neg,
        holeEmbedding_mulVec_single (c.move y), dotProduct_smul, holeEmbedding_star_dotProduct]
      have h : occupationKet (holeState (c.move y)) (holeState d)
          = if d = c.move y then 1 else 0 := by
        rw [occupationKet, Pi.single_apply]
        exact if_congr holeState_injective.eq_iff rfl rfl
      rw [h]
      split_ifs with hd
      · rw [hd, mul_one, smul_eq_mul, neg_one_pow_mul_self', mul_neg, mul_one]
      · rw [mul_zero, smul_zero, neg_zero, mul_zero]
    -- a hop onto an occupied site
    rw [ite_eq_right hx]
    by_cases h : mode (y, α) ∈ holeState c ∧ mode (x, α) ∉ (holeState c).erase (mode (y, α))
    swap
    · rw [hz h, dotProduct_zero, mul_zero]
    rw [holeEmbedding_mulVec_single c, mulVec_smul, hop_mulVec_occupationKet, ite_eq_left h,
      dotProduct_smul, dotProduct_smul, holeEmbedding_star_dotProduct]
    have hne : holeState d ≠ insert (mode (x, α)) ((holeState c).erase (mode (y, α))) := by
      intro e
      have hmem : ∀ β, mode (x, β) ∈ holeState d → β = d.1.2 x := fun β hβ =>
        ((mode_mem_holeState d x β).1 hβ).2
      have h1 : mode (x, α) ∈ holeState d := e ▸ mem_insert_self _ _
      have h2 : mode (x, c.1.2 x) ∈ holeState d := by
        rw [e]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun h' => hxy ?_, ?_⟩)
        · exact (Prod.mk.inj (finProdFinEquiv.injective h')).1
        · exact (mode_mem_holeState c x _).2 ⟨hx, rfl⟩
      have hαx : α = c.1.2 x := (hmem _ h1).trans (hmem _ h2).symm
      refine h.2 (mem_erase.2 ⟨fun h' => hxy ?_, ?_⟩)
      · exact (Prod.mk.inj (finProdFinEquiv.injective h')).1
      · exact (mode_mem_holeState c x α).2 ⟨hx, hαx⟩
    rw [occupationKet, Pi.single_eq_of_ne hne, mul_zero, smul_zero, smul_zero, mul_zero]
  have hsum : ((holeEmbedding N)ᴴ * (kinetic t * holeEmbedding N)) d c
      = ((∑ y, if d = c.move y then t c.1.1 y else 0 : ℝ) : ℂ) := by
    rw [hentry, kinetic_eq_sum, neg_mulVec, dotProduct_neg]
    simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul, hterm]
    rw [sum_eq_single c.1.1]
    · simp only [ite_true, sum_ite_eq', mem_univ, Complex.ofReal_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      split_ifs
      · rw [neg_neg]
      · rw [neg_zero, Complex.ofReal_zero]
    · intro x _ hx
      simp [hx]
    · simp
  rw [hsum, map_apply, holeHopping, of_apply, sum_move ht]

end PhysicsMath.CondensedMatter.HubbardModel
