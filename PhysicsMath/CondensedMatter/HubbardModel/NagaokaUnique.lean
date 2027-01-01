module

public import PhysicsMath.CondensedMatter.HubbardModel.Nagaoka
public import PhysicsMath.Mathematics.PerronGroundState

/-!
# Uniqueness of the Nagaoka state up to its spin multiplet

The spins of the electrons are permuted when the hole moves. Call the hopping *connected* if the
hole can bring about every arrangement of the spins with the same number of spins down, at every
position of the hole. Then for `t_xy ≤ 0` the ground states of one hole at `U = ∞` are exactly the
`N` states of one spin multiplet `S = (N-1)/2`, one for every `S^z` (Tasaki). The condition holds
if there is hopping between any two different sites (the complete graph).

## Physical assumptions
Those of `HubbardModel/Basic.lean`, at `U = ∞` (see `HubbardModel/OneHole.lean`).

## Main definitions
- `HoleStep t`, `HoleConnected t`: the moves of the hole, and connectivity

## Main results
- `holeHopping_ground_iff`: the ground states are the combinations of the `N` states
  `spreadState φ k`, with the ground state `φ` of the one-particle problem
- `nagaoka_maximal_spin`: every ground state has `S² = S (S + 1)`, `S = (N-1)/2`
- `holeConnected_of_complete`

## Not covered
Which other lattices are connected (Tasaki's condition of loops of length three or four), and the
change of the sign of `t` on bipartite lattices.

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
open PhysicsMath.Mathematics.PerronFrobenius

variable {N : ℕ}

/-- One move of the hole along a bond with nonzero hopping. -/
def HoleStep (t : Matrix (Fin N) (Fin N) ℝ) (c d : HoleConfig N) : Prop :=
  ∃ v, t c.1.1 v ≠ 0 ∧ d = c.move v

/-- The hole can bring about every arrangement with the same number of spins down. -/
def HoleConnected (t : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ c d : HoleConfig N, (downSites c).card = (downSites d).card →
    Relation.ReflTransGen (HoleStep t) c d

theorem spreadState_linearIndependent {φ : Fin N → ℂ} (hφ : φ ≠ 0) :
    LinearIndependent ℂ fun k : Fin N => spreadState φ k := by
  refine Fintype.linearIndependent_iff.2 fun a h k => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hφ
  obtain ⟨c, rfl, hc⟩ := exists_holeConfig x k.2
  have h' := congrFun h c
  rw [Finset.sum_apply, sum_eq_single k] at h'
  · rw [Pi.smul_apply, spreadState, ite_eq_left hc, smul_eq_mul, Pi.zero_apply] at h'
    exact (mul_eq_zero.1 h').resolve_right hx
  · intro j _ hj
    rw [Pi.smul_apply, spreadState, ite_eq_right
      (fun h : (downSites c).card = (j : ℕ) => hj (Fin.ext (h.symm.trans hc))), smul_zero]
  · simp

/-! ### One sector of `S^z` -/

/-- In the sector of `k` spins down the ground state of the hole is unique, if the hole connects
all configurations. -/
private theorem sector_unique {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (h0 : ∀ x, t x x = 0) (ht0 : ∀ x y, t x y ≤ 0) (hc : HoleConnected t) {e : ℝ}
    (he : IsLeastEnergy (t.map Complex.ofReal) (fun _ => True) e) {φ : Fin N → ℂ} (hφ : φ ≠ 0)
    (hφe : t.map Complex.ofReal *ᵥ φ = (e : ℂ) • φ) {k : ℕ} (hk : k < N) {v : HoleConfig N → ℂ}
    (hv : (holeHopping t).map Complex.ofReal *ᵥ v = (e : ℂ) • v) :
    ∃ a : ℂ, ∀ c, (downSites c).card = k → v c = a * φ c.1.1 := by
  classical
  set ι := {c : HoleConfig N // (downSites c).card = k} with hι
  set M : Matrix ι ι ℝ := (holeHopping t).submatrix Subtype.val Subtype.val with hM
  have hne : Nonempty ι := by
    obtain ⟨c, -, h⟩ := exists_holeConfig (⟨k, hk⟩ : Fin N) hk
    exact ⟨⟨c, h⟩⟩
  -- the sector is invariant
  have hblock : ∀ w : HoleConfig N → ℂ, ∀ c : ι,
      (M.map Complex.ofReal *ᵥ fun d => w d.1) c
        = ((holeHopping t).map Complex.ofReal *ᵥ w) c.1 := by
    intro w c
    have hsum : (M.map Complex.ofReal *ᵥ fun d => w d.1) c
        = ∑ d : HoleConfig N with (downSites d).card = k,
          (holeHopping t c.1 d : ℂ) * w d := by
      rw [sum_subtype (p := fun d : HoleConfig N => (downSites d).card = k) _
        (fun d => by simp) fun d => (holeHopping t c.1 d : ℂ) * w d]
      rfl
    rw [hsum]
    refine sum_filter_of_ne fun d _ hd => ?_
    by_contra h
    refine hd (mul_eq_zero.2 (Or.inl (Complex.ofReal_eq_zero.2 ?_)))
    rw [holeHopping, of_apply]
    refine sum_eq_zero fun y _ => ite_eq_right fun e => h ?_
    rw [← c.2, e, card_downSites_move]
  have hMs : M.IsSymm := by
    refine IsSymm.submatrix (IsSymm.ext fun c d => ?_) _
    simp only [holeHopping, of_apply]
    exact (sum_move ht c d).symm
  have hentry : ∀ c d : HoleConfig N, holeHopping t c d ≤ 0 := fun c d => by
    rw [holeHopping, of_apply]
    refine sum_nonpos fun y _ => ?_
    split_ifs
    exacts [ht0 _ _, le_rfl]
  have hT : IsIrreducibleMetzler (-M) := by
    refine ⟨fun i j _ => neg_nonneg.2 (hentry _ _), fun i j => ?_⟩
    have key : ∀ d, Relation.ReflTransGen (HoleStep t) i.1 d →
        ∃ h : (downSites d).card = k,
          Relation.ReflTransGen (fun a b : ι => a ≠ b ∧ 0 < (-M) a b) i ⟨d, h⟩ := by
      intro d h
      induction h with
      | refl => exact ⟨i.2, .refl⟩
      | @tail b d _ hstep ih =>
        obtain ⟨hb, hr⟩ := ih
        obtain ⟨y, hy, rfl⟩ := hstep
        have hy' : y ≠ b.1.1 := fun h => hy (by rw [h, h0])
        refine ⟨(card_downSites_move b y).trans hb, hr.tail ⟨fun h => ?_, ?_⟩⟩
        · exact hy' (congrArg (fun c : ι => c.1.1.1) h).symm
        · have h : holeHopping t b (b.move y) = t b.1.1 y := by
            rw [holeHopping, of_apply, sum_eq_single y]
            · rw [ite_eq_left rfl]
            · exact fun z _ hz => ite_eq_right fun h => hz (congrArg (fun c => c.1.1) h).symm
            · simp
          rw [Matrix.neg_apply, hM, submatrix_apply, h, neg_pos]
          exact (ht0 _ _).lt_of_ne hy
    exact (key j.1 (hc _ _ (i.2.trans j.2.symm))).2
  obtain ⟨E, u, hu, hMu, hpsd, huniq⟩ := exists_pos_eigenvector_smallest hMs hT
  -- the smallest eigenvalue of the sector is `e`
  have hΨ : M.map Complex.ofReal *ᵥ (fun d : ι => spreadState φ k d.1)
      = (e : ℂ) • fun d : ι => spreadState φ k d.1 := by
    funext c
    rw [hblock, holeHopping_mulVec_spreadState hφe, Pi.smul_apply, Pi.smul_apply]
  have hΨ0 : (fun d : ι => spreadState φ k d.1) ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hφ
    obtain ⟨c, rfl, hck⟩ := exists_holeConfig x hk
    exact Function.ne_iff.2 ⟨⟨c, hck⟩, by rwa [spreadState, ite_eq_left hck]⟩
  have hEe : E = e := by
    refine le_antisymm ?_ ?_
    · have h := hpsd.re_dotProduct_nonneg fun d : ι => spreadState φ k d.1
      rw [sub_mulVec, hΨ, smul_mulVec, one_mulVec, ← sub_smul, dotProduct_smul,
        ← Complex.ofReal_sub, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul] at h
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h (sqNorm_pos hΨ0))
    · set w : HoleConfig N → ℂ := fun c => if h : (downSites c).card = k then (u ⟨c, h⟩ : ℂ) else 0
        with hw
      have hwu : (fun d : ι => w d.1) = fun d => (u d : ℂ) := by
        funext d
        rw [hw]
        exact dite_eq_left d.2
      have hw0 : w ≠ 0 := fun h => by
        obtain ⟨d⟩ := hne
        have h1 : (u d : ℂ) = 0 := by
          rw [← congrFun hwu d, h, Pi.zero_apply]
        exact (hu d).ne' (Complex.ofReal_eq_zero.1 h1)
      have hHw : (holeHopping t).map Complex.ofReal *ᵥ w = (E : ℂ) • w := by
        funext c
        by_cases h : (downSites c).card = k
        · have h1 := hblock w ⟨c, h⟩
          rw [hwu] at h1
          have h2 : (M.map Complex.ofReal *ᵥ fun d => (u d : ℂ)) ⟨c, h⟩ = (E : ℂ) * u ⟨c, h⟩ := by
            have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hMu ⟨c, h⟩)
            simpa [mulVec, dotProduct, Complex.ofReal_sum] using this
          rw [← h1, h2, Pi.smul_apply, smul_eq_mul, ← congrFun hwu ⟨c, h⟩]
        · rw [Pi.smul_apply, hw, holeHopping_mulVec]
          simp only [card_downSites_move, h, dite_false, mul_zero, sum_const_zero, smul_zero]
      exact (holeHopping_isLeastEnergy ht0 he).le_of_eigenvector (fun _ h => absurd trivial h)
        hw0 hHw
  obtain ⟨a, ha⟩ := huniq _ (hEe ▸ hΨ)
  obtain ⟨b, hb⟩ := huniq (fun d => v d.1) (by
    funext c
    rw [hblock, hv, hEe, Pi.smul_apply, Pi.smul_apply])
  have ha0 : a ≠ 0 := fun h => hΨ0 (by rw [ha, h, zero_smul])
  refine ⟨b / a, fun c hck => ?_⟩
  have h1 := congrFun ha ⟨c, hck⟩
  have h2 := congrFun hb ⟨c, hck⟩
  rw [spreadState, ite_eq_left hck, Pi.smul_apply, smul_eq_mul] at h1
  rw [Pi.smul_apply, smul_eq_mul] at h2
  rw [h2, h1, ← mul_assoc, div_mul_cancel₀ _ ha0]

/-- **The ground states of one hole** (Tasaki): if `t_xy ≤ 0` and the hole connects all
configurations, they are the combinations of the `N` states with a definite number of spins down
in which the hole has the ground state `φ` of a single particle. -/
theorem holeHopping_ground_iff {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (h0 : ∀ x, t x x = 0) (ht0 : ∀ x y, t x y ≤ 0) (hc : HoleConnected t) {e : ℝ}
    (he : IsLeastEnergy (t.map Complex.ofReal) (fun _ => True) e) {φ : Fin N → ℂ} (hφ : φ ≠ 0)
    (hφe : t.map Complex.ofReal *ᵥ φ = (e : ℂ) • φ) (v : HoleConfig N → ℂ) :
    (holeHopping t).map Complex.ofReal *ᵥ v = (e : ℂ) • v
      ↔ ∃ a : Fin N → ℂ, v = ∑ k, a k • spreadState φ k := by
  constructor
  · intro hv
    choose a ha using fun k : Fin N => sector_unique ht h0 ht0 hc he hφ hφe k.2 hv
    refine ⟨a, funext fun c => ?_⟩
    have hk : (downSites c).card < N := by
      have h : downSites c ⊆ univ.erase c.1.1 := fun x hx => by
        refine mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
        rw [mem_downSites, h, c.2] at hx
        exact zero_ne_one hx
      have h' := card_le_card h
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h'
      have := c.1.1.pos
      omega
    rw [Finset.sum_apply, sum_eq_single (⟨_, hk⟩ : Fin N)]
    · rw [Pi.smul_apply, spreadState, ite_eq_left rfl, smul_eq_mul]
      exact ha _ c rfl
    · intro j _ hj
      rw [Pi.smul_apply, spreadState, ite_eq_right (fun h => hj (Fin.ext h.symm)), smul_zero]
    · simp
  · rintro ⟨a, rfl⟩
    simp only [mulVec_sum, mulVec_smul, holeHopping_mulVec_spreadState hφe, smul_sum,
      smul_comm (a _) (e : ℂ)]

/-! ### The spin of the ground states -/

/-- The configuration with the spin at the site `x` replaced by `a`; the hole has no spin. -/
def HoleConfig.setSpin (x : Fin N) (a : Fin 2) (c : HoleConfig N) : HoleConfig N :=
  if h : x = c.1.1 then c else
    ⟨(c.1.1, Function.update c.1.2 x a), by
      change Function.update c.1.2 x a c.1.1 = 0
      rw [Function.update_of_ne (Ne.symm h)]
      exact c.2⟩

private theorem setSpin_val {c : HoleConfig N} {x : Fin N} (hx : x ≠ c.1.1) (a : Fin 2) :
    (c.setSpin x a).1 = (c.1.1, Function.update c.1.2 x a) := by
  rw [HoleConfig.setSpin, dite_eq_right hx]

/-- `c†_{x↓} c_{x↑}` flips the spin at `x`. -/
private theorem flip_mulVec_holeEmbedding (c : HoleConfig N) (x : Fin N) :
    ((electron (x, 1))ᴴ * electron (x, 0)) *ᵥ (holeEmbedding N *ᵥ Pi.single c 1)
      = if x ≠ c.1.1 ∧ c.1.2 x = 0 then holeEmbedding N *ᵥ Pi.single (c.setSpin x 1) 1
        else 0 := by
  rw [holeEmbedding_mulVec_single, mulVec_smul, hop_mulVec_occupationKet]
  by_cases h : x ≠ c.1.1 ∧ c.1.2 x = 0
  swap
  · rw [ite_eq_right h, ite_eq_right, smul_zero]
    rintro ⟨h1, -⟩
    rw [mode_mem_holeState] at h1
    exact h ⟨h1.1, h1.2.symm⟩
  obtain ⟨hx, h0⟩ := h
  have h1 : mode (x, 0) ∈ holeState c := (mode_mem_holeState c x 0).2 ⟨hx, h0.symm⟩
  have h2 : mode (x, 1) ∉ (holeState c).erase (mode (x, 0)) := by
    rw [mem_erase, mode_mem_holeState, h0]
    exact fun h => one_ne_zero h.2.2
  have hset : insert (mode (x, 1)) ((holeState c).erase (mode (x, 0)))
      = holeState (c.setSpin x 1) := by
    ext j
    obtain ⟨⟨y, β⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [mem_insert, mem_erase, mode_mem_holeState, mode_mem_holeState,
      finProdFinEquiv.injective.eq_iff, Ne, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
      Prod.mk.injEq, setSpin_val hx]
    dsimp only
    rcases eq_or_ne y x with rfl | hy
    · rw [Function.update_self, h0]
      constructor
      · rintro (h | ⟨h, -, hβ⟩)
        · exact ⟨hx, h.2⟩
        · exact absurd ⟨rfl, hβ⟩ h
      · exact fun h => Or.inl ⟨rfl, h.2⟩
    · rw [Function.update_of_ne hy]
      simp only [hy, false_and, false_or, not_false_iff, true_and]
  have hsign : jwSign (mode (x, 0)) (holeState c)
      * jwSign (mode (x, 1)) ((holeState c).erase (mode (x, 0))) = 1 := by
    have h : ((holeState c).erase (mode (x, 0))).filter (· < mode (x, 1))
        = (holeState c).filter (· < mode (x, 0)) := by
      have hval : (mode (x, 1) : ℕ) = mode (x, 0) + 1 := by
        rw [mode, mode, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
        dsimp only [Fin.val_zero, Fin.val_one]
        omega
      ext j
      rw [mem_filter, mem_filter, mem_erase, Ne, Fin.ext_iff, Fin.lt_def, Fin.lt_def, hval]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h2, by omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by omega, h1⟩, by omega⟩
    rw [jwSign, jwSign, h, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨hx, h0⟩, hsign, one_smul, hset,
    holeEmbedding_mulVec_single, setSpin_val hx]

private theorem sum_smul_single (w : HoleConfig N → ℂ) :
    holeEmbedding N *ᵥ w = ∑ c, w c • (holeEmbedding N *ᵥ Pi.single c 1) := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp only [mulVec_sum, mulVec_smul]

private theorem downSites_setSpin {c : HoleConfig N} {x : Fin N} (hx : x ≠ c.1.1) (a : Fin 2) :
    downSites (c.setSpin x a)
      = if a = 1 then insert x (downSites c) else (downSites c).erase x := by
  ext y
  rw [mem_downSites, setSpin_val hx]
  dsimp only
  rcases eq_or_ne y x with rfl | hy
  · rw [Function.update_self]
    split_ifs with h
    · simp [h]
    · simp [h]
  · rw [Function.update_of_ne hy]
    split_ifs <;> simp [mem_downSites, hy]

private theorem setSpin_setSpin {c : HoleConfig N} {x : Fin N} (hx : x ≠ c.1.1) (a : Fin 2) :
    (c.setSpin x a).setSpin x (c.1.2 x) = c := by
  have h : x ≠ (c.setSpin x a).1.1 := by rwa [setSpin_val hx]
  refine Subtype.ext ?_
  rw [setSpin_val h, setSpin_val hx]
  dsimp only
  rw [Function.update_idem, Function.update_eq_self]

/-- The lowering operator takes the state with `k` spins down to `k + 1` times the state with
`k + 1` spins down. -/
theorem spinLower_mulVec_spreadState (φ : Fin N → ℂ) (k : ℕ) :
    spinLower *ᵥ (holeEmbedding N *ᵥ spreadState φ k)
      = ((k + 1 : ℕ) : ℂ) • (holeEmbedding N *ᵥ spreadState φ (k + 1)) := by
  have hL : spinLower *ᵥ (holeEmbedding N *ᵥ spreadState φ k)
      = ∑ p ∈ univ.sigma fun c : HoleConfig N => univ.filter fun x => x ≠ c.1.1 ∧ c.1.2 x = 0,
        spreadState φ k p.1 • (holeEmbedding N *ᵥ Pi.single (p.1.setSpin p.2 1) 1) := by
    rw [sum_smul_single, mulVec_sum, sum_sigma]
    refine sum_congr rfl fun c _ => ?_
    rw [mulVec_smul, spinLower, spinBilinear_single, sum_mulVec]
    simp only [flip_mulVec_holeEmbedding]
    rw [← sum_filter, smul_sum]
  have hR : ((k + 1 : ℕ) : ℂ) • (holeEmbedding N *ᵥ spreadState φ (k + 1))
      = ∑ q ∈ univ.sigma fun d : HoleConfig N => downSites d,
        spreadState φ (k + 1) q.1 • (holeEmbedding N *ᵥ Pi.single q.1 1) := by
    rw [sum_smul_single, smul_sum, sum_sigma]
    refine sum_congr rfl fun d _ => ?_
    dsimp only
    rw [sum_const, ← Nat.cast_smul_eq_nsmul ℂ, spreadState]
    split_ifs with h
    · rw [h]
    · rw [zero_smul, smul_zero, smul_zero]
  have hup : ∀ (c : HoleConfig N) (x : Fin N), x ≠ c.1.1 → c.1.2 x = 0 → x ∉ downSites c :=
    fun c x _ h h' => zero_ne_one (h.symm.trans ((mem_downSites c x).1 h'))
  have hdown : ∀ (d : HoleConfig N) (x : Fin N), x ∈ downSites d → x ≠ d.1.1 := by
    intro d x h e
    rw [mem_downSites, e, d.2] at h
    exact zero_ne_one h
  rw [hL, hR]
  refine sum_nbij' (fun p => ⟨p.1.setSpin p.2 1, p.2⟩) (fun q => ⟨q.1.setSpin q.2 0, q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, x⟩ h
    obtain ⟨hx, h0⟩ : x ≠ c.1.1 ∧ c.1.2 x = 0 := by simpa using h
    refine mem_sigma.2 ⟨mem_univ _, ?_⟩
    change x ∈ downSites (c.setSpin x 1)
    rw [downSites_setSpin hx, ite_eq_left rfl]
    exact mem_insert_self _ _
  · rintro ⟨d, x⟩ h
    have h1 : x ∈ downSites d := (mem_sigma.1 h).2
    have hx := hdown d x h1
    refine mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    change x ≠ (d.setSpin x 0).1.1 ∧ (d.setSpin x 0).1.2 x = 0
    rw [setSpin_val hx]
    exact ⟨hx, Function.update_self _ _ _⟩
  · rintro ⟨c, x⟩ h
    obtain ⟨hx, h0⟩ : x ≠ c.1.1 ∧ c.1.2 x = 0 := by simpa using h
    have h' := setSpin_setSpin hx 1
    rw [h0] at h'
    exact Sigma.ext h' HEq.rfl
  · rintro ⟨d, x⟩ h
    have h1 : x ∈ downSites d := (mem_sigma.1 h).2
    have h' := setSpin_setSpin (hdown d x h1) 0
    rw [(mem_downSites d x).1 h1] at h'
    exact Sigma.ext h' HEq.rfl
  · rintro ⟨c, x⟩ h
    obtain ⟨hx, h0⟩ : x ≠ c.1.1 ∧ c.1.2 x = 0 := by simpa using h
    have hcard : (downSites (c.setSpin x 1)).card = (downSites c).card + 1 := by
      rw [downSites_setSpin hx, ite_eq_left rfl, card_insert_of_notMem (hup c x hx h0)]
    have hhole : (c.setSpin x 1).1.1 = c.1.1 := by rw [setSpin_val hx]
    simp only [spreadState, hcard, hhole, Nat.add_right_cancel_iff]

/-- Every state with a wave function of the hole that is independent of the spins has maximal
spin. -/
theorem electronSpinSq_mulVec_spreadState (φ : Fin N → ℂ) (k : ℕ) :
    electronSpinSq N *ᵥ (holeEmbedding N *ᵥ spreadState φ k)
      = ((((N - 1 : ℕ) : ℂ) / 2) * (((N - 1 : ℕ) : ℂ) / 2 + 1))
        • (holeEmbedding N *ᵥ spreadState φ k) := by
  induction k with
  | zero => exact electronSpinSq_mulVec_spreadState_zero φ
  | succ k ih =>
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
    refine smul_right_injective _ hk ?_
    dsimp only
    rw [← mulVec_smul, ← spinLower_mulVec_spreadState, mulVec_mulVec,
      commute_electronSpinSq_spinLower.eq, ← mulVec_mulVec, ih, mulVec_smul,
      spinLower_mulVec_spreadState, smul_comm]

/-- **All ground states of one hole have maximal spin** `S = (N-1)/2` (Tasaki), if `t_xy ≤ 0`
and the hole connects all configurations. With `holeHopping_ground_iff` they are the `N` states of
one multiplet. -/
theorem nagaoka_maximal_spin {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (h0 : ∀ x, t x x = 0) (ht0 : ∀ x y, t x y ≤ 0) (hc : HoleConnected t) {e : ℝ}
    (he : IsLeastEnergy (t.map Complex.ofReal) (fun _ => True) e) {v : HoleConfig N → ℂ}
    (hv : (holeHopping t).map Complex.ofReal *ᵥ v = (e : ℂ) • v) :
    electronSpinSq N *ᵥ (holeEmbedding N *ᵥ v)
      = ((((N - 1 : ℕ) : ℂ) / 2) * (((N - 1 : ℕ) : ℂ) / 2 + 1)) • (holeEmbedding N *ᵥ v) := by
  obtain ⟨φ, hφ, -, hφe⟩ := he.exists_eigenvector
  obtain ⟨a, rfl⟩ := (holeHopping_ground_iff ht h0 ht0 hc he hφ hφe v).1 hv
  simp only [mulVec_sum, mulVec_smul, electronSpinSq_mulVec_spreadState, smul_sum,
    smul_comm (a _)]

/-! ### The complete graph -/

/-- Three moves of the hole around a triangle exchange two spins. -/
private theorem move_three {c : HoleConfig N} {a b : Fin N} (hab : a ≠ b) (ha : a ≠ c.1.1)
    (hb : b ≠ c.1.1) :
    (((c.move a).move b).move c.1.1).1 = (c.1.1, c.1.2 ∘ Equiv.swap a b) := by
  refine Prod.ext rfl (funext fun u => ?_)
  change c.1.2 (Equiv.swap c.1.1 a (Equiv.swap a b (Equiv.swap b c.1.1 u)))
    = c.1.2 (Equiv.swap a b u)
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- **If there is hopping between any two different sites (the complete graph), the hole connects
all configurations.** -/
theorem holeConnected_of_complete {t : Matrix (Fin N) (Fin N) ℝ}
    (h : ∀ x y, x ≠ y → t x y ≠ 0) : HoleConnected t := by
  have hstep : ∀ (c : HoleConfig N) (v : Fin N), c.1.1 ≠ v → HoleStep t c (c.move v) :=
    fun c v hv => ⟨v, h _ _ hv, rfl⟩
  have same : ∀ (n : ℕ) (c d : HoleConfig N), (downSites c \ downSites d).card = n →
      c.1.1 = d.1.1 → (downSites c).card = (downSites d).card →
      Relation.ReflTransGen (HoleStep t) c d := by
    intro n
    induction n with
    | zero =>
      intro c d hn hx hk
      have hsub : downSites c ⊆ downSites d := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn)
      have he := eq_of_subset_of_card_le hsub hk.ge
      have hcd : c = d := by
        refine Subtype.ext (Prod.ext hx (funext fun u => ?_))
        have hu : c.1.2 u = 1 ↔ d.1.2 u = 1 := by
          rw [← mem_downSites, ← mem_downSites, he]
        exact (by decide : ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b) _ _ hu
      rw [hcd]
    | succ n ih =>
      intro c d hn hx hk
      obtain ⟨a, ha⟩ := card_pos.1 (by rw [hn]; exact n.succ_pos)
      have hn' : (downSites d \ downSites c).card = n + 1 := by
        rw [← card_sdiff_comm hk, hn]
      obtain ⟨b, hb⟩ := card_pos.1 (by rw [hn']; exact n.succ_pos)
      rw [mem_sdiff] at ha hb
      have hab : a ≠ b := fun e => hb.2 (e ▸ ha.1)
      have hax : a ≠ c.1.1 := fun e => by
        have := (mem_downSites c a).1 ha.1
        rw [e, c.2] at this
        exact zero_ne_one this
      have hbx : b ≠ c.1.1 := fun e => by
        have := (mem_downSites d b).1 hb.1
        rw [e, hx, d.2] at this
        exact zero_ne_one this
      set c' := ((c.move a).move b).move c.1.1 with hc'
      have h3 : Relation.ReflTransGen (HoleStep t) c c' :=
        ((Relation.ReflTransGen.single (hstep c a hax.symm)).tail (hstep _ b hab)).tail
          (hstep _ _ hbx)
      have hval := move_three hab hax hbx
      rw [← hc'] at hval
      have hdown : downSites c' = insert b ((downSites c).erase a) := by
        ext u
        rw [mem_insert, mem_erase, mem_downSites, mem_downSites, hval]
        dsimp only [Function.comp_apply]
        rcases eq_or_ne u a with rfl | hua
        · rw [Equiv.swap_apply_left, ← mem_downSites]
          simp [hb.2, hab]
        rcases eq_or_ne u b with rfl | hub
        · rw [Equiv.swap_apply_right, ← mem_downSites]
          simp [ha.1]
        rw [Equiv.swap_apply_of_ne_of_ne hua hub]
        simp [hua, hub]
      refine h3.trans (ih c' d ?_ ?_ ?_)
      · have he : downSites c' \ downSites d = (downSites c \ downSites d).erase a := by
          rw [hdown, insert_sdiff_of_mem _ hb.1, erase_sdiff_comm]
        rw [he, card_erase_of_mem (mem_sdiff.2 ha), hn, Nat.add_sub_cancel]
      · rw [(Prod.ext_iff.1 hval).1]
        exact hx
      · rw [hc', card_downSites_move, card_downSites_move, card_downSites_move, hk]
  intro c d hk
  rcases eq_or_ne c.1.1 d.1.1 with hx | hx
  · exact same _ c d rfl hx hk
  · exact (Relation.ReflTransGen.single (hstep c _ hx)).trans
      (same _ (c.move d.1.1) d rfl rfl ((card_downSites_move c _).trans hk))

end PhysicsMath.CondensedMatter.HubbardModel
