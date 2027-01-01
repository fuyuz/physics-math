module

public import PhysicsMath.CondensedMatter.HubbardModel.Basic

/-!
# Yang's η pairs: exact eigenstates with off-diagonal long-range order

On a bipartite lattice the operator `η† = ∑_x ε_x c†_{x↑} c†_{x↓}` creates a pair of electrons on
one site, spread over the lattice with alternating signs, and `[H, η†] = U η†`. So the states
`(η†)^M |0⟩` are eigenstates of the Hubbard model with the energy `M U`, for every size of the
lattice. The correlation `⟨c†_{x↑} c†_{x↓} c_{y↓} c_{y↑}⟩` in these states does not decay with
the distance of `x` and `y`: they have off-diagonal long-range order, the property of a
superconductor. (They are not claimed to be ground states.)

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main definitions
- `pairCreate x`: `c†_{x↑} c†_{x↓}`
- `etaCreate ε`: Yang's `η†`
- `etaState ε M`: `(η†)^M |0⟩`

## Main results
- `hubbard_commutator_etaCreate`: `[H, η†] = U η†`
- `hubbard_mulVec_etaState`: `H (η†)^M |0⟩ = M U (η†)^M |0⟩`
- `etaState_eq_sum`, `etaState_ne_zero`
- `etaState_longRangeOrder`: `ε_x ε_y ⟨c†_{x↑} c†_{x↓} c_{y↓} c_{y↑}⟩ = M (N - M) / (N (N - 1))`

## References
- C. N. Yang, *η pairing and off-diagonal long-range order in a Hubbard model*, Phys. Rev. Lett.
  **63**, 2144 (1989)
-/

@[expose] public section

open Matrix Finset
open scoped Nat

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

variable {N : ℕ}

/-- The pair `c†_{x↑} c†_{x↓}` at one site. -/
def pairCreate (x : Fin N) : HubbardOp N := (electron (x, 0))ᴴ * (electron (x, 1))ᴴ

/-- **Yang's operator** `η† = ∑_x ε_x c†_{x↑} c†_{x↓}`. -/
def etaCreate (ε : Fin N → ℝ) : HubbardOp N := ∑ x, (ε x : ℂ) • pairCreate x

/-- The state `(η†)^M |0⟩` of `M` pairs. -/
def etaState (ε : Fin N → ℝ) (M : ℕ) : ModeSet N → ℂ := (etaCreate ε ^ M) *ᵥ occupationKet ∅

/-! ### The commutator -/

private theorem density_commutator_create (p q : Fin N × Fin 2) :
    density p * (electron q)ᴴ - (electron q)ᴴ * density p
      = if p = q then (electron p)ᴴ else 0 :=
  isAnticommuting_electron.bilinear_commutator_create p p q

private theorem density_commutator_pair (p : Fin N × Fin 2) (y : Fin N) :
    density p * pairCreate y - pairCreate y * density p
      = if p.1 = y then pairCreate y else 0 := by
  have h : density p * pairCreate y - pairCreate y * density p
      = (density p * (electron (y, 0))ᴴ - (electron (y, 0))ᴴ * density p) * (electron (y, 1))ᴴ
        + (electron (y, 0))ᴴ
          * (density p * (electron (y, 1))ᴴ - (electron (y, 1))ᴴ * density p) := by
    rw [pairCreate]
    noncomm_ring
  rw [h, density_commutator_create, density_commutator_create]
  obtain ⟨x, σ⟩ := p
  rcases eq_or_ne x y with rfl | hxy
  · fin_cases σ <;> simp [pairCreate]
  · simp [hxy, Prod.mk.injEq]

private theorem interaction_commutator_pair (y : Fin N) :
    interaction N * pairCreate y - pairCreate y * interaction N = pairCreate y := by
  have hterm : ∀ x : Fin N, density (x, 0) * density (x, 1) * pairCreate y
      - pairCreate y * (density (x, 0) * density (x, 1))
      = if x = y then pairCreate y else 0 := by
    intro x
    have h : density (x, 0) * density (x, 1) * pairCreate y
          - pairCreate y * (density (x, 0) * density (x, 1))
        = density (x, 0) * (density (x, 1) * pairCreate y - pairCreate y * density (x, 1))
          + (density (x, 0) * pairCreate y - pairCreate y * density (x, 0)) * density (x, 1) := by
      noncomm_ring
    rw [h, density_commutator_pair, density_commutator_pair]
    split_ifs with hxy
    swap
    · rw [mul_zero, zero_mul, add_zero]
    subst hxy
    have h1 : density (x, 0) * pairCreate x = pairCreate x := by
      have h2 : density (x, 0) * (electron (x, 0))ᴴ = (electron (x, 0))ᴴ := by
        have := density_commutator_create (x, 0) (x, 0)
        rw [ite_eq_left rfl, sub_eq_iff_eq_add] at this
        rw [this, density, ← mul_assoc, isAnticommuting_electron.create_mul_create_self, zero_mul,
          add_zero]
      rw [pairCreate, ← mul_assoc, h2]
    have h3 : pairCreate x * density (x, 1) = 0 := by
      rw [pairCreate, density, mul_assoc, ← mul_assoc (electron (x, 1))ᴴ,
        isAnticommuting_electron.create_mul_create_self, zero_mul, mul_zero]
    rw [h1, h3, add_zero]
  rw [interaction, sum_mul, mul_sum, ← sum_sub_distrib]
  simp only [hterm, sum_ite_eq', mem_univ, ite_true]

private theorem kinetic_commutator_create (t : Matrix (Fin N) (Fin N) ℝ) (x : Fin N) (σ : Fin 2) :
    kinetic t * (electron (x, σ))ᴴ - (electron (x, σ))ᴴ * kinetic t
      = -∑ i, (t i x : ℂ) • (electron (i, σ))ᴴ := by
  rw [kinetic, isAnticommuting_electron.dGamma_commutator_create, Fintype.sum_prod_type,
    ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single σ]
  · simp [hoppingMatrix, neg_smul]
  · intro τ _ hτ
    simp [hoppingMatrix, hτ]
  · simp

private theorem kinetic_commutator_eta {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    {ε : Fin N → ℝ} (hb : ∀ x y, t x y ≠ 0 → ε x + ε y = 0) :
    kinetic t * etaCreate ε - etaCreate ε * kinetic t = 0 := by
  set w : Fin N → Fin N → HubbardOp N := fun i x => (electron (i, 0))ᴴ * (electron (x, 1))ᴴ with hw
  have hpair : ∀ x, kinetic t * pairCreate x - pairCreate x * kinetic t
      = -∑ i, (t i x : ℂ) • w i x - ∑ i, (t i x : ℂ) • w x i := by
    intro x
    have h : kinetic t * pairCreate x - pairCreate x * kinetic t
        = (kinetic t * (electron (x, 0))ᴴ - (electron (x, 0))ᴴ * kinetic t) * (electron (x, 1))ᴴ
          + (electron (x, 0))ᴴ
            * (kinetic t * (electron (x, 1))ᴴ - (electron (x, 1))ᴴ * kinetic t) := by
      rw [pairCreate]
      noncomm_ring
    rw [h, kinetic_commutator_create, kinetic_commutator_create, neg_mul, mul_neg, sum_mul,
      mul_sum, ← sub_eq_add_neg]
    simp only [hw, smul_mul_assoc, mul_smul_comm]
  have hswap : ∑ x, ∑ i, ((ε x : ℂ) * t i x) • w x i = ∑ x, ∑ i, ((ε i : ℂ) * t i x) • w i x := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by rw [ht.apply i x]
  have h : kinetic t * etaCreate ε - etaCreate ε * kinetic t
      = -∑ x, ∑ i, ((ε x : ℂ) * t i x) • w i x - ∑ x, ∑ i, ((ε x : ℂ) * t i x) • w x i := by
    simp only [etaCreate, mul_sum, sum_mul, ← sum_sub_distrib, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, hpair, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [smul_sub, smul_neg, smul_sum, smul_smul, sum_sub_distrib, sum_neg_distrib]
  rw [h, hswap, sub_eq_add_neg, ← neg_add, ← sum_add_distrib, neg_eq_zero]
  refine sum_eq_zero fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  rw [← add_smul]
  have h0 : (ε x : ℂ) * t i x + ε i * t i x = 0 := by
    rcases eq_or_ne (t i x) 0 with h0 | h0
    · simp [h0]
    · rw [← add_mul, ← Complex.ofReal_add, add_comm, hb i x h0, Complex.ofReal_zero, zero_mul]
  rw [h0, zero_smul]

/-- **Yang's commutation relation** `[H, η†] = U η†`, on a lattice on whose bonds the sign `ε`
changes. -/
theorem hubbard_commutator_etaCreate {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    {ε : Fin N → ℝ} (hb : ∀ x y, t x y ≠ 0 → ε x + ε y = 0) (U : ℝ) :
    hubbard t U * etaCreate ε - etaCreate ε * hubbard t U = (U : ℂ) • etaCreate ε := by
  have hI : interaction N * etaCreate ε - etaCreate ε * interaction N = etaCreate ε := by
    simp only [etaCreate, mul_sum, sum_mul, ← sum_sub_distrib, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, interaction_commutator_pair]
  have h : hubbard t U * etaCreate ε - etaCreate ε * hubbard t U
      = (kinetic t * etaCreate ε - etaCreate ε * kinetic t)
        + (U : ℂ) • (interaction N * etaCreate ε - etaCreate ε * interaction N) := by
    rw [hubbard, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  rw [h, kinetic_commutator_eta ht hb, hI, zero_add]

/-! ### The states -/

private theorem electron_mulVec_vacuum (p : Fin N × Fin 2) :
    electron p *ᵥ occupationKet ∅ = 0 := by
  rw [electron_mulVec_ket, ite_eq_right (notMem_empty _)]

/-- The vacuum has no energy. -/
theorem hubbard_mulVec_vacuum (t : Matrix (Fin N) (Fin N) ℝ) (U : ℝ) :
    hubbard t U *ᵥ occupationKet ∅ = 0 := by
  have h1 : kinetic t *ᵥ occupationKet ∅ = 0 := by
    simp only [kinetic, dGamma, sum_mulVec, smul_mulVec, ← mulVec_mulVec, electron_mulVec_vacuum,
      mulVec_zero, smul_zero, sum_const_zero]
  have h2 : interaction N *ᵥ occupationKet ∅ = 0 := by
    simp only [interaction, density, sum_mulVec, ← mulVec_mulVec, electron_mulVec_vacuum,
      mulVec_zero, sum_const_zero]
  rw [hubbard, add_mulVec, smul_mulVec, h1, h2, smul_zero, add_zero]

/-- **The η pairs are exact eigenstates**: `H (η†)^M |0⟩ = M U (η†)^M |0⟩`. -/
theorem hubbard_mulVec_etaState {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm) {ε : Fin N → ℝ}
    (hb : ∀ x y, t x y ≠ 0 → ε x + ε y = 0) (U : ℝ) (M : ℕ) :
    hubbard t U *ᵥ etaState ε M = ((M * U : ℝ) : ℂ) • etaState ε M := by
  induction M with
  | zero =>
    rw [etaState, pow_zero, one_mulVec, hubbard_mulVec_vacuum, Nat.cast_zero, zero_mul,
      Complex.ofReal_zero, zero_smul]
  | succ M ih =>
    have h : etaState ε (M + 1) = etaCreate ε *ᵥ etaState ε M := by
      rw [etaState, etaState, pow_succ', mulVec_mulVec]
    have hc := sub_eq_iff_eq_add.1 (hubbard_commutator_etaCreate ht hb U)
    rw [h, mulVec_mulVec, hc, add_mulVec, smul_mulVec, ← mulVec_mulVec, ih, mulVec_smul,
      ← add_smul]
    congr 1
    push_cast
    ring

/-! ### Doubly occupied basis states -/

/-- Before the modes of an empty site there is an even number of electrons. -/
private theorem jwSign_pairedSet {x : Fin N} {A : Finset (Fin N)} (hx : x ∉ A) (σ : Fin 2) :
    jwSign (mode (x, σ)) (pairedSet A) = 1 := by
  have h : (pairedSet A).filter (· < mode (x, σ)) = pairedSet (A.filter (· < x)) := by
    ext j
    obtain ⟨⟨y, τ⟩, rfl⟩ : ∃ p : Fin N × Fin 2, mode p = j := finProdFinEquiv.surjective j
    rw [mem_filter, mode_mem_pairedSet, mode_mem_pairedSet, mem_filter]
    refine and_congr_right fun hy => ?_
    have hyx : y ≠ x := fun h => hx (h ▸ hy)
    rw [Fin.lt_def, Fin.lt_def, mode, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
    have h1 := τ.2
    have h2 := σ.2
    have h3 : (y : ℕ) ≠ x := Fin.val_ne_of_ne hyx
    dsimp only
    omega
  rw [jwSign, h, card_eq_card_spinSet, spinSet_pairedSet, spinSet_pairedSet]
  exact Even.neg_one_pow ⟨_, rfl⟩

theorem pairCreate_mulVec_pairedSet (x : Fin N) (A : Finset (Fin N)) :
    pairCreate x *ᵥ occupationKet (pairedSet A)
      = if x ∈ A then 0 else occupationKet (pairedSet (insert x A)) := by
  rw [pairCreate, ← mulVec_mulVec, conjTranspose_electron_mulVec_ket]
  simp only [mode_mem_pairedSet]
  split_ifs with hx
  · rw [mulVec_zero]
  have hne : mode (x, 0) ≠ mode (x, 1) := fun h =>
    zero_ne_one (Prod.mk.inj (finProdFinEquiv.injective h)).2
  have h0 : mode (x, 0) ∉ insert (mode (x, 1)) (pairedSet A) := by
    rw [mem_insert, mode_mem_pairedSet]
    exact not_or.2 ⟨hne, hx⟩
  have hsign : jwSign (mode (x, 0)) (insert (mode (x, 1)) (pairedSet A)) = 1 := by
    have hlt : ¬mode (x, 1) < mode (x, 0) := by
      rw [Fin.lt_def, mode, mode, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
      simp
    rw [jwSign, filter_insert, ite_eq_right hlt, ← jwSign, jwSign_pairedSet hx]
  have hset : insert (mode (x, 0)) (insert (mode (x, 1)) (pairedSet A))
      = pairedSet (insert x A) := by
    ext j
    obtain ⟨⟨y, τ⟩, rfl⟩ : ∃ p : Fin N × Fin 2, mode p = j := finProdFinEquiv.surjective j
    rw [mem_insert, mem_insert, mode_mem_pairedSet, mode_mem_pairedSet, mem_insert,
      finProdFinEquiv.injective.eq_iff, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
      Prod.mk.injEq]
    fin_cases τ <;> simp
  rw [mulVec_smul, conjTranspose_electron_mulVec_ket, ite_eq_right h0, jwSign_pairedSet hx,
    hsign, one_smul, one_smul, hset]

/-- Adding one site to the sets of `M` sites gives every set of `M + 1` sites `M + 1` times. -/
private theorem sum_powersetCard_insert {β : Type*} [AddCommMonoid β] (M : ℕ)
    (f : Fin N → Finset (Fin N) → β) :
    ∑ A ∈ univ.powersetCard M, ∑ x ∈ Aᶜ, f x (insert x A)
      = ∑ B ∈ univ.powersetCard (M + 1), ∑ x ∈ B, f x B := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨insert a.2 a.1, a.2⟩) (fun b _ => ⟨b.1.erase b.2, b.2⟩)
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨A, x⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl] at h ⊢
    exact ⟨by rw [card_insert_of_notMem h.2, h.1], mem_insert_self _ _⟩
  · rintro ⟨B, x⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl] at h ⊢
    exact ⟨by rw [card_erase_of_mem h.2, h.1, Nat.add_sub_cancel], notMem_erase _ _⟩
  · rintro ⟨A, x⟩ h
    simp only [mem_sigma, mem_compl] at h
    simp only [erase_insert h.2]
  · rintro ⟨B, x⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]

/-- **The η state is the uniform superposition of the placements of `M` pairs**, with the sign
`∏ ε_x`. -/
theorem etaState_eq_sum (ε : Fin N → ℝ) (M : ℕ) :
    etaState ε M = (M ! : ℂ) • ∑ A ∈ univ.powersetCard M,
      (∏ x ∈ A, (ε x : ℂ)) • occupationKet (pairedSet A) := by
  induction M with
  | zero =>
    have h : pairedSet (∅ : Finset (Fin N)) = ∅ := by simp [pairedSet]
    simp [etaState, h]
  | succ M ih =>
    have h : etaState ε (M + 1) = etaCreate ε *ᵥ etaState ε M := by
      rw [etaState, etaState, pow_succ', mulVec_mulVec]
    have hstep : ∀ A : Finset (Fin N),
        etaCreate ε *ᵥ ((∏ x ∈ A, (ε x : ℂ)) • occupationKet (pairedSet A))
          = ∑ x ∈ Aᶜ, (∏ y ∈ insert x A, (ε y : ℂ))
              • occupationKet (pairedSet (insert x A)) := by
      intro A
      rw [mulVec_smul, etaCreate, sum_mulVec, smul_sum,
        ← sum_subset (subset_univ Aᶜ) fun x _ hx => ?_]
      · refine sum_congr rfl fun x hx => ?_
        rw [mem_compl] at hx
        rw [smul_mulVec, pairCreate_mulVec_pairedSet, ite_eq_right hx, smul_smul,
          prod_insert hx, mul_comm]
      · rw [mem_compl, not_not] at hx
        rw [smul_mulVec, pairCreate_mulVec_pairedSet, ite_eq_left hx, smul_zero, smul_zero]
    rw [h, ih, mulVec_smul, mulVec_sum]
    simp only [hstep]
    rw [sum_powersetCard_insert M fun _ B => (∏ y ∈ B, (ε y : ℂ)) • occupationKet (pairedSet B)]
    have hcard : ∀ B ∈ univ.powersetCard (M + 1),
        ∑ _x ∈ B, (∏ y ∈ B, (ε y : ℂ)) • occupationKet (pairedSet B)
          = ((M + 1 : ℕ) : ℂ) • ((∏ y ∈ B, (ε y : ℂ)) • occupationKet (pairedSet B)) := by
      intro B hB
      rw [sum_const, (mem_powersetCard.1 hB).2, Nat.cast_smul_eq_nsmul]
    rw [sum_congr rfl hcard, ← smul_sum, smul_smul, ← Nat.cast_mul, Nat.factorial_succ, mul_comm]

/-! ### Off-diagonal long-range order -/

/-- The doubly occupied basis states are orthonormal. -/
private theorem star_sum_dotProduct_sum (s s' : Finset (Finset (Fin N)))
    (a b : Finset (Fin N) → ℂ) :
    star (∑ A ∈ s, a A • occupationKet (pairedSet A))
        ⬝ᵥ (∑ B ∈ s', b B • occupationKet (pairedSet B))
      = ∑ A ∈ s ∩ s', star (a A) * b A := by
  have h : ∀ A B : Finset (Fin N), star (occupationKet (pairedSet A))
      ⬝ᵥ occupationKet (pairedSet B) = if A = B then 1 else 0 := by
    intro A B
    rw [star_occupationKet_dotProduct, occupationKet, Pi.single_apply]
    exact if_congr pairedSet_injective.eq_iff rfl rfl
  simp only [star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, h, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq']
  rw [sum_ite_mem, inter_comm]
  exact sum_congr rfl fun A _ => mul_comm _ _

private theorem sqNorm_etaState (ε : Fin N → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1) (M : ℕ) :
    star (etaState ε M) ⬝ᵥ etaState ε M = (M ! : ℂ) ^ 2 * N.choose M := by
  have h : ∀ A : Finset (Fin N), star (∏ x ∈ A, (ε x : ℂ)) * ∏ x ∈ A, (ε x : ℂ) = 1 := by
    intro A
    rw [star_prod, ← prod_mul_distrib]
    refine prod_eq_one fun x _ => ?_
    rcases hε x with h | h <;> simp [h]
  rw [etaState_eq_sum, star_smul, smul_dotProduct, dotProduct_smul, star_sum_dotProduct_sum,
    inter_self]
  simp only [h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul, star_natCast]
  ring

/-- The η state does not vanish as long as the pairs fit on the lattice. -/
theorem etaState_ne_zero (ε : Fin N → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1) {M : ℕ} (hM : M ≤ N) :
    etaState ε M ≠ 0 := fun h => by
  have h1 := sqNorm_etaState ε hε M
  rw [h, dotProduct_zero] at h1
  exact mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.2 M.factorial_ne_zero))
    (Nat.cast_ne_zero.2 (Nat.choose_pos hM).ne') h1.symm

/-- Removing the pair at `x` from a state with a pair there. -/
private theorem pairCreate_conjTranspose_mulVec_pairedSet (x : Fin N) (A : Finset (Fin N)) :
    (pairCreate x)ᴴ *ᵥ occupationKet (pairedSet A)
      = if x ∈ A then occupationKet (pairedSet (A.erase x)) else 0 := by
  have hP : (pairCreate x)ᴴ = electron (x, 1) * electron (x, 0) := by
    rw [pairCreate, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  split_ifs with hx
  swap
  · rw [hP, ← mulVec_mulVec, electron_mulVec_ket]
    simp only [mode_mem_pairedSet]
    rw [ite_eq_right hx, mulVec_zero]
  have hne : ((x, 0) : Fin N × Fin 2) ≠ (x, 1) := fun h => zero_ne_one (Prod.mk.inj h).2
  have hPP : (pairCreate x)ᴴ * pairCreate x = (1 - density (x, 0)) * (1 - density (x, 1)) := by
    have h0 : electron (x, 0) * (electron (x, 0))ᴴ = 1 - density (x, 0) := by
      rw [isAnticommuting_electron.annihilate_mul_create, ite_eq_left rfl, density]
    have h1 : electron (x, 1) * (electron (x, 1))ᴴ = 1 - density (x, 1) := by
      rw [isAnticommuting_electron.annihilate_mul_create, ite_eq_left rfl, density]
    have hc : electron (x, 1) * density (x, 0) = density (x, 0) * electron (x, 1) := by
      have h := isAnticommuting_electron.bilinear_commutator_annihilate (x, 0) (x, 0) (x, 1)
      rw [ite_eq_right hne.symm, sub_eq_zero] at h
      exact h.symm
    rw [hP, pairCreate, mul_assoc, ← mul_assoc (electron (x, 0)), h0, sub_mul, one_mul, mul_sub,
      ← mul_assoc, hc, mul_assoc, h1, sub_mul, one_mul]
  have hA : occupationKet (pairedSet A)
      = pairCreate x *ᵥ occupationKet (pairedSet (A.erase x)) := by
    rw [pairCreate_mulVec_pairedSet, ite_eq_right (notMem_erase _ _), insert_erase hx]
  have h0 : ∀ σ, density (x, σ) *ᵥ occupationKet (pairedSet (A.erase x)) = 0 := by
    intro σ
    rw [density, ← mulVec_mulVec, electron_mulVec_ket]
    simp only [mode_mem_pairedSet]
    rw [ite_eq_right (notMem_erase _ _), mulVec_zero]
  have h1 : ∀ σ, (1 - density (x, σ)) *ᵥ occupationKet (pairedSet (A.erase x))
      = occupationKet (pairedSet (A.erase x)) := fun σ => by
    rw [sub_mulVec, one_mulVec, h0, sub_zero]
  rw [hA, mulVec_mulVec, hPP, ← mulVec_mulVec, h1, h1]

private theorem pairCreate_conjTranspose_mulVec_etaState (ε : Fin N → ℝ) (M : ℕ) (x : Fin N) :
    (pairCreate x)ᴴ *ᵥ etaState ε (M + 1)
      = ((M + 1) ! : ℂ) • ∑ B ∈ (univ.erase x).powersetCard M,
          ((ε x : ℂ) * ∏ y ∈ B, (ε y : ℂ)) • occupationKet (pairedSet B) := by
  rw [etaState_eq_sum, mulVec_smul, mulVec_sum]
  congr 1
  simp only [mulVec_smul, pairCreate_conjTranspose_mulVec_pairedSet, smul_ite, smul_zero]
  rw [← sum_filter]
  refine sum_bij' (fun A _ => A.erase x) (fun B _ => insert x B) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_filter, mem_powersetCard] at hA
    refine mem_powersetCard.2 ⟨erase_subset_erase _ hA.1.1, ?_⟩
    rw [card_erase_of_mem hA.2, hA.1.2, Nat.add_sub_cancel]
  · intro B hB
    rw [mem_powersetCard, subset_erase] at hB
    rw [mem_filter, mem_powersetCard]
    exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem hB.1.2, hB.2]⟩, mem_insert_self _ _⟩
  · intro A hA
    exact insert_erase (mem_filter.1 hA).2
  · intro B hB
    rw [mem_powersetCard, subset_erase] at hB
    exact erase_insert hB.1.2
  · intro A hA
    rw [mul_prod_erase _ (fun y => (ε y : ℂ)) (mem_filter.1 hA).2]

/-- **Off-diagonal long-range order**: in the η state with `M` pairs,
`ε_x ε_y ⟨c†_{x↑} c†_{x↓} c_{y↓} c_{y↑}⟩ = M (N - M) / (N (N - 1))` for all `x ≠ y`, whatever
their distance. -/
theorem etaState_longRangeOrder {ε : Fin N → ℝ} (hε : ∀ x, ε x = 1 ∨ ε x = -1) {M : ℕ}
    (hM : M ≤ N) {x y : Fin N} (hxy : x ≠ y) :
    (ε x * ε y : ℂ)
        * (star (etaState ε M) ⬝ᵥ ((pairCreate x * (pairCreate y)ᴴ) *ᵥ etaState ε M))
      = (M * (N - M) / (N * (N - 1)) : ℂ) * (star (etaState ε M) ⬝ᵥ etaState ε M) := by
  have hadj : ∀ v w : ModeSet N → ℂ,
      star v ⬝ᵥ (pairCreate x *ᵥ w) = star ((pairCreate x)ᴴ *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  rw [← mulVec_mulVec, hadj, sqNorm_etaState ε hε]
  rcases M with _ | M
  · have h : (pairCreate y)ᴴ *ᵥ etaState ε 0 = 0 := by
      have h0 : pairedSet (∅ : Finset (Fin N)) = ∅ := by simp [pairedSet]
      rw [etaState, pow_zero, one_mulVec, ← h0, pairCreate_conjTranspose_mulVec_pairedSet,
        ite_eq_right (notMem_empty _)]
    rw [h, dotProduct_zero, mul_zero, Nat.cast_zero, zero_mul, zero_div, zero_mul]
  have hN : 2 ≤ N := by
    have h1 := x.2
    have h2 := y.2
    have h3 : (x : ℕ) ≠ y := Fin.val_ne_of_ne hxy
    omega
  have hinter : (univ.erase x).powersetCard M ∩ (univ.erase y).powersetCard M
      = ((univ.erase x).erase y).powersetCard M := by
    ext B
    simp only [mem_inter, mem_powersetCard, subset_erase, subset_univ, true_and]
    tauto
  have hterm : ∀ B : Finset (Fin N), star ((ε x : ℂ) * ∏ z ∈ B, (ε z : ℂ))
      * ((ε y : ℂ) * ∏ z ∈ B, (ε z : ℂ)) = ε x * ε y := by
    intro B
    have h : (∏ z ∈ B, (ε z : ℂ)) * ∏ z ∈ B, (ε z : ℂ) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun z _ => ?_
      rcases hε z with h | h <;> simp [h]
    rw [star_mul', star_prod]
    simp only [Complex.star_def, Complex.conj_ofReal]
    linear_combination (ε x : ℂ) * ε y * h
  have hcard : (((univ.erase x).erase y).powersetCard M).card = (N - 2).choose M := by
    rw [card_powersetCard, card_erase_of_mem (mem_erase.2 ⟨hxy.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.sub_sub]
  rw [pairCreate_conjTranspose_mulVec_etaState, pairCreate_conjTranspose_mulVec_etaState,
    star_smul, smul_dotProduct, dotProduct_smul, star_sum_dotProduct_sum, hinter]
  simp only [hterm, sum_const, hcard, nsmul_eq_mul, smul_eq_mul, star_natCast]
  have hsq : ∀ z, (ε z : ℂ) * ε z = 1 := fun z => by
    rcases hε z with h | h <;> simp [h]
  -- the binomial coefficients
  have hbin : (N - 2).choose M * (N * (N - 1)) = N.choose (M + 1) * ((M + 1) * (N - (M + 1))) := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    have h1 := Nat.add_one_mul_choose_eq (n + 1) M
    have h2 := Nat.choose_mul_succ_eq n M
    have e1 : n + 2 - 2 = n := by omega
    have e2 : n + 2 - 1 = n + 1 := by omega
    have e3 : n + 2 - (M + 1) = n + 1 - M := by omega
    rw [e1, e2, e3]
    rw [show n + 1 + 1 = n + 2 from rfl] at h1
    linear_combination (n + 2) * h2 + (n + 1 - M) * h1
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN1 : (N : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (by omega : N ≠ 1)
  have hbinC : ((N - 2).choose M : ℂ) * (N * (N - 1))
      = N.choose (M + 1) * ((M + 1) * (N - (M + 1))) := by
    have h := congrArg (fun k : ℕ => (k : ℂ)) hbin
    simp only [Nat.cast_mul] at h
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hM] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  rw [Nat.cast_add_one M, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hN0 hN1)]
  have h4 : (ε x : ℂ) * ε y * (ε x * ε y) = 1 := by
    linear_combination (ε y : ℂ) * ε y * hsq x + hsq y
  linear_combination (((M + 1) ! : ℂ) ^ 2 * ((N - 2).choose M) * (N * (N - 1))) * h4
    + ((M + 1) ! : ℂ) ^ 2 * hbinC

end PhysicsMath.CondensedMatter.HubbardModel
