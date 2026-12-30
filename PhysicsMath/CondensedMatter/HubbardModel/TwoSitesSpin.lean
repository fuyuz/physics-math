module

public import PhysicsMath.CondensedMatter.HubbardModel.TwoSites

/-!
# Two sites: the spins of two electrons are antiparallel although no force acts on them

The ground state of two electrons on two sites is not degenerate and it is a singlet, although the
interaction does not depend on the spin. The other state of one electron of each spin with the
energy `0` belongs to a triplet, and the gap to it is close to `4τ² / U` for `U ≫ |τ|`.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main results
- `dimer_ground_unique`, `dimer_ground_singlet`
- `dimer_triplet`: the three states with the energy `0` have the spin `1`
- `dimerGap_bounds`: `4τ²/U - 16τ⁴/U³ ≤ -E₀ ≤ 4τ²/U`

## References
- J. Hubbard, Proc. R. Soc. Lond. A **276**, 238 (1963)
- P. W. Anderson, Phys. Rev. **115**, 2 (1959)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

/-- **The ground state is not degenerate.** -/
theorem dimer_ground_unique {τ : ℝ} (hτ : τ ≠ 0) (U : ℝ) {ψ : ModeSet 2 → ℂ}
    (hψ : IsSupported (fun S : ModeSet 2 => S.card = 2) ψ)
    (h : hubbard (dimerHopping τ) U *ᵥ ψ = (dimerEnergy τ U : ℂ) • ψ) :
    ∃ c : ℂ, ψ = c • dimerGround τ U := by
  have hE := (dimerEnergy_neg hτ U).1
  have hE' : (dimerEnergy τ U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hE.ne
  set c : ℂ := ψ (pairSet {0} {0}) / dimerGround τ U (pairSet {0} {0}) with hc
  have hg0 : dimerGround τ U (pairSet {0} {0}) ≠ 0 := by
    rw [dimerGround, ofPairs_pairSet, oneEach_apply]
    refine mul_ne_zero (fun h0 => ?_) (by simpa [dimerAmplitude] using hE.ne)
    have := exchangeSign_mul_self ({0} : Finset (Fin 2)) {0}
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  refine ⟨c, sub_eq_zero.1 ?_⟩
  -- the difference is an eigenvector without the amplitude at `(0, 0)`
  set φ := ψ - c • dimerGround τ U with hφ
  have hφs : IsSupported (fun S : ModeSet 2 => S.card = 2) φ := by
    refine hψ.sub (IsSupported.smul c ?_)
    exact dimer_isLeastEnergy_support τ U
  have hφH : hubbard (dimerHopping τ) U *ᵥ φ = (dimerEnergy τ U : ℂ) • φ := by
    rw [hφ, mulVec_sub, mulVec_smul, h, hubbard_mulVec_dimerGround, smul_sub, smul_comm]
  have hφ0 : φ (pairSet {0} {0}) = 0 := by
    rw [hφ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc, div_mul_cancel₀ _ hg0, sub_self]
  obtain ⟨M, a, b, hM⟩ := exists_eq_of_card_two hφs
  have h00 : M 0 0 = 0 := by
    have hne : (univ : Finset (Fin 2)) ≠ {0} ∧ (∅ : Finset (Fin 2)) ≠ {0} := by decide
    rw [hM, ofPairs_pairSet, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, oneEach_apply, single_apply_of_row_ne hne.1,
      single_apply_of_row_ne hne.2, smul_zero, smul_zero, add_zero, add_zero] at hφ0
    refine (mul_eq_zero.1 hφ0).resolve_left fun h0 => ?_
    have := exchangeSign_mul_self ({0} : Finset (Fin 2)) {0}
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hform := dimer_form τ U M a b
  rw [← hM] at hform
  obtain ⟨h1, h2⟩ := hform
  rw [quadForm_of_mulVec_eq hφH] at h1
  have h3 := dimer_inequality (dimerEnergy_quadratic τ U) hE (M 0 0) (M 0 1) (M 1 0) (M 1 1)
  rw [← h1] at h3
  -- so there is no weight on two electrons of the same spin
  have hsum : sqNorm φ = Complex.normSq (M 0 0) + Complex.normSq (M 0 1)
      + Complex.normSq (M 1 0) + Complex.normSq (M 1 1) :=
    le_antisymm ((mul_le_mul_left_of_neg hE).1 h3) h2
  have hH : hubbard (dimerHopping τ) U *ᵥ φ
      = hubbard (dimerHopping τ) U *ᵥ ofPairs (oneEach M) := by
    rw [hM]
    simp only [map_add, map_smul, mulVec_add, mulVec_smul, (hubbard_mulVec_same_spin τ U).1,
      (hubbard_mulVec_same_spin τ U).2, smul_zero, add_zero]
  rw [hH, hubbard_mulVec_dimer] at hφH
  have hent : ∀ i : Fin 2, φ (pairSet {i} {i}) = exchangeSign {i} {i} * M i i := by
    intro i
    have hne : (univ : Finset (Fin 2)) ≠ {i} ∧ (∅ : Finset (Fin 2)) ≠ {i} := by
      revert i
      decide
    rw [hM, ofPairs_pairSet, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, oneEach_apply, single_apply_of_row_ne hne.1,
      single_apply_of_row_ne hne.2, smul_zero, smul_zero, add_zero, add_zero]
  have hex : ∀ α β : Finset (Fin 2), exchangeSign α β ≠ 0 := fun α β h0 => by
    have := exchangeSign_mul_self α β
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hrow : ∀ i j : Fin 2, (dimerEnergy τ U : ℂ) * φ (pairSet {i} {j})
      = exchangeSign {i} {j}
        * (!![-(τ * (M 1 0 + M 0 1)) + U * M 0 0, -(τ * (M 1 1 + M 0 0));
          -(τ * (M 0 0 + M 1 1)), -(τ * (M 0 1 + M 1 0)) + U * M 1 1] : Matrix _ _ ℂ) i j := by
    intro i j
    have := congrFun hφH (pairSet {i} {j})
    rw [ofPairs_pairSet, oneEach_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hM' : ∀ i j : Fin 2, φ (pairSet {i} {j}) = exchangeSign {i} {j} * M i j := by
    intro i j
    have hne : (univ : Finset (Fin 2)) ≠ {i} ∧ (∅ : Finset (Fin 2)) ≠ {i} := by
      revert i
      decide
    rw [hM, ofPairs_pairSet, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, oneEach_apply, single_apply_of_row_ne hne.1,
      single_apply_of_row_ne hne.2, smul_zero, smul_zero, add_zero, add_zero]
  have hrow' : ∀ i j : Fin 2, (dimerEnergy τ U : ℂ) * M i j
      = (!![-(τ * (M 1 0 + M 0 1)) + U * M 0 0, -(τ * (M 1 1 + M 0 0));
          -(τ * (M 0 0 + M 1 1)), -(τ * (M 0 1 + M 1 0)) + U * M 1 1] : Matrix _ _ ℂ) i j := by
    intro i j
    have h4 := hrow i j
    rw [hM', mul_left_comm] at h4
    exact mul_left_cancel₀ (hex _ _) h4
  have h01 := hrow' 0 1
  have h10 := hrow' 1 0
  have h00' := hrow' 0 0
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    at h01 h10 h00'
  have hbc : M 1 0 = M 0 1 := by
    have : (dimerEnergy τ U : ℂ) * (M 1 0 - M 0 1) = 0 := by linear_combination h10 - h01
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hE')
  have hb : M 0 1 = 0 := by
    rw [h00, mul_zero, mul_zero, add_zero, hbc] at h00'
    have : (τ : ℂ) * M 0 1 = 0 := by linear_combination (2⁻¹ : ℂ) * h00'
    exact (mul_eq_zero.1 this).resolve_left (Complex.ofReal_ne_zero.2 hτ)
  have h11 : M 1 1 = 0 := by
    rw [h00, hb, mul_zero, add_zero] at h01
    have : (τ : ℂ) * M 1 1 = 0 := by linear_combination h01
    exact (mul_eq_zero.1 this).resolve_left (Complex.ofReal_ne_zero.2 hτ)
  have hn : sqNorm φ = 0 := by
    rw [hsum, h00, hb, hbc, hb, h11]
    simp
  by_contra hne
  exact (sqNorm_pos hne).ne' hn

/-- **The ground state is a singlet**: the spins of the two electrons are antiparallel. -/
theorem dimer_ground_singlet {τ : ℝ} (hτ : τ ≠ 0) (U : ℝ) :
    electronSpinSq 2 *ᵥ dimerGround τ U = 0 := by
  have hE := (dimerEnergy_neg hτ U).1
  refine mulVec_eq_zero_of_unique_of_overlap (p := fun S : ModeSet 2 => S.card = 2)
    (M := hubbard (dimerHopping τ) U) (E := dimerEnergy τ U) (φ := ofPairs (oneEach 1))
    isHermitian_electronSpinSq ?_ (commute_hubbard_electronSpinSq _ _)
    (dimer_isLeastEnergy_support τ U) (hubbard_mulVec_dimerGround τ U)
    (fun u hu h => dimer_ground_unique hτ U hu h) ?_ ?_
  · simpa only [← card_eq_card_spinSet] using
      preservesSupport_electronSpinSq (N := 2) fun a b => a + b = 2
  · rw [oneEach_one_eq_diagonal, electronSpinSq_mulVec_ofPairs_diagonal]
  · have h : star (ofPairs (oneEach 1)) ⬝ᵥ dimerGround τ U
        = -(2 * dimerEnergy τ U : ℂ) := by
      have h := star_oneEach_dotProduct 1 (dimerAmplitude τ U) 0 0
      simp only [zero_smul, add_zero] at h
      rw [dimerGround, h]
      simp [Fin.sum_univ_two, dimerAmplitude]
      ring
    rw [h, neg_ne_zero]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hE.ne)

/-- **The triplet**: three states with the energy `0` and the total spin `1`. -/
theorem dimer_triplet (τ U : ℝ) :
    ∀ ψ ∈ [ofPairs (Matrix.single univ ∅ 1), ofPairs (oneEach !![0, 1; -1, 0]),
      ofPairs (Matrix.single (∅ : Finset (Fin 2)) univ 1)],
      hubbard (dimerHopping τ) U *ᵥ ψ = 0 ∧ electronSpinSq 2 *ᵥ ψ = (2 : ℂ) • ψ := by
  have hsec : IsSupported (fun S : ModeSet 2 => (spinSet S 0).card = 2 ∧ (spinSet S 1).card = 0)
      (ofPairs (Matrix.single univ ∅ 1)) := by
    intro S hS
    rw [ofPairs_apply, single_apply_of_ne, mul_zero]
    rintro ⟨h1, h2⟩
    exact hS ⟨by rw [← h1]; rfl, by rw [← h2]; rfl⟩
  have hup : electronSpinSq 2 *ᵥ ofPairs (Matrix.single univ ∅ 1)
      = (2 : ℂ) • ofPairs (Matrix.single univ ∅ 1) := by
    rw [electronSpinSq_mulVec_polarized hsec]
    congr 1
    norm_num
  have hlow : ∀ ψ : ModeSet 2 → ℂ, electronSpinSq 2 *ᵥ ψ = (2 : ℂ) • ψ →
      electronSpinSq 2 *ᵥ (spinLower *ᵥ ψ) = (2 : ℂ) • (spinLower *ᵥ ψ) := by
    intro ψ h
    rw [mulVec_mulVec, commute_electronSpinSq_spinLower.eq, ← mulVec_mulVec, h, mulVec_smul]
  have hS : ∀ W : PairState 2, spinLower *ᵥ ofPairs W
      = ofPairs (∑ x, parity 2 * (annihilate x * W) * annihilate x) := by
    intro W
    rw [spinLower, spinBilinear_single, sum_mulVec, map_sum]
    exact sum_congr rfl fun x _ => by
      rw [← mulVec_mulVec, electron_zero_mulVec_ofPairs,
        conjTranspose_electron_one_mulVec_ofPairs]
  have hsets : ∀ α : Finset (Fin 2), α = ∅ ∨ α = {0} ∨ α = {1} ∨ α = univ := by decide
  have h1 : spinLower *ᵥ ofPairs (Matrix.single univ ∅ 1)
      = ofPairs (oneEach !![0, 1; -1, 0]) := by
    rw [hS]
    refine congrArg _ ?_
    ext α β
    have hrow : ∀ x : Fin 2, (parity 2 * (annihilate x * (Matrix.single univ ∅ 1 : PairState 2))
        * annihilate x : PairState 2) α β
        = (-1) ^ α.card * ((if x ∈ α then 0 else jwSign x α * if insert x α = univ then 1 else 0)
          * annihilate x ∅ β) := by
      intro x
      rw [Matrix.mul_assoc, parity, diagonal_mul, Matrix.mul_apply, sum_eq_single ∅]
      · rw [Matrix.mul_apply, sum_eq_single (insert x α)]
        · simp only [annihilate, of_apply, single_apply, and_true]
          by_cases hx : x ∈ α <;> simp [hx, eq_comm]
        · intro γ _ hγ
          simp [annihilate, hγ]
        · simp
      · intro γ _ hγ
        rw [Matrix.mul_apply, sum_eq_zero, zero_mul]
        intro δ _
        rw [single_apply_of_col_ne _ _ (Ne.symm hγ), mul_zero]
      · simp
    have hu : (univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [Matrix.sum_apply]
    simp only [hrow, Fin.sum_univ_two, oneEach, Matrix.add_apply,
      single_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      zero_smul, zero_add, add_zero, one_smul, neg_one_smul]
    rcases hsets α with rfl | rfl | rfl | rfl <;> rcases hsets β with rfl | rfl | rfl | rfl <;>
      simp [annihilate, jwSign, hu, filter_singleton, Finset.ext_iff,
        Fin.forall_fin_two]
  have h2 : spinLower *ᵥ ofPairs (oneEach !![0, 1; -1, 0])
      = (2 : ℂ) • ofPairs (Matrix.single (∅ : Finset (Fin 2)) univ 1) := by
    rw [hS, ← map_smul]
    refine congrArg _ ?_
    ext α β
    rw [Matrix.sum_apply, Fin.sum_univ_two]
    have hrow : ∀ x : Fin 2, (parity 2 * (annihilate x * (oneEach !![0, 1; -1, 0] : PairState 2))
        * annihilate x : PairState 2) α β
        = (-1) ^ α.card * ∑ γ, (if x ∈ α then 0
          else jwSign x α * oneEach !![0, 1; -1, 0] (insert x α) γ) * annihilate x γ β := by
      intro x
      rw [Matrix.mul_assoc, parity, diagonal_mul, Matrix.mul_apply]
      refine congrArg _ (sum_congr rfl fun γ _ => congrArg (· * _) ?_)
      rw [Matrix.mul_apply, sum_eq_single (insert x α)]
      · simp only [annihilate, of_apply]
        by_cases hx : x ∈ α <;> simp [hx]
      · intro δ _ hδ
        simp [annihilate, hδ]
      · simp
    have hu : (univ : Finset (Fin 2)) = {0, 1} := by decide
    have hfin : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    have hd : (∅ : Finset (Fin 2)) ∉ ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2)))
        ∧ ({0} : Finset (Fin 2)) ∉ ({{1}, {0, 1}} : Finset (Finset (Fin 2)))
        ∧ ({1} : Finset (Fin 2)) ∉ ({{0, 1}} : Finset (Finset (Fin 2))) := by decide
    rw [hrow, hrow, hfin]
    simp only [sum_insert hd.1, sum_insert hd.2.1, sum_insert hd.2.2, sum_singleton, oneEach,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, single_apply, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, zero_smul, zero_add, add_zero, one_smul,
      neg_smul, smul_eq_mul]
    rcases hsets α with rfl | rfl | rfl | rfl <;> rcases hsets β with rfl | rfl | rfl | rfl <;>
      simp [annihilate, jwSign, hu, filter_singleton, Finset.ext_iff,
        Fin.forall_fin_two, one_add_one_eq_two]
  have hH : ∀ ψ : ModeSet 2 → ℂ, hubbard (dimerHopping τ) U *ᵥ ψ = 0 →
      hubbard (dimerHopping τ) U *ᵥ (spinLower *ᵥ ψ) = 0 := by
    intro ψ h
    have hc : Commute (hubbard (dimerHopping τ) U) spinLower :=
      commute_hubbard_spinBilinear _ _ _
    rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, h, mulVec_zero]
  have h0 := (hubbard_mulVec_same_spin τ U).1
  have ha := hH _ h0
  have hb := hlow _ hup
  rw [h1] at ha hb
  have hc := hlow _ hb
  rw [h2, mulVec_smul, smul_comm] at hc
  intro ψ hψ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl
  · exact ⟨h0, hup⟩
  · exact ⟨ha, hb⟩
  · exact ⟨(hubbard_mulVec_same_spin τ U).2,
      smul_right_injective _ (two_ne_zero' ℂ) hc⟩

/-- **The gap between the singlet and the triplet** is `4τ²/U` to leading order. -/
theorem dimerGap_bounds (τ : ℝ) {U : ℝ} (hU : 0 < U) :
    4 * τ ^ 2 / U - 16 * τ ^ 4 / U ^ 3 ≤ -dimerEnergy τ U
      ∧ -dimerEnergy τ U ≤ 4 * τ ^ 2 / U := by
  have hq := dimerEnergy_quadratic τ U
  have h0 : 0 ≤ -dimerEnergy τ U := by
    have h : U ≤ √(U ^ 2 + 16 * τ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hU.le]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    unfold dimerEnergy
    linarith
  set g := -dimerEnergy τ U with hg
  have hg' : g * (g + U) = 4 * τ ^ 2 := by
    rw [hg]
    linear_combination hq
  have hup : g ≤ 4 * τ ^ 2 / U := by
    rw [le_div_iff₀ hU, ← hg', mul_add]
    exact le_add_of_nonneg_left (mul_self_nonneg g)
  refine ⟨?_, hup⟩
  have hsq : g ^ 2 ≤ (4 * τ ^ 2 / U) ^ 2 := pow_le_pow_left₀ h0 hup 2
  have e : 4 * τ ^ 2 / U - 16 * τ ^ 4 / U ^ 3 = (4 * τ ^ 2 - (4 * τ ^ 2 / U) ^ 2) / U := by
    field_simp
    ring
  rw [e, div_le_iff₀ hU]
  nlinarith

end PhysicsMath.CondensedMatter.HubbardModel
