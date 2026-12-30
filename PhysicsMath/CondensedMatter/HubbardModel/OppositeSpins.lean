module

public import PhysicsMath.CondensedMatter.HubbardModel.Spin

/-!
# One electron of each spin

With one up and one down electron the state is a matrix `M_ij` of amplitudes, up electron at `i`
and down electron at `j`, and the Hamiltonian is `M ↦ -t M - M t + U diag M`.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main definitions
- `oneEach M`

## Main results
- `pairHamiltonian_oneEach`
- `spinlessKinetic_mulVec_single`: the hopping of a single electron

## References
- J. Hubbard, Proc. R. Soc. Lond. A **276**, 238 (1963)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

variable {N : ℕ}

/-! ### One electron of each spin -/

/-- The state with one up and one down electron and the amplitude `M_ij` for the up electron at
`i` and the down electron at `j`. -/
def oneEach (M : Matrix (Fin N) (Fin N) ℂ) : PairState N :=
  ∑ i, ∑ j, M i j • Matrix.single {i} {j} 1

private theorem annihilate_mulVec_single_singleton (y i : Fin N) :
    annihilate y *ᵥ Pi.single {i} 1 = if y = i then Pi.single ∅ 1 else 0 := by
  funext S
  rw [annihilate_mulVec]
  rcases eq_or_ne y i with rfl | h
  · rw [ite_eq_left rfl, Pi.single_apply]
    by_cases hS : y ∈ S
    · rw [ite_eq_left hS, Pi.single_eq_of_ne]
      rintro rfl
      exact notMem_empty _ hS
    rw [ite_eq_right hS, flipSite, ite_eq_right hS, Pi.single_apply]
    by_cases h0 : S = ∅
    · subst h0
      simp [jwSign, filter_empty]
    rw [ite_eq_right h0, ite_eq_right, mul_zero]
    intro h
    refine h0 (eq_empty_of_forall_notMem fun a ha => ?_)
    have : a ∈ ({y} : Finset (Fin N)) := h ▸ mem_insert_of_mem ha
    rw [mem_singleton] at this
    exact hS (this ▸ ha)
  · rw [ite_eq_right h, Pi.zero_apply]
    split_ifs with hS
    · rfl
    rw [flipSite, ite_eq_right hS, Pi.single_apply, ite_eq_right, mul_zero]
    intro h'
    have : y ∈ ({i} : Finset (Fin N)) := h' ▸ mem_insert_self _ _
    exact h (mem_singleton.1 this)

private theorem conjTranspose_annihilate_mulVec_single_empty (x : Fin N) :
    (annihilate x)ᴴ *ᵥ Pi.single ∅ 1 = Pi.single {x} 1 := by
  funext S
  rw [conjTranspose_annihilate_mulVec, Pi.single_apply]
  by_cases hS : x ∈ S
  · rw [ite_eq_left hS, flipSite, ite_eq_left hS, Pi.single_apply]
    by_cases h : S = {x}
    · subst h
      simp [jwSign, filter_singleton]
    rw [ite_eq_right h, ite_eq_right, mul_zero]
    intro h'
    exact h (by rw [← insert_erase hS, h']; rfl)
  · rw [ite_eq_right hS, Pi.single_eq_of_ne]
    rintro rfl
    exact hS (mem_singleton_self _)

/-- The hopping term moves a single electron. -/
theorem spinlessKinetic_mulVec_single (t : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    spinlessKinetic t *ᵥ Pi.single {i} 1 = -∑ k, (t k i : ℂ) • Pi.single {k} 1 := by
  simp only [spinlessKinetic, dGamma, sum_mulVec, smul_mulVec, ← mulVec_mulVec,
    annihilate_mulVec_single_singleton, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single i]
  · rw [ite_eq_left rfl, conjTranspose_annihilate_mulVec_single_empty, Matrix.neg_apply,
      map_apply, neg_smul]
  · intro y _ hy
    rw [ite_eq_right hy, mulVec_zero, smul_zero]
  · simp

private theorem spinlessKinetic_mul_single (t : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    (β : Finset (Fin N)) : spinlessKinetic t * Matrix.single {i} β 1
      = -∑ k, (t k i : ℂ) • Matrix.single {k} β 1 := by
  rw [single_eq_single_vecMulVec_single, mul_vecMulVec, spinlessKinetic_mulVec_single,
    neg_vecMulVec]
  refine congrArg _ ?_
  ext α γ
  simp only [vecMulVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul,
    Matrix.sum_apply, Matrix.smul_apply, single_eq_single_vecMulVec_single {_} β, mul_assoc]

private theorem single_mul_spinlessKinetic {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (α : Finset (Fin N)) (j : Fin N) : Matrix.single α {j} 1 * spinlessKinetic t
      = -∑ k, (t k j : ℂ) • Matrix.single α {k} 1 := by
  have h := congrArg transpose (spinlessKinetic_mul_single t j α)
  rwa [transpose_mul, transpose_single, transpose_spinlessKinetic ht, transpose_neg,
    transpose_sum, sum_congr rfl fun k _ => by rw [transpose_smul, transpose_single]] at h

private theorem sum_density_single (i j : Fin N) :
    ∑ x, spinlessDensity x * Matrix.single {i} {j} 1 * spinlessDensity x
      = if i = j then Matrix.single {i} {j} 1 else 0 := by
  have h : ∀ x : Fin N, spinlessDensity x * Matrix.single {i} {j} (1 : ℂ) * spinlessDensity x
      = if x = i then (if i = j then Matrix.single {i} {j} 1 else 0) else 0 := by
    intro x
    ext α β
    rw [spinlessDensity, mul_diagonal, diagonal_mul]
    by_cases h : α = {i} ∧ β = {j}
    · obtain ⟨rfl, rfl⟩ := h
      simp only [mem_singleton, single_apply_same, mul_one]
      split_ifs <;> simp_all
    · have h0 : Matrix.single {i} {j} (1 : ℂ) α β = 0 :=
        single_apply_of_ne _ _ _ _ _ fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      rw [h0, mul_zero, zero_mul]
      split_ifs <;> simp [h0]
  simp only [h, sum_ite_eq', mem_univ, ite_true]

/-- **The Hamiltonian for one electron of each spin**: `M ↦ -t M - M t + U diag M`. -/
theorem pairHamiltonian_oneEach {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm) (U : ℝ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    pairHamiltonian t U (oneEach M)
      = oneEach (-(t.map Complex.ofReal * M) - M * t.map Complex.ofReal
        + (U : ℂ) • diagonal M.diag) := by
  have hK : spinlessKinetic t * oneEach M = oneEach (-(t.map Complex.ofReal * M)) := by
    simp only [oneEach, Matrix.mul_sum, Matrix.mul_smul, spinlessKinetic_mul_single,
      Matrix.neg_apply, Matrix.mul_apply, map_apply, neg_smul, smul_neg, sum_neg_distrib,
      neg_inj, sum_smul, smul_sum, smul_smul]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by rw [mul_comm]
  have hK' : oneEach M * spinlessKinetic t = oneEach (-(M * t.map Complex.ofReal)) := by
    simp only [oneEach, Matrix.sum_mul, Matrix.smul_mul, single_mul_spinlessKinetic ht,
      Matrix.neg_apply, Matrix.mul_apply, map_apply, neg_smul, smul_neg, sum_neg_distrib,
      neg_inj, sum_smul, smul_sum, smul_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by rw [ht.apply j k]
  have hI : ∑ x, spinlessDensity x * oneEach M * spinlessDensity x
      = oneEach (diagonal M.diag) := by
    simp only [oneEach, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← smul_sum, sum_density_single, diagonal_apply]
    split_ifs
    · rw [diag_apply]
      subst j
      rfl
    · rw [smul_zero, zero_smul]
  have hadd : ∀ A B : Matrix (Fin N) (Fin N) ℂ, oneEach (A + B) = oneEach A + oneEach B := by
    intro A B
    simp only [oneEach, Matrix.add_apply, add_smul, sum_add_distrib]
  have hsmul : ∀ (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ), oneEach (c • A) = c • oneEach A := by
    intro c A
    simp only [oneEach, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sum]
  rw [pairHamiltonian, hK, hK', hI, sub_eq_add_neg, hadd, hadd, hsmul]

theorem oneEach_apply (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : oneEach M {i} {j} = M i j := by
  simp only [oneEach, Matrix.sum_apply, Matrix.smul_apply, single_apply, singleton_inj,
    ite_and, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

theorem oneEach_one_eq_diagonal :
    oneEach (1 : Matrix (Fin N) (Fin N) ℂ)
      = diagonal fun α => if α.card = 1 then 1 else 0 := by
  have h : oneEach (1 : Matrix (Fin N) (Fin N) ℂ) = ∑ i, Matrix.single {i} {i} 1 := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · rw [one_apply_eq, one_smul]
    · intro j _ hj
      rw [one_apply_ne hj.symm, zero_smul]
    · simp
  ext α β
  rw [h, Matrix.sum_apply, diagonal_apply]
  split_ifs with hαβ h1
  · subst hαβ
    obtain ⟨i, rfl⟩ := card_eq_one.1 h1
    simp [single_apply, singleton_inj]
  · subst hαβ
    exact sum_eq_zero fun i _ => single_apply_of_ne _ _ _ _ _ fun h' =>
      h1 (by rw [← h'.1, card_singleton])
  · exact sum_eq_zero fun i _ => single_apply_of_ne _ _ _ _ _ fun h' =>
      hαβ (h'.1.symm.trans h'.2)

end PhysicsMath.CondensedMatter.HubbardModel
