module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Two facts about positive operators

Pure linear algebra; no physical assumption is used.

## Main results
- `isClosed_isPositive`: the positive operators form a closed set
- `exists_sum_rankOne_of_isPositive`: a positive operator that vanishes on a vector `w ≠ 0` is a
  sum of fewer than `dim E` operators `|v⟩⟨v|` with `v ⊥ w`
-/

@[expose] public section

open InnerProductSpace
open scoped ComplexOrder

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The positive operators form a closed set. -/
theorem isClosed_isPositive : IsClosed {T : E →L[ℂ] E | T.IsPositive} := by
  simp only [ContinuousLinearMap.isPositive_iff_complex, Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun x => ?_
  have hc : Continuous fun T : E →L[ℂ] E => inner ℂ (T x) x :=
    (ContinuousLinearMap.apply ℂ E x).continuous.inner continuous_const
  exact (isClosed_eq (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hc)) hc).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp hc))

/-- **A positive operator that vanishes on `w ≠ 0`** is a sum of fewer than `dim E` operators
`|v⟩⟨v|` whose vectors are orthogonal to `w`. -/
theorem exists_sum_rankOne_of_isPositive [FiniteDimensional ℂ E] {A : E →L[ℂ] E}
    (hA : A.IsPositive) {w : E} (hw : w ≠ 0) (hAw : A w = 0) :
    ∃ n < Module.finrank ℂ E, ∃ v : Fin n → E,
      (∀ i, inner ℂ w (v i) = 0) ∧ A = ∑ i, rankOne ℂ (v i) (v i) := by
  have hs : (A : E →ₗ[ℂ] E).IsSymmetric := hA.isSymmetric
  set e := hs.eigenvectorBasis rfl with he
  set μ := hs.eigenvalues rfl with hμ
  have hAe : ∀ i, A (e i) = (μ i : ℂ) • e i := fun i => hs.apply_eigenvectorBasis rfl i
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => by
    have h := hA.re_inner_nonneg_right (e i)
    rw [hAe, inner_smul_right, inner_self_eq_norm_sq_to_K, e.norm_eq_one] at h
    simpa using h
  set v : Fin (Module.finrank ℂ E) → E := fun i => (Real.sqrt (μ i) : ℂ) • e i with hv
  have hsq : ∀ i, (Real.sqrt (μ i) : ℂ) * Real.sqrt (μ i) = μ i := fun i => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ0 i)]
  have hsum : A = ∑ i, rankOne ℂ (v i) (v i) := by
    refine ContinuousLinearMap.ext fun x => ?_
    conv_lhs => rw [← e.sum_repr' x]
    simp only [map_sum, map_smul, hAe, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rankOne_apply, hv]
    simp only [inner_smul_left, Complex.conj_ofReal, smul_smul]
    congr 1
    linear_combination (-(inner ℂ (e i) x)) * hsq i
  have horth : ∀ i, inner ℂ w (v i) = 0 := fun i => by
    by_cases h : μ i = 0
    · simp [hv, h]
    have h1 : inner ℂ w (A (e i)) = 0 := by
      rw [← ContinuousLinearMap.coe_coe, ← hs, ContinuousLinearMap.coe_coe, hAw, inner_zero_left]
    rw [hAe, inner_smul_right] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr h)
    rw [hv]
    simp only [inner_smul_right, h2, mul_zero]
  -- drop the vanishing terms: there is at least one
  obtain ⟨i₀, hi₀⟩ : ∃ i, μ i = 0 := by
    by_contra h
    push Not at h
    refine hw ?_
    have h1 : ∀ i, inner ℂ (e i) w = 0 := fun i => by
      have h2 := horth i
      simp only [hv, inner_smul_right] at h2
      refine inner_eq_zero_symm.mp ((mul_eq_zero.mp h2).resolve_left ?_)
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ((hμ0 i).lt_of_ne' (h i)))
    rw [← e.sum_repr' w]
    simp [h1]
  set s := {i : Fin (Module.finrank ℂ E) // μ i ≠ 0}
  set f := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, ?_, fun k => v (f k).1, fun k => horth _, ?_⟩
  · exact (Fintype.card_subtype_lt (p := fun i => μ i ≠ 0) (x := i₀) (by simpa using hi₀)).trans_eq
      (Fintype.card_fin _)
  · rw [f.sum_comp (fun i : s => rankOne ℂ (v i.1) (v i.1)), hsum]
    refine (Finset.sum_subtype (Finset.univ.filter fun i => μ i ≠ 0) (by simp)
      (fun i => rankOne ℂ (v i) (v i))).symm.trans ?_ |>.symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have h : μ i = 0 := by simpa using hi
    simp [hv, h]

end PhysicsMath.Mathematics
