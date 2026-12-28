module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Matrix elements of operators between orthogonal vectors

For pairwise orthogonal vectors `X i` and operators `T k` with `∑ k ‖T k x‖² ≤ M ‖x‖²` and the
same for the adjoints,
`∑_{k,i,j} |⟨X j, T k X i⟩|² ≤ M ∑ i ‖X i‖⁴`.
It follows from Bessel's inequality and `ab ≤ (a² + b²)/2`. Pure mathematics; no physical
assumption is used.

## Main results
- `sum_sq_norm_inner_orthogonal_le`
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Bessel's inequality for the directions of pairwise orthogonal vectors, some of which may
vanish. -/
theorem sum_sq_norm_inner_normalize_le {ι : Type*} (s : Finset ι) (X : ι → E)
    (hX : (s : Set ι).Pairwise fun i j => ⟪X i, X j⟫_ℂ = 0) (y : E) :
    ∑ i ∈ s, ‖⟪((‖X i‖⁻¹ : ℝ) : ℂ) • X i, y⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  classical
  set e : ι → E := fun i => ((‖X i‖⁻¹ : ℝ) : ℂ) • X i with he
  have hon : Orthonormal ℂ fun i : s.filter fun i => X i ≠ 0 => e i := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h0 : ‖X i.1‖ ≠ 0 := norm_ne_zero_iff.mpr (Finset.mem_filter.mp i.2).2
      rw [he]
      simp only
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    · have h := hX (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp j.2).1
        (fun h => hij (Subtype.ext h))
      simp only [he]
      rw [inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]
  have h := hon.sum_inner_products_le (x := y) (s := Finset.univ)
  rw [Finset.sum_coe_sort (s.filter fun i => X i ≠ 0) fun i => ‖⟪e i, y⟫_ℂ‖ ^ 2,
    Finset.sum_filter_of_ne] at h
  · exact h
  · intro i _ hne hi
    exact hne (by simp [he, hi])

/-- **Matrix elements between orthogonal vectors.** -/
theorem sum_sq_norm_inner_orthogonal_le {ι κ : Type*} [Fintype κ] (s : Finset ι) (X : ι → E)
    (hX : (s : Set ι).Pairwise fun i j => ⟪X i, X j⟫_ℂ = 0) (T : κ → E →L[ℂ] E) {M : ℝ}
    (hT : ∀ x, ∑ k, ‖T k x‖ ^ 2 ≤ M * ‖x‖ ^ 2)
    (hT' : ∀ x, ∑ k, ‖(T k).adjoint x‖ ^ 2 ≤ M * ‖x‖ ^ 2) :
    ∑ k, ∑ i ∈ s, ∑ j ∈ s, ‖⟪X j, T k (X i)⟫_ℂ‖ ^ 2 ≤ M * ∑ i ∈ s, (‖X i‖ ^ 2) ^ 2 := by
  set e : ι → E := fun i => ((‖X i‖⁻¹ : ℝ) : ℂ) • X i with he
  have hXe : ∀ i, X i = (‖X i‖ : ℂ) • e i := fun i => by
    rw [he]
    simp only [smul_smul, ← Complex.ofReal_mul]
    by_cases h : ‖X i‖ = 0
    · rw [norm_eq_zero] at h
      rw [h, smul_zero]
    · rw [mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]
  have hnorm : ∀ i, ‖e i‖ ≤ 1 := fun i => by
    rw [he]
    simp only
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_le_one
  -- Bessel's inequality and the bound on the operators
  have hsum : ∀ U : κ → E →L[ℂ] E, (∀ x, ∑ k, ‖U k x‖ ^ 2 ≤ M * ‖x‖ ^ 2) → 0 ≤ M → ∀ i,
      ∑ k, ∑ j ∈ s, ‖⟪e j, U k (e i)⟫_ℂ‖ ^ 2 ≤ M := by
    intro U hU hM i
    calc ∑ k, ∑ j ∈ s, ‖⟪e j, U k (e i)⟫_ℂ‖ ^ 2 ≤ ∑ k, ‖U k (e i)‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => sum_sq_norm_inner_normalize_le s X hX _
      _ ≤ M * ‖e i‖ ^ 2 := hU _
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (hnorm i)) hM
      _ = M := mul_one M
  by_cases hs : ∀ i ∈ s, X i = 0
  · have h1 : ∑ k, ∑ i ∈ s, ∑ j ∈ s, ‖⟪X j, T k (X i)⟫_ℂ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i hi => by simp [hs i hi]
    have h2 : ∑ i ∈ s, (‖X i‖ ^ 2) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hs i hi]
    rw [h1, h2, mul_zero]
  have hM : 0 ≤ M := by
    push Not at hs
    obtain ⟨i, _, hi⟩ := hs
    have h0 : 0 < ‖X i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hi) 2
    exact nonneg_of_mul_nonneg_left
      ((Finset.sum_nonneg fun k _ => sq_nonneg _).trans (hT (X i))) h0
  set a : ι → ℝ := fun i => (‖X i‖ ^ 2) ^ 2 with ha
  set m : κ → ι → ι → ℝ := fun k i j => ‖⟪e j, T k (e i)⟫_ℂ‖ ^ 2 with hm
  have hterm : ∀ k i j, ‖⟪X j, T k (X i)⟫_ℂ‖ ^ 2 ≤ a i * m k i j / 2 + a j * m k i j / 2 := by
    intro k i j
    have h : ‖⟪X j, T k (X i)⟫_ℂ‖ ^ 2 = ‖X i‖ ^ 2 * ‖X j‖ ^ 2 * m k i j := by
      conv_lhs => rw [hXe i, hXe j]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, norm_norm, norm_norm, hm]
      ring
    have h2 : ‖X i‖ ^ 2 * ‖X j‖ ^ 2 ≤ (a i + a j) / 2 := by
      simp only [ha]
      nlinarith [sq_nonneg (‖X i‖ ^ 2 - ‖X j‖ ^ 2)]
    rw [h]
    refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  have h1 : ∑ k, ∑ i ∈ s, ∑ j ∈ s, a i * m k i j / 2 ≤ M * (∑ i ∈ s, a i) / 2 := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [← Finset.sum_div, ← Finset.mul_sum]
    rw [mul_comm M]
    gcongr
    exact hsum T hT hM i
  have h2 : ∑ k, ∑ i ∈ s, ∑ j ∈ s, a j * m k i j / 2 ≤ M * (∑ i ∈ s, a i) / 2 := by
    have hadj : ∀ k i j, m k i j = ‖⟪e i, (T k).adjoint (e j)⟫_ℂ‖ ^ 2 := fun k i j => by
      simp only [hm]
      rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    have hswap : ∑ k, ∑ i ∈ s, ∑ j ∈ s, a j * m k i j / 2
        = ∑ j ∈ s, a j * (∑ k, ∑ i ∈ s, ‖⟪e i, (T k).adjoint (e j)⟫_ℂ‖ ^ 2) / 2 := by
      simp only [Finset.mul_sum, Finset.sum_div, ← hadj]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hswap, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm M]
    gcongr
    exact hsum (fun k => (T k).adjoint) hT' hM j
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => hterm k i j).trans ?_
  simp only [Finset.sum_add_distrib]
  linarith

end PhysicsMath.Mathematics
