module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Carathéodory's theorem for cones, with a value that does not decrease

A sum `∑ cᵢ vᵢ` with `cᵢ ≥ 0` of vectors on which one linear functional is positive can be
rewritten with linearly independent vectors among the `vᵢ` and positive coefficients, so that the
sum `∑ cᵢ sᵢ` of given numbers does not decrease. This is the basic feasible solution of linear
programming. Pure linear algebra; no physical assumption is used.

## Main results
- `exists_linearIndepOn_sum_smul_eq`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If the vectors with positive coefficients are dependent, one of them can be removed. -/
private theorem exists_ssubset_sum_smul_eq {u : Finset ι} {v : ι → E} {s c : ι → ℝ}
    {ℓ : E →ₗ[ℝ] ℝ} (hℓ : ∀ i ∈ u, 0 < ℓ (v i)) (hc : ∀ i ∈ u, 0 < c i)
    (hdep : ¬LinearIndepOn ℝ v (u : Set ι)) :
    ∃ u' ⊂ u, ∃ c' : ι → ℝ, (∀ i ∈ u', 0 < c' i)
      ∧ ∑ i ∈ u', c' i • v i = ∑ i ∈ u, c i • v i
      ∧ ∑ i ∈ u, c i * s i ≤ ∑ i ∈ u', c' i * s i := by
  rw [linearIndepOn_finset_iff] at hdep
  push Not at hdep
  -- a dependence along which the value does not decrease
  obtain ⟨g, hg, ⟨i₀, hi₀, hgi₀⟩, hgs⟩ : ∃ g : ι → ℝ, ∑ i ∈ u, g i • v i = 0
      ∧ (∃ i ∈ u, g i ≠ 0) ∧ 0 ≤ ∑ i ∈ u, g i * s i := by
    obtain ⟨g, hg, hne⟩ := hdep
    rcases le_total 0 (∑ i ∈ u, g i * s i) with h | h
    · exact ⟨g, hg, hne, h⟩
    · obtain ⟨i, hi, hgi⟩ := hne
      refine ⟨fun i => -g i, ?_, ⟨i, hi, neg_ne_zero.2 hgi⟩, ?_⟩
      · simp only [neg_smul, sum_neg_distrib, hg, neg_zero]
      · simp only [neg_mul, sum_neg_distrib]
        exact neg_nonneg.2 h
  -- it has a negative coefficient, since `ℓ` is positive on the vectors
  have hneg : (u.filter fun i => g i < 0).Nonempty := by
    rw [filter_nonempty_iff]
    by_contra h
    push Not at h
    have h0 : ∑ i ∈ u, g i * ℓ (v i) = 0 := by
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg ℓ hg
    have h1 := (sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (h i hi) (hℓ i hi).le).1 h0
      i₀ hi₀
    exact hgi₀ ((mul_eq_zero.1 h1).resolve_right (hℓ i₀ hi₀).ne')
  obtain ⟨j, hj, hmin⟩ := exists_min_image _ (fun i => c i / -g i) hneg
  rw [mem_filter] at hj
  set τ := c j / -g j with hτ
  have hτ0 : 0 ≤ τ := div_nonneg (hc j hj.1).le (neg_nonneg.2 hj.2.le)
  set c' : ι → ℝ := fun i => c i + τ * g i with hc'
  have hc'0 : ∀ i ∈ u, 0 ≤ c' i := by
    intro i hi
    rcases lt_or_ge (g i) 0 with h | h
    · have h1 := (le_div_iff₀ (neg_pos.2 h)).1 (hmin i (mem_filter.2 ⟨hi, h⟩))
      simp only [hc']
      linarith
    · exact add_nonneg (hc i hi).le (mul_nonneg hτ0 h)
  have hcj : c' j = 0 := by
    have h1 : τ * -g j = c j := div_mul_cancel₀ _ (neg_ne_zero.2 hj.2.ne)
    simp only [hc']
    linear_combination -h1
  have hdrop : ∀ (f : ι → E), (∀ i ∈ u, c' i = 0 → f i = 0) →
      ∑ i ∈ u.filter (fun i => 0 < c' i), f i = ∑ i ∈ u, f i := fun f hf =>
    sum_filter_of_ne fun i hi hfi =>
      lt_of_le_of_ne (hc'0 i hi) fun h => hfi (hf i hi h.symm)
  have hdrop' : ∑ i ∈ u.filter (fun i => 0 < c' i), c' i * s i = ∑ i ∈ u, c' i * s i :=
    sum_filter_of_ne fun i hi hfi =>
      lt_of_le_of_ne (hc'0 i hi) fun h => hfi (by rw [← h, zero_mul])
  refine ⟨u.filter fun i => 0 < c' i, ?_, c', fun i hi => (mem_filter.1 hi).2, ?_, ?_⟩
  · exact filter_ssubset.2 ⟨j, hj.1, by rw [hcj]; exact lt_irrefl 0⟩
  · rw [hdrop _ fun i _ h => by rw [h, zero_smul]]
    simp only [hc', add_smul, mul_smul, sum_add_distrib, ← smul_sum, hg, smul_zero, add_zero]
  · rw [hdrop']
    simp only [hc', add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg hτ0 hgs)

private theorem exists_linearIndepOn_of_pos {v : ι → E} {s : ι → ℝ} {ℓ : E →ₗ[ℝ] ℝ}
    (u : Finset ι) (hℓ : ∀ i ∈ u, 0 < ℓ (v i)) (c : ι → ℝ) (hc : ∀ i ∈ u, 0 < c i) :
    ∃ w ⊆ u, ∃ c' : ι → ℝ, (∀ i ∈ w, 0 < c' i)
      ∧ ∑ i ∈ w, c' i • v i = ∑ i ∈ u, c i • v i
      ∧ ∑ i ∈ u, c i * s i ≤ ∑ i ∈ w, c' i * s i ∧ LinearIndepOn ℝ v (w : Set ι) := by
  induction u using Finset.strongInduction generalizing c with
  | H u ih =>
    by_cases h : LinearIndepOn ℝ v (u : Set ι)
    · exact ⟨u, Subset.rfl, c, hc, rfl, le_rfl, h⟩
    obtain ⟨u', hu', c', hc', hv, hs⟩ := exists_ssubset_sum_smul_eq (s := s) hℓ hc h
    obtain ⟨w, hw, d, hd, hv', hs', hind⟩ :=
      ih u' hu' (fun i hi => hℓ i (hu'.subset hi)) c' hc'
    exact ⟨w, hw.trans hu'.subset, d, hd, hv'.trans hv, hs.trans hs', hind⟩

/-- **Carathéodory's theorem for cones with a value**: if `ℓ` is positive on the vectors `v i`,
`i ∈ t`, a combination of them with coefficients `c i ≥ 0` equals a combination with positive
coefficients of linearly independent ones among them, for which `∑ cᵢ sᵢ` is at least as large. -/
theorem exists_linearIndepOn_sum_smul_eq (t : Finset ι) (v : ι → E) (s c : ι → ℝ)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ∀ i ∈ t, 0 < ℓ (v i)) (hc : ∀ i ∈ t, 0 ≤ c i) :
    ∃ u ⊆ t, ∃ c' : ι → ℝ, (∀ i ∈ u, 0 < c' i)
      ∧ ∑ i ∈ u, c' i • v i = ∑ i ∈ t, c i • v i
      ∧ ∑ i ∈ t, c i * s i ≤ ∑ i ∈ u, c' i * s i ∧ LinearIndepOn ℝ v (u : Set ι) := by
  have hpos : ∀ i ∈ t, c i ≠ 0 → 0 < c i := fun i hi h => (hc i hi).lt_of_ne h.symm
  have h1 : ∑ i ∈ t.filter (fun i => 0 < c i), c i • v i = ∑ i ∈ t, c i • v i :=
    sum_filter_of_ne fun i hi h => hpos i hi fun h0 => h (by rw [h0, zero_smul])
  have h2 : ∑ i ∈ t.filter (fun i => 0 < c i), c i * s i = ∑ i ∈ t, c i * s i :=
    sum_filter_of_ne fun i hi h => hpos i hi fun h0 => h (by rw [h0, zero_mul])
  obtain ⟨u, hu, c', hc', hv, hs, hind⟩ := exists_linearIndepOn_of_pos (v := v) (s := s)
    (ℓ := ℓ) (t.filter fun i => 0 < c i) (fun i hi => hℓ i (mem_filter.1 hi).1) c
    (fun i hi => (mem_filter.1 hi).2)
  exact ⟨u, hu.trans (filter_subset _ _), c', hc', hv.trans h1, h2 ▸ hs, hind⟩

end PhysicsMath.Mathematics
