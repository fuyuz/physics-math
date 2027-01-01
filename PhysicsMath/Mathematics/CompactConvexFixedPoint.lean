module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences

/-!
# A linear map of a compact convex set into itself has a fixed point

The means `xₙ = (x + T x + ⋯ + Tⁿ⁻¹ x) / n` stay in the set and satisfy
`T xₙ - xₙ = (Tⁿ x - x) / n → 0`, so every limit point is fixed. Pure mathematics; no physical
assumption is used.

## Main results
- `exists_isFixedPt_of_mapsTo`

## References
- A. Markov, *Quelques théorèmes sur les ensembles abéliens*, Dokl. Akad. Nauk SSSR **10**, 311
  (1936)
- S. Kakutani, *Two fixed-point theorems concerning bicompact convex sets*, Proc. Imp. Acad. Tokyo
  **14**, 242 (1938)
-/

@[expose] public section

open Filter Set Function
open scoped Topology

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Markov–Kakutani for one map**: a continuous linear map that sends a nonempty compact convex
set into itself has a fixed point in it. -/
theorem exists_isFixedPt_of_mapsTo (T : E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    (hc : Convex ℝ K) (hne : K.Nonempty) (hT : MapsTo T K K) : ∃ x ∈ K, IsFixedPt T x := by
  obtain ⟨x, hx⟩ := hne
  have hiter : ∀ n, T^[n] x ∈ K := fun n => (hT.iterate n) hx
  set m : ℕ → E := fun n => ∑ k ∈ Finset.range (n + 1), ((n + 1 : ℝ))⁻¹ • T^[k] x with hm
  have hmK : ∀ n, m n ∈ K := fun n =>
    hc.sum_mem (fun _ _ => by positivity)
      (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]
        exact mul_inv_cancel₀ (Nat.cast_add_one_ne_zero n))
      (fun k _ => hiter k)
  have hdiff : ∀ n, T (m n) - m n = ((n + 1 : ℝ))⁻¹ • (T^[n + 1] x - x) := fun n => by
    have h := Finset.sum_range_sub (fun k => T^[k] x) (n + 1)
    simp only [iterate_zero_apply] at h
    rw [← h, hm, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, ← smul_sub, iterate_succ_apply']
  have h0 : Tendsto (fun n => T (m n) - m n) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (C + C)
    simp only [one_div, zero_mul] at h
    refine squeeze_zero_norm (fun n => ?_) h
    rw [hdiff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hC _ (hiter _)) (hC _ hx))) (by positivity)
  obtain ⟨y, hy, φ, hφ, hlim⟩ := hK.tendsto_subseq hmK
  refine ⟨y, hy, ?_⟩
  have h1 : Tendsto (fun n => T (m (φ n)) - m (φ n)) atTop (𝓝 (T y - y)) :=
    ((T.continuous.tendsto y).comp hlim).sub hlim
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 (h0.comp hφ.tendsto_atTop))

end PhysicsMath.Mathematics
