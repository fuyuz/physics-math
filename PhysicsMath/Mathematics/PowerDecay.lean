module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Powers of a linear map with all eigenvalues inside the unit circle

If all eigenvalues of a linear map of a finite-dimensional complex normed space have modulus less
than one, its powers decay exponentially. Pure mathematics; no physical assumption is used.

## Main results
- `exists_norm_pow_apply_le`: `‖f^k v‖ ≤ C r^k ‖v‖` with `r < 1`

## References
- R. A. Horn, C. R. Johnson, *Matrix Analysis* (Cambridge University Press, 1985), §5.6
-/

@[expose] public section

open Filter
open scoped Topology NNReal ENNReal

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The powers of a linear map whose eigenvalues all have modulus less than one decay
exponentially. -/
theorem exists_norm_pow_apply_le (f : Module.End ℂ E)
    (h : ∀ μ : ℂ, Module.End.HasEigenvalue f μ → ‖μ‖ < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ (k : ℕ) (v : E), ‖(f ^ k) v‖ ≤ C * r ^ k * ‖v‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, 0, le_rfl, le_rfl, one_pos, fun k v => ?_⟩
    rw [Subsingleton.elim ((f ^ k) v) 0]
    simp
  have := FiniteDimensional.completeSpace ℂ E
  set e := Module.End.toContinuousLinearMap (𝕜 := ℂ) E with he
  set L := e f with hL
  have hrad : spectralRadius ℂ L < ((1 : ℝ≥0) : ℝ≥0∞) := by
    refine spectrum.spectralRadius_lt_of_forall_lt L fun μ hμ => ?_
    rw [hL, AlgEquiv.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
    exact_mod_cast h μ hμ
  obtain ⟨r, hr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrad
  have hr0 : 0 < r := by exact_mod_cast zero_le.trans_lt hr
  have hev : ∀ᶠ k : ℕ in atTop, ‖L ^ k‖₊ ≤ r ^ k := by
    filter_upwards [(spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius
      L).eventually_lt_const hr, eventually_ge_atTop 1] with k hk hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have h2 := ENNReal.rpow_le_rpow hk.le hk0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hk0.ne', ENNReal.rpow_one,
      ENNReal.rpow_natCast] at h2
    exact_mod_cast h2
  obtain ⟨n, hn⟩ := eventually_atTop.1 hev
  set C : ℝ := 1 + ∑ k ∈ Finset.range n, ‖L ^ k‖ / (r : ℝ) ^ k with hC
  have hsum : 0 ≤ ∑ k ∈ Finset.range n, ‖L ^ k‖ / (r : ℝ) ^ k :=
    Finset.sum_nonneg fun k _ => by positivity
  have hbound : ∀ k, ‖L ^ k‖ ≤ C * (r : ℝ) ^ k := by
    intro k
    have hrk : 0 < (r : ℝ) ^ k := pow_pos (NNReal.coe_pos.2 hr0) k
    rcases lt_or_ge k n with hk | hk
    · rw [← div_le_iff₀ hrk]
      have := Finset.single_le_sum (f := fun k => ‖L ^ k‖ / (r : ℝ) ^ k)
        (fun k _ => by positivity) (Finset.mem_range.2 hk)
      linarith
    · have h1 : ‖L ^ k‖ ≤ (r : ℝ) ^ k := by exact_mod_cast hn k hk
      exact h1.trans (le_mul_of_one_le_left hrk.le (by linarith))
  refine ⟨C, r, by linarith, r.coe_nonneg, by exact_mod_cast hr1, fun k v => ?_⟩
  have hpow : (f ^ k) v = (L ^ k) v := by
    rw [hL, ← map_pow]
    rfl
  rw [hpow]
  exact ((L ^ k).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg v))

end PhysicsMath.Mathematics
