module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# A positive function that is homogeneous of degree two is bounded below by the square of the norm

A continuous function on a finite dimensional normed space that is homogeneous of degree `2` and
positive away from the origin is at least `κ ‖x‖²` with `κ > 0`. No physical assumption is used.

## Main results
- `exists_pos_mul_sq_norm_le`

## References
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 22
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous, positive definite function that is homogeneous of degree `2` is **bounded below
by a multiple of `‖x‖²`**. -/
theorem exists_pos_mul_sq_norm_le {Q : E → ℝ} (hc : Continuous Q)
    (hhom : ∀ (t : ℝ) x, Q (t • x) = t ^ 2 * Q x) (hpos : ∀ x ≠ 0, 0 < Q x) :
    ∃ κ > 0, ∀ x, κ * ‖x‖ ^ 2 ≤ Q x := by
  have h0 : Q 0 = 0 := by simpa using hhom 0 0
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨1, one_pos, fun x => ?_⟩
    rw [Subsingleton.elim x 0, h0, norm_zero, zero_pow two_ne_zero, mul_zero]
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hc.continuousOn
  have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
  refine ⟨Q u, hpos u hu0, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h := isMinOn_iff.1 hmin _ hs
  rwa [hhom, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h

end PhysicsMath.Mathematics
