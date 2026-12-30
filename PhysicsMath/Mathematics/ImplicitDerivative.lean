module

public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The derivative of an implicit function that is known to be Lipschitz

If `G (p, Y p) = 0` near `p₀`, `Y p - Y p₀ = O(p - p₀)` and `G` is differentiable at
`(p₀, Y p₀)` with `∂G/∂y ≠ 0`, then `Y` is differentiable at `p₀`. No continuity of the
derivative of `G` is needed. Pure analysis; no physical assumption is used.

## Main results
- `hasFDerivAt_of_implicit`
-/

@[expose] public section

open Filter Asymptotics ContinuousLinearMap
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Differentiation of an implicit function**: `DY = -(∂G/∂y)⁻¹ ∂G/∂p`. -/
theorem hasFDerivAt_of_implicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E × ℝ → ℝ} {L : E × ℝ →L[ℝ] ℝ} {Y : E → ℝ} {p₀ : E} (hG : HasFDerivAt G L (p₀, Y p₀))
    (hY : (fun p => Y p - Y p₀) =O[𝓝 p₀] fun p => p - p₀) (h : ∀ᶠ p in 𝓝 p₀, G (p, Y p) = 0)
    (hL : L (0, 1) ≠ 0) : HasFDerivAt Y (-(L (0, 1))⁻¹ • L.comp (inl ℝ E ℝ)) p₀ := by
  have hpair : (fun p => (p, Y p) - (p₀, Y p₀)) =O[𝓝 p₀] fun p => p - p₀ :=
    (isBigO_refl (fun p => p - p₀) (𝓝 p₀)).prod_left hY
  have htend : Tendsto (fun p => (p, Y p)) (𝓝 p₀) (𝓝 (p₀, Y p₀)) := by
    have h0 : Tendsto (fun p : E => p - p₀) (𝓝 p₀) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 p₀)).sub_const p₀
    have h1 := (hY.trans_tendsto h0).add_const (Y p₀)
    simp only [sub_add_cancel, zero_add] at h1
    exact tendsto_id.prodMk_nhds h1
  have ho := (hG.isLittleO.comp_tendsto htend).trans_isBigO hpair
  refine .of_isLittleO ((ho.const_mul_left (-(L (0, 1))⁻¹)).congr' ?_ EventuallyEq.rfl)
  filter_upwards [h] with p hp
  have hsplit : L ((p, Y p) - (p₀, Y p₀)) = L (p - p₀, 0) + (Y p - Y p₀) * L (0, 1) := by
    have e : (p, Y p) - (p₀, Y p₀) = (p - p₀, 0) + (Y p - Y p₀) • ((0 : E), (1 : ℝ)) := by
      simp
    rw [e, map_add, map_smul, smul_eq_mul]
  simp only [Function.comp_apply, hp, h.self_of_nhds, hsplit, smul_apply, comp_apply, inl_apply,
    smul_eq_mul]
  field_simp
  ring

end PhysicsMath.Mathematics
