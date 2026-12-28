module

public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Products with a factor that vanishes

## Main results
- `hasFDerivAt_smul_of_eq_zero`: `φ • ψ` is differentiable where `φ` is differentiable and zero and
  `ψ` is only continuous
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace PhysicsMath.Mathematics

/-- If `φ` is differentiable and vanishes at `x` and `ψ` is only continuous there, then `φ • ψ` is
differentiable at `x`. -/
theorem hasFDerivAt_smul_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {ψ : E → F} {x : E}
    (hφ : HasFDerivAt φ φ' x) (h0 : φ x = 0) (hψ : ContinuousAt ψ x) :
    HasFDerivAt (fun y => φ y • ψ y) (φ'.smulRight (ψ x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hφ' := hasFDerivAt_iff_isLittleO_nhds_zero.1 hφ
  have hψ0 : (fun h : E => ψ (x + h) - ψ x) =o[𝓝 0] (fun _ => (1 : ℝ)) := by
    rw [isLittleO_one_iff, tendsto_sub_nhds_zero_iff]
    refine hψ.tendsto.comp ?_
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0 : E)))
  have hO : (fun h : E => φ (x + h)) =O[𝓝 0] (fun h => h) := by
    refine (hφ'.isBigO.add (φ'.isBigO_id (𝓝 0))).congr_left fun h => ?_
    simp [h0]
  have h1 : (fun h : E => φ (x + h) • (ψ (x + h) - ψ x)) =o[𝓝 0] (fun h => h) := by
    refine (hO.norm_right.smul_isLittleO hψ0).trans_isBigO ?_
    simpa using (isBigO_refl (fun h : E => h) (𝓝 0)).norm_left
  have h2 : (fun h : E => (φ (x + h) - φ x - φ' h) • ψ x) =o[𝓝 0] (fun h => h) := by
    refine (hφ'.norm_right.smul_isBigO (isBigO_const_const (ψ x) (one_ne_zero' ℝ) (𝓝
        0))).trans_isBigO ?_
    simpa using (isBigO_refl (fun h : E => h) (𝓝 0)).norm_left
  refine (h1.add h2).congr_left fun h => ?_
  simp only [h0, ContinuousLinearMap.smulRight_apply, sub_zero, zero_smul]
  module

end PhysicsMath.Mathematics
