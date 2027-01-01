module

public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.CondensedMatter.QuantumHall.Operators
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Basic

/-!
# Multiplication and derivative operators on smooth functions of the plane

`x`, `y`, `∂_x`, `∂_y` on the smooth functions of the plane, their commutation rules, and their
action on products `f(x) g(y)` of Schwartz functions. Used for a particle in a quantum dot
(`Fock.lean`). No physical assumption is used.

## Main results
- `dX_mulX`, `dY_mulY`, `dX_mulY`, `dY_mulX`, `mulY_mulX`, `dY_dX`: the commutation rules
- `mulX_tensorFn`, `mulY_tensorFn`, `dX_tensorFn`, `dY_tensorFn`

## References
- V. Fock, *Bemerkung zur Quantelung des harmonischen Oszillators im Magnetfeld*, Z. Phys. **47**,
  446 (1928), doi 10.1007/BF01390750
-/

@[expose] public section

open Complex SchwartzMap
open PhysicsMath.CondensedMatter.QuantumHall PhysicsMath.QuantumMechanics.HarmonicOscillator
open scoped ContDiff

namespace PhysicsMath.CondensedMatter.QuantumDots

/-- Multiplication by `x`. -/
noncomputable def mulX : Module.End ℂ smoothFns := mulEnd Prod.fst contDiff_fst

/-- Multiplication by `y`. -/
noncomputable def mulY : Module.End ℂ smoothFns := mulEnd Prod.snd contDiff_snd

/-- `∂_x`. -/
noncomputable def dX : Module.End ℂ smoothFns := derivEnd (1, 0)

/-- `∂_y`. -/
noncomputable def dY : Module.End ℂ smoothFns := derivEnd (0, 1)

/-- The function `(x, y) ↦ f x · g y`. -/
noncomputable def tensorFn (f g : 𝓢(ℝ, ℂ)) : smoothFns :=
  ⟨fun r => f r.1 * g r.2, mem_smoothFns.2 (((f.smooth ⊤).comp contDiff_fst).mul
    ((g.smooth ⊤).comp contDiff_snd))⟩

private theorem hasFDerivAt_tensorFn (f g : 𝓢(ℝ, ℂ)) (r : ℝ × ℝ) :
    HasFDerivAt (fun r : ℝ × ℝ => f r.1 * g r.2)
      (f r.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv g r.2)
        + g r.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv f r.1)) r := by
  have hf : HasFDerivAt (fun r : ℝ × ℝ => f r.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv f r.1)) r := by
    refine ((f.differentiableAt.hasDerivAt.hasFDerivAt).comp r hasFDerivAt_fst).congr_fderiv ?_
    ext <;> simp
  have hg : HasFDerivAt (fun r : ℝ × ℝ => g r.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv g r.2)) r := by
    refine ((g.differentiableAt.hasDerivAt.hasFDerivAt).comp r hasFDerivAt_snd).congr_fderiv ?_
    ext <;> simp
  exact hf.mul hg

theorem mulX_tensorFn (f g : 𝓢(ℝ, ℂ)) : mulX (tensorFn f g) = tensorFn (positionOp f) g :=
  Subtype.ext <| funext fun r => by
    change (r.1 : ℂ) * (f r.1 * g r.2) = positionOp f r.1 * g r.2
    rw [positionOp_apply, mul_assoc]

theorem mulY_tensorFn (f g : 𝓢(ℝ, ℂ)) : mulY (tensorFn f g) = tensorFn f (positionOp g) :=
  Subtype.ext <| funext fun r => by
    change (r.2 : ℂ) * (f r.1 * g r.2) = f r.1 * positionOp g r.2
    rw [positionOp_apply, mul_left_comm]

theorem dX_tensorFn (f g : 𝓢(ℝ, ℂ)) : dX (tensorFn f g) = tensorFn (derivOp f) g :=
  Subtype.ext <| funext fun r => by
    change fderiv ℝ (fun r : ℝ × ℝ => f r.1 * g r.2) r (1, 0) = derivOp f r.1 * g r.2
    rw [(hasFDerivAt_tensorFn f g r).fderiv, derivOp_apply]
    simp [mul_comm]

theorem dY_tensorFn (f g : 𝓢(ℝ, ℂ)) : dY (tensorFn f g) = tensorFn f (derivOp g) :=
  Subtype.ext <| funext fun r => by
    change fderiv ℝ (fun r : ℝ × ℝ => f r.1 * g r.2) r (0, 1) = f r.1 * derivOp g r.2
    rw [(hasFDerivAt_tensorFn f g r).fderiv, derivOp_apply]
    simp

private theorem fderiv_coord_mul (ψ : smoothFns) (L : ℝ × ℝ →L[ℝ] ℝ) (r v : ℝ × ℝ) :
    fderiv ℝ (fun s => (L s : ℂ) * ψ.1 s) r v
      = L r * fderiv ℝ ψ.1 r v + L v * ψ.1 r := by
  have h : HasFDerivAt (fun s => (L s : ℂ)) (ofRealCLM.comp L) r :=
    ofRealCLM.hasFDerivAt.comp r L.hasFDerivAt
  rw [(h.fun_mul (smoothFns.differentiable ψ r).hasFDerivAt).fderiv]
  simp [mul_comm]

/-- `[∂_x, x] = 1`. -/
theorem dX_mulX : dX * mulX = mulX * dX + 1 :=
  LinearMap.ext fun ψ => Subtype.ext <| funext fun r => by
    change fderiv ℝ (fun s : ℝ × ℝ => ((ContinuousLinearMap.fst ℝ ℝ ℝ s : ℝ) : ℂ) * ψ.1 s) r (1, 0)
      = (r.1 : ℂ) * fderiv ℝ ψ.1 r (1, 0) + ψ.1 r
    rw [fderiv_coord_mul]
    simp

/-- `[∂_y, y] = 1`. -/
theorem dY_mulY : dY * mulY = mulY * dY + 1 :=
  LinearMap.ext fun ψ => Subtype.ext <| funext fun r => by
    change fderiv ℝ (fun s : ℝ × ℝ => ((ContinuousLinearMap.snd ℝ ℝ ℝ s : ℝ) : ℂ) * ψ.1 s) r (0, 1)
      = (r.2 : ℂ) * fderiv ℝ ψ.1 r (0, 1) + ψ.1 r
    rw [fderiv_coord_mul]
    simp

/-- `∂_x` and `y` commute. -/
theorem dX_mulY : dX * mulY = mulY * dX :=
  LinearMap.ext fun ψ => Subtype.ext <| funext fun r => by
    change fderiv ℝ (fun s : ℝ × ℝ => ((ContinuousLinearMap.snd ℝ ℝ ℝ s : ℝ) : ℂ) * ψ.1 s) r (1, 0)
      = (r.2 : ℂ) * fderiv ℝ ψ.1 r (1, 0)
    rw [fderiv_coord_mul]
    simp

/-- `∂_y` and `x` commute. -/
theorem dY_mulX : dY * mulX = mulX * dY :=
  LinearMap.ext fun ψ => Subtype.ext <| funext fun r => by
    change fderiv ℝ (fun s : ℝ × ℝ => ((ContinuousLinearMap.fst ℝ ℝ ℝ s : ℝ) : ℂ) * ψ.1 s) r (0, 1)
      = (r.1 : ℂ) * fderiv ℝ ψ.1 r (0, 1)
    rw [fderiv_coord_mul]
    simp

/-- `x` and `y` commute. -/
theorem mulY_mulX : mulY * mulX = mulX * mulY :=
  LinearMap.ext fun _ => Subtype.ext <| funext fun _ => mul_left_comm _ _ _

/-- The partial derivatives commute. -/
theorem dY_dX : dY * dX = dX * dY :=
  LinearMap.ext fun ψ => Subtype.ext <| funext fun r => by
    have hψ : ContDiff ℝ 2 ψ.1 := (smoothFns.contDiff ψ).of_le (WithTop.coe_le_coe.2 le_top)
    have h : ∀ v w : ℝ × ℝ, fderiv ℝ (fun s => fderiv ℝ ψ.1 s v) r w
        = fderiv ℝ (fderiv ℝ ψ.1) r w v := fun v w => by
      rw [fderiv_clm_apply ((hψ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero r)
        (differentiableAt_const _)]
      simp
    change fderiv ℝ (fun s => fderiv ℝ ψ.1 s (1, 0)) r (0, 1)
      = fderiv ℝ (fun s => fderiv ℝ ψ.1 s (0, 1)) r (1, 0)
    rw [h, h]
    exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

end PhysicsMath.CondensedMatter.QuantumDots
