module

public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.Radius

/-!
# Derivatives of radial functions on spacetime

A function `f(|x|)` of the distance `|x| = √(x₁² + x₂² + x₃²)` from the axis `x₁ = x₂ = x₃ = 0`
of `(t, x₁, x₂, x₃)` has the spatial derivatives `∂_i f(|x|) = f'(|x|) x_i/|x|`. Pure mathematics;
no physical assumption is used.

## Main results
- `partialDeriv_comp_radius_tail`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {f : ℝ → ℝ} {f' : ℝ} {x : Fin 4 → ℝ}

private theorem tail_apply (i : Fin 3) (x : Fin 4 → ℝ) : Fin.tail x i = x i.succ := rfl

theorem differentiableAt_radius_tail (hx : radius (Fin.tail x) ≠ 0) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => radius (Fin.tail y)) x := by
  have h : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => radiusSq (Fin.tail y)) x := by
    simp only [radiusSq, tail_apply]
    fun_prop
  exact h.sqrt fun h0 => hx (by rw [radius, h0, Real.sqrt_zero])

/-- `∂_i |x| = x_i / |x|` away from the axis. -/
theorem partialDeriv_radius_tail (hx : radius (Fin.tail x) ≠ 0) (i : Fin 3) :
    partialDeriv i.succ (fun y : Fin 4 → ℝ => radius (Fin.tail y)) x
      = x i.succ / radius (Fin.tail x) := by
  have hsq : radiusSq (Fin.tail x) ≠ 0 := fun h0 => hx (by rw [radius, h0, Real.sqrt_zero])
  have h : HasFDerivAt (fun y : Fin 4 → ℝ => radiusSq (Fin.tail y))
      (∑ j : Fin 3, (2 * x j.succ) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 => ℝ) j.succ) x := by
    simp only [radiusSq, tail_apply]
    refine HasFDerivAt.fun_sum fun j _ => ?_
    refine ((hasFDerivAt_apply (𝕜 := ℝ) j.succ x).pow 2).congr_fderiv ?_
    norm_num
  unfold partialDeriv radius
  rw [(h.sqrt hsq).fderiv]
  simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, Fin.succ_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  field_simp

/-- **The derivative of a radial function**: `∂_i f(|x|) = f'(|x|) x_i / |x|` away from the
axis. -/
theorem partialDeriv_comp_radius_tail (hf : HasDerivAt f f' (radius (Fin.tail x)))
    (hx : radius (Fin.tail x) ≠ 0) (i : Fin 3) :
    partialDeriv i.succ (fun y : Fin 4 → ℝ => f (radius (Fin.tail y))) x
      = f' * (x i.succ / radius (Fin.tail x)) := by
  have h := hf.comp_hasFDerivAt x (differentiableAt_radius_tail hx).hasFDerivAt
  rw [← partialDeriv_radius_tail hx i]
  unfold partialDeriv
  exact congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (Pi.single i.succ 1)) h.fderiv

end PhysicsMath.Mathematics
