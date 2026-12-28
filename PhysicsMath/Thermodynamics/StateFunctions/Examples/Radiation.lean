module

public import PhysicsMath.Thermodynamics.StateFunctions.Potentials
public import PhysicsMath.Thermodynamics.StateFunctions.Radiation

/-!
# Example: thermal radiation

For every constant `a`, radiation with `u = a T⁴` satisfies the fundamental relation, with the
free energy `F = -a T⁴ V / 3`.

## Main results
- `radiation_isFundamentalRelation`: consistency
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.StateFunctions

open Mathematics

/-- **Consistency**: `p = a T⁴ / 3`, `S = (4/3) a T³ V` and `U = a T⁴ V` satisfy the fundamental
relation. -/
theorem radiation_isFundamentalRelation (a : ℝ) :
    IsFundamentalRelation positiveQuadrant Prod.fst (fun x => a * x.1 ^ 4 / 3) Prod.snd
      (fun x => 4 / 3 * a * x.1 ^ 3 * x.2) (fun x => a * x.1 ^ 4 * x.2) := by
  set F : ℝ × ℝ → ℝ := fun x => -(a / 3) * x.1 ^ 4 * x.2 with hF
  have hFc : ContDiff ℝ 2 F := by fun_prop
  have hd : ∀ x : ℝ × ℝ, DifferentiableAt ℝ F x := fun x => hFc.differentiable two_ne_zero x
  have h1 : ∀ x, fstDeriv F x = -(a / 3) * (4 * x.1 ^ 3) * x.2 := fun x => by
    refine fstDeriv_eq_of_hasDerivAt (hd x) ?_
    exact ((hasDerivAt_pow 4 x.1).const_mul (-(a / 3))).mul_const x.2
  have h2 : ∀ x, sndDeriv F x = -(a / 3) * x.1 ^ 4 := fun x => by
    refine sndDeriv_eq_of_hasDerivAt (hd x) ?_
    exact ((hasDerivAt_id x.2).const_mul (-(a / 3) * x.1 ^ 4)).congr_deriv (mul_one _)
  refine isFundamentalRelation_of_freeEnergy isOpen_positiveQuadrant hFc.contDiffOn
    (fun x _ => ?_) (fun x _ => ?_) (fun x _ => ?_)
  · simp only [h1]; ring
  · simp only [h2]; ring
  · simp only [hF]; ring

end PhysicsMath.Thermodynamics.StateFunctions
