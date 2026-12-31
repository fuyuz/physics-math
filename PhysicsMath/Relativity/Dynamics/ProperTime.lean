module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.Relativity.Dynamics.FreeParticle
public import PhysicsMath.Relativity.Special.ProperTime

/-!
# The action of a free particle is its proper time

In three space dimensions, the action of a uniformly moving free particle between two times is
`-m c²` times the proper time between the two events on its worldline. Since proper time is the same
in all inertial frames, so is the action.

The statement is proved for uniform motion only, because `properTime` is only defined for uniformly
moving clocks.

## Main results
- `action_freeParticle_uniform`: `S = -m c² τ`
- `action_freeParticle_uniform_frame`: `τ` can be computed in any inertial frame

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §8
-/

@[expose] public section

open PhysicsMath.SpaceTime.Minkowski PhysicsMath.Relativity.Special
open PhysicsMath.ClassicalMechanics

namespace PhysicsMath.Relativity.Dynamics

/-- The event `(ct, x(t))` at which a particle with the path `x` is at time `t`. -/
def event (c : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : FourVector :=
  ![c * t, x t 0, x t 1, x t 2]

variable {m c : ℝ} {hm : 0 < m} {hc : 0 < c}

/-- **The action of a free particle is `-m c²` times its proper time**, for uniform motion with the
velocity `w` between the times `a ≤ b`. For `‖w‖ > c` both sides are zero and mean nothing. -/
theorem action_freeParticle_uniform (x₀ w : EuclideanSpace ℝ (Fin 3)) {a b : ℝ} (hab : a ≤ b) :
    (freeParticle m c hm hc).action a b (fun t => x₀ + t • w)
      = -(m * c ^ 2) * properTime c (event c (fun t => x₀ + t • w) a)
          (event c (fun t => x₀ + t • w) b) := by
  have hderiv (t : ℝ) : deriv (fun t : ℝ => x₀ + t • w) t = w := by
    simpa using (((hasDerivAt_id t).smul_const w).const_add x₀).deriv
  have hevent : event c (fun t => x₀ + t • w) b
      = event c (fun t => x₀ + t • w) a + (b - a) • ![c, w 0, w 1, w 2] := by
    funext μ
    fin_cases μ <;> simp [event] <;> ring
  have hnorm : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [hevent, properTime_uniform hc (sub_nonneg.2 hab)]
  simp only [Lagrangian.action, freeParticle, kineticLagrangian, hderiv, hnorm,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The action of uniform motion is `-m c²` times the proper time computed from the coordinates of
the two events in **any** inertial frame. -/
theorem action_freeParticle_uniform_frame {f : FourVector → FourVector}
    (hf : IsInertialFrameChange f) (x₀ w : EuclideanSpace ℝ (Fin 3)) {a b : ℝ} (hab : a ≤ b) :
    (freeParticle m c hm hc).action a b (fun t => x₀ + t • w)
      = -(m * c ^ 2) * properTime c (f (event c (fun t => x₀ + t • w) a))
          (f (event c (fun t => x₀ + t • w) b)) := by
  rw [hf.properTime_eq, action_freeParticle_uniform x₀ w hab]

end PhysicsMath.Relativity.Dynamics
