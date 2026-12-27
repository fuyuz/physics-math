module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Relativity.Dynamics.Potential

/-!
# Example: a constant force (hyperbolic motion)

In one dimension, the potential `V(x) = -m a x` gives the constant force `m a`. The path
`x(t) = (c²/a) (√(1 + (a t / c)²) - 1)` solves `d/dt (γ m v) = m a`. Its momentum `m a t` grows
without bound while its speed stays below `c`.

## Main results
- `isStationary_hyperbolicMotion`: the path is stationary

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §20
-/

@[expose] public section

open PhysicsMath.ClassicalMechanics.Lagrangian PhysicsMath.ClassicalMechanics.Newtonian
open scoped Gradient

namespace PhysicsMath.Relativity.Dynamics.Examples

/-- A particle of mass `m` with the constant force `m a`. -/
noncomputable def constantForce (m a : ℝ) (hm : 0 < m) : ConservativeSystem ℝ :=
  .ofDifferentiable m hm (fun x => -(m * a * x)) (by fun_prop)

/-- The potential of a constant force is `C²`. -/
theorem contDiffOn_constantForce (m a : ℝ) (hm : 0 < m) :
    ContDiffOn ℝ 2 (constantForce m a hm).potential (constantForce m a hm).domain :=
  (contDiff_const.mul contDiff_id).neg.contDiffOn

/-- Hyperbolic motion, starting at rest at the origin. -/
noncomputable def hyperbolicMotion (c a t : ℝ) : ℝ := c ^ 2 / a * (√(1 + (a * t / c) ^ 2) - 1)

/-- Hyperbolic motion makes the action of the particle with a constant force stationary. -/
theorem isStationary_hyperbolicMotion {m c a : ℝ} (hm : 0 < m) (hc : 0 < c) (ha : a ≠ 0) :
    IsStationary (inPotential (constantForce m a hm) c hc (contDiffOn_constantForce m a hm))
      (hyperbolicMotion c a) := by
  have hpos (t : ℝ) : 0 < 1 + (a * t / c) ^ 2 := by positivity
  have hderiv : deriv (hyperbolicMotion c a) = fun t => a * t / √(1 + (a * t / c) ^ 2) := by
    funext t
    have hr : √(1 + (a * t / c) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hpos t)).ne'
    have hu : HasDerivAt (fun t => a * t / c) (a / c) t := by
      simpa using ((hasDerivAt_id t).const_mul a).div_const c
    have h := ((((hu.pow 2).const_add 1).sqrt (hpos t).ne').sub_const 1).const_mul (c ^ 2 / a)
    refine h.deriv.trans ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring_nf
    field_simp
  -- `γ = √(1 + (a t / c)²)` along the path
  have hsub (t : ℝ) : 1 - ‖deriv (hyperbolicMotion c a) t‖ ^ 2 / c ^ 2
      = (√(1 + (a * t / c) ^ 2))⁻¹ ^ 2 := by
    have h : c ^ 2 + (a * t) ^ 2 ≠ 0 := by positivity
    rw [hderiv, Real.norm_eq_abs, sq_abs, div_pow, inv_pow, Real.sq_sqrt (hpos t).le]
    field_simp
    ring
  have hlt (t : ℝ) : ‖deriv (hyperbolicMotion c a) t‖ < c := by
    have h : 0 < 1 - ‖deriv (hyperbolicMotion c a) t‖ ^ 2 / c ^ 2 := by
      rw [hsub]
      exact pow_pos (inv_pos.2 (Real.sqrt_pos.2 (hpos t))) 2
    rw [sub_pos, div_lt_one (pow_pos hc 2)] at h
    exact lt_of_pow_lt_pow_left₀ 2 hc.le h
  have hmom : (fun s => relativisticMomentum m c (deriv (hyperbolicMotion c a) s))
      = fun s => m * a * s := by
    funext s
    have hr : √(1 + (a * s / c) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hpos s)).ne'
    rw [relativisticMomentum, gamma_eq, hsub,
      Real.sqrt_sq (inv_nonneg.2 (Real.sqrt_nonneg _)), hderiv, smul_eq_mul]
    field_simp
  refine isStationary_inPotential_iff.2 ⟨?_, fun _ => Set.mem_univ _, hlt, fun t => ?_⟩
  · exact contDiff_const.mul (((contDiff_const.add
      (((contDiff_const.mul contDiff_id).div_const c).pow 2)).sqrt
        fun t => (hpos t).ne').sub contDiff_const)
  · have hforce : (constantForce m a hm).force (hyperbolicMotion c a t) = m * a := by
      have hV : HasDerivAt (fun x => -(m * a * x)) (-(m * a)) (hyperbolicMotion c a t) := by
        simpa using ((hasDerivAt_id (hyperbolicMotion c a t)).const_mul (m * a)).fun_neg
      change -∇ (fun x => -(m * a * x)) (hyperbolicMotion c a t) = m * a
      rw [hV.hasGradientAt'.gradient, neg_neg]
    change HasDerivAt (fun s => relativisticMomentum m c (deriv (hyperbolicMotion c a) s)) _ t
    rw [hmom, hforce]
    simpa using (hasDerivAt_id t).const_mul (m * a)

end PhysicsMath.Relativity.Dynamics.Examples
