module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import PhysicsMath.ContinuumMechanics.FromParticles.Postulates
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Newton's third law from pair potentials

If the force between two particles comes from a potential that both see, `V_lk (-r) = V_kl r`, then
action equals reaction. For such forces Newton's third law and the smoothness of the forces need not
be assumed: Newton's second law is enough.

## Physical assumptions
- Pair potentials (`IsPairPotential`), and Newton's second law in the second result.

## Main results
- `IsPairPotential.third_law`: `F_kl = -F_lk`
- `IsPairPotential.isParticleMotion`: all of `IsParticleMotion` from the second law

## References
- J. H. Irving, J. G. Kirkwood, *The statistical mechanical theory of transport processes. IV. The
  equations of hydrodynamics*, J. Chem. Phys. **18** (1950) 817
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.ContinuumMechanics.FromParticles

variable {ι : Type*} {m : ι → ℝ} {X : ι → ℝ → Fin 3 → ℝ} {F : ι → ι → ℝ → Fin 3 → ℝ}
  {V : ι → ι → (Fin 3 → ℝ) → ℝ} {b : VectorField}

/-- **Newton's third law follows from a pair potential.** -/
theorem IsPairPotential.third_law (h : IsPairPotential X F V) (k l : ι) (t : ℝ) :
    F k l t = -F l k t := by
  funext i
  have hd : HasFDerivAt (V l k) (-fderiv ℝ (V k l) (X k t - X l t)) (X l t - X k t) := by
    have h1 : HasFDerivAt (V k l) (fderiv ℝ (V k l) (X k t - X l t)) (-(X l t - X k t)) := by
      rw [neg_sub]
      exact ((h.contDiff k l).differentiable two_ne_zero _).hasFDerivAt
    have h2 := h1.comp (X l t - X k t) (hasFDerivAt_id (𝕜 := ℝ) (X l t - X k t)).neg
    rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at h2
    refine h2.congr_of_eventuallyEq (.of_forall fun r => ?_)
    have := h.symm k l (-r)
    rwa [neg_neg] at this
  rw [Pi.neg_apply, h.force_eq, h.force_eq, partialDeriv, partialDeriv, hd.fderiv,
    _root_.neg_apply, neg_neg]

/-- **For pair potentials the second law is enough**: the third law and the smoothness of the forces
follow. -/
theorem IsPairPotential.isParticleMotion [Fintype ι] (h : IsPairPotential X F V)
    (hm : ∀ k, 0 < m k) (hX : ∀ k, ContDiff ℝ 2 (X k)) (hb : Continuous b)
    (h2 : ∀ k t, m k • deriv (deriv (X k)) t = (∑ l, F k l t) + m k • b (event t (X k t))) :
    IsParticleMotion m X F b where
  mass_pos := hm
  contDiff_position := hX
  contDiff_force k l := by
    refine contDiff_pi.2 fun i => ?_
    have h1 : ContDiff ℝ 1 (partialDeriv i (V k l)) :=
      contDiff_partialDeriv (n := 1) (h.contDiff k l)
    have h3 : ContDiff ℝ 1 fun t => X k t - X l t :=
      ((hX k).sub (hX l)).of_le (by norm_num)
    exact (funext fun t => h.force_eq k l t i) ▸ (h1.comp h3).neg
  continuous_bodyForce := hb
  third_law := h.third_law
  second_law := h2

end PhysicsMath.ContinuumMechanics.FromParticles
