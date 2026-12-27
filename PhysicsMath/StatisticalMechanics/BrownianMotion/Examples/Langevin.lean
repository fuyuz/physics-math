module

public import Mathlib.Probability.Independence.Basic
public import PhysicsMath.Mathematics.BrownianMotionExistence
public import PhysicsMath.StatisticalMechanics.BrownianMotion.FluctuationDissipation

/-!
# The postulates of Brownian motion are satisfiable

Brownian motion exists (`Mathematics/BrownianMotionExistence.lean`). On the product with any
distribution of initial velocities it gives an ensemble that satisfies all postulates. In
particular there is an ensemble in equilibrium.

## Main results
- `exists_ensemble`: for every distribution of the initial velocity there is an ensemble
- `exists_equilibrium_ensemble`: there is an ensemble whose velocity has the Maxwell distribution
  at all times, for a particle with `σ² = 2γT`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PhysicsMath.Mathematics
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

/-- **The postulates are satisfiable**: for every distribution `Q` of the initial velocity there is
an ensemble of particles that start at `0`. -/
theorem exists_ensemble (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E : Ensemble P),
      HasLaw E.initialVelocity Q P ∧ ∀ ω, E.initialPosition ω = 0 := by
  obtain ⟨Ω, _, P, B, hP, hB, hm, hc, h0⟩ := exists_brownian
  have hfst : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  have hbrown : IsBrownianReal (fun t (ω : Ω × ℝ) => B t ω.1) (P.prod Q) :=
    { hasLaw := fun I => (hB.toIsPreBrownianReal.hasLaw I).comp hfst.hasLaw
      cont := ae_of_all _ fun ω => hc ω.1 }
  have hpath : Measurable fun ω t => B t ω := Measurable.of_eval hm
  have hind : IndepFun (fun ω : Ω × ℝ => ((0 : ℝ), ω.2)) (fun ω t => B t ω.1) (P.prod Q) := by
    have h : IndepFun (fun ω : Ω × ℝ => fun t => B t ω.1) (fun ω => ((0 : ℝ), ω.2))
        (P.prod Q) :=
      indepFun_prod (μ := P) (ν := Q) (X := fun ω t => B t ω) (Y := fun v => ((0 : ℝ), v))
        hpath (by fun_prop)
    exact h.symm
  exact ⟨Ω × ℝ, inferInstance, P.prod Q,
    { force := fun t ω => B t ω.1
      initialPosition := fun _ => 0
      initialVelocity := Prod.snd
      isRandomForce :=
        { brownian := hbrown
          measurable := fun t => (hm t).comp measurable_fst
          continuous := fun ω => hc ω.1
          start := fun ω => h0 ω.1 }
      aemeasurable_initialPosition := aemeasurable_const
      aemeasurable_initialVelocity := measurable_snd.aemeasurable
      independent := hind },
    measurePreserving_snd.hasLaw, fun _ => rfl⟩

/-- There is an ensemble in equilibrium: the velocity has the Maxwell distribution at temperature
`T` at all times. -/
theorem exists_equilibrium_ensemble (S : Particle) {T : ℝ} (hT : 0 ≤ T)
    (hσ : S.noise ^ 2 = 2 * S.friction * T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E : Ensemble P),
      ∀ t, 0 ≤ t → HasLaw (E.velocity S 0 t) (maxwell T S.mass) P := by
  have : IsProbabilityMeasure (maxwell T S.mass) := by
    unfold maxwell
    infer_instance
  obtain ⟨Ω, mΩ, P, E, h, -⟩ := exists_ensemble (maxwell T S.mass)
  exact ⟨Ω, mΩ, P, E, (E.maxwell_stationary_iff S hT h).2 hσ⟩

/-- A particle of unit mass and friction in a fluid of unit temperature. -/
noncomputable def unitParticle : Particle where
  mass := 1
  friction := 1
  noise := √2
  mass_pos := one_pos
  friction_pos := one_pos

example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E : Ensemble P),
    ∀ t, 0 ≤ t → HasLaw (E.velocity unitParticle 0 t) (maxwell 1 unitParticle.mass) P :=
  exists_equilibrium_ensemble unitParticle zero_le_one (by
    simp [unitParticle, Real.sq_sqrt zero_le_two])

end PhysicsMath.StatisticalMechanics.BrownianMotion
