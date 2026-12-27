module

public import PhysicsMath.Mathematics.VectorBrownian
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.Postulates

/-!
# The isotropic random force exists

Independent Brownian motions exist in every dimension, so `IsVectorRandomForce` and
`VectorEnsemble` are satisfiable, with an arbitrary distribution of the initial position and
velocity.

## Main results
- `exists_vectorRandomForce`: the vector random force exists for every `d`
- `exists_vectorEnsemble`: an ensemble with any distribution of the initial state

## References
- P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press (2010)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PhysicsMath.Mathematics
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

/-- A vector of independent Brownian motions is a random force. -/
theorem isVectorRandomForce_of_isVectorBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {W : ℝ≥0 → Ω → Fin d → ℝ} (hW : IsVectorBrownian W P) :
    IsVectorRandomForce W P where
  component i :=
    { brownian :=
        { hasLaw := (hW.preBrownian i).hasLaw
          cont := ae_of_all _ fun ω => (continuous_apply i).comp (hW.continuous ω) }
      measurable := fun t => (measurable_pi_apply i).comp (hW.measurable t)
      continuous := fun ω => (continuous_apply i).comp (hW.continuous ω)
      start := fun ω => by rw [hW.start ω]; rfl }
  independent := hW.independent

/-- **The vector random force exists** in every dimension. -/
theorem exists_vectorRandomForce (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → Fin d → ℝ),
      IsProbabilityMeasure P ∧ IsVectorRandomForce W P := by
  obtain ⟨Ω, m, P, W, hP, hW⟩ := exists_vectorBrownian d
  exact ⟨Ω, m, P, W, hP, isVectorRandomForce_of_isVectorBrownian hW⟩

/-- **The postulates are satisfiable**: for every distribution `Q` of the initial position and
velocity there is an ensemble of particles. -/
theorem exists_vectorEnsemble (d : ℕ) (Q : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
    [IsProbabilityMeasure Q] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E : VectorEnsemble P d),
      HasLaw (fun ω => (E.initialPosition ω, E.initialVelocity ω)) Q P := by
  obtain ⟨Ω, _, P, W, hP, hW⟩ := exists_vectorBrownian d
  have hF := isVectorRandomForce_of_isVectorBrownian hW
  have hfst : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  have hF' : IsVectorRandomForce (fun t (ω : Ω × ((Fin d → ℝ) × (Fin d → ℝ))) => W t ω.1)
      (P.prod Q) := by
    refine isVectorRandomForce_of_isVectorBrownian
      { preBrownian := fun i => ?_
        independent := ?_
        measurable := fun t => (hW.measurable t).comp measurable_fst
        continuous := fun ω => hW.continuous ω.1
        start := fun ω => hW.start ω.1 }
    · exact { hasLaw := fun I => ((hW.preBrownian i).hasLaw I).comp hfst.hasLaw }
    · have h := hW.independent
      have hm : ∀ i : Fin d, Measurable fun ω (t : ℝ≥0) => W t ω i := fun i =>
        Measurable.of_eval fun t => (measurable_pi_apply i).comp (hW.measurable t)
      have hm' : ∀ i : Fin d, AEMeasurable
          (fun (ω : Ω × ((Fin d → ℝ) × (Fin d → ℝ))) (t : ℝ≥0) => W t ω.1 i) (P.prod Q) :=
        fun i => ((hm i).comp measurable_fst).aemeasurable
      rw [iIndepFun_iff_map_fun_eq_pi_map hm']
      rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable] at h
      have hmap : ∀ {β : Type} [MeasurableSpace β] (f : Ω → β), Measurable f →
          (P.prod Q).map (fun ω => f ω.1) = P.map f := by
        intro β _ f hf
        rw [show (fun ω : Ω × ((Fin d → ℝ) × (Fin d → ℝ)) => f ω.1) = f ∘ Prod.fst from rfl,
          ← Measure.map_map hf measurable_fst, hfst.map_eq]
      rw [hmap (fun ω i t => W t ω i) (Measurable.of_eval hm), h]
      congr 1
      exact funext fun i => (hmap _ (hm i)).symm
  have hpath : Measurable fun ω t => W t ω := Measurable.of_eval hW.measurable
  have hind : IndepFun (fun ω : Ω × ((Fin d → ℝ) × (Fin d → ℝ)) => (ω.2.1, ω.2.2))
      (fun ω t => W t ω.1) (P.prod Q) := by
    have h : IndepFun (fun ω : Ω × ((Fin d → ℝ) × (Fin d → ℝ)) => fun t => W t ω.1)
        (fun ω => ω.2) (P.prod Q) :=
      indepFun_prod (μ := P) (ν := Q) (X := fun ω t => W t ω) (Y := id) hpath measurable_id
    exact h.symm
  exact ⟨Ω × ((Fin d → ℝ) × (Fin d → ℝ)), inferInstance, P.prod Q,
    { force := fun t ω => W t ω.1
      initialPosition := fun ω => ω.2.1
      initialVelocity := fun ω => ω.2.2
      isRandomForce := hF'
      aemeasurable_initialPosition := (measurable_fst.comp measurable_snd).aemeasurable
      aemeasurable_initialVelocity := (measurable_snd.comp measurable_snd).aemeasurable
      independent := hind }, measurePreserving_snd.hasLaw⟩

end PhysicsMath.StatisticalMechanics.BrownianMotion
