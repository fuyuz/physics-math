module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PhysicsMath.Mathematics.ShearVolume
public import PhysicsMath.StatisticalMechanics.MeanField.ExistenceUniqueness

/-!
# Densities: the phase-space volume and the Vlasov equation for functions

The characteristic flow has the form `x' = v`, `v' = F(t, x)`, so it preserves the volume of phase
space. Hence if the initial distribution has the density `f₀`, the distribution at the time `t` has
the density `f_t` with `f_t(Z_t z) = f₀(z)`. If `f₀` is differentiable and the force is `C¹`, then
`f` satisfies the Vlasov equation at every point,
`∂_t f + v · ∇_x f + (K * ρ_t) · ∇_v f = 0`.

Since the density is only carried along, `∫ G(f_t) dz` does not depend on `t` for **any** function
`G ≥ 0`, and also for signed `G`. In particular the entropy `-∫ f log f` is constant: the Vlasov
equation has no H-theorem, in contrast to the Boltzmann equation.

The volume on phase space is `vol × vol` for an additive Haar measure `vol` on `E`.

## Main results
- `IsCharacteristicFlow.measurePreserving`
- `exists_density`: the distribution keeps a density, and `∫ G(f_t)` is conserved
- `exists_classical_solution`: **the Vlasov equation holds pointwise**

## References
- F. Golse, *On the dynamics of large particle systems in the mean field limit*, arXiv:1301.5494
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology NNReal ENNReal ContDiff

namespace PhysicsMath.StatisticalMechanics.MeanField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {K : E → E} {L : ℝ≥0} {vol : Measure E} [vol.IsAddHaarMeasure]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The characteristic flow is the flow of the vector field of the distribution it carries. -/
theorem IsCharacteristicFlow.isFlow {μ₀ : Measure (E × E)} {Z : ℝ → E × E → E × E}
    (h : IsCharacteristicFlow K μ₀ Z) :
    IsFlow (fun t z => vlasovField K (μ₀.map (Z t)) z) Z :=
  ⟨h.initial, h.hasDerivAt⟩

variable {μ₀ : Measure (E × E)} [IsProbabilityMeasure μ₀] {Z : ℝ → E × E → E × E}

/-- **The characteristic flow preserves the volume of phase space.** -/
theorem IsCharacteristicFlow.measurePreserving (h : IsCharacteristicFlow K μ₀ Z)
    (hK : LipschitzWith L K) (t : ℝ) :
    MeasurePreserving (Z t) (vol.prod vol) (vol.prod vol) := by
  refine measurePreserving_of_separable_flow (F := fun t x => meanForce K (μ₀.map (Z t)) x)
    (L := L) ?_ (fun s => ?_) h.isFlow t
  · simp only [meanForce_map hK.continuous (h.measurable _)]
    exact h.continuous_force hK
  · have : IsProbabilityMeasure (μ₀.map (Z s)) :=
      ⟨by rw [Measure.map_apply (h.measurable s) MeasurableSet.univ]; simp⟩
    exact lipschitzWith_meanForce hK _ ((integrable_map_measure
      measurable_fst.norm.aestronglyMeasurable (h.measurable s).aemeasurable).2
      (h.integrable_norm_fst s))

/-- The characteristic flow at a time `t` is a bijection of phase space, with a continuous
inverse. -/
theorem IsCharacteristicFlow.exists_measurableEquiv (h : IsCharacteristicFlow K μ₀ Z)
    (hK : LipschitzWith L K) (t : ℝ) : ∃ e : E × E ≃ᵐ E × E, ⇑e = Z t := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hbc : Continuous fun p : ℝ × E × E => vlasovField K (μ₀.map (Z p.1)) p.2 := by
    simp only [h.vlasovField_map hK.continuous]
    exact continuous_snd.snd.prodMk
      ((h.continuous_force hK).comp (continuous_fst.prodMk continuous_snd.fst))
  have hb := fun s => h.lipschitzWith_vlasovField hK s
  obtain ⟨Y, hY, hl, hr⟩ := h.isFlow.exists_inverse hbc hb t
  have hYc : Continuous (Y (-t)) := (hY.lipschitzWith (fun s => hb _) (-t)).continuous
  exact ⟨⟨⟨Z t, Y (-t), hl, hr⟩, (h.measurable t), hYc.measurable⟩, rfl⟩

/-- **Densities are carried along the flow**: if `μ₀` has the density `f₀`, then `μ_t` has the
density `f_t` with `f_t(Z_t z) = f₀(z)`, and `∫ G(f_t)` does not depend on `t`, for every
measurable `G ≥ 0` and for every real function `G` (for a real `G` both sides are zero if `G ∘ f₀`
is not integrable). -/
theorem exists_density (hK : LipschitzWith L K) {μ : ℝ → Measure (E × E)}
    [IsProbabilityMeasure (μ 0)] (hμ : IsVlasovSolution K μ) {f₀ : E × E → ℝ≥0∞}
    (hf₀ : Measurable f₀) (h0 : μ 0 = (vol.prod vol).withDensity f₀) :
    ∃ f : ℝ → E × E → ℝ≥0∞, f 0 = f₀ ∧ (∀ t, Measurable (f t)) ∧
      (∀ t, μ t = (vol.prod vol).withDensity (f t)) ∧
      (∀ G : ℝ≥0∞ → ℝ≥0∞, Measurable G → ∀ t,
        ∫⁻ z, G (f t z) ∂vol.prod vol = ∫⁻ z, G (f₀ z) ∂vol.prod vol) ∧
      ∀ G : ℝ≥0∞ → ℝ, ∀ t, ∫ z, G (f t z) ∂vol.prod vol = ∫ z, G (f₀ z) ∂vol.prod vol := by
  obtain ⟨Z, hZ, hZμ⟩ := hμ
  choose e he using fun t => hZ.exists_measurableEquiv hK t
  have hmp : ∀ t, MeasurePreserving (e t) (vol.prod vol) (vol.prod vol) := fun t => by
    rw [he]
    exact hZ.measurePreserving hK t
  have hsymm := fun t => (hmp t).symm (e t)
  refine ⟨fun t => f₀ ∘ (e t).symm, ?_, fun t => hf₀.comp (e t).symm.measurable, fun t => ?_,
    fun G hG t => (hsymm t).lintegral_comp (hG.comp hf₀),
    fun G t => (hsymm t).integral_comp' fun z => G (f₀ z)⟩
  · funext z
    have h1 : (e 0).symm z = z := by
      apply (e 0).injective
      rw [(e 0).apply_symm_apply, he, hZ.initial]
    simp [h1]
  · rw [hZμ t, ← he]
    conv_lhs => rw [h0]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (e t).measurable hs, withDensity_apply _ ((e t).measurable hs),
      withDensity_apply _ hs,
      ← (hmp t).setLIntegral_comp_preimage hs (f := f₀ ∘ (e t).symm)
        (hf₀.comp (e t).symm.measurable)]
    simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]

/-- **The Vlasov equation for densities**: for a `C¹` force and a differentiable initial density,
the density `f` is differentiable and satisfies `∂_t f + v · ∇_x f + (K * ρ_t) · ∇_v f = 0` at
every point of phase space and at all times. -/
theorem exists_classical_solution (hK : LipschitzWith L K) (hK1 : ContDiff ℝ 1 K)
    {μ : ℝ → Measure (E × E)} [IsProbabilityMeasure (μ 0)] (hμ : IsVlasovSolution K μ)
    {f₀ : E × E → ℝ} (hf₀ : Differentiable ℝ f₀)
    (h0 : μ 0 = (vol.prod vol).withDensity fun z => ENNReal.ofReal (f₀ z)) :
    ∃ f : ℝ → E × E → ℝ, f 0 = f₀ ∧
      (∀ t, μ t = (vol.prod vol).withDensity fun z => ENNReal.ofReal (f t z)) ∧
      (∀ t, Differentiable ℝ (f t)) ∧
      ∀ t z, HasDerivAt (fun s => f s z)
        (-(fderiv ℝ (f t) z (z.2, meanForce K (μ t) z.1))) t := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : FiniteDimensional ℝ (E →L[ℝ] E) := ContinuousLinearMap.finiteDimensional
  have : CompleteSpace (E →L[ℝ] E) := FiniteDimensional.completeSpace ℝ (E →L[ℝ] E)
  obtain ⟨Z, hZ, hZμ⟩ := hμ
  choose e he using fun t => hZ.exists_measurableEquiv hK t
  have hmp : ∀ t, MeasurePreserving (e t) (vol.prod vol) (vol.prod vol) := fun t => by
    rw [he]
    exact hZ.measurePreserving hK t
  set f : ℝ → E × E → ℝ := fun t z => f₀ ((e t).symm z) with hf
  have hfZ : ∀ t z, f t (Z t z) = f₀ z := by
    intro t z
    rw [hf, ← he]
    simp
  -- the derivative of the mean force
  have hDK : Continuous (fderiv ℝ K) := hK1.continuous_fderiv one_ne_zero
  have hDKn : ∀ y, ‖fderiv ℝ K y‖ ≤ L := fun y => norm_fderiv_le_of_lipschitz ℝ hK
  have hXm : ∀ t, Measurable fun w => (Z t w).1 := fun t => (hZ.measurable t).fst
  set D : ℝ → E → E →L[ℝ] E := fun t x => ∫ w, fderiv ℝ K (x - (Z t w).1) ∂μ 0 with hD
  have hDm : ∀ t x, AEStronglyMeasurable (fun w => fderiv ℝ K (x - (Z t w).1)) (μ 0) :=
    fun t x => (hDK.measurable.comp (measurable_const.sub (hXm t))).aestronglyMeasurable
  have hForce : ∀ t x, HasFDerivAt (fun x => ∫ w, K (x - (Z t w).1) ∂μ 0) (D t x) x := by
    intro t x
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => (L : ℝ))
      (F' := fun x w => fderiv ℝ K (x - (Z t w).1)) (s := univ) univ_mem
      (Eventually.of_forall fun y => (hK.continuous.measurable.comp
        (measurable_const.sub (hXm t))).aestronglyMeasurable)
      (integrable_force hK (hXm t) (hZ.integrable_norm_fst t) x) (hDm t x)
      (ae_of_all _ fun w y _ => hDKn _) (integrable_const _) (ae_of_all _ fun w y _ => ?_)
    have h1 := ((hK1.differentiable one_ne_zero) (y - (Z t w).1)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const (Z t w).1)
    rwa [ContinuousLinearMap.comp_id] at h1
  have hDc : Continuous fun p : ℝ × E => D p.1 p.2 := by
    refine continuous_of_dominated (bound := fun _ => (L : ℝ)) (fun p => hDm p.1 p.2)
      (fun p => ae_of_all _ fun w => hDKn _) (integrable_const _) (ae_of_all _ fun w => ?_)
    exact hDK.comp (continuous_snd.sub
      (((hZ.isTame hK).continuous_time w).comp continuous_fst).fst)
  set b : ℝ → E × E → E × E := fun t z => vlasovField K ((μ 0).map (Z t)) z with hb
  have hbeq : ∀ t z, b t z = (z.2, ∫ w, K (z.1 - (Z t w).1) ∂μ 0) := fun t z =>
    hZ.vlasovField_map hK.continuous t z
  have hbc : Continuous fun p : ℝ × E × E => b p.1 p.2 := by
    simp only [hbeq]
    exact continuous_snd.snd.prodMk
      ((hZ.continuous_force hK).comp (continuous_fst.prodMk continuous_snd.fst))
  set b' : ℝ → E × E → E × E →L[ℝ] E × E := fun t z =>
    (ContinuousLinearMap.snd ℝ E E).prod ((D t z.1).comp (ContinuousLinearMap.fst ℝ E E)) with hb'
  have hbd : ∀ t z, HasFDerivAt (b t) (b' t z) z := by
    intro t z
    have h1 : b t = fun z => (z.2, ∫ w, K (z.1 - (Z t w).1) ∂μ 0) := funext (hbeq t)
    rw [h1]
    exact hasFDerivAt_snd.prodMk ((hForce t z.1).comp z hasFDerivAt_fst)
  have hb'c : Continuous fun p : ℝ × E × E => b' p.1 p.2 := by
    have h1 : Continuous fun p : ℝ × E × E => D p.1 p.2.1 :=
      hDc.comp (continuous_fst.prodMk continuous_snd.fst)
    have h2 : Continuous fun A : E →L[ℝ] E =>
        (ContinuousLinearMap.snd ℝ E E).prod (A.comp (ContinuousLinearMap.fst ℝ E E)) := by
      have h3 : Continuous fun A : E →L[ℝ] E => A.comp (ContinuousLinearMap.fst ℝ E E) :=
        continuous_id.clm_comp continuous_const
      exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk h3)
    exact h2.comp h1
  have htr := fun t z => IsFlow.hasDerivAt_transport (b := b) (Z := Z) (b' := b') hZ.isFlow hbc
    (fun s => hZ.lipschitzWith_vlasovField hK s) hbd hb'c hf₀ hfZ t z
  refine ⟨f, ?_, fun t => ?_, fun t z => (htr t z).1, fun t z => ?_⟩
  · funext z
    have h1 := hfZ 0 z
    rwa [hZ.initial] at h1
  · rw [hZμ t, ← he]
    conv_lhs => rw [h0]
    have hf₀m : Measurable fun z => ENNReal.ofReal (f₀ z) :=
      hf₀.continuous.measurable.ennreal_ofReal
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (e t).measurable hs, withDensity_apply _ ((e t).measurable hs),
      withDensity_apply _ hs,
      ← (hmp t).setLIntegral_comp_preimage hs (f := fun z => ENNReal.ofReal (f t z))
        (hf₀m.comp (e t).symm.measurable)]
    simp only [hf, MeasurableEquiv.symm_apply_apply]
  · have h := (htr t z).2
    have h1 : b t z = (z.2, meanForce K (μ t) z.1) := by
      rw [hb, hZμ t]
      rfl
    rwa [h1] at h

end PhysicsMath.StatisticalMechanics.MeanField
