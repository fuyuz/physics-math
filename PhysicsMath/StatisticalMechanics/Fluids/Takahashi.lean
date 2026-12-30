module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# No phase transition on a line with nearest-neighbour interaction

Particles on a line whose interaction `u(r)` acts only between neighbours, at a given pressure `p`.
In the ordered positions `0 = x_0 < x_1 < … < x_N` the distances `r_i = x_i - x_{i-1}` are
independent, so that the partition function factorizes,

`Δ_N = ∫ ∏ e^{-β (u(r_i) + p r_i)} dr = (∫₀^∞ e^{-β (u(r) + p r)} dr)^N`

(Takahashi). The free energy per particle `g(p) = -T log ∫₀^∞ e(r) e^{-β p r} dr` is real
analytic for `p > 0`, and its derivative, the mean distance of neighbours, is continuous: the
volume does not jump. This is exact, and it is the absence of a phase transition only for
nearest-neighbour interaction (van Hove's theorem concerns more general short-range forces and is
not proven here).

## Physical assumptions
- The interaction is between nearest neighbours only, and the particles keep their order.
- The Boltzmann factor `e = e^{-β u}` is a bounded measurable function, not zero almost
  everywhere; a hard core is allowed. This is an input that describes the system.
- The state at a given pressure, with the partition function over the distances, is an input.

## Main results
- `isobaricPartitionFunction_eq_pow`
- `analyticOnNhd_isobaricFreeEnergy`: no singularity at any pressure `p > 0`
- `hasDerivAt_isobaricFreeEnergy`, `continuousOn_meanSpacing`: the volume does not jump

## References
- L. Tonks, *The Complete Equation of State of One, Two and Three-Dimensional Gases of Hard
  Elastic Spheres*, Phys. Rev. **50**, 955 (1936)
- L. van Hove, *Sur l'intégrale de configuration pour les systèmes de particules à une
  dimension*, Physica **16**, 137 (1950)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {e : ℝ → ℝ} {β p M T : ℝ} {N : ℕ}

/-- The **isobaric partition function** of `N` distances between neighbours. -/
noncomputable def isobaricPartitionFunction (e : ℝ → ℝ) (β p : ℝ) (N : ℕ) : ℝ :=
  ∫ r : Fin N → ℝ, ∏ i, e (r i) * exp (-(β * p * r i))
    ∂(Measure.pi fun _ => volume.restrict (Ioi 0))

/-- The partition function of one distance. -/
noncomputable def spacingWeight (e : ℝ → ℝ) (β p : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), e r * exp (-(β * p * r))

/-- The free energy per particle at the pressure `p`. -/
noncomputable def isobaricFreeEnergy (e : ℝ → ℝ) (T p : ℝ) : ℝ := -T * log (spacingWeight e T⁻¹ p)

/-- The mean distance of neighbours, the volume per particle. -/
noncomputable def meanSpacing (e : ℝ → ℝ) (β p : ℝ) : ℝ :=
  (∫ r in Ioi (0 : ℝ), r * (e r * exp (-(β * p * r)))) / spacingWeight e β p

/-- **The partition function factorizes.** -/
theorem isobaricPartitionFunction_eq_pow (e : ℝ → ℝ) (β p : ℝ) (N : ℕ) :
    isobaricPartitionFunction e β p N = spacingWeight e β p ^ N := by
  rw [isobaricPartitionFunction, integral_fintype_prod_eq_pow (ι := Fin N)
    (fun r => e r * exp (-(β * p * r))), Fintype.card_fin, spacingWeight]

/-- The free energy per particle of the finite system does not depend on their number. -/
theorem log_isobaricPartitionFunction_div (e : ℝ → ℝ) (T p : ℝ) (hN : N ≠ 0) :
    -T * log (isobaricPartitionFunction e T⁻¹ p N) / N = isobaricFreeEnergy e T p := by
  rw [isobaricPartitionFunction_eq_pow, log_pow, isobaricFreeEnergy, mul_left_comm,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hN)]

/-- The measure `e(r) dr` on the positive distances. -/
private noncomputable def spacingMeasure (e : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun r => ENNReal.ofReal (e r)

private theorem integral_spacingMeasure (he : Measurable e) (h0 : ∀ r, 0 ≤ e r) (f : ℝ → ℝ) :
    ∫ r, f r ∂spacingMeasure e = ∫ r in Ioi (0 : ℝ), e r * f r := by
  rw [spacingMeasure, integral_withDensity_eq_integral_toReal_smul he.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun r => by simp [ENNReal.toReal_ofReal (h0 r)])

private theorem mgf_spacingMeasure (he : Measurable e) (h0 : ∀ r, 0 ≤ e r) (β p : ℝ) :
    mgf id (spacingMeasure e) (-(β * p)) = spacingWeight e β p := by
  rw [mgf, integral_spacingMeasure he h0, spacingWeight]
  simp only [id, neg_mul]

private theorem integrable_spacing (he : Measurable e) (h0 : ∀ r, 0 ≤ e r) (hM : ∀ r, e r ≤ M)
    {t : ℝ} (ht : t < 0) : Integrable (fun r => exp (t * id r)) (spacingMeasure e) := by
  rw [spacingMeasure, integrable_withDensity_iff he.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h := (integrableOn_exp_mul_Ioi ht 0).const_mul M
  refine h.mono' (by fun_prop) (ae_of_all _ fun r => ?_)
  rw [ENNReal.toReal_ofReal (h0 r), norm_mul, Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (h0 r), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM r) (exp_pos _).le

private theorem mem_interior_integrableExpSet (he : Measurable e) (h0 : ∀ r, 0 ≤ e r)
    (hM : ∀ r, e r ≤ M) {t : ℝ} (ht : t < 0) :
    t ∈ interior (integrableExpSet id (spacingMeasure e)) :=
  interior_maximal (fun _ hs => integrable_spacing he h0 hM hs) isOpen_Iio ht

theorem spacingWeight_pos (he : Measurable e) (h0 : ∀ r, 0 ≤ e r) (hM : ∀ r, e r ≤ M)
    (hne : volume (Ioi 0 ∩ Function.support e) ≠ 0) (hβ : 0 < β) (hp : 0 < p) :
    0 < spacingWeight e β p := by
  have hi := integrable_spacing he h0 hM (t := -(β * p)) (neg_neg_of_pos (mul_pos hβ hp))
  have hμ : spacingMeasure e ≠ 0 := by
    intro h
    rw [spacingMeasure, withDensity_eq_zero_iff he.ennreal_ofReal.aemeasurable,
      Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at h
    have h1 : Ioi 0 ∩ Function.support e
        ⊆ {r | ¬(r ∈ Ioi (0 : ℝ) → ENNReal.ofReal (e r) = (0 : ℝ → ENNReal) r)} := fun r hr hc =>
      hr.2 (le_antisymm (ENNReal.ofReal_eq_zero.1 (hc hr.1)) (h0 r))
    exact hne (measure_mono_null h1 (ae_iff.1 h))
  rw [← mgf_spacingMeasure he h0]
  have : NeZero (spacingMeasure e) := ⟨hμ⟩
  exact integral_exp_pos hi

/-- **No phase transition**: the free energy per particle is real analytic at every positive
pressure. -/
theorem analyticOnNhd_isobaricFreeEnergy (he : Measurable e) (h0 : ∀ r, 0 ≤ e r)
    (hM : ∀ r, e r ≤ M) (hne : volume (Ioi 0 ∩ Function.support e) ≠ 0) (hT : 0 < T) :
    AnalyticOnNhd ℝ (isobaricFreeEnergy e T) (Ioi 0) := by
  intro p hp
  have ht : -(T⁻¹ * p) < 0 := neg_neg_of_pos (mul_pos (inv_pos.2 hT) hp)
  have h1 : AnalyticAt ℝ (fun q => mgf id (spacingMeasure e) (-(T⁻¹ * q))) p :=
    (analyticAt_mgf (mem_interior_integrableExpSet he h0 hM ht)).comp
      (f := fun q => -(T⁻¹ * q)) (analyticAt_const.mul analyticAt_id).neg
  simp only [mgf_spacingMeasure he h0] at h1
  exact analyticAt_const.mul
    (h1.log (spacingWeight_pos he h0 hM hne (inv_pos.2 hT) hp))

/-- The derivative of the free energy per particle with respect to the pressure is the mean
distance of neighbours. -/
theorem hasDerivAt_isobaricFreeEnergy (he : Measurable e) (h0 : ∀ r, 0 ≤ e r)
    (hM : ∀ r, e r ≤ M) (hne : volume (Ioi 0 ∩ Function.support e) ≠ 0) (hT : 0 < T)
    (hp : 0 < p) : HasDerivAt (isobaricFreeEnergy e T) (meanSpacing e T⁻¹ p) p := by
  have ht : -(T⁻¹ * p) < 0 := neg_neg_of_pos (mul_pos (inv_pos.2 hT) hp)
  have h1 := (hasDerivAt_mgf (mem_interior_integrableExpSet he h0 hM ht)).comp p
    (((hasDerivAt_id p).const_mul T⁻¹).neg)
  have hf : (mgf id (spacingMeasure e) ∘ (-fun y => T⁻¹ * id y)) = spacingWeight e T⁻¹ :=
    funext fun q => mgf_spacingMeasure he h0 _ _
  rw [hf] at h1
  have h2 := (h1.log (spacingWeight_pos he h0 hM hne (inv_pos.2 hT) hp).ne').const_mul (-T)
  refine h2.congr_deriv ?_
  rw [meanSpacing, integral_spacingMeasure he h0]
  have h3 : ∫ r in Ioi (0 : ℝ), e r * (id r * exp (-(T⁻¹ * p) * id r))
      = ∫ r in Ioi (0 : ℝ), r * (e r * exp (-(T⁻¹ * p * r))) :=
    integral_congr_ae (ae_of_all _ fun r => by simp only [id, neg_mul]; ring)
  rw [h3, mul_one]
  have := hT.ne'
  field_simp
  congr 1
  exact integral_congr_ae (ae_of_all _ fun r => by beta_reduce; rw [mul_comm r p])

/-- **The volume does not jump**: the mean distance of neighbours is a continuous function of the
pressure. -/
theorem continuousOn_meanSpacing (he : Measurable e) (h0 : ∀ r, 0 ≤ e r) (hM : ∀ r, e r ≤ M)
    (hne : volume (Ioi 0 ∩ Function.support e) ≠ 0) (hT : 0 < T) :
    ContinuousOn (meanSpacing e T⁻¹) (Ioi 0) := by
  have h := (analyticOnNhd_isobaricFreeEnergy he h0 hM hne hT).deriv.continuousOn
  exact h.congr fun p hp => ((hasDerivAt_isobaricFreeEnergy he h0 hM hne hT hp).deriv).symm

end PhysicsMath.StatisticalMechanics.Fluids
