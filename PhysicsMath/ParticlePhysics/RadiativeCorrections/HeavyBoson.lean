module

public import PhysicsMath.ParticlePhysics.RadiativeCorrections.Schwinger

/-!
# A heavy boson and the magnetic moment

The diagram of `Vertex.lean` with a mass `M` of the exchanged boson, at vanishing momentum
transfer, changes the form factor of the magnetic moment by

`a(M) = (α/2π) ∫₀¹ 2z (1-z)² m² / ((1-z)² m² + z M²) dz`.

It is positive, decreases strictly with `M`, and `a(M) M² → α m²/(3π)`. So an unknown heavy boson
changes the moment of a heavy fermion more than that of a light one, by the factor `(m₁/m₂)²`:
about `43 000` for the muon and the electron.

## Physical assumptions
Those of `Vertex.lean`. A vector boson is described here by the propagator of the photon with a
mass `M` and the same vector coupling; the couplings and propagators of the weak bosons are not
covered.

## Main results
- `pauliFormFactor_zero_eq_integral`
- `pauliFormFactor_zero_pos`, `strictAntiOn_pauliFormFactor_zero`
- `tendsto_pauliFormFactor_mul_sq`: `a(M) M² → α m²/(3π)`
- `tendsto_pauliFormFactor_ratio`: `a₁(M)/a₂(M) → (m₁/m₂)²`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §6.3
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.RadiativeCorrections

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Real Topology

/-- The integrand of `a(M)`: `2z (1-z)² m² / ((1-z)² m² + z M²)`. -/
noncomputable def heavyBosonIntegrand (m M z : ℝ) : ℝ :=
  2 * z * (1 - z) ^ 2 * m ^ 2 / ((1 - z) ^ 2 * m ^ 2 + z * M ^ 2)

private theorem heavyDenom_pos {m z : ℝ} (hm : m ≠ 0) (M : ℝ) (h0 : 0 ≤ z) (h1 : z < 1) :
    0 < (1 - z) ^ 2 * m ^ 2 + z * M ^ 2 :=
  add_pos_of_pos_of_nonneg (mul_pos (pow_pos (sub_pos.2 h1) 2) (by positivity))
    (mul_nonneg h0 (sq_nonneg M))

private theorem heavyBosonIntegrand_nonneg (m M : ℝ) {z : ℝ} (h0 : 0 ≤ z) :
    0 ≤ heavyBosonIntegrand m M z :=
  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h0) (sq_nonneg _)) (sq_nonneg _))
    (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg h0 (sq_nonneg _)))

private theorem heavyBosonIntegrand_le (m M : ℝ) {z : ℝ} (h0 : 0 ≤ z) :
    heavyBosonIntegrand m M z ≤ 2 * z := by
  have h1 : 0 ≤ (1 - z) ^ 2 * m ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine div_le_of_le_mul₀ (add_nonneg h1 (mul_nonneg h0 (sq_nonneg _)))
    (mul_nonneg zero_le_two h0) ?_
  have h2 := mul_nonneg (mul_nonneg zero_le_two h0) (mul_nonneg h0 (sq_nonneg M))
  nlinarith

private theorem intervalIntegrable_heavyBosonIntegrand (m M : ℝ) :
    IntervalIntegrable (heavyBosonIntegrand m M) volume 0 1 := by
  refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun' ?_ ?_
  · exact (by unfold heavyBosonIntegrand; fun_prop :
      Measurable (heavyBosonIntegrand m M)).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Real.norm_of_nonneg (heavyBosonIntegrand_nonneg m M hz.1.le)]
    exact (heavyBosonIntegrand_le m M hz.1.le).trans (by linarith [hz.2])

/-- **`a(M)`** as an integral over one Feynman parameter. -/
theorem pauliFormFactor_zero_eq_integral (α M : ℝ) {m : ℝ} (hm : m ≠ 0) :
    pauliFormFactor α m M 0 = α / (2 * π) * ∫ z in (0 : ℝ)..1, heavyBosonIntegrand m M z := by
  rw [pauliFormFactor, setIntegral_unitTriangle (integrableOn_pauliFormFactor hm M le_rfl)]
  congr 1
  refine intervalIntegral.integral_congr fun z _ => ?_
  have e : ∀ y : ℝ, 2 * m ^ 2 * z * (1 - z) * (feynmanMass m M 0 y z)⁻¹
      = 2 * m ^ 2 * z * (1 - z) * ((1 - z) ^ 2 * m ^ 2 + z * M ^ 2)⁻¹ := by
    intro y
    have : feynmanMass m M 0 y z = (1 - z) ^ 2 * m ^ 2 + z * M ^ 2 := by
      unfold feynmanMass
      ring
    rw [this]
  simp only [e]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, heavyBosonIntegrand,
    div_eq_mul_inv]
  ring

/-- A heavy boson increases the form factor: `a(M) > 0`. -/
theorem pauliFormFactor_zero_pos {α m : ℝ} (hα : 0 < α) (hm : m ≠ 0) (M : ℝ) :
    0 < pauliFormFactor α m M 0 := by
  rw [pauliFormFactor_zero_eq_integral α M hm]
  refine mul_pos (div_pos hα (by positivity)) ?_
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_heavyBosonIntegrand m M) (fun z hz => ?_) zero_lt_one
  refine div_pos ?_ (heavyDenom_pos hm M hz.1.le hz.2)
  exact mul_pos (mul_pos (mul_pos two_pos hz.1) (pow_pos (sub_pos.2 hz.2) 2)) (by positivity)

/-- **`a(M)` decreases strictly** with the mass of the boson. -/
theorem strictAntiOn_pauliFormFactor_zero {α m : ℝ} (hα : 0 < α) (hm : m ≠ 0) :
    StrictAntiOn (fun M => pauliFormFactor α m M 0) (Ici 0) := by
  intro M hM M' _ hlt
  simp only [pauliFormFactor_zero_eq_integral α _ hm]
  refine mul_lt_mul_of_pos_left (sub_pos.1 ?_) (div_pos hα (by positivity))
  have hi := intervalIntegrable_heavyBosonIntegrand m
  rw [← intervalIntegral.integral_sub (hi M) (hi M')]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((hi M).sub (hi M'))
    (fun z hz => sub_pos.2 ?_) zero_lt_one
  have hsq : M ^ 2 < M' ^ 2 := pow_lt_pow_left₀ hlt hM two_ne_zero
  refine div_lt_div_of_pos_left ?_ (heavyDenom_pos hm M hz.1.le hz.2) ?_
  · exact mul_pos (mul_pos (mul_pos two_pos hz.1) (pow_pos (sub_pos.2 hz.2) 2)) (by positivity)
  · exact add_lt_add_right (mul_lt_mul_of_pos_left hsq hz.1) _

/-- **A very heavy boson**: `a(M) M² → α m²/(3π)`. -/
theorem tendsto_pauliFormFactor_mul_sq (α : ℝ) {m : ℝ} (hm : m ≠ 0) :
    Tendsto (fun M => pauliFormFactor α m M 0 * M ^ 2) atTop (𝓝 (α * m ^ 2 / (3 * π))) := by
  have h : Tendsto (fun M => ∫ z in (0 : ℝ)..1, heavyBosonIntegrand m M z * M ^ 2) atTop
      (𝓝 (∫ z in (0 : ℝ)..1, 2 * m ^ 2 * (1 - z) ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun z => 2 * m ^ 2 * (1 - z) ^ 2) (Eventually.of_forall fun M => ?_)
      (Eventually.of_forall fun M => ae_of_all _ fun z hz => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (ae_of_all _ fun z hz => ?_)
    · exact (by unfold heavyBosonIntegrand; fun_prop :
        Measurable fun z => heavyBosonIntegrand m M z * M ^ 2).aestronglyMeasurable
    · rw [uIoc_of_le zero_le_one] at hz
      have h1 : 0 ≤ (1 - z) ^ 2 * m ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hD : 0 ≤ (1 - z) ^ 2 * m ^ 2 + z * M ^ 2 :=
        add_nonneg h1 (mul_nonneg hz.1.le (sq_nonneg _))
      rw [Real.norm_of_nonneg (mul_nonneg (heavyBosonIntegrand_nonneg m M hz.1.le)
        (sq_nonneg _)), heavyBosonIntegrand, div_mul_eq_mul_div]
      refine div_le_of_le_mul₀ hD (by positivity) ?_
      have h2 := mul_nonneg (mul_nonneg zero_le_two h1) h1
      nlinarith
    · rw [uIoc_of_le zero_le_one] at hz
      have hlim : Tendsto (fun M : ℝ => (1 - z) ^ 2 * m ^ 2 * (M ^ 2)⁻¹ + z) atTop (𝓝 z) := by
        have := ((tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop.const_mul
          ((1 - z) ^ 2 * m ^ 2)).add_const z
        rwa [mul_zero, zero_add] at this
      have h2 := (hlim.inv₀ hz.1.ne').const_mul (2 * z * (1 - z) ^ 2 * m ^ 2)
      have e : 2 * z * (1 - z) ^ 2 * m ^ 2 * z⁻¹ = 2 * m ^ 2 * (1 - z) ^ 2 := by
        have := hz.1.ne'
        field_simp
      rw [e] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      have hM2 : (M ^ 2) ≠ 0 := pow_ne_zero 2 hM.ne'
      have e' : (1 - z) ^ 2 * m ^ 2 * (M ^ 2)⁻¹ + z
          = ((1 - z) ^ 2 * m ^ 2 + z * M ^ 2) / M ^ 2 := by
        field_simp
      rw [heavyBosonIntegrand, e', inv_div]
      ring
  have hval : ∫ z in (0 : ℝ)..1, 2 * m ^ 2 * (1 - z) ^ 2 = 2 * m ^ 2 / 3 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ 2), integral_pow]
    norm_num
    ring
  rw [hval] at h
  have h' := h.const_mul (α / (2 * π))
  have e : α / (2 * π) * (2 * m ^ 2 / 3) = α * m ^ 2 / (3 * π) := by
    field_simp
  rw [e] at h'
  refine h'.congr fun M => ?_
  rw [pauliFormFactor_zero_eq_integral α M hm, intervalIntegral.integral_mul_const, mul_assoc]

/-- **The heavier the fermion, the more it feels a heavy boson**: the ratio of the changes for two
fermions of masses `m₁`, `m₂` tends to `(m₁/m₂)²`. -/
theorem tendsto_pauliFormFactor_ratio {α m₁ m₂ : ℝ} (hα : α ≠ 0) (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) :
    Tendsto (fun M => pauliFormFactor α m₁ M 0 / pauliFormFactor α m₂ M 0) atTop
      (𝓝 ((m₁ / m₂) ^ 2)) := by
  have hc : α * m₂ ^ 2 / (3 * π) ≠ 0 :=
    div_ne_zero (mul_ne_zero hα (pow_ne_zero 2 h₂)) (by positivity)
  have h := (tendsto_pauliFormFactor_mul_sq α h₁).div (tendsto_pauliFormFactor_mul_sq α h₂) hc
  have e : α * m₁ ^ 2 / (3 * π) / (α * m₂ ^ 2 / (3 * π)) = (m₁ / m₂) ^ 2 := by
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact mul_div_mul_right _ _ (pow_ne_zero 2 hM.ne')

end PhysicsMath.ParticlePhysics.RadiativeCorrections
