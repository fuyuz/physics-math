module

public import PhysicsMath.CondensedMatter.InteractingElectrons.ExchangeEnergy
public import PhysicsMath.Mathematics.PlancherelSpace
public import PhysicsMath.Mathematics.PolarCoordinatesThree
public import PhysicsMath.Mathematics.YukawaFourier

/-!
# The exchange hole of the electron gas

The one-particle density matrix of one spin state of the Fermi sea is

`γ(r) = ∫_{|k|<k_F} e^{ik·r} d³k/(2π)³ = (k_F³/2π²) · j₁(x)/x`, `x = k_F |r|`,

with `j₁(x)/x = (sin x - x cos x)/x³`. The pair distribution of the Slater determinant with both
spin states, `g(r) = 1 - 2|γ(r)|²/n²`, is `1 - (9/2) (j₁(x)/x)²`. It is `½` at `r = 0`:
electrons of parallel spin avoid each other completely. And the **exchange hole** around an
electron contains exactly one electron, `n ∫ (g(r) - 1) d³r = -1`.

## Physical assumptions
- The state of the gas is the Slater determinant of plane waves (**the approximation of Hartree
  and Fock**), in the limit of large volume, where the momentum sum becomes `V ∫ d³k/(2π)³`.
- The pair distribution of a Slater determinant is `1 - ∑_spins |γ_σ|²/n²`; this is the input
  here, the finite-basis form is the second term of `exchangeForm` in
  `QuantumMechanics/ManyElectrons/HartreeFock.lean`.

## Main definitions
- `gasDensityMatrix k_F r`, `pairDistribution k_F r`

## Main results
- `gasDensityMatrix_eq`, `gasDensityMatrix_zero`
- `pairDistribution_eq`, `pairDistribution_zero`
- `integral_norm_sq_gasDensityMatrix`: Plancherel
- `exchangeHole_contains_one_electron`

## References
- P. A. M. Dirac, *Note on Exchange Phenomena in the Thomas Atom*, Proc. Camb. Philos. Soc. 26,
  376 (1930)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.InteractingElectrons

open MeasureTheory Set Metric FourierTransform
open PhysicsMath.Mathematics
open scoped Real InnerProductSpace

/-- Momentum space, and space. -/
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The **one-particle density matrix** `∫_{|k|<k_F} e^{ik·r} d³k/(2π)³` of one spin state, as a
function of the separation `r`. -/
noncomputable def gasDensityMatrix (kF : ℝ) (r : E₃) : ℂ :=
  (∫ k in ball (0 : E₃) kF, Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℝ))) / (2 * π) ^ 3

theorem gasDensityMatrix_zero {kF : ℝ} : gasDensityMatrix kF 0 = spinDensity kF := by
  simp [gasDensityMatrix, spinDensity]

/-- The average of the plane wave over the directions of `k`. -/
private theorem integral_sphere_planeWave {r : E₃} (hr : r ≠ 0) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ∫ n, Complex.exp (Complex.I * (⟪ρ • WithLp.toLp 2 n, r⟫_ℝ : ℝ)) ∂sphereMeasure 3
      = (4 * π * (Real.sin (ρ * ‖r‖) / (ρ * ‖r‖)) : ℝ) := by
  have R0 : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 hr
  set a : Fin 3 → ℝ := ‖r‖⁻¹ • WithLp.ofLp r with ha
  have unit : a ⬝ᵥ a = 1 := by
    have : WithLp.ofLp r ⬝ᵥ WithLp.ofLp r = ‖r‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    rw [ha, smul_dotProduct, dotProduct_smul, this, smul_eq_mul, smul_eq_mul]
    field_simp
  have h := integral_sphere_cexp unit (t := -(ρ * ‖r‖)) (neg_ne_zero.2 (mul_ne_zero hρ R0))
  have e : ∀ n : Fin 3 → ℝ, Complex.exp (-(Complex.I * ((-(ρ * ‖r‖)) * (n ⬝ᵥ a) : ℝ)))
      = Complex.exp (Complex.I * (⟪ρ • WithLp.toLp 2 n, r⟫_ℝ : ℝ)) := fun n => by
    have i : ⟪ρ • WithLp.toLp 2 n, r⟫_ℝ = ρ * (n ⬝ᵥ WithLp.ofLp r) := by
      rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct_comm]
    rw [i, ha, dotProduct_smul, smul_eq_mul]
    congr 1
    have : (‖r‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 R0
    push_cast
    field_simp
  simp only [e] at h
  rw [h, Real.sin_neg, neg_div_neg_eq]

/-- **The density matrix of the gas**: `(k_F³/2π²) (sin x - x cos x)/x³`, `x = k_F |r|`. -/
theorem gasDensityMatrix_eq {kF : ℝ} (hkF : 0 < kF) {r : E₃} (hr : r ≠ 0) :
    gasDensityMatrix kF r = (kF ^ 3 / (2 * π ^ 2)
      * ((Real.sin (kF * ‖r‖) - kF * ‖r‖ * Real.cos (kF * ‖r‖)) / (kF * ‖r‖) ^ 3) : ℝ) := by
  set R := ‖r‖ with hR
  have R0 : R ≠ 0 := norm_ne_zero_iff.2 hr
  set F : E₃ → ℂ := (ball (0 : E₃) kF).indicator
    fun k => Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℝ)) with hF
  have int : Integrable F := by
    rw [hF, integrable_indicator_iff measurableSet_ball]
    have c : Continuous fun k : E₃ => Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℝ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))
    exact (c.continuousOn.integrableOn_compact (isCompact_closedBall 0 kF)).mono_set
      ball_subset_closedBall
  have polar := integral_eq_integral_Ioi_sphereMeasure int
  have radial : ∀ ρ ∈ Ioi (0 : ℝ), ρ ^ 2 • ∫ n, F (ρ • WithLp.toLp 2 n) ∂sphereMeasure 3
      = (Iio kF).indicator (fun ρ => ((4 * π / R * (ρ * Real.sin (ρ * R)) : ℝ) : ℂ)) ρ := by
    intro ρ hρ
    have mem : ∀ᵐ n ∂sphereMeasure 3, F (ρ • WithLp.toLp 2 n)
        = if ρ < kF then Complex.exp (Complex.I * (⟪ρ • WithLp.toLp 2 n, r⟫_ℝ : ℝ)) else 0 := by
      have sphere : ∀ᵐ n ∂sphereMeasure 3, ‖WithLp.toLp 2 n‖ = 1 := by
        rw [sphereMeasure]
        refine (ae_map_iff measurable_ofLp_sphere.aemeasurable ?_).2 (ae_of_all _ fun n => ?_)
        · exact (isClosed_eq ((PiLp.continuous_toLp 2 _).norm) continuous_const).measurableSet
        · simp
      filter_upwards [sphere] with n hn
      have : ‖ρ • WithLp.toLp 2 n‖ = ρ := by
        rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (le_of_lt hρ)]
      simp only [hF, indicator, mem_ball_zero_iff, this]
    rw [integral_congr_ae mem]
    by_cases h : ρ < kF
    · simp only [ite_eq_left h]
      rw [indicator_of_mem (show ρ ∈ Iio kF from h), integral_sphere_planeWave hr (ne_of_gt hρ),
        Complex.real_smul, ← Complex.ofReal_mul, ← hR]
      congr 1
      have := (ne_of_gt hρ : ρ ≠ 0)
      field_simp
    · simp only [ite_eq_right h, integral_zero, smul_zero]
      rw [indicator_of_notMem (show ρ ∉ Iio kF from h)]
  have value : ∫ ρ in (0 : ℝ)..kF, ρ * Real.sin (ρ * R)
      = (Real.sin (kF * R) - kF * R * Real.cos (kF * R)) / R ^ 2 := by
    have d : ∀ ρ ∈ uIcc 0 kF, HasDerivAt
        (fun ρ => (Real.sin (ρ * R) - ρ * R * Real.cos (ρ * R)) / R ^ 2)
        (ρ * Real.sin (ρ * R)) ρ := by
      intro ρ _
      have l := (hasDerivAt_id ρ).mul_const R
      refine ((l.sin.sub (l.mul l.cos)).div_const (R ^ 2)).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have total : ∫ k in ball (0 : E₃) kF, Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℝ))
      = ((4 * π / R * ((Real.sin (kF * R) - kF * R * Real.cos (kF * R)) / R ^ 2) : ℝ) : ℂ) := by
    rw [← integral_indicator measurableSet_ball, ← hF, polar,
      setIntegral_congr_fun measurableSet_Ioi radial, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hkF.le,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, value]
  rw [gasDensityMatrix, total,
    show ((2 * π : ℂ)) ^ 3 = (((2 * π) ^ 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_div]
  congr 1
  have := Real.pi_ne_zero
  have := hkF.ne'
  field_simp
  ring

/-! ### The pair distribution and the hole -/

/-- The **pair distribution** of the Fermi sea with both spin states:
`1 - 2 |γ(r)|²/n²` with the density `n` of both spin states. -/
noncomputable def pairDistribution (kF : ℝ) (r : E₃) : ℝ :=
  1 - 2 * ‖gasDensityMatrix kF r‖ ^ 2 / (2 * spinDensity kF) ^ 2

/-- **The pair distribution**: `1 - (9/2) ((sin x - x cos x)/x³)²`. -/
theorem pairDistribution_eq {kF : ℝ} (hkF : 0 < kF) {r : E₃} (hr : r ≠ 0) :
    pairDistribution kF r = 1 - 9 / 2
      * ((Real.sin (kF * ‖r‖) - kF * ‖r‖ * Real.cos (kF * ‖r‖)) / (kF * ‖r‖) ^ 3) ^ 2 := by
  rw [pairDistribution, gasDensityMatrix_eq hkF hr, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    spinDensity_eq hkF.le]
  have := Real.pi_ne_zero
  have := hkF.ne'
  field_simp
  ring

/-- **At the same place the pair distribution is `½`**: electrons of parallel spin avoid each
other completely. -/
theorem pairDistribution_zero {kF : ℝ} (hkF : 0 < kF) : pairDistribution kF 0 = 1 / 2 := by
  have : spinDensity kF ≠ 0 := by
    rw [spinDensity_eq hkF.le]
    positivity
  rw [pairDistribution, gasDensityMatrix_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- **Plancherel**: `∫ |γ(r)|² d³r` is the density of the spin state, and the integrand is
integrable. -/
theorem integral_norm_sq_gasDensityMatrix {kF : ℝ} (hkF : 0 < kF) :
    Integrable (fun r => ‖gasDensityMatrix kF r‖ ^ 2) ∧
      ∫ r, ‖gasDensityMatrix kF r‖ ^ 2 = spinDensity kF := by
  set s : Set E₃ := ball 0 (kF / (2 * π)) with hs
  set f : E₃ → ℂ := s.indicator fun _ => 1 with hf
  have h1 : Integrable f :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  have h2 : MemLp f 2 := by
    have : IsFiniteMeasure (volume.restrict s) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact (memLp_indicator_iff_restrict (s := s) measurableSet_ball.nullMeasurableSet).2
      (memLp_const 1)
  have π0 : (0 : ℝ) < 2 * π := by positivity
  have inv : ∀ r, 𝓕⁻ f r = gasDensityMatrix kF r := by
    intro r
    have scale := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E₃)
      (fun ξ => Complex.exp ((2 * π * ⟪ξ, r⟫_ℝ : ℝ) * Complex.I) • f ξ) π0.le
    rw [finrank_euclideanSpace_fin] at scale
    have e : ∀ k : E₃, Complex.exp ((2 * π * ⟪(2 * π)⁻¹ • k, r⟫_ℝ : ℝ) * Complex.I)
          • f ((2 * π)⁻¹ • k)
        = (ball (0 : E₃) kF).indicator
          (fun k => Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℝ))) k := by
      intro k
      have mem : (2 * π)⁻¹ • k ∈ s ↔ k ∈ ball (0 : E₃) kF := by
        rw [hs, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, norm_inv,
          Real.norm_of_nonneg π0.le, inv_mul_eq_div, div_lt_div_iff_of_pos_right π0]
      have ph : 2 * π * ⟪(2 * π)⁻¹ • k, r⟫_ℝ = ⟪k, r⟫_ℝ := by
        rw [real_inner_smul_left, mul_inv_cancel_left₀ π0.ne']
      rw [ph, mul_comm _ Complex.I]
      by_cases h : k ∈ ball (0 : E₃) kF
      · rw [indicator_of_mem h, hf, indicator_of_mem (mem.2 h), smul_eq_mul, mul_one]
      · rw [indicator_of_notMem h, hf, indicator_of_notMem (mt mem.1 h), smul_zero]
    simp only [e] at scale
    rw [integral_indicator measurableSet_ball] at scale
    rw [Real.fourierInv_eq', gasDensityMatrix, scale, Complex.real_smul]
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    congr 2
    ring
  have value : ∫ ξ, ‖f ξ‖ ^ 2 = spinDensity kF := by
    have e : ∀ ξ, ‖f ξ‖ ^ 2 = s.indicator (fun _ => (1 : ℝ)) ξ := fun ξ => by
      by_cases h : ξ ∈ s
      · rw [hf, indicator_of_mem h, indicator_of_mem h, norm_one, one_pow]
      · rw [hf, indicator_of_notMem h, indicator_of_notMem h, norm_zero, zero_pow two_ne_zero]
    simp only [e]
    have V : ∀ a : ℝ, 0 < a →
        volume.real (ball (0 : E₃) a) = a ^ 3 * volume.real (ball (0 : E₃) 1) := fun a ha => by
      rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ ha, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha.le 3), measureReal_def]
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      V _ (div_pos hkF π0), spinDensity, setIntegral_const, smul_eq_mul, mul_one, V _ hkF,
      div_pow]
    ring
  have total := integral_norm_sq_fourierInv_space h1 h2
  simp only [inv] at total
  rw [value] at total
  have pos : 0 < spinDensity kF := by
    rw [spinDensity_eq hkF.le]
    positivity
  exact ⟨.of_integral_ne_zero (total ▸ pos.ne'), total⟩

/-- **The exchange hole contains exactly one electron**: `n ∫ (g(r) - 1) d³r = -1`. -/
theorem exchangeHole_contains_one_electron {kF : ℝ} (hkF : 0 < kF) :
    Integrable (fun r => pairDistribution kF r - 1) ∧
      2 * spinDensity kF * ∫ r, (pairDistribution kF r - 1) = -1 := by
  obtain ⟨int, val⟩ := integral_norm_sq_gasDensityMatrix hkF
  have pos : 0 < spinDensity kF := by
    rw [spinDensity_eq hkF.le]
    positivity
  have e : (fun r => pairDistribution kF r - 1)
      = fun r => -(2 / (2 * spinDensity kF) ^ 2) * ‖gasDensityMatrix kF r‖ ^ 2 := by
    funext r
    rw [pairDistribution]
    ring
  rw [e]
  refine ⟨int.const_mul _, ?_⟩
  rw [integral_const_mul, val]
  have := pos.ne'
  field_simp

end PhysicsMath.CondensedMatter.InteractingElectrons
