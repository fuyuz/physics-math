module

public import PhysicsMath.Mathematics.ComplexNormSqIntegral
public import PhysicsMath.Mathematics.StuartLandau
public import PhysicsMath.Mathematics.TiltedGaussianMoments
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.Equilibrium

/-!
# The field of a laser near threshold: a phase transition far from equilibrium

The complex amplitude `E` of the mode obeys near threshold `E' = (a - b|E|²) E`, with `a`
proportional to the pump above threshold and `b > 0`. Without noise the intensity `|E|²` obeys a
logistic equation; for `a ≤ 0` the field dies out, for `a > 0` it tends to `√(a/b)` with the phase
of the initial field, so that every phase is possible: the symmetry `E → e^{iθ} E` is broken.
With noise the stationary density of `E` is `∝ exp ((a|E|² - b|E|⁴/2)/D)`, the exponential of the
free energy of Landau with the pump in the place of the temperature, and
`g² = ⟨|E|⁴⟩/⟨|E|²⟩²` is exactly `π/2` at threshold; it tends to `2`, thermal light, far below
and to `1`, coherent light, far above.

## Physical assumptions
The equation of the field (`IsFieldSolution`) and the noise are inputs: the fluctuations are those
of a white noise with the diffusion coefficient `D/2` in the real and in the imaginary part, so that
the density of the field obeys the equation of Fokker and Planck, which is that of
Smoluchowski for a particle in the plane (`BrownianMotion/ForceField`). `b, D > 0`.

## Main results
- `IsFieldSolution.norm_sq_eq`: the logistic solution of the intensity
- `IsFieldSolution.tendsto_zero`, `IsFieldSolution.tendsto_of_pos`: **the threshold and the broken
  phase symmetry**; `IsFieldSolution.phase_rotate`
- `fieldDensity_stationary_iff`: the density is stationary exactly for the noise strength above
- `fieldDensity_le`: its maximum is at the deterministic intensity
- `fieldCoherence_eq`, `fieldCoherence_zero`, `tendsto_fieldCoherence_below`,
  `tendsto_fieldCoherence_above`: **the second order coherence**

## Not covered
That every solution of the equation of Fokker and Planck tends to the stationary density; the
derivation of the noise from the quantum theory; the fluctuations of the inversion.

## References
- V. DeGiorgio, M. O. Scully, *Analogy between the Laser Threshold Region and a Second-Order Phase
  Transition*, Phys. Rev. A 2, 1170 (1970)
- R. Graham, H. Haken, *Laserlight — first example of a second-order phase transition far away
  from thermal equilibrium*, Z. Phys. 237, 31 (1970)
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics
  PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped Topology

namespace PhysicsMath.Optics.Lasers

variable {a b D : ℝ}

/-! ### Without noise -/

/-- A solution of `E' = (a - b|E|²) E` for `t ≥ 0`. -/
def IsFieldSolution (a b : ℝ) (E : ℝ → ℂ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt E (((a : ℂ) - b * (‖E t‖ : ℂ) ^ 2) * E t) (Ici 0) t

variable {E : ℝ → ℂ} {t : ℝ}

private theorem cubicField_zero (a b : ℝ) (z : ℂ) :
    cubicField a 0 b z = ((a : ℂ) - b * (‖z‖ : ℂ) ^ 2) * z := by
  rw [cubicField, Complex.ofReal_zero, zero_mul, add_zero, sub_mul]

/-- A solution is the explicit one. -/
theorem IsFieldSolution.eq_cubicSolution (h : IsFieldSolution a b E) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    E t = cubicSolution a 0 b (E 0) t :=
  Mathematics.eq_cubicSolution hb
    (fun s hs => (h s hs).congr_deriv (cubicField_zero a b (E s)).symm) ht

/-- There is a solution for every initial field. -/
theorem exists_isFieldSolution (a : ℝ) (hb : 0 ≤ b) (E₀ : ℂ) :
    ∃ E : ℝ → ℂ, E 0 = E₀ ∧ IsFieldSolution a b E :=
  ⟨cubicSolution a 0 b E₀, cubicSolution_zero, fun t ht => by
    rw [← cubicField_zero]
    exact (hasDerivAt_cubicSolution hb ht).hasDerivWithinAt⟩

/-- **The intensity obeys a logistic equation** with the solution
`|E|² = |E₀|² e^{2at} / (1 + 2b |E₀|² ∫₀ᵗ e^{2as} ds)`. -/
theorem IsFieldSolution.norm_sq_eq (h : IsFieldSolution a b E) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ‖E t‖ ^ 2 = ‖E 0‖ ^ 2 * exp (2 * a * t)
      / (1 + 2 * b * ‖E 0‖ ^ 2 * expSquareIntegral a t) := by
  rw [h.eq_cubicSolution hb ht, norm_sq_cubicSolution hb ht]

/-- The logistic equation `I' = 2 (a - b I) I` of the intensity `I = |E|²`. -/
theorem IsFieldSolution.hasDerivWithinAt_norm_sq (h : IsFieldSolution a b E) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => ‖E t‖ ^ 2) (2 * (a - b * ‖E t‖ ^ 2) * ‖E t‖ ^ 2) (Ici 0) t := by
  refine (h t ht).norm_sq.congr_deriv ?_
  have e : ((a : ℂ) - b * (‖E t‖ : ℂ) ^ 2) * E t = (a - b * ‖E t‖ ^ 2 : ℝ) • E t := by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- **Up to threshold the field dies out.** -/
theorem IsFieldSolution.tendsto_zero (h : IsFieldSolution a b E) (ha : a ≤ 0) (hb : 0 < b) :
    Tendsto E atTop (𝓝 0) := by
  refine (tendsto_cubicSolution_zero (ω := 0) (z₀ := E 0) ha hb).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (h.eq_cubicSolution hb.le ht).symm

/-- **Above threshold the field tends to the amplitude `√(a/b)` with the phase of the initial
field.** -/
theorem IsFieldSolution.tendsto_of_pos (h : IsFieldSolution a b E) (ha : 0 < a) (hb : 0 < b)
    (h0 : E 0 ≠ 0) : Tendsto E atTop (𝓝 ((√(a / b) : ℝ) * (E 0 / (‖E 0‖ : ℝ)))) := by
  have := (tendsto_cubicSolution_cycle (ω := 0) ha hb h0).add_const
    (((√(a / b) : ℝ) : ℂ) * (E 0 / (‖E 0‖ : ℝ)))
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_add_cancel,
    zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (h.eq_cubicSolution hb.le ht).symm

/-- **The equation does not prefer a phase**: with `E` also `e^{iθ} E` is a solution. -/
theorem IsFieldSolution.phase_rotate (h : IsFieldSolution a b E) (θ : ℝ) :
    IsFieldSolution a b fun t => Complex.exp (θ * Complex.I) * E t := fun t ht => by
  refine ((h t ht).const_mul (Complex.exp (θ * Complex.I))).congr_deriv ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  ring

/-! ### With noise -/

/-- The stationary density of the field, `exp ((a|E|² - b|E|⁴/2)/D)`, not normalised. -/
noncomputable def fieldDensity (a b D : ℝ) (z : ℂ) : ℝ :=
  exp ((a * ‖z‖ ^ 2 - b * ‖z‖ ^ 4 / 2) / D)

/-- The potential of the force `(a - b|E|²) E` on the plane, `-(a|E|²/2 - b|E|⁴/4)`. -/
noncomputable def fieldPotential (a b : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  -(a * (x 0 ^ 2 + x 1 ^ 2) / 2 - b * (x 0 ^ 2 + x 1 ^ 2) ^ 2 / 4)

/-- The force `(a - b|E|²) E` for `x = (Re E, Im E)`. -/
def fieldForce (a b : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => (a - b * (x 0 ^ 2 + x 1 ^ 2)) * x i

private theorem contDiff_fieldPotential (a b : ℝ) : ContDiff ℝ 1 (fieldPotential a b) := by
  unfold fieldPotential
  fun_prop

private theorem fieldForce_eq_neg_fderiv (a b : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    fieldForce a b x i = -fderiv ℝ (fieldPotential a b) x (Pi.single i 1) := by
  have h : ∀ j : Fin 2, HasFDerivAt (fun x : Fin 2 → ℝ => x j)
      (ContinuousLinearMap.proj (R := ℝ) j) x := fun j => hasFDerivAt_apply j x
  have hr := ((h 0).pow 2).add ((h 1).pow 2)
  have hU : HasFDerivAt (fieldPotential a b)
      (-((a / 2 - b * (x 0 ^ 2 + x 1 ^ 2) / 2) • ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) 0
        + (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))) x := by
    have e : fieldPotential a b = fun y => -(a / 2 * (y 0 ^ 2 + y 1 ^ 2)
        - b / 4 * (y 0 ^ 2 + y 1 ^ 2) ^ 2) := by
      funext y
      rw [fieldPotential]
      ring
    rw [e]
    refine ((hr.const_mul (a / 2)).sub ((hr.pow 2).const_mul (b / 4))).neg.congr_fderiv ?_
    ext v
    simp
    ring
  rw [hU.fderiv, fieldForce]
  fin_cases i <;> simp <;> ring

private theorem boltzmannWeight_fieldPotential (a b : ℝ) (x : Fin 2 → ℝ) :
    boltzmannWeight (D / 2) (fieldPotential a b) x
      = fieldDensity a b D (x 0 + x 1 * Complex.I) := by
  have h : ‖((x 0 : ℂ) + x 1 * Complex.I)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [boltzmannWeight, fieldDensity, show ‖((x 0 : ℂ) + x 1 * Complex.I)‖ ^ 4
      = (‖((x 0 : ℂ) + x 1 * Complex.I)‖ ^ 2) ^ 2 by ring, h, fieldPotential]
  ring_nf

/-- `a s - b s²/2 ≤ (a + 1)²/(2b) - s`, so that the density falls at least like a Gaussian. -/
private theorem exponent_le (a : ℝ) (hb : 0 < b) (hD : 0 < D) (s : ℝ) :
    (a * s - b * s ^ 2 / 2) / D ≤ (a + 1) ^ 2 / (2 * b) / D + -(s / D) := by
  rw [← sub_eq_add_neg, div_sub_div_same]
  refine div_le_div_of_nonneg_right ?_ hD.le
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (b * s - (a + 1))]

private theorem integrable_boltzmannWeight_fieldPotential (a : ℝ) (hb : 0 < b) (hD : 0 < D) :
    Integrable (boltzmannWeight (D / 2) (fieldPotential a b)) := by
  have h1 : Integrable fun y : ℝ => exp (-(1 / D) * y ^ 2) :=
    integrable_exp_neg_mul_sq (one_div_pos.2 hD)
  have h2 : Integrable fun x : Fin 2 → ℝ => ∏ i, exp (-(1 / D) * x i ^ 2) :=
    Integrable.fintype_prod fun _ => h1
  refine (h2.const_mul (exp ((a + 1) ^ 2 / (2 * b) / D))).mono'
    (contDiff_boltzmannWeight _ (contDiff_fieldPotential a b)).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Fin.prod_univ_two, ← exp_add, ← exp_add, norm_of_nonneg (by
    rw [boltzmannWeight]; positivity), boltzmannWeight, fieldPotential]
  refine exp_le_exp.2 ?_
  have h := exponent_le a hb hD (x 0 ^ 2 + x 1 ^ 2)
  have e1 : -(-(a * (x 0 ^ 2 + x 1 ^ 2) / 2 - b * (x 0 ^ 2 + x 1 ^ 2) ^ 2 / 4)) / (D / 2)
      = (a * (x 0 ^ 2 + x 1 ^ 2) - b * (x 0 ^ 2 + x 1 ^ 2) ^ 2 / 2) / D := by ring
  have e2 : -(1 / D) * x 0 ^ 2 + -(1 / D) * x 1 ^ 2 = -((x 0 ^ 2 + x 1 ^ 2) / D) := by ring
  rw [e1, e2]
  exact h

/-- **The density is the stationary solution of the equation of Fokker and Planck**: `fieldDensity`,
the Boltzmann weight of the potential, is stationary for the noise strength `σ²` exactly if
`σ² = D`. -/
theorem fieldDensity_stationary_iff (a : ℝ) (hb : 0 < b) (hD : 0 < D) (σ : ℝ) :
    (∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x, smoluchowskiGenerator 1 σ (fieldForce a b) φ x
        * fieldDensity a b D (x 0 + x 1 * Complex.I) = 0) ↔ σ ^ 2 = D := by
  have h := integral_smoluchowskiGenerator_boltzmann_eq_zero_iff (d := 2) (T := D / 2) (γ := 1)
    (σ := σ) (contDiff_fieldPotential a b) (fieldForce_eq_neg_fderiv a b) (by positivity)
    one_ne_zero (integrable_boltzmannWeight_fieldPotential a hb hD)
  simp only [boltzmannWeight_fieldPotential] at h
  rw [h, show 2 * (1 : ℝ) * (D / 2) = D by ring]

/-- **The most probable intensity** is that of the noiseless field, `max (a/b) 0`. -/
theorem fieldDensity_le (hb : 0 < b) (hD : 0 < D) {z w : ℂ} (hw : ‖w‖ ^ 2 = max (a / b) 0) :
    fieldDensity a b D z ≤ fieldDensity a b D w := by
  refine exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hD.le)
  have e : ∀ u : ℂ, ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := fun u => by ring
  rw [e, e, hw]
  have hz : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg ha hb.le)]
    have := mul_nonpos_of_nonpos_of_nonneg ha hz
    have := mul_nonneg hb.le (sq_nonneg (‖z‖ ^ 2))
    linarith
  · rw [max_eq_left (div_nonneg ha hb.le)]
    have e2 : a * (a / b) - b * (a / b) ^ 2 / 2 = a ^ 2 / (2 * b) := by
      field_simp
      ring
    rw [e2, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (b * ‖z‖ ^ 2 - a)]

/-! ### The second order coherence -/

/-- The moment `∫ |E|^{2k} p d²E` of the stationary density. -/
noncomputable def fieldMoment (a b D : ℝ) (k : ℕ) : ℝ :=
  ∫ z : ℂ, (‖z‖ ^ 2) ^ k * fieldDensity a b D z

/-- The second order coherence `g² = ⟨|E|⁴⟩/⟨|E|²⟩²` in the stationary state. -/
noncomputable def fieldCoherence (a b D : ℝ) : ℝ :=
  (fieldMoment a b D 2 / fieldMoment a b D 0) / (fieldMoment a b D 1 / fieldMoment a b D 0) ^ 2

private theorem fieldDensity_eq_comp (a b D : ℝ) (k : ℕ) (z : ℂ) :
    (‖z‖ ^ 2) ^ k * fieldDensity a b D z
      = (fun s => s ^ k * exp ((a * s - b * s ^ 2 / 2) / D)) (‖z‖ ^ 2) := by
  simp only [fieldDensity]
  ring_nf

/-- The integrand on the half line of the intensity is that of a cut off Gaussian, in the variable
`u = I √(b/D)`. -/
private theorem intensity_comp (a : ℝ) (hb : 0 < b) (hD : 0 < D) (k : ℕ) (u : ℝ) :
    (√(D / b) * u) ^ k * exp ((a * (√(D / b) * u) - b * (√(D / b) * u) ^ 2 / 2) / D)
      = √(D / b) ^ k * (u ^ k * exp (a / √(b * D) * u - u ^ 2 / 2)) := by
  have hr : √(D / b) ^ 2 = D / b := sq_sqrt (div_nonneg hD.le hb.le)
  have hlin : a * √(D / b) / D = a / √(b * D) := by
    have h1 : √(D / b) * √(b * D) = D := by
      rw [← sqrt_mul (div_nonneg hD.le hb.le), show D / b * (b * D) = D ^ 2 by field_simp,
        sqrt_sq hD.le]
    rw [div_eq_div_iff hD.ne' (sqrt_pos.2 (mul_pos hb hD)).ne', mul_assoc, h1]
  have e : (a * (√(D / b) * u) - b * (√(D / b) * u) ^ 2 / 2) / D
      = a / √(b * D) * u - u ^ 2 / 2 := by
    rw [← hlin, mul_pow, hr]
    have := hb.ne'
    have := hD.ne'
    field_simp
  rw [e, mul_pow, mul_assoc]

/-- The moments of the intensity are integrable. -/
theorem integrable_fieldMoment (a : ℝ) (hb : 0 < b) (hD : 0 < D) (k : ℕ) :
    Integrable fun z : ℂ => (‖z‖ ^ 2) ^ k * fieldDensity a b D z := by
  simp only [fieldDensity_eq_comp]
  rw [integrable_comp_normSq_iff (fun s => s ^ k * exp ((a * s - b * s ^ 2 / 2) / D))]
  have hr : 0 < √(D / b) := sqrt_pos.2 (div_pos hD hb)
  have h := (integrableOn_tilted (a / √(b * D)) k).const_mul (√(D / b) ^ k)
  have h2 : IntegrableOn (fun u => (√(D / b) * u) ^ k
      * exp ((a * (√(D / b) * u) - b * (√(D / b) * u) ^ 2 / 2) / D)) (Ioi 0) :=
    IntegrableOn.congr_fun h (fun u _ => (intensity_comp a hb hD k u).symm) measurableSet_Ioi
  have h3 := (integrableOn_Ioi_comp_mul_left_iff
    (fun s => s ^ k * exp ((a * s - b * s ^ 2 / 2) / D)) 0 hr).1 h2
  rwa [mul_zero] at h3

private theorem fieldMoment_eq (a : ℝ) (hb : 0 < b) (hD : 0 < D) (k : ℕ) :
    fieldMoment a b D k
      = π * (√(D / b) ^ (k + 1) * tiltedMoment (a / √(b * D)) k) := by
  have hr : 0 < √(D / b) := sqrt_pos.2 (div_pos hD hb)
  rw [fieldMoment]
  simp only [fieldDensity_eq_comp]
  rw [integral_comp_normSq (fun s => s ^ k * exp ((a * s - b * s ^ 2 / 2) / D))]
  congr 1
  have h := integral_comp_mul_left_Ioi
    (fun s => s ^ k * exp ((a * s - b * s ^ 2 / 2) / D)) 0 hr
  simp only [intensity_comp a hb hD, mul_zero, smul_eq_mul] at h
  rw [integral_const_mul, ← tiltedMoment.eq_def, eq_inv_mul_iff_mul_eq₀ hr.ne'] at h
  rw [← h, pow_succ', mul_assoc]

/-- **The coherence depends only on `a/√(bD)`**, the distance from threshold in units of the width
of the transition. -/
theorem fieldCoherence_eq (a : ℝ) (hb : 0 < b) (hD : 0 < D) :
    fieldCoherence a b D = tiltedRatio (a / √(b * D)) := by
  have hr : √(D / b) ≠ 0 := (sqrt_pos.2 (div_pos hD hb)).ne'
  have hπ := pi_ne_zero
  rw [fieldCoherence, tiltedRatio, fieldMoment_eq a hb hD, fieldMoment_eq a hb hD,
    fieldMoment_eq a hb hD]
  rcases eq_or_ne (tiltedMoment (a / √(b * D)) 0) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- **At threshold `g² = π/2`.** -/
theorem fieldCoherence_zero (hb : 0 < b) (hD : 0 < D) : fieldCoherence 0 b D = π / 2 := by
  rw [fieldCoherence_eq 0 hb hD, zero_div, tiltedRatio_zero]

/-- **Far above threshold the light is coherent**, `g² → 1`. -/
theorem tendsto_fieldCoherence_above (hb : 0 < b) (hD : 0 < D) :
    Tendsto (fun a => fieldCoherence a b D) atTop (𝓝 1) := by
  simp only [fieldCoherence_eq _ hb hD]
  exact tendsto_tiltedRatio_atTop.comp
    (tendsto_id.atTop_div_const (sqrt_pos.2 (mul_pos hb hD)))

/-- **Far below threshold the light is thermal**, `g² → 2`. -/
theorem tendsto_fieldCoherence_below (hb : 0 < b) (hD : 0 < D) :
    Tendsto (fun a => fieldCoherence a b D) atBot (𝓝 2) := by
  simp only [fieldCoherence_eq _ hb hD]
  exact tendsto_tiltedRatio_atBot.comp
    (tendsto_id.atBot_div_const (sqrt_pos.2 (mul_pos hb hD)))

end PhysicsMath.Optics.Lasers
