module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.StatisticalMechanics.Fluids.LargeVolume

/-!
# Second virial coefficients in three dimensions

`B₂ = -½ ∫ (exp (-β u) - 1) d³x` for hard spheres, for the square well and for a hard core with a
weak attraction. Temperatures `T > 0`, with `k_B = 1`. These are values of the integral that
defines `B₂`; the expansion of the pressure with this coefficient is proved for repulsive
interactions only (`LargeVolume.lean`), so here the square well and the attraction are covered as
values of the coefficient, not as a statement about the pressure.

## Physical assumptions
The pair potentials (inputs that describe the system).

## Main results
- `secondVirialCoefficient_hardSphere`: `B₂ = 2πσ³/3`, four times the volume of a sphere of
  diameter `σ`
- `secondVirialCoefficient_squareWell`: `B₂ = (2πσ³/3)(1 - (λ³ - 1)(e^{ε/T} - 1))`
- `strictMonoOn_squareWell`, `squareWell_eq_zero_iff`: it increases with `T` and vanishes at
  exactly one temperature, **Boyle's temperature**
- `abs_secondVirialCoefficient_softCore_sub_le`: `B₂ = b - a/T + O(1/T²)` with the coefficients
  of van der Waals, `b = 2πσ³/3` and `a = -½ ∫_{|x| ≥ σ} w`

## References
- J. E. Mayer, *The Statistical Mechanics of Condensing Systems. I*, J. Chem. Phys. **5**, 67
  (1937)
-/

@[expose] public section

open MeasureTheory Real Set Metric

namespace PhysicsMath.StatisticalMechanics.Fluids

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

private theorem real_volume_ball (σ : ℝ) (hσ : 0 ≤ σ) :
    volume.real (ball (0 : E₃) σ) = 4 / 3 * π * σ ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hσ, ENNReal.toReal_ofReal (by positivity)]
  ring

/-! ### Hard spheres -/

/-- The Boltzmann factor of hard spheres of diameter `σ`: `0` if the centres are closer than `σ`,
and `1` otherwise. -/
noncomputable def hardSphereFactor {E : Type*} [Norm E] (σ : ℝ) (t : E) : ℝ :=
  if ‖t‖ < σ then 0 else 1

theorem hardSphereFactor_sub_one (σ : ℝ) :
    (fun t : E₃ => hardSphereFactor σ t - 1) = (ball 0 σ).indicator fun _ => -1 := by
  funext t
  by_cases h : ‖t‖ < σ <;> simp [hardSphereFactor, h]

/-- Hard spheres are a repulsive interaction. -/
theorem isRepulsive_hardSphereFactor (σ : ℝ) :
    IsRepulsive (hardSphereFactor (E := E₃) σ) where
  measurable := Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    measurable_const measurable_const
  nonneg t := by unfold hardSphereFactor; split <;> norm_num
  le_one t := by unfold hardSphereFactor; split <;> norm_num
  even t := by simp only [hardSphereFactor, norm_neg]
  integrable := by
    rw [hardSphereFactor_sub_one]
    exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

/-- **Hard spheres**: `B₂ = 2πσ³/3`. -/
theorem secondVirialCoefficient_hardSphere {σ : ℝ} (hσ : 0 ≤ σ) :
    secondVirialCoefficient (hardSphereFactor (E := E₃) σ) = 2 * π * σ ^ 3 / 3 := by
  rw [secondVirialCoefficient, hardSphereFactor_sub_one,
    integral_indicator_const _ measurableSet_ball, real_volume_ball σ hσ, smul_eq_mul]
  ring

/-! ### The square well -/

/-- The Boltzmann factor of the **square well**: a hard core of diameter `σ` and an attraction of
depth `ε` up to the distance `range σ`, at temperature `T`. -/
noncomputable def squareWellFactor (σ range ε T : ℝ) (t : E₃) : ℝ :=
  if ‖t‖ < σ then 0 else if ‖t‖ < range * σ then exp (ε / T) else 1

/-- **The square well**: `B₂ = (2πσ³/3) (1 - (λ³ - 1)(e^{ε/T} - 1))`, where `λ` is the range in
units of `σ`. -/
theorem secondVirialCoefficient_squareWell {σ range : ℝ} (hσ : 0 ≤ σ) (hr : 1 ≤ range)
    (ε T : ℝ) :
    secondVirialCoefficient (squareWellFactor σ range ε T)
      = 2 * π * σ ^ 3 / 3 * (1 - (range ^ 3 - 1) * (exp (ε / T) - 1)) := by
  have hsub : ball (0 : E₃) σ ⊆ ball 0 (range * σ) :=
    ball_subset_ball (le_mul_of_one_le_left hσ hr)
  have hsplit : (fun t : E₃ => squareWellFactor σ range ε T t - 1)
      = fun t => (ball (0 : E₃) σ).indicator (fun _ => -1) t
        + (ball 0 (range * σ) \ ball 0 σ).indicator (fun _ => exp (ε / T) - 1) t := by
    funext t
    by_cases h1 : ‖t‖ < σ
    · simp [squareWellFactor, h1]
    · by_cases h2 : ‖t‖ < range * σ <;> simp [squareWellFactor, h1, h2]
  have hm : MeasurableSet (ball (0 : E₃) (range * σ) \ ball 0 σ) :=
    measurableSet_ball.diff measurableSet_ball
  have hfin : volume (ball (0 : E₃) (range * σ) \ ball 0 σ) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne
  rw [secondVirialCoefficient, hsplit, integral_add
      ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)
      ((integrableOn_const hfin).integrable_indicator hm),
    integral_indicator_const _ measurableSet_ball, integral_indicator_const _ hm,
    measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
    real_volume_ball σ hσ, real_volume_ball _ (mul_nonneg (zero_le_one.trans hr) hσ),
    smul_eq_mul, smul_eq_mul]
  ring

/-- **The coefficient of the square well increases with the temperature.** -/
theorem strictMonoOn_squareWell {σ range ε : ℝ} (hσ : 0 < σ) (hr : 1 < range) (hε : 0 < ε) :
    StrictMonoOn (fun T => secondVirialCoefficient (squareWellFactor σ range ε T)) (Ioi 0) := by
  intro T1 h1 T2 _ h12
  simp only [secondVirialCoefficient_squareWell hσ.le hr.le]
  have h3 : exp (ε / T2) < exp (ε / T1) := exp_lt_exp.2 (div_lt_div_of_pos_left hε h1 h12)
  have h4 : 0 < range ^ 3 - 1 := sub_pos.2 (one_lt_pow₀ hr three_ne_zero)
  have h5 : 0 < 2 * π * σ ^ 3 / 3 := by positivity
  exact mul_lt_mul_of_pos_left (by nlinarith) h5

/-- **Boyle's temperature** of the square well: `B₂` vanishes at exactly one temperature,
`T = ε/log (λ³/(λ³ - 1))`. -/
theorem squareWell_eq_zero_iff {σ range ε T : ℝ} (hσ : 0 < σ) (hr : 1 < range) (hε : 0 < ε)
    (hT : 0 < T) :
    secondVirialCoefficient (squareWellFactor σ range ε T) = 0
      ↔ T = ε / log (range ^ 3 / (range ^ 3 - 1)) := by
  have h4 : 0 < range ^ 3 - 1 := sub_pos.2 (one_lt_pow₀ hr three_ne_zero)
  have h5 : 2 * π * σ ^ 3 / 3 ≠ 0 := (by positivity : 0 < 2 * π * σ ^ 3 / 3).ne'
  set q := range ^ 3 / (range ^ 3 - 1) with hq
  have hq1 : 1 < q := (one_lt_div h4).2 (sub_lt_self _ one_pos)
  have hl : 0 < log q := log_pos hq1
  have h6 : (range ^ 3 - 1) * (q - 1) = 1 := by
    rw [hq]; field_simp; ring
  rw [secondVirialCoefficient_squareWell hσ.le hr.le, mul_eq_zero, or_iff_right h5, sub_eq_zero]
  have h7 : 1 = (range ^ 3 - 1) * (exp (ε / T) - 1) ↔ exp (ε / T) = q := by
    constructor
    · intro h
      have := mul_left_cancel₀ h4.ne' (h6.trans h)
      linarith
    · intro h
      rw [h, h6]
  rw [h7]
  constructor
  · intro h
    have : ε / T = log q := by rw [← h, log_exp]
    rw [← this]
    field_simp
  · intro h
    have : ε / T = log q := by rw [h]; field_simp
    rw [this, exp_log (zero_lt_one.trans hq1)]

/-! ### A hard core with a weak attraction -/

/-- The Boltzmann factor of a hard core of diameter `σ` with the potential `w` outside, at
temperature `T`. -/
noncomputable def softCoreFactor (σ T : ℝ) (w : E₃ → ℝ) (t : E₃) : ℝ :=
  if ‖t‖ < σ then 0 else exp (-(w t) / T)

/-- **Van der Waals' coefficients**: for a hard core with a bounded integrable potential `w`
outside, `B₂ = b - a/T + O(1/T²)` with `b = 2πσ³/3` and `a = -½ ∫_{|x| ≥ σ} w`, with the error
`(M/2T²) ∫_{|x| ≥ σ} |w|` for `|w| ≤ M ≤ T`. -/
theorem abs_secondVirialCoefficient_softCore_sub_le {σ T M : ℝ} {w : E₃ → ℝ} (hσ : 0 ≤ σ)
    (hT : 0 < T) (hw : Measurable w) (hi : Integrable w) (hM : ∀ t, |w t| ≤ M) (hMT : M ≤ T) :
    |secondVirialCoefficient (softCoreFactor σ T w)
        - (2 * π * σ ^ 3 / 3 - (-(1 / 2) * ∫ t in (ball 0 σ)ᶜ, w t) / T)|
      ≤ M / (2 * T ^ 2) * ∫ t in (ball 0 σ)ᶜ, |w t| := by
  set S : Set E₃ := (ball 0 σ)ᶜ with hS
  have hSm : MeasurableSet S := measurableSet_ball.compl
  set g : E₃ → ℝ := fun t => exp (-(w t) / T) - 1 with hg
  set r : E₃ → ℝ := fun t => g t - (-(w t) / T) with hr
  have hsmall : ∀ t, |-(w t) / T| ≤ 1 := fun t => by
    rw [abs_div, abs_neg, abs_of_pos hT, div_le_one hT]
    exact (hM t).trans hMT
  have hrb : ∀ t, |r t| ≤ M / T ^ 2 * |w t| := by
    intro t
    refine (abs_exp_sub_one_sub_id_le (hsmall t)).trans ?_
    have h1 : (-(w t) / T) ^ 2 = |w t| * |w t| / T ^ 2 := by
      rw [div_pow, neg_sq, ← sq_abs, sq |w t|]
    rw [h1, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM t) (abs_nonneg _))
      (sq_nonneg _)
  have hrm : Measurable r := ((hw.neg.div_const T).exp.sub_const 1).sub (hw.neg.div_const T)
  have hri : Integrable r := (hi.abs.const_mul (M / T ^ 2)).mono' hrm.aestronglyMeasurable
    (ae_of_all _ fun t => hrb t)
  have hwi : Integrable fun t => -(w t) / T := hi.neg.div_const T
  have hgi : Integrable g := (hri.add hwi).congr (ae_of_all _ fun t => by simp [hr])
  have hsplit : (fun t => softCoreFactor σ T w t - 1)
      = fun t => (ball (0 : E₃) σ).indicator (fun _ => -1) t + S.indicator g t := by
    funext t
    by_cases h1 : ‖t‖ < σ
    · simp [softCoreFactor, hS, h1]
    · simp [softCoreFactor, hS, h1, hg]
  have hg_eq : ∫ t in S, g t = (∫ t in S, r t) - (∫ t in S, w t) / T := by
    have h1 : ∫ t in S, g t = ∫ t in S, (r t + -(w t) / T) :=
      integral_congr_ae (ae_of_all _ fun t => by simp [hr])
    rw [h1, integral_add hri.integrableOn hwi.integrableOn, integral_div, integral_neg]
    ring
  have hval : secondVirialCoefficient (softCoreFactor σ T w)
      - (2 * π * σ ^ 3 / 3 - (-(1 / 2) * ∫ t in S, w t) / T) = -(1 / 2) * ∫ t in S, r t := by
    rw [secondVirialCoefficient, hsplit, integral_add
        ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)
        (hgi.indicator hSm),
      integral_indicator_const _ measurableSet_ball, integral_indicator hSm,
      real_volume_ball σ hσ, smul_eq_mul, hg_eq]
    ring
  have hbound : |∫ t in S, r t| ≤ M / T ^ 2 * ∫ t in S, |w t| := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hi.abs.const_mul _).integrableOn (ae_of_all _ hrb)
  rw [hval, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_eq ?_
  ring

end PhysicsMath.StatisticalMechanics.Fluids
