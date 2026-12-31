module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Astrophysics.DarkMatter.Recoil
public import PhysicsMath.Mathematics.CentredAverage
public import PhysicsMath.Mathematics.ErrorFunction
public import PhysicsMath.Mathematics.PolarCoordinatesThree
public import PhysicsMath.Mathematics.RadialIntegralThree
public import PhysicsMath.StatisticalMechanics.KineticTheory.Maxwellian

/-!
# The spectrum of recoils for Maxwell's distribution of velocities

For Maxwell's distribution `f ∝ e^{-v²/v₀²}`, seen at rest,
`η(v_min) = (2/(√π v₀)) e^{-v_min²/v₀²}`: by `Recoil.lean` the spectrum of the recoils is
**exponential**. A detector that moves with the speed `u` through the gas of particles sees
`η = (erf ((v_min + u)/v₀) - erf ((v_min - u)/v₀))/(2u)`. For large `v_min` it grows with `u`, at
`v_min = 0` it falls with `u`: as the speed of the Earth changes over the year, the sign of the
modulation of the rate depends on the energy (Drukier, Freese, Spergel).

The particles of dark matter of this kind are **hypothetical**; none has been observed.

## Physical assumptions
Those of `Recoil.lean`. **Input**: the distribution of the velocities of the particles is
Maxwell's, isotropic in the rest frame of the galaxy, without a largest speed of escape; the
detector moves with a constant velocity relative to this frame.

## Main definitions
- `haloDistribution v0 U`: Maxwell's distribution seen by a detector of the velocity `U`
- `movingEta v0 vm u`

## Main results
- `meanSpeedIntegral_haloDistribution`
- `eta_at_rest`, `eta_moving`
- `strictMonoOn_movingEta`, `strictAntiOn_movingEta_zero`

## Not covered
The speed of escape of the galaxy; other distributions; the motion of the Earth.

## References
- A. K. Drukier, K. Freese, D. N. Spergel, *Detecting cold dark-matter candidates*,
  Phys. Rev. D **33**, 3495 (1986), doi 10.1103/PhysRevD.33.3495
- J. D. Lewin, P. F. Smith, *Review of mathematics, numerical factors, and corrections for dark
  matter experiments based on elastic nuclear recoil*, Astropart. Phys. **6**, 87 (1996),
  doi 10.1016/S0927-6505(96)00047-3
-/

@[expose] public section

open Real MeasureTheory Set Filter Matrix PhysicsMath.Mathematics
  PhysicsMath.StatisticalMechanics.KineticTheory
open scoped ENNReal

namespace PhysicsMath.Astrophysics.DarkMatter

variable {v0 vm u : ℝ}

/-- **Maxwell's distribution** of unit density with `f ∝ e^{-v²/v₀²}` in the rest frame of the
gas, as seen by a detector that moves with the velocity `U`. -/
noncomputable def haloDistribution (v0 : ℝ) (U v : Space3) : ℝ := maxwellian 1 (-U) (v0 ^ 2 / 2) v

private theorem haloDistribution_eq (v0 : ℝ) (U v : Space3) :
    haloDistribution v0 U v = (√(π * v0 ^ 2) ^ 3)⁻¹ * exp (-radiusSq (v + U) / v0 ^ 2) := by
  have h1 : 2 * π * (v0 ^ 2 / 2) = π * v0 ^ 2 := by ring
  have h2 : 2 * (v0 ^ 2 / 2) = v0 ^ 2 := by ring
  rw [haloDistribution, maxwellian, h1, h2, one_div, sub_neg_eq_add]

private theorem sqrt_cube (hv0 : 0 < v0) : √(π * v0 ^ 2) ^ 3 = π * √π * v0 ^ 3 := by
  rw [sqrt_mul pi_pos.le, sqrt_sq hv0.le, mul_pow, pow_succ √π 2, sq_sqrt pi_pos.le]

/-- The integral of the velocities `η` of `Recoil.lean` as a real integral. -/
noncomputable def haloEta (v0 : ℝ) (U : Space3) (vm : ℝ) : ℝ :=
  ∫ v in {v | vm < radius v}, haloDistribution v0 U v / radius v

/-- **At rest** `η = (2/(√π v₀)) e^{-v_min²/v₀²}`: the spectrum of the recoils is exponential. -/
theorem eta_at_rest (hv0 : 0 < v0) (hvm : 0 ≤ vm) :
    haloEta v0 0 vm = 2 / (√π * v0) * exp (-vm ^ 2 / v0 ^ 2) := by
  set C : ℝ := (√(π * v0 ^ 2) ^ 3)⁻¹ with hC
  set g : ℝ → ℝ := fun r => C * exp (-r ^ 2 / v0 ^ 2) / r with hg
  have h1 : haloEta v0 0 vm = ∫ v : Space3, (Ioi vm).indicator g (radius v) := by
    have hm : MeasurableSet {v : Space3 | vm < radius v} :=
      measurableSet_lt measurable_const continuous_radius.measurable
    rw [haloEta, ← integral_indicator hm]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have h : haloDistribution v0 0 v / radius v = g (radius v) := by
      rw [haloDistribution_eq v0, add_zero, ← radius_sq]
    beta_reduce
    by_cases hv : vm < radius v
    · rw [indicator_of_mem (s := {v : Space3 | vm < radius v}) hv,
        indicator_of_mem (s := Ioi vm) hv, h]
    · rw [indicator_of_notMem (s := {v : Space3 | vm < radius v}) hv,
        indicator_of_notMem (s := Ioi vm) hv]
  have h2 : (fun r => r ^ 2 • (Ioi vm).indicator g r)
      = (Ioi vm).indicator fun r => C * (r * exp (-r ^ 2 / v0 ^ 2)) := by
    funext r
    by_cases hr : vm < r
    · have : r ≠ 0 := (lt_of_le_of_lt hvm hr).ne'
      rw [indicator_of_mem (s := Ioi vm) hr, indicator_of_mem (s := Ioi vm) hr, smul_eq_mul]
      simp only [hg]
      field_simp
    · rw [indicator_of_notMem (s := Ioi vm) hr, indicator_of_notMem (s := Ioi vm) hr, smul_zero]
  have h3 : ∫ r in Ioi vm, r * exp (-r ^ 2 / v0 ^ 2) = v0 ^ 2 / 2 * exp (-vm ^ 2 / v0 ^ 2) := by
    have hd : ∀ r : ℝ, HasDerivAt (fun r => -(v0 ^ 2 / 2) * exp (-r ^ 2 / v0 ^ 2))
        (r * exp (-r ^ 2 / v0 ^ 2)) r := fun r => by
      have h := (((hasDerivAt_pow 2 r).fun_neg.div_const (v0 ^ 2)).exp).const_mul (-(v0 ^ 2 / 2))
      refine h.congr_deriv ?_
      have := hv0.ne'
      push_cast
      field_simp
    have hi : Integrable fun r : ℝ => r * exp (-r ^ 2 / v0 ^ 2) := by
      refine (integrable_mul_exp_neg_mul_sq (b := (v0 ^ 2)⁻¹) (by positivity)).congr
        (Eventually.of_forall fun r => ?_)
      ring_nf
    have ht : Tendsto (fun r => -(v0 ^ 2 / 2) * exp (-r ^ 2 / v0 ^ 2)) atTop (nhds 0) := by
      have h : Tendsto (fun r : ℝ => exp (-r ^ 2 / v0 ^ 2)) atTop (nhds 0) :=
        tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
          (tendsto_pow_atTop two_ne_zero)).atBot_div_const (by positivity))
      simpa only [mul_zero] using h.const_mul (-(v0 ^ 2 / 2))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hd r) hi.integrableOn ht]
    ring
  rw [h1, integral_comp_radius_fin_three, h2, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.2 (Ioi_subset_Ioi hvm), integral_const_mul, h3, smul_eq_mul, hC, sqrt_cube hv0]
  have := hv0.ne'
  have := (sqrt_pos.2 pi_pos).ne'
  have := pi_ne_zero
  field_simp
  ring

/-! ### The moving detector -/

private theorem integrable_shifted_gaussian (hv0 : 0 < v0) (u : ℝ) :
    Integrable fun r : ℝ => exp (-(r - u) ^ 2 / v0 ^ 2) := by
  refine ((integrable_exp_neg_mul_sq (b := (v0 ^ 2)⁻¹) (by positivity)).comp_sub_right u).congr
    (Eventually.of_forall fun r => ?_)
  ring_nf

private theorem integrable_radial_bound (hv0 : 0 < v0) (C u : ℝ) :
    Integrable fun x : EuclideanSpace ℝ (Fin 3) =>
      C * exp (-(‖x‖ - u) ^ 2 / v0 ^ 2) / ‖x‖ := by
  refine (integrable_fun_norm_addHaar volume
    (f := fun y => C * exp (-(y - u) ^ 2 / v0 ^ 2) / y)).2 ?_
  have h1 : Integrable fun t : ℝ => (t + u) * exp (-t ^ 2 / v0 ^ 2) := by
    have ha := integrable_mul_exp_neg_mul_sq (b := (v0 ^ 2)⁻¹) (by positivity)
    have hb := (integrable_exp_neg_mul_sq (b := (v0 ^ 2)⁻¹) (by positivity)).const_mul u
    refine (ha.add hb).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    ring_nf
  have h2 : Integrable fun y : ℝ => C * (y * exp (-(y - u) ^ 2 / v0 ^ 2)) := by
    refine ((h1.comp_sub_right u).congr (Eventually.of_forall fun y => ?_)).const_mul C
    simp only [sub_add_cancel]
  refine h2.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Ioi
  have : y ≠ 0 := ne_of_gt hy
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp

/-- `f(v)/|v|` is integrable. -/
theorem integrable_haloDistribution_div_radius (hv0 : 0 < v0) (U : Space3) :
    Integrable fun v => haloDistribution v0 U v / radius v := by
  set C : ℝ := (√(π * v0 ^ 2) ^ 3)⁻¹ with hC
  have hC0 : 0 ≤ C := by positivity
  have hb : Integrable fun v : Space3 =>
      C * exp (-(radius v - radius U) ^ 2 / v0 ^ 2) / radius v := by
    refine ((PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding).2
      (integrable_radial_bound hv0 C (radius U)) |>.congr (Eventually.of_forall fun v => ?_)
    simp only [Function.comp_apply, ← radius_eq_norm]
  have hm : Measurable fun v => haloDistribution v0 U v / radius v :=
    (continuous_maxwellian _ _ _).measurable.div continuous_radius.measurable
  refine hb.mono' hm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [haloDistribution_eq v0, ← hC, Real.norm_of_nonneg (div_nonneg (by positivity)
    (radius_nonneg v))]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC0)
    (radius_nonneg v)
  refine div_le_div_of_nonneg_right (neg_le_neg ?_) (sq_nonneg _)
  have h := abs_norm_sub_norm_le (WithLp.toLp 2 v) (-WithLp.toLp 2 U)
  rw [norm_neg, sub_neg_eq_add, ← WithLp.toLp_add, ← radius_eq_norm, ← radius_eq_norm,
    ← radius_eq_norm] at h
  rw [← radius_sq (v + U), ← sq_abs (radius v - radius U)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The integral over the directions of the distribution seen by the moving detector. -/
private theorem integral_sphere_shifted (hv0 : 0 < v0) (hu : 0 < u) {a : Space3}
    (ha : a ⬝ᵥ a = 1) {r : ℝ} (hr : 0 < r) :
    ∫ n, exp (-radiusSq (r • n + u • a) / v0 ^ 2) ∂sphereMeasure 3
      = π * v0 ^ 2 / (r * u)
        * (exp (-(r - u) ^ 2 / v0 ^ 2) - exp (-(r + u) ^ 2 / v0 ^ 2)) := by
  set h : ℝ → ℝ := fun z => exp (-(r ^ 2 + 2 * r * u * z + u ^ 2) / v0 ^ 2) with hh
  have h1 : ∫ n, exp (-radiusSq (r • n + u • a) / v0 ^ 2) ∂sphereMeasure 3
      = ∫ n, h (n ⬝ᵥ a) ∂sphereMeasure 3 := by
    refine integral_congr_ae (ae_dotProduct_self_eq_one.mono fun n hn => ?_)
    have h2 : radiusSq (r • n + u • a) = r ^ 2 + 2 * r * u * (n ⬝ᵥ a) + u ^ 2 := by
      simp only [radiusSq_eq_dotProduct, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hn, ha, dotProduct_comm a n]
      ring
    simp only [hh, h2]
  have hd : ∀ z : ℝ, HasDerivAt (fun z => -(v0 ^ 2 / (2 * r * u)) * h z) (h z) z := fun z => by
    have h := ((((((hasDerivAt_id' z).const_mul (2 * r * u)).const_add (r ^ 2)).add_const
      (u ^ 2)).fun_neg.div_const (v0 ^ 2)).exp).const_mul (-(v0 ^ 2 / (2 * r * u)))
    refine h.congr_deriv ?_
    have := hv0.ne'
    have := hr.ne'
    have := hu.ne'
    simp only [hh]
    field_simp
  have hc : Continuous h := by
    simp only [hh]
    fun_prop
  rw [h1, integral_sphere_zonal ha hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hd z) (hc.intervalIntegrable _ _)]
  have e1 : h 1 = exp (-(r + u) ^ 2 / v0 ^ 2) := by
    simp only [hh]
    ring_nf
  have e2 : h (-1) = exp (-(r - u) ^ 2 / v0 ^ 2) := by
    simp only [hh]
    ring_nf
  rw [e1, e2]
  ring

/-- `∫_{vm}^∞ (g(r - u) - g(r + u)) dr = ∫_{vm - u}^{vm + u} g`. -/
private theorem integral_Ioi_shift_sub {g : ℝ → ℝ} (hg : Integrable g) (vm : ℝ) (hu : 0 ≤ u) :
    ∫ r in Ioi vm, (g (r - u) - g (r + u)) = ∫ s in vm - u..vm + u, g s := by
  have shift : ∀ c : ℝ, ∫ r in Ioi vm, g (r + c) = ∫ s in Ioi (vm + c), g s := fun c => by
    have h := (measurePreserving_add_right volume c).setIntegral_preimage_emb
      (measurableEmbedding_addRight c) g (Ioi (vm + c))
    rwa [preimage_add_const_Ioi, add_sub_cancel_right] at h
  simp only [sub_eq_add_neg (b := u)]
  rw [integral_sub (hg.comp_add_right (-u)).integrableOn (hg.comp_add_right u).integrableOn,
    shift, shift, ← sub_eq_add_neg,
    intervalIntegral.integral_Ioi_sub_Ioi hg.integrableOn (by linarith)]

/-- The closed form of `η` for the detector of the speed `u`. -/
noncomputable def movingEta (v0 vm u : ℝ) : ℝ :=
  (erf ((vm + u) / v0) - erf ((vm - u) / v0)) / (2 * u)

private theorem movingEta_eq (hv0 : 0 < v0) (vm u : ℝ) :
    movingEta v0 vm u
      = 2 / (√π * v0) * centredAverage (fun s => exp (-s ^ 2 / v0 ^ 2)) vm u := by
  rw [movingEta, erf_sub_erf hv0.ne', centredAverage, mul_div_assoc]

/-- **The moving detector**: `η = (erf ((v_min + u)/v₀) - erf ((v_min - u)/v₀))/(2u)`. -/
theorem eta_moving (hv0 : 0 < v0) (hvm : 0 ≤ vm) {U : Space3} (hU : 0 < radius U) :
    haloEta v0 U vm = movingEta v0 vm (radius U) := by
  set u := radius U with hu
  set a : Space3 := u⁻¹ • U with hadef
  have hUa : U = u • a := by rw [hadef, smul_inv_smul₀ hU.ne']
  have ha : a ⬝ᵥ a = 1 := by
    rw [hadef, smul_dotProduct, dotProduct_smul, ← radiusSq_eq_dotProduct, ← radius_sq, ← hu,
      smul_eq_mul, smul_eq_mul]
    field_simp
  set C : ℝ := (√(π * v0 ^ 2) ^ 3)⁻¹ with hC
  have hC0 : 0 ≤ C := by positivity
  set F : EuclideanSpace ℝ (Fin 3) → ℝ := {x | vm < ‖x‖}.indicator fun x =>
    C * exp (-radiusSq (WithLp.ofLp x + U) / v0 ^ 2) / ‖x‖ with hF
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | vm < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  have h1 : haloEta v0 U vm = ∫ x, F x := by
    have hm' : MeasurableSet {v : Space3 | vm < radius v} :=
      measurableSet_lt measurable_const continuous_radius.measurable
    rw [haloEta, ← integral_indicator hm', ← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding F]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hF, indicator_apply, mem_ofPred_eq, ← radius_eq_norm, haloDistribution_eq v0,
      ← hC]
  have hint : Integrable F := by
    have h := ((PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).2
      (integrable_haloDistribution_div_radius hv0 U)
    refine (h.indicator hm).congr (Eventually.of_forall fun x => ?_)
    have hx : radius (WithLp.ofLp x) = ‖x‖ := by rw [radius_eq_norm, WithLp.toLp_ofLp]
    simp only [hF, indicator_apply, Function.comp_apply, haloDistribution_eq v0, hx, ← hC]
  set g : ℝ → ℝ := fun s => exp (-s ^ 2 / v0 ^ 2) with hg
  set K : ℝ := C * (π * v0 ^ 2 / u) with hK
  have h2 : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 • (∫ n, F (r • WithLp.toLp 2 n) ∂sphereMeasure 3)
      = (Ioi vm).indicator (fun r => K * (g (r - u) - g (r + u))) r := by
    intro r hr
    have hnorm : ∀ᵐ n ∂sphereMeasure 3, ‖r • WithLp.toLp 2 n‖ = r :=
      ae_dotProduct_self_eq_one.mono fun n hn => by
        rw [norm_smul, ← radius_eq_norm, radius, radiusSq_eq_dotProduct, hn, sqrt_one, mul_one,
          Real.norm_of_nonneg (le_of_lt hr)]
    by_cases hvr : vm < r
    swap
    · have h0 : (fun n => F (r • WithLp.toLp 2 n)) =ᵐ[sphereMeasure 3] fun _ => 0 :=
        hnorm.mono fun n hn => indicator_of_notMem
          (show r • WithLp.toLp 2 n ∉ {x | vm < ‖x‖} from fun h => hvr (hn ▸ h)) _
      rw [indicator_of_notMem (s := Ioi vm) hvr, integral_congr_ae h0, integral_zero, smul_zero]
    have h0 : (fun n => F (r • WithLp.toLp 2 n)) =ᵐ[sphereMeasure 3]
        fun n => C / r * exp (-radiusSq (r • n + u • a) / v0 ^ 2) := by
      refine hnorm.mono fun n hn => ?_
      have hmem : r • WithLp.toLp 2 n ∈ {x : EuclideanSpace ℝ (Fin 3) | vm < ‖x‖} := by
        rwa [mem_ofPred_eq, hn]
      simp only [hF, indicator_of_mem hmem, hn, WithLp.ofLp_smul, ← hUa]
      ring
    have hr0 : r ≠ 0 := ne_of_gt hr
    rw [indicator_of_mem (s := Ioi vm) hvr, integral_congr_ae h0, integral_const_mul,
      integral_sphere_shifted hv0 hU ha hr, smul_eq_mul, hK]
    simp only [hg, neg_div]
    field_simp
  rw [h1, integral_eq_integral_Ioi_sphereMeasure hint,
    setIntegral_congr_fun measurableSet_Ioi h2, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hvm),
    integral_const_mul, integral_Ioi_shift_sub _ vm hU.le, movingEta_eq hv0, centredAverage, hK,
    hC, sqrt_cube hv0]
  · have := hv0.ne'
    have := (sqrt_pos.2 pi_pos).ne'
    have := pi_ne_zero
    have := hU.ne'
    field_simp
    simp only [hg, neg_div]
  · refine (integrable_shifted_gaussian hv0 0).congr (Eventually.of_forall fun r => ?_)
    simp only [hg, sub_zero]

/-- The integral of `Recoil.lean` for the halo is `haloEta`. -/
theorem meanSpeedIntegral_haloDistribution (hv0 : 0 < v0) (U : Space3) (vm : ℝ) :
    meanSpeedIntegral (fun v => ENNReal.ofReal (haloDistribution v0 U v)) vm
      = ENNReal.ofReal (haloEta v0 U vm) := by
  have hpos : ∀ v, 0 ≤ haloDistribution v0 U v := fun v => by
    rw [haloDistribution_eq v0]
    positivity
  have hm : MeasurableSet {v : Space3 | vm < radius v} :=
    measurableSet_lt measurable_const continuous_radius.measurable
  rw [haloEta, ofReal_integral_eq_lintegral_ofReal
    (integrable_haloDistribution_div_radius hv0 U).integrableOn
    (Eventually.of_forall fun v => div_nonneg (hpos v) (radius_nonneg v)), meanSpeedIntegral]
  refine setLIntegral_congr_fun_ae hm ?_
  have h0 : ∀ᵐ v : Space3, v ≠ 0 := Measure.ae_ne volume 0
  refine h0.mono fun v hv _ => ?_
  have h : 0 < radius v := (radius_nonneg v).lt_of_ne fun h => hv (radius_eq_zero.1 h.symm)
  rw [ENNReal.ofReal_div_of_pos h]

/-! ### The yearly modulation -/

private theorem strictConvexOn_gaussian (hv0 : 0 < v0) :
    StrictConvexOn ℝ (Ici (v0 / √2)) fun s => exp (-s ^ 2 / v0 ^ 2) := by
  have hv := hv0.ne'
  have hd : ∀ s : ℝ, HasDerivAt (fun s => exp (-s ^ 2 / v0 ^ 2))
      (-(2 / v0 ^ 2) * (s * exp (-s ^ 2 / v0 ^ 2))) s := fun s => by
    refine (((hasDerivAt_pow 2 s).fun_neg.div_const (v0 ^ 2)).exp).congr_deriv ?_
    push_cast
    ring
  have hd2 : ∀ s : ℝ, HasDerivAt (fun s => -(2 / v0 ^ 2) * (s * exp (-s ^ 2 / v0 ^ 2)))
      (2 / v0 ^ 2 * exp (-s ^ 2 / v0 ^ 2) * (2 * s ^ 2 / v0 ^ 2 - 1)) s := fun s => by
    refine (((hasDerivAt_id' s).mul (hd s)).const_mul (-(2 / v0 ^ 2))).congr_deriv ?_
    ring
  refine strictConvexOn_of_deriv2_pos (convex_Ici _) (by fun_prop) fun s hs => ?_
  rw [interior_Ici, mem_Ioi] at hs
  have h1 : deriv (fun s => exp (-s ^ 2 / v0 ^ 2))
      = fun s => -(2 / v0 ^ 2) * (s * exp (-s ^ 2 / v0 ^ 2)) := funext fun s => (hd s).deriv
  change 0 < deriv (deriv fun s => exp (-s ^ 2 / v0 ^ 2)) s
  rw [h1, (hd2 s).deriv]
  refine mul_pos (by positivity) (sub_pos.2 ?_)
  have h2 : (v0 / √2) ^ 2 < s ^ 2 := pow_lt_pow_left₀ hs (by positivity) two_ne_zero
  rw [div_pow, sq_sqrt zero_le_two] at h2
  rw [one_lt_div (by positivity)]
  linarith

/-- **For large `v_min` the rate grows with the speed of the detector**: as long as
`u ≤ v_min - v₀/√2`. -/
theorem strictMonoOn_movingEta (hv0 : 0 < v0) :
    StrictMonoOn (movingEta v0 vm) (Ioc 0 (vm - v0 / √2)) := by
  have h := strictMonoOn_centredAverage (g := fun s => exp (-s ^ 2 / v0 ^ 2)) (by fun_prop)
    (c := vm) (strictConvexOn_gaussian hv0)
  intro a ha b hb hab
  rw [movingEta_eq hv0, movingEta_eq hv0]
  exact mul_lt_mul_of_pos_left (h ha hb hab) (by positivity)

/-- **At `v_min = 0` the rate falls with the speed of the detector.** -/
theorem strictAntiOn_movingEta_zero (hv0 : 0 < v0) :
    StrictAntiOn (movingEta v0 0) (Ioi 0) := by
  have hg : StrictAntiOn (fun s => exp (-s ^ 2 / v0 ^ 2)) (Ici 0) := fun a ha b _ hab =>
    exp_lt_exp.2 (div_lt_div_of_pos_right
      (neg_lt_neg (pow_lt_pow_left₀ hab ha two_ne_zero)) (pow_pos hv0 2))
  have h := strictAntiOn_centredAverage_zero (g := fun s => exp (-s ^ 2 / v0 ^ 2)) (by fun_prop)
    (fun s => by rw [neg_sq]) hg
  intro a ha b hb hab
  rw [movingEta_eq hv0, movingEta_eq hv0]
  exact mul_lt_mul_of_pos_left (h ha hb hab) (by positivity)

end PhysicsMath.Astrophysics.DarkMatter
