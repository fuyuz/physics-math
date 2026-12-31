module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.BoseIntegrals
public import PhysicsMath.Mathematics.BoseOccupation
public import PhysicsMath.Mathematics.HomogeneousPolarCoordinates
public import PhysicsMath.Mathematics.PathSpeed
public import PhysicsMath.Mathematics.PowerExponentialIntegrals
public import PhysicsMath.Mathematics.RadialIntegralThree
public import PhysicsMath.Mathematics.SphereMoments

/-!
# Integrals of the Bose function over momenta in three dimensions

The function `bose x = 1/(eˣ - 1)` has the derivative `-g` with `g = bose (bose + 1)`. This file
collects bounds of `bose` and `g`, the radial integrals of `bose (k r)`, the polar decomposition of
integrals over `ℝ³`, and the derivative of `∫ bose ((ε(|p|) - p·w)/T) p dp` with respect to `w`
at `w = 0`, for a function `ε` with `ε(r) ≥ c r`, `c > 0`. Pure mathematics; no physical
assumption is used.

## Main results
- `hasDerivAt_bose`, `antitoneOn_boseSlope`
- `integral_cube_mul_bose`: `∫₀^∞ r³ bose(k r) = π⁴/(15 k⁴)`
- `integral_eq_integral_sphere_Ioi`: polar coordinates, radius inside
- `integral_apply_mul_apply_mul_radius`: `∫ pᵢ pⱼ f(|p|) = δᵢⱼ/3 ∫ |p|² f(|p|)`
- `hasFDerivAt_integral_bose_smul`
-/

@[expose] public section

open MeasureTheory Set Real
open scoped Matrix Topology

namespace PhysicsMath.Mathematics

/-- `g(x) = eˣ/(eˣ - 1)²`, minus the derivative of `bose`. -/
noncomputable def boseSlope (x : ℝ) : ℝ := bose x * (bose x + 1)

theorem hasDerivAt_bose {x : ℝ} (hx : x ≠ 0) : HasDerivAt bose (-boseSlope x) x := by
  have h : exp x - 1 ≠ 0 := by
    rw [Ne, sub_eq_zero, exp_eq_one_iff]
    exact hx
  refine (((Real.hasDerivAt_exp x).sub_const 1).inv h).congr_deriv ?_
  rw [boseSlope, bose]
  field_simp
  ring

theorem boseSlope_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ boseSlope x :=
  mul_nonneg (bose_pos hx).le (add_nonneg (bose_pos hx).le zero_le_one)

theorem measurable_boseSlope : Measurable boseSlope :=
  measurable_bose.mul (measurable_bose.add_const 1)

theorem antitoneOn_boseSlope : AntitoneOn boseSlope (Ioi 0) := fun x hx y hy h => by
  have hb := strictAntiOn_bose.antitoneOn hx hy h
  exact mul_le_mul hb (add_le_add hb le_rfl) (add_nonneg (bose_pos hy).le zero_le_one)
    (bose_pos hx).le

/-- `bose x ≤ e^{-x/2}/x`. -/
theorem bose_le_exp_div {x : ℝ} (hx : 0 < x) : bose x ≤ exp (-(x / 2)) / x := by
  have h : x * exp (x / 2) ≤ exp x - 1 := by
    have h1 : x / 2 ≤ sinh (x / 2) := self_le_sinh_iff.2 (by positivity)
    have h2 : exp x = exp (x / 2) * exp (x / 2) := by rw [← exp_add, add_halves]
    have h3 : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (exp_pos (x / 2)).le)
    rw [sinh_eq] at h4
    linear_combination h4 + h2.symm.le + h3.symm.le
  rw [bose, exp_neg, inv_eq_one_div, inv_eq_one_div, div_div, mul_comm (exp (x / 2))]
  exact one_div_le_one_div_of_le (mul_pos hx (exp_pos _)) h

/-- `g(x) ≤ e^{-x/2} (1/x) (1/x + 1)`. -/
theorem boseSlope_le {x : ℝ} (hx : 0 < x) :
    boseSlope x ≤ exp (-(x / 2)) / x * (x⁻¹ + 1) := by
  have h : bose x ≤ x⁻¹ := by
    rw [bose]
    exact inv_anti₀ hx (by linarith [add_one_le_exp x])
  exact mul_le_mul (bose_le_exp_div hx) (add_le_add h le_rfl)
    (add_nonneg (bose_pos hx).le zero_le_one) (by positivity)

/-- `∫₀^∞ r³ bose(k r) dr = π⁴/(15 k⁴)`. -/
theorem integral_cube_mul_bose {k : ℝ} (hk : 0 < k) :
    ∫ r in Ioi (0 : ℝ), r ^ 3 * bose (k * r) = π ^ 4 / (15 * k ^ 4) := by
  have h : ∀ r : ℝ, r ^ 3 * bose (k * r) = (k ^ 3)⁻¹ * ((k * r) ^ 3 / (exp (k * r) - 1)) := by
    intro r
    rw [bose]
    field_simp
  simp only [h]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x => x ^ 3 / (exp x - 1)) 0 hk,
    mul_zero, integral_cube_div_exp_sub_one, smul_eq_mul]
  field_simp

/-- `∫₀^∞ r² (-log(1 - e^{-k r})) dr = π⁴/(45 k³)`. -/
theorem integral_sq_mul_neg_log_bose {k : ℝ} (hk : 0 < k) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * -log (1 - exp (-(k * r))) = π ^ 4 / (45 * k ^ 3) := by
  have h : ∀ r : ℝ, r ^ 2 * -log (1 - exp (-(k * r)))
      = (k ^ 2)⁻¹ * ((k * r) ^ 2 * -log (1 - exp (-(k * r)))) := by
    intro r
    field_simp
  simp only [h]
  rw [integral_const_mul,
    integral_comp_mul_left_Ioi (fun x => x ^ 2 * -log (1 - exp (-x))) 0 hk, mul_zero,
    integral_sq_mul_neg_log_one_sub_exp, smul_eq_mul]
  field_simp

/-- `r³ bose(k r)` is integrable. -/
theorem integrableOn_cube_mul_bose {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun r => r ^ 3 * bose (k * r)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_cube_mul_bose hk]
  positivity

/-- `r⁴ g(k r)` is integrable. -/
theorem integrableOn_pow_four_mul_boseSlope {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun r => r ^ 4 * boseSlope (k * r)) (Ioi 0) := by
  have h2 : 0 < k / 2 := half_pos hk
  refine Integrable.mono' (((integrableOn_pow_mul_exp_neg h2 2).const_mul (k ^ 2)⁻¹).add
    ((integrableOn_pow_mul_exp_neg h2 3).const_mul k⁻¹))
    (((measurable_id.pow_const 4).mul
      (measurable_boseSlope.comp (measurable_const_mul k))).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r (hr : 0 < r) => ?_)
  have hx : 0 < k * r := mul_pos hk hr
  rw [norm_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (boseSlope_nonneg hx)), Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left (boseSlope_le hx) (pow_nonneg hr.le _)).trans_eq ?_
  rw [show k * r / 2 = k / 2 * r by ring]
  field_simp

/-! ### Integrals over `ℝ³` -/

/-- **Polar coordinates**, with the radial integral inside:
`∫ F = ∫_{S²} ∫₀^∞ r² F(r n) dr dn`. -/
theorem integral_eq_integral_sphere_Ioi {F : (Fin 3 → ℝ) → ℝ} (hF : Integrable F)
    (hm : Measurable F) :
    ∫ p, F p = ∫ n, (∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • n)) ∂sphereMeasure 3 := by
  have hmeas : Measurable fun q : (Fin 3 → ℝ) × ℝ => q.2 ^ 2 * F (q.2 • q.1) :=
    (measurable_snd.pow_const 2).mul (hm.comp (measurable_snd.smul measurable_fst))
  have hint : Integrable (fun q : (Fin 3 → ℝ) × ℝ => q.2 ^ 2 * F (q.2 • q.1))
      ((sphereMeasure 3).prod (volume.restrict (Ioi 0))) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hmeas.eNorm.aemeasurable]
    have h := lintegral_eq_lintegral_sphereMeasure hm.eNorm
    have e : ∀ n : Fin 3 → ℝ, ∫⁻ r in Ioi (0 : ℝ), ‖r ^ 2 * F (r • n)‖ₑ
        = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ‖F (r • n)‖ₑ := by
      intro n
      refine lintegral_congr fun r => ?_
      rw [eNorm_mul, Real.eNorm_of_nonneg (sq_nonneg r)]
    simp only [e, ← h]
    exact hF.2
  have h1 : ∫ n, (∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • n)) ∂sphereMeasure 3
      = ∫ q, q.2 ^ 2 * F (q.2 • q.1) ∂(sphereMeasure 3).prod (volume.restrict (Ioi 0)) :=
    (integral_prod _ hint).symm
  rw [h1, integral_prod_symm _ hint]
  have h2 := integral_eq_integral_Ioi_sphereMeasure
    (F := fun x : EuclideanSpace ℝ (Fin 3) => F (WithLp.ofLp x))
    ((PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_of_integrable hF)
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding F] at h2
  rw [h2]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [WithLp.ofLp_smul, smul_eq_mul, integral_const_mul]

/-- A radial function is integrable over `ℝ³` if `r²` times its profile is integrable. -/
theorem integrable_comp_radius_fin_three {w : ℝ → ℝ}
    (hw : IntegrableOn (fun r => r ^ 2 * w r) (Ioi 0)) :
    Integrable fun p : Fin 3 → ℝ => w (radius p) := by
  simpa using integrable_radial_mul_direction (k := fun _ => 1) continuous_const hw

/-- **Isotropy**: `∫ pᵢ pⱼ f(|p|) dp = δᵢⱼ/3 ∫ |p|² f(|p|) dp`. -/
theorem integral_apply_mul_apply_mul_radius {f : ℝ → ℝ}
    (hf : IntegrableOn (fun r => r ^ 4 * f r) (Ioi 0)) (i j : Fin 3) :
    Integrable (fun p : Fin 3 → ℝ => p i * p j * f (radius p)) ∧
      ∫ p : Fin 3 → ℝ, p i * p j * f (radius p)
        = if i = j then (∫ p : Fin 3 → ℝ, radius p ^ 2 * f (radius p)) / 3 else 0 := by
  set w : ℝ → ℝ := fun r => r ^ 2 * f r with hw
  have hw2 : IntegrableOn (fun r => r ^ 2 * w r) (Ioi 0) :=
    hf.congr_fun (fun r _ => by rw [hw]; ring) measurableSet_Ioi
  have hk : Continuous fun n : Fin 3 → ℝ => n i * n j :=
    (continuous_apply i).mul (continuous_apply j)
  have e : (fun p : Fin 3 → ℝ => p i * p j * f (radius p))
      = fun p => w (radius p) * (((radius p)⁻¹ • p) i * ((radius p)⁻¹ • p) j) := by
    funext p
    rcases eq_or_ne p 0 with h | h
    · simp [h]
    have := (radius_pos h).ne'
    simp only [hw, Pi.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨e ▸ integrable_radial_mul_direction hk hw2, ?_⟩
  have hr : ∫ p : Fin 3 → ℝ, radius p ^ 2 * f (radius p)
      = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * w r := by
    rw [integral_comp_radius_fin_three (fun r => r ^ 2 * f r)]
    simp only [hw, smul_eq_mul]
  rw [e, integral_radial_mul_direction hk hw2, sphereIntegral, integral_sphereMeasure_mul, hr]
  split_ifs
  · ring
  · rw [zero_mul]

/-! ### The derivative with respect to a drift -/

variable {ε : ℝ → ℝ} {c T : ℝ}

private theorem drift_argument_ge (hε : ∀ r, 0 ≤ r → c * r ≤ ε r) (hT : 0 < T)
    {p w : Fin 3 → ℝ} (hw : radius w ≤ c / 2) :
    c / (2 * T) * radius p ≤ (ε (radius p) - p ⬝ᵥ w) / T := by
  have h1 : p ⬝ᵥ w ≤ radius p * (c / 2) :=
    (dotProduct_le_radius_mul p w).trans (mul_le_mul_of_nonneg_left hw (radius_nonneg p))
  have h2 := hε _ (radius_nonneg p)
  rw [show c / (2 * T) * radius p = (c * radius p - radius p * (c / 2)) / T by
    field_simp
    ring]
  exact div_le_div_of_nonneg_right (sub_le_sub h2 h1) hT.le

/-- **The derivative of `∫ bose((ε(|p|) - p·w)/T) p dp` at `w = 0`** is
`(∫ |p|² g(ε(|p|)/T) dp)/(3T)` times the identity, for `ε(r) ≥ c r`. -/
theorem hasFDerivAt_integral_bose_smul (hc : 0 < c) (hT : 0 < T) (hεc : Continuous ε)
    (hε : ∀ r, 0 ≤ r → c * r ≤ ε r) :
    HasFDerivAt
      (fun w : Fin 3 → ℝ => ∫ p : Fin 3 → ℝ, bose ((ε (radius p) - p ⬝ᵥ w) / T) • p)
      (((∫ p : Fin 3 → ℝ, radius p ^ 2 * boseSlope (ε (radius p) / T)) / (3 * T))
        • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) 0 := by
  set a := c / (2 * T) with ha
  have ha0 : 0 < a := by positivity
  set D : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := fun p =>
    ∑ j, p j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j with hD
  have hDv : ∀ p v, D p v = p ⬝ᵥ v := fun p v => by
    simp [hD, dotProduct]
  have hrad : Continuous fun p : Fin 3 → ℝ => radius p := by
    have : Continuous fun p : Fin 3 → ℝ => radiusSq p := by
      unfold radiusSq
      fun_prop
    exact this.sqrt
  set F : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun w p => bose ((ε (radius p) - p ⬝ᵥ w) / T) • p with hF
  set F' : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    fun w p => (boseSlope ((ε (radius p) - p ⬝ᵥ w) / T) / T) • (D p).smulRight p with hF'
  have harg : ∀ w : Fin 3 → ℝ, Continuous fun p : Fin 3 → ℝ => (ε (radius p) - p ⬝ᵥ w) / T :=
    fun w => ((hεc.comp hrad).sub (continuous_id.dotProduct continuous_const)).div_const _
  have hFm : ∀ w, AEStronglyMeasurable (F w) volume := fun w =>
    ((measurable_bose.comp (harg w).measurable).smul measurable_id).aestronglyMeasurable
  have hDc : Continuous D := by
    rw [hD]
    fun_prop
  have hDp : Continuous fun p : Fin 3 → ℝ => (D p).smulRight p :=
    isBoundedBilinearMap_smulRight.continuous.comp (hDc.prodMk continuous_id)
  have hF'm : AEStronglyMeasurable (F' 0) volume :=
    ((measurable_boseSlope.comp (harg 0).measurable).div_const T).aestronglyMeasurable.smul
      hDp.aestronglyMeasurable
  have hball : ∀ w ∈ Metric.ball (0 : Fin 3 → ℝ) (c / 4), radius w ≤ c / 2 := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    refine (radius_le_mul_norm w).trans ?_
    have h3 : √((3 : ℕ) : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]
      norm_num
    exact (mul_le_mul h3 hw.le (norm_nonneg w) zero_le_two).trans_eq (by ring)
  have hae : ∀ᵐ p : Fin 3 → ℝ, p ≠ 0 := by
    rw [ae_iff]
    simp
  have hb : Integrable fun p : Fin 3 → ℝ => 3 * (radius p ^ 2 * boseSlope (a * radius p)) / T := by
    have h := integrable_comp_radius_fin_three (w := fun r => r ^ 2 * boseSlope (a * r))
      ((integrableOn_pow_four_mul_boseSlope ha0).congr_fun (fun r _ => by ring)
        measurableSet_Ioi)
    exact (h.const_mul 3).div_const T
  have hF0 : Integrable (F 0) := by
    have h := integrable_comp_radius_fin_three (w := fun r => r * bose (c / T * r))
      ((integrableOn_cube_mul_bose (div_pos hc hT)).congr_fun (fun r _ => by ring)
        measurableSet_Ioi)
    refine h.mono' (hFm 0) (hae.mono fun p hp => ?_)
    have hr := radius_pos hp
    have h1 : c / T * radius p ≤ ε (radius p) / T := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hε _ hr.le) hT.le
    have h0 : 0 < c / T * radius p := mul_pos (div_pos hc hT) hr
    have hb0 := bose_pos (h0.trans_le h1)
    simp only [hF, dotProduct_zero, sub_zero]
    rw [norm_smul, norm_of_nonneg hb0.le, mul_comm (radius p)]
    refine mul_le_mul (strictAntiOn_bose.antitoneOn h0 (h0.trans_le h1) h1) ?_ (norm_nonneg _)
      (bose_pos h0).le
    exact (pi_norm_le_iff_of_nonneg hr.le).2 fun i => abs_apply_le_radius p i
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := F) (F' := F')
    (x₀ := 0) (s := Metric.ball 0 (c / 4))
    (bound := fun p => 3 * (radius p ^ 2 * boseSlope (a * radius p)) / T)
    (Metric.ball_mem_nhds 0 (by positivity)) (.of_forall hFm) hF0 hF'm ?_ hb ?_
  · have hval : ∫ p, F' 0 p
        = ((∫ p : Fin 3 → ℝ, radius p ^ 2 * boseSlope (ε (radius p) / T)) / (3 * T))
          • ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
      have hi : Integrable (F' 0) := by
        refine hb.mono' hF'm (hae.mono fun p hp => ?_)
        have hr := radius_pos hp
        have h0 : 0 < a * radius p := mul_pos ha0 hr
        have h1 : a * radius p ≤ (ε (radius p) - p ⬝ᵥ 0) / T :=
          drift_argument_ge hε hT (by rw [radius_zero]; positivity)
        have hs := boseSlope_nonneg (h0.trans_le h1)
        have hn : ‖p‖ ≤ radius p :=
          (pi_norm_le_iff_of_nonneg hr.le).2 fun i => abs_apply_le_radius p i
        have hDn : ‖D p‖ ≤ 3 * radius p := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          rw [hDv, Real.norm_eq_abs, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have : ∀ i ∈ Finset.univ, |p i * v i| ≤ radius p * ‖v‖ := fun i _ => by
            rw [abs_mul]
            exact mul_le_mul (abs_apply_le_radius p i) (norm_le_pi_norm v i) (abs_nonneg _) hr.le
          refine (Finset.sum_le_sum this).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
        simp only [hF']
        rw [norm_smul, norm_div, norm_of_nonneg hs, norm_of_nonneg hT.le,
          ContinuousLinearMap.norm_smulRight_apply, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hT.le
        refine (mul_le_mul (antitoneOn_boseSlope h0 (h0.trans_le h1) h1)
          (mul_le_mul hDn hn (norm_nonneg _) (by positivity)) (by positivity)
          (boseSlope_nonneg h0)).trans_eq ?_
        ring
      refine ContinuousLinearMap.ext fun v => funext fun i => ?_
      have hf : IntegrableOn (fun r => r ^ 4 * (boseSlope (ε r / T) / T)) (Ioi 0) := by
        refine (((integrableOn_pow_four_mul_boseSlope (div_pos hc hT)).div_const T)).mono'
          ((measurable_id.pow_const 4).mul ((measurable_boseSlope.comp
            (hεc.measurable.div_const T)).div_const T)).aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r (hr : 0 < r) => ?_)
        have h0 : 0 < c / T * r := mul_pos (div_pos hc hT) hr
        have h1 : c / T * r ≤ ε r / T := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (hε _ hr.le) hT.le
        have hs := boseSlope_nonneg (h0.trans_le h1)
        rw [norm_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (div_nonneg hs hT.le)),
          ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (antitoneOn_boseSlope h0 (h0.trans_le h1) h1) (pow_nonneg hr.le _)) hT.le
      have hiso := integral_apply_mul_apply_mul_radius hf i
      have hcomp : (∫ p, F' 0 p) v i = ∫ p, F' 0 p v i := by
        rw [ContinuousLinearMap.integral_apply hi]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).integral_comp_comm
          (hi.apply_continuousLinearMap v)).symm
      have hpt : ∀ p, F' 0 p v i
          = ∑ j, v j * (p i * p j * (boseSlope (ε (radius p) / T) / T)) := by
        intro p
        have e : F' 0 p = (boseSlope (ε (radius p) / T) / T) • (D p).smulRight p := by
          simp only [hF', dotProduct_zero, sub_zero]
        rw [e]
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply, hDv,
          smul_eq_mul, dotProduct, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hcomp]
      simp only [hpt]
      rw [integral_finsetSum _ fun j _ => (hiso j).1.const_mul _]
      simp only [integral_const_mul, (hiso _).2, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply,
        id_eq, smul_eq_mul]
      have e : ∫ p : Fin 3 → ℝ, radius p ^ 2 * (boseSlope (ε (radius p) / T) / T)
          = (∫ p : Fin 3 → ℝ, radius p ^ 2 * boseSlope (ε (radius p) / T)) / T := by
        rw [← integral_div]
        exact integral_congr_ae (ae_of_all _ fun p => by ring)
      rw [e]
      ring
    rwa [hval] at hmain
  · refine hae.mono fun p hp w hw => ?_
    have hr := radius_pos hp
    have h0 : 0 < a * radius p := mul_pos ha0 hr
    have h1 : a * radius p ≤ (ε (radius p) - p ⬝ᵥ w) / T :=
      drift_argument_ge hε hT (hball w hw)
    have hs := boseSlope_nonneg (h0.trans_le h1)
    have hn : ‖p‖ ≤ radius p :=
      (pi_norm_le_iff_of_nonneg hr.le).2 fun i => abs_apply_le_radius p i
    have hDn : ‖D p‖ ≤ 3 * radius p := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [hDv, Real.norm_eq_abs, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i ∈ Finset.univ, |p i * v i| ≤ radius p * ‖v‖ := fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (abs_apply_le_radius p i) (norm_le_pi_norm v i) (abs_nonneg _) hr.le
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    simp only [hF']
    rw [norm_smul, norm_div, norm_of_nonneg hs, norm_of_nonneg hT.le,
      ContinuousLinearMap.norm_smulRight_apply, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hT.le
    refine (mul_le_mul (antitoneOn_boseSlope h0 (h0.trans_le h1) h1)
      (mul_le_mul hDn hn (norm_nonneg _) (by positivity)) (by positivity)
      (boseSlope_nonneg h0)).trans_eq ?_
    ring
  · refine hae.mono fun p hp w hw => ?_
    have hr := radius_pos hp
    have h0 : 0 < (ε (radius p) - p ⬝ᵥ w) / T :=
      (mul_pos ha0 hr).trans_le (drift_argument_ge hε hT (hball w hw))
    have hd : HasFDerivAt (fun w : Fin 3 → ℝ => (ε (radius p) - p ⬝ᵥ w) / T)
        (-(T⁻¹ • D p)) w := by
      have h := ((D p).hasFDerivAt (x := w)).const_sub (ε (radius p)) |>.mul_const T⁻¹
      simp only [hDv, ← div_eq_mul_inv] at h
      rwa [smul_neg] at h
    have h := ((hasDerivAt_bose h0.ne').comp_hasFDerivAt w hd).smul_const p
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [hF', ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, FunLike.coe_neg,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul, smul_smul]
    congr 1
    ring

end PhysicsMath.Mathematics
