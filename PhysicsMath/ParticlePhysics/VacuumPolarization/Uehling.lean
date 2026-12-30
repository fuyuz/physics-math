module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.YukawaFourier
public import PhysicsMath.ParticlePhysics.VacuumPolarization.Dispersion
public import PhysicsMath.PlasmaPhysics.Screening.Basic

/-!
# Coulomb's law at short distances: the potential of Uehling

A point charge `Ze` attracts an electron with the potential `V(r) = -(Zα/r)(1 + U(r))`,

`U(r) = (2α/3π) ∫₁^∞ e^{-2mru} (1 + 1/(2u²)) √(u² - 1)/u² du`.

The correction `V_U = -(Zα/r) U` is a superposition of screened potentials, and its Fourier
transform is `-4πZα Π̂(-k²)/k²`: to first order in `Π̂` it is the change of the amplitude of one
photon from `-4πZα/k²` to `-4πZα/(k² (1 - Π̂(-k²)))`.

## Physical assumptions
Those of `Tensor.lean`; no postulate is added. That a static potential is the Fourier transform of
the amplitude of one photon (Born's approximation) is an input of this interpretation.

## Main definitions
- `uehlingFunction α m r`, `uehlingPotential Z α m x`

## Main results
- `integral_cexp_inner_mul_uehlingPotential`: the Fourier transform
- `uehlingPotential_eq_integral_debyePotential`: superposition of screened potentials

The size of the correction is in `UehlingAsymptotics.lean` and `UehlingDensity.lean`.

## Not covered
The screening of the nucleus by its own size; higher orders in `α` and `Zα`.

## References
- E. A. Uehling, *Polarization Effects in the Positron Theory*, Phys. Rev. 48, 55 (1935)
- J. Schwinger, *Quantum Electrodynamics. II. Vacuum Polarization and Self-Energy*, Phys. Rev.
  75, 651 (1949)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open Complex MeasureTheory Set Filter PhysicsMath.Mathematics PhysicsMath.PlasmaPhysics
open scoped Real Topology

variable {Z α m r u : ℝ}

/-- The weight `(1 + 1/(2u²)) √(u² - 1)/u²`. -/
noncomputable def uehlingWeight (u : ℝ) : ℝ := (1 + 1 / (2 * u ^ 2)) * √(u ^ 2 - 1) / u ^ 2

/-- **Uehling's function** `U(r)`. -/
noncomputable def uehlingFunction (α m r : ℝ) : ℝ :=
  2 * α / (3 * π) * ∫ u in Ioi (1 : ℝ), Real.exp (-(2 * m * r * u)) * uehlingWeight u

/-- **The correction of Uehling to the potential energy** of an electron in the field of the
charge `Ze`, `V_U = -(Zα/r) U(r)`. -/
noncomputable def uehlingPotential (Z α m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(Z * α / ‖x‖) * uehlingFunction α m ‖x‖

/-! ### The weight -/

theorem uehlingWeight_nonneg (u : ℝ) : 0 ≤ uehlingWeight u := by
  unfold uehlingWeight
  positivity

theorem measurable_uehlingWeight : Measurable uehlingWeight := by
  unfold uehlingWeight
  fun_prop

theorem uehlingWeight_pos (hu : 1 < u) : 0 < uehlingWeight u := by
  have h1 : 0 < u := one_pos.trans hu
  have h2 : 0 < u ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hu two_ne_zero)
  exact div_pos (mul_pos (by positivity) (Real.sqrt_pos.2 h2)) (pow_pos h1 2)

private theorem uehlingWeight_eq (hu : 1 ≤ u) :
    uehlingWeight u = (1 + u⁻¹ ^ 2 / 2) * √(1 - u⁻¹ ^ 2) * u⁻¹ := by
  have h0 : 0 < u := one_pos.trans_le hu
  have h : √(u ^ 2 - 1) = u * √(1 - u⁻¹ ^ 2) := by
    have e : u ^ 2 - 1 = u ^ 2 * (1 - u⁻¹ ^ 2) := by
      field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0.le]
  rw [uehlingWeight, h]
  field_simp

/-- `1/u - 1/u³ ≤ g(u) ≤ 1/u`. -/
theorem uehlingWeight_mem (hu : 1 ≤ u) : uehlingWeight u ∈ Icc (u⁻¹ - u⁻¹ ^ 3) u⁻¹ := by
  have h0 : 0 < u := one_pos.trans_le hu
  have hi : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  have hi0 : 0 ≤ u⁻¹ := inv_nonneg.2 h0.le
  set t := u⁻¹ ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := pow_le_one₀ hi0 hi
  set s := √(1 - t) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.2 ht1)
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 (sub_le_self _ ht0)
  have hlo : 1 - t ≤ (1 + t / 2) * s := by
    have h1 : 1 - t ≤ s := by nlinarith [mul_le_mul_of_nonneg_left hs1 hs0]
    exact h1.trans (le_mul_of_one_le_left hs0 (by linarith))
  have hhi : (1 + t / 2) * s ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (mul_nonneg (by linarith) hs0) two_ne_zero).1 ?_
    rw [mul_pow, hs2]
    nlinarith [mul_nonneg ht0 ht0, pow_nonneg ht0 3]
  rw [uehlingWeight_eq hu, ← ht, ← hs]
  constructor
  · have e : u⁻¹ - u⁻¹ ^ 3 = (1 - t) * u⁻¹ := by
      rw [ht]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hlo hi0
  · exact mul_le_of_le_one_left hi0 hhi

theorem integrableOn_exp_mul_uehlingWeight {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u => Real.exp (-(a * u)) * uehlingWeight u) (Ioi 1) := by
  have h : IntegrableOn (fun u => Real.exp (-a * u)) (Ioi 1) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 1
  refine h.mono' ?_ ?_
  · exact ((by fun_prop : Measurable fun u => Real.exp (-(a * u))).mul
      measurable_uehlingWeight).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun u (hu : 1 < u) => ?_
    have h1 : uehlingWeight u ≤ 1 :=
      (uehlingWeight_mem hu.le).2.trans (inv_le_one_of_one_le₀ hu.le)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (uehlingWeight_nonneg _)), neg_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le h1

theorem uehlingFunction_pos (hα : 0 < α) (hm : 0 < m) (hr : 0 < r) :
    0 < uehlingFunction α m r := by
  have hπ := Real.pi_pos
  refine mul_pos (by positivity) ?_
  have hmr : 0 < 2 * m * r := by positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · refine lt_of_lt_of_le (b := volume (Ioi (1 : ℝ))) (by simp) (measure_mono fun u hu => ?_)
    exact ⟨(mul_pos (Real.exp_pos _) (uehlingWeight_pos hu)).ne', hu⟩
  · exact ae_of_all _ fun u => mul_nonneg (Real.exp_pos _).le (uehlingWeight_nonneg u)
  · exact integrableOn_exp_mul_uehlingWeight hmr

theorem integrableOn_uehlingWeight_div_sq :
    IntegrableOn (fun u => uehlingWeight u / u ^ 2) (Ioi 1) := by
  have h : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  refine h.mono' ?_ ?_
  · exact (measurable_uehlingWeight.div (by fun_prop)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun u (hu : 1 < u) => ?_
    have h0 : 0 < u := one_pos.trans hu
    have h1 : uehlingWeight u ≤ 1 :=
      (uehlingWeight_mem hu.le).2.trans (inv_le_one_of_one_le₀ hu.le)
    rw [Real.norm_of_nonneg (div_nonneg (uehlingWeight_nonneg _) (sq_nonneg _)),
      Real.rpow_neg h0.le, Real.rpow_two, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (sq_nonneg _)) h1

/-- `∫₁^∞ g(u)/u² du = 2/5`. -/
theorem integral_uehlingWeight_div_sq :
    ∫ u in Ioi (1 : ℝ), uehlingWeight u / u ^ 2 = 2 / 5 := by
  set v : ℝ → ℝ := fun u => 1 - (u ^ 2)⁻¹ with hv
  set F : ℝ → ℝ := fun u => v u * √(v u) * (1 / 2 - v u / 10) with hF
  have hvc : ContinuousOn v (Ici 1) := by
    refine continuousOn_const.sub ((continuousOn_id.pow 2).inv₀ fun u (hu : 1 ≤ u) => ?_)
    exact pow_ne_zero 2 (one_pos.trans_le hu).ne'
  have hFc : ContinuousWithinAt F (Ici 1) 1 :=
    ((hvc.mul hvc.sqrt).mul (continuousOn_const.sub (hvc.div_const _))) 1 self_mem_Ici
  have hderiv : ∀ u ∈ Ioi (1 : ℝ), HasDerivAt F (uehlingWeight u / u ^ 2) u := by
    intro u (hu : 1 < u)
    have h0 : 0 < u := one_pos.trans hu
    have hvpos : 0 < v u := by
      refine sub_pos.2 (inv_lt_one_of_one_lt₀ ?_)
      exact one_lt_pow₀ hu two_ne_zero
    have hdv : HasDerivAt v (2 * u / (u ^ 2) ^ 2) u := by
      refine (((hasDerivAt_pow 2 u).fun_inv (pow_ne_zero 2 h0.ne')).const_sub 1).congr_deriv ?_
      push_cast
      ring
    have h := (hdv.mul (hdv.sqrt hvpos.ne')).mul ((hdv.div_const 10).const_sub (1 / 2))
    refine h.congr_deriv ?_
    have hs : √(v u) ≠ 0 := (Real.sqrt_pos.2 hvpos).ne'
    have hsq : √(v u) ^ 2 = v u := Real.sq_sqrt hvpos.le
    have hw : uehlingWeight u = (1 + (u ^ 2)⁻¹ / 2) * √(v u) * u⁻¹ := by
      rw [uehlingWeight_eq hu.le, inv_pow]
    have hvu : v u = 1 - (u ^ 2)⁻¹ := rfl
    simp only [Pi.mul_apply]
    rw [hw]
    set s := √(v u) with hsdef
    rw [← hsq]
    have hu2 : (u ^ 2)⁻¹ = 1 - s ^ 2 := by
      rw [hsq, hvu]
      ring
    have e : (u ^ 2) ^ 2 = u ^ 4 := by ring
    rw [hu2, e]
    have hs2 : s ^ 2 = 1 - (u ^ 2)⁻¹ := hsq
    field_simp
    have e2 : u ^ 2 * (1 - s ^ 2) = 1 := by
      rw [← hu2, mul_inv_cancel₀ (pow_ne_zero 2 h0.ne')]
    linear_combination (0 : ℝ) * e2
  have hlim : Tendsto F atTop (𝓝 (2 / 5)) := by
    have h1 : Tendsto v atTop (𝓝 1) := by
      simpa using ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop).const_sub (1 : ℝ)
    have h := (h1.mul h1.sqrt).mul ((h1.div_const 10).const_sub (1 / 2))
    have e : (1 : ℝ) * √1 * (1 / 2 - 1 / 10) = 2 / 5 := by
      rw [Real.sqrt_one]
      norm_num
    rwa [e] at h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hFc hderiv integrableOn_uehlingWeight_div_sq hlim]
  have h1 : F 1 = 0 := by simp [hF, hv]
  rw [h1, sub_zero]

/-! ### The Fourier transform -/

/-- The potential as a superposition of potentials of Yukawa's form. -/
theorem uehlingPotential_eq_integral (Z α m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    uehlingPotential Z α m x = -(Z * α) * (2 * α / (3 * π)) * ∫ u in Ioi (1 : ℝ),
      uehlingWeight u * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖) := by
  have h : ∫ u in Ioi (1 : ℝ), uehlingWeight u * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖)
      = (∫ u in Ioi (1 : ℝ), Real.exp (-(2 * m * ‖x‖ * u)) * uehlingWeight u) / ‖x‖ := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have e : 2 * m * u * ‖x‖ = 2 * m * ‖x‖ * u := by ring
    rw [e]
    ring
  rw [h, uehlingPotential, uehlingFunction]
  ring

/-- **The correction is a superposition of screened potentials** with the ranges
`1/(2mu) ≤ 1/(2m)`. -/
theorem uehlingPotential_eq_integral_debyePotential (Z α m : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    uehlingPotential Z α m x = -(Z * α) * (8 * α / 3) * ∫ u in Ioi (1 : ℝ),
      uehlingWeight u * debyePotential 1 (1 / (2 * m * u)) (WithLp.ofLp x) := by
  have h : ∀ u : ℝ, uehlingWeight u * debyePotential 1 (1 / (2 * m * u)) (WithLp.ofLp x)
      = (4 * π)⁻¹ * (uehlingWeight u * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖)) := by
    intro u
    have e : -‖x‖ / (1 / (2 * m * u)) = -(2 * m * u * ‖x‖) := by
      rw [div_div_eq_mul_div, div_one]
      ring
    rw [debyePotential, radius_eq_norm, WithLp.toLp_ofLp, e]
    ring
  simp only [h]
  rw [uehlingPotential_eq_integral, integral_const_mul]
  generalize ∫ u in Ioi (1 : ℝ),
    uehlingWeight u * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖) = J
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- The integrals over `x` of `|x|^n` times a potential of Yukawa's form, `n ≤ 1`. -/
private theorem integral_norm_pow_mul_exp_neg_div_le {m u : ℝ} (hm : 0 < m) (hu : 0 < u) {n : ℕ}
    (hn : n ≤ 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
        ‖x‖ ^ n * Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖) ∧
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ n * Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖
        ≤ (π / m ^ 2 + π / m ^ 3) / u ^ 2 * (1 + u⁻¹) := by
  have hμ : 0 < 2 * m * u := by positivity
  have hπ := Real.pi_pos
  interval_cases n
  · simp only [pow_zero, one_mul]
    refine ⟨integrable_exp_neg_div_norm hμ, ?_⟩
    have h := integral_cexp_inner_mul_exp_neg_div_norm hμ 0
    simp only [inner_zero_left, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul,
      norm_zero] at h
    rw [integral_complex_ofReal, ofReal_inj] at h
    rw [h]
    have e : 4 * π / (0 ^ 2 + (2 * m * u) ^ 2) = π / m ^ 2 / u ^ 2 := by
      field_simp
      ring
    rw [e]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (inv_nonneg.2 hu.le)))
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  · have e : (fun x : EuclideanSpace ℝ (Fin 3) =>
          ‖x‖ ^ 1 * Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖)
        =ᵐ[volume] fun x => ‖x‖ ^ 0 * Real.exp (-(2 * m * u * ‖x‖)) := by
      filter_upwards [Measure.ae_ne volume 0] with x hx
      have := norm_ne_zero_iff.2 hx
      field_simp
    refine ⟨(integrable_norm_pow_mul_exp_neg_norm hμ 0).congr e.symm, ?_⟩
    rw [integral_congr_ae e, integral_norm_pow_mul_exp_neg_norm hμ]
    have e2 : 4 * π * (((0 + 2).factorial : ℝ) / (2 * m * u) ^ (0 + 3))
        = π / m ^ 3 / u ^ 2 * u⁻¹ := by
      rw [Nat.factorial_two]
      push_cast
      field_simp
      ring
    rw [e2]
    refine mul_le_mul ?_ (le_add_of_nonneg_left zero_le_one) (inv_nonneg.2 hu.le)
      (by positivity)
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)

/-- The product of the weight, the function and the screened potential is integrable over `u`
and `x`. -/
private theorem integrable_uncurry_uehling {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : n ≤ 1)
    {h : EuclideanSpace ℝ (Fin 3) → ℂ} (hh : Measurable h) (hb : ∀ x, ‖h x‖ ≤ ‖x‖ ^ n) :
    Integrable (Function.uncurry fun (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) =>
        (uehlingWeight u : ℂ) * (h x * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖ : ℝ)))
      ((volume.restrict (Ioi (1 : ℝ))).prod volume) := by
  set f : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun u x =>
    (uehlingWeight u : ℂ) * (h x * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖ : ℝ)) with hf
  have hfm : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioi (1 : ℝ))).prod volume) := by
    have : Measurable (Function.uncurry f) := by
      have h1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 3) => uehlingWeight p.1 :=
        measurable_uehlingWeight.comp measurable_fst
      have h2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 3) => h p.2 := hh.comp measurable_snd
      simp only [hf, Function.uncurry_def]
      exact (measurable_ofReal.comp h1).mul (h2.mul (measurable_ofReal.comp (by fun_prop)))
    exact this.aestronglyMeasurable
  have hnorm : ∀ u x, ‖f u x‖
      ≤ uehlingWeight u * (‖x‖ ^ n * Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖) := by
    intro u x
    have h0 : 0 ≤ Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖ :=
      div_nonneg (Real.exp_pos _).le (norm_nonneg _)
    simp only [hf, norm_mul, norm_real, Real.norm_of_nonneg (uehlingWeight_nonneg u),
      Real.norm_of_nonneg h0, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb x) h0)
      (uehlingWeight_nonneg u)
  have hfi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi (1 : ℝ))).prod volume) := by
    rw [integrable_prod_iff hfm]
    constructor
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun u (hu : 1 < u) => ?_
      refine ((integral_norm_pow_mul_exp_neg_div_le hm (one_pos.trans hu) hn).1.const_mul
        (uehlingWeight u)).mono' ?_
        (ae_of_all _ (hnorm u))
      simp only [Function.uncurry_apply_pair, hf]
      exact Measurable.aestronglyMeasurable
        (measurable_const.mul (hh.mul (measurable_ofReal.comp (by fun_prop))))
    · have hbig := integrableOn_uehlingWeight_div_sq.const_mul (2 * (π / m ^ 2 + π / m ^ 3))
      refine hbig.mono' hfm.norm.integral_prod_right' ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun u (hu : 1 < u) => ?_
      have hu0 : 0 < u := one_pos.trans hu
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [Function.uncurry_apply_pair]
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((integral_norm_pow_mul_exp_neg_div_le hm hu0 hn).1.const_mul (uehlingWeight u))
        (ae_of_all _ (hnorm u))).trans ?_
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (integral_norm_pow_mul_exp_neg_div_le hm hu0 hn).2
        (uehlingWeight_nonneg u)).trans ?_
      have h2 : 1 + u⁻¹ ≤ 2 := by linarith [inv_le_one_of_one_le₀ hu.le]
      have hπ := Real.pi_pos
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
        (uehlingWeight_nonneg u)).trans_eq ?_
      ring
  exact hfi

/-- Integrals of the potential against a function bounded by `|x|^n`, `n ≤ 1`, may be taken in
either order. -/
theorem integral_mul_uehlingPotential {m : ℝ} (hm : 0 < m) (Z α : ℝ) {n : ℕ}
    (hn : n ≤ 1) {h : EuclideanSpace ℝ (Fin 3) → ℂ} (hh : Measurable h)
    (hb : ∀ x, ‖h x‖ ≤ ‖x‖ ^ n) :
    Integrable (fun x => h x * (uehlingPotential Z α m x : ℂ)) ∧
      ∫ x, h x * (uehlingPotential Z α m x : ℂ)
        = (-(Z * α) * (2 * α / (3 * π)) : ℝ) * ∫ u in Ioi (1 : ℝ), (uehlingWeight u : ℂ)
          * ∫ x, h x * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖ : ℝ) := by
  set f : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun u x =>
    (uehlingWeight u : ℂ) * (h x * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖ : ℝ)) with hf
  have hfm : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioi (1 : ℝ))).prod volume) := by
    have : Measurable (Function.uncurry f) := by
      have h1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 3) => uehlingWeight p.1 :=
        measurable_uehlingWeight.comp measurable_fst
      have h2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 3) => h p.2 := hh.comp measurable_snd
      simp only [hf, Function.uncurry_def]
      exact (measurable_ofReal.comp h1).mul (h2.mul (measurable_ofReal.comp (by fun_prop)))
    exact this.aestronglyMeasurable
  have hfi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi (1 : ℝ))).prod volume) := integrable_uncurry_uehling hm hn hh hb
  have e : (fun x => h x * (uehlingPotential Z α m x : ℂ))
      = fun x => (-(Z * α) * (2 * α / (3 * π)) : ℝ) * ∫ u in Ioi (1 : ℝ), f u x := by
    funext x
    have e1 : ∫ u in Ioi (1 : ℝ), f u x = h x
        * ((∫ u in Ioi (1 : ℝ), uehlingWeight u * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖) : ℝ)
          : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp only [hf, ofReal_mul]
      ring
    rw [e1, uehlingPotential_eq_integral]
    simp only [ofReal_mul]
    ring
  rw [e]
  refine ⟨hfi.integral_prod_right.const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_integral_swap hfi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [hf]
  rw [integral_const_mul]

theorem integrable_uehlingPotential (hm : 0 < m) (Z α : ℝ) :
    Integrable (uehlingPotential Z α m) := by
  have h := (integral_mul_uehlingPotential hm Z α (n := 0) zero_le_one (h := fun _ => 1)
    measurable_const (by simp)).1
  simpa using h.re

/-- The dispersion relation in the variable `s = 4 m² u²`:
`Π̂(-k²) = (2α k²/(3π)) ∫₁^∞ g(u)/(k² + 4m²u²) du`. -/
theorem renormalizedPolarization_eq_integral_uehlingWeight (α : ℝ) (hm : 0 < m) (k : ℝ) :
    renormalizedPolarization α m (-k ^ 2)
      = 2 * α * k ^ 2 / (3 * π)
        * ∫ u in Ioi (1 : ℝ), uehlingWeight u / (k ^ 2 + (2 * m * u) ^ 2) := by
  have hq : -k ^ 2 < 4 * m ^ 2 := by
    have : 0 < 4 * m ^ 2 := by positivity
    linarith [sq_nonneg k]
  set φ : ℝ → ℝ := fun u => 4 * m ^ 2 * u ^ 2 with hφ
  have hmono : StrictMonoOn φ (Ici 1) := fun a (ha : 1 ≤ a) b _ hab =>
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab (zero_le_one.trans ha) two_ne_zero)
      (by positivity)
  have himage : φ '' Ioi 1 = Ioi (4 * m ^ 2) := by
    ext s
    constructor
    · rintro ⟨u, hu : 1 < u, rfl⟩
      exact lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ hu two_ne_zero)
    · intro (hs : 4 * m ^ 2 < s)
      have h4 : 0 < 4 * m ^ 2 := by positivity
      have h1 : 1 < s / (4 * m ^ 2) := (one_lt_div h4).2 hs
      refine ⟨√(s / (4 * m ^ 2)), ?_, ?_⟩
      · exact Real.lt_sqrt_of_sq_lt (by rwa [one_pow])
      · simp only [hφ]
        rw [Real.sq_sqrt (one_pos.trans h1).le, mul_div_cancel₀ _ h4.ne']
  have hsubst := integral_image_eq_integral_abs_deriv_smul (s := Ioi (1 : ℝ)) (f := φ)
    (f' := fun u => 8 * m ^ 2 * u) measurableSet_Ioi
    (fun u _ => (((hasDerivAt_pow 2 u).const_mul (4 * m ^ 2)).congr_deriv
      (by push_cast; ring)).hasDerivWithinAt)
    (hmono.mono Ioi_subset_Ici_self).injOn
    (fun s => absorptivePart α m s / (s * (s - -k ^ 2)))
  rw [himage] at hsubst
  rw [dispersion_relation α hm.ne' hq, hsubst, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) => ?_
  have hu0 : 0 < u := one_pos.trans hu
  have hβ : √(1 - 4 * m ^ 2 / φ u) = √(u ^ 2 - 1) / u := by
    have e : 1 - 4 * m ^ 2 / φ u = (u ^ 2 - 1) / u ^ 2 := by
      simp only [hφ]
      field_simp
    rw [e, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hu0.le]
  have hden : k ^ 2 + (2 * m * u) ^ 2 ≠ 0 := by positivity
  have hden' : 4 * m ^ 2 * u ^ 2 + k ^ 2 ≠ 0 := by positivity
  simp only [absorptivePart, uehlingWeight, hβ, smul_eq_mul, sub_neg_eq_add]
  rw [abs_of_pos (by positivity : (0 : ℝ) < 8 * m ^ 2 * u)]
  simp only [hφ]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **The Fourier transform of the correction** is `-4πZα Π̂(-k²)/k²`. -/
theorem integral_cexp_inner_mul_uehlingPotential (hm : 0 < m) (Z α : ℝ)
    {k : EuclideanSpace ℝ (Fin 3)} (hk : k ≠ 0) :
    ∫ x, cexp (-(I * (inner ℝ k x : ℝ))) * (uehlingPotential Z α m x : ℂ)
      = (-(4 * π * Z * α) * renormalizedPolarization α m (-‖k‖ ^ 2) / ‖k‖ ^ 2 : ℝ) := by
  have h := (integral_mul_uehlingPotential hm Z α (n := 0) zero_le_one
    (h := fun x => cexp (-(I * (inner ℝ k x : ℝ)))) (by fun_prop)
    (fun x => by rw [norm_exp]; simp)).2
  have hin : ∫ u in Ioi (1 : ℝ), (uehlingWeight u : ℂ)
        * ∫ x, cexp (-(I * (inner ℝ k x : ℝ))) * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖ : ℝ)
      = ((4 * π * ∫ u in Ioi (1 : ℝ), uehlingWeight u / (‖k‖ ^ 2 + (2 * m * u) ^ 2) : ℝ)
        : ℂ) := by
    rw [← integral_const_mul, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) => ?_
    have hμ : 0 < 2 * m * u := mul_pos (by positivity) (one_pos.trans hu)
    rw [integral_cexp_inner_mul_exp_neg_div_norm hμ, ← ofReal_mul]
    congr 1
    ring
  rw [h, hin, ← ofReal_mul, renormalizedPolarization_eq_integral_uehlingWeight α hm]
  congr 1
  have hk0 : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 hk
  have := Real.pi_pos.ne'
  field_simp

end PhysicsMath.ParticlePhysics.VacuumPolarization
