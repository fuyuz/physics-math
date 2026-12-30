module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The outgoing solution of Bessel's equation of order zero

The function `Ψ(x) = 2 e^{ix} ∫_0^∞ e^{-x y²} (1 + i y²/2)^{-1/2} dy` solves
`Ψ'' + Ψ'/x + Ψ = 0` for `x > 0`. Far away it is `√(π/x) e^{ix}`, and at the origin
`x Ψ'(x) → -1 + i`. It is a multiple of the Hankel function `H₀⁽¹⁾`; this identification is not
used.

## Main results
- `hasDerivAt_cylinderWave`, `hasDerivAt_cylinderWaveDeriv`: Bessel's equation
- `tendsto_cylinderWave_atTop`, `tendsto_cylinderWaveDeriv_atTop`: the outgoing form
- `tendsto_mul_cylinderWaveDeriv`: the behaviour at the origin
-/

@[expose] public section

open MeasureTheory Set Filter Complex
open scoped Real Topology

namespace PhysicsMath.Mathematics

/-- The density `(1 + i y²/2)^{-1/2}`. -/
noncomputable def cylinderDensity (y : ℝ) : ℂ :=
  (1 + I * (y ^ 2 / 2 : ℝ)) ^ (((-(1 / 2) : ℝ)) : ℂ)

/-- The moments `∫_0^∞ y^{2n} e^{-x y²} (1 + i y²/2)^{-1/2} dy`. -/
noncomputable def cylinderMoment (n : ℕ) (x : ℝ) : ℂ :=
  ∫ y in Ioi 0, (y ^ (2 * n) * Real.exp (-x * y ^ 2) : ℝ) * cylinderDensity y

/-- **The outgoing cylinder wave** `Ψ(x)`. -/
noncomputable def cylinderWave (x : ℝ) : ℂ :=
  2 * cexp (I * x) * cylinderMoment 0 x

/-- Its derivative. -/
noncomputable def cylinderWaveDeriv (x : ℝ) : ℂ :=
  2 * cexp (I * x) * (I * cylinderMoment 0 x - cylinderMoment 1 x)

private theorem one_add_mem_slitPlane (y : ℝ) : 1 + I * (y ^ 2 / 2 : ℝ) ∈ slitPlane :=
  Or.inl (by simp [-ofReal_div, -ofReal_pow])

private theorem continuous_cylinderDensity : Continuous cylinderDensity :=
  Continuous.cpow (by fun_prop) continuous_const one_add_mem_slitPlane

private theorem norm_cylinderDensity_le (y : ℝ) : ‖cylinderDensity y‖ ≤ 1 := by
  rw [cylinderDensity, norm_cpow_real]
  refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
  refine le_trans ?_ (re_le_norm _)
  simp [-ofReal_div, -ofReal_pow]

private theorem integrableOn_pow_mul_gaussian (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => y ^ k * Real.exp (-b * y ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := k)
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  simpa only [Real.rpow_natCast] using h

private theorem norm_moment_integrand_le (k : ℕ) {x y : ℝ} (hy : 0 ≤ y) :
    ‖((y ^ k * Real.exp (-x * y ^ 2) : ℝ) : ℂ) * cylinderDensity y‖
      ≤ y ^ k * Real.exp (-x * y ^ 2) := by
  have h0 : 0 ≤ y ^ k * Real.exp (-x * y ^ 2) := by positivity
  rw [norm_mul, norm_real, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_right h0 (norm_cylinderDensity_le y)

private theorem integrableOn_moment (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y => ((y ^ (2 * n) * Real.exp (-x * y ^ 2) : ℝ) : ℂ) * cylinderDensity y)
      (Ioi 0) := by
  refine (integrableOn_pow_mul_gaussian (2 * n) hx).mono'
    (Continuous.aestronglyMeasurable
      ((continuous_ofReal.comp (by fun_prop)).mul continuous_cylinderDensity)) ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
    norm_moment_integrand_le _ (le_of_lt hy)

private theorem hasDerivAt_cylinderMoment (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cylinderMoment n) (-cylinderMoment (n + 1) x) x := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (x / 2)) (x₀ := x)
    (F := fun x y => ((y ^ (2 * n) * Real.exp (-x * y ^ 2) : ℝ) : ℂ) * cylinderDensity y)
    (F' := fun x y => -(((y ^ (2 * (n + 1)) * Real.exp (-x * y ^ 2) : ℝ) : ℂ) * cylinderDensity y))
    (bound := fun y => y ^ (2 * (n + 1)) * Real.exp (-(x / 2) * y ^ 2))
    (Ioi_mem_nhds (half_lt_self hx))
    ?_ (integrableOn_moment n hx) (integrableOn_moment (n + 1) hx).neg.aestronglyMeasurable ?_
    (integrableOn_pow_mul_gaussian _ (half_pos hx)) ?_).2
  · rw [integral_neg] at h
    exact h
  · filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (integrableOn_moment n ht).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy t ht
    rw [norm_neg]
    refine (norm_moment_integrand_le _ (le_of_lt hy)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg (le_of_lt hy) _))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt ht)) (sq_nonneg y)
  · filter_upwards with y t _
    have h1 : HasDerivAt (fun t : ℝ => y ^ (2 * n) * Real.exp (-t * y ^ 2))
        (-(y ^ (2 * (n + 1)) * Real.exp (-t * y ^ 2))) t := by
      refine (((hasDerivAt_neg t).mul_const (y ^ 2)).exp.const_mul (y ^ (2 * n))).congr_deriv ?_
      ring
    refine (h1.ofReal_comp.mul_const (cylinderDensity y)).congr_deriv ?_
    push_cast
    ring

/-- The identity of the integration by parts. -/
private theorem cylinderMoment_recursion {x : ℝ} (hx : 0 < x) :
    cylinderMoment 0 x + I * cylinderMoment 1 x - 2 * x * cylinderMoment 1 x
      - I * x * cylinderMoment 2 x = 0 := by
  set F : ℝ → ℂ := fun y => (Real.exp (-x * y ^ 2) : ℂ)
    * (y * (1 + I * (y ^ 2 / 2 : ℝ)) * cylinderDensity y) with hF
  set M : ℕ → ℝ → ℂ := fun n y =>
    ((y ^ (2 * n) * Real.exp (-x * y ^ 2) : ℝ) : ℂ) * cylinderDensity y with hM
  set F' : ℝ → ℂ := fun y => M 0 y + I * M 1 y - 2 * x * M 1 y - I * x * M 2 y with hF'
  have hd : ∀ y : ℝ, HasDerivAt F (F' y) y := by
    intro y
    have hz := slitPlane_ne_zero (one_add_mem_slitPlane y)
    have h1 : HasDerivAt (fun y : ℝ => 1 + I * (y ^ 2 / 2 : ℝ)) (I * y) y := by
      have := ((hasDerivAt_pow 2 y).div_const 2).ofReal_comp.const_mul I
      refine (this.const_add 1).congr_deriv ?_
      push_cast
      ring
    have h2 : HasDerivAt cylinderDensity
        (((-(1 / 2) : ℝ) : ℂ) * (cylinderDensity y / (1 + I * (y ^ 2 / 2 : ℝ))) * (I * y)) y := by
      have hm : (fun y : ℝ => 1 + I * (y ^ 2 / 2 : ℝ)) y ∈ slitPlane := one_add_mem_slitPlane y
      have h := (Complex.hasStrictDerivAt_cpow_const
        (c := ((-(1 / 2) : ℝ) : ℂ)) hm).hasDerivAt.comp y h1
      refine h.congr_deriv ?_
      rw [cpow_sub _ _ hz, cpow_one]
      rfl
    have h3 : HasDerivAt (fun y : ℝ => (Real.exp (-x * y ^ 2) : ℂ))
        ((Real.exp (-x * y ^ 2) * (-x * (2 * y)) : ℝ) : ℂ) y := by
      have := ((hasDerivAt_pow 2 y).const_mul (-x)).exp
      refine this.ofReal_comp.congr_deriv ?_
      push_cast
      ring
    have h4 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    refine (h3.mul ((h4.mul h1).mul h2)).congr_deriv ?_
    simp only [hF', hM, Pi.mul_apply]
    obtain ⟨w, hw⟩ : ∃ w, cylinderDensity y = w * (1 + I * (y ^ 2 / 2 : ℝ)) :=
      ⟨_, (div_mul_cancel₀ _ hz).symm⟩
    rw [hw, mul_div_cancel_right₀ _ hz]
    push_cast
    ring
  have hMi : ∀ n, IntegrableOn (M n) (Ioi 0) := fun n => integrableOn_moment n hx
  have hi : IntegrableOn F' (Ioi 0) :=
    (((hMi 0).add ((hMi 1).const_mul I)).sub ((hMi 1).const_mul (2 * x))).sub
      ((hMi 2).const_mul (I * x))
  have h0 : Tendsto F atTop (𝓝 0) := by
    have hg : ∀ k : ℕ, Tendsto (fun y : ℝ => y ^ k * Real.exp (-x * y ^ 2)) atTop (𝓝 0) := by
      intro k
      have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) x hx
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [eventually_ge_atTop 0] with y hy
        positivity
      · filter_upwards [eventually_ge_atTop 1] with y hy
        rw [Real.rpow_natCast]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (pow_nonneg (zero_le_one.trans hy) _)
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hy two_ne_zero) hx.le
    have h2 := (hg 1).add ((hg 3).div_const 2)
    rw [zero_div, add_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop 0] with y hy
    have hn : ‖1 + I * (y ^ 2 / 2 : ℝ)‖ ≤ 1 + y ^ 2 / 2 := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_one, norm_mul, norm_I, one_mul, norm_real,
        Real.norm_of_nonneg (by positivity)]
    simp only [hF]
    rw [norm_mul, norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hy,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hn hy)
      (norm_cylinderDensity_le y) (norm_nonneg _) (by positivity))
      (Real.exp_pos _).le).trans_eq ?_
    ring
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun y _ => hd y) hi h0
  have hF0 : F 0 = 0 := by simp [hF]
  rw [hF0, sub_zero] at key
  have i1 := (hMi 0).add ((hMi 1).const_mul I)
  have i2 := i1.sub ((hMi 1).const_mul (2 * x))
  have key' : ∫ y in Ioi 0, (M 0 y + I * M 1 y - 2 * x * M 1 y - I * x * M 2 y) = 0 := key
  have j1 : IntegrableOn (fun y => M 0 y + I * M 1 y) (Ioi 0) := i1
  have j2 : IntegrableOn (fun y => M 0 y + I * M 1 y - 2 * x * M 1 y) (Ioi 0) := i2
  have j3 : IntegrableOn (fun y => I * M 1 y) (Ioi 0) := (hMi 1).const_mul I
  have j4 : IntegrableOn (fun y => 2 * x * M 1 y) (Ioi 0) := (hMi 1).const_mul (2 * x)
  have j5 : IntegrableOn (fun y => I * x * M 2 y) (Ioi 0) := (hMi 2).const_mul (I * x)
  rw [integral_sub j2 j5, integral_sub j1 j4, integral_add (hMi 0) j3, integral_const_mul,
    integral_const_mul, integral_const_mul] at key'
  exact key'

private theorem hasDerivAt_cexp_I (x : ℝ) :
    HasDerivAt (fun x : ℝ => 2 * cexp (I * x)) (2 * (I * cexp (I * x))) x := by
  have h : HasDerivAt (fun x : ℝ => I * (x : ℂ)) I x := by
    simpa using (hasDerivAt_id x).ofReal_comp.const_mul I
  exact (h.cexp.const_mul 2).congr_deriv (by ring)

theorem hasDerivAt_cylinderWave {x : ℝ} (hx : 0 < x) :
    HasDerivAt cylinderWave (cylinderWaveDeriv x) x := by
  refine ((hasDerivAt_cexp_I x).mul (hasDerivAt_cylinderMoment 0 hx)).congr_deriv ?_
  rw [cylinderWaveDeriv]
  ring

/-- **Bessel's equation** of order zero, `Ψ'' = -Ψ'/x - Ψ`. -/
theorem hasDerivAt_cylinderWaveDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt cylinderWaveDeriv (-cylinderWaveDeriv x / x - cylinderWave x) x := by
  refine ((hasDerivAt_cexp_I x).mul (((hasDerivAt_cylinderMoment 0 hx).const_mul I).sub
    (hasDerivAt_cylinderMoment 1 hx))).congr_deriv ?_
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h2 : cylinderMoment (1 + 1) x
      = -I * (cylinderMoment 0 x + I * cylinderMoment 1 x - 2 * x * cylinderMoment 1 x) / x := by
    rw [eq_div_iff hx']
    linear_combination I * cylinderMoment_recursion hx
      + (x * cylinderMoment 2 x) * I_sq
  simp only [Pi.sub_apply, cylinderWaveDeriv, cylinderWave, h2]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- The moments after the substitution `y = t/√x`. -/
private theorem sqrt_pow_mul_cylinderMoment (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (√x : ℂ) ^ (2 * n + 1) * cylinderMoment n x
      = ∫ t in Ioi 0,
        ((t ^ (2 * n) * Real.exp (-1 * t ^ 2) : ℝ) : ℂ) * cylinderDensity (t / √x) := by
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have h := integral_comp_mul_left_Ioi (fun t : ℝ =>
    ((t ^ (2 * n) * Real.exp (-1 * t ^ 2) : ℝ) : ℂ) * cylinderDensity (t / √x)) 0 hs
  rw [mul_zero] at h
  have e : ∀ y : ℝ, (((√x * y) ^ (2 * n) * Real.exp (-1 * (√x * y) ^ 2) : ℝ) : ℂ)
        * cylinderDensity (√x * y / √x)
      = (√x : ℂ) ^ (2 * n)
        * (((y ^ (2 * n) * Real.exp (-x * y ^ 2) : ℝ) : ℂ) * cylinderDensity y) := by
    intro y
    rw [mul_div_cancel_left₀ _ hs.ne']
    have e2 : -1 * (√x * y) ^ 2 = -x * y ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx.le]
      ring
    rw [e2, mul_pow]
    push_cast
    ring
  simp only [e] at h
  rw [integral_const_mul, real_smul, ofReal_inv] at h
  rw [pow_succ', mul_assoc, cylinderMoment, h, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hs.ne')]

private theorem tendsto_sqrt_pow_mul_cylinderMoment (n : ℕ) :
    Tendsto (fun x : ℝ => (√x : ℂ) ^ (2 * n + 1) * cylinderMoment n x) atTop
      (𝓝 (∫ t in Ioi 0, ((t ^ (2 * n) * Real.exp (-1 * t ^ 2) : ℝ) : ℂ))) := by
  have h : Tendsto (fun x : ℝ => ∫ t in Ioi 0,
        ((t ^ (2 * n) * Real.exp (-1 * t ^ 2) : ℝ) : ℂ) * cylinderDensity (t / √x)) atTop
      (𝓝 (∫ t in Ioi 0, ((t ^ (2 * n) * Real.exp (-1 * t ^ 2) : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => t ^ (2 * n) * Real.exp (-1 * t ^ 2)) (Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_) (integrableOn_pow_mul_gaussian _ one_pos) ?_
    · exact Continuous.aestronglyMeasurable ((continuous_ofReal.comp (by fun_prop)).mul
        (continuous_cylinderDensity.comp (by fun_prop)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h0 : 0 ≤ t ^ (2 * n) * Real.exp (-1 * t ^ 2) := by
        have := le_of_lt (mem_Ioi.1 ht)
        positivity
      rw [norm_mul, norm_real, Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_right h0 (norm_cylinderDensity_le _)
    · filter_upwards with t
      have h1 : Tendsto (fun x : ℝ => t / √x) atTop (𝓝 0) :=
        Real.tendsto_sqrt_atTop.const_div_atTop t
      have h2 := (continuous_cylinderDensity.tendsto 0).comp h1
      have e : cylinderDensity 0 = 1 := by simp [cylinderDensity]
      rw [e] at h2
      simpa using h2.const_mul _
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (sqrt_pow_mul_cylinderMoment n hx).symm

private theorem tendsto_sqrt_mul_moment_zero :
    Tendsto (fun x : ℝ => (√x : ℂ) * cylinderMoment 0 x) atTop (𝓝 ((√π / 2 : ℝ) : ℂ)) := by
  have h := tendsto_sqrt_pow_mul_cylinderMoment 0
  simp only [mul_zero, zero_add, pow_one, pow_zero, one_mul] at h
  rwa [integral_complex_ofReal, integral_gaussian_Ioi, div_one] at h

private theorem tendsto_sqrt_mul_moment_one :
    Tendsto (fun x : ℝ => (√x : ℂ) * cylinderMoment 1 x) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    tendsto_inv_atTop_zero.ofReal
  have h := (tendsto_sqrt_pow_mul_cylinderMoment 1).mul hi
  rw [ofReal_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have e : (√x : ℂ) ^ 2 = x := by rw [← ofReal_pow, Real.sq_sqrt hx.le]
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [show 2 * 1 + 1 = 2 + 1 from rfl, pow_succ, e, ofReal_inv]
  field_simp

/-- **Far away the wave is** `√(π/x) e^{ix}`. -/
theorem tendsto_cylinderWave_atTop :
    Tendsto (fun x : ℝ => (√x : ℂ) * cylinderWave x * cexp (-(I * x))) atTop (𝓝 (√π : ℂ)) := by
  have h := tendsto_sqrt_mul_moment_zero.const_mul 2
  have e : (2 : ℂ) * ((√π / 2 : ℝ) : ℂ) = (√π : ℂ) := by
    push_cast
    ring
  rw [e] at h
  refine h.congr fun x => ?_
  rw [cylinderWave, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]

theorem tendsto_cylinderWaveDeriv_atTop :
    Tendsto (fun x : ℝ => (√x : ℂ) * cylinderWaveDeriv x * cexp (-(I * x))) atTop
      (𝓝 (I * √π)) := by
  have h := ((tendsto_sqrt_mul_moment_zero.const_mul I).sub tendsto_sqrt_mul_moment_one).const_mul 2
  have e : (2 : ℂ) * (I * ((√π / 2 : ℝ) : ℂ) - 0) = I * √π := by
    push_cast
    ring
  rw [e] at h
  refine h.congr fun x => ?_
  rw [cylinderWaveDeriv, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]

/-- `u (1 + i u²/2)^{-1/2} = (u⁻² + i/2)^{-1/2}`. -/
private theorem mul_cylinderDensity {u : ℝ} (hu : 0 < u) :
    (u : ℂ) * cylinderDensity u = (((u ^ 2)⁻¹ : ℝ) + I / 2) ^ (((-(1 / 2) : ℝ)) : ℂ) := by
  have h0 : (0 : ℝ) ≤ (u ^ 2)⁻¹ := by positivity
  have e : (((u ^ 2)⁻¹ : ℝ) : ℂ) + I / 2
      = (((u ^ 2)⁻¹ : ℝ) : ℂ) * (1 + I * (u ^ 2 / 2 : ℝ)) := by
    have : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
    push_cast
    field_simp
  have e2 : (((u ^ 2)⁻¹ : ℝ) : ℂ) ^ (((-(1 / 2) : ℝ)) : ℂ) = (u : ℂ) := by
    rw [← ofReal_cpow h0, Real.inv_rpow (sq_nonneg u), Real.rpow_neg (sq_nonneg u), inv_inv,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hu.le]
  have harg : ((((u ^ 2)⁻¹ : ℝ) : ℂ)).arg = 0 := arg_ofReal_of_nonneg h0
  have h : (((u ^ 2)⁻¹ : ℝ) : ℂ).arg + (1 + I * (u ^ 2 / 2 : ℝ)).arg ∈ Ioc (-π) π := by
    rw [harg, zero_add]
    exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  rw [e, mul_cpow h, e2, cylinderDensity]

private theorem half_I_cpow : (I / 2) ^ (((-(1 / 2) : ℝ)) : ℂ) = 1 - I := by
  have h1 : ((1 + I) / 2) ^ 2 = I / 2 := by
    linear_combination (1 / 4 : ℂ) * I_sq
  have h2 : (I / 2) ^ ((2 : ℕ) : ℂ)⁻¹ = (1 + I) / 2 := by
    rw [← h1]
    have habs : |((1 + I) / 2).arg| < π / 2 :=
      abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simp))
    obtain ⟨h3, h4⟩ := abs_lt.1 habs
    exact pow_cpow_nat_inv (by exact_mod_cast h3) (by exact_mod_cast h4.le)
  have e : (((-(1 / 2) : ℝ)) : ℂ) = -((2 : ℕ) : ℂ)⁻¹ := by
    push_cast
    ring
  rw [e, cpow_neg, h2]
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination (-(1 / 2) : ℂ) * I_sq

private theorem norm_mul_cylinderDensity_le {u : ℝ} (hu : 0 < u) :
    ‖(u : ℂ) * cylinderDensity u‖ ≤ (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ) := by
  rw [mul_cylinderDensity hu, norm_cpow_real]
  refine Real.rpow_le_rpow_of_nonpos (by norm_num) ?_ (by norm_num)
  refine le_trans (le_of_eq ?_) (im_le_norm _)
  rw [add_im, ofReal_im, zero_add, div_ofNat_im, I_im]

private theorem tendsto_mul_cylinderDensity :
    Tendsto (fun u : ℝ => (u : ℂ) * cylinderDensity u) atTop (𝓝 (1 - I)) := by
  have h1 : Tendsto (fun u : ℝ => (((u ^ 2)⁻¹ : ℝ) : ℂ) + I / 2) atTop (𝓝 (I / 2)) := by
    have h0 : Tendsto (fun u : ℝ => (u ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    have h3 : Tendsto (fun u : ℝ => (((u ^ 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) := h0.ofReal
    rw [ofReal_zero] at h3
    have h4 := h3.add_const (I / 2)
    rwa [zero_add] at h4
  have h2 := h1.cpow (tendsto_const_nhds (x := (((-(1 / 2) : ℝ)) : ℂ)))
    (Or.inr (by rw [div_ofNat_im, I_im]; norm_num))
  rw [half_I_cpow] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  exact (mul_cylinderDensity hu).symm

private theorem tendsto_mul_moment_one :
    Tendsto (fun x : ℝ => (x : ℂ) * cylinderMoment 1 x) (𝓝[>] 0) (𝓝 ((1 - I) / 2)) := by
  set B : ℝ := (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ) with hB
  have h : Tendsto (fun x : ℝ => ∫ t in Ioi 0, ((t ^ 1 * Real.exp (-1 * t ^ 2) : ℝ) : ℂ)
        * (((t / √x : ℝ) : ℂ) * cylinderDensity (t / √x))) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi 0, ((t ^ 1 * Real.exp (-1 * t ^ 2) : ℝ) : ℂ) * (1 - I))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => t ^ 1 * Real.exp (-1 * t ^ 2) * B) (Eventually.of_forall fun x => ?_) ?_
      ((integrableOn_pow_mul_gaussian 1 one_pos).mul_const B) ?_
    · exact Continuous.aestronglyMeasurable ((continuous_ofReal.comp (by fun_prop)).mul
        ((continuous_ofReal.comp (by fun_prop)).mul
          (continuous_cylinderDensity.comp (by fun_prop))))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h0 : 0 ≤ t ^ 1 * Real.exp (-1 * t ^ 2) := by
        have := le_of_lt (mem_Ioi.1 ht)
        positivity
      rw [norm_mul, norm_real, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left
        (norm_mul_cylinderDensity_le (div_pos ht (Real.sqrt_pos.2 hx))) h0
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 : Tendsto (fun x : ℝ => t / √x) (𝓝[>] 0) atTop := by
        have h0 : Tendsto (fun x : ℝ => √x) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
            rwa [Real.sqrt_zero] at this
          · filter_upwards [self_mem_nhdsWithin] with x hx using Real.sqrt_pos.2 hx
        exact (tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop ht
      exact (tendsto_mul_cylinderDensity.comp h1).const_mul _
  have e : (∫ t in Ioi 0, ((t ^ 1 * Real.exp (-1 * t ^ 2) : ℝ) : ℂ) * (1 - I)) = (1 - I) / 2 := by
    have h1 : ∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-1 * t ^ 2) = 1 / 2 := by
      have := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1) two_pos
        (by norm_num) one_pos
      simp only [Real.rpow_one, Real.rpow_two] at this
      simp only [pow_one]
      rw [this]
      norm_num
    rw [integral_mul_const, integral_complex_ofReal, h1]
    push_cast
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have hs' : (√x : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have e2 : (x : ℂ) = (√x : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt (le_of_lt hx)]
  have e3 : (x : ℂ) * cylinderMoment 1 x
      = (√x : ℂ)⁻¹ * ((√x : ℂ) ^ (2 * 1 + 1) * cylinderMoment 1 x) := by
    rw [show 2 * 1 + 1 = 2 + 1 from rfl, pow_succ', ← e2]
    field_simp
  rw [e3, sqrt_pow_mul_cylinderMoment 1 hx, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  push_cast
  field_simp

private theorem tendsto_mul_moment_zero :
    Tendsto (fun x : ℝ => (x : ℂ) * cylinderMoment 0 x) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => √x * (√π / 2)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).mul_const (√π / 2)
    rwa [Real.sqrt_zero, zero_mul] at this
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hM : ‖cylinderMoment 0 x‖ ≤ √(π / x) / 2 := by
    rw [← integral_gaussian_Ioi]
    refine norm_integral_le_of_norm_le (integrable_exp_neg_mul_sq hx).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    refine (norm_moment_integrand_le _ (le_of_lt hy)).trans_eq ?_
    rw [mul_zero, pow_zero, one_mul]
  rw [norm_mul, norm_real, Real.norm_of_nonneg hx.le]
  refine (mul_le_mul_of_nonneg_left hM hx.le).trans_eq ?_
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have e : x = √x ^ 2 := (Real.sq_sqrt hx.le).symm
  rw [Real.sqrt_div Real.pi_pos.le]
  field_simp
  rw [← e]

/-- **At the origin** `x Ψ'(x) → -1 + i`. -/
theorem tendsto_mul_cylinderWaveDeriv :
    Tendsto (fun x : ℝ => (x : ℂ) * cylinderWaveDeriv x) (𝓝[>] 0) (𝓝 (-1 + I)) := by
  have he : Tendsto (fun x : ℝ => 2 * cexp (I * x)) (𝓝[>] 0) (𝓝 2) := by
    have : Continuous fun x : ℝ => 2 * cexp (I * x) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h := he.mul ((tendsto_mul_moment_zero.const_mul I).sub tendsto_mul_moment_one)
  have e : (2 : ℂ) * (I * 0 - (1 - I) / 2) = -1 + I := by ring
  rw [e] at h
  refine h.congr fun x => ?_
  rw [cylinderWaveDeriv]
  ring

end PhysicsMath.Mathematics
