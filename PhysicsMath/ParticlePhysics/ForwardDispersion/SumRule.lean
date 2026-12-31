module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Mathematics.HalfPlaneCauchy

/-!
# The forward amplitude as an analytic function: sum rules

Let `f(z)` be the amplitude of forward elastic scattering as a function of the energy. If it is
continuous on the closed and holomorphic on the open upper half-plane (causality), satisfies
`f(-z̄) = conj f(z)` (crossing and reality) and grows less than `‖z‖²`, then `F(y) = f(iy)` is real
and for every `y > 0`, exactly,

`F'(y) = -(4y/π) ∫₀^∞ x Im f(x)/(x² + y²)² dx`.

So if the absorptive part is not negative on `x > 0` (the optical theorem), `F` decreases. In the
integrated form `f(iy) - f(0) = -(2y²/π) ∫₀^∞ Im f(x)/(x (x² + y²)) dx`.

## Physical assumptions
**Analyticity** of the forward amplitude in the upper half-plane, **crossing symmetry** and
reality, and a **polynomial bound** with the exponent `α < 2`. They are the fields of
`IsForwardAmplitude`; in axiomatic quantum field theory they are theorems (the dispersion
relations of Gell-Mann, Goldberger and Thirring and of Jin and Martin) which are not proved here.
The optical theorem enters as the sign of `Im f` on the positive half axis.

## Main definitions
- `IsForwardAmplitude f`

## Main results
- `IsForwardAmplitude.hasDerivAt_imaginaryAxis`: **the sum rule for the derivative**
- `IsForwardAmplitude.antitoneOn_imaginaryAxis`
- `IsForwardAmplitude.sub_eq_integral`: **the integrated sum rule**
- `isForwardAmplitude_I_mul`: the hypotheses can be satisfied

## Not covered
The dispersion relation at real energies, with its principal value, and poles below the
threshold.

## References
- M. Gell-Mann, M. L. Goldberger, W. E. Thirring, *Use of Causality Conditions in Quantum
  Theory*, Phys. Rev. **95**, 1612 (1954), doi 10.1103/PhysRev.95.1612
- Y. S. Jin, A. Martin, *Number of Subtractions in Fixed-Transfer Dispersion Relations*, Phys.
  Rev. **135**, B1375 (1964), doi 10.1103/PhysRev.135.B1375
-/

@[expose] public section

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Real Topology ComplexConjugate

namespace PhysicsMath.ParticlePhysics.ForwardDispersion

open Mathematics

/-- **A forward amplitude**: analytic in the upper half-plane, crossing symmetric and bounded by
a power below two. -/
structure IsForwardAmplitude (f : ℂ → ℂ) : Prop where
  /-- Continuous up to the real axis, the physical energies. -/
  continuousOn : ContinuousOn f {z | 0 ≤ z.im}
  /-- **Causality**: holomorphic in the upper half-plane. -/
  differentiableOn : DifferentiableOn ℂ f {z | 0 < z.im}
  /-- **Crossing and reality**: `f(-z̄) = conj f(z)`. -/
  crossing : ∀ z : ℂ, 0 ≤ z.im → f (-conj z) = conj (f z)
  /-- **Polynomial boundedness** with an exponent below two. -/
  growth : ∃ α < (2 : ℝ), ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ C * (1 + ‖z‖) ^ α

/-- The absorptive part `Im f(x)` at the real energy `x`. -/
noncomputable def absorptivePart (f : ℂ → ℂ) (x : ℝ) : ℝ := (f x).im

namespace IsForwardAmplitude

variable {f : ℂ → ℂ} (h : IsForwardAmplitude f)

include h

/-- The amplitude is real on the imaginary axis. -/
theorem im_imaginaryAxis {y : ℝ} (hy : 0 ≤ y) : (f (I * y)).im = 0 := by
  have e : -conj (I * (y : ℂ)) = I * y := by simp
  have h1 := h.crossing (I * y) (by simpa)
  rw [e] at h1
  exact conj_eq_iff_im.1 h1.symm

theorem apply_neg_ofReal (x : ℝ) : f (-x : ℝ) = conj (f x) := by
  simpa using h.crossing x (by simp)

theorem continuous_absorptivePart : Continuous (absorptivePart f) :=
  continuous_im.comp (h.continuousOn.comp_continuous continuous_ofReal fun x => by simp)

theorem absorptivePart_zero : absorptivePart f 0 = 0 := by
  have := h.im_imaginaryAxis le_rfl
  simpa [absorptivePart] using this

theorem continuousOn_imaginaryAxis : ContinuousOn (fun y : ℝ => (f (I * y)).re) (Ici 0) :=
  continuous_re.comp_continuousOn (h.continuousOn.comp
    (continuous_const.mul continuous_ofReal).continuousOn fun y hy => by simpa using hy)

/-- Cauchy's formula for `z f(z)/(z + iy)²`: `∫_ℝ x f(x)/(x² + y²)² dx = π f'(iy)/(2y)`. -/
private theorem integral_line {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => (x : ℂ) * f x / (((x ^ 2 + y ^ 2) ^ 2 : ℝ) : ℂ)) ∧
      ∫ x : ℝ, (x : ℂ) * f x / (((x ^ 2 + y ^ 2) ^ 2 : ℝ) : ℂ)
        = π * deriv f (I * y) / (2 * y) := by
  obtain ⟨α, hα, C, hC⟩ := h.growth
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0 (by simp))
    simpa using this
  have hne : ∀ z : ℂ, 0 ≤ z.im → z + I * y ≠ 0 := fun z hz h0 => by
    have := congrArg Complex.im h0
    simp only [add_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add,
      zero_im] at this
    linarith
  set φ : ℂ → ℂ := fun z => z * f z / (z + I * y) ^ 2 with hφ
  have hφc : ContinuousOn φ {z | 0 ≤ z.im} :=
    (continuousOn_id.mul h.continuousOn).div ((continuousOn_id.add continuousOn_const).pow 2)
      fun z hz => pow_ne_zero 2 (hne z hz)
  have hφd : DifferentiableOn ℂ φ {z | 0 < z.im} :=
    (differentiableOn_id.mul h.differentiableOn).div
      ((differentiableOn_id.add_const _).pow 2) fun z (hz : 0 < z.im) =>
        pow_ne_zero 2 (hne z hz.le)
  set m := min 1 (y ^ 2) with hm
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  have hφb : ∀ z : ℂ, 0 ≤ z.im → ‖φ z‖ ≤ 2 * C / m * (1 + ‖z‖) ^ (α - 1) := by
    intro z hz
    have h1 : (0 : ℝ) < 1 + ‖z‖ := by positivity
    have hsq : ‖z‖ ^ 2 + y ^ 2 ≤ ‖z + I * y‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
      simp only [add_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
        add_zero, add_im, mul_im, one_mul, zero_add]
      nlinarith [mul_nonneg hz hy.le]
    have hden : m * (1 + ‖z‖) ^ 2 / 2 ≤ ‖z + I * y‖ ^ 2 := by
      refine le_trans ?_ hsq
      have h2 : m * ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
      have h3 : m ≤ y ^ 2 := min_le_right _ _
      nlinarith [mul_nonneg hm0.le (sq_nonneg (‖z‖ - 1))]
    rw [hφ, norm_div, norm_mul, norm_pow]
    refine (div_le_div₀ (mul_nonneg h1.le (mul_nonneg hC0 (Real.rpow_nonneg h1.le _)))
      (mul_le_mul (by linarith) (hC z hz) (norm_nonneg _) h1.le) (by positivity) hden).trans_eq ?_
    rw [Real.rpow_sub_one h1.ne']
    have := hm0.ne'
    field_simp
  have hw : 0 < (I * (y : ℂ)).im := by simpa
  have key := integral_div_sub_sq_of_upperHalfPlane hφc hφd (by linarith : α - 1 < 1) hφb hw
  have e : (fun x : ℝ => φ x / ((x : ℂ) - I * y) ^ 2)
      = fun x : ℝ => (x : ℂ) * f x / (((x ^ 2 + y ^ 2) ^ 2 : ℝ) : ℂ) := by
    funext x
    have h2 : ((x : ℂ) + I * y) * ((x : ℂ) - I * y) = x ^ 2 + y ^ 2 := by
      linear_combination -((y : ℂ) ^ 2) * I_sq
    simp only [hφ]
    rw [div_div, ← mul_pow, h2]
    push_cast
    ring
  -- the derivative of `z f(z)/(z + iy)²`
  have hd : deriv φ (I * y) = -I * deriv f (I * y) / (4 * y) := by
    have hf : HasDerivAt f (deriv f (I * y)) (I * y) :=
      (h.differentiableOn.differentiableAt
        ((isOpen_lt continuous_const continuous_im).mem_nhds hw)).hasDerivAt
    have h2 := ((hasDerivAt_id' (I * (y : ℂ))).fun_mul hf).fun_div
      (((hasDerivAt_id' (I * (y : ℂ))).add_const (I * y)).fun_pow 2)
      (pow_ne_zero 2 (hne _ hw.le))
    rw [h2.deriv]
    have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    push_cast
    rw [show I * (y : ℂ) + I * y = 2 * (I * y) by ring]
    field_simp
    ring_nf
    rw [I_pow_three]
    ring
  rw [e] at key
  refine ⟨key.1, key.2.trans ?_⟩
  have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [hd]
  field_simp
  rw [I_sq]
  ring

/-- **Integrability and the value** of `∫₀^∞ x Im f(x)/(x² + y²)² dx`. -/
theorem integral_absorptive {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => x * absorptivePart f x / (x ^ 2 + y ^ 2) ^ 2) (Ioi 0) ∧
      (deriv f (I * y))
        = 4 * I * y / π
          * ((∫ x in Ioi (0 : ℝ), x * absorptivePart f x / (x ^ 2 + y ^ 2) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hi, hv⟩ := h.integral_line hy
  set g : ℝ → ℂ := fun x => (x : ℂ) * f x / (((x ^ 2 + y ^ 2) ^ 2 : ℝ) : ℂ) with hg
  have hin : Integrable (fun x => g (-x)) := hi.comp_neg
  have hsum : ∀ x : ℝ, g x + g (-x)
      = 2 * I * ((x * absorptivePart f x / (x ^ 2 + y ^ 2) ^ 2 : ℝ) : ℂ) := by
    intro x
    simp only [hg, h.apply_neg_ofReal, neg_sq]
    have e := sub_conj (f x)
    rw [absorptivePart]
    push_cast at e ⊢
    linear_combination (x : ℂ) / ((x ^ 2 + y ^ 2) ^ 2) * e
  have hint : IntegrableOn (fun x => x * absorptivePart f x / (x ^ 2 + y ^ 2) ^ 2) (Ioi 0) := by
    have h1 := ((hi.add hin).integrableOn (s := Ioi 0)).integrable.im.const_mul 2⁻¹
    refine h1.congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, RCLike.im_eq_complex_im, hsum]
    simp only [mul_im, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self,
      ofReal_im, zero_add, ofReal_re, add_zero]
    ring
  refine ⟨hint, ?_⟩
  have hsplit : ∫ x : ℝ, g x = ∫ x in Ioi (0 : ℝ), (g x + g (-x)) := by
    rw [integral_add hi.integrableOn hin.integrableOn, integral_comp_neg_Ioi, neg_zero,
      add_comm, ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn
        hi.integrableOn]
  simp only [hsum] at hsplit
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, hv] at hsplit
  have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [div_eq_iff (mul_ne_zero two_ne_zero hyc)] at hsplit
  rw [div_mul_eq_mul_div, eq_div_iff hπ]
  linear_combination hsplit

/-- **The sum rule**: `d/dy f(iy) = -(4y/π) ∫₀^∞ x Im f(x)/(x² + y²)² dx` for every `y > 0`. -/
theorem hasDerivAt_imaginaryAxis {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => (f (I * y)).re)
      (-(4 * y / π) * ∫ x in Ioi (0 : ℝ), x * absorptivePart f x / (x ^ 2 + y ^ 2) ^ 2) y := by
  have hw : I * (y : ℂ) ∈ {z : ℂ | 0 < z.im} := by simpa
  have hf : HasDerivAt f (deriv f (I * y)) (I * y) :=
    (h.differentiableOn.differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hw)).hasDerivAt
  have h1 := (hf.comp (y : ℂ) ((hasDerivAt_id' (y : ℂ)).const_mul I)).real_of_complex
  refine h1.congr_deriv ?_
  rw [(h.integral_absorptive hy).2, mul_one]
  set J := ∫ x in Ioi (0 : ℝ), x * absorptivePart f x / (x ^ 2 + y ^ 2) ^ 2
  have e : 4 * I * y / π * (J : ℂ) * I = ((-(4 * y / π) * J : ℝ) : ℂ) := by
    push_cast
    linear_combination (4 * (y : ℂ) / π * J) * I_sq
  rw [e, ofReal_re]

/-- **With a nonnegative absorptive part `f(iy)` decreases.** -/
theorem antitoneOn_imaginaryAxis (hpos : ∀ x, 0 < x → 0 ≤ absorptivePart f x) :
    AntitoneOn (fun y : ℝ => (f (I * y)).re) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) h.continuousOn_imaginaryAxis
    (fun y hy => (h.hasDerivAt_imaginaryAxis (by simpa using hy)).hasDerivWithinAt) fun y hy => ?_
  have hy' : 0 < y := by simpa using hy
  refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
    (setIntegral_nonneg measurableSet_Ioi fun x (hx : 0 < x) => ?_)
  exact div_nonneg (mul_nonneg hx.le (hpos x hx)) (sq_nonneg _)

/-- **The integrated sum rule**:
`f(iy) - f(0) = -(2y²/π) ∫₀^∞ Im f(x)/(x (x² + y²)) dx`, if the integral converges. -/
theorem sub_eq_integral {y : ℝ} (hy : 0 < y)
    (hint : IntegrableOn (fun x => absorptivePart f x / (x * (x ^ 2 + y ^ 2))) (Ioi 0)) :
    (f (I * y)).re - (f 0).re
      = -(2 * y ^ 2 / π) * ∫ x in Ioi (0 : ℝ), absorptivePart f x / (x * (x ^ 2 + y ^ 2)) := by
  set A := absorptivePart f with hA
  set k : ℝ → ℝ → ℝ := fun t x => -(4 * t / π) * (x * A x / (x ^ 2 + t ^ 2) ^ 2) with hk
  -- the integral over `t`
  have htint : ∀ x : ℝ, 0 < x → ∫ t in (0 : ℝ)..y, 4 * t / π * (x / (x ^ 2 + t ^ 2) ^ 2)
      = 2 * y ^ 2 / π / (x * (x ^ 2 + y ^ 2)) := by
    intro x hx
    have hne : ∀ t : ℝ, x ^ 2 + t ^ 2 ≠ 0 := fun t => by positivity
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(2 * x / π) * (x ^ 2 + t ^ 2)⁻¹)
        (4 * t / π * (x / (x ^ 2 + t ^ 2) ^ 2)) t := by
      intro t
      refine ((((hasDerivAt_pow 2 t).const_add (x ^ 2)).fun_inv (hne t)).const_mul
        _).congr_deriv ?_
      have := hne t
      push_cast
      field_simp
      ring
    have hcont : Continuous fun t : ℝ => 4 * t / π * (x / (x ^ 2 + t ^ 2) ^ 2) :=
      (by fun_prop : Continuous fun t : ℝ => 4 * t / π).mul
        (continuous_const.div (by fun_prop) fun t => pow_ne_zero 2 (hne t))
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcont.intervalIntegrable _ _)]
    have := hx.ne'
    have := hne y
    have := Real.pi_ne_zero
    field_simp
    ring
  have hnorm : ∀ x : ℝ, 0 < x → ∫ t in (0 : ℝ)..y, ‖k t x‖
      = 2 * y ^ 2 / π * ‖A x / (x * (x ^ 2 + y ^ 2))‖ := by
    intro x hx
    have e : EqOn (fun t => ‖k t x‖) (fun t => |A x| * (4 * t / π * (x / (x ^ 2 + t ^ 2) ^ 2)))
        (uIcc 0 y) := by
      intro t ht
      rw [uIcc_of_le hy.le] at ht
      have ht0 : 0 ≤ t := ht.1
      simp only [hk, norm_mul, norm_neg, norm_div, Real.norm_eq_abs, abs_pow]
      rw [abs_of_nonneg ht0, abs_of_pos hx, abs_of_pos Real.pi_pos,
        abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + t ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      ring
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul, htint x hx,
      norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ x * (x ^ 2 + y ^ 2))]
    ring
  -- absolute convergence of the double integral
  have hprod : Integrable (Function.uncurry k)
      ((volume.restrict (uIoc 0 y)).prod (volume.restrict (Ioi 0))) := by
    have hm : AEStronglyMeasurable (Function.uncurry k)
        ((volume.restrict (uIoc 0 y)).prod (volume.restrict (Ioi 0))) := by
      have hAm : Measurable A := h.continuous_absorptivePart.measurable
      refine Measurable.aestronglyMeasurable ?_
      simp only [hk, Function.uncurry_def]
      fun_prop
    refine (integrable_prod_iff' hm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hcont : Continuous fun t => k t x := by
        refine (by fun_prop : Continuous fun t : ℝ => -(4 * t / π)).mul
          (continuous_const.div (by fun_prop) fun t => pow_ne_zero 2 (by positivity))
      exact (hcont.intervalIntegrable 0 y).def'
    · refine (hint.norm.const_mul (2 * y ^ 2 / π)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [uIoc_of_le hy.le]
      exact (hnorm x hx).symm.trans (integral_of_le hy.le)
  have hswap := intervalIntegral_integral_swap hprod
  -- the derivative is integrable in `t`
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) y, HasDerivAt (fun t : ℝ => (f (I * t)).re)
      (∫ x in Ioi (0 : ℝ), k t x) t := fun t ht => by
    refine (h.hasDerivAt_imaginaryAxis ht.1).congr_deriv ?_
    rw [← MeasureTheory.integral_const_mul]
  have hFi : IntervalIntegrable (fun t => ∫ x in Ioi (0 : ℝ), k t x) volume 0 y := by
    rw [intervalIntegrable_iff]
    exact hprod.integral_prod_left
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hy.le
    (h.continuousOn_imaginaryAxis.mono Icc_subset_Ici_self) hderiv hFi
  rw [ofReal_zero, mul_zero] at hFTC
  rw [← hFTC, hswap, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have e : (fun t => k t x) = fun t => -A x * (4 * t / π * (x / (x ^ 2 + t ^ 2) ^ 2)) := by
    funext t
    simp only [hk]
    ring
  rw [e, intervalIntegral.integral_const_mul, htint x hx]
  ring

end IsForwardAmplitude

/-- **The hypotheses can be satisfied**: `f(z) = iz`, whose absorptive part is `x`. -/
theorem isForwardAmplitude_I_mul :
    IsForwardAmplitude (fun z => I * z) ∧ ∀ x : ℝ, absorptivePart (fun z => I * z) x = x := by
  refine ⟨⟨(continuous_const.mul continuous_id).continuousOn,
    (differentiable_id.const_mul I).differentiableOn, fun z _ => by simp,
    ⟨1, one_lt_two, 1, fun z _ => ?_⟩⟩, fun x => by simp [absorptivePart]⟩
  rw [norm_mul, norm_I, one_mul, one_mul, Real.rpow_one]
  linarith

end PhysicsMath.ParticlePhysics.ForwardDispersion
