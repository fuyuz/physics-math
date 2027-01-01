module

public import PhysicsMath.Mathematics.HyperbolicBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.GaussEquation
public import PhysicsMath.Mathematics.LineModes
public import PhysicsMath.Mathematics.Tanhc

/-!
# The equation with `v/cosh² x` is Gauss's equation

With `u = (1 + tanh x)/2` the function `χ = cosh^{iω} x F(u)` solves `χ'' = (v/cosh² x - ω²) χ` if
`F` solves Gauss's equation with `a = -iω - s`, `b = -iω + s + 1`, `c = 1 - iω`, where
`s (s+1) = -v`. Pure analysis; no physical assumption is used.

## Main definitions
- `tanhCoordinate x = (1 + tanh x)/2`, `coshPhase ω x = cosh^{iω} x`

## Main results
- `hasDerivAt_wave_deriv`, `isLineMode_wave`, `isLineMode_series`
- `gauss_equation_of_isLineMode`: the converse
-/

@[expose] public section

open Filter Set Complex
open scoped Topology

namespace PhysicsMath.Mathematics

variable {v : ℝ} {s ω : ℂ}


/-- `u = (1 + tanh x)/2`. -/
noncomputable def tanhCoordinate (x : ℝ) : ℝ := (1 + Real.tanh x) / 2

/-- `cosh^{iω} x`. -/
noncomputable def coshPhase (ω : ℂ) (x : ℝ) : ℂ := exp (I * ω * Real.log (Real.cosh x))

/-- `cosh^{iω}` is even. -/
theorem coshPhase_neg (ω : ℂ) (x : ℝ) : coshPhase ω (-x) = coshPhase ω x := by
  rw [coshPhase, coshPhase, Real.cosh_neg]

/-- `x ↦ -x` is `u ↦ 1 - u`. -/
theorem tanhCoordinate_neg (x : ℝ) : tanhCoordinate (-x) = 1 - tanhCoordinate x := by
  rw [tanhCoordinate, tanhCoordinate, Real.tanh_neg]
  ring

/-- `u` lies in `(0, 1)`. -/
theorem tanhCoordinate_mem (x : ℝ) : tanhCoordinate x ∈ Ioo (0 : ℝ) 1 := by
  have h1 := Real.neg_one_lt_tanh x
  have h2 := Real.tanh_lt_one x
  rw [tanhCoordinate]
  constructor <;> linarith

theorem strictMono_tanhCoordinate : StrictMono tanhCoordinate := fun x y h => by
  have := strictMono_tanh' h
  rw [tanhCoordinate, tanhCoordinate]
  linarith

/-- `u = e^{2x}/(1 + e^{2x})`. -/
theorem tanhCoordinate_eq (x : ℝ) :
    tanhCoordinate x = Real.exp (2 * x) / (1 + Real.exp (2 * x)) := by
  have h : Real.exp (2 * x) = Real.exp x / Real.exp (-x) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have h1 := (Real.exp_pos x).ne'
  have h2 := (Real.exp_pos (-x)).ne'
  have h3 : Real.exp x + Real.exp (-x) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have h4 : Real.exp (-x) + Real.exp x ≠ 0 := by rwa [add_comm]
  rw [tanhCoordinate, h, Real.tanh_eq]
  field_simp
  ring

/-- `1 - u = 1/(1 + e^{2x})`. -/
theorem one_sub_tanhCoordinate (x : ℝ) : 1 - tanhCoordinate x = (1 + Real.exp (2 * x))⁻¹ := by
  have h : 1 + Real.exp (2 * x) ≠ 0 := (add_pos one_pos (Real.exp_pos _)).ne'
  rw [tanhCoordinate_eq]
  field_simp
  ring

/-- `u/(1-u) = e^{2x}`. -/
theorem tanhCoordinate_div (x : ℝ) :
    tanhCoordinate x / (1 - tanhCoordinate x) = Real.exp (2 * x) := by
  have h : 1 + Real.exp (2 * x) ≠ 0 := (add_pos one_pos (Real.exp_pos _)).ne'
  rw [one_sub_tanhCoordinate, tanhCoordinate_eq]
  field_simp

/-- The inverse map `x = log(u/(1-u))/2`. -/
theorem tanhCoordinate_half_log {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    tanhCoordinate (Real.log (u / (1 - u)) / 2) = u := by
  have h1 : 0 < 1 - u := sub_pos.2 hu.2
  have h2 : 0 < u / (1 - u) := div_pos hu.1 h1
  rw [tanhCoordinate_eq, mul_div_cancel₀ _ two_ne_zero, Real.exp_log h2]
  have := h1.ne'
  field_simp
  ring

/-- `u → 0⁺` as `x → -∞`. -/
theorem tendsto_tanhCoordinate_atBot : Tendsto tanhCoordinate atBot (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x => (tanhCoordinate_mem x).1⟩
  have h : Tendsto (fun x : ℝ => Real.exp (2 * x)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)
  have := h.div (h.const_add 1) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  rw [zero_div] at this
  exact this.congr fun x => (tanhCoordinate_eq x).symm

/-- The identity that turns an expansion in `e^{2x}` into a function of `u`. -/
theorem coshPhase_mul_transform (ω : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    coshPhase ω x * (exp (I * ω * Real.log (2 * (1 - tanhCoordinate x)))
        * g (tanhCoordinate x / (1 - tanhCoordinate x)))
      = exp (-(I * ω * x)) * g (Real.exp (2 * x)) := by
  have h1 : 0 < 1 + Real.exp (2 * x) := add_pos one_pos (Real.exp_pos _)
  have hc : Real.cosh x = Real.exp (-x) * ((1 + Real.exp (2 * x)) / 2) := by
    have : Real.exp x = Real.exp (-x) * Real.exp (2 * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.cosh_eq]
    linear_combination this / 2
  have hlog : Real.log (Real.cosh x) + Real.log (2 * (1 - tanhCoordinate x)) = -x := by
    rw [← Real.log_mul (Real.cosh_pos x).ne'
      (mul_ne_zero two_ne_zero (sub_pos.2 (tanhCoordinate_mem x).2).ne'), one_sub_tanhCoordinate,
      hc]
    have := h1.ne'
    rw [show Real.exp (-x) * ((1 + Real.exp (2 * x)) / 2) * (2 * (1 + Real.exp (2 * x))⁻¹)
      = Real.exp (-x) by field_simp, Real.log_exp]
  rw [tanhCoordinate_div, coshPhase, ← mul_assoc, ← exp_add, ← mul_add, ← ofReal_add, hlog,
    ofReal_neg, mul_neg]

/-- `du/dx = 2u(1-u)`. -/
theorem hasDerivAt_tanhCoordinate (x : ℝ) :
    HasDerivAt tanhCoordinate (2 * tanhCoordinate x * (1 - tanhCoordinate x)) x := by
  refine (((hasDerivAt_tanh_one_sub_sq x).const_add 1).div_const 2).congr_deriv ?_
  rw [tanhCoordinate]
  ring

/-- The derivative of `cosh^{iω} x`. -/
theorem hasDerivAt_coshPhase (ω : ℂ) (x : ℝ) :
    HasDerivAt (coshPhase ω) (coshPhase ω x * (I * ω * (2 * tanhCoordinate x - 1 : ℝ))) x := by
  have h : HasDerivAt (fun x => Real.log (Real.cosh x)) (2 * tanhCoordinate x - 1) x := by
    refine ((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').congr_deriv ?_
    rw [tanhCoordinate, Real.tanh_eq_sinh_div_cosh]
    ring
  exact (h.ofReal_comp.const_mul (I * ω)).cexp

/-- The first derivative of `cosh^{iω} x F(u)`. -/
theorem hasDerivAt_wave (ω : ℂ) {F : ℝ → ℂ} {F1 : ℂ} {x : ℝ}
    (hF : HasDerivAt F F1 (tanhCoordinate x)) :
    HasDerivAt (fun x => coshPhase ω x * F (tanhCoordinate x))
      (coshPhase ω x * (I * ω * (2 * tanhCoordinate x - 1 : ℝ) * F (tanhCoordinate x)
        + (2 * tanhCoordinate x * (1 - tanhCoordinate x) : ℝ) * F1)) x := by
  refine ((hasDerivAt_coshPhase ω x).mul (hF.scomp x (hasDerivAt_tanhCoordinate x))).congr_deriv ?_
  rw [Function.comp_apply, real_smul]
  ring

/-- The second derivative: the potential term and `4u(1-u)` times Gauss's expression. -/
theorem hasDerivAt_wave_deriv (hs : s * (s + 1) = -v) {F F1 : ℝ → ℂ} {F2 : ℂ} {x : ℝ}
    (hF : HasDerivAt F (F1 (tanhCoordinate x)) (tanhCoordinate x))
    (hF1 : HasDerivAt F1 F2 (tanhCoordinate x)) :
    HasDerivAt (fun x => coshPhase ω x * (I * ω * (2 * tanhCoordinate x - 1 : ℝ)
        * F (tanhCoordinate x)
        + (2 * tanhCoordinate x * (1 - tanhCoordinate x) : ℝ) * F1 (tanhCoordinate x)))
      ((((v / Real.cosh x ^ 2 : ℝ) : ℂ) - ω ^ 2) * (coshPhase ω x * F (tanhCoordinate x))
        + coshPhase ω x * (4 * tanhCoordinate x * (1 - tanhCoordinate x) : ℝ)
          * ((tanhCoordinate x * (1 - tanhCoordinate x) : ℂ) * F2
            + ((1 - I * ω) - ((-(I * ω) - s) + (-(I * ω) + s + 1) + 1) * tanhCoordinate x)
              * F1 (tanhCoordinate x)
            - (-(I * ω) - s) * (-(I * ω) + s + 1) * F (tanhCoordinate x))) x := by
  have hu := hasDerivAt_tanhCoordinate x
  have h1 : HasDerivAt (fun x => I * ω * ((2 * tanhCoordinate x - 1 : ℝ) : ℂ))
      (I * ω * ((2 * (2 * tanhCoordinate x * (1 - tanhCoordinate x)) : ℝ) : ℂ)) x :=
    (((hu.const_mul 2).sub_const 1).ofReal_comp).const_mul (I * ω)
  have h2 : HasDerivAt (fun x => ((2 * tanhCoordinate x * (1 - tanhCoordinate x) : ℝ) : ℂ))
      ((2 * (2 * tanhCoordinate x * (1 - tanhCoordinate x)) * (1 - tanhCoordinate x)
        + 2 * tanhCoordinate x * -(2 * tanhCoordinate x * (1 - tanhCoordinate x)) : ℝ) : ℂ) x :=
    ((hu.const_mul 2).fun_mul (hu.const_sub 1)).ofReal_comp
  have hF' := hF.scomp x hu
  have hF1' := hF1.scomp x hu
  refine ((hasDerivAt_coshPhase ω x).mul ((h1.mul hF').add (h2.mul hF1'))).congr_deriv ?_
  have hV : v / Real.cosh x ^ 2 = v * (4 * tanhCoordinate x * (1 - tanhCoordinate x)) := by
    have hc := (Real.cosh_pos x).ne'
    have hsq := Real.cosh_sq_sub_sinh_sq x
    rw [tanhCoordinate, Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination -(4 * v) * hsq
  have hv : (v : ℂ) = -(s * (s + 1)) := by rw [hs, neg_neg]
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, real_smul]
  rw [hV]
  push_cast
  rw [hv]
  linear_combination (coshPhase ω x * F (tanhCoordinate x) * ω ^ 2) * I_sq

/-- A solution of Gauss's equation on `(0, 1)` gives a solution of the equation with
`v/cosh² x` on the whole line. -/
theorem isLineMode_wave (hs : s * (s + 1) = -v) {F F1 F2 : ℝ → ℂ}
    (hF : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F1 u) u)
    (hF1 : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F1 (F2 u) u)
    (heq : ∀ u ∈ Ioo (0 : ℝ) 1, (u * (1 - u) : ℂ) * F2 u
      + ((1 - I * ω) - ((-(I * ω) - s) + (-(I * ω) + s + 1) + 1) * u) * F1 u
      - (-(I * ω) - s) * (-(I * ω) + s + 1) * F u = 0) :
    IsLineMode (fun x => v / Real.cosh x ^ 2) ω (fun x => coshPhase ω x * F (tanhCoordinate x))
      fun x => coshPhase ω x * (I * ω * (2 * tanhCoordinate x - 1 : ℝ) * F (tanhCoordinate x)
        + (2 * tanhCoordinate x * (1 - tanhCoordinate x) : ℝ) * F1 (tanhCoordinate x)) := by
  refine ⟨fun x => hasDerivAt_wave ω (hF _ (tanhCoordinate_mem x)), fun x => ?_⟩
  refine (hasDerivAt_wave_deriv hs (hF _ (tanhCoordinate_mem x))
    (hF1 _ (tanhCoordinate_mem x))).congr_deriv ?_
  rw [heq _ (tanhCoordinate_mem x), mul_zero, add_zero]

/-- The series of Gauss gives a solution of the equation on the whole line. -/
theorem isLineMode_series (hs : s * (s + 1) = -v) {F : ℝ → ℂ}
    (hF : ∀ u ∈ Ioo (0 : ℝ) 1, AnalyticAt ℝ F u)
    (heq : ∀ u ∈ Ioo (0 : ℝ) 1, (u * (1 - u) : ℂ) * deriv (deriv F) u
      + ((1 - I * ω) - ((-(I * ω) - s) + (-(I * ω) + s + 1) + 1) * u) * deriv F u
      - (-(I * ω) - s) * (-(I * ω) + s + 1) * F u = 0) :
    ∃ χ', IsLineMode (fun x => v / Real.cosh x ^ 2) ω
      (fun x => coshPhase ω x * F (tanhCoordinate x)) χ' :=
  ⟨_, isLineMode_wave hs (fun u hu => (hF u hu).differentiableAt.hasDerivAt)
    (fun u hu => (hF u hu).deriv.differentiableAt.hasDerivAt) heq⟩

/-- **The converse**: if a solution of the equation with `v/cosh² x` is `cosh^{iω} x G(u)` near
`x`, then `G` solves Gauss's equation at `u`. -/
theorem gauss_equation_of_isLineMode (hs : s * (s + 1) = -v) {χ χ' : ℝ → ℂ} {G : ℝ → ℂ}
    (h : IsLineMode (fun x => v / Real.cosh x ^ 2) ω χ χ') {x : ℝ}
    (hG : AnalyticAt ℝ G (tanhCoordinate x))
    (he : χ =ᶠ[𝓝 x] fun z => coshPhase ω z * G (tanhCoordinate z)) :
    (tanhCoordinate x * (1 - tanhCoordinate x) : ℂ) * deriv (deriv G) (tanhCoordinate x)
      + ((1 - I * ω) - ((-(I * ω) - s) + (-(I * ω) + s + 1) + 1) * tanhCoordinate x)
        * deriv G (tanhCoordinate x)
      - (-(I * ω) - s) * (-(I * ω) + s + 1) * G (tanhCoordinate x) = 0 := by
  have near : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ G (tanhCoordinate y) :=
    (hasDerivAt_tanhCoordinate x).continuousAt.tendsto.eventually hG.eventually_analyticAt
  have d1 : χ' =ᶠ[𝓝 x] fun y => coshPhase ω y
      * (I * ω * (2 * tanhCoordinate y - 1 : ℝ) * G (tanhCoordinate y)
      + (2 * tanhCoordinate y * (1 - tanhCoordinate y) : ℝ) * deriv G (tanhCoordinate y)) := by
    filter_upwards [near, he.eventuallyEq_nhds] with y hy e
    exact (h.hasDerivAt y).unique
      ((hasDerivAt_wave ω hy.differentiableAt.hasDerivAt).congr_of_eventuallyEq e)
  have D := hasDerivAt_wave_deriv (ω := ω) hs (F := G) (F1 := deriv G)
    hG.differentiableAt.hasDerivAt hG.deriv.differentiableAt.hasDerivAt
  have E := (h.equation x).unique (D.congr_of_eventuallyEq d1)
  rw [he.self_of_nhds, eq_comm, add_eq_left] at E
  have hu := tanhCoordinate_mem x
  refine (mul_eq_zero.1 E).resolve_left (mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.2 ?_))
  exact mul_ne_zero (mul_ne_zero four_ne_zero hu.1.ne') (sub_pos.2 hu.2).ne'

/-- `(2(1-u))^{iω}` is analytic for `u < 1`. -/
theorem analyticAt_log_two_mul {u : ℝ} (hu : u < 1) (ω : ℂ) :
    AnalyticAt ℝ (fun u => exp (I * ω * Real.log (2 * (1 - u)))) u := by
  have h1 : AnalyticAt ℝ (fun u : ℝ => Real.log (2 * (1 - u))) u :=
    (analyticAt_log (mul_pos two_pos (sub_pos.2 hu))).comp
      (f := fun u : ℝ => 2 * (1 - u)) (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))
  have h2 : AnalyticAt ℝ (fun u : ℝ => (Real.log (2 * (1 - u)) : ℂ)) u :=
    (ofRealCLM.analyticAt _).comp h1
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp (analyticAt_const.mul h2)

/-- `g(u/(1-u))` times `(2(1-u))^{iω}` is analytic at `0` if `g` is. -/
theorem analyticAt_transform {g : ℝ → ℂ} (hg : AnalyticAt ℝ g 0) (ω : ℂ) :
    AnalyticAt ℝ (fun u => exp (I * ω * Real.log (2 * (1 - u))) * g (u / (1 - u))) 0 := by
  have h1 : AnalyticAt ℝ (fun u : ℝ => u / (1 - u)) 0 :=
    analyticAt_id.div (analyticAt_const.sub analyticAt_id) (by norm_num)
  exact (analyticAt_log_two_mul one_pos ω).mul (hg.comp_of_eq h1 (by norm_num))

/-- The identity that turns `cosh^{iω} x F(u)` into an expansion in `e^{-2x}`. -/
theorem exp_mul_transform (ω : ℂ) (S : ℝ → ℂ) (x : ℝ) :
    exp (I * ω * x)
        * (exp (I * ω * Real.log ((1 + Real.exp (-(2 * x))) / 2)) * S (tanhCoordinate x))
      = coshPhase ω x * S (tanhCoordinate x) := by
  have h1 : 0 < 1 + Real.exp (-(2 * x)) := add_pos one_pos (Real.exp_pos _)
  have hc : Real.log (Real.cosh x) = x + Real.log ((1 + Real.exp (-(2 * x))) / 2) := by
    have : Real.exp (-x) = Real.exp x * Real.exp (-(2 * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e : Real.cosh x = Real.exp x * ((1 + Real.exp (-(2 * x))) / 2) := by
      rw [Real.cosh_eq]
      linear_combination this / 2
    rw [e, Real.log_mul (Real.exp_pos _).ne' (div_pos h1 two_pos).ne', Real.log_exp]
  rw [← mul_assoc, ← exp_add, coshPhase, hc, ofReal_add, mul_add]

/-- `u = 1/(1 + e^{-2x})`. -/
theorem tanhCoordinate_eq_inv (x : ℝ) : tanhCoordinate x = (1 + Real.exp (-(2 * x)))⁻¹ := by
  have h := one_sub_tanhCoordinate (-x)
  rwa [tanhCoordinate_neg, sub_sub_cancel, mul_neg] at h

/-- `u(-x) = e^{-2x}/(1 + e^{-2x})`. -/
theorem tanhCoordinate_neg_eq (x : ℝ) :
    tanhCoordinate (-x) = Real.exp (-(2 * x)) / (1 + Real.exp (-(2 * x))) := by
  rw [tanhCoordinate_eq, mul_neg]

end PhysicsMath.Mathematics
