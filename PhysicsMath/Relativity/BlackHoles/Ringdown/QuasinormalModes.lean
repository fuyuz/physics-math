module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PhysicsMath.Mathematics.LineModes

/-!
# Characteristic oscillations

A characteristic (quasinormal) oscillation of a potential `V` is a solution
`e^{-iωt} χ(x)` of `∂_t² u - ∂_x² u + V u = 0` with waves that leave at both ends: `χ ~ e^{iωx}` at
`+∞` and `χ ~ e^{-iωx}` at `-∞`. For `Im ω < 0` the outgoing wave grows, and the leading term does
not determine it: one may add any multiple of the decaying incoming wave. Here the potential is
assumed to approach `0` through powers of `e^{-2α|x|}`, and the definition asks for
`χ = e^{iω|x|} g(e^{-2α|x|})` near each end, with `g` analytic at `0` and `g(0) ≠ 0`.

The condition is exact for the barrier `V₀/cosh²(αx)` (`PoschlTeller.lean`). For a potential with
`V = 0` it would not be: at `ω = -iαm` incoming and outgoing waves differ by integer powers of
`e^{-2α|x|}`. The potential of a black hole has a tail `l(l+1)/x²` far away, and this definition
does not apply to it there; the theorems about stability use only the leading term
(`IsOutgoingRight`, `IsOutgoingLeft`).

## Physical assumptions
None: a definition and its consequences.

## Main definitions
- `HasOutgoingExpansion α ω χ`: `χ = e^{iωx} g(e^{-2αx})` for large `x`
- `IsQuasinormalMode V α ω χ χ'`, `IsQuasinormalFrequency V α ω`
- `qualityFactor ω = |Re ω| / (2 |Im ω|)`

## Main results
- `IsQuasinormalMode.isOutgoingRight`, `isOutgoingLeft`
- `IsQuasinormalMode.im_neg`: for `V ≥ 0`, not zero, every characteristic oscillation is damped
- `IsQuasinormalFrequency.neg_conj`: the frequencies come in pairs `ω`, `-ω̄`
- `IsQuasinormalMode.rescale`
- `isPotentialWave_ringing`, `ringing_eq`: a mode and its conjugate give a damped oscillation

## References
- C. V. Vishveshwara, *Scattering of gravitational radiation by a Schwarzschild black-hole*,
  Nature 227, 936 (1970)
- S. Chandrasekhar, S. Detweiler, *The quasi-normal modes of the Schwarzschild black hole*,
  Proc. R. Soc. Lond. A 344, 441 (1975)
-/

@[expose] public section

open Filter Complex PhysicsMath.Mathematics
open scoped Topology ComplexConjugate

namespace PhysicsMath.Relativity.BlackHoles

variable {V : ℝ → ℝ} {α k : ℝ} {ω : ℂ} {χ χ' : ℝ → ℂ}

/-- For large `x`, `χ = e^{iωx} g(e^{-2αx})` with `g` analytic at `0` and `g(0) ≠ 0`. -/
def HasOutgoingExpansion (α : ℝ) (ω : ℂ) (χ : ℝ → ℂ) : Prop :=
  ∃ g : ℝ → ℂ, AnalyticAt ℝ g 0 ∧ g 0 ≠ 0
    ∧ ∀ᶠ x in atTop, χ x = exp (I * ω * x) * g (Real.exp (-(2 * α * x)))

/-- A solution with outgoing expansions at both ends. -/
structure IsQuasinormalMode (V : ℝ → ℝ) (α : ℝ) (ω : ℂ) (χ χ' : ℝ → ℂ) : Prop
    extends IsLineMode V ω χ χ' where
  /-- The wave leaves towards `+∞`. -/
  right : HasOutgoingExpansion α ω χ
  /-- The wave leaves towards `-∞`. -/
  left : HasOutgoingExpansion α ω fun x => χ (-x)

/-- `ω` is a **characteristic frequency** of the potential `V`. -/
def IsQuasinormalFrequency (V : ℝ → ℝ) (α : ℝ) (ω : ℂ) : Prop :=
  ∃ χ χ', IsQuasinormalMode V α ω χ χ'

/-- The quality factor `|Re ω| / (2 |Im ω|)` of a damped oscillation. -/
noncomputable def qualityFactor (ω : ℂ) : ℝ := |ω.re| / (2 * |ω.im|)

private theorem tendsto_decay (hα : 0 < α) :
    Tendsto (fun x => Real.exp (-(2 * α * x))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (mul_pos two_pos hα))

/-- An outgoing expansion has the leading term `g(0) e^{iωx}`, also for the derivative. -/
theorem HasOutgoingExpansion.isOutgoingRight (hα : 0 < α) (h : HasOutgoingExpansion α ω χ)
    (hd : ∀ x, HasDerivAt χ (χ' x) x) : IsOutgoingRight ω χ χ' := by
  obtain ⟨g, hg, hg0, he⟩ := h
  have hz := tendsto_decay hα
  have cancel : ∀ x : ℝ, exp (I * ω * x) * exp (-(I * ω * x)) = 1 := fun x => by
    rw [← exp_add, add_neg_cancel, exp_zero]
  refine ⟨g 0, hg0, (hg.continuousAt.tendsto.comp hz).congr' ?_, ?_⟩
  · filter_upwards [he] with x hx
    rw [hx, Function.comp_apply]
    linear_combination -g (Real.exp (-(2 * α * x))) * cancel x
  · have hdg : Tendsto (fun x => deriv g (Real.exp (-(2 * α * x)))) atTop (𝓝 (deriv g 0)) :=
      hg.deriv.continuousAt.tendsto.comp hz
    have hzc : Tendsto (fun x : ℝ => ((Real.exp (-(2 * α * x)) : ℝ) : ℂ)) atTop (𝓝 0) := by
      rw [← ofReal_zero]
      exact (continuous_ofReal.tendsto 0).comp hz
    have lim := ((hg.continuousAt.tendsto.comp hz).const_mul (I * ω)).sub
      ((hzc.mul hdg).const_mul ((2 : ℂ) * α))
    rw [zero_mul, mul_zero, sub_zero] at lim
    refine lim.congr' ?_
    have near : ∀ᶠ x in atTop, DifferentiableAt ℝ g (Real.exp (-(2 * α * x))) :=
      hz.eventually (hg.eventually_analyticAt.mono fun _ h => h.differentiableAt)
    obtain ⟨X, hX⟩ := eventually_atTop.1 he
    filter_upwards [eventually_gt_atTop X, near] with x hx hxg
    have he' : χ =ᶠ[𝓝 x] fun x => exp (I * ω * x) * g (Real.exp (-(2 * α * x))) := by
      filter_upwards [eventually_gt_nhds hx] with y hy using hX y hy.le
    have d1 : HasDerivAt (fun x : ℝ => exp (I * ω * x)) (exp (I * ω * x) * (I * ω)) x := by
      have := ((hasDerivAt_id x).ofReal_comp.const_mul (I * ω)).cexp
      simpa using this
    have d2 : HasDerivAt (fun x : ℝ => Real.exp (-(2 * α * x)))
        (Real.exp (-(2 * α * x)) * -(2 * α)) x := by
      have := ((hasDerivAt_id x).const_mul (2 * α)).fun_neg.exp
      simpa using this
    have d := d1.mul (hxg.hasDerivAt.scomp x d2)
    have e := (hd x).unique (d.congr_of_eventuallyEq he')
    rw [e]
    simp only [Function.comp_apply, real_smul, ofReal_mul, ofReal_neg, ofReal_ofNat]
    linear_combination -(I * ω * g (Real.exp (-(2 * α * x)))
      - 2 * α * (Real.exp (-(2 * α * x)) : ℂ) * deriv g (Real.exp (-(2 * α * x)))) * cancel x

namespace IsQuasinormalMode

theorem isOutgoingRight (hα : 0 < α) (h : IsQuasinormalMode V α ω χ χ') :
    IsOutgoingRight ω χ χ' :=
  h.right.isOutgoingRight hα h.hasDerivAt

theorem isOutgoingLeft (hα : 0 < α) (h : IsQuasinormalMode V α ω χ χ') :
    IsOutgoingLeft ω χ χ' :=
  h.left.isOutgoingRight hα h.toIsLineMode.comp_neg.hasDerivAt

/-- **The characteristic oscillations are damped**: for a potential `V ≥ 0` that is not
identically zero, `Im ω < 0`. -/
theorem im_neg (h : IsQuasinormalMode V α ω χ χ') (hα : 0 < α) (hV : Continuous V)
    (hV0 : ∀ x, 0 ≤ V x) (hV1 : ∃ x, 0 < V x) : ω.im < 0 :=
  h.toIsLineMode.im_neg_of_outgoing hV hV0 hV1 (h.isOutgoingRight hα) (h.isOutgoingLeft hα)

/-- Stretching the potential by the factor `k > 0` divides the frequencies by `k`. -/
theorem rescale (h : IsQuasinormalMode V α ω χ χ') (hk : 0 < k) :
    IsQuasinormalMode (fun x => V (x / k) / k ^ 2) (α / k) (ω / k) (fun x => χ (x / k))
      fun x => χ' (x / k) / k := by
  have side : ∀ f : ℝ → ℂ, HasOutgoingExpansion α ω f →
      HasOutgoingExpansion (α / k) (ω / k) fun x => f (x / k) := by
    rintro f ⟨g, hg, hg0, he⟩
    refine ⟨g, hg, hg0, ?_⟩
    filter_upwards [(tendsto_id.atTop_div_const hk).eventually he] with x hx
    have hkc : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
    rw [show (f (x / k)) = _ from hx]
    have e1 : I * ω * ((id x / k : ℝ) : ℂ) = I * (ω / k) * (x : ℂ) := by
      rw [id_eq, ofReal_div]
      field_simp
    have e2 : -(2 * α * (id x / k)) = -(2 * (α / k) * x) := by
      rw [id_eq]
      field_simp
    rw [e1, e2]
  refine ⟨h.toIsLineMode.rescale hk.ne', side χ h.right, ?_⟩
  have := side _ h.left
  simpa only [neg_div] using this

/-- The complex conjugate of a mode is a mode with the frequency `-ω̄`. -/
theorem conjugate (h : IsQuasinormalMode V α ω χ χ') :
    IsQuasinormalMode V α (-conj ω) (fun x => conj (χ x)) fun x => conj (χ' x) := by
  have side : ∀ f : ℝ → ℂ, HasOutgoingExpansion α ω f →
      HasOutgoingExpansion α (-conj ω) fun x => conj (f x) := by
    rintro f ⟨g, hg, hg0, he⟩
    refine ⟨fun z => conj (g z), (conjCLE.toContinuousLinearMap.analyticAt _).comp hg,
      (map_ne_zero _).2 hg0, ?_⟩
    filter_upwards [he] with x hx
    rw [hx, map_mul, ← exp_conj]
    congr 2
    simp
  exact ⟨h.toIsLineMode.conjugate, side χ h.right, side _ h.left⟩

end IsQuasinormalMode

/-- **The frequencies come in pairs** `ω`, `-ω̄`. -/
theorem IsQuasinormalFrequency.neg_conj (h : IsQuasinormalFrequency V α ω) :
    IsQuasinormalFrequency V α (-conj ω) := by
  obtain ⟨χ, χ', h⟩ := h
  exact ⟨_, _, h.conjugate⟩

/-! ### The damped oscillation -/

/-- The real field `e^{-iωt} χ + e^{iω̄t} χ̄ = 2 Re(e^{-iωt} χ(x))` solves the wave equation. -/
theorem isPotentialWave_ringing (h : IsLineMode V ω χ χ') (hV : Continuous V) :
    IsPotentialWave V fun p : ℝ × ℝ => 2 * (exp (-(I * ω * p.1)) * χ p.2).re :=
  (h.isPotentialWave hV).clm_comp ((2 : ℝ) • reCLM)

/-- **A damped oscillation**: `2 |χ| e^{Im ω t} cos(Re ω t - arg χ)`. -/
theorem ringing_eq (ω z : ℂ) (t : ℝ) :
    2 * (exp (-(I * ω * t)) * z).re
      = 2 * ‖z‖ * Real.exp (ω.im * t) * Real.cos (ω.re * t - arg z) := by
  have e : exp (-(I * ω * t)) * z
      = (‖z‖ : ℂ) * (Real.exp (ω.im * t) : ℂ) * exp (((arg z - ω.re * t : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    have : exp (-(I * ω * t)) * exp (arg z * I)
        = exp ((ω.im * t : ℝ) : ℂ) * exp (((arg z - ω.re * t : ℝ) : ℂ) * I) := by
      rw [← exp_add, ← exp_add]
      congr 1
      conv_lhs => rw [← re_add_im ω]
      push_cast
      linear_combination -(ω.im * t : ℂ) * I_sq
    rw [ofReal_exp]
    linear_combination (‖z‖ : ℂ) * this
  rw [e, ← ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re,
    show arg z - ω.re * t = -(ω.re * t - arg z) by ring, Real.cos_neg]
  ring

end PhysicsMath.Relativity.BlackHoles
