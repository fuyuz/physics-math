module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The mean first passage time of a Brownian particle on a line

A Brownian particle with strong friction on a line, in a potential `U`, starts at `x ∈ [a, b]` and
is followed until it reaches `b`; at `a` there is a reflecting wall. The mean time `τ(x)` of this
passage is described by the **backward equation** of Pontryagin, Andronov and Vitt,
`(T τ'' - U' τ')/γ = -1` on `(a, b)`, `τ'(a) = 0`, `τ(b) = 0`. Its only solution is
`τ(x) = (γ/T) ∫ₓ^b e^{U(y)/T} ∫_a^y e^{-U(z)/T} dz dy`.

## Physical assumptions
The backward equation is an input (`IsMeanPassageTime`). It is the equation with the generator
`(T ∂² - U' ∂)/γ` of the motion for strong friction with `σ² = 2γT`
(`BrownianMotion/ForceField/`), but that its solution is the mean time of that motion is not
derived here. `EscapeRates/FirstPassage.lean` derives the corresponding statement for jump
processes.

Not covered: the passage time of the diffusion itself, inertia, several dimensions and the
distribution of the escape time.

## Main definitions
- `IsMeanPassageTime γ T U a b τ τ'`: the backward equation with its boundary conditions
- `meanPassageTime γ T U a b`: the formula for the solution

## Main results
- `isMeanPassageTime_meanPassageTime`: existence
- `IsMeanPassageTime.eq_meanPassageTime`: uniqueness

## References
- P. Hänggi, P. Talkner, M. Borkovec, *Reaction-rate theory: fifty years after Kramers*,
  Rev. Mod. Phys. **62**, 251 (1990)
-/

@[expose] public section

open MeasureTheory Set

namespace PhysicsMath.StatisticalMechanics.EscapeRates

variable {γ T a b x : ℝ} {U τ τ' : ℝ → ℝ}

/-- **The mean first passage time to `b`** with a reflecting wall at `a`: `τ`, with the derivative
`τ'`, solves the backward equation `(T τ'' - U' τ')/γ = -1` on `(a, b)` with `τ'(a) = 0` and
`τ(b) = 0`. -/
structure IsMeanPassageTime (γ T : ℝ) (U : ℝ → ℝ) (a b : ℝ) (τ τ' : ℝ → ℝ) : Prop where
  /-- `τ'` is the derivative of `τ` on `[a, b]`. -/
  deriv_eq : ∀ x ∈ Icc a b, HasDerivWithinAt τ (τ' x) (Icc a b) x
  /-- The derivative is continuous up to the ends. -/
  continuousOn_deriv : ContinuousOn τ' (Icc a b)
  /-- The backward equation inside the interval. -/
  equation : ∀ x ∈ Ioo a b, ∃ τ'', HasDerivAt τ' τ'' x ∧ (T * τ'' - deriv U x * τ' x) / γ = -1
  /-- The wall at `a` reflects the particle. -/
  reflecting : τ' a = 0
  /-- At `b` the passage is completed. -/
  absorbing : τ b = 0

/-- `τ(x) = (γ/T) ∫ₓ^b e^{U(y)/T} ∫_a^y e^{-U(z)/T} dz dy`. -/
noncomputable def meanPassageTime (γ T : ℝ) (U : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  γ / T * ∫ y in x..b, Real.exp (U y / T) * ∫ z in a..y, Real.exp (-U z / T)

/-- The derivative of `meanPassageTime`. -/
noncomputable def meanPassageTimeDeriv (γ T : ℝ) (U : ℝ → ℝ) (a x : ℝ) : ℝ :=
  -(γ / T * (Real.exp (U x / T) * ∫ z in a..x, Real.exp (-U z / T)))

private theorem hasDerivAt_primitive_exp (hU : Continuous U) (T a x : ℝ) :
    HasDerivAt (fun y => ∫ z in a..y, Real.exp (-U z / T)) (Real.exp (-U x / T)) x :=
  ((hU.neg.div_const T).rexp.integral_hasStrictDerivAt a x).hasDerivAt

private theorem continuous_integrand (hU : Continuous U) (T a : ℝ) :
    Continuous fun y => Real.exp (U y / T) * ∫ z in a..y, Real.exp (-U z / T) :=
  (hU.div_const T).rexp.mul <| continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_primitive_exp hU T a x).continuousAt

/-- **The formula solves the backward equation.** -/
theorem isMeanPassageTime_meanPassageTime (hγ : γ ≠ 0) (hT : T ≠ 0) (hU : ContDiff ℝ 1 U)
    (a b : ℝ) :
    IsMeanPassageTime γ T U a b (meanPassageTime γ T U a b) (meanPassageTimeDeriv γ T U a) := by
  have hUc := hU.continuous
  have hc := continuous_integrand hUc T a
  refine ⟨fun x _ => ?_, (continuous_const.mul hc).neg.continuousOn, fun x _ => ?_, ?_, ?_⟩
  · have h := (intervalIntegral.integral_hasStrictDerivAt_left (hc.intervalIntegrable x b)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt.const_mul (γ / T)
    rw [mul_neg] at h
    exact h.hasDerivWithinAt
  · have h1 := (((hU.differentiable one_ne_zero x).hasDerivAt.div_const T).exp).mul
      (hasDerivAt_primitive_exp hUc T a x)
    refine ⟨_, (h1.const_mul (γ / T)).fun_neg, ?_⟩
    have h2 : Real.exp (U x / T) * Real.exp (-U x / T) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      congr 1
      ring
    rw [h2, meanPassageTimeDeriv]
    field_simp
    ring
  · simp [meanPassageTimeDeriv]
  · simp [meanPassageTime]

/-- **The solution of the backward equation is unique** and given by `meanPassageTime`. -/
theorem IsMeanPassageTime.eq_meanPassageTime (h : IsMeanPassageTime γ T U a b τ τ') (hγ : γ ≠ 0)
    (hT : T ≠ 0) (hU : ContDiff ℝ 1 U) (hx : x ∈ Icc a b) :
    τ x = meanPassageTime γ T U a b x := by
  have hUc := hU.continuous
  set I : ℝ → ℝ := fun y => ∫ z in a..y, Real.exp (-U z / T) with hI
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun y =>
    (hasDerivAt_primitive_exp hUc T a y).continuousAt
  -- the derivative is determined by the equation and the wall
  have hτ' : ∀ y ∈ Icc a b, τ' y = meanPassageTimeDeriv γ T U a y := by
    intro y hy
    set g : ℝ → ℝ := fun y => τ' y * Real.exp (-U y / T) + γ / T * I y with hg
    have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc_right hy.2
    have hgc : ContinuousOn g (Icc a y) :=
      ((h.continuousOn_deriv.mono hsub).mul (hUc.neg.div_const T).rexp.continuousOn).add
        (continuous_const.mul hIc).continuousOn
    have hgd : ∀ z ∈ Ioo a y, HasDerivAt g 0 z := by
      intro z hz
      obtain ⟨τ'', hd, he⟩ := h.equation z ⟨hz.1, hz.2.trans_le hy.2⟩
      have h1 := (((hU.differentiable one_ne_zero z).hasDerivAt.fun_neg.div_const T).exp)
      refine ((hd.mul h1).add
        ((hasDerivAt_primitive_exp hUc T a z).const_mul (γ / T))).congr_deriv ?_
      rw [div_eq_iff hγ] at he
      have h2 : τ'' = (deriv U z * τ' z - γ) / T := by
        rw [eq_div_iff hT]
        linear_combination he
      rw [h2]
      field_simp
      ring
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 hgc hgd
      intervalIntegrable_const
    have hga : g a = 0 := by simp [hg, hI, h.reflecting]
    rw [intervalIntegral.integral_zero, hga, sub_zero] at h0
    have h3 : Real.exp (-U y / T) * Real.exp (U y / T) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      congr 1
      ring
    have h4 : τ' y * Real.exp (-U y / T) + γ / T * I y = 0 := h0.symm
    rw [meanPassageTimeDeriv]
    linear_combination Real.exp (U y / T) * h4 - τ' y * h3
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1
  have hc := continuous_integrand hUc T a
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
    (f := τ) (f' := meanPassageTimeDeriv γ T U a)
    (fun y hy => (h.deriv_eq y (hsub hy)).continuousWithinAt.mono hsub)
    (fun y hy => by
      have hy' : y ∈ Ioo a b := ⟨hx.1.trans_lt hy.1, hy.2⟩
      rw [← hτ' y (Ioo_subset_Icc_self hy')]
      exact (h.deriv_eq y (Ioo_subset_Icc_self hy')).hasDerivAt (Icc_mem_nhds hy'.1 hy'.2))
    ((continuous_const.mul hc).neg.intervalIntegrable _ _)
  simp only [meanPassageTimeDeriv, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, h.absorbing, zero_sub, neg_inj] at h1
  exact h1.symm

end PhysicsMath.StatisticalMechanics.EscapeRates
