module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Line integrals of a linear one-form

For a continuous bilinear form `β`, the line integral `∫ β (γ t) (γ' t) dt` of the one-form
`x ↦ β x` over closed paths. Pure analysis; no physical assumption is used.

## Main results
- `integral_circle_bilinear`: over the loop `cos t • x + sin t • y` it is `π (β x y - β y x)`
- `symmetric_iff_forall_loop_integral_eq_zero`: it vanishes for every closed `C¹` path if and only
  if `β` is symmetric
- `symmetric_iff_exists_primitive`: and this holds if and only if `x ↦ β x` has a primitive
-/

@[expose] public section

open Real intervalIntegral

namespace PhysicsMath.Mathematics

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (β : V →L[ℝ] V →L[ℝ] ℝ)

/-- The loop `cos t • x + sin t • y` has the velocity `-sin t • x + cos t • y`. -/
theorem hasDerivAt_circleLoop (x y : V) (t : ℝ) :
    HasDerivAt (fun t => cos t • x + sin t • y) ((-sin t) • x + cos t • y) t :=
  ((hasDerivAt_cos t).smul_const x).add ((hasDerivAt_sin t).smul_const y)

/-- **The integral over an elliptic loop**: `∫₀^{2π} β γ γ' = π (β x y - β y x)`. -/
theorem integral_circle_bilinear (x y : V) :
    ∫ t in (0)..(2 * π), β (cos t • x + sin t • y) ((-sin t) • x + cos t • y)
      = π * (β x y - β y x) := by
  have h : ∀ t, β (cos t • x + sin t • y) ((-sin t) • x + cos t • y)
      = (β y y - β x x) * (sin t * cos t) + β x y * cos t ^ 2 - β y x * sin t ^ 2 := by
    intro t
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have i1 : IntervalIntegrable (fun t => (β y y - β x x) * (sin t * cos t)) MeasureTheory.volume
      0 (2 * π) := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun t => β x y * cos t ^ 2) MeasureTheory.volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun t => β y x * sin t ^ 2) MeasureTheory.volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [h]
  rw [integral_sub (i1.add i2) i3, integral_add i1 i2]
  simp only [intervalIntegral.integral_const_mul, integral_sin_mul_cos₁, integral_cos_sq,
    integral_sin_sq, sin_two_pi, cos_two_pi, sin_zero, cos_zero]
  ring

/-- For a symmetric `β`, the function `β x x / 2` is a primitive of `x ↦ β x`. -/
theorem hasFDerivAt_half_bilinear (h : ∀ x y, β x y = β y x) (x : V) :
    HasFDerivAt (fun x => β x x / 2) (β x) x := by
  have h1 := β.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  have h2 := h1.mul_const (1 / 2 : ℝ)
  have hfun : (fun x => β x x / 2) = fun y => β (id y) (id y) * (1 / 2) := by
    funext y
    simp only [id]
    ring
  rw [hfun]
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [_root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
    id, smul_eq_mul]
  rw [h v x]
  ring

/-- A primitive of `x ↦ β x` gives no work on any closed `C¹` path. -/
theorem loop_integral_eq_zero_of_primitive {W : V → ℝ} (hW : ∀ x, HasFDerivAt W (β x) x)
    {γ γ' : ℝ → V} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hc : Continuous γ') {T : ℝ}
    (hT : γ T = γ 0) : ∫ t in (0)..T, β (γ t) (γ' t) = 0 := by
  have hg : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hd : ∀ t, HasDerivAt (fun s => W (γ s)) (β (γ t) (γ' t)) t := fun t =>
    (hW (γ t)).comp_hasDerivAt t (hγ t)
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hT, sub_self]

/-- **No work on closed paths** if and only if `β` is symmetric. -/
theorem symmetric_iff_forall_loop_integral_eq_zero :
    (∀ x y, β x y = β y x) ↔ ∀ (γ γ' : ℝ → V) (T : ℝ), (∀ t, HasDerivAt γ (γ' t) t) →
      Continuous γ' → γ T = γ 0 → ∫ t in (0)..T, β (γ t) (γ' t) = 0 := by
  constructor
  · intro h γ γ' T hγ hc hT
    exact loop_integral_eq_zero_of_primitive β (hasFDerivAt_half_bilinear β h) hγ hc hT
  · intro h x y
    have h0 := h _ _ (2 * π) (hasDerivAt_circleLoop x y) (by fun_prop) (by simp)
    rw [integral_circle_bilinear] at h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left pi_ne_zero)

/-- **A primitive exists** if and only if `β` is symmetric. -/
theorem symmetric_iff_exists_primitive :
    (∀ x y, β x y = β y x) ↔ ∃ W : V → ℝ, ∀ x, HasFDerivAt W (β x) x := by
  constructor
  · intro h
    exact ⟨_, hasFDerivAt_half_bilinear β h⟩
  · rintro ⟨W, hW⟩
    exact (symmetric_iff_forall_loop_integral_eq_zero β).2 fun _ _ _ hγ hc hT =>
      loop_integral_eq_zero_of_primitive β hW hγ hc hT

end PhysicsMath.Mathematics
