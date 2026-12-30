module

public import PhysicsMath.ClassicalFieldTheory.Solitons.ScalarField

/-!
# The Bäcklund transformation of the sine-Gordon equation

In the coordinates `X = (x + t)/2`, `T = (x - t)/2` the equation `φ_tt - φ_xx + sin φ = 0` reads
`φ_XT = sin φ`, and `∂_X = ∂_x + ∂_t`, `∂_T = ∂_x - ∂_t`. For `a ≠ 0` the two first-order
equations `½ ∂_X (ψ - φ) = a sin((ψ + φ)/2)` and `½ ∂_T (ψ + φ) = a⁻¹ sin((ψ - φ)/2)` imply that
both `φ` and `ψ` solve the sine-Gordon equation. From the vacuum `φ = 0` they give a moving kink.

## Physical assumptions
The sine-Gordon equation is an input that describes the system.

## Main definitions
- `IsBacklundPair a φ ψ`

## Main results
- `IsBacklundPair.isSineGordon_left`, `IsBacklundPair.isSineGordon_right`
- `isBacklundPair_zero_kink`: the kink obtained from the vacuum
- `inv_sqrt_eq_of_backlund`: its speed is `(1 - a²)/(1 + a²)`

## References
- M. J. Ablowitz, D. J. Kaup, A. C. Newell, H. Segur, *Method for Solving the Sine-Gordon
  Equation*, Phys. Rev. Lett. **30**, 1262 (1973)
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics PhysicsMath.Elasticity.Dislocations
open scoped ContDiff

namespace PhysicsMath.ClassicalFieldTheory.Solitons

/-- `ψ` is a **Bäcklund transform** of `φ` with the parameter `a`: the two first-order equations
`½ ∂_X (ψ - φ) = a sin((ψ + φ)/2)` and `½ ∂_T (ψ + φ) = a⁻¹ sin((ψ - φ)/2)`. -/
structure IsBacklundPair (a : ℝ) (φ ψ : ℝ → ℝ → ℝ) : Prop where
  ne_zero : a ≠ 0
  contDiff_left : ContDiff ℝ 2 (Function.uncurry φ)
  contDiff_right : ContDiff ℝ 2 (Function.uncurry ψ)
  /-- The equation in the direction `X`. -/
  eqX : ∀ t x, (deriv (ψ t) x + deriv (fun s => ψ s x) t
    - (deriv (φ t) x + deriv (fun s => φ s x) t)) / 2 = a * sin ((ψ t x + φ t x) / 2)
  /-- The equation in the direction `T`. -/
  eqT : ∀ t x, (deriv (ψ t) x - deriv (fun s => ψ s x) t
    + (deriv (φ t) x - deriv (fun s => φ s x) t)) / 2 = a⁻¹ * sin ((ψ t x - φ t x) / 2)

/-- The second derivatives of a `C²` field on the plane. -/
private theorem hasDerivAt_second {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 2 (Function.uncurry w))
    (t x : ℝ) :
    HasDerivAt (fun s => w s x) (deriv (fun s => w s x) t) t ∧
    HasDerivAt (w t) (deriv (w t) x) x ∧
    HasDerivAt (fun s => deriv (fun r => w r x) s) (deriv (deriv fun r => w r x) t) t ∧
    HasDerivAt (deriv (w t)) (deriv (deriv (w t)) x) x ∧
    HasDerivAt (fun y => deriv (fun r => w r y) t)
      (deriv (fun y => deriv (fun r => w r y) t) x) x ∧
    HasDerivAt (fun s => deriv (w s) x) (deriv (fun y => deriv (fun r => w r y) t) x) t := by
  have hmix : HasDerivAt (fun s => deriv (w s) x)
      (deriv (fun y => deriv (fun r => w r y) t) x) t := by
    have := hasDerivAt_fderiv_param (E := ℝ) (F := w) (W := univ) (u := t) (x := x) isOpen_univ
      hw.contDiffOn (mem_univ _) 1
    simpa only [fderiv_apply_one_eq_deriv] using this
  refine ⟨?_, ?_, ?_, ?_, ?_, hmix⟩
  · exact ((hw.comp (contDiff_id.prodMk contDiff_const)).differentiable two_ne_zero t).hasDerivAt
  · exact ((hw.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero x).hasDerivAt
  · exact (((contDiff_deriv_time hw).comp (contDiff_id.prodMk contDiff_const)).differentiable
      one_ne_zero t).hasDerivAt
  · exact (((contDiff_deriv_space hw).comp (contDiff_const.prodMk contDiff_id)).differentiable
      one_ne_zero x).hasDerivAt
  · exact (((contDiff_deriv_time hw).comp (contDiff_const.prodMk contDiff_id)).differentiable
      one_ne_zero x).hasDerivAt

private theorem IsBacklundPair.wave {a : ℝ} {φ ψ : ℝ → ℝ → ℝ} (h : IsBacklundPair a φ ψ)
    (t x : ℝ) :
    deriv (deriv fun s => φ s x) t - deriv (deriv (φ t)) x + sin (φ t x) = 0 ∧
      deriv (deriv fun s => ψ s x) t - deriv (deriv (ψ t)) x + sin (ψ t x) = 0 := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hasDerivAt_second h.contDiff_left t x
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hasDerivAt_second h.contDiff_right t x
  have hXx := (((q4.add q5).sub (p4.add p5)).div_const 2).unique
    ((((q2.add p2).div_const 2).sin.const_mul a).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => h.eqX t y))
  have hXt := (((q6.add q3).sub (p6.add p3)).div_const 2).unique
    ((((q1.add p1).div_const 2).sin.const_mul a).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => h.eqX s x))
  have hTx := (((q4.sub q5).add (p4.sub p5)).div_const 2).unique
    ((((q2.sub p2).div_const 2).sin.const_mul a⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => h.eqT t y))
  have hTt := (((q6.sub q3).add (p6.sub p3)).div_const 2).unique
    ((((q1.sub p1).div_const 2).sin.const_mul a⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => h.eqT s x))
  simp only [Pi.add_apply, Pi.sub_apply] at hXx hXt hTx hTt
  have ha : a * a⁻¹ = 1 := mul_inv_cancel₀ h.ne_zero
  set c := cos ((ψ t x + φ t x) / 2) with hc
  set d := cos ((ψ t x - φ t x) / 2) with hd
  have hψ : sin (ψ t x)
      = sin ((ψ t x + φ t x) / 2) * d + c * sin ((ψ t x - φ t x) / 2) := by
    rw [hc, hd, ← sin_add]
    congr 1
    ring
  have hφ : sin (φ t x)
      = sin ((ψ t x + φ t x) / 2) * d - c * sin ((ψ t x - φ t x) / 2) := by
    rw [hc, hd, ← sin_sub]
    congr 1
    ring
  have e1 := h.eqX t x
  have e2 := h.eqT t x
  have hsub : (deriv (deriv (ψ t)) x - deriv (deriv fun s => ψ s x) t
      - (deriv (deriv (φ t)) x - deriv (deriv fun s => φ s x) t)) / 2
      = c * sin ((ψ t x - φ t x) / 2) := by
    linear_combination hXx - hXt + a * c * e2 + c * sin ((ψ t x - φ t x) / 2) * ha
  have hadd : (deriv (deriv (ψ t)) x - deriv (deriv fun s => ψ s x) t
      + (deriv (deriv (φ t)) x - deriv (deriv fun s => φ s x) t)) / 2
      = sin ((ψ t x + φ t x) / 2) * d := by
    linear_combination hTx + hTt + a⁻¹ * d * e1 + d * sin ((ψ t x + φ t x) / 2) * ha
  constructor
  · rw [hφ]
    linear_combination hsub - hadd
  · rw [hψ]
    linear_combination -hsub - hadd

/-- The field one starts from solves the sine-Gordon equation. -/
theorem IsBacklundPair.isSineGordon_left {a : ℝ} {φ ψ : ℝ → ℝ → ℝ} (h : IsBacklundPair a φ ψ) :
    IsSineGordon φ :=
  ⟨h.contDiff_left, fun t x => (h.wave t x).1⟩

/-- **The Bäcklund transform solves the sine-Gordon equation.** -/
theorem IsBacklundPair.isSineGordon_right {a : ℝ} {φ ψ : ℝ → ℝ → ℝ} (h : IsBacklundPair a φ ψ) :
    IsSineGordon ψ :=
  ⟨h.contDiff_right, fun t x => (h.wave t x).2⟩

/-- **The kink from the vacuum**: `4 arctan e^{γ(x - ut)}` with `γ = (a + a⁻¹)/2` and
`u = (1 - a²)/(1 + a²)` is a Bäcklund transform of `0`. -/
theorem isBacklundPair_zero_kink {a : ℝ} (ha : a ≠ 0) :
    IsBacklundPair a 0 fun t x =>
      kinkProfile ((a + a⁻¹) / 2 * (x - (1 - a ^ 2) / (1 + a ^ 2) * t)) := by
  set γ := (a + a⁻¹) / 2 with hγ
  set u := (1 - a ^ 2) / (1 + a ^ 2) with hu
  have hγu : γ * u = (a⁻¹ - a) / 2 := by
    have : 1 + a ^ 2 ≠ 0 := by positivity
    rw [hγ, hu]
    field_simp
    ring
  have hK : ∀ y, HasDerivAt kinkProfile (2 * sin (kinkProfile y / 2)) y := fun y => by
    have h := (contDiff_kinkProfile.differentiable two_ne_zero y).hasDerivAt
    rwa [deriv_kinkProfile] at h
  have hx : ∀ t x, deriv (fun y => kinkProfile (γ * (y - u * t))) x
      = 2 * sin (kinkProfile (γ * (x - u * t)) / 2) * γ := fun t x => by
    have h := (hK (γ * (x - u * t))).comp x (((hasDerivAt_id x).sub_const (u * t)).const_mul γ)
    rw [mul_one] at h
    exact h.deriv
  have ht : ∀ t x, deriv (fun s => kinkProfile (γ * (x - u * s))) t
      = 2 * sin (kinkProfile (γ * (x - u * t)) / 2) * -(γ * u) := fun t x => by
    have h := (hK (γ * (x - u * t))).comp t
      ((((hasDerivAt_id t).const_mul u).const_sub x).const_mul γ)
    rw [mul_one, mul_neg] at h
    exact h.deriv
  have h0 : ∀ t, (0 : ℝ → ℝ → ℝ) t = fun _ => 0 := fun t => rfl
  refine ⟨ha, contDiff_const, contDiff_kinkProfile.comp (contDiff_const.mul
    (contDiff_snd.sub (contDiff_const.mul contDiff_fst))), fun t x => ?_, fun t x => ?_⟩
  · simp only [h0, deriv_const', hx, ht, add_zero, sub_zero]
    rw [hγu, hγ]
    ring
  · simp only [h0, deriv_const', hx, ht, add_zero, sub_zero]
    rw [hγu, hγ]
    ring

/-- For `a > 0` the factor `(a + a⁻¹)/2` is the Lorentz factor of the speed
`(1 - a²)/(1 + a²)`. -/
theorem inv_sqrt_eq_of_backlund {a : ℝ} (ha : 0 < a) :
    (√(1 - ((1 - a ^ 2) / (1 + a ^ 2)) ^ 2))⁻¹ = (a + a⁻¹) / 2 := by
  have h1 : 0 < 1 + a ^ 2 := by positivity
  have h : 1 - ((1 - a ^ 2) / (1 + a ^ 2)) ^ 2 = (2 * a / (1 + a ^ 2)) ^ 2 := by
    field_simp
    ring
  rw [h, sqrt_sq (by positivity), inv_div]
  field_simp
  ring

end PhysicsMath.ClassicalFieldTheory.Solitons
