module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.PlasmaPhysics.Confinement.Equilibrium

/-!
# Straight pinches and Bennett's relation

A straight cylindrical column of plasma with the field `B_θ(r)` around the axis and `B_z(r)` along
it. To have smooth Cartesian fields on the axis the profiles are written as functions of `s = r²`:
`B = (-y f(s), x f(s), g(s))` and `p = P(s)`, so that `B_θ(r) = r f(r²)`, `B_z(r) = g(r²)` and
`p(r) = P(r²)`. The column is in equilibrium iff `d/dr (p + B_z²/2) + (B_θ/r) d(r B_θ)/dr = 0`, that
is `P' + g g' + f (f + s f') = 0`.

## Physical assumptions
Those of `IsStaticEquilibrium` (`Equilibrium.lean`). The column is infinitely long.

## Main definitions
- `radSq x`: the square `s` of the distance from the axis
- `pinchField f g`, `pinchPressure P`
- `axialCurrent f`: the component of `∇ × B` along the axis

## Main results
- `vecCurl_pinchField`
- `isStaticEquilibrium_pinch_iff`, `pinch_equilibrium_radial_iff`: **the equilibrium condition**
- `integral_pinch_pressure`: **the mean of `p + B_z²/2` over a disc** is
  `p(a) + (B_θ(a)² + B_z(a)²)/2`
- `integral_axialCurrent`: the current through the disc is `I = 2π a B_θ(a)`
- `bennett_relation`: **Bennett's relation** `I² = 8π ∫ p dA`
- `isStaticEquilibrium_uniformCurrent`: the column with a uniform current,
  `p = (J²/4)(a² - r²)`

## References
- M. Kruskal, M. Schwarzschild, *Some instabilities of a completely ionized plasma*, Proc. R. Soc.
  Lond. A **223**, 348 (1954)
-/

@[expose] public section

open Matrix Set intervalIntegral PhysicsMath.Mathematics
open scoped ContDiff Real

namespace PhysicsMath.PlasmaPhysics

/-- The square `x² + y²` of the distance from the `z` axis. -/
def radSq (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The field of a straight pinch: `B_θ = r f(r²)` around the axis and `B_z = g(r²)` along it. -/
def pinchField (f g : ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(x 1 * f (radSq x)), x 0 * f (radSq x), g (radSq x)]

/-- The pressure `P(r²)` of a straight pinch. -/
def pinchPressure (P : ℝ → ℝ) (x : Fin 3 → ℝ) : ℝ := P (radSq x)

/-- The component `j_z = (1/r) d(r B_θ)/dr` of the current `∇ × B` of a pinch. -/
noncomputable def axialCurrent (f : ℝ → ℝ) (s : ℝ) : ℝ := 2 * (f s + s * deriv f s)

variable {f g P : ℝ → ℝ} {x : Fin 3 → ℝ} {n : ℕ∞ω}

theorem radSq_nonneg (x : Fin 3 → ℝ) : 0 ≤ radSq x := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem contDiff_radSq : ContDiff ℝ n radSq :=
  ((contDiff_pi.1 contDiff_id 0).pow 2).add ((contDiff_pi.1 contDiff_id 1).pow 2)

theorem contDiff_pinchField (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (pinchField f g) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact ((contDiff_pi.1 contDiff_id 1).mul (hf.comp contDiff_radSq)).neg
  · exact (contDiff_pi.1 contDiff_id 0).mul (hf.comp contDiff_radSq)
  · exact hg.comp contDiff_radSq

/-- The derivative of a function of the distance from the axis. -/
theorem partialDeriv_comp_radSq (hf : DifferentiableAt ℝ f (radSq x)) (i : Fin 3) :
    partialDeriv i (fun y => f (radSq y)) x
      = deriv f (radSq x) * ![2 * x 0, 2 * x 1, 0] i := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).pow 2
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x).pow 2
  have h := hf.hasDerivAt.comp_hasFDerivAt x (h0.add h1)
  have e : fderiv ℝ (fun y => f (radSq y)) x = _ := h.fderiv
  rw [partialDeriv, e]
  fin_cases i <;> simp

theorem partialDeriv_coordinate (i j : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv i (fun y : Fin 3 → ℝ => y j) x = if i = j then 1 else 0 := by
  rw [partialDeriv, (hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
  simp [Pi.single_apply, eq_comm]

private theorem partialDeriv_coordinate_mul (hf : DifferentiableAt ℝ f (radSq x)) (i j : Fin 3) :
    partialDeriv i (fun y => y j * f (radSq y)) x
      = (if i = j then 1 else 0) * f (radSq x)
        + x j * (deriv f (radSq x) * ![2 * x 0, 2 * x 1, 0] i) := by
  have hc : DifferentiableAt ℝ (fun y => f (radSq y)) x :=
    hf.comp x ((contDiff_radSq (n := 1)).differentiable one_ne_zero x)
  rw [partialDeriv_mul (f := fun y : Fin 3 → ℝ => y j) (differentiableAt_apply j x) hc,
    partialDeriv_coordinate, partialDeriv_comp_radSq hf]

/-- The current of a straight pinch. -/
theorem vecCurl_pinchField (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Fin 3 → ℝ) :
    vecCurl (pinchField f g) x
      = ![2 * x 1 * deriv g (radSq x), -(2 * x 0 * deriv g (radSq x)),
          axialCurrent f (radSq x)] := by
  have h0 : (fun y => pinchField f g y 0) = fun y => -(y 1 * f (radSq y)) := rfl
  have h1 : (fun y => pinchField f g y 1) = fun y => y 0 * f (radSq y) := rfl
  have h2 : (fun y => pinchField f g y 2) = fun y => g (radSq y) := rfl
  funext i
  fin_cases i <;>
    simp [vecCurl, h0, h1, h2, partialDeriv_neg, partialDeriv_coordinate_mul (hf _),
      partialDeriv_comp_radSq (hg _), axialCurrent] <;> simp only [radSq] <;> ring

theorem vecDiv_pinchField (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Fin 3 → ℝ) :
    vecDiv (pinchField f g) x = 0 := by
  have h0 : (fun y => pinchField f g y 0) = fun y => -(y 1 * f (radSq y)) := rfl
  have h1 : (fun y => pinchField f g y 1) = fun y => y 0 * f (radSq y) := rfl
  have h2 : (fun y => pinchField f g y 2) = fun y => g (radSq y) := rfl
  simp [vecDiv, Fin.sum_univ_three, h0, h1, h2, partialDeriv_neg,
    partialDeriv_coordinate_mul (hf _), partialDeriv_comp_radSq (hg _)]
  ring

/-- **The equilibrium of a straight pinch**: `P' + g g' + f (f + s f') = 0` for all `s = r² ≥ 0`. -/
theorem isStaticEquilibrium_pinch_iff (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hP : ContDiff ℝ 1 P) :
    IsStaticEquilibrium (pinchPressure P) (pinchField f g)
      ↔ ∀ s, 0 ≤ s → deriv P s + g s * deriv g s + f s * (f s + s * deriv f s) = 0 := by
  have hfd := hf.differentiable one_ne_zero
  have hgd := hg.differentiable one_ne_zero
  have hPd := hP.differentiable one_ne_zero
  -- the force balance at one point
  have key : ∀ x, vecGrad (pinchPressure P) x
        - vecCurl (pinchField f g) x ⨯₃ pinchField f g x
      = (2 * (deriv P (radSq x) + g (radSq x) * deriv g (radSq x)
          + f (radSq x) * (f (radSq x) + radSq x * deriv f (radSq x)))) • ![x 0, x 1, 0] := by
    intro x
    have hp : ∀ i, vecGrad (pinchPressure P) x i
        = deriv P (radSq x) * ![2 * x 0, 2 * x 1, 0] i :=
      fun i => partialDeriv_comp_radSq (hPd _) i
    funext i
    fin_cases i <;>
      simp [hp, vecCurl_pinchField hfd hgd, cross_apply, pinchField, axialCurrent] <;> ring
  constructor
  · intro h
    have hpos : ∀ s, 0 < s → deriv P s + g s * deriv g s + f s * (f s + s * deriv f s) = 0 := by
      intro s hs
      have hx : radSq ![√s, 0, 0] = s := by simp [radSq, Real.sq_sqrt hs.le]
      have h0 := congrFun (key ![√s, 0, 0]) 0
      rw [h.force_balance, sub_self, hx] at h0
      simpa [(Real.sqrt_pos.2 hs).ne'] using h0.symm
    have hc : Continuous fun s => deriv P s + g s * deriv g s + f s * (f s + s * deriv f s) :=
      ((hP.continuous_deriv le_rfl).add (hg.continuous.mul (hg.continuous_deriv le_rfl))).add
        (hf.continuous.mul (hf.continuous.add (continuous_id.mul (hf.continuous_deriv le_rfl))))
    have hcl : closure (Ioi (0 : ℝ)) ⊆ {s | deriv P s + g s * deriv g s
        + f s * (f s + s * deriv f s) = 0} :=
      closure_minimal hpos (isClosed_eq hc continuous_const)
    rw [closure_Ioi] at hcl
    exact fun s hs => hcl hs
  · intro h
    refine ⟨hP.comp contDiff_radSq, contDiff_pinchField hf hg, vecDiv_pinchField hfd hgd,
      fun x => sub_eq_zero.1 ?_⟩
    rw [key, h _ (radSq_nonneg x), mul_zero, zero_smul]

/-- The equilibrium condition in the distance `r` from the axis:
`d/dr (p + B_z²/2) + (B_θ/r) d(r B_θ)/dr = 0` with `B_θ = r f(r²)`, `B_z = g(r²)`, `p = P(r²)`. -/
theorem pinch_equilibrium_radial_iff (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hP : Differentiable ℝ P) {r : ℝ} (hr : 0 < r) :
    deriv (fun r => P (r ^ 2) + g (r ^ 2) ^ 2 / 2) r
        + r * f (r ^ 2) / r * deriv (fun r => r * (r * f (r ^ 2))) r = 0
      ↔ deriv P (r ^ 2) + g (r ^ 2) * deriv g (r ^ 2)
          + f (r ^ 2) * (f (r ^ 2) + r ^ 2 * deriv f (r ^ 2)) = 0 := by
  have hs : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have comp : ∀ {h : ℝ → ℝ}, Differentiable ℝ h →
      HasDerivAt (fun r => h (r ^ 2)) (deriv h (r ^ 2) * (2 * r)) r :=
    fun hh => (hh _).hasDerivAt.comp r hs
  have h1 : HasDerivAt (fun r => P (r ^ 2) + g (r ^ 2) ^ 2 / 2)
      (2 * r * (deriv P (r ^ 2) + g (r ^ 2) * deriv g (r ^ 2))) r := by
    refine ((comp hP).add (((comp hg).fun_pow 2).div_const 2)).congr_deriv ?_
    push_cast
    ring
  have h2 : HasDerivAt (fun r => r * (r * f (r ^ 2)))
      (2 * r * (f (r ^ 2) + r ^ 2 * deriv f (r ^ 2))) r := by
    refine ((hasDerivAt_id' r).mul ((hasDerivAt_id' r).mul (comp hf))).congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  rw [h1.deriv, h2.deriv, mul_div_cancel_left₀ _ hr.ne',
    show ∀ a b c d : ℝ, a * b + c * (a * d) = a * (b + c * d) from fun a b c d => by ring,
    mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hr.ne')]

/-! ### Bennett's relation -/

/-- The virial relation of a straight pinch in the variable `s = r²`. -/
private theorem integral_pressure_sq (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hP : ContDiff ℝ 1 P)
    (h : ∀ s, 0 ≤ s → deriv P s + g s * deriv g s + f s * (f s + s * deriv f s) = 0)
    {S : ℝ} (hS : 0 ≤ S) :
    ∫ s in (0 : ℝ)..S, (P s + g s ^ 2 / 2) = S * (P S + g S ^ 2 / 2) + (S * f S) ^ 2 / 2 := by
  have hc : Continuous fun s => P s + g s ^ 2 / 2 :=
    hP.continuous.add ((hg.continuous.pow 2).div_const 2)
  have hd : ∀ s ∈ uIcc 0 S, HasDerivAt (fun s => s * (P s + g s ^ 2 / 2) + (s * f s) ^ 2 / 2)
      (P s + g s ^ 2 / 2) s := by
    intro s hs
    rw [uIcc_of_le hS] at hs
    have hP' := (hP.differentiable one_ne_zero s).hasDerivAt
    have hg' := (hg.differentiable one_ne_zero s).hasDerivAt
    have hf' := (hf.differentiable one_ne_zero s).hasDerivAt
    refine (((hasDerivAt_id' s).mul (hP'.add ((hg'.pow 2).div_const 2))).add
      ((((hasDerivAt_id' s).mul hf').pow 2).div_const 2)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    push_cast
    linear_combination s * h s hs.1
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

/-- The integral over a disc of a function of the distance from the axis, in the variable
`s = r²`. -/
private theorem integral_disc {h : ℝ → ℝ} (hh : Continuous h) (a : ℝ) :
    ∫ r in (0 : ℝ)..a, 2 * π * r * h (r ^ 2) = π * ∫ s in (0 : ℝ)..a ^ 2, h s := by
  have hd : ∀ r ∈ uIcc 0 a, HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := fun r _ => by
    simpa using hasDerivAt_pow 2 r
  have := integral_comp_mul_deriv (a := 0) (b := a) (g := h) hd (by fun_prop) hh
  rw [zero_pow two_ne_zero] at this
  rw [← this, ← integral_const_mul]
  exact integral_congr fun r _ => by
    simp only [Function.comp_apply]
    ring

/-- **The mean of `p + B_z²/2` in a disc of radius `a`** around the axis equals
`p(a) + (B_θ(a)² + B_z(a)²)/2`, the total pressure at the edge. -/
theorem integral_pinch_pressure (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hP : ContDiff ℝ 1 P)
    (h : IsStaticEquilibrium (pinchPressure P) (pinchField f g)) (a : ℝ) :
    ∫ r in (0 : ℝ)..a, 2 * π * r * (P (r ^ 2) + g (r ^ 2) ^ 2 / 2)
      = π * a ^ 2 * (P (a ^ 2) + ((a * f (a ^ 2)) ^ 2 + g (a ^ 2) ^ 2) / 2) := by
  have hc : Continuous fun s => P s + g s ^ 2 / 2 :=
    hP.continuous.add ((hg.continuous.pow 2).div_const 2)
  rw [integral_disc hc, integral_pressure_sq hf hg hP
    ((isStaticEquilibrium_pinch_iff hf hg hP).1 h) (sq_nonneg a)]
  ring

/-- **The current through the disc** of radius `a` is `2πa B_θ(a)`. -/
theorem integral_axialCurrent (hf : ContDiff ℝ 1 f) (a : ℝ) :
    ∫ r in (0 : ℝ)..a, 2 * π * r * axialCurrent f (r ^ 2) = 2 * π * a * (a * f (a ^ 2)) := by
  have hc : Continuous (axialCurrent f) :=
    continuous_const.mul (hf.continuous.add (continuous_id.mul (hf.continuous_deriv le_rfl)))
  have hd : ∀ s ∈ uIcc 0 (a ^ 2), HasDerivAt (fun s => 2 * (s * f s)) (axialCurrent f s) s := by
    intro s _
    refine (((hasDerivAt_id' s).mul
      (hf.differentiable one_ne_zero s).hasDerivAt).const_mul 2).congr_deriv ?_
    rw [axialCurrent, one_mul]
  rw [integral_disc hc, integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

/-- **Bennett's relation**: a column held by its own current only (`B_z` uniform), with the pressure
zero at the radius `a`, carries the current `I` with `I² = 8π ∫ p dA`, whatever the profile of the
current. Here `∇ × B = j`. -/
theorem bennett_relation (hf : ContDiff ℝ 1 f) (hP : ContDiff ℝ 1 P) {b a : ℝ}
    (h : IsStaticEquilibrium (pinchPressure P) (pinchField f fun _ => b))
    (hedge : P (a ^ 2) = 0) :
    (∫ r in (0 : ℝ)..a, 2 * π * r * axialCurrent f (r ^ 2)) ^ 2
      = 8 * π * ∫ r in (0 : ℝ)..a, 2 * π * r * P (r ^ 2) := by
  have heq := (isStaticEquilibrium_pinch_iff hf contDiff_const hP).1 h
  have hv := integral_pressure_sq hf contDiff_const hP heq (sq_nonneg a)
  rw [integral_add (hP.continuous.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, hedge, smul_eq_mul, sub_zero, zero_add] at hv
  have hv' : ∫ s in (0 : ℝ)..a ^ 2, P s = (a ^ 2 * f (a ^ 2)) ^ 2 / 2 := by
    linear_combination hv
  rw [integral_axialCurrent hf, integral_disc hP.continuous, hv']
  ring

/-! ### A column with a uniform current -/

/-- **The column with the uniform current `J`** and the pressure `p = (J²/4)(a² - r²)`, in a uniform
field `b` along the axis, is in equilibrium. -/
theorem isStaticEquilibrium_uniformCurrent (J a b : ℝ) :
    IsStaticEquilibrium (pinchPressure fun s => J ^ 2 / 4 * (a ^ 2 - s))
      (pinchField (fun _ => J / 2) fun _ => b) := by
  have hP : ContDiff ℝ 1 fun s : ℝ => J ^ 2 / 4 * (a ^ 2 - s) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  refine (isStaticEquilibrium_pinch_iff contDiff_const contDiff_const hP).2 fun s _ => ?_
  have h : deriv (fun s : ℝ => J ^ 2 / 4 * (a ^ 2 - s)) s = -(J ^ 2 / 4) := by
    rw [(((hasDerivAt_id' s).const_sub (a ^ 2)).const_mul (J ^ 2 / 4)).deriv]
    ring
  rw [h, deriv_const, deriv_const]
  ring

/-- The current of that column is `J` everywhere. -/
theorem axialCurrent_uniform (J s : ℝ) : axialCurrent (fun _ => J / 2) s = J := by
  rw [axialCurrent, deriv_const]
  ring

end PhysicsMath.PlasmaPhysics
