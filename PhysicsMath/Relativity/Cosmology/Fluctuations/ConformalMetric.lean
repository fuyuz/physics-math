module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.PseudoRiemannian.Diagonal
public import PhysicsMath.Mathematics.PseudoRiemannian.Variation.Divergence
public import PhysicsMath.Relativity.Cosmology.Examples.Flat
public import PhysicsMath.Relativity.Cosmology.HubbleRate

/-!
# A flat expanding universe in conformal time

The metric `g = a(η)² diag(1, -1, -1, -1)` in Cartesian coordinates `(η, x, y, z)`, where the
conformal time `η` is defined by `dη = dx⁰/a`. The scale factor is the structure `ScaleFactor` of
`FLRW.lean`, read as a function of `η`. A prime is `d/dη` and `ℋ = a'/a`.

## Inputs
The symmetric form of the metric. That it solves Einstein's equation for some matter is not used
here. Signature `(+,-,-,-)`.

## Main definitions
- `conformalMetric a`
- `deSitterScaleFactor H`: `a = -1/(H η)`, `η < 0`
- `linearScaleFactor C`: `a = C η`, `η > 0`, the radiation era

## Main results
- `volumeDensity_conformalMetric`: `√|det g| = a⁴`
- `conformalEquation_of_cosmicTime`: `u'' + 2 ℋ u' = a² (f̈ + 3 H ḟ)` for `u (η) = f (x⁰ (η))`
- `deSitterScaleFactor_eq_exponential`: `a = e^(H x⁰)` with `d x⁰/dη = a`
- `linearScaleFactor_eq_radiation`: `a = η/2` is the radiation solution `a = (x⁰)^(1/2)`

## References
- R. M. Wald, *General Relativity*, §5.3
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.Cosmology

variable (a : ScaleFactor)

/-- The region `η ∈ a.times` of the coordinates `(η, x, y, z)`. -/
def conformalDomain : Set (Fin 4 → ℝ) := {y | y 0 ∈ a.times}

theorem isOpen_conformalDomain : IsOpen (conformalDomain a) :=
  a.isOpen_times.preimage (continuous_apply 0)

/-- The diagonal entries `a(η)² (1, -1, -1, -1)`. -/
noncomputable def conformalDiagonal (i : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  (if i = 0 then 1 else -1) * a.toFun (y 0) ^ 2

/-- A function of the scale factor of the time coordinate is smooth on the domain. -/
theorem contDiffOn_scaleFactor_time :
    ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ => a.toFun (y 0)) (conformalDomain a) :=
  a.smooth.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffOn fun _ hy => hy

/-- The metric `a(η)² diag(1, -1, -1, -1)` of a flat expanding universe in conformal time. -/
noncomputable def conformalMetric : ChartMetric 4 :=
  ChartMetric.ofDiagonal (conformalDomain a) (isOpen_conformalDomain a) (conformalDiagonal a)
    (fun _ => contDiffOn_const.mul ((contDiffOn_scaleFactor_time a).pow 2))
    (fun _ hy i => mul_ne_zero (by split <;> norm_num) (pow_ne_zero 2 (a.ne_zero hy)))

variable {a} {y : Fin 4 → ℝ}

/-- **The volume element** `√|det g| = a⁴`. -/
theorem volumeDensity_conformalMetric :
    (conformalMetric a).volumeDensity y = a.toFun (y 0) ^ 4 := by
  have h : ((conformalMetric a).toFun y).det = -(a.toFun (y 0) ^ 4) ^ 2 := by
    change (Matrix.diagonal fun i => conformalDiagonal a i y).det = _
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [conformalDiagonal, Fin.reduceEq, ↓reduceIte]
    ring
  rw [ChartMetric.volumeDensity, h, abs_neg, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

/-- **The field equation in cosmic time.** Let `x⁰ = τ(η)` with `dτ/dη = a` and
`a(η) = b(τ(η))`, where `b` is the scale factor as a function of `x⁰`. Then for `u = f ∘ τ`,
`u'' + 2 ℋ u' = a² (f̈ + 3 H ḟ)`: the friction term `2 ℋ u'` of conformal time is the term
`3 H ḟ` of `scalarField_equation`. -/
theorem conformalEquation_of_cosmicTime {b : ScaleFactor} {τ f : ℝ → ℝ} {η : ℝ}
    (hτ : ∀ s ∈ a.times, HasDerivAt τ (a.toFun s) s) (hb : ∀ s ∈ a.times, τ s ∈ b.times)
    (hab : ∀ s ∈ a.times, a.toFun s = b.toFun (τ s)) (hf : ContDiffOn ℝ 2 f b.times)
    (hη : η ∈ a.times) :
    deriv (deriv (f ∘ τ)) η + 2 * hubbleRate a η * deriv (f ∘ τ) η
      = a.toFun η ^ 2 * (deriv (deriv f) (τ η) + 3 * hubbleRate b (τ η) * deriv f (τ η)) := by
  have hf1 : ∀ t ∈ b.times, HasDerivAt f (deriv f t) t := fun t ht =>
    ((hf.contDiffAt (b.isOpen_times.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hf2 : HasDerivAt (deriv f) (deriv (deriv f) (τ η)) (τ η) :=
    (((hf.deriv_of_isOpen (m := 1) b.isOpen_times (by norm_num)).contDiffAt
      (b.isOpen_times.mem_nhds (hb η hη))).differentiableAt one_ne_zero).hasDerivAt
  have h1 : ∀ s ∈ a.times, HasDerivAt (f ∘ τ) (deriv f (τ s) * a.toFun s) s := fun s hs =>
    (hf1 _ (hb s hs)).comp s (hτ s hs)
  have hd : deriv (f ∘ τ) =ᶠ[𝓝 η] fun s => deriv f (τ s) * a.toFun s :=
    Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hη) fun s hs => (h1 s hs).deriv
  have ha' : deriv a.toFun η = deriv b.toFun (τ η) * a.toFun η := by
    have heq : a.toFun =ᶠ[𝓝 η] b.toFun ∘ τ :=
      Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hη) hab
    rw [heq.deriv_eq]
    exact ((b.hasDerivAt (hb η hη)).comp η (hτ η hη)).deriv
  have h2 : HasDerivAt (fun s => deriv f (τ s) * a.toFun s)
      (deriv (deriv f) (τ η) * a.toFun η * a.toFun η + deriv f (τ η) * deriv a.toFun η) η :=
    (hf2.comp η (hτ η hη)).mul (a.hasDerivAt hη)
  rw [hd.deriv_eq, h2.deriv, (h1 η hη).deriv, hubbleRate, hubbleRate, ← hab η hη, ha']
  have h0 := a.ne_zero hη
  field_simp
  ring

/-- **De Sitter spacetime in conformal time**: `a = -1/(H η)` for `η < 0`. -/
noncomputable def deSitterScaleFactor (H : ℝ) (hH : 0 < H) : ScaleFactor where
  times := Iio 0
  isOpen_times := isOpen_Iio
  toFun η := -(H * η)⁻¹
  smooth _ hη := ((contDiffAt_const.mul contDiffAt_id).inv
    (mul_neg_of_pos_of_neg hH hη).ne).neg.contDiffWithinAt
  pos _ hη := neg_pos.2 (inv_lt_zero.2 (mul_neg_of_pos_of_neg hH hη))

/-- `a = -1/(H η)` is the exponential expansion `e^(H x⁰)`: with the cosmic time
`x⁰ = -log (-H η)/H` one has `dx⁰/dη = a` and `a = e^(H x⁰)`. -/
theorem deSitterScaleFactor_eq_exponential {H η : ℝ} (hH : 0 < H) (hη : η < 0) :
    HasDerivAt (fun s => -Real.log (-(H * s)) / H) ((deSitterScaleFactor H hH).toFun η) η ∧
      (deSitterScaleFactor H hH).toFun η
        = (exponentialScaleFactor H).toFun (-Real.log (-(H * η)) / H) := by
  have h0 : 0 < -(H * η) := neg_pos.2 (mul_neg_of_pos_of_neg hH hη)
  change HasDerivAt _ (-(H * η)⁻¹) η ∧ -(H * η)⁻¹ = Real.exp (H * (-Real.log (-(H * η)) / H))
  constructor
  · have h : HasDerivAt (fun s => -(H * s)) (-H) η := by
      simpa using ((hasDerivAt_id η).const_mul H).fun_neg
    refine ((h.log h0.ne').fun_neg.div_const H).congr_deriv ?_
    have := hη.ne
    have := hH.ne'
    field_simp
  · rw [mul_div_cancel₀ _ hH.ne', Real.exp_neg, Real.exp_log h0, inv_neg]

/-- The scale factor `a = C η` for `η > 0`: a universe dominated by radiation. -/
noncomputable def linearScaleFactor (C : ℝ) (hC : 0 < C) : ScaleFactor where
  times := Ioi 0
  isOpen_times := isOpen_Ioi
  toFun η := C * η
  smooth := (contDiff_const.mul contDiff_id).contDiffOn
  pos _ hη := mul_pos hC hη

/-- `ℋ = 1/η` for `a = C η`. -/
theorem hubbleRate_linear {C : ℝ} (hC : 0 < C) (η : ℝ) :
    hubbleRate (linearScaleFactor C hC) η = 1 / η := by
  have h : HasDerivAt (linearScaleFactor C hC).toFun C η := by
    simpa using! (hasDerivAt_id η).const_mul C
  rw [hubbleRate, h.deriv, show (linearScaleFactor C hC).toFun η = C * η from rfl,
    div_mul_cancel_left₀ hC.ne', one_div]

/-- `a = η/2` is the radiation solution `a = (x⁰)^(1/2)` of the Friedmann equations: with
`x⁰ = η²/4` one has `dx⁰/dη = a` and `a = (x⁰)^(1/2)`. -/
theorem linearScaleFactor_eq_radiation {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun s : ℝ => s ^ 2 / 4) ((linearScaleFactor (1 / 2) one_half_pos).toFun η) η ∧
      (linearScaleFactor (1 / 2) one_half_pos).toFun η
        = (powerScaleFactor (1 / 2)).toFun (η ^ 2 / 4) := by
  change HasDerivAt _ (1 / 2 * η) η ∧ 1 / 2 * η = (η ^ 2 / 4) ^ (1 / 2 : ℝ)
  constructor
  · refine ((hasDerivAt_pow 2 η).div_const 4).congr_deriv ?_
    push_cast
    ring
  · have e : η ^ 2 / 4 = (η / 2) ^ 2 := by ring
    rw [e, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    ring

end PhysicsMath.Relativity.Cosmology
