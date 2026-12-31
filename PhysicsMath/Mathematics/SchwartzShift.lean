module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shifted Schwartz functions and the substitution `u = x + y`, `v = x - y`

For Schwartz functions `f`, `g` on the line the function `y ↦ conj f(x+y) g(x-y)` is again a
Schwartz function. A double integral of `a(x+y) b(x-y)` factorizes. Pure analysis; no physical
assumption is used.

## Main definitions
- `conjSchwartz f`: the complex conjugate of `f`
- `pairKernel f g x`: `y ↦ conj f(x+y) g(x-y)`

## Main results
- `integrable_mul_two_mul_sub`, `integral_integral_mul_add_sub`:
  `∫∫ a(x+y) b(x-y) dy dx = (∫a)(∫b)/2`
-/

@[expose] public section

open MeasureTheory SchwartzMap
open scoped ComplexConjugate SchwartzMap

namespace PhysicsMath.Mathematics

/-- The complex conjugate of a Schwartz function. -/
noncomputable def conjSchwartz (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) f

@[simp]
theorem conjSchwartz_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : conjSchwartz f x = conj (f x) := rfl

/-- The function `y ↦ conj f(x+y) g(x-y)`. -/
noncomputable def pairKernel (f g : 𝓢(ℝ, ℂ)) (x : ℝ) : 𝓢(ℝ, ℂ) :=
  smulLeftCLM ℂ
    (compSubConstCLM ℂ x (compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) g))
    (compSubConstCLM ℂ (-x) (conjSchwartz f))

@[simp]
theorem pairKernel_apply (f g : 𝓢(ℝ, ℂ)) (x y : ℝ) :
    pairKernel f g x y = conj (f (x + y)) * g (x - y) := by
  rw [pairKernel, smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _)]
  simp only [compSubConstCLM_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.coe_neg, conjSchwartz_apply, smul_eq_mul, sub_neg_eq_add,
    Pi.neg_apply, id_eq, neg_sub, add_comm y x]
  rw [mul_comm]

/-- Along a compact set of parameters, a continuous family of Schwartz functions is bounded by
`C/(1+y²)`, uniformly for shifts near a point. -/
theorem exists_norm_sub_le_of_isCompact {α : Type*} [TopologicalSpace α] {f : α → 𝓢(ℝ, ℂ)}
    (hf : Continuous f) {S : Set α} (hS : IsCompact S) (x₀ : ℝ) :
    ∃ C : ℝ, ∀ s ∈ S, ∀ x, |x - x₀| ≤ 1 → ∀ y, ‖f s (x - y)‖ ≤ C * (1 + y ^ 2)⁻¹ := by
  have hc : ∀ k : ℕ, ∃ B : ℝ, ∀ s ∈ S, SchwartzMap.seminorm ℝ k 0 (f s) ≤ B := by
    intro k
    have h : Continuous fun s => SchwartzMap.seminorm ℝ k 0 (f s) :=
      ((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (k, 0)).comp hf
    obtain ⟨B, hB⟩ := hS.bddAbove_image h.continuousOn
    exact ⟨B, fun s hs => hB ⟨s, hs, rfl⟩⟩
  obtain ⟨A, hA⟩ := hc 0
  obtain ⟨B, hB⟩ := hc 2
  refine ⟨(1 + 2 * (|x₀| + 1) ^ 2) * A + 2 * B, fun s hs x hx y => ?_⟩
  have hA' : ‖f s (x - y)‖ ≤ A := (norm_le_seminorm ℝ (f s) _).trans (hA s hs)
  have hB' : (x - y) ^ 2 * ‖f s (x - y)‖ ≤ B := by
    have := norm_pow_mul_le_seminorm ℝ (f s) 2 (x - y)
    rw [Real.norm_eq_abs, sq_abs] at this
    exact this.trans (hB s hs)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hx' : x ^ 2 ≤ (|x₀| + 1) ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    linarith [abs_sub_abs_le_abs_sub x x₀]
  have hy : y ^ 2 ≤ 2 * (|x₀| + 1) ^ 2 + 2 * (x - y) ^ 2 := by
    nlinarith [sq_nonneg (x - y + x)]
  have h1 := mul_le_mul_of_nonneg_right hy (norm_nonneg (f s (x - y)))
  have h2 := mul_le_mul_of_nonneg_left hA' (show 0 ≤ 1 + 2 * (|x₀| + 1) ^ 2 by positivity)
  nlinarith

/-- A shifted Schwartz function is bounded by `C/(1+y²)`, uniformly for shifts near a point. -/
theorem exists_norm_sub_le (f : 𝓢(ℝ, ℂ)) (x₀ : ℝ) :
    ∃ C : ℝ, ∀ x, |x - x₀| ≤ 1 → ∀ y, ‖f (x - y)‖ ≤ C * (1 + y ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := exists_norm_sub_le_of_isCompact (f := fun _ : Unit => f) continuous_const
    isCompact_univ x₀
  exact ⟨C, hC () trivial⟩

/-- A continuous family of Schwartz functions is continuous in the parameter and the point. -/
theorem continuous_uncurry_schwartz {α : Type*} [TopologicalSpace α] {f : α → 𝓢(ℝ, ℂ)}
    (hf : Continuous f) : Continuous fun q : α × ℝ => f q.1 q.2 := by
  have h := (toBoundedContinuousFunctionCLM ℝ ℝ ℂ).continuous.comp hf
  exact (h.comp continuous_fst).eval continuous_snd

variable {a b : ℝ → ℂ}

/-- Multiplication by a number that is not zero preserves the null sets. -/
theorem quasiMeasurePreserving_const_mul {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ => c * x) volume volume :=
  ⟨(measurable_const_mul c).aemeasurable, by
    rw [Real.map_volume_mul_left hc]
    exact Measure.smul_absolutelyContinuous⟩

/-- `(x, u) ↦ a(u) b(2x - u)` is integrable on the plane. -/
theorem integrable_mul_two_mul_sub (ha : Integrable a) (hb : Integrable b) :
    Integrable (Function.uncurry fun x u : ℝ => a u * b (2 * x - u)) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun x u : ℝ => a u * b (2 * x - u))
      (volume.prod volume) := by
    refine ha.aestronglyMeasurable.comp_snd.mul
      (hb.aestronglyMeasurable.comp_quasiMeasurePreserving ?_)
    refine QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun u => ?_)
    exact (measurePreserving_sub_right volume u).quasiMeasurePreserving.comp
      (quasiMeasurePreserving_const_mul two_ne_zero)
  refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ fun u => ?_, ?_⟩
  · exact ((hb.comp_sub_right u).comp_mul_left' two_ne_zero).const_mul (a u)
  · have e : ∀ u, ∫ x, ‖a u * b (2 * x - u)‖ = ‖a u‖ * ((2 : ℝ)⁻¹ * ∫ v, ‖b v‖) := by
      intro u
      simp only [norm_mul]
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => ‖b (t - u)‖) 2,
        integral_sub_right_eq_self (fun t => ‖b t‖) u, abs_of_pos (by positivity), smul_eq_mul]
    simp only [Function.uncurry_apply_pair, e]
    exact ha.norm.mul_const _

/-- The inner integral after the substitution `u = x + y`. -/
theorem integral_mul_add_sub (a b : ℝ → ℂ) (x : ℝ) :
    ∫ y, a (x + y) * b (x - y) = ∫ u, a u * b (2 * x - u) := by
  rw [← integral_add_left_eq_self (fun u => a u * b (2 * x - u)) x]
  congr 1
  funext y
  congr 2
  ring

/-- `x ↦ ∫ a(x+y) b(x-y) dy` is integrable. -/
theorem integrable_integral_mul_add_sub (ha : Integrable a) (hb : Integrable b) :
    Integrable fun x => ∫ y, a (x + y) * b (x - y) := by
  simp only [integral_mul_add_sub]
  exact (integrable_mul_two_mul_sub ha hb).integral_prod_left

/-- **The substitution** `u = x + y`, `v = x - y`: `∫∫ a(x+y) b(x-y) dy dx = (∫a)(∫b)/2`. -/
theorem integral_integral_mul_add_sub (ha : Integrable a) (hb : Integrable b) :
    ∫ x, ∫ y, a (x + y) * b (x - y) = (∫ u, a u) * (∫ v, b v) / 2 := by
  have e : ∀ u, ∫ x, a u * b (2 * x - u) = a u * ((∫ v, b v) / 2) := by
    intro u
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => b (t - u)) 2,
      integral_sub_right_eq_self b u, abs_of_pos (by positivity), Complex.real_smul]
    push_cast
    ring
  simp only [integral_mul_add_sub]
  rw [integral_integral_swap (integrable_mul_two_mul_sub ha hb)]
  simp only [e]
  rw [integral_mul_const, mul_div_assoc]

end PhysicsMath.Mathematics
