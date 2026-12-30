module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.ComplexRadialIntegrals
public import PhysicsMath.Mathematics.RegulatedRadialIntegrals

/-!
# Differences of powers of `|x|² + Δ - iε` for `Δ` of either sign

For `ε > 0` the number `|x|² + Δ - iε` stays away from zero like `1 + |x|²`, also for negative
`Δ`. So the difference of the powers `e` of two such numbers decays by one more power than each of
them, and for `e = -3/2` its integral over `ℝ³` is a difference of logarithms. Pure mathematics;
no physical assumption is used.

## Main results
- `exists_norm_shifted_cpow_le`, `exists_norm_shifted_cpow_sub_le`: bounds that are uniform for
  bounded `Δ`
- `integral_shifted_cpow_sub_neg_three_halves`:
  **`∫_ℝ³ [(|x|² + a - iε)^(-3/2) - (|x|² + b - iε)^(-3/2)]
    = 2π [log (b - iε) - log (a - iε)]`**
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Complex Set
open scoped Real

/-- `(r² + Δ - iε)^e` decays like `(1 + r²)^e`, uniformly for `|Δ| ≤ B`. -/
theorem exists_norm_shifted_cpow_le (B : ℝ) {ε e : ℝ} (hε : 0 < ε) (he : e ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δ : ℝ, |Δ| ≤ B → ∀ r : ℝ,
      ‖(((r ^ 2 + Δ : ℝ) : ℂ) - ε * I) ^ (e : ℂ)‖ ≤ C * (1 + r ^ 2) ^ e := by
  obtain ⟨κ, hκ, h⟩ := exists_mul_one_add_sq_le_norm_shifted B hε
  refine ⟨κ ^ e, Real.rpow_nonneg hκ.le e, fun Δ hΔ r => ?_⟩
  rw [norm_cpow_real, ← Real.mul_rpow hκ.le (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (h Δ (abs_le.1 hΔ).1 r) he

private theorem hasDerivAt_shifted_cpow (T : ℝ) {ε : ℝ} (hε : 0 < ε) (e : ℂ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => (((T + u : ℝ) : ℂ) - ε * I) ^ e)
      (e * (((T + u : ℝ) : ℂ) - ε * I) ^ (e - 1)) u := by
  have h1 : HasDerivAt (fun u : ℝ => ((T + u : ℝ) : ℂ) - ε * I) 1 u :=
    (((hasDerivAt_id u).const_add T).ofReal_comp).sub_const _
  have h2 := (hasDerivAt_id (((T + u : ℝ) : ℂ) - ε * I)).cpow_const (c := e)
    (ofReal_sub_mul_I_mem_slitPlane _ hε)
  refine (HasDerivAt.comp u h2 h1).congr_deriv ?_
  simp only [id, mul_one]

/-- The difference of the powers `e` decays like `(1 + r²)^(e - 1)`, uniformly for bounded
`Δ`. -/
theorem exists_norm_shifted_cpow_sub_le (B : ℝ) {ε e : ℝ} (hε : 0 < ε) (he : e ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, |a| ≤ B → |b| ≤ B → ∀ r : ℝ,
      ‖(((r ^ 2 + a : ℝ) : ℂ) - ε * I) ^ (e : ℂ) - (((r ^ 2 + b : ℝ) : ℂ) - ε * I) ^ (e : ℂ)‖
        ≤ C * (1 + r ^ 2) ^ (e - 1) * |a - b| := by
  obtain ⟨C, hC, h⟩ := exists_norm_shifted_cpow_le B (e := e - 1) hε (by linarith)
  refine ⟨|e| * C, mul_nonneg (abs_nonneg e) hC, fun a b ha hb r => ?_⟩
  have key := (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => (((r ^ 2 + u : ℝ) : ℂ) - ε * I) ^ (e : ℂ))
    (C := |e| * C * (1 + r ^ 2) ^ (e - 1))
    (fun u _ => (hasDerivAt_shifted_cpow (r ^ 2) hε e u).hasDerivWithinAt)
    (fun u hu => by
      rw [norm_mul, norm_real, Real.norm_eq_abs, mul_assoc, ← ofReal_one, ← ofReal_sub]
      exact mul_le_mul_of_nonneg_left (h u (abs_le.2 hu) r) (abs_nonneg e))
    (abs_le.1 hb) (abs_le.1 ha)
  rwa [Real.norm_eq_abs] at key

/-- **The integral of the difference of the powers `-3/2`** over `ℝ³`, for all real `a`, `b`. -/
theorem integral_shifted_cpow_sub_neg_three_halves (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        ((((‖x‖ ^ 2 + a : ℝ) : ℂ) - ε * I) ^ (-(3 / 2) : ℂ)
          - (((‖x‖ ^ 2 + b : ℝ) : ℂ) - ε * I) ^ (-(3 / 2) : ℂ))
      = 2 * π * (Complex.log ((b : ℂ) - ε * I) - Complex.log ((a : ℂ) - ε * I)) := by
  set s : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun u x =>
    ((‖x‖ ^ 2 + u : ℝ) : ℂ) - ε * I with hs
  have hslit : ∀ u x, s u x ∈ slitPlane := fun u x => ofReal_sub_mul_I_mem_slitPlane _ hε
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin 3) × ℝ =>
      s w.2 w.1 ^ (-(5 / 2) : ℂ) :=
    Continuous.cpow (by simp only [hs]; fun_prop) continuous_const fun w => hslit _ _
  obtain ⟨C, hC, h⟩ := exists_norm_shifted_cpow_le (|a| + |b|) (e := -(5 / 2)) hε (by norm_num)
  have h52 : ((-(5 / 2) : ℝ) : ℂ) = -(5 / 2) := by push_cast; ring
  have hmem : ∀ u ∈ uIoc a b, |u| ≤ |a| + |b| := by
    intro u hu
    have h1 := neg_abs_le a
    have h2 := neg_abs_le b
    have h3 := le_abs_self a
    have h4 := le_abs_self b
    have h5 := abs_nonneg a
    have h6 := abs_nonneg b
    rcases mem_uIoc.1 hu with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin 3) × ℝ => s w.2 w.1 ^ (-(5 / 2) : ℂ))
      (volume.prod (volume.restrict (uIoc a b))) := by
    have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
      isFiniteMeasure_restrict.2 (by rw [uIoc]; exact measure_Ioc_lt_top.ne)
    have hb : Integrable (fun w : EuclideanSpace ℝ (Fin 3) × ℝ =>
        C * (1 + ‖w.1‖ ^ 2) ^ (-(5 : ℝ) / 2) * 1)
        (volume.prod (volume.restrict (uIoc a b))) :=
      ((integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 3)) (μ := volume)
        (r := 5) (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul C).mul_prod
        (integrable_const 1)
    refine hb.mono' hcont.aestronglyMeasurable ?_
    have hae : ∀ᵐ w : EuclideanSpace ℝ (Fin 3) × ℝ
        ∂volume.prod (volume.restrict (uIoc a b)), w.2 ∈ uIoc a b :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_uIoc)
    filter_upwards [hae] with w hw
    have := h w.2 (hmem _ hw) ‖w.1‖
    rw [h52] at this
    rwa [mul_one, neg_div]
  -- the difference as an integral over `u`
  have diff : ∀ x, s a x ^ (-(3 / 2) : ℂ) - s b x ^ (-(3 / 2) : ℂ)
      = 3 / 2 * ∫ u in a..b, s u x ^ (-(5 / 2) : ℂ) := by
    intro x
    have hd : ∀ u : ℝ, HasDerivAt (fun u => -(s u x ^ (-(3 / 2) : ℂ)))
        (3 / 2 * s u x ^ (-(5 / 2) : ℂ)) u := by
      intro u
      have e : (-(3 / 2) - 1 : ℂ) = -(5 / 2) := by norm_num
      refine (hasDerivAt_shifted_cpow (‖x‖ ^ 2) hε (-(3 / 2)) u).neg.congr_deriv ?_
      rw [e]
      ring
    have hc : Continuous fun u => 3 / 2 * s u x ^ (-(5 / 2) : ℂ) :=
      continuous_const.mul (Continuous.cpow (by simp only [hs]; fun_prop) continuous_const
        fun u => hslit u x)
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        (hc.intervalIntegrable _ _)]
    ring
  have hlog : ∫ u in a..b, ((u : ℂ) - ε * I)⁻¹
      = Complex.log ((b : ℂ) - ε * I) - Complex.log ((a : ℂ) - ε * I) := by
    have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => Complex.log ((u : ℂ) - ε * I))
        (((u : ℂ) - ε * I)⁻¹) u := by
      intro u
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) - ε * I) 1 u :=
        ((hasDerivAt_id u).ofReal_comp).sub_const _
      refine (HasDerivAt.comp u (Complex.hasDerivAt_log
        (ofReal_sub_mul_I_mem_slitPlane u hε)) h1).congr_deriv ?_
      rw [mul_one]
    have hc : Continuous fun u : ℝ => ((u : ℂ) - ε * I)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun u =>
        slitPlane_ne_zero (ofReal_sub_mul_I_mem_slitPlane u hε)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (hc.intervalIntegrable _ _)]
  have swap : ∀ G : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ,
      Integrable (Function.uncurry G) ((volume.restrict (uIoc a b)).prod volume) →
      ∫ x, ∫ u in a..b, G u x = ∫ u in a..b, ∫ x, G u x :=
    fun G hG => (intervalIntegral_integral_swap hG).symm
  have hswap := swap (fun u x => s u x ^ (-(5 / 2) : ℂ)) hint.swap
  have inner : ∀ u : ℝ, ∫ x : EuclideanSpace ℝ (Fin 3), s u x ^ (-(5 / 2) : ℂ)
      = 4 * π / 3 * ((u : ℂ) - ε * I)⁻¹ :=
    fun u => integral_cpow_neg_five_halves_sub_mul_I u hε
  simp only [hs] at diff hswap inner
  rw [integral_congr_ae (ae_of_all _ diff), integral_const_mul, hswap]
  simp only [inner]
  rw [intervalIntegral.integral_const_mul, hlog]
  ring

end PhysicsMath.Mathematics
