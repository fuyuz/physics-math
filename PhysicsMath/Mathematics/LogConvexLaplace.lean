module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The Laplace transform is logarithmically convex

Hölder's inequality for two exponential weights: `b ↦ ∫ exp (g + b S)` is logarithmically
convex. Pure mathematics; no physical assumption is used.

## Main results
- `integral_exp_add_mul_le_rpow`
-/

@[expose] public section

open MeasureTheory Real

namespace PhysicsMath.Mathematics

/-- **Hölder's inequality for exponential weights**: for weights `a`, `c` with `a + c = 1`
`∫ e^{g + (a x + c y) S} ≤ (∫ e^{g + x S})^a (∫ e^{g + y S})^c`. -/
theorem integral_exp_add_mul_le_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g S : α → ℝ} {x y a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c = 1)
    (hx : Integrable (fun p => exp (g p + x * S p)) μ)
    (hy : Integrable (fun p => exp (g p + y * S p)) μ) :
    ∫ p, exp (g p + (a * x + c * y) * S p) ∂μ
      ≤ (∫ p, exp (g p + x * S p) ∂μ) ^ a * (∫ p, exp (g p + y * S p) ∂μ) ^ c := by
  have hpq : (a⁻¹).HolderConjugate c⁻¹ := Real.holderConjugate_iff.2
    ⟨one_lt_inv₀ ha |>.2 (by linarith), by rw [inv_inv, inv_inv, hac]⟩
  have hpow : ∀ {t : ℝ}, t ≠ 0 → ∀ z : ℝ, exp (z * t) ^ t⁻¹ = exp z := fun ht z => by
    rw [← exp_mul, mul_inv_cancel_right₀ ht]
  have hmem : ∀ {t z : ℝ}, 0 < t → Integrable (fun p => exp (g p + z * S p)) μ →
      MemLp (fun p => exp ((g p + z * S p) * t)) (ENNReal.ofReal t⁻¹) μ := by
    intro t z ht hz
    have hm : AEStronglyMeasurable (fun p => exp ((g p + z * S p) * t)) μ := by
      have e : (fun p => exp ((g p + z * S p) * t)) = fun p => exp (g p + z * S p) ^ t :=
        funext fun p => exp_mul _ _
      rw [e]
      exact (continuous_rpow_const ht.le).comp_aestronglyMeasurable hz.aestronglyMeasurable
    refine (integrable_norm_rpow_iff hm (by simpa using ht) ENNReal.ofReal_ne_top).1 ?_
    simpa only [ENNReal.toReal_ofReal (inv_pos.2 ht).le, Real.norm_of_nonneg (exp_pos _).le,
      hpow ht.ne'] using hz
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (.of_forall fun _ => (exp_pos _).le)
    (.of_forall fun _ => (exp_pos _).le) (hmem ha hx) (hmem hc hy)
  simp only [hpow ha.ne', hpow hc.ne', one_div, inv_inv] at h
  refine le_of_eq_of_le (integral_congr_ae (.of_forall fun p => ?_)) h
  dsimp only
  rw [← exp_add]
  congr 1
  linear_combination (-g p) * hac

end PhysicsMath.Mathematics
