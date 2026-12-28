module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Laplace's principle

For a continuous function `F` on the line that attains its minimum at `y₀`,
`-ε log ∫ exp (-F(y)/ε) dy → F(y₀)` as `ε → 0`, if the integral is finite for one `ε`.
Pure analysis; no physical assumption is used.

## Main results
- `tendsto_neg_mul_log_integral_exp`

## References
- A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, §4.3 (Varadhan's lemma)
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Laplace's principle**: as `ε → 0`, `-ε log ∫ exp (-F/ε)` tends to the minimum of `F`. -/
theorem tendsto_neg_mul_log_integral_exp {F : ℝ → ℝ} (hF : Continuous F) {y₀ : ℝ}
    (hmin : ∀ y, F y₀ ≤ F y) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hint : Integrable fun y => exp (-F y / ε₀)) :
    Tendsto (fun ε => -ε * log (∫ y, exp (-F y / ε))) (𝓝[>] 0) (𝓝 (F y₀)) := by
  set m := F y₀
  set I : ℝ → ℝ := fun ε => ∫ y, exp (-(F y - m) / ε) with hI
  have hfac : ∀ ε y, exp (-F y / ε) = exp (-m / ε) * exp (-(F y - m) / ε) := fun ε y => by
    rw [← exp_add]; ring_nf
  have hint₀ : Integrable fun y => exp (-(F y - m) / ε₀) := by
    refine (hint.const_mul (exp (m / ε₀))).congr (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [← exp_add]; ring_nf
  have hle : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ y, exp (-(F y - m) / ε) ≤ exp (-(F y - m) / ε₀) := by
    intro ε hε h y
    rw [exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sub_nonneg.2 (hmin y)) hε h
  have hIint : ∀ ε, 0 < ε → ε ≤ ε₀ → Integrable fun y => exp (-(F y - m) / ε) := by
    intro ε hε h
    refine Integrable.mono' hint₀ (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact hle ε hε h y
  -- The integral is bounded from below by the contribution of a neighbourhood of `y₀`.
  have hlow : ∀ δ, 0 < δ → ∃ r > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → 2 * r * exp (-δ / ε) ≤ I ε := by
    intro δ hδ
    have h : ∀ᶠ y in 𝓝 y₀, F y < m + δ :=
      hF.continuousAt.eventually_lt_const (lt_add_of_pos_right _ hδ)
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
    refine ⟨r, hr, fun ε hε hε' => ?_⟩
    have h1 : ∫ _ in Metric.closedBall y₀ r, exp (-δ / ε)
        ≤ ∫ y in Metric.closedBall y₀ r, exp (-(F y - m) / ε) := by
      refine setIntegral_mono_on (integrableOn_const (by simp [ENNReal.mul_eq_top]))
        (hIint ε hε hε').integrableOn measurableSet_closedBall fun y hy => ?_
      rw [exp_le_exp]
      refine div_le_div_of_nonneg_right (neg_le_neg ?_) hε.le
      have := hsub hy
      linarith
    rw [setIntegral_const, Real.volume_real_closedBall hr.le, smul_eq_mul] at h1
    exact h1.trans (setIntegral_le_integral (hIint ε hε hε')
      (ae_of_all _ fun y => (exp_pos _).le))
  have hIpos : ∀ ε, 0 < ε → ε ≤ ε₀ → 0 < I ε := by
    intro ε hε h
    obtain ⟨r, hr, hb⟩ := hlow 1 one_pos
    exact lt_of_lt_of_le (by positivity) (hb ε hε h)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ ε₀ :=
    (eventually_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (Iic_mem_nhds hε₀))
  have hlin : ∀ c : ℝ, Tendsto (fun ε : ℝ => ε * c) (𝓝[>] 0) (𝓝 0) := fun c => by
    simpa using ((continuous_mul_const c).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun ε => ε * log (I ε)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨r, hr, hb⟩ := hlow (η / 2) (half_pos hη)
    filter_upwards [hsmall, Metric.tendsto_nhds.1 (hlin (log (I ε₀))) _ (half_pos hη),
      Metric.tendsto_nhds.1 (hlin (log (2 * r))) _ (half_pos hη)] with ε hε h1 h2
    rw [Real.dist_0_eq_abs, abs_lt] at h1 h2 ⊢
    have hup : log (I ε) ≤ log (I ε₀) :=
      log_le_log (hIpos ε hε.1 hε.2)
        (integral_mono (hIint ε hε.1 hε.2) hint₀ (hle ε hε.1 hε.2))
    have hdown : log (2 * r) + -(η / 2) / ε ≤ log (I ε) := by
      have h := log_le_log (by positivity) (hb ε hε.1 hε.2)
      rwa [log_mul (by positivity) (exp_ne_zero _), log_exp] at h
    have h3 := mul_le_mul_of_nonneg_left hup hε.1.le
    have h4 := mul_le_mul_of_nonneg_left hdown hε.1.le
    rw [mul_add, mul_div_cancel₀ _ hε.1.ne'] at h4
    constructor <;> linarith
  have h := (tendsto_const_nhds (x := m)).sub hlog
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hsmall] with ε hε
  have hfull : ∫ y, exp (-F y / ε) = exp (-m / ε) * I ε := by
    simp only [hfac ε, integral_const_mul, hI]
  rw [hfull, log_mul (exp_ne_zero _) (hIpos ε hε.1 hε.2).ne', log_exp]
  have := hε.1.ne'
  field_simp
  ring

end PhysicsMath.Mathematics
