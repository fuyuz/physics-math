module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The fundamental lemma of the calculus of variations in one variable

Pure analysis; no physical assumption is used.

## Main results
- `eqOn_zero_of_integral_variation_mul_eq_zero`, `eq_zero_of_integral_variation_mul_eq_zero`: a
  continuous function whose integrals against all smooth variations vanish is zero
- `hasDerivAt_of_integral_eq_zero`: the form with `∫ (φ g + φ' p) = 0`, which gives `p' = g`

## References
- I. M. Gelfand, S. V. Fomin, *Calculus of Variations*, §1.3
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace PhysicsMath.Mathematics

/-- **Fundamental lemma of the calculus of variations** on an open set `s`: a function `g` that is
continuous on `s` is zero on `s` if `∫ φ g = 0` on every interval `[a, b]` in `s` for every smooth
`φ` vanishing at `a` and `b`. -/
theorem eqOn_zero_of_integral_variation_mul_eq_zero {g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hg : ContinuousOn g s)
    (h : ∀ a b : ℝ, a < b → Icc a b ⊆ s → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → φ a = 0 → φ b = 0 →
      ∫ t in a..b, φ t * g t = 0) : EqOn g 0 s := by
  intro t ht
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds ht)
  rw [Real.closedBall_eq_Icc] at hsub
  have hab : t - δ < t + δ := by linarith
  have hg' : ContinuousOn g (Ioo (t - δ) (t + δ)) := hg.mono (Ioo_subset_Icc_self.trans hsub)
  have hae : ∀ᵐ r ∂volume, r ∈ Ioo (t - δ) (t + δ) → g r = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg'.locallyIntegrableOn measurableSet_Ioo) fun φ hφ _ hsupp => ?_
    have hzero : ∀ r ∉ Ioo (t - δ) (t + δ), φ r = 0 := fun r hr =>
      image_eq_zero_of_notMem_tsupport fun hmem => hr (hsupp hmem)
    have hint := h _ _ hab hsub φ hφ (hzero _ (by simp)) (hzero _ (by simp))
    rw [intervalIntegral.integral_of_le hab.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
      at hint
    · simpa only [smul_eq_mul] using hint
    · intro r hr
      rw [hzero r fun hr' => hr (Ioo_subset_Ioc_self hr'), zero_mul]
  have heq : EqOn g 0 (Ioo (t - δ) (t + δ)) :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).2 hae) isOpen_Ioo
      hg' continuousOn_const
  exact heq ⟨by linarith, by linarith⟩

/-- **Fundamental lemma of the calculus of variations**: a continuous function `g` is zero if
`∫ φ g = 0` on every interval `[a, b]` for every smooth `φ` vanishing at `a` and `b`. -/
theorem eq_zero_of_integral_variation_mul_eq_zero {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ a b : ℝ, a < b → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → φ a = 0 → φ b = 0 →
      ∫ t in a..b, φ t * g t = 0) (t : ℝ) : g t = 0 :=
  eqOn_zero_of_integral_variation_mul_eq_zero isOpen_univ hg.continuousOn
    (fun a b hab _ => h a b hab) (mem_univ t)

/-- A function `p` that is `C¹` on the open set `s` has the derivative `g` there if
`∫ (φ g + φ' p) = 0` for all smooth `φ` vanishing at the end points. -/
theorem hasDerivAt_of_integral_eq_zero {p g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hp : ContDiffOn ℝ 1 p s) (hg : ContinuousOn g s)
    (h : ∀ a b : ℝ, a < b → Icc a b ⊆ s → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → φ a = 0 → φ b = 0 →
      ∫ t in a..b, (φ t * g t + deriv φ t * p t) = 0) :
    ∀ t ∈ s, HasDerivAt p (g t) t := by
  have hpd : ∀ r ∈ s, HasDerivAt p (deriv p r) r := fun r hr =>
    ((hp.contDiffAt (hs.mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt
  have hp' : ContinuousOn (deriv p) s := hp.continuousOn_deriv_of_isOpen hs le_rfl
  have key : EqOn (fun r => g r - deriv p r) 0 s := by
    refine eqOn_zero_of_integral_variation_mul_eq_zero hs (hg.sub hp')
      fun a b hab hsub φ hφ ha hb => ?_
    have hu : uIcc a b ⊆ s := by rwa [uIcc_of_le hab.le]
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hφc : Continuous φ := hφ1.continuous
    have hφ' : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
    have hφd : ∀ r, HasDerivAt φ (deriv φ r) r := fun r =>
      ((hφ1.differentiable one_ne_zero) r).hasDerivAt
    have h2 : ∫ r in a..b, deriv φ r * p r = -∫ r in a..b, φ r * deriv p r := by
      have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
        (fun r hr => hpd r (hu hr)) (fun r _ => hφd r) (hp'.mono hu).intervalIntegrable
        (hφ'.intervalIntegrable _ _)
      simpa only [ha, hb, mul_zero, zero_mul, sub_zero, zero_sub, mul_comm] using this
    have hA : IntervalIntegrable (fun r => φ r * g r) volume a b :=
      (hφc.continuousOn.mul (hg.mono hu)).intervalIntegrable
    have hB : IntervalIntegrable (fun r => deriv φ r * p r) volume a b :=
      (hφ'.continuousOn.mul (hp.continuousOn.mono hu)).intervalIntegrable
    have hC : IntervalIntegrable (fun r => φ r * deriv p r) volume a b :=
      (hφc.continuousOn.mul (hp'.mono hu)).intervalIntegrable
    have h1 := h a b hab hsub φ hφ ha hb
    rw [intervalIntegral.integral_add hA hB, h2, ← sub_eq_add_neg] at h1
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub hA hC]
    exact h1
  intro t ht
  rw [show g t = deriv p t from sub_eq_zero.1 (key ht)]
  exact hpd t ht

end PhysicsMath.Mathematics
