module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.ComplexMGF

/-!
# A function with an exponential weight and vanishing moments is zero

If `e^{ε|x|} h(x)` is integrable on the line for some `ε > 0` and all moments `∫ xⁿ h` vanish, then
`h = 0` almost everywhere: the two sided Laplace transforms of the positive and of the negative part
of `h` are analytic in the strip `|Re z| < ε` and have the same derivatives at `0`, hence the two
parts have the same characteristic function. Pure mathematics; no physical assumption is used.

## Main results
- `ae_eq_zero_of_integral_pow_mul_eq_zero`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Completeness of the moments**: a function with an exponentially small weight all of whose
moments vanish is zero almost everywhere. -/
theorem ae_eq_zero_of_integral_pow_mul_eq_zero {h : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hint : Integrable fun x => Real.exp (ε * |x|) * h x)
    (hm : ∀ n : ℕ, ∫ x, x ^ n * h x = 0) : h =ᵐ[volume] 0 := by
  have hmeas : AEStronglyMeasurable h volume := by
    have h1 := (by fun_prop : Continuous fun x : ℝ => Real.exp (-(ε * |x|)))
      |>.aestronglyMeasurable.mul hint.aestronglyMeasurable
    refine h1.congr (Eventually.of_forall fun x => ?_)
    rw [Pi.mul_apply, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  set a : ℝ → ℝ := fun x => max (h x) 0 with ha
  set b : ℝ → ℝ := fun x => max (-h x) 0 with hb
  have hab : ∀ x, a x - b x = h x := fun x => max_zero_sub_max_neg_zero_eq_self (h x)
  have hma : AEMeasurable a volume := hmeas.aemeasurable.max aemeasurable_const
  have hmb : AEMeasurable b volume := hmeas.aemeasurable.neg.max aemeasurable_const
  -- Functions bounded by `|h|` have the same integrability.
  have key : ∀ g : ℝ → ℝ, AEMeasurable g volume → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ |h x|) →
      (∀ t : ℝ, |t| < ε → Integrable fun x => g x * Real.exp (t * x)) ∧ Integrable g := by
    intro g hg hg0 hgh
    have h1 : ∀ t : ℝ, |t| ≤ ε → Integrable fun x => g x * Real.exp (t * x) := by
      intro t ht
      refine hint.norm.mono' (hg.mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hg0 x) (Real.exp_pos _).le), norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_comm (Real.exp _)]
      refine mul_le_mul (hgh x) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
      calc t * x ≤ |t * x| := le_abs_self _
        _ = |t| * |x| := abs_mul _ _
        _ ≤ ε * |x| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    refine ⟨fun t ht => h1 t ht.le, ?_⟩
    simpa using h1 0 (by simpa using hε.le)
  have hale : ∀ x, a x ≤ |h x| := fun x => max_le (le_abs_self _) (abs_nonneg _)
  have hble : ∀ x, b x ≤ |h x| := fun x => max_le (neg_le_abs _) (abs_nonneg _)
  have ha0 : ∀ x, 0 ≤ a x := fun x => le_max_right _ _
  have hb0 : ∀ x, 0 ≤ b x := fun x => le_max_right _ _
  obtain ⟨hae, hai⟩ := key a hma ha0 hale
  obtain ⟨hbe, hbi⟩ := key b hmb hb0 hble
  set μ := volume.withDensity fun x => ENNReal.ofReal (a x) with hμ
  set ν := volume.withDensity fun x => ENNReal.ofReal (b x) with hν
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hai.2
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hbi.2
  -- Integrals against `μ` and `ν`.
  have hsmul : ∀ g : ℝ → ℝ, AEMeasurable g volume → (∀ x, 0 ≤ g x) → ∀ f : ℝ → ℂ,
      ∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (g x)) = ∫ x, g x • f x := by
    intro g hg hg0 f
    rw [integral_withDensity_eq_integral_toReal_smul₀ hg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hg0 _)]
  have hmem : ∀ g : ℝ → ℝ, AEMeasurable g volume → (∀ x, 0 ≤ g x) →
      (∀ t : ℝ, |t| < ε → Integrable fun x => g x * Real.exp (t * x)) →
      Ioo (-ε) ε ⊆ interior (integrableExpSet id
        (volume.withDensity fun x => ENNReal.ofReal (g x))) := by
    intro g hg hg0 hge
    refine interior_maximal (fun t ht => ?_) isOpen_Ioo
    rw [integrableExpSet, mem_ofPred_eq, integrable_withDensity_iff_integrable_smul₀'
      hg.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul, id_eq] using hge t (abs_lt.2 ht)
  have hμS := hmem a hma ha0 hae
  have hνS := hmem b hmb hb0 hbe
  set S : Set ℂ := re ⁻¹' Ioo (-ε) ε with hS
  set D : ℂ → ℂ := fun z => complexMGF id μ z - complexMGF id ν z with hD
  have hDan : AnalyticOnNhd ℂ D S := fun z hz =>
    (analyticAt_complexMGF (hμS hz)).sub (analyticAt_complexMGF (hνS hz))
  have h0S : (0 : ℂ) ∈ S := by
    simp [hS, hε]
  have hderiv : ∀ n : ℕ, iteratedDeriv n D 0 = 0 := by
    intro n
    have h0μ : (0 : ℂ).re ∈ interior (integrableExpSet id μ) := hμS h0S
    have h0ν : (0 : ℂ).re ∈ interior (integrableExpSet id ν) := hνS h0S
    rw [hD, iteratedDeriv_fun_sub (analyticAt_complexMGF h0μ).contDiffAt
      (analyticAt_complexMGF h0ν).contDiffAt, iteratedDeriv_complexMGF h0μ,
      iteratedDeriv_complexMGF h0ν]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one]
    rw [hμ, hν, hsmul a hma ha0, hsmul b hmb hb0]
    have hpow : ∀ g : ℝ → ℝ, AEMeasurable g volume → (∀ x, 0 ≤ g x) →
        (∀ t : ℝ, |t| < ε → Integrable fun x => g x * Real.exp (t * x)) →
        Integrable fun x => x ^ n * g x := by
      intro g hg hg0 hge
      have h2 := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (X := id) (μ := volume.withDensity fun x => ENNReal.ofReal (g x))
        (v := 0) (hmem g hg hg0 hge (by simp [hε])) n
      rw [integrable_withDensity_iff_integrable_smul₀' hg.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h2
      simpa only [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul, id_eq, zero_mul, Real.exp_zero,
        mul_one, mul_comm (g _)] using h2
    have hcast : ∀ g : ℝ → ℝ, (fun x => g x • ((x : ℂ) ^ n)) = fun x => ((x ^ n * g x : ℝ) : ℂ) :=
      fun g => by
        funext x
        rw [Complex.real_smul, ofReal_mul, ofReal_pow, mul_comm]
    rw [hcast, hcast, integral_complex_ofReal, integral_complex_ofReal, ← ofReal_sub,
      ← integral_sub (hpow a hma ha0 hae) (hpow b hmb hb0 hbe), ofReal_eq_zero, ← hm n]
    simp only [← mul_sub, hab]
  have hev : D =ᶠ[𝓝 0] 0 := by
    have htop : analyticOrderAt D 0 = ⊤ := by
      refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hDan 0 h0S)).2
        fun i _ => hderiv i
    exact analyticOrderAt_eq_top.1 htop
  have hzero : EqOn D 0 S :=
    hDan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      ((convex_Ioo _ _).linear_preimage reLm).isPreconnected h0S hev
  have hμν : μ = ν := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have ht : (t : ℂ) * I ∈ S := by
      simp [hS, hε]
    have h1 := sub_eq_zero.1 (hzero ht)
    rwa [complexMGF_id_mul_I, complexMGF_id_mul_I] at h1
  have hfin : ∫⁻ x, ENNReal.ofReal (a x) ≠ ⊤ := by
    have h1 : μ univ ≠ ⊤ := measure_ne_top _ _
    rwa [hμ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  have h2 := (withDensity_eq_iff hma.ennreal_ofReal hmb.ennreal_ofReal hfin).1 hμν
  filter_upwards [h2] with x hx
  have h3 : a x = b x := (ENNReal.ofReal_eq_ofReal_iff (ha0 x) (hb0 x)).1 hx
  rw [Pi.zero_apply, ← hab x, h3, sub_self]

end PhysicsMath.Mathematics
