module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Integration

/-!
# The mean square of the integral of a process

For a jointly measurable process `X` whose second moments are bounded,
`E (∫ X_s ds)² = ∫∫ E (X_s X_r) ds dr`. Pure mathematics; no physical assumption is used.

## Main results
- `integral_sq_integral_eq_integral_prod`
- `integral_integral_mul_eq_zero_of_indepFun`: no correlation with independent noise of mean zero
-/

@[expose] public section

open MeasureTheory Function

namespace PhysicsMath.Mathematics

/-- **The mean square of the integral** of a process with bounded second moments is the double
integral of its correlation, which converges. -/
theorem integral_sq_integral_eq_integral_prod {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {μ : Measure α} [IsFiniteMeasure μ] {P : Measure Ω} [SFinite P]
    {X : α → Ω → ℝ} (hm : Measurable (uncurry X)) (h2 : ∀ᵐ s ∂μ, MemLp (X s) 2 P) {C : ℝ}
    (hC : ∀ᵐ s ∂μ, ∫ ω, X s ω ^ 2 ∂P ≤ C) :
    Integrable (fun z : α × α => ∫ ω, X z.1 ω * X z.2 ω ∂P) (μ.prod μ) ∧
      ∫ ω, (∫ s, X s ω ∂μ) ^ 2 ∂P = ∫ z, ∫ ω, X z.1 ω * X z.2 ω ∂P ∂μ.prod μ := by
  set G : Ω → α × α → ℝ := fun ω z => X z.1 ω * X z.2 ω with hG
  have hGm : Measurable (uncurry G) := by
    have h1 : Measurable fun p : Ω × (α × α) => X p.2.1 p.1 :=
      hm.comp (measurable_snd.fst.prodMk measurable_fst)
    have h2 : Measurable fun p : Ω × (α × α) => X p.2.2 p.1 :=
      hm.comp (measurable_snd.snd.prodMk measurable_fst)
    exact h1.mul h2
  have h12 : ∀ᵐ z ∂μ.prod μ, (MemLp (X z.1) 2 P ∧ ∫ ω, X z.1 ω ^ 2 ∂P ≤ C)
      ∧ MemLp (X z.2) 2 P ∧ ∫ ω, X z.2 ω ^ 2 ∂P ≤ C := by
    have h := h2.and hC
    exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  have hi : Integrable (uncurry G) (P.prod (μ.prod μ)) := by
    rw [integrable_prod_iff' hGm.aestronglyMeasurable]
    refine ⟨h12.mono fun z hz => hz.1.1.integrable_mul hz.2.1, ?_⟩
    refine Integrable.of_bound
      (hGm.stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable C ?_
    filter_upwards [h12] with z hz
    have hi : Integrable (fun ω => (X z.1 ω ^ 2 + X z.2 ω ^ 2) / 2) P :=
      (hz.1.1.integrable_sq.add hz.2.1.integrable_sq).div_const 2
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi
      (ae_of_all _ fun ω => ?_)).trans ?_
    · have := two_mul_le_add_sq |X z.1 ω| |X z.2 ω|
      simp only [sq_abs] at this
      simp only [uncurry, hG, norm_mul, Real.norm_eq_abs]
      linarith
    · rw [integral_div, integral_add hz.1.1.integrable_sq hz.2.1.integrable_sq]
      linarith [hz.1.2, hz.2.2]
  refine ⟨hi.integral_prod_right, ?_⟩
  have hsq : ∀ ω, (∫ s, X s ω ∂μ) ^ 2 = ∫ z, G ω z ∂μ.prod μ := fun ω => by
    rw [hG, integral_prod_mul (fun s => X s ω) (fun s => X s ω), pow_two]
  simp only [hsq]
  exact integral_integral_swap hi

/-- The integral of a bounded process is uncorrelated with a variable of mean zero that is
independent of the process at every time. -/
theorem integral_integral_mul_eq_zero_of_indepFun {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {μ : Measure α} [IsFiniteMeasure μ] {P : Measure Ω} [SFinite P]
    {X : α → Ω → ℝ} (hm : Measurable (uncurry X)) {C : ℝ} (hC : ∀ s ω, ‖X s ω‖ ≤ C) {Y : Ω → ℝ}
    (hY : Integrable Y P) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hind : ∀ s, ProbabilityTheory.IndepFun (X s) Y P) :
    ∫ ω, (∫ s, X s ω ∂μ) * Y ω ∂P = 0 := by
  have hi : Integrable (uncurry fun ω s => X s ω * Y ω) (P.prod μ) :=
    (hY.comp_fst μ).bdd_mul (f := fun p : Ω × α => X p.2 p.1) (c := C)
      (hm.comp measurable_swap).aestronglyMeasurable (ae_of_all _ fun p => hC p.2 p.1)
  have h0 : ∀ s, ∫ ω, X s ω * Y ω ∂P = 0 := fun s => by
    have hms : Measurable (X s) := hm.comp measurable_prodMk_left
    rw [(hind s).integral_fun_mul_eq_mul_integral hms.aestronglyMeasurable
      hY.aestronglyMeasurable, hY0, mul_zero]
  simp only [← integral_mul_const]
  rw [integral_integral_swap hi]
  simp only [h0, integral_zero]

end PhysicsMath.Mathematics
