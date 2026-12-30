module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating one coordinate of a product measure first

For independent and identically distributed variables: the integral may be computed by first
averaging over one of them.

## Main results
- `lintegral_pi_update`
- `lintegral_pi_mul_le`
- a product of nonzero finite measures is nonzero (an instance)
- `map_update_prod_pi`, `integral_integral_pi_update`: the same for finite measures that may
  differ from coordinate to coordinate, and for Bochner integrals
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V] {X : Type*} [MeasurableSpace X]
  {ν : Measure X} [IsProbabilityMeasure ν]

/-- The integral over all coordinates is the integral of the average over the coordinate `x`. -/
theorem lintegral_pi_update (x : V) {h : (V → X) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, h ω ∂Measure.pi (fun _ : V => ν)
      = ∫⁻ ω, ∫⁻ v, h (Function.update ω x v) ∂ν ∂Measure.pi (fun _ : V => ν) := by
  set G : (V → X) → ℝ≥0∞ := fun ω => ∫⁻ v, h (Function.update ω x v) ∂ν with hG
  have hGm : Measurable G :=
    (hh.comp measurable_update').lintegral_prod_right'
  refine lintegral_eq_of_lmarginal_eq {x} hh hGm ?_
  funext ω
  rw [lmarginal_singleton, lmarginal_singleton]
  simp only [Function.update_idem, lintegral_const, measure_univ, mul_one]

/-- If `g` does not depend on the coordinate `x`, and the average of `f` over that coordinate is at
most `c` for all values of the other coordinates, then `∫ f g ≤ c ∫ g`. -/
theorem lintegral_pi_mul_le (x : V) {f g : (V → X) → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hgx : ∀ ω v, g (Function.update ω x v) = g ω) {c : ℝ≥0∞}
    (hc : ∀ ω, ∫⁻ v, f (Function.update ω x v) ∂ν ≤ c) :
    ∫⁻ ω, f ω * g ω ∂Measure.pi (fun _ : V => ν)
      ≤ c * ∫⁻ ω, g ω ∂Measure.pi (fun _ : V => ν) := by
  rw [lintegral_pi_update x (h := fun ω => f ω * g ω) (hf.mul hg), ← lintegral_const_mul c hg]
  refine lintegral_mono fun ω => ?_
  have hu : Measurable fun v => f (Function.update ω x v) :=
    hf.comp (measurable_update ω)
  simp only [hgx]
  rw [lintegral_mul_const _ hu]
  exact mul_le_mul_left (hc ω) _

/-! ### Finite measures and Bochner integrals -/

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)]

/-- A product of nonzero finite measures is nonzero. -/
instance {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (κ : ∀ i, Measure (Y i)) [∀ i, IsFiniteMeasure (κ i)] [∀ i, NeZero (κ i)] :
    NeZero (Measure.pi κ) :=
  ⟨fun h => by
    have h' : Measure.pi κ Set.univ = 0 := by rw [h]; rfl
    rw [Measure.pi_univ, Finset.prod_eq_zero_iff] at h'
    obtain ⟨i, -, hi⟩ := h'
    exact NeZero.ne (κ i) (Measure.measure_univ_eq_zero.1 hi)⟩

/-- Replacing one coordinate by an independent copy reproduces the product measure, up to the
mass of the measure of that coordinate. -/
theorem map_update_prod_pi (v : V) :
    ((Measure.pi μ).prod (μ v)).map (fun p => Function.update p.1 v p.2)
      = μ v Set.univ • Measure.pi μ := by
  have hm : Measurable fun p : (∀ u, X u) × X v => Function.update p.1 v p.2 :=
    measurable_update'
  have hbox : ∀ s : ∀ u, Set (X u), (∀ u, MeasurableSet (s u)) →
      ((Measure.pi μ).prod (μ v)).map (fun p => Function.update p.1 v p.2) (Set.univ.pi s)
        = (μ v Set.univ • Measure.pi μ) (Set.univ.pi s) := by
    intro s hs
    have hpre : (fun p : (∀ u, X u) × X v => Function.update p.1 v p.2) ⁻¹' Set.univ.pi s
        = (Set.univ.pi (Function.update s v Set.univ)) ×ˢ s v := by
      ext ⟨θ, x⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
      rw [Function.forall_update_iff θ fun u y => y ∈ s u,
        Function.forall_update_iff s fun u t => θ u ∈ t]
      simp only [Set.mem_univ, true_and, and_comm]
    have hrest : ∏ u ∈ {v}ᶜ, μ u (Function.update s v Set.univ u)
        = ∏ u ∈ {v}ᶜ, μ u (s u) :=
      Finset.prod_congr rfl fun u hu => by
        rw [Function.update_of_ne (by simpa using hu)]
    rw [Measure.map_apply hm (.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
      _root_.smul_apply, Measure.pi_pi, smul_eq_mul, Fintype.prod_eq_mul_prod_compl v,
      Fintype.prod_eq_mul_prod_compl v (fun u => μ u (s u)), Function.update_self, hrest]
    ring
  have : IsFiniteMeasure (μ v Set.univ • Measure.pi μ) :=
    (Measure.pi μ).smul_finite (measure_ne_top _ _)
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact hbox s fun u => hs u (Set.mem_univ u)
  · rw [← Set.pi_univ Set.univ]
    exact hbox _ fun _ => .univ

/-- The integral over all coordinates of the integral over the coordinate `v` is the mass of that
coordinate times the integral. -/
theorem integral_integral_pi_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : V)
    {G : (∀ u, X u) → E} (hG : Integrable G (Measure.pi μ)) :
    ∫ θ, ∫ x, G (Function.update θ v x) ∂μ v ∂Measure.pi μ
      = (μ v).real Set.univ • ∫ θ, G θ ∂Measure.pi μ := by
  have hm : Measurable fun p : (∀ u, X u) × X v => Function.update p.1 v p.2 :=
    measurable_update'
  have hG' : Integrable G
      (((Measure.pi μ).prod (μ v)).map fun p => Function.update p.1 v p.2) := by
    rw [map_update_prod_pi]
    exact hG.smul_measure (measure_ne_top _ _)
  have h : ∫ p, G (Function.update p.1 v p.2) ∂(Measure.pi μ).prod (μ v)
      = (μ v).real Set.univ • ∫ θ, G θ ∂Measure.pi μ := by
    rw [← integral_map hm.aemeasurable hG'.aestronglyMeasurable, map_update_prod_pi,
      integral_smul_measure, measureReal_def]
  rw [← h]
  exact (integral_prod _ (hG'.comp_measurable hm)).symm

end Finite

end PhysicsMath.Mathematics
