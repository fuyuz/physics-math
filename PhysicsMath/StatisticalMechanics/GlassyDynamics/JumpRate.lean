module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Moments.Variance
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.RenewalDensity

/-!
# The rate of the jumps decreases

The rate `m(t)` of the jumps of the trap model decreases with time, at every temperature: the
longer the system has moved, the deeper are the traps it is likely to be in. The proof uses
`m(a+b) = ∫ g_a g_b / τ dP`, which comes from the symmetry of the generator, and the
Cauchy–Schwarz inequality.

## Physical assumptions (inputs that describe the system)
Those of `Renewal`.

## Main results
- `antitoneOn_jumpRate`

## References
- C. Monthus, J. P. Bouchaud, *Models of traps and glass phenomenology*, J. Phys. A: Math. Gen.
  **29**, 3847 (1996)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

variable {μ τ₀ t v : ℝ}

/-! ### The rate of the jumps decreases -/

/-- `∫ g_a g_b / τ dP`. -/
private noncomputable def pairing (μ τ₀ a b : ℝ) : ℝ :=
  ∫ v, v / τ₀ * (occupationDensity μ τ₀ a v * occupationDensity μ τ₀ b v) ∂trapMeasure μ

private theorem measurable_pairing_integrand (hμ : 0 < μ) (τ₀ a b : ℝ) :
    Measurable fun v =>
      v / τ₀ * (occupationDensity μ τ₀ a v * occupationDensity μ τ₀ b v) :=
  (measurable_id.div_const τ₀).mul
    ((measurable_occupationDensity hμ τ₀ a).mul (measurable_occupationDensity hμ τ₀ b))

private theorem norm_rate_mul_le (hμ : 0 < μ) (hτ₀ : 0 < τ₀) {T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hv : v ∈ Ioc (0 : ℝ) 1) :
    ‖v / τ₀‖ ≤ τ₀⁻¹ ∧ ‖occupationDensity μ τ₀ t v‖ ≤ 1 + T * τ₀⁻¹ := by
  constructor
  · rw [norm_of_nonneg (div_nonneg hv.1.le hτ₀.le), ← one_div]
    exact div_le_div_of_nonneg_right hv.2 hτ₀.le
  · rw [norm_of_nonneg (occupationDensity_nonneg _ _ _ _)]
    exact (occupationDensity_le hμ hτ₀ ht hv.1.le).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right htT (inv_nonneg.mpr hτ₀.le)))

private theorem continuousOn_pairing (hμ : 0 < μ) (hτ₀ : 0 < τ₀) {T : ℝ} (hT : 0 ≤ T)
    {a b : ℝ → ℝ} {s : Set ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (has : MapsTo a s (Icc 0 T)) (hbs : MapsTo b s (Icc 0 T)) :
    ContinuousOn (fun x => pairing μ τ₀ (a x) (b x)) s := by
  have := isProbabilityMeasure_trapMeasure hμ
  intro x hx
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => τ₀⁻¹ * ((1 + T * τ₀⁻¹) * (1 + T * τ₀⁻¹)))
    (Eventually.of_forall fun y =>
      (measurable_pairing_integrand hμ τ₀ _ _).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    have h1 := norm_rate_mul_le hμ hτ₀ (has hy).1 (has hy).2 hv
    have h2 := norm_rate_mul_le hμ hτ₀ (hbs hy).1 (hbs hy).2 hv
    rw [norm_mul, norm_mul]
    exact mul_le_mul h1.1 (mul_le_mul h1.2 h2.2 (norm_nonneg _) (by positivity))
      (by positivity) (inv_nonneg.mpr hτ₀.le)
  · filter_upwards [ae_trapMeasure_mem μ] with v hv
    have hg := continuousOn_occupationDensity hμ hτ₀ hv.1.le T
    exact (((hg.comp ha has) x hx).mul ((hg.comp hb hbs) x hx)).const_mul _

/-- The derivative of `pairing` along times that move with the speeds `α` and `β`. -/
private theorem hasDerivAt_pairing (hμ : 0 < μ) (hτ₀ : 0 < τ₀) {a b : ℝ → ℝ} {α β x : ℝ}
    {s : Set ℝ} {T : ℝ} (hs : s ∈ 𝓝 x) (ha : ∀ y ∈ s, a y ∈ Ioo 0 T)
    (hb : ∀ y ∈ s, b y ∈ Ioo 0 T) (had : ∀ y ∈ s, HasDerivAt a α y)
    (hbd : ∀ y ∈ s, HasDerivAt b β y) :
    HasDerivAt (fun y => pairing μ τ₀ (a y) (b y))
      (∫ v, v / τ₀ * ((-(v / τ₀) * occupationDensity μ τ₀ (a x) v + jumpRate μ τ₀ (a x)) * α
          * occupationDensity μ τ₀ (b x) v + occupationDensity μ τ₀ (a x) v
          * ((-(v / τ₀) * occupationDensity μ τ₀ (b x) v + jumpRate μ τ₀ (b x)) * β))
        ∂trapMeasure μ) x := by
  have := isProbabilityMeasure_trapMeasure hμ
  have hxs : x ∈ s := mem_of_mem_nhds hs
  set C : ℝ := 1 + T * τ₀⁻¹ with hC
  set D : ℝ := τ₀⁻¹ * C + τ₀⁻¹ with hD
  have hT0 : 0 ≤ T := ((ha x hxs).1.trans (ha x hxs).2).le
  have hC0 : 0 ≤ C := by positivity
  have hD0 : 0 ≤ D := by positivity
  set g := occupationDensity μ τ₀ with hg
  set d : ℝ → ℝ → ℝ := fun t v => -(v / τ₀) * g t v + jumpRate μ τ₀ t with hd
  have hdm : ∀ t, Measurable (d t) := fun t =>
    ((measurable_id.div_const τ₀).neg.mul (measurable_occupationDensity hμ τ₀ t)).add_const _
  have hdb : ∀ t ∈ Ioo (0 : ℝ) T, ∀ v ∈ Ioc (0 : ℝ) 1, ‖d t v‖ ≤ D := fun t ht v hv => by
    have h := norm_rate_mul_le hμ hτ₀ ht.1.le ht.2.le hv
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg]
      exact mul_le_mul h.1 h.2 (norm_nonneg _) (inv_nonneg.mpr hτ₀.le)
    · rw [norm_of_nonneg (jumpRate_nonneg hτ₀ _ _)]
      exact jumpRate_le hμ hτ₀ ht.1.le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := trapMeasure μ)
    (F := fun y v => v / τ₀ * (g (a y) v * g (b y) v))
    (F' := fun y v => v / τ₀ * (d (a y) v * α * g (b y) v + g (a y) v * (d (b y) v * β)))
    (bound := fun _ => τ₀⁻¹ * (D * ‖α‖ * C + C * (D * ‖β‖))) hs
    (Eventually.of_forall fun y => (measurable_pairing_integrand hμ τ₀ _ _).aestronglyMeasurable)
    ?_ ?_ ?_ (integrable_const _) ?_).2
  · refine Integrable.of_bound (measurable_pairing_integrand hμ τ₀ _ _).aestronglyMeasurable
      (τ₀⁻¹ * (C * C)) ?_
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    have h1 := norm_rate_mul_le hμ hτ₀ (ha x hxs).1.le (ha x hxs).2.le hv
    have h2 := norm_rate_mul_le hμ hτ₀ (hb x hxs).1.le (hb x hxs).2.le hv
    rw [norm_mul, norm_mul]
    exact mul_le_mul h1.1 (mul_le_mul h1.2 h2.2 (norm_nonneg _) hC0) (by positivity)
      (inv_nonneg.mpr hτ₀.le)
  · refine Measurable.aestronglyMeasurable ((measurable_id.div_const τ₀).mul ?_)
    exact (((hdm _).mul_const _).mul (measurable_occupationDensity hμ τ₀ _)).add
      ((measurable_occupationDensity hμ τ₀ _).mul ((hdm _).mul_const _))
  · filter_upwards [ae_trapMeasure_mem μ] with v hv y hy
    have h1 := norm_rate_mul_le hμ hτ₀ (ha y hy).1.le (ha y hy).2.le hv
    have h2 := norm_rate_mul_le hμ hτ₀ (hb y hy).1.le (hb y hy).2.le hv
    rw [norm_mul]
    refine mul_le_mul h1.1 ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
      (inv_nonneg.mpr hτ₀.le)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hdb _ (ha y hy) v hv) (norm_nonneg _)) h2.2
        (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul h1.2 (mul_le_mul_of_nonneg_right (hdb _ (hb y hy) v hv) (norm_nonneg _))
        (by positivity) hC0
  · filter_upwards [ae_trapMeasure_mem μ] with v hv y hy
    have h1 := (hasDerivAt_occupationDensity hμ hτ₀ (ha y hy).1 hv.1.le).comp y (had y hy)
    have h2 := (hasDerivAt_occupationDensity hμ hτ₀ (hb y hy).1 hv.1.le).comp y (hbd y hy)
    exact (h1.mul h2).const_mul _

/-- `m(a+b) = ∫ g_a g_b / τ dP`. -/
private theorem pairing_eq_jumpRate (hμ : 0 < μ) (hτ₀ : 0 < τ₀) {T a : ℝ} (ha : a ∈ Icc 0 T) :
    pairing μ τ₀ a (T - a) = jumpRate μ τ₀ T := by
  have := isProbabilityMeasure_trapMeasure hμ
  have hT : 0 ≤ T := ha.1.trans ha.2
  have h0 : pairing μ τ₀ 0 (T - 0) = jumpRate μ τ₀ T := by
    refine integral_congr_ae ?_
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    rw [occupationDensity_zero hμ hτ₀ hv.1.le, one_mul, sub_zero]
  rw [← h0]
  have hmaps : MapsTo (fun x => T - x) (Icc 0 T) (Icc 0 T) := fun x hx =>
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have hcont : ContinuousOn (fun x => pairing μ τ₀ x (T - x)) (Icc 0 T) :=
    continuousOn_pairing hμ hτ₀ hT continuousOn_id (by fun_prop) (mapsTo_id _) hmaps
  have hder : ∀ x ∈ Ioo 0 T, HasDerivAt (fun x => pairing μ τ₀ x (T - x)) 0 x := by
    intro x hx
    have hmem : ∀ y ∈ Ioo (0 : ℝ) T, T - y ∈ Ioo 0 T := fun y hy =>
      ⟨sub_pos.mpr hy.2, sub_lt_self _ hy.1⟩
    have h := hasDerivAt_pairing hμ hτ₀ (a := fun y => y) (b := fun y => T - y) (α := 1)
      (β := -1) (T := T) (isOpen_Ioo.mem_nhds hx) (fun y hy => hy) hmem
      (fun y _ => hasDerivAt_id y) (fun y _ => by simpa using (hasDerivAt_id y).const_sub T)
    refine h.congr_deriv ?_
    have hx' := hmem x hx
    have h1 := (integrable_rate_mul hμ hτ₀ hx'.1.le).const_mul (jumpRate μ τ₀ x)
    have h2 := (integrable_rate_mul hμ hτ₀ hx.1.le).const_mul (jumpRate μ τ₀ (T - x))
    have h3 : ∫ v, (jumpRate μ τ₀ x * (v / τ₀ * occupationDensity μ τ₀ (T - x) v)
        - jumpRate μ τ₀ (T - x) * (v / τ₀ * occupationDensity μ τ₀ x v)) ∂trapMeasure μ = 0 := by
      rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, ← jumpRate, ← jumpRate,
        mul_comm, sub_self]
    rw [← h3]
    exact integral_congr_ae (ae_of_all _ fun v => by ring)
  have h := constant_of_has_deriv_right_zero (f := fun x => pairing μ τ₀ x (T - x)) (a := 0)
    (b := T) hcont
  rcases hT.eq_or_lt with rfl | hT'
  · rw [show a = 0 from le_antisymm ha.2 ha.1]
  -- the derivative vanishes inside, hence the function is constant
  have hconst : ∀ x ∈ Ioo 0 T, ∀ y ∈ Ioo 0 T,
      pairing μ τ₀ x (T - x) = pairing μ τ₀ y (T - y) := fun x hx y hy =>
    (convex_Ioo 0 T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hz, (hder z hz).hasFDerivAt.fderiv]
        simp) hx hy
  have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hext : EqOn (fun x => pairing μ τ₀ x (T - x))
      (fun _ => pairing μ τ₀ (T / 2) (T - T / 2)) (Icc 0 T) :=
    EqOn.of_subset_closure (fun x hx => hconst x hx _ hmid) hcont continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo hT'.ne).ge
  exact (hext ha).trans (hext (left_mem_Icc.mpr hT)).symm

/-- **The rate of the jumps decreases with time**, at every temperature. -/
theorem antitoneOn_jumpRate (hμ : 0 < μ) (hτ₀ : 0 < τ₀) :
    AntitoneOn (jumpRate μ τ₀) (Ici 0) := by
  have := isProbabilityMeasure_trapMeasure hμ
  intro s (hs : 0 ≤ s) t (ht : 0 ≤ t) hst
  set T := t with hT
  have hmaps : MapsTo (fun x : ℝ => x) (Icc 0 T) (Icc 0 T) := mapsTo_id _
  have hcont : ContinuousOn (fun x => pairing μ τ₀ x x) (Icc 0 T) :=
    continuousOn_pairing hμ hτ₀ ht continuousOn_id continuousOn_id hmaps hmaps
  have hrep : ∀ u, 0 ≤ u → jumpRate μ τ₀ u = pairing μ τ₀ (u / 2) (u / 2) := fun u hu => by
    rw [← pairing_eq_jumpRate hμ hτ₀ (T := u) (a := u / 2) ⟨by linarith, by linarith⟩, sub_half]
  have hanti : AntitoneOn (fun x => pairing μ τ₀ x x) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hcont
      (f' := fun x => 2 * (jumpRate μ τ₀ x ^ 2
        - ∫ v, (v / τ₀ * occupationDensity μ τ₀ x v) ^ 2 ∂trapMeasure μ)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx ⊢
      have h := hasDerivAt_pairing hμ hτ₀ (a := fun y => y) (b := fun y => y) (α := 1) (β := 1)
        (T := T) (isOpen_Ioo.mem_nhds hx) (fun y hy => hy) (fun y hy => hy)
        (fun y _ => hasDerivAt_id y) (fun y _ => hasDerivAt_id y)
      refine (h.congr_deriv ?_).hasDerivWithinAt
      have h1 := integrable_rate_mul hμ hτ₀ hx.1.le
      have h2 : Integrable (fun v => (v / τ₀ * occupationDensity μ τ₀ x v) ^ 2)
          (trapMeasure μ) := by
        refine Integrable.of_bound (((measurable_id.div_const τ₀).mul
          (measurable_occupationDensity hμ τ₀ x)).pow_const 2).aestronglyMeasurable
          ((τ₀⁻¹ * (1 + x * τ₀⁻¹)) ^ 2) ?_
        filter_upwards [ae_trapMeasure_mem μ] with v hv
        have h := norm_rate_mul_le hμ hτ₀ hx.1.le le_rfl hv
        rw [norm_pow, norm_mul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul h.1 h.2 (norm_nonneg _) (inv_nonneg.mpr hτ₀.le)) 2
      have h3 : ∫ v, (2 * jumpRate μ τ₀ x * (v / τ₀ * occupationDensity μ τ₀ x v)
          - 2 * (v / τ₀ * occupationDensity μ τ₀ x v) ^ 2) ∂trapMeasure μ
          = 2 * (jumpRate μ τ₀ x ^ 2
            - ∫ v, (v / τ₀ * occupationDensity μ τ₀ x v) ^ 2 ∂trapMeasure μ) := by
        rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul,
          integral_const_mul, ← jumpRate]
        ring
      rw [← h3]
      exact integral_congr_ae (ae_of_all _ fun v => by ring)
    · intro x hx
      rw [interior_Icc] at hx
      have h1 := integrable_rate_mul hμ hτ₀ hx.1.le
      have hL : MemLp (fun v => v / τ₀ * occupationDensity μ τ₀ x v) 2 (trapMeasure μ) := by
        refine MemLp.of_bound ((measurable_id.div_const τ₀).mul
          (measurable_occupationDensity hμ τ₀ x)).aestronglyMeasurable
          (τ₀⁻¹ * (1 + x * τ₀⁻¹)) ?_
        filter_upwards [ae_trapMeasure_mem μ] with v hv
        have h := norm_rate_mul_le hμ hτ₀ hx.1.le le_rfl hv
        rw [norm_mul]
        exact mul_le_mul h.1 h.2 (norm_nonneg _) (inv_nonneg.mpr hτ₀.le)
      have hvar := variance_nonneg (fun v => v / τ₀ * occupationDensity μ τ₀ x v) (trapMeasure μ)
      rw [variance_eq_sub hL] at hvar
      simp only [Pi.pow_apply] at hvar
      rw [← jumpRate] at hvar
      linarith
  rw [hrep s hs, hrep T ht]
  exact hanti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

end PhysicsMath.StatisticalMechanics.GlassyDynamics
