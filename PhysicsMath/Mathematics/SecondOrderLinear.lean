module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.LinearODE

/-!
# Linear differential equations of second order with a coefficient that may jump

`ψ'' = q ψ`, where `ψ` is differentiable with a continuous derivative `φ` and `φ' = q ψ` outside
a countable set of points. Pure analysis; no physical assumption is used.

## Main definitions
- `IsSecondOrderSolution q ψ φ`
- `IsRegularCoefficient q`: integrable and bounded on bounded intervals
- `HasSecondOrderSolutions q`: there is a solution for all initial values at all points

## Main results
- `isSecondOrderSolution_zero`: the zero solution
- `IsSecondOrderSolution.ext`: uniqueness for a regular coefficient
- `IsSecondOrderSolution.eqOn_Ici`, `eqOn_Iic`, `eqOn_Icc`: uniqueness on a half-line or an
  interval
- `hasSecondOrderSolutions_of_continuous`, `HasSecondOrderSolutions.piecewise`: existence for
  coefficients with finitely many jumps
- `IsSecondOrderSolution.hasDerivAt_deriv`: for a continuous coefficient the equation holds
  everywhere
- `IsSecondOrderSolution.hasDerivAt_deriv_of_eventually_eq`: it holds at every point near which
  the coefficient is constant
- `IsSecondOrderSolution.wronskian_eq`: the Wronskian is constant
-/

@[expose] public section

open Set MeasureTheory
open scoped Interval Topology

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ψ` is differentiable with the continuous derivative `φ`, and `φ' = q ψ` outside a countable
set. -/
structure IsSecondOrderSolution (q : ℝ → ℝ) (ψ φ : ℝ → E) : Prop where
  /-- `φ` is the derivative of `ψ`. -/
  hasDerivAt : ∀ x, HasDerivAt ψ (φ x) x
  /-- The derivative is continuous, also where the coefficient jumps. -/
  continuous_deriv : Continuous φ
  /-- The differential equation, outside a countable set. -/
  equation : ∃ s : Set ℝ, s.Countable ∧ ∀ x ∉ s, HasDerivAt φ (q x • ψ x) x

/-- A coefficient that is integrable and bounded on bounded intervals. -/
structure IsRegularCoefficient (q : ℝ → ℝ) : Prop where
  /-- Integrability on bounded intervals. -/
  intervalIntegrable : ∀ a b : ℝ, IntervalIntegrable q volume a b
  /-- Boundedness on bounded intervals. -/
  bounded : ∀ a b : ℝ, ∃ M, ∀ x ∈ Icc a b, |q x| ≤ M

theorem isRegularCoefficient_of_continuous {q : ℝ → ℝ} (hq : Continuous q) :
    IsRegularCoefficient q :=
  ⟨fun a b => hq.intervalIntegrable a b, fun _ _ =>
    isCompact_Icc.exists_bound_of_continuousOn hq.continuousOn⟩

theorem IsRegularCoefficient.comp_neg {q : ℝ → ℝ} (hq : IsRegularCoefficient q) :
    IsRegularCoefficient fun x => q (-x) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have h := (hq.intervalIntegrable (-a) (-b)).comp_mul_left (c := -1)
    simpa using h
  · obtain ⟨M, hM⟩ := hq.bounded (-b) (-a)
    exact ⟨M, fun x hx => hM _ ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩⟩

theorem IsRegularCoefficient.piecewise {q p : ℝ → ℝ} (hq : IsRegularCoefficient q)
    (hp : IsRegularCoefficient p) (s : Set ℝ) [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    IsRegularCoefficient (s.piecewise q p) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have key : ∀ (f : ℝ → ℝ), IsRegularCoefficient f → IntegrableOn f (uIoc a b) := fun f hf =>
      intervalIntegrable_iff.1 (hf.intervalIntegrable a b)
    exact intervalIntegrable_iff.2 (Integrable.piecewise hs.nullMeasurableSet
      (key q hq).integrableOn (key p hp).integrableOn)
  · obtain ⟨M, hM⟩ := hq.bounded a b
    obtain ⟨N, hN⟩ := hp.bounded a b
    refine ⟨max M N, fun x hx => ?_⟩
    by_cases h : x ∈ s
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact (hM x hx).trans (le_max_left _ _)
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact (hN x hx).trans (le_max_right _ _)

namespace IsSecondOrderSolution

variable {q p : ℝ → ℝ} {ψ φ η ξ : ℝ → E}

theorem continuous (h : IsSecondOrderSolution q ψ φ) : Continuous ψ :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt x).continuousAt

/-- The equation only matters up to a countable set. -/
theorem congr (h : IsSecondOrderSolution q ψ φ) {t : Set ℝ} (ht : t.Countable)
    (hqp : ∀ x ∉ t, q x = p x) : IsSecondOrderSolution p ψ φ := by
  obtain ⟨s, hs, he⟩ := h.equation
  refine ⟨h.hasDerivAt, h.continuous_deriv, s ∪ t, hs.union ht, fun x hx => ?_⟩
  rw [mem_union, not_or] at hx
  rw [← hqp x hx.2]
  exact he x hx.1

theorem add (h : IsSecondOrderSolution q ψ φ) (h' : IsSecondOrderSolution q η ξ) :
    IsSecondOrderSolution q (ψ + η) (φ + ξ) := by
  obtain ⟨s, hs, he⟩ := h.equation
  obtain ⟨t, ht, he'⟩ := h'.equation
  refine ⟨fun x => (h.hasDerivAt x).add (h'.hasDerivAt x),
    h.continuous_deriv.add h'.continuous_deriv, s ∪ t, hs.union ht, fun x hx => ?_⟩
  rw [mem_union, not_or] at hx
  rw [Pi.add_apply, smul_add]
  exact (he x hx.1).add (he' x hx.2)

/-- The image of a solution under a continuous linear map is a solution. -/
theorem map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (h : IsSecondOrderSolution q ψ φ) :
    IsSecondOrderSolution q (fun x => L (ψ x)) fun x => L (φ x) := by
  obtain ⟨s, hs, he⟩ := h.equation
  refine ⟨fun x => L.hasFDerivAt.comp_hasDerivAt x (h.hasDerivAt x),
    L.continuous.comp h.continuous_deriv, s, hs, fun x hx => ?_⟩
  rw [← map_smul]
  exact L.hasFDerivAt.comp_hasDerivAt x (he x hx)

/-- The mirror image of a solution. -/
theorem comp_neg (h : IsSecondOrderSolution q ψ φ) :
    IsSecondOrderSolution (fun x => q (-x)) (fun x => ψ (-x)) fun x => -φ (-x) := by
  obtain ⟨s, hs, he⟩ := h.equation
  refine ⟨fun x => ?_, (h.continuous_deriv.comp continuous_neg).neg, Neg.neg ⁻¹' s,
    hs.preimage neg_injective, fun x hx => ?_⟩
  · simpa [Function.comp_def] using (h.hasDerivAt (-x)).scomp x (hasDerivAt_neg x)
  · simpa [Function.comp_def] using ((he (-x) hx).scomp x (hasDerivAt_neg x)).fun_neg

end IsSecondOrderSolution

/-- The zero function solves every equation. -/
theorem isSecondOrderSolution_zero (q : ℝ → ℝ) : IsSecondOrderSolution q (0 : ℝ → E) 0 :=
  ⟨fun x => hasDerivAt_const x 0, continuous_const, ∅, countable_empty, fun x _ => by
    rw [Pi.zero_apply, smul_zero]
    exact hasDerivAt_const x (0 : E)⟩

/-- A solution on `[x₀, x₁]` with vanishing initial values vanishes. -/
theorem eq_zero_of_secondOrder_Icc [CompleteSpace E] {q : ℝ → ℝ} {ψ φ : ℝ → E} {x₀ x₁ M : ℝ}
    (hψc : ContinuousOn ψ (Icc x₀ x₁)) (hφc : ContinuousOn φ (Icc x₀ x₁)) {s : Set ℝ}
    (hs : s.Countable) (hψ : ∀ x ∈ Ioo x₀ x₁, HasDerivAt ψ (φ x) x)
    (hφ : ∀ x ∈ Ioo x₀ x₁ \ s, HasDerivAt φ (q x • ψ x) x)
    (hq : IntervalIntegrable q volume x₀ x₁) (hM : ∀ x ∈ Icc x₀ x₁, |q x| ≤ M)
    (h0 : ψ x₀ = 0) (h1 : φ x₀ = 0) : ∀ x ∈ Icc x₀ x₁, ψ x = 0 ∧ φ x = 0 := by
  intro x hx
  have hle : x₀ ≤ x₁ := hx.1.trans hx.2
  set Z : ℝ → E × E := IccExtend hle fun t => (ψ t, φ t) with hZ
  have hZc : Continuous Z :=
    ((hψc.domRestrict).prodMk hφc.domRestrict).Icc_extend'
  have hZeq : ∀ t ∈ Icc x₀ x₁, Z t = (ψ t, φ t) := fun t ht => IccExtend_of_mem hle _ ht
  set K : ℝ := max 1 M with hK
  have hK0 : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have bound : ∀ t ∈ Icc x₀ x₁, ‖Z t‖ ≤ K * ∫ u in x₀..t, ‖Z u‖ := by
    intro t ht
    have hsub : Icc x₀ t ⊆ Icc x₀ x₁ := Icc_subset_Icc_right ht.2
    have hqt : IntervalIntegrable q volume x₀ t :=
      hq.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hle]; exact hsub)
    have hint : IntervalIntegrable (fun u => (φ u, q u • ψ u)) volume x₀ t := by
      have i1 : IntervalIntegrable φ volume x₀ t :=
        (hφc.mono hsub).intervalIntegrable_of_Icc ht.1
      have i2 : IntervalIntegrable (fun u => q u • ψ u) volume x₀ t :=
        hqt.smul_continuousOn (by rw [uIcc_of_le ht.1]; exact hψc.mono hsub)
      exact ⟨Integrable.prodMk i1.1 i2.1, Integrable.prodMk i1.2 i2.2⟩
    have ftc := integral_eq_of_hasDerivAt_off_countable_of_le (fun u => (ψ u, φ u))
      (fun u => (φ u, q u • ψ u)) ht.1 hs ((hψc.mono hsub).prodMk (hφc.mono hsub))
      (fun u hu => by
        have hu' : u ∈ Ioo x₀ x₁ := ⟨hu.1.1, hu.1.2.trans_le ht.2⟩
        exact (hψ u hu').prodMk (hφ u ⟨hu', hu.2⟩)) hint
    rw [show (ψ x₀, φ x₀) = 0 by rw [h0, h1]; rfl, sub_zero] at ftc
    rw [hZeq t ht, ← ftc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Filter.Eventually.of_forall
      fun u hu => ?_) ((hZc.norm.const_mul K).intervalIntegrable _ _)
    have hu' : u ∈ Icc x₀ x₁ := hsub (Ioc_subset_Icc_self hu)
    rw [hZeq u hu', Prod.norm_def, Prod.norm_def]
    refine max_le ?_ ?_
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hM u hu').trans (le_max_right _ _)) (le_max_left _ _)
        (norm_nonneg _) hK0
  have hw : ∀ t, HasDerivAt (fun t => ∫ u in x₀..t, ‖Z u‖) ‖Z t‖ t := fun t =>
    hZc.norm.integral_hasStrictDerivAt x₀ t |>.hasDerivAt
  have hw0 : ∀ t, x₀ ≤ t → 0 ≤ ∫ u in x₀..t, ‖Z u‖ := fun t ht =>
    intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _
  have gron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K) (ε := 0)
    (f := fun t => ∫ u in x₀..t, ‖Z u‖) (f' := fun t => ‖Z t‖) (a := x₀) (b := x₁)
    (fun t _ => (hw t).continuousAt.continuousWithinAt) (fun t _ => (hw t).hasDerivWithinAt)
    (by simp) (fun t ht => by
      rw [norm_norm, add_zero, Real.norm_of_nonneg (hw0 t ht.1)]
      exact bound t (Ico_subset_Icc_self ht)) x hx
  rw [gronwallBound_ε0_δ0, Real.norm_of_nonneg (hw0 x hx.1)] at gron
  have hZ0 : ‖Z x‖ ≤ 0 := (bound x hx).trans (mul_nonpos_of_nonneg_of_nonpos hK0 gron)
  have := norm_le_zero_iff.1 hZ0
  rw [hZeq x hx] at this
  exact Prod.mk_eq_zero.1 this

namespace IsSecondOrderSolution

variable {q p : ℝ → ℝ} {ψ φ η ξ : ℝ → E} [CompleteSpace E]

/-- Uniqueness on an interval, from the values at its left end. -/
theorem eqOn_Icc_of_eq_left (h : IsSecondOrderSolution q ψ φ)
    (h' : IsSecondOrderSolution p η ξ) (hq : IsRegularCoefficient q) {b c : ℝ}
    (hqp : ∀ x ∈ Ioo b c, q x = p x) (h0 : ψ b = η b) (h1 : φ b = ξ b) :
    ∀ x ∈ Icc b c, ψ x = η x ∧ φ x = ξ x := by
  intro x hx
  obtain ⟨s, hs, he⟩ := h.equation
  obtain ⟨t, ht, he'⟩ := h'.equation
  obtain ⟨M, hM⟩ := hq.bounded b x
  have := eq_zero_of_secondOrder_Icc (q := q) (ψ := ψ - η) (φ := φ - ξ) (x₀ := b) (x₁ := x)
    (M := M) (h.continuous.sub h'.continuous).continuousOn
    (h.continuous_deriv.sub h'.continuous_deriv).continuousOn (hs.union ht)
    (fun u _ => (h.hasDerivAt u).sub (h'.hasDerivAt u))
    (fun u hu => by
      have h1' := hu.2
      rw [mem_union, not_or] at h1'
      have h2 := he' u h1'.2
      rw [← hqp u ⟨hu.1.1, hu.1.2.trans_le hx.2⟩] at h2
      rw [Pi.sub_apply, smul_sub]
      exact (he u h1'.1).sub h2)
    (hq.intervalIntegrable b x) hM (by simp [h0]) (by simp [h1]) x ⟨hx.1, le_rfl⟩
  simpa [sub_eq_zero] using this

/-- **Uniqueness on an interval**, from the values at its right end. -/
theorem eqOn_Icc (h : IsSecondOrderSolution q ψ φ) (h' : IsSecondOrderSolution p η ξ)
    (hq : IsRegularCoefficient q) {a b : ℝ} (hqp : ∀ x ∈ Ioo a b, q x = p x) (h0 : ψ b = η b)
    (h1 : φ b = ξ b) : EqOn ψ η (Icc a b) ∧ EqOn φ ξ (Icc a b) := by
  have m := eqOn_Icc_of_eq_left h.comp_neg h'.comp_neg hq.comp_neg (b := -b) (c := -a)
    (fun x hx => hqp _ ⟨lt_neg.1 hx.2, neg_lt.1 hx.1⟩) (by simpa using h0) (by simpa using h1)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simpa using (m (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩).1
  · simpa using (m (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩).2

/-- **Uniqueness on a half-line to the right**: two solutions of equations whose coefficients
agree there, with the same values at the end point. -/
theorem eqOn_Ici (h : IsSecondOrderSolution q ψ φ) (h' : IsSecondOrderSolution p η ξ)
    (hq : IsRegularCoefficient q) {b : ℝ} (hqp : ∀ x ∈ Ioi b, q x = p x) (h0 : ψ b = η b)
    (h1 : φ b = ξ b) : EqOn ψ η (Ici b) ∧ EqOn φ ξ (Ici b) := by
  have m : ∀ x ∈ Ici b, ψ x = η x ∧ φ x = ξ x := fun x hx =>
    eqOn_Icc_of_eq_left h h' hq (fun u hu => hqp u hu.1) h0 h1 x ⟨hx, le_rfl⟩
  exact ⟨fun x hx => (m x hx).1, fun x hx => (m x hx).2⟩

/-- **Uniqueness on a half-line to the left**. -/
theorem eqOn_Iic (h : IsSecondOrderSolution q ψ φ) (h' : IsSecondOrderSolution p η ξ)
    (hq : IsRegularCoefficient q) {a : ℝ} (hqp : ∀ x ∈ Iio a, q x = p x) (h0 : ψ a = η a)
    (h1 : φ a = ξ a) : EqOn ψ η (Iic a) ∧ EqOn φ ξ (Iic a) := by
  have m := eqOn_Ici h.comp_neg h'.comp_neg hq.comp_neg (b := -a)
    (fun x hx => hqp _ (by rw [mem_Iio]; exact neg_lt.1 hx)) (by simpa using h0)
    (by simpa using h1)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simpa using m.1 (neg_le_neg hx : -a ≤ -x)
  · simpa using m.2 (neg_le_neg hx : -a ≤ -x)

/-- **Uniqueness**: a solution is determined by its value and its derivative at one point. -/
theorem ext (h : IsSecondOrderSolution q ψ φ) (h' : IsSecondOrderSolution q η ξ)
    (hq : IsRegularCoefficient q) {x₀ : ℝ} (h0 : ψ x₀ = η x₀) (h1 : φ x₀ = ξ x₀) :
    ψ = η ∧ φ = ξ := by
  have r := eqOn_Ici h h' hq (fun _ _ => rfl) h0 h1
  have l := eqOn_Iic h h' hq (fun _ _ => rfl) h0 h1
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · rcases le_total x x₀ with hx | hx
    · exact l.1 hx
    · exact r.1 hx
  · rcases le_total x x₀ with hx | hx
    · exact l.2 hx
    · exact r.2 hx

/-- For a continuous coefficient the equation holds everywhere. -/
theorem hasDerivAt_deriv (h : IsSecondOrderSolution q ψ φ) (hq : Continuous q)
    (x : ℝ) : HasDerivAt φ (q x • ψ x) x := by
  obtain ⟨s, hs, he⟩ := h.equation
  have hc : Continuous fun u => q u • ψ u := hq.smul h.continuous
  have e : φ = fun y => φ x + ∫ u in x..y, q u • ψ u := by
    funext y
    rw [integral_eq_of_hasDerivAt_off_countable φ (fun u => q u • ψ u) hs
      h.continuous_deriv.continuousOn (fun u hu => he u hu.2) (hc.intervalIntegrable _ _),
      add_sub_cancel]
  have := ((hc.integral_hasStrictDerivAt x x).hasDerivAt).const_add (φ x)
  rwa [← e] at this

/-- **The equation holds at every point near which the coefficient is constant.** -/
theorem hasDerivAt_deriv_of_eventually_eq (h : IsSecondOrderSolution q ψ φ) {c z : ℝ}
    (hq : ∀ᶠ y in 𝓝 z, q y = c) : HasDerivAt φ (c • ψ z) z := by
  obtain ⟨s, hs, he⟩ := h.equation
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hq
  have hcψ : Continuous fun y => c • ψ y := h.continuous.const_smul c
  have e : φ =ᶠ[𝓝 z] fun y => φ z + ∫ t in z..y, c • ψ t := by
    filter_upwards [Metric.ball_mem_nhds z hε] with y hy
    have hsub : uIcc z y ⊆ Metric.ball z ε := by
      rw [← segment_eq_uIcc]
      exact (convex_ball z ε).segment_subset (Metric.mem_ball_self hε) hy
    have := integral_eq_of_hasDerivAt_off_countable φ (fun t => c • ψ t) hs
      h.continuous_deriv.continuousOn (a := z) (b := y)
      (fun t ht => by
        rw [← hb t (hsub (Ioo_subset_Icc_self ht.1))]
        exact he t ht.2)
      (hcψ.intervalIntegrable _ _)
    rw [this, add_sub_cancel]
  exact ((hcψ.integral_hasStrictDerivAt z z).hasDerivAt.const_add (φ z)).congr_of_eventuallyEq e

end IsSecondOrderSolution

/-- The equation `ψ'' = q ψ` has a solution for all initial values at every point. -/
def HasSecondOrderSolutions (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℝ → ℝ) :
    Prop :=
  ∀ (x₀ : ℝ) (y z : E), ∃ ψ φ : ℝ → E, IsSecondOrderSolution q ψ φ ∧ ψ x₀ = y ∧ φ x₀ = z

/-- **Existence** for a continuous coefficient. -/
theorem hasSecondOrderSolutions_of_continuous [CompleteSpace E] {q : ℝ → ℝ} (hq : Continuous q) :
    HasSecondOrderSolutions E q := by
  intro x₀ y z
  set A : ℝ → (E × E) →L[ℝ] (E × E) := fun t =>
    (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E)
      + q (t + x₀) • (ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.fst ℝ E E) with hA
  have hAc : Continuous A := by
    have : Continuous fun t => q (t + x₀) := hq.comp (continuous_id.add continuous_const)
    fun_prop
  obtain ⟨Y, h0, hY⟩ := exists_hasDerivAt_linear hAc (g := fun _ => 0) continuous_const (y, z)
  have hY' : ∀ x, HasDerivAt (fun x => Y (x - x₀)) ((Y (x - x₀)).2, q x • (Y (x - x₀)).1) x := by
    intro x
    refine ((hY (x - x₀)).comp_sub_const x x₀).congr_deriv ?_
    simp [hA]
  have first : ∀ x, HasDerivAt (fun x => (Y (x - x₀)).1) (Y (x - x₀)).2 x := fun x =>
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt x (hY' x)
  have second : ∀ x, HasDerivAt (fun x => (Y (x - x₀)).2) (q x • (Y (x - x₀)).1) x := fun x =>
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt x (hY' x)
  exact ⟨fun x => (Y (x - x₀)).1, fun x => (Y (x - x₀)).2, ⟨first,
    continuous_iff_continuousAt.2 fun x => (second x).continuousAt, ∅, countable_empty,
    fun x _ => second x⟩, by simp [h0], by simp [h0]⟩

private theorem hasDerivAt_ite_le {f g : ℝ → E} {f' g' : E} {c x : ℝ}
    (hf : x ≤ c → HasDerivAt f f' x) (hg : c ≤ x → HasDerivAt g g' x) (h0 : f c = g c)
    (h1 : x = c → f' = g') :
    HasDerivAt (fun y => if y ≤ c then f y else g y) (if x ≤ c then f' else g') x := by
  rcases lt_trichotomy x c with h | h | h
  · rw [ite_eq_left h.le]
    refine (hf h.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact ite_eq_left (le_of_lt hy)
  · subst h
    rw [ite_eq_left le_rfl]
    have hl : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) f' (Iic x) x :=
      (hf le_rfl).hasDerivWithinAt.congr (fun y hy => ite_eq_left hy) (ite_eq_left le_rfl)
    have hr : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) f' (Ici x) x := by
      rw [h1 rfl]
      refine (hg le_rfl).hasDerivWithinAt.congr (fun y hy => ?_) (by simp [h0])
      split_ifs with hyx
      · rw [le_antisymm hyx hy, h0]
      · rfl
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [ite_eq_right (not_le.2 h)]
    refine (hg h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact ite_eq_right (not_le.2 hy)

/-- Two solutions that agree with their derivatives at `c` can be joined there. -/
theorem IsSecondOrderSolution.glue {q p : ℝ → ℝ} {ψ φ η ξ : ℝ → E}
    (h : IsSecondOrderSolution q ψ φ) (h' : IsSecondOrderSolution p η ξ) {c : ℝ}
    (h0 : ψ c = η c) (h1 : φ c = ξ c) :
    IsSecondOrderSolution ((Iic c).piecewise q p) (fun x => if x ≤ c then ψ x else η x)
      fun x => if x ≤ c then φ x else ξ x := by
  obtain ⟨s, hs, he⟩ := h.equation
  obtain ⟨t, ht, he'⟩ := h'.equation
  refine ⟨fun x => hasDerivAt_ite_le (fun _ => h.hasDerivAt x) (fun _ => h'.hasDerivAt x) h0
      (fun hx => hx ▸ h1),
    h.continuous_deriv.if_le h'.continuous_deriv continuous_id continuous_const
      (fun x hx => by rw [show x = c from hx, h1]),
    s ∪ t ∪ {c}, (hs.union ht).union (countable_singleton c), fun x hx => ?_⟩
  rw [mem_union, mem_union, mem_singleton_iff, not_or, not_or] at hx
  obtain ⟨⟨hxs, hxt⟩, hxc⟩ := hx
  have key : (Iic c).piecewise q p x • (if x ≤ c then ψ x else η x)
      = if x ≤ c then q x • ψ x else p x • η x := by
    by_cases hx : x ≤ c
    · rw [piecewise_eq_of_mem _ _ _ (mem_Iic.2 hx), ite_eq_left hx, ite_eq_left hx]
    · rw [piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 (not_le.1 hx)), ite_eq_right hx,
        ite_eq_right hx]
  rw [key]
  exact hasDerivAt_ite_le (fun _ => he x hxs) (fun _ => he' x hxt) h1 (fun h => absurd h hxc)

/-- **Existence with a jump**: joining two coefficients for which solutions exist. -/
theorem HasSecondOrderSolutions.piecewise {q p : ℝ → ℝ} (hq : HasSecondOrderSolutions E q)
    (hp : HasSecondOrderSolutions E p) (c : ℝ) :
    HasSecondOrderSolutions E ((Iic c).piecewise q p) := by
  intro x₀ y z
  by_cases hx : x₀ ≤ c
  · obtain ⟨ψ, φ, h, h0, h1⟩ := hq x₀ y z
    obtain ⟨η, ξ, h', h0', h1'⟩ := hp c (ψ c) (φ c)
    exact ⟨_, _, h.glue h' h0'.symm h1'.symm, by simp [hx, h0], by simp [hx, h1]⟩
  · obtain ⟨η, ξ, h', h0', h1'⟩ := hp x₀ y z
    obtain ⟨ψ, φ, h, h0, h1⟩ := hq c (η c) (ξ c)
    exact ⟨_, _, h.glue h' h0 h1, by simp [hx, h0'], by simp [hx, h1']⟩

section Wronskian

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {q : ℝ → ℝ} {ψ φ η ξ : ℝ → A}

/-- **The Wronskian of two solutions is constant.** -/
theorem IsSecondOrderSolution.wronskian_eq (h : IsSecondOrderSolution q ψ φ)
    (h' : IsSecondOrderSolution q η ξ) (x y : ℝ) :
    ψ x * ξ x - φ x * η x = ψ y * ξ y - φ y * η y := by
  obtain ⟨s, hs, he⟩ := h.equation
  obtain ⟨t, ht, he'⟩ := h'.equation
  have key := integral_eq_of_hasDerivAt_off_countable (fun x => ψ x * ξ x - φ x * η x)
    (fun _ => 0) (a := y) (b := x) (hs.union ht)
    ((h.continuous.mul h'.continuous_deriv).sub
      (h.continuous_deriv.mul h'.continuous)).continuousOn
    (fun u hu => by
      have h1 := hu.2
      rw [mem_union, not_or] at h1
      refine (((h.hasDerivAt u).mul (he' u h1.2)).sub
        ((he u h1.1).mul (h'.hasDerivAt u))).congr_deriv ?_
      rw [mul_smul_comm, smul_mul_assoc]
      abel)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at key
  exact sub_eq_zero.1 key.symm

end Wronskian

end PhysicsMath.Mathematics
