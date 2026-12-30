module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The limit of the solutions of `(p φ')' + λ p φ = 0` at a singular end point

`p > 0` is continuous on `[x₁, 0)`, and `1/p` and `x ↦ (∫_{x₁}^x p)/p (x)` are integrable up to
`0`. Then every solution has a limit at `0`, and the two solutions of a complex normalized pair
cannot both tend to zero. Pure analysis; no physical assumption is used.

## Main definitions
- `IsFluxSolutionOn p lam I φ π`: `φ' = π/p` and `π' = -λ p φ`
- `IsFrozenCoefficient p x₁`: the integrability condition

## Main results
- `IsFluxSolutionOn.exists_tendsto`
- `two_thirds_le_of_tendsto`
- `IsFluxSolutionOn.exists_tendsto_ne_zero`: `φ π̄ - φ̄ π = i` implies a limit that is not zero
- `isFrozenCoefficient_rpow`: the condition holds for `p = C (-x)^(1 - 2ν)`, `ν > 0`
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ComplexConjugate Interval

namespace PhysicsMath.Mathematics

/-- `(φ, π)` solves `φ' = π/p`, `π' = -λ p φ` on `I`, that is, `(p φ')' + λ p φ = 0` with the flux
`π = p φ'`. -/
structure IsFluxSolutionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ → ℝ)
    (lam : ℝ) (I : Set ℝ) (φ π : ℝ → E) : Prop where
  /-- `φ' = π/p`. -/
  hasDerivAt : ∀ x ∈ I, HasDerivAt φ ((p x)⁻¹ • π x) x
  /-- `π' = -λ p φ`. -/
  hasDerivAt_flux : ∀ x ∈ I, HasDerivAt π (-(lam * p x) • φ x) x

/-- `p` is positive and continuous on `[x₁, 0)`, and `1/p` and `(∫_{x₁}^x p)/p` are integrable up
to `0`. -/
structure IsFrozenCoefficient (p : ℝ → ℝ) (x₁ : ℝ) : Prop where
  neg : x₁ < 0
  pos : ∀ x ∈ Ico x₁ 0, 0 < p x
  continuousOn : ContinuousOn p (Ico x₁ 0)
  integrable_inv : IntegrableOn (fun x => (p x)⁻¹) (Ioo x₁ 0)
  integrable_ratio : IntegrableOn (fun x => (∫ r in x₁..x, p r) / p x) (Ioo x₁ 0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ → ℝ} {lam x₁ : ℝ}
  {φ π : ℝ → E}

theorem IsFluxSolutionOn.mono {I J : Set ℝ} (h : IsFluxSolutionOn p lam I φ π) (hJ : J ⊆ I) :
    IsFluxSolutionOn p lam J φ π :=
  ⟨fun x hx => h.hasDerivAt x (hJ hx), fun x hx => h.hasDerivAt_flux x (hJ hx)⟩

theorem IsFluxSolutionOn.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ}
    (L : E →L[ℝ] F) (h : IsFluxSolutionOn p lam I φ π) :
    IsFluxSolutionOn p lam I (fun x => L (φ x)) fun x => L (π x) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [← map_smul]
    exact L.hasFDerivAt.comp_hasDerivAt x (h.hasDerivAt x hx)
  · rw [← map_smul]
    exact L.hasFDerivAt.comp_hasDerivAt x (h.hasDerivAt_flux x hx)

theorem IsFluxSolutionOn.sub {I : Set ℝ} {φ' π' : ℝ → E} (h : IsFluxSolutionOn p lam I φ π)
    (h' : IsFluxSolutionOn p lam I φ' π') :
    IsFluxSolutionOn p lam I (φ - φ') (π - π') := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [Pi.sub_apply, smul_sub]
    exact (h.hasDerivAt x hx).sub (h'.hasDerivAt x hx)
  · rw [Pi.sub_apply, smul_sub]
    exact (h.hasDerivAt_flux x hx).sub (h'.hasDerivAt_flux x hx)

theorem IsFluxSolutionOn.const_smul {I : Set ℝ} (h : IsFluxSolutionOn p lam I φ π) (c : ℝ) :
    IsFluxSolutionOn p lam I (fun x => c • φ x) fun x => c • π x :=
  h.map (c • ContinuousLinearMap.id ℝ E)

namespace IsFrozenCoefficient

variable {x₂ x : ℝ}

private theorem subset (hx₂ : x₂ ∈ Ico x₁ 0) (hx : x ∈ Ico x₂ 0) : Icc x₂ x ⊆ Ico x₁ 0 :=
  fun _ hy => ⟨hx₂.1.trans hy.1, hy.2.trans_lt hx.2⟩

private theorem intervalIntegrable_p (h : IsFrozenCoefficient p x₁) (hx₂ : x₂ ∈ Ico x₁ 0)
    (hx : x ∈ Ico x₂ 0) : IntervalIntegrable p volume x₂ x :=
  (h.continuousOn.mono (subset hx₂ hx)).intervalIntegrable_of_Icc hx.1

private theorem integral_nonneg (h : IsFrozenCoefficient p x₁) (hx₂ : x₂ ∈ Ico x₁ 0)
    (hx : x ∈ Ico x₂ 0) : 0 ≤ ∫ r in x₂..x, p r :=
  intervalIntegral.integral_nonneg hx.1 fun r hr => (h.pos r (subset hx₂ hx hr)).le

private theorem ratio_nonneg (h : IsFrozenCoefficient p x₁) (hx₂ : x₂ ∈ Ico x₁ 0)
    (hx : x ∈ Ioo x₂ 0) : 0 ≤ (∫ r in x₂..x, p r) / p x :=
  div_nonneg (h.integral_nonneg hx₂ ⟨hx.1.le, hx.2⟩) (h.pos x ⟨hx₂.1.trans hx.1.le, hx.2⟩).le

private theorem ratio_le (h : IsFrozenCoefficient p x₁) (hx₂ : x₂ ∈ Ico x₁ 0) (hx : x ∈ Ioo x₂ 0) :
    (∫ r in x₂..x, p r) / p x ≤ (∫ r in x₁..x, p r) / p x := by
  have hx₁ : x₁ ∈ Ico x₁ 0 := ⟨le_rfl, h.neg⟩
  have hx' : x ∈ Ico x₁ 0 := ⟨hx₂.1.trans hx.1.le, hx.2⟩
  refine div_le_div_of_nonneg_right ?_ (h.pos x hx').le
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable_p hx₁ hx₂)
    (h.intervalIntegrable_p hx₂ ⟨hx.1.le, hx.2⟩)]
  exact le_add_of_nonneg_left (h.integral_nonneg hx₁ hx₂)

private theorem integrable_ratio_at (h : IsFrozenCoefficient p x₁) (hx₂ : x₂ ∈ Ico x₁ 0) :
    IntegrableOn (fun x => (∫ r in x₂..x, p r) / p x) (Ioo x₂ 0) := by
  have hsub : Ioo x₂ 0 ⊆ Ico x₁ 0 := fun y hy => ⟨hx₂.1.trans hy.1.le, hy.2⟩
  refine (h.integrable_ratio.mono_set (Ioo_subset_Ioo_left hx₂.1)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.div (fun y hy => ?_) (h.continuousOn.mono hsub) fun y hy =>
      (h.pos y (hsub hy)).ne'
    -- the primitive is differentiable inside the interval
    have hy' : y ∈ Ico x₂ 0 := ⟨hy.1.le, hy.2⟩
    have hcont : ContinuousAt p y :=
      h.continuousOn.continuousAt (Ico_mem_nhds (hx₂.1.trans_lt hy.1) hy.2)
    have hm : StronglyMeasurableAtFilter p (𝓝 y) volume :=
      (h.continuousOn.mono fun z (hz : z ∈ Ioo x₁ 0) => ⟨hz.1.le, hz.2⟩).stronglyMeasurableAtFilter
        isOpen_Ioo y ⟨hx₂.1.trans_lt hy.1, hy.2⟩
    exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable_p hx₂ hy') hm
      hcont).continuousAt.continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (h.ratio_nonneg hx₂ hy)]
    exact h.ratio_le hx₂ hy

/-- The starting point can be chosen so close to `0` that `λ ∫ (∫ p)/p ≤ ¼`. -/
private theorem exists_start (h : IsFrozenCoefficient p x₁) (lam : ℝ) :
    ∃ x₂ ∈ Ico x₁ 0, |lam| * ∫ x in Ioo x₂ 0, (∫ r in x₂..x, p r) / p x ≤ 1 / 4 := by
  set F := fun x => (∫ r in x₁..x, p r) / p x with hF
  have hF0 : IntervalIntegrable F volume x₁ 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h.neg.le).2 h.integrable_ratio
  have hc := intervalIntegral.continuousOn_primitive_interval_left
    (μ := volume) (f := F) (a := x₁) (b := 0)
    ((intervalIntegrable_iff' (by finiteness)).1 hF0)
  have h0 : Tendsto (fun x => |lam| * ∫ t in x..0, F t) (𝓝[Ico x₁ 0] 0) (𝓝 0) := by
    have := (hc 0 right_mem_uIcc).tendsto
    rw [intervalIntegral.integral_same, uIcc_of_le h.neg.le] at this
    simpa using (this.mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)).const_mul |lam|
  have hne : (𝓝[Ico x₁ 0] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT h.neg]
    infer_instance
  obtain ⟨x₂, hlt, hx₂⟩ := ((h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
    self_mem_nhdsWithin).exists
  refine ⟨x₂, hx₂, le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hlt.le⟩
  have hint : IntegrableOn F (Ioo x₂ 0) := h.integrable_ratio.mono_set (Ioo_subset_Ioo_left hx₂.1)
  rw [intervalIntegral.integral_of_le hx₂.2.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_on (h.integrable_ratio_at hx₂) hint measurableSet_Ioo
    fun x hx => h.ratio_le hx₂ hx

theorem congr {p' : ℝ → ℝ} (h : IsFrozenCoefficient p x₁) (he : EqOn p p' (Ico x₁ 0)) :
    IsFrozenCoefficient p' x₁ := by
  have he' : EqOn p p' (Ioo x₁ 0) := he.mono Ioo_subset_Ico_self
  refine ⟨h.neg, fun x hx => he hx ▸ h.pos x hx, h.continuousOn.congr he.symm,
    h.integrable_inv.congr_fun (fun x hx => congrArg (fun t => t⁻¹) (he' hx)) measurableSet_Ioo,
    h.integrable_ratio.congr_fun (fun x hx => ?_) measurableSet_Ioo⟩
  have hi : ∫ r in x₁..x, p r = ∫ r in x₁..x, p' r := by
    refine intervalIntegral.integral_congr fun r hr => he ?_
    rw [uIcc_of_le hx.1.le] at hr
    exact ⟨hr.1, hr.2.trans_lt hx.2⟩
  simp only [hi, he' hx]

end IsFrozenCoefficient

namespace IsFluxSolutionOn

variable [CompleteSpace E]

/-- The integral form of the two equations. -/
private theorem estimates (h : IsFluxSolutionOn p lam (Ico x₁ 0) φ π)
    (hp : IsFrozenCoefficient p x₁) {x₂ x M : ℝ} (hx₂ : x₂ ∈ Ico x₁ 0) (hx : x ∈ Ico x₂ 0)
    (hM : ∀ r ∈ Icc x₂ x, ‖φ r‖ ≤ M) :
    (∀ r ∈ Icc x₂ x, ‖(p r)⁻¹ • π r‖
        ≤ ‖π x₂‖ * (p r)⁻¹ + |lam| * M * ((∫ t in x₂..r, p t) / p r)) ∧
      IntervalIntegrable (fun r => (p r)⁻¹ • π r) volume x₂ x ∧
      ∫ r in x₂..x, (p r)⁻¹ • π r = φ x - φ x₂ := by
  have hsub := IsFrozenCoefficient.subset hx₂ hx
  have hφc : ContinuousOn φ (Icc x₂ x) := fun r hr =>
    (h.hasDerivAt r (hsub hr)).continuousAt.continuousWithinAt
  have hπc : ContinuousOn π (Icc x₂ x) := fun r hr =>
    (h.hasDerivAt_flux r (hsub hr)).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun r => (p r)⁻¹ • π r) (Icc x₂ x) :=
    ((hp.continuousOn.mono hsub).inv₀ fun r hr => (hp.pos r (hsub hr)).ne').smul hπc
  refine ⟨fun r hr => ?_, hcont.intervalIntegrable_of_Icc hx.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => h.hasDerivAt r (hsub (uIcc_of_le hx.1 ▸ hr)))
      (hcont.intervalIntegrable_of_Icc hx.1)⟩
  have hr' : r ∈ Ico x₂ 0 := ⟨hr.1, hr.2.trans_lt hx.2⟩
  have hpr : 0 < p r := hp.pos r (hsub hr)
  have hsub' : Icc x₂ r ⊆ Icc x₂ x := Icc_subset_Icc_right hr.2
  have hpi := hp.intervalIntegrable_p hx₂ hr'
  have hint : IntervalIntegrable (fun t => -(lam * p t) • φ t) volume x₂ r := by
    refine ((continuousOn_const.mul (hp.continuousOn.mono (hsub'.trans hsub))).neg.smul
      (hφc.mono hsub')).intervalIntegrable_of_Icc hr.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => h.hasDerivAt_flux t (hsub (hsub' (uIcc_of_le hr.1 ▸ ht)))) hint
  have hbound : ‖π r - π x₂‖ ≤ |lam| * M * ∫ t in x₂..r, p t := by
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hr.1 (Eventually.of_forall fun t ht => ?_)
      (hpi.const_mul _)
    have ht' := hsub' (Ioc_subset_Icc_self ht)
    have hpt := (hp.pos t (hsub ht')).le
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpt]
    exact (mul_le_mul_of_nonneg_left (hM t ht') (mul_nonneg (abs_nonneg lam) hpt)).trans_eq
      (mul_right_comm _ _ _)
  have hπ : ‖π r‖ ≤ ‖π x₂‖ + |lam| * M * ∫ t in x₂..r, p t :=
    (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl hbound)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hpr.le]
  refine (mul_le_mul_of_nonneg_left hπ (inv_nonneg.2 hpr.le)).trans_eq ?_
  ring

/-- Beyond a suitable starting point the change of `φ` is controlled by its own size. -/
private theorem norm_sub_le (h : IsFluxSolutionOn p lam (Ico x₁ 0) φ π)
    (hp : IsFrozenCoefficient p x₁) {x₂ x M : ℝ} (hx₂ : x₂ ∈ Ico x₁ 0) (hx : x ∈ Ico x₂ 0)
    (hM : ∀ r ∈ Icc x₂ x, ‖φ r‖ ≤ M) (hM0 : 0 ≤ M)
    (hs : |lam| * ∫ x in Ioo x₂ 0, (∫ r in x₂..x, p r) / p x ≤ 1 / 4) :
    ‖φ x - φ x₂‖ ≤ ‖π x₂‖ * (∫ x in Ioo x₂ 0, (p x)⁻¹) + M / 4 := by
  obtain ⟨hb, -, hftc⟩ := h.estimates hp hx₂ hx hM
  have i1 : IntegrableOn (fun x => (p x)⁻¹) (Ioo x₂ 0) :=
    hp.integrable_inv.mono_set (Ioo_subset_Ioo_left hx₂.1)
  have i2 := hp.integrable_ratio_at hx₂
  set g := fun r => ‖π x₂‖ * (p r)⁻¹ + |lam| * M * ((∫ t in x₂..r, p t) / p r) with hg
  have ig : IntegrableOn g (Ioo x₂ 0) := (i1.const_mul _).add (i2.const_mul _)
  have hsub : Ioo x₂ x ⊆ Ioo x₂ 0 := Ioo_subset_Ioo_right hx.2.le
  have igx : IntervalIntegrable g volume x₂ x :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).2 (ig.mono_set hsub)
  have h1 : ‖φ x - φ x₂‖ ≤ ∫ r in x₂..x, g r := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_of_norm_le hx.1
      (Eventually.of_forall fun r hr => hb r (Ioc_subset_Icc_self hr)) igx
  have h2 : ∫ r in x₂..x, g r ≤ ∫ r in Ioo x₂ 0, g r := by
    rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_set ig ?_ (Eventually.of_forall fun y hy => hsub hy)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact add_nonneg (mul_nonneg (norm_nonneg _)
      (inv_nonneg.2 (hp.pos r ⟨hx₂.1.trans hr.1.le, hr.2⟩).le))
      (mul_nonneg (mul_nonneg (abs_nonneg _) hM0) (hp.ratio_nonneg hx₂ hr))
  have h3 : ∫ r in Ioo x₂ 0, g r = ‖π x₂‖ * (∫ x in Ioo x₂ 0, (p x)⁻¹)
      + |lam| * M * ∫ x in Ioo x₂ 0, (∫ r in x₂..x, p r) / p x := by
    rw [hg, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul]
  have h4 := mul_le_mul_of_nonneg_left hs hM0
  linarith [h1.trans (h2.trans_eq h3)]

/-- The largest value of `‖φ‖` on `[x₂, x]`. -/
private theorem bound (h : IsFluxSolutionOn p lam (Ico x₁ 0) φ π)
    (hp : IsFrozenCoefficient p x₁) {x₂ x : ℝ} (hx₂ : x₂ ∈ Ico x₁ 0) (hx : x ∈ Ico x₂ 0)
    (hs : |lam| * ∫ x in Ioo x₂ 0, (∫ r in x₂..x, p r) / p x ≤ 1 / 4) :
    ∀ r ∈ Icc x₂ x,
      ‖φ r‖ ≤ 4 / 3 * (‖φ x₂‖ + ‖π x₂‖ * ∫ x in Ioo x₂ 0, (p x)⁻¹) := by
  have hsub := IsFrozenCoefficient.subset hx₂ hx
  have hφc : ContinuousOn φ (Icc x₂ x) := fun r hr =>
    (h.hasDerivAt r (hsub hr)).continuousAt.continuousWithinAt
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hx.1) hφc.norm
  have hm' : m ∈ Ico x₂ 0 := ⟨hm.1, hm.2.trans_lt hx.2⟩
  have key := h.norm_sub_le hp hx₂ hm' (M := ‖φ m‖)
    (fun r hr => hmax ⟨hr.1, hr.2.trans hm.2⟩) (norm_nonneg _) hs
  intro r hr
  have h1 := norm_le_norm_add_norm_sub' (φ m) (φ x₂)
  have h2 : ‖φ r‖ ≤ ‖φ m‖ := hmax hr
  linarith

/-- **Every solution has a limit** at the singular end point. -/
theorem exists_tendsto (h : IsFluxSolutionOn p lam (Ico x₁ 0) φ π)
    (hp : IsFrozenCoefficient p x₁) : ∃ L, Tendsto φ (𝓝[<] 0) (𝓝 L) := by
  obtain ⟨x₂, hx₂, hs⟩ := hp.exists_start lam
  set M := 4 / 3 * (‖φ x₂‖ + ‖π x₂‖ * ∫ x in Ioo x₂ 0, (p x)⁻¹) with hMdef
  have hM : ∀ x ∈ Ico x₂ 0, ‖φ x‖ ≤ M := fun x hx =>
    h.bound hp hx₂ hx hs x ⟨hx.1, le_rfl⟩
  set g := fun r => ‖π x₂‖ * (p r)⁻¹ + |lam| * M * ((∫ t in x₂..r, p t) / p r) with hg
  have ig : IntegrableOn g (Ioo x₂ 0) :=
    ((hp.integrable_inv.mono_set (Ioo_subset_Ioo_left hx₂.1)).const_mul _).add
      ((hp.integrable_ratio_at hx₂).const_mul _)
  have hd : IntegrableOn (fun r => (p r)⁻¹ • π r) (Ioo x₂ 0) := by
    have hsub : Ioo x₂ 0 ⊆ Ico x₁ 0 := fun y hy => ⟨hx₂.1.trans hy.1.le, hy.2⟩
    refine ig.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) ?_
    · exact ((hp.continuousOn.mono hsub).inv₀ fun r hr => (hp.pos r (hsub hr)).ne').smul
        fun r hr => (h.hasDerivAt_flux r (hsub hr)).continuousAt.continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr' : r ∈ Ico x₂ 0 := ⟨hr.1.le, hr.2⟩
      exact (h.estimates hp hx₂ hr' fun t ht => hM t ⟨ht.1, ht.2.trans_lt hr.2⟩).1 r
        ⟨hr'.1, le_rfl⟩
  have hd' : IntervalIntegrable (fun r => (p r)⁻¹ • π r) volume x₂ 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₂.2.le).2 hd
  refine ⟨φ x₂ + ∫ r in x₂..0, (p r)⁻¹ • π r, ?_⟩
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    ((intervalIntegrable_iff' (by finiteness)).1 hd')
  have h0 : Tendsto (fun x => φ x₂ + ∫ r in x₂..x, (p r)⁻¹ • π r) (𝓝[Ico x₂ 0] 0)
      (𝓝 (φ x₂ + ∫ r in x₂..0, (p r)⁻¹ • π r)) := by
    have := (hc 0 right_mem_uIcc).tendsto
    rw [uIcc_of_le hx₂.2.le] at this
    exact (this.mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)).const_add _
  rw [nhdsWithin_Ico_eq_nhdsLT hx₂.2] at h0
  refine h0.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hx₂.2] with x hx
  rw [(h.estimates hp hx₂ hx (M := M) fun t ht => hM t ⟨ht.1, ht.2.trans_lt hx.2⟩).2.2,
    add_sub_cancel]

/-- The solution with `φ = 1` and `π = 0` at a suitable point stays above `2/3`. -/
private theorem two_thirds_le {φ π : ℝ → ℝ} (h : IsFluxSolutionOn p lam (Ico x₁ 0) φ π)
    (hp : IsFrozenCoefficient p x₁) {x₂ x : ℝ} (hx₂ : x₂ ∈ Ico x₁ 0) (hx : x ∈ Ico x₂ 0)
    (hs : |lam| * ∫ x in Ioo x₂ 0, (∫ r in x₂..x, p r) / p x ≤ 1 / 4) (h1 : φ x₂ = 1)
    (h0 : π x₂ = 0) : 2 / 3 ≤ φ x := by
  have hM := h.bound hp hx₂ hx hs
  rw [h1, h0, norm_one, norm_zero, zero_mul, add_zero, mul_one] at hM
  have := h.norm_sub_le hp hx₂ hx hM (by norm_num) hs
  rw [h1, h0, norm_zero, zero_mul, zero_add, Real.norm_eq_abs] at this
  have := (abs_le.1 this).1
  linarith

/-- **The limit of the solution with `φ = 1` and `π = 0` at a point close enough to `0`**, in the
sense that `|λ| ∫_{x₂}^0 (∫_{x₂}^x p)/p ≤ 1/4`, is at least `2/3`. -/
theorem two_thirds_le_of_tendsto {φ π : ℝ → ℝ} (h : IsFluxSolutionOn p lam (Ico x₁ 0) φ π)
    (hp : IsFrozenCoefficient p x₁) {x₂ L : ℝ} (hx₂ : x₂ ∈ Ico x₁ 0)
    (hs : |lam| * ∫ x in Ioo x₂ 0, (∫ r in x₂..x, p r) / p x ≤ 1 / 4) (h1 : φ x₂ = 1)
    (h0 : π x₂ = 0) (hL : Tendsto φ (𝓝[<] 0) (𝓝 L)) : 2 / 3 ≤ L := by
  refine ge_of_tendsto hL ?_
  filter_upwards [Ico_mem_nhdsLT hx₂.2] with x hx
  exact two_thirds_le h hp hx₂ hx hs h1 h0

/-- **The limit of a normalized complex solution is not zero**: if `φ π̄ - φ̄ π = i` then real and
imaginary part span all real solutions, so they cannot both tend to zero. -/
theorem exists_tendsto_ne_zero {φ π : ℝ → ℂ} (h : IsFluxSolutionOn p lam (Ico x₁ 0) φ π)
    (hp : IsFrozenCoefficient p x₁)
    (hW : φ x₁ * conj (π x₁) - conj (φ x₁) * π x₁ = Complex.I) :
    ∃ L ≠ 0, Tendsto φ (𝓝[<] 0) (𝓝 L) := by
  obtain ⟨L, hL⟩ := h.exists_tendsto hp
  refine ⟨L, fun hL0 => ?_, hL⟩
  have hf := h.map Complex.reCLM
  have hg := h.map Complex.imCLM
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hf hg
  -- the real Wronskian is constant
  set W := fun x => (φ x).im * (π x).re - (φ x).re * (π x).im with hWdef
  have hW1 : W x₁ = 1 / 2 := by
    have := congrArg Complex.im hW
    simp [Complex.mul_im] at this
    simp only [hWdef]
    linarith
  obtain ⟨x₂, hx₂, hs⟩ := hp.exists_start lam
  have hW2 : W x₂ = 1 / 2 := by
    have hd : ∀ x ∈ Icc x₁ x₂, HasDerivAt W 0 x := by
      intro x hx
      have hx' : x ∈ Ico x₁ 0 := ⟨hx.1, hx.2.trans_lt hx₂.2⟩
      refine (((hg.hasDerivAt x hx').mul (hf.hasDerivAt_flux x hx')).sub
        ((hf.hasDerivAt x hx').mul (hg.hasDerivAt_flux x hx'))).congr_deriv ?_
      simp only [smul_eq_mul]
      ring
    rw [← hW1]
    exact constant_of_has_deriv_right_zero
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt) x₂ ⟨hx₂.1, le_rfl⟩
  -- the combination with `φ = 1`, `π = 0` at `x₂`
  have hh := (hg.const_smul (2 * (π x₂).re)).sub (hf.const_smul (2 * (π x₂).im))
  have h23 : ∀ x ∈ Ico x₂ 0,
      2 / 3 ≤ 2 * (π x₂).re * (φ x).im - 2 * (π x₂).im * (φ x).re := by
    intro x hx
    refine hh.two_thirds_le hp hx₂ hx hs ?_ ?_
    · simp only [Pi.sub_apply, smul_eq_mul]
      simp only [hWdef] at hW2
      linear_combination 2 * hW2
    · simp only [Pi.sub_apply, smul_eq_mul]
      ring
  have hlim : Tendsto (fun x => 2 * (π x₂).re * (φ x).im - 2 * (π x₂).im * (φ x).re) (𝓝[<] 0)
      (𝓝 (2 * (π x₂).re * L.im - 2 * (π x₂).im * L.re)) :=
    (((Complex.continuous_im.tendsto _).comp hL).const_mul _).sub
      (((Complex.continuous_re.tendsto _).comp hL).const_mul _)
  have := ge_of_tendsto hlim (b := 2 / 3) (by
    filter_upwards [Ico_mem_nhdsLT hx₂.2] with x hx using h23 x hx)
  rw [hL0, Complex.zero_im, Complex.zero_re, mul_zero, mul_zero, sub_zero] at this
  norm_num at this

end IsFluxSolutionOn

/-- The condition holds for `p = C (-x)^(1 - 2ν)` with `C > 0` and `ν > 0`. -/
theorem isFrozenCoefficient_rpow {C ν x₁ : ℝ} (hC : 0 < C) (hν : 0 < ν) (hx₁ : x₁ < 0) :
    IsFrozenCoefficient (fun x => C * (-x) ^ (1 - 2 * ν)) x₁ := by
  have hpos : ∀ x < 0, 0 < C * (-x) ^ (1 - 2 * ν) := fun x hx =>
    mul_pos hC (Real.rpow_pos_of_pos (neg_pos.2 hx) _)
  have hcont : ContinuousOn (fun x : ℝ => C * (-x) ^ (1 - 2 * ν)) (Iio 0) :=
    continuousOn_const.mul (continuous_neg.continuousOn.rpow_const fun x hx =>
      Or.inl (neg_pos.2 hx).ne')
  have hinv : ∀ x < 0, (C * (-x) ^ (1 - 2 * ν))⁻¹ = C⁻¹ * (-x) ^ (2 * ν - 1) := fun x hx => by
    rw [mul_inv, ← Real.rpow_neg (neg_pos.2 hx).le, neg_sub]
  have hint : IntegrableOn (fun x : ℝ => (-x) ^ (2 * ν - 1)) (Ioo x₁ 0) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := -x₁)
      (r := 2 * ν - 1) (by linarith)).comp_mul_left (c := -1)
    simp only [neg_one_mul, div_neg, div_one, neg_neg, neg_zero] at h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁.le).1 h.symm
  have hinvint : IntegrableOn (fun x => (C * (-x) ^ (1 - 2 * ν))⁻¹) (Ioo x₁ 0) :=
    IntegrableOn.congr_fun (hint.const_mul C⁻¹) (fun x hx => (hinv x hx.2).symm)
      measurableSet_Ioo
  refine ⟨hx₁, fun x hx => hpos x hx.2, hcont.mono Ico_subset_Iio_self, hinvint, ?_⟩
  -- `(-x)^(2ν-1) ∫ (-r)^(1-2ν)` is bounded by `(x - x₁) (1 + (-x₁)^(1-2ν) (-x)^(2ν-1))`
  set D := (-x₁) ^ (1 - 2 * ν) with hD
  have hD0 : 0 ≤ D := Real.rpow_nonneg (neg_pos.2 hx₁).le _
  have hbound : IntegrableOn (fun x : ℝ => -x₁ * (1 + D * (-x) ^ (2 * ν - 1))) (Ioo x₁ 0) :=
    ((integrableOn_const (by simp)).add (hint.const_mul D)).const_mul _
  refine hbound.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hii : ∀ x ∈ Ioo x₁ 0, IntervalIntegrable (fun r => C * (-r) ^ (1 - 2 * ν)) volume x₁ x :=
      fun x hx => (hcont.mono fun r hr => lt_of_le_of_lt (uIcc_of_le hx.1.le ▸ hr).2
        hx.2).intervalIntegrable
    refine ContinuousOn.div (fun x hx => ?_) (hcont.mono Ioo_subset_Iio_self)
      fun x hx => (hpos x hx.2).ne'
    exact (intervalIntegral.integral_hasDerivAt_right (hii x hx)
      (hcont.stronglyMeasurableAtFilter isOpen_Iio x hx.2)
      (hcont.continuousAt (Iio_mem_nhds hx.2))).continuousAt.continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < -x := neg_pos.2 hx.2
    set E := (-x) ^ (2 * ν - 1) with hE
    have hE0 : 0 ≤ E := Real.rpow_nonneg hx0.le _
    have hEinv : (-x) ^ (1 - 2 * ν) * E = 1 := by
      rw [hE, ← Real.rpow_add hx0, show 1 - 2 * ν + (2 * ν - 1) = 0 by ring, Real.rpow_zero]
    -- on `[x₁, x]` the integrand is at most its larger end value
    have hle : ∀ r ∈ Icc x₁ x, (-r) ^ (1 - 2 * ν) ≤ (-x) ^ (1 - 2 * ν) + D := by
      intro r hr
      have hr0 : 0 < -r := neg_pos.2 (hr.2.trans_lt hx.2)
      rcases le_total (1 - 2 * ν) 0 with hs | hs
      · exact (Real.rpow_le_rpow_of_nonpos hx0 (neg_le_neg hr.2) hs).trans
          (le_add_of_nonneg_right hD0)
      · exact (Real.rpow_le_rpow hr0.le (neg_le_neg hr.1) hs).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg hx0.le _))
    have hsub : uIcc x₁ x ⊆ Iio 0 := fun r hr =>
      lt_of_le_of_lt (uIcc_of_le hx.1.le ▸ hr).2 hx.2
    have hii : IntervalIntegrable (fun r : ℝ => (-r) ^ (1 - 2 * ν)) volume x₁ x :=
      (continuous_neg.continuousOn.rpow_const fun r hr =>
        Or.inl (neg_pos.2 (hsub hr)).ne').intervalIntegrable
    have hI : ∫ r in x₁..x, (-r) ^ (1 - 2 * ν) ≤ (x - x₁) * ((-x) ^ (1 - 2 * ν) + D) := by
      have := intervalIntegral.integral_mono_on hx.1.le hii intervalIntegrable_const hle
      rwa [intervalIntegral.integral_const, smul_eq_mul] at this
    have hI0 : 0 ≤ ∫ r in x₁..x, (-r) ^ (1 - 2 * ν) :=
      intervalIntegral.integral_nonneg hx.1.le fun r hr =>
        Real.rpow_nonneg (neg_pos.2 (hr.2.trans_lt hx.2)).le _
    have e : (∫ r in x₁..x, C * (-r) ^ (1 - 2 * ν)) / (C * (-x) ^ (1 - 2 * ν))
        = (∫ r in x₁..x, (-r) ^ (1 - 2 * ν)) * E := by
      rw [intervalIntegral.integral_const_mul, div_eq_mul_inv, hinv x hx.2]
      have := hC.ne'
      field_simp
      rw [hE]
    rw [e, Real.norm_of_nonneg (mul_nonneg hI0 hE0)]
    calc (∫ r in x₁..x, (-r) ^ (1 - 2 * ν)) * E
        ≤ (x - x₁) * ((-x) ^ (1 - 2 * ν) + D) * E := mul_le_mul_of_nonneg_right hI hE0
      _ = (x - x₁) * (1 + D * E) := by rw [mul_assoc, add_mul, hEinv]
      _ ≤ -x₁ * (1 + D * E) :=
          mul_le_mul_of_nonneg_right (by linarith [hx.2])
            (add_nonneg zero_le_one (mul_nonneg hD0 hE0))

end PhysicsMath.Mathematics
