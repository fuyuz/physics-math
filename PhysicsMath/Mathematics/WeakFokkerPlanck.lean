module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import PhysicsMath.Mathematics.ItoMean

/-!
# From the weak form of a second-order evolution equation to the pointwise one

A family of measures `μ_t` with `d/dt ∫ φ dμ_t = ∫ 𝓛φ dμ_t`, `𝓛φ = Dφ(b) + ½ ∑ⱼ D²φ(cⱼ, cⱼ)`,
solves the equation in the weak sense. If `μ_t` has a density `p(t, ·)` that is continuously
differentiable in `t` and twice in the space variable, and `b` is continuously differentiable, then
`∂ₜp = 𝓛*p = -(Dp(b) + p div b) + ½ ∑ⱼ D²p(cⱼ, cⱼ)` pointwise. Pure analysis; no physical
assumption is used.

## Main definitions
- `secondOrderOperator b c`: `𝓛`
- `secondOrderAdjoint b c`: `𝓛*`
- `IsWeakSolution b c μ`: the weak form

## Main results
- `integral_secondOrderOperator_mul`: `∫ (𝓛φ) p = ∫ φ 𝓛*p`
- `IsWeakSolution.hasDerivAt_density`: the pointwise equation for a regular density
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {b : E → E}
  {c : Fin k → E} {φ p : E → ℝ}

/-- `𝓛φ = Dφ(b) + ½ ∑ⱼ D²φ(cⱼ, cⱼ)`. -/
noncomputable def secondOrderOperator (b : E → E) (c : Fin k → E) (φ : E → ℝ) (y : E) : ℝ :=
  fderiv ℝ φ y (b y) + 1 / 2 * ∑ j, fderiv ℝ (fderiv ℝ φ) y (c j) (c j)

/-- The formal adjoint `𝓛*p = -(Dp(b) + p div b) + ½ ∑ⱼ D²p(cⱼ, cⱼ)`; the divergence of `b` is the
trace of its derivative. -/
noncomputable def secondOrderAdjoint (b : E → E) (c : Fin k → E) (p : E → ℝ) (y : E) : ℝ :=
  -(fderiv ℝ p y (b y) + p y * LinearMap.trace ℝ E (fderiv ℝ b y : E →ₗ[ℝ] E))
    + 1 / 2 * ∑ j, fderiv ℝ (fderiv ℝ p) y (c j) (c j)

theorem noiseGenerator_eq_secondOrderOperator (b : E → E) (L : (Fin k → ℝ) →L[ℝ] E)
    (φ : E → ℝ) : noiseGenerator b L φ = secondOrderOperator b (fun j => L (Pi.single j 1)) φ :=
  rfl

/-- **The weak form** of `∂ₜμ = 𝓛*μ`: `d/dt ∫ φ dμ_t = ∫ 𝓛φ dμ_t` for every `t > 0` and every `φ`
that is `C²` with compact support. -/
def IsWeakSolution [MeasurableSpace E] (b : E → E) (c : Fin k → E) (μ : ℝ → Measure E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∀ t, 0 < t →
    HasDerivAt (fun s => ∫ y, φ y ∂μ s) (∫ y, secondOrderOperator b c φ y ∂μ t) t

theorem continuous_trace_fderiv [FiniteDimensional ℝ E] (hb : ContDiff ℝ 1 b) :
    Continuous fun y => LinearMap.trace ℝ E (fderiv ℝ b y : E →ₗ[ℝ] E) := by
  have h : Continuous (fderiv ℝ b) := hb.continuous_fderiv one_ne_zero
  have := ((LinearMap.trace ℝ E).comp
    (ContinuousLinearMap.coeLM (R := ℝ) (M := E) (N₃ := E) ℝ)).continuous_of_finiteDimensional
  exact this.comp h

theorem continuous_secondOrderAdjoint [FiniteDimensional ℝ E] (hb : ContDiff ℝ 1 b)
    (hp : ContDiff ℝ 2 p) : Continuous (secondOrderAdjoint b c p) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ p) := hp.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ p)) := h1.continuous_fderiv one_ne_zero
  refine ((h1.continuous.clm_apply hb.continuous).add
    (hp.continuous.mul (continuous_trace_fderiv hb))).neg.add
    (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_))
  exact (h2.clm_apply continuous_const).clm_apply continuous_const

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- Integration by parts in the direction `u`, for `f` with compact support. -/
theorem integral_fderiv_mul_eq_neg {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (u : E) :
    ∫ y, fderiv ℝ f y u * g y ∂μ = -∫ y, f y * fderiv ℝ g y u ∂μ := by
  have hf' : Continuous fun y => fderiv ℝ f y u :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg' : Continuous fun y => fderiv ℝ g y u :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := f) (g := g) (v := u)
    ((hf'.mul hg.continuous).integrable_of_hasCompactSupport (hfc.fderiv_apply ℝ u).mul_right)
    ((hf.continuous.mul hg').integrable_of_hasCompactSupport hfc.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)
  rw [h, neg_neg]

/-- The first-order term: `∫ Dφ(b) p = -∫ φ (Dp(b) + p div b)`. -/
theorem integral_fderiv_apply_mul (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hb : ContDiff ℝ 1 b) (hp : ContDiff ℝ 1 p) :
    ∫ y, fderiv ℝ φ y (b y) * p y ∂μ
      = -∫ y, φ y * (fderiv ℝ p y (b y)
        + p y * LinearMap.trace ℝ E (fderiv ℝ b y : E →ₗ[ℝ] E)) ∂μ := by
  set B := Module.finBasis ℝ E with hB
  set coord : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (B.coord i) with hcoord
  set g : Fin (Module.finrank ℝ E) → E → ℝ := fun i y => coord i (b y) * p y with hg
  have hgd : ∀ i, ContDiff ℝ 1 (g i) := fun i => ((coord i).contDiff.comp hb).mul hp
  have hφ' : ∀ u : E, Continuous fun y => fderiv ℝ φ y u := fun u =>
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsum : ∀ y v, ∑ i, coord i v * fderiv ℝ φ y (B i) = fderiv ℝ φ y v := by
    intro y v
    conv_rhs => rw [← B.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  have h1 : ∀ y, fderiv ℝ φ y (b y) * p y = ∑ i, fderiv ℝ φ y (B i) * g i y := by
    intro y
    rw [← hsum y (b y), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [hg]; ring
  have hdg : ∀ i y, fderiv ℝ (g i) y (B i)
      = coord i (b y) * fderiv ℝ p y (B i) + p y * coord i (fderiv ℝ b y (B i)) := by
    intro i y
    have h2 : HasFDerivAt (fun y => coord i (b y)) ((coord i).comp (fderiv ℝ b y)) y :=
      (coord i).hasFDerivAt.comp y (hb.differentiable one_ne_zero y).hasFDerivAt
    have h3 := h2.mul (hp.differentiable one_ne_zero y).hasFDerivAt
    rw [show g i = (fun y => coord i (b y)) * p from rfl, h3.fderiv]
    simp
  have h4 : ∀ y, ∑ i, fderiv ℝ (g i) y (B i)
      = fderiv ℝ p y (b y) + p y * LinearMap.trace ℝ E (fderiv ℝ b y : E →ₗ[ℝ] E) := by
    intro y
    simp only [hdg, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · conv_rhs => rw [← B.sum_repr (b y)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
    · rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
        rfl
  have i1 : ∀ i, Integrable (fun y => fderiv ℝ φ y (B i) * g i y) μ := fun i =>
    ((hφ' _).mul (hgd i).continuous).integrable_of_hasCompactSupport
      (hφc.fderiv_apply ℝ _).mul_right
  have i2 : ∀ i, Integrable (fun y => φ y * fderiv ℝ (g i) y (B i)) μ := fun i =>
    (hφ.continuous.mul (((hgd i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hφc.mul_right
  simp only [h1, ← h4, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_fderiv_mul_eq_neg μ hφ hφc (hgd i) _

/-- The second-order term: `∫ D²φ(u, u) p = ∫ φ D²p(u, u)`. -/
theorem integral_fderiv_fderiv_apply_mul (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hp : ContDiff ℝ 2 p) (u : E) :
    ∫ y, fderiv ℝ (fderiv ℝ φ) y u u * p y ∂μ = ∫ y, φ y * fderiv ℝ (fderiv ℝ p) y u u ∂μ := by
  have key : ∀ f : E → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 1 (fun y => fderiv ℝ f y u) ∧
      ∀ y, fderiv ℝ (fun y => fderiv ℝ f y u) y u = fderiv ℝ (fderiv ℝ f) y u u := by
    intro f hf
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    refine ⟨h1.clm_apply contDiff_const, fun y => ?_⟩
    rw [fderiv_clm_apply (h1.differentiable one_ne_zero y) (differentiableAt_const u)]
    simp
  obtain ⟨hφ1, hφ2⟩ := key φ hφ
  obtain ⟨hp1, hp2⟩ := key p hp
  have a := integral_fderiv_mul_eq_neg μ hφ1 (hφc.fderiv_apply ℝ u)
    (hp.of_le one_le_two) u
  have c := integral_fderiv_mul_eq_neg μ (hφ.of_le one_le_two) hφc hp1 u
  simp only [hφ2] at a
  simp only [hp2] at c
  rw [a, c, neg_neg]

/-- **The adjoint**: `∫ (𝓛φ) p = ∫ φ 𝓛*p`. -/
theorem integral_secondOrderOperator_mul (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hb : ContDiff ℝ 1 b) (hp : ContDiff ℝ 2 p) :
    ∫ y, secondOrderOperator b c φ y * p y ∂μ = ∫ y, φ y * secondOrderAdjoint b c p y ∂μ := by
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hp1 : ContDiff ℝ 1 (fderiv ℝ p) := hp.fderiv_right (by norm_num)
  have hφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := hφ1.continuous_fderiv one_ne_zero
  have hp2 : Continuous (fderiv ℝ (fderiv ℝ p)) := hp1.continuous_fderiv one_ne_zero
  have hDD : HasCompactSupport (fderiv ℝ φ) := hφc.fderiv ℝ
  have i1 : Integrable (fun y => fderiv ℝ φ y (b y) * p y) μ := by
    refine ((hφ1.continuous.clm_apply hb.continuous).mul
      hp.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_right ?_)
    refine HasCompactSupport.intro hφc.isCompact fun x hx => ?_
    rw [fderiv_of_notMem_tsupport ℝ hx]
    rfl
  have i2 : ∀ j, Integrable (fun y => fderiv ℝ (fderiv ℝ φ) y (c j) (c j) * p y) μ := by
    intro j
    refine (((hφ2.clm_apply continuous_const).clm_apply continuous_const).mul
      hp.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_right ?_)
    refine HasCompactSupport.intro hφc.isCompact fun x hx => ?_
    rw [fderiv_of_notMem_tsupport ℝ fun hmem => hx (tsupport_fderiv_subset ℝ hmem)]
    rfl
  have j1 : Integrable (fun y => φ y * (fderiv ℝ p y (b y)
      + p y * LinearMap.trace ℝ E (fderiv ℝ b y : E →ₗ[ℝ] E))) μ :=
    (hφ.continuous.mul ((hp1.continuous.clm_apply hb.continuous).add
      (hp.continuous.mul (continuous_trace_fderiv hb)))).integrable_of_hasCompactSupport
      hφc.mul_right
  have j2 : ∀ j, Integrable (fun y => φ y * fderiv ℝ (fderiv ℝ p) y (c j) (c j)) μ := fun j =>
    (hφ.continuous.mul ((hp2.clm_apply continuous_const).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hφc.mul_right
  have l : ∀ y, secondOrderOperator b c φ y * p y = fderiv ℝ φ y (b y) * p y
      + 1 / 2 * ∑ j, fderiv ℝ (fderiv ℝ φ) y (c j) (c j) * p y := by
    intro y
    rw [secondOrderOperator, add_mul, mul_assoc, Finset.sum_mul]
  have r : ∀ y, φ y * secondOrderAdjoint b c p y = -(φ y * (fderiv ℝ p y (b y)
        + p y * LinearMap.trace ℝ E (fderiv ℝ b y : E →ₗ[ℝ] E)))
      + 1 / 2 * ∑ j, φ y * fderiv ℝ (fderiv ℝ p) y (c j) (c j) := by
    intro y
    rw [secondOrderAdjoint, mul_add, mul_neg, mul_left_comm, Finset.mul_sum]
  simp only [l, r]
  have s1 : Integrable (fun y => 1 / 2 * ∑ j, fderiv ℝ (fderiv ℝ φ) y (c j) (c j) * p y) μ :=
    (integrable_finsetSum _ fun j _ => i2 j).const_mul _
  have s2 : Integrable (fun y => 1 / 2 * ∑ j, φ y * fderiv ℝ (fderiv ℝ p) y (c j) (c j)) μ :=
    (integrable_finsetSum _ fun j _ => j2 j).const_mul _
  have n1 : Integrable (fun y => -(φ y * (fderiv ℝ p y (b y)
      + p y * LinearMap.trace ℝ E (fderiv ℝ b y : E →ₗ[ℝ] E)))) μ := j1.neg
  rw [integral_add i1 s1, integral_add n1 s2, integral_neg,
    integral_fderiv_apply_mul μ (hφ.of_le one_le_two) hφc hb (hp.of_le one_le_two),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => i2 j,
    integral_finsetSum _ fun j _ => j2 j]
  simp only [integral_fderiv_fderiv_apply_mul μ hφ hφc hp]

/-- **The pointwise equation.** If the measures of a weak solution have a density `p(t, ·)` that is
`C²` in the space variable and has a time derivative `p'` that is continuous on `(0, ∞) × E`, then
`∂ₜp = 𝓛*p` at every point. -/
theorem IsWeakSolution.hasDerivAt_density {ν : ℝ → Measure E} (h : IsWeakSolution b c ν)
    (hb : ContDiff ℝ 1 b) {p p' : ℝ → E → ℝ}
    (hdens : ∀ t, 0 < t → ν t = μ.withDensity fun y => ENNReal.ofReal (p t y))
    (hp0 : ∀ t, 0 < t → ∀ y, 0 ≤ p t y) (hp2 : ∀ t, 0 < t → ContDiff ℝ 2 (p t))
    (hpt : ∀ t, 0 < t → ∀ y, HasDerivAt (fun s => p s y) (p' t y) t)
    (hp' : ContinuousOn (Function.uncurry p') (Ioi 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t) (y : E) :
    HasDerivAt (fun s => p s y) (secondOrderAdjoint b c (p t) y) t := by
  refine (hpt t ht y).congr_deriv ?_
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hp't : Continuous (p' t) := by
    refine hp'.comp_continuous (continuous_const.prodMk continuous_id) fun z => ?_
    exact ⟨ht, mem_univ _⟩
  have hadj := continuous_secondOrderAdjoint (c := c) hb (hp2 t ht)
  -- The integral against a density.
  have hdint : ∀ s, 0 < s → ∀ f : E → ℝ, ∫ y, f y ∂ν s = ∫ y, f y * p s y ∂μ := by
    intro s hs f
    rw [hdens s hs, integral_withDensity_eq_integral_toReal_smul
      (hp2 s hs).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ENNReal.toReal_ofReal (hp0 s hs z), smul_eq_mul, mul_comm]
  have hzero : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ y, φ y * (p' t y - secondOrderAdjoint b c (p t) y) ∂μ = 0 := by
    intro φ hφ hφc
    -- differentiation under the integral sign
    set I : Set ℝ := Icc (t / 2) (t + 1) with hI
    have hIpos : I ⊆ Ioi 0 := fun s hs => lt_of_lt_of_le (half_pos ht) hs.1
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t / 2) (b := t + 1)).prod
      hφc.isCompact).exists_bound_of_continuousOn
      (hp'.mono (Set.prod_mono hIpos (subset_univ _)))
    obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
    have hI0 : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    have hint : ∀ s, 0 < s → Integrable (fun y => φ y * p s y) μ := fun s hs =>
      (hφ.continuous.mul (hp2 s hs).continuous).integrable_of_hasCompactSupport hφc.mul_right
    have hbound : Integrable ((tsupport φ).indicator fun _ => M * C) μ :=
      (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).2
        (integrableOn_const hφc.isCompact.measure_lt_top.ne)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := t) (s := I)
      (F := fun s y => φ y * p s y) (F' := fun s y => φ y * p' s y)
      (bound := (tsupport φ).indicator fun _ => M * C) hI0
      (by
        filter_upwards [hI0] with s hs
        exact (hφ.continuous.mul (hp2 s (hIpos hs)).continuous).aestronglyMeasurable)
      (hint t ht) (hφ.continuous.mul hp't).aestronglyMeasurable
      (ae_of_all _ fun z s hs => by
        by_cases hz : z ∈ tsupport φ
        · rw [indicator_of_mem hz, norm_mul]
          exact mul_le_mul (hM z) (hC (s, z) ⟨hs, hz⟩) (norm_nonneg _)
            (le_trans (norm_nonneg _) (hM z))
        · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, zero_mul, norm_zero])
      hbound (ae_of_all _ fun z s hs => (hpt s (hIpos hs) z).const_mul (φ z))).2
    have hw := h φ hφ hφc t ht
    have heq : (fun s => ∫ y, φ y ∂ν s) =ᶠ[𝓝 t] fun s => ∫ y, φ y * p s y ∂μ := by
      filter_upwards [hI0] with s hs using hdint s (hIpos hs) φ
    have huniq := (hw.congr_of_eventuallyEq heq.symm).unique hd
    rw [hdint t ht, integral_secondOrderOperator_mul μ hφ hφc hb (hp2 t ht)] at huniq
    have j1 : Integrable (fun y => φ y * p' t y) μ :=
      (hφ.continuous.mul hp't).integrable_of_hasCompactSupport hφc.mul_right
    have j2 : Integrable (fun y => φ y * secondOrderAdjoint b c (p t) y) μ :=
      (hφ.continuous.mul hadj).integrable_of_hasCompactSupport hφc.mul_right
    simp only [mul_sub]
    rw [integral_sub j1 j2, huniq, sub_self]
  have hcont : Continuous fun y => p' t y - secondOrderAdjoint b c (p t) y := hp't.sub hadj
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ) hcont.locallyIntegrable
    fun φ hφ hφc => by
      simp only [smul_eq_mul]
      exact hzero φ (hφ.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) hφc
  have := congrFun (((hcont.ae_eq_iff_eq μ continuous_zero).1 hae)) y
  exact sub_eq_zero.1 this

end PhysicsMath.Mathematics
