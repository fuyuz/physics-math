module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Two facts on functions with compact support in the plane

The plane is `ℂ` and `|∇ψ|² = ‖∂₁ψ‖² + ‖∂_i ψ‖²`. Pure analysis; no physical assumption is used.

## Main results
- `planeGradientSq`
- `integral_conj_mul_laplacian`: Green's identity `∫ ψ̄ Δψ = -∫ |∇ψ|²`
- `mul_integral_inv_norm_le`: `α ∫ |ψ|²/r ≤ ∫ |∇ψ|² + α² ∫ |ψ|²`
-/

@[expose] public section

open Complex MeasureTheory Set Filter Laplacian
open scoped Topology ComplexConjugate ContDiff

namespace PhysicsMath.Mathematics

variable {ψ : ℂ → ℂ}

/-- `‖∂₁ψ‖² + ‖∂_i ψ‖²` in the plane `ℂ`. -/
noncomputable def planeGradientSq (ψ : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖fderiv ℝ ψ z 1‖ ^ 2 + ‖fderiv ℝ ψ z I‖ ^ 2

theorem continuous_planeGradientSq (h : ContDiff ℝ 1 ψ) : Continuous (planeGradientSq ψ) :=
  (((h.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).add
    (((h.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2)

theorem hasCompactSupport_planeGradientSq (h : HasCompactSupport ψ) :
    HasCompactSupport (planeGradientSq ψ) := by
  refine (h.fderiv ℝ).mono fun z hz => ?_
  contrapose hz
  rw [Function.notMem_support] at hz ⊢
  simp [planeGradientSq, hz]

/-! ### Green's identity -/

private theorem integral_conj_mul_second (h : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) (v : ℂ) :
    ∫ z, conj (ψ z) * fderiv ℝ (fun w => fderiv ℝ ψ w v) z v
      = -((∫ z, ‖fderiv ℝ ψ z v‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ContDiff ℝ 1 fun w => fderiv ℝ ψ w v :=
    (h.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hfc : ContDiff ℝ 1 fun z => conj (ψ z) :=
    (conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (h.of_le one_le_two)
  have hfs : HasCompactSupport fun z => conj (ψ z) := hc.comp_left (map_zero _)
  have hgs : HasCompactSupport fun w => fderiv ℝ ψ w v := hc.fderiv_apply ℝ v
  have hdf : ∀ z, fderiv ℝ (fun z => conj (ψ z)) z v = conj (fderiv ℝ ψ z v) := fun z => by
    have hd := ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).comp z
      (h.differentiable two_ne_zero z).hasFDerivAt
    rw [show (fun z => conj (ψ z)) = (conjCLE : ℂ →L[ℝ] ℂ) ∘ ψ from rfl, hd.fderiv]
    rfl
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun z => conj (ψ z)) (g := fun w => fderiv ℝ ψ w v)
    ((((hfc.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      h1.continuous).integrable_of_hasCompactSupport hgs.mul_left)
    ((hfc.continuous.mul ((h1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hfs.mul_right)
    ((hfc.continuous.mul h1.continuous).integrable_of_hasCompactSupport hfs.mul_right)
    (fun z _ => hfc.differentiable one_ne_zero z) (fun z _ => h1.differentiable one_ne_zero z)
  rw [key, ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hdf]
  rw [mul_comm, mul_conj', ofReal_pow]

/-- **Green's identity** for a function of compact support: `∫ ψ̄ Δψ = -∫ |∇ψ|²`. -/
theorem integral_conj_mul_laplacian (h : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∫ z, conj (ψ z) * Δ ψ z = -((∫ z, planeGradientSq ψ z : ℝ) : ℂ) := by
  have h1 : ∀ v : ℂ, ContDiff ℝ 1 fun w => fderiv ℝ ψ w v := fun v =>
    (h.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have h2 : ∀ (v : ℂ) z, iteratedFDeriv ℝ 2 ψ z ![v, v]
      = fderiv ℝ (fun w => fderiv ℝ ψ w v) z v := fun v z => by
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply
      ((h.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero z)
      (differentiableAt_const _)]
    simp
  have hi : ∀ v : ℂ, Integrable fun z => conj (ψ z) * fderiv ℝ (fun w => fderiv ℝ ψ w v) z v :=
    fun v => ((continuous_conj.comp h.continuous).mul
      (((h1 v).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (hc.comp_left (map_zero conj)))
  have hn : ∀ v : ℂ, Integrable fun z => ‖fderiv ℝ ψ z v‖ ^ 2 := fun v =>
    (by fun_prop : Continuous fun z => ‖fderiv ℝ ψ z v‖ ^ 2).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ v).comp_left (g := fun x : ℂ => ‖x‖ ^ 2) (by simp))
  have e : ∀ z, conj (ψ z) * Δ ψ z
      = conj (ψ z) * fderiv ℝ (fun w => fderiv ℝ ψ w 1) z 1
        + conj (ψ z) * fderiv ℝ (fun w => fderiv ℝ ψ w I) z I := fun z => by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [h2, mul_add]
  simp only [e, planeGradientSq]
  rw [integral_add (hi 1) (hi I), integral_add (hn 1) (hn I), integral_conj_mul_second h hc,
    integral_conj_mul_second h hc]
  push_cast
  ring

/-! ### The radial bound -/

/-- The bound on a half line with the weight `r`, from `0 ≤ r ‖g' + α g‖²`. -/
private theorem radial_bound {g g' : ℝ → ℂ} (hg : ∀ r, HasDerivAt g (g' r) r)
    (hg' : Continuous g') (hc : HasCompactSupport g) (hc' : HasCompactSupport g') (α : ℝ) :
    α * ∫ r in Ioi (0 : ℝ), ‖g r‖ ^ 2
      ≤ ∫ r in Ioi (0 : ℝ), r * (‖g' r‖ ^ 2 + α ^ 2 * ‖g r‖ ^ 2) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun r => (hg r).continuousAt
  have hn : HasCompactSupport fun r => ‖g r‖ ^ 2 :=
    hc.comp_left (g := fun x : ℂ => ‖x‖ ^ 2) (by simp)
  have hn' : HasCompactSupport fun r => ‖g' r‖ ^ 2 :=
    hc'.comp_left (g := fun x : ℂ => ‖x‖ ^ 2) (by simp)
  set H : ℝ → ℝ := fun r => r * ‖g r‖ ^ 2 with hH
  set H' : ℝ → ℝ := fun r => ‖g r‖ ^ 2 + r * (2 * inner ℝ (g r) (g' r)) with hH'
  have hd : ∀ r, HasDerivAt H (H' r) r := fun r => by
    have h := (hasDerivAt_id r).mul (hg r).norm_sq
    rw [one_mul] at h
    exact h
  have hH'c : Continuous H' := (hgc.norm.pow 2).add
    (continuous_id.mul (continuous_const.mul (hgc.inner hg')))
  have hH's : HasCompactSupport H' := by
    refine hn.add (HasCompactSupport.mul_left (hc.mono fun r hr => ?_))
    contrapose hr
    rw [Function.notMem_support] at hr ⊢
    rw [hr, inner_zero_left, mul_zero]
  have hH'i : Integrable H' := hH'c.integrable_of_hasCompactSupport hH's
  have hHs : HasCompactSupport H := hn.mul_left
  have hi1 : Integrable fun r => ‖g r‖ ^ 2 :=
    (hgc.norm.pow 2).integrable_of_hasCompactSupport hn
  have hi2 : Integrable fun r => r * (‖g' r‖ ^ 2 + α ^ 2 * ‖g r‖ ^ 2) :=
    (continuous_id.mul ((hg'.norm.pow 2).add
      (continuous_const.mul (hgc.norm.pow 2)))).integrable_of_hasCompactSupport
      ((hn'.add hn.mul_left).mul_left)
  have hz : ∫ r in Ioi (0 : ℝ), H' r = 0 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (m := 0)
      (fun r _ => hd r) hH'i.integrableOn
      (hHs.is_zero_at_infty.mono_left atTop_le_cocompact)
    rw [h, hH]
    simp
  have hpos : 0 ≤ ∫ r in Ioi (0 : ℝ), (r * (‖g' r‖ ^ 2 + α ^ 2 * ‖g r‖ ^ 2)
      + α * (H' r - ‖g r‖ ^ 2)) := by
    refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
    have h := mul_nonneg (le_of_lt hr) (sq_nonneg ‖g' r + α • g r‖)
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right,
      real_inner_comm] at h
    refine h.trans_eq ?_
    simp only [hH']
    ring
  have h3 : IntegrableOn (fun r => α * (H' r - ‖g r‖ ^ 2)) (Ioi 0) :=
    ((hH'i.sub hi1).const_mul α).integrableOn
  rw [integral_add hi2.integrableOn h3, integral_const_mul,
    integral_sub hH'i.integrableOn hi1.integrableOn, hz] at hpos
  linarith

/-- A continuous function of the polar coordinates that vanishes for large radii is integrable. -/
private theorem integrableOn_polar {f : ℝ × ℝ → ℝ} (hf : Continuous f) {R : ℝ}
    (h : ∀ p : ℝ × ℝ, R < p.1 → f p = 0) :
    IntegrableOn f (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
  have h1 : IntegrableOn f (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  refine h p (lt_of_not_ge fun hle => hp.2 ⟨⟨(mem_Ioi.1 hp.1.1).le, hle⟩, ?_⟩)
  exact Ioo_subset_Icc_self hp.1.2

private theorem norm_sq_fderiv_exp_le (ψ : ℂ → ℂ) (z : ℂ) (θ : ℝ) :
    ‖fderiv ℝ ψ z (Real.cos θ + Real.sin θ * I)‖ ^ 2 ≤ planeGradientSq ψ z := by
  have e : (Real.cos θ + Real.sin θ * I : ℂ) = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by
    simp only [real_smul, mul_one]
  rw [e, map_add, map_smul, map_smul, planeGradientSq]
  have h := norm_add_le (Real.cos θ • fderiv ℝ ψ z 1) (Real.sin θ • fderiv ℝ ψ z I)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have hc := sq_abs (Real.cos θ)
  have hs := sq_abs (Real.sin θ)
  have h1 := Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg (|Real.cos θ| * ‖fderiv ℝ ψ z I‖ - |Real.sin θ| * ‖fderiv ℝ ψ z 1‖)]

/-- A function on the line that vanishes beyond the radius `R` has compact support. -/
private theorem hasCompactSupport_of_lt_abs {β : Type*} [Zero β] {g : ℝ → β} {R : ℝ}
    (hg : ∀ r : ℝ, R < |r| → g r = 0) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun r hr =>
    hg r (lt_of_not_ge fun hle => hr (abs_le.1 hle))

/-- The radial bound on the ray with the angle `θ`. -/
private theorem ray_bound (h : ContDiff ℝ 1 ψ) {R : ℝ}
    (hzero : ∀ z : ℂ, R < ‖z‖ → ψ z = 0 ∧ fderiv ℝ ψ z = 0) (α θ : ℝ) :
    α * ∫ r in Ioi (0 : ℝ), ‖ψ (r * (Real.cos θ + Real.sin θ * I))‖ ^ 2
      ≤ ∫ r in Ioi (0 : ℝ), r * (planeGradientSq ψ (r * (Real.cos θ + Real.sin θ * I))
        + α ^ 2 * ‖ψ (r * (Real.cos θ + Real.sin θ * I))‖ ^ 2) := by
  set e : ℂ := Real.cos θ + Real.sin θ * I with he
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ψ (r * e)) (fderiv ℝ ψ (r * e) e) r := fun r => by
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * e) e r := by
      simpa using (hasDerivAt_id r).ofReal_comp.mul_const e
    exact (h.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r h1
  have far : ∀ r : ℝ, R < |r| → ψ (r * e) = 0 ∧ fderiv ℝ ψ (r * e) = 0 := fun r hr => by
    refine hzero _ (hr.trans_eq ?_)
    rw [he, norm_mul, norm_real, Real.norm_eq_abs, ofReal_cos, ofReal_sin, ← exp_mul_I,
      norm_exp_ofReal_mul_I, mul_one]
  have hdc : Continuous fun r : ℝ => fderiv ℝ ψ (r * e) e :=
    ((h.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have hψc : Continuous fun r : ℝ => ψ (r * e) := h.continuous.comp (by fun_prop)
  have hb := radial_bound hd hdc
    (hasCompactSupport_of_lt_abs fun r hr => (far r hr).1)
    (hasCompactSupport_of_lt_abs (R := R) fun r hr => by rw [(far r hr).2, zero_apply]) α
  have hi1 : Integrable fun r : ℝ => r * (‖fderiv ℝ ψ (r * e) e‖ ^ 2
      + α ^ 2 * ‖ψ (r * e)‖ ^ 2) :=
    (continuous_id.mul ((hdc.norm.pow 2).add (continuous_const.mul
      (hψc.norm.pow 2)))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_lt_abs (R := R) fun r hr => by
        simp [(far r hr).1, (far r hr).2])
  have hi2 : Integrable fun r : ℝ => r * (planeGradientSq ψ (r * e)
      + α ^ 2 * ‖ψ (r * e)‖ ^ 2) :=
    (continuous_id.mul (((continuous_planeGradientSq h).comp (by fun_prop)).add
      (continuous_const.mul (hψc.norm.pow 2)))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_lt_abs (R := R) fun r hr => by
        simp [planeGradientSq, (far r hr).1, (far r hr).2])
  refine hb.trans (setIntegral_mono_on hi1.integrableOn hi2.integrableOn measurableSet_Ioi
    fun r hr => mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (le_of_lt hr))
  exact norm_sq_fderiv_exp_le ψ _ θ

/-- **The radial bound**: `α ∫ |ψ|²/r ≤ ∫ |∇ψ|² + α² ∫ |ψ|²` for `ψ ∈ C¹` of compact support. -/
theorem mul_integral_inv_norm_le (h : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (α : ℝ) :
    α * ∫ z, ‖ψ z‖ ^ 2 / ‖z‖ ≤ (∫ z, planeGradientSq ψ z) + α ^ 2 * ∫ z, ‖ψ z‖ ^ 2 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hzero : ∀ z : ℂ, R < ‖z‖ → ψ z = 0 ∧ fderiv ℝ ψ z = 0 := fun z hz => by
    have hz' : z ∉ tsupport ψ := fun hmem => by
      have := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact hz.not_ge this
    exact ⟨image_eq_zero_of_notMem_tsupport hz', fderiv_of_notMem_tsupport ℝ hz'⟩
  set c : ℝ × ℝ → ℂ := fun p => p.1 * (Real.cos p.2 + Real.sin p.2 * I) with hcdef
  have hcc : Continuous c := by fun_prop
  have hcn : ∀ p : ℝ × ℝ, ‖c p‖ = |p.1| := fun p => by
    simp only [hcdef]
    rw [norm_mul, norm_real, Real.norm_eq_abs, ofReal_cos, ofReal_sin, ← exp_mul_I,
      norm_exp_ofReal_mul_I, mul_one]
  have hfar : ∀ p : ℝ × ℝ, R < p.1 → ψ (c p) = 0 ∧ fderiv ℝ ψ (c p) = 0 := fun p hp =>
    hzero _ (by rw [hcn]; exact hp.trans_le (le_abs_self _))
  have hpolar : ∀ f : ℂ → ℝ, ∫ z, f z
      = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f (c p) := fun f => by
    rw [← Complex.integral_comp_polarCoord_symm f, polarCoord_target]
    simp only [Complex.polarCoord_symm_apply, smul_eq_mul, hcdef]
  set F : ℂ → ℝ := fun z => planeGradientSq ψ z + α ^ 2 * ‖ψ z‖ ^ 2 with hF
  have hFc : Continuous F :=
    (continuous_planeGradientSq h).add (continuous_const.mul (h.continuous.norm.pow 2))
  have hi1 : IntegrableOn (fun p : ℝ × ℝ => ‖ψ (c p)‖ ^ 2)
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) :=
    integrableOn_polar ((h.continuous.comp hcc).norm.pow 2) (R := R) fun p hp => by
      simp [(hfar p hp).1]
  have hi2 : IntegrableOn (fun p : ℝ × ℝ => p.1 * F (c p))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) :=
    integrableOn_polar (continuous_fst.mul (hFc.comp hcc)) (R := R) fun p hp => by
      simp [hF, planeGradientSq, (hfar p hp).1, (hfar p hp).2]
  have hG : ∫ z, ‖ψ z‖ ^ 2 / ‖z‖
      = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ‖ψ (c p)‖ ^ 2 := by
    rw [hpolar]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hp1 : 0 < p.1 := hp.1
    simp only [hcn, abs_of_pos hp1]
    rw [mul_div_cancel₀ _ hp1.ne']
  have hsum : (∫ z, planeGradientSq ψ z) + α ^ 2 * ∫ z, ‖ψ z‖ ^ 2 = ∫ z, F z := by
    rw [hF, integral_add, integral_const_mul]
    · exact (continuous_planeGradientSq h).integrable_of_hasCompactSupport
        (hasCompactSupport_planeGradientSq hc)
    · exact ((by fun_prop : Continuous fun z => ‖ψ z‖ ^ 2).integrable_of_hasCompactSupport
        (hc.comp_left (g := fun x : ℂ => ‖x‖ ^ 2) (by simp))).const_mul _
  rw [hG, hsum, hpolar F, ← integral_const_mul]
  have hi1' : Integrable (fun p => α * ‖ψ (c p)‖ ^ 2)
      (volume.restrict (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi)) := hi1.const_mul α
  have hi2' : Integrable (fun p : ℝ × ℝ => p.1 * F (c p))
      (volume.restrict (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi)) := hi2
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi1' hi2'
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi1',
    integral_prod_symm _ hi2']
  refine integral_mono_ae hi1'.integral_prod_right hi2'.integral_prod_right
    (Eventually.of_forall fun θ => ?_)
  have hb := ray_bound h hzero α θ
  change ∫ r in Ioi (0 : ℝ), α * ‖ψ (r * (Real.cos θ + Real.sin θ * I))‖ ^ 2
    ≤ ∫ r in Ioi (0 : ℝ), r * F (r * (Real.cos θ + Real.sin θ * I))
  rw [integral_const_mul]
  exact hb

end PhysicsMath.Mathematics
