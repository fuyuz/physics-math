module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# The Newtonian potential in three dimensions

The kernel `G(x) = 1/(4π|x|)` and the potential `∫ G(x - y) ρ(y) dy`. Pure analysis; no physical
assumption is used.

The kernel is regularized as `G_ε(x) = 1/(4π √(|x|² + ε²))`. Since `-ΔG_ε` is a smooth function
of total integral `1` that concentrates at the origin, `∫ G Δψ = -ψ(0)` follows without any
integral over a surface.

## Main results
- `isHarmonicOn_newtonKernel`: `ΔG = 0` away from the origin
- `integral_newtonKernel_mul_laplacian`: `∫ G Δψ = -ψ(0)` for `ψ ∈ C²` with compact support
- `contDiff_newtonPotential`, `laplacian_newtonPotential`: the potential of a `C²` compactly
  supported `ρ` is `C²` and satisfies `-Δ(G * ρ) = ρ`
- `abs_newtonPotential_le`, `abs_partialDeriv_newtonPotential_le`: decay at infinity

## References
- L. C. Evans, *Partial Differential Equations*, §2.2.1
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real Convolution

namespace PhysicsMath.Mathematics

/-- Points of three-dimensional space. -/
local notation "ℝ³" => (Fin 3 → ℝ)

variable {x y : ℝ³} {ρ ψ : ℝ³ → ℝ} {ε R : ℝ}

/-- The Newton kernel `G(x) = 1/(4π|x|)`. Its value at the origin is `0` by the convention for
division by zero. -/
noncomputable def newtonKernel (x : ℝ³) : ℝ :=
  1 / (4 * π * radius x)

/-- The regularized kernel `1/(4π √(|x|² + ε²))`. -/
noncomputable def regKernel (ε : ℝ) (x : ℝ³) : ℝ :=
  (4 * π)⁻¹ * (radiusSq x + ε ^ 2) ^ (-(1 / 2) : ℝ)

theorem newtonKernel_nonneg (x : ℝ³) : 0 ≤ newtonKernel x :=
  div_nonneg zero_le_one (mul_nonneg (by positivity) (radius_nonneg x))

theorem radiusSq_rpow_neg_half (x : ℝ³) : radiusSq x ^ (-(1 / 2) : ℝ) = (radius x)⁻¹ := by
  rw [Real.rpow_neg (radiusSq_nonneg x), ← Real.sqrt_eq_rpow, radius]

theorem newtonKernel_eq (x : ℝ³) :
    newtonKernel x = (4 * π)⁻¹ * radiusSq x ^ (-(1 / 2) : ℝ) := by
  rw [radiusSq_rpow_neg_half, newtonKernel, one_div, mul_inv]

theorem regKernel_nonneg (ε : ℝ) (x : ℝ³) : 0 ≤ regKernel ε x :=
  mul_nonneg (by positivity) (Real.rpow_nonneg (add_nonneg (radiusSq_nonneg x) (sq_nonneg ε)) _)

theorem regKernel_le_newtonKernel (ε : ℝ) (hx : x ≠ 0) : regKernel ε x ≤ newtonKernel x := by
  rw [newtonKernel_eq, regKernel]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (radiusSq_pos hx) (le_add_of_nonneg_right (sq_nonneg ε))
    (by norm_num)

theorem measurable_newtonKernel : Measurable newtonKernel :=
  measurable_const.div (measurable_const.mul continuous_radius.measurable)

/-- The Newton kernel is locally integrable in three dimensions. -/
theorem locallyIntegrable_newtonKernel : LocallyIntegrable newtonKernel := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
    (ae_of_all _ fun x => ?_) measurable_newtonKernel.aestronglyMeasurable
  rw [Real.norm_of_nonneg (newtonKernel_nonneg x), one_mul, Real.rpow_neg_one]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [newtonKernel]
  rw [newtonKernel, one_div]
  refine inv_anti₀ (norm_pos_iff.2 hx) ((norm_le_radius x).trans ?_)
  exact le_mul_of_one_le_left (radius_nonneg x) (by nlinarith [Real.two_le_pi])

theorem integrable_newtonKernel_mul {f : ℝ³ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Integrable fun y => newtonKernel y * f y := by
  simpa only [smul_eq_mul, mul_comm] using
    locallyIntegrable_newtonKernel.integrable_smul_left_of_hasCompactSupport hf hfs

/-! ### The regularized kernel -/

theorem radiusSq_add_sq_pos (hε : 0 < ε) (x : ℝ³) : 0 < radiusSq x + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (radiusSq_nonneg x) (pow_pos hε 2)

theorem contDiff_regKernel (hε : 0 < ε) {n : ℕ∞ω} : ContDiff ℝ n (regKernel ε) :=
  contDiff_iff_contDiffAt.2 fun x => contDiffAt_const.mul
    (contDiffAt_radiusSq_add_rpow (radiusSq_add_sq_pos hε x).ne')

/-- `∂_i ∂_i` of `(|x|² + c)^(-1/2)/(4π)`. -/
theorem partialDeriv_partialDeriv_inv_radius {c : ℝ} (i : Fin 3) (h : 0 < radiusSq x + c) :
    partialDeriv i (partialDeriv i fun y : ℝ³ =>
        (4 * π)⁻¹ * (radiusSq y + c) ^ (-(1 / 2) : ℝ)) x
      = (4 * π)⁻¹ * (-(radiusSq x + c) ^ (-(3 / 2) : ℝ)
        + 3 * x i ^ 2 * (radiusSq x + c) ^ (-(5 / 2) : ℝ)) := by
  have hev : ∀ᶠ y in 𝓝 x, 0 < radiusSq y + c :=
    ((continuous_radiusSq.add continuous_const).tendsto x).eventually_const_lt h
  have h1 : (partialDeriv i fun y : ℝ³ => (4 * π)⁻¹ * (radiusSq y + c) ^ (-(1 / 2) : ℝ))
      =ᶠ[𝓝 x] fun y => -(4 * π)⁻¹ * (y i * (radiusSq y + c) ^ (-(3 / 2) : ℝ)) := by
    filter_upwards [hev] with y hy
    rw [partialDeriv_const_mul _
        ((contDiffAt_radiusSq_add_rpow (n := 1) hy.ne').differentiableAt one_ne_zero),
      partialDeriv_radiusSq_add_rpow i hy.ne',
      show (-(1 / 2) : ℝ) - 1 = -(3 / 2) by norm_num]
    ring
  have hr : DifferentiableAt ℝ (fun y : ℝ³ => (radiusSq y + c) ^ (-(3 / 2) : ℝ)) x :=
    (contDiffAt_radiusSq_add_rpow (n := 1) h.ne').differentiableAt one_ne_zero
  have hc : HasFDerivAt (fun y : ℝ³ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
  have hi : partialDeriv i (fun y : ℝ³ => y i) x = 1 := by
    simp [partialDeriv, hc.fderiv]
  have hmul : partialDeriv i (fun y : ℝ³ => y i * (radiusSq y + c) ^ (-(3 / 2) : ℝ)) x
      = (radiusSq x + c) ^ (-(3 / 2) : ℝ)
        + x i * partialDeriv i (fun y : ℝ³ => (radiusSq y + c) ^ (-(3 / 2) : ℝ)) x := by
    simp only [partialDeriv] at hi ⊢
    rw [fderiv_fun_mul hc.differentiableAt hr]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hi]
    ring
  rw [partialDeriv_congr_of_eventuallyEq h1,
    partialDeriv_const_mul _ (f := fun y : ℝ³ => y i * (radiusSq y + c) ^ (-(3 / 2) : ℝ))
      (hc.differentiableAt.mul hr), hmul, partialDeriv_radiusSq_add_rpow i h.ne',
    show (-(3 / 2) : ℝ) - 1 = -(5 / 2) by norm_num]
  ring

/-- `Δ` of `(|x|² + c)^(-1/2)/(4π)` in three dimensions. -/
theorem laplacian_inv_radius {c : ℝ} (h : 0 < radiusSq x + c) :
    laplacian (fun y : ℝ³ => (4 * π)⁻¹ * (radiusSq y + c) ^ (-(1 / 2) : ℝ)) x
      = -(3 * c * (4 * π)⁻¹) * (radiusSq x + c) ^ (-(5 / 2) : ℝ) := by
  have h32 : (radiusSq x + c) ^ (-(3 / 2) : ℝ)
      = (radiusSq x + c) * (radiusSq x + c) ^ (-(5 / 2) : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one h.ne']
    norm_num
  have hS : radiusSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Fin.sum_univ_three _
  simp only [laplacian, partialDeriv_partialDeriv_inv_radius _ h, Fin.sum_univ_three, h32]
  rw [hS]
  ring

/-! ### The approximate identity -/

/-- The function `3/(4π) (|w|² + 1)^(-5/2)`, which is `-ΔG_1`. -/
noncomputable def newtonMollifier (w : ℝ³) : ℝ :=
  3 * (4 * π)⁻¹ * (radiusSq w + 1) ^ (-(5 / 2) : ℝ)

theorem integral_Ioi_sq_mul_rpow :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * (y ^ 2 + 1) ^ (-(5 / 2) : ℝ) = 1 / 3 := by
  set F : ℝ → ℝ := fun y => y ^ 3 / 3 * (y ^ 2 + 1) ^ (-(3 / 2) : ℝ) with hF
  have hpos : ∀ y : ℝ, 0 < y ^ 2 + 1 := fun y => by positivity
  have hd : ∀ y : ℝ, HasDerivAt F (y ^ 2 * (y ^ 2 + 1) ^ (-(5 / 2) : ℝ)) y := by
    intro y
    have h1 := ((hasDerivAt_pow 3 y).div_const 3).mul
      (((hasDerivAt_pow 2 y).add_const 1).rpow_const (p := -(3 / 2)) (Or.inl (hpos y).ne'))
    refine h1.congr_deriv ?_
    have h32 : (y ^ 2 + 1) ^ (-(3 / 2) : ℝ)
        = (y ^ 2 + 1) * (y ^ 2 + 1) ^ (-(5 / 2) : ℝ) := by
      rw [mul_comm, ← Real.rpow_add_one (hpos y).ne']
      norm_num
    rw [show (-(3 / 2) : ℝ) - 1 = -(5 / 2) by norm_num, h32]
    push_cast
    ring
  have hlim : Tendsto F atTop (𝓝 (1 / 3)) := by
    have h1 : Tendsto (fun y : ℝ => (1 / 3) * (1 - (y ^ 2 + 1)⁻¹) ^ (3 / 2 : ℝ)) atTop
        (𝓝 ((1 / 3) * (1 - 0) ^ (3 / 2 : ℝ))) := by
      refine (((tendsto_atTop_add_const_right _ 1
        (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop.const_sub 1).rpow_const
        (Or.inr (by norm_num))).const_mul _
    rw [sub_zero, Real.one_rpow, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    have h2 : 1 - (y ^ 2 + 1)⁻¹ = y ^ 2 * (y ^ 2 + 1)⁻¹ := by
      have := (hpos y).ne'
      field_simp
      ring
    have h3 : (y ^ 2) ^ (3 / 2 : ℝ) = y ^ 3 := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy]
      norm_num
    rw [hF, h2, Real.mul_rpow (sq_nonneg y) (inv_nonneg.2 (hpos y).le), h3,
      Real.inv_rpow (hpos y).le, ← Real.rpow_neg (hpos y).le]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun y _ => hd y)
    (fun y _ => mul_nonneg (sq_nonneg y) (Real.rpow_nonneg (hpos y).le _)) hlim]
  simp [hF]

theorem integral_newtonMollifier : ∫ w, newtonMollifier w = 1 := by
  set g : ℝ → ℝ := fun r => 3 * (4 * π)⁻¹ * (r ^ 2 + 1) ^ (-(5 / 2) : ℝ) with hg
  have h1 : ∫ w, newtonMollifier w = ∫ z : EuclideanSpace ℝ (Fin 3), g ‖z‖ := by
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 ℝ³).measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [newtonMollifier, hg, ← radius_eq_norm, radius_sq]
  have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ 2 • g y = 3 * (4 * π)⁻¹ * (1 / 3) := by
    rw [← integral_Ioi_sq_mul_rpow, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hg, smul_eq_mul]
    ring
  rw [h1, integral_fun_norm_addHaar, finrank_euclideanSpace_fin, hvol,
    show (3 - 1 : ℕ) = 2 from rfl, h2]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  field_simp

theorem integrable_newtonMollifier : Integrable newtonMollifier :=
  Integrable.of_integral_ne_zero (by rw [integral_newtonMollifier]; exact one_ne_zero)

/-- Integration by parts twice: `∫ G_ε Δψ = -∫ K(w) ψ(εw) dw`. -/
theorem integral_regKernel_mul_laplacian (hψ : ContDiff ℝ 2 ψ) (hψs : HasCompactSupport ψ)
    (hε : 0 < ε) :
    ∫ x, regKernel ε x * laplacian ψ x = -∫ w, newtonMollifier w * ψ (ε • w) := by
  have hG : ContDiff ℝ 2 (regKernel ε) := contDiff_regKernel hε
  have hdψ : ∀ i, ContDiff ℝ 1 (partialDeriv i ψ) := fun i => contDiff_partialDeriv (n := 1) hψ
  have hdG : ∀ i, ContDiff ℝ 1 (partialDeriv i (regKernel ε)) := fun i =>
    contDiff_partialDeriv (n := 1) hG
  have hdψs : ∀ i, HasCompactSupport (partialDeriv i ψ) := fun i =>
    hasCompactSupport_partialDeriv hψs
  have hi1 : ∀ i, Integrable fun x => regKernel ε x * partialDeriv i (partialDeriv i ψ) x :=
    fun i => integrable_mul_of_hasCompactSupport hG.continuous
      (continuous_partialDeriv (hdψ i)) (hasCompactSupport_partialDeriv (hdψs i))
  have hi2 : ∀ i, Integrable fun x =>
      partialDeriv i (partialDeriv i (regKernel ε)) x * ψ x :=
    fun i => integrable_mul_of_hasCompactSupport (continuous_partialDeriv (hdG i))
      hψ.continuous hψs
  have hparts : ∀ i, ∫ x, regKernel ε x * partialDeriv i (partialDeriv i ψ) x
      = ∫ x, partialDeriv i (partialDeriv i (regKernel ε)) x * ψ x := by
    intro i
    rw [integral_mul_partialDeriv (hG.of_le one_le_two) (hdψ i) (hdψs i),
      integral_mul_partialDeriv (hdG i) (hψ.of_le one_le_two) hψs, neg_neg]
  have h1 : ∫ x, regKernel ε x * laplacian ψ x = ∫ x, laplacian (regKernel ε) x * ψ x := by
    simp only [laplacian, Finset.mul_sum, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => hi1 i, integral_finsetSum _ fun i _ => hi2 i]
    exact Finset.sum_congr rfl fun i _ => hparts i
  have h2 : ∀ x, laplacian (regKernel ε) x * ψ x
      = -((ε ^ 3)⁻¹ * (newtonMollifier (ε⁻¹ • x) * ψ (ε • ε⁻¹ • x))) := by
    intro x
    have hpos := radiusSq_add_sq_pos hε x
    have h3 : radiusSq (ε⁻¹ • x) + 1 = (ε ^ 2)⁻¹ * (radiusSq x + ε ^ 2) := by
      have : radiusSq (ε⁻¹ • x) = (ε ^ 2)⁻¹ * radiusSq x := by
        simp only [radiusSq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow]
      rw [this]
      field_simp
    have h4 : ((ε ^ 2)⁻¹ : ℝ) ^ (-(5 / 2) : ℝ) = ε ^ 5 := by
      rw [Real.inv_rpow (sq_nonneg ε), Real.rpow_neg (sq_nonneg ε), inv_inv,
        ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
      norm_num
    rw [smul_inv_smul₀ hε.ne', newtonMollifier, h3,
      Real.mul_rpow (inv_nonneg.2 (sq_nonneg ε)) hpos.le, h4]
    change laplacian (fun y => (4 * π)⁻¹ * (radiusSq y + ε ^ 2) ^ (-(1 / 2) : ℝ)) x * ψ x = _
    rw [laplacian_inv_radius hpos]
    field_simp
  rw [h1, integral_congr_ae (ae_of_all _ h2), integral_neg, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun w => newtonMollifier w * ψ (ε • w)) hε.le, Module.finrank_fin_fun, smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero 3 hε.ne')]

theorem continuous_laplacian (hψ : ContDiff ℝ 2 ψ) : Continuous (laplacian ψ) :=
  continuous_finsetSum _ fun _ _ => continuous_partialDeriv (contDiff_partialDeriv (n := 1) hψ)

theorem hasCompactSupport_laplacian (hψs : HasCompactSupport ψ) :
    HasCompactSupport (laplacian ψ) := by
  refine HasCompactSupport.of_support_subset_isCompact hψs fun x hx => ?_
  by_contra hmem
  refine hx (Finset.sum_eq_zero fun i _ => ?_)
  have h : partialDeriv i ψ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hmem] with y hy
    simp [partialDeriv, fderiv_of_notMem_tsupport ℝ hy]
  rw [partialDeriv_congr_of_eventuallyEq h, partialDeriv_const]

/-- **`-ΔG = δ`**: `∫ G Δψ = -ψ(0)` for every `C²` function `ψ` with compact support. -/
theorem integral_newtonKernel_mul_laplacian (hψ : ContDiff ℝ 2 ψ) (hψs : HasCompactSupport ψ) :
    ∫ x, newtonKernel x * laplacian ψ x = -ψ 0 := by
  have hΔc := continuous_laplacian hψ
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have h1 : Tendsto (fun ε => ∫ x, regKernel ε x * laplacian ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, newtonKernel x * laplacian ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => newtonKernel x * ‖laplacian ψ x‖) ?_ ?_ ?_ ?_
    · filter_upwards [hpos] with ε hε
      exact ((contDiff_regKernel (n := 0) hε).continuous.mul hΔc).aestronglyMeasurable
    · filter_upwards with ε
      filter_upwards [Measure.ae_ne volume (0 : ℝ³)] with x hx
      rw [norm_mul, Real.norm_of_nonneg (regKernel_nonneg ε x)]
      exact mul_le_mul_of_nonneg_right (regKernel_le_newtonKernel ε hx) (norm_nonneg _)
    · exact integrable_newtonKernel_mul hΔc.norm (hasCompactSupport_laplacian hψs).norm
    · filter_upwards [Measure.ae_ne volume (0 : ℝ³)] with x hx
      rw [newtonKernel_eq]
      refine Tendsto.mul_const _ (Tendsto.const_mul _ ?_)
      have h0 : Tendsto (fun ε : ℝ => radiusSq x + ε ^ 2) (𝓝[>] 0) (𝓝 (radiusSq x)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
      exact h0.rpow_const (Or.inl (radiusSq_pos hx).ne')
  have h2 : Tendsto (fun ε : ℝ => ∫ w, newtonMollifier w * ψ (ε • w)) (𝓝[>] 0)
      (𝓝 (∫ w, newtonMollifier w * ψ 0)) := by
    obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψs
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w => ‖newtonMollifier w‖ * C) ?_ ?_ (integrable_newtonMollifier.norm.mul_const C) ?_
    · filter_upwards with ε
      exact integrable_newtonMollifier.aestronglyMeasurable.mul
        (hψ.continuous.comp (continuous_const_smul ε)).aestronglyMeasurable
    · filter_upwards with ε
      filter_upwards with w
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · filter_upwards with w
      refine Tendsto.const_mul _ (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      exact (hψ.continuous.comp (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
  rw [integral_mul_const, integral_newtonMollifier, one_mul] at h2
  refine tendsto_nhds_unique h1 (h2.neg.congr' ?_)
  filter_upwards [hpos] with ε hε
  exact (integral_regKernel_mul_laplacian hψ hψs hε).symm

/-! ### The potential of a charge density -/

/-- The Newtonian potential `∫ ρ(y)/(4π|x - y|) dy`. -/
noncomputable def newtonPotential (ρ : ℝ³ → ℝ) (x : ℝ³) : ℝ :=
  ∫ y, newtonKernel (x - y) * ρ y

theorem newtonPotential_eq_integral (ρ : ℝ³ → ℝ) (x : ℝ³) :
    newtonPotential ρ x = ∫ t, newtonKernel t * ρ (x - t) := by
  rw [newtonPotential, ← integral_sub_left_eq_self (fun t => newtonKernel t * ρ (x - t)) volume x]
  simp only [sub_sub_cancel]

theorem newtonPotential_eq_convolution (ρ : ℝ³ → ℝ) :
    newtonPotential ρ = newtonKernel ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ := by
  funext x
  rw [newtonPotential_eq_integral]
  rfl

theorem integrable_newtonKernel_sub_mul (hρ : Continuous ρ) (hρs : HasCompactSupport ρ) (x : ℝ³) :
    Integrable fun y => newtonKernel (x - y) * ρ y := by
  have h := integrable_newtonKernel_mul (f := fun t => ρ (x - t))
    (hρ.comp (continuous_const.sub continuous_id))
    (hρs.comp_homeomorph (Homeomorph.subLeft x))
  simpa only [sub_sub_cancel] using h.comp_sub_left x

/-- The potential of a `Cⁿ` density with compact support is `Cⁿ`. -/
theorem contDiff_newtonPotential {n : ℕ∞} (hρ : ContDiff ℝ n ρ) (hρs : HasCompactSupport ρ) :
    ContDiff ℝ n (newtonPotential ρ) := by
  rw [newtonPotential_eq_convolution]
  exact hρs.contDiff_convolution_right _ locallyIntegrable_newtonKernel hρ

/-- The derivative of the potential is the potential of the derivative of the density. -/
theorem partialDeriv_newtonPotential (hρ : ContDiff ℝ 1 ρ) (hρs : HasCompactSupport ρ)
    (i : Fin 3) : partialDeriv i (newtonPotential ρ) = newtonPotential (partialDeriv i ρ) := by
  funext x
  have h := hρs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_newtonKernel hρ x
  rw [← newtonPotential_eq_convolution] at h
  rw [partialDeriv, h.fderiv, convolution_precompR_apply _ locallyIntegrable_newtonKernel
    (hρs.fderiv ℝ) (hρ.continuous_fderiv one_ne_zero), newtonPotential_eq_convolution]
  rfl

theorem partialDeriv_comp_const_sub {f : ℝ³ → ℝ} (hf : Differentiable ℝ f) (x t : ℝ³)
    (i : Fin 3) : partialDeriv i (fun s => f (x - s)) t = -partialDeriv i f (x - t) := by
  have h : HasFDerivAt (fun s => f (x - s))
      ((fderiv ℝ f (x - t)).comp (-ContinuousLinearMap.id ℝ ℝ³)) t :=
    (hf (x - t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_sub x)
  simp [partialDeriv, h.fderiv]

theorem laplacian_comp_const_sub {f : ℝ³ → ℝ} (hf : ContDiff ℝ 2 f) (x t : ℝ³) :
    laplacian (fun s => f (x - s)) t = laplacian f (x - t) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (partialDeriv i fun s => f (x - s)) = fun s => -partialDeriv i f (x - s) :=
    funext fun s => partialDeriv_comp_const_sub (hf.differentiable two_ne_zero) x s i
  rw [h1, partialDeriv_neg, partialDeriv_comp_const_sub
    ((contDiff_partialDeriv (n := 1) hf).differentiable one_ne_zero), neg_neg]

/-- **Poisson's equation**: `-Δ(G * ρ) = ρ` for a `C²` density with compact support. -/
theorem laplacian_newtonPotential (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ) (x : ℝ³) :
    laplacian (newtonPotential ρ) x = -ρ x := by
  have hd : ∀ i, ContDiff ℝ 1 (partialDeriv i ρ) := fun i => contDiff_partialDeriv (n := 1) hρ
  have hds : ∀ i, HasCompactSupport (partialDeriv i ρ) := fun i =>
    hasCompactSupport_partialDeriv hρs
  have h1 : laplacian (newtonPotential ρ) x = newtonPotential (laplacian ρ) x := by
    simp only [laplacian, partialDeriv_newtonPotential (hρ.of_le one_le_two) hρs,
      partialDeriv_newtonPotential (hd _) (hds _), newtonPotential, Finset.mul_sum]
    rw [integral_finsetSum]
    exact fun i _ => integrable_newtonKernel_sub_mul (continuous_partialDeriv (hd i))
      (hasCompactSupport_partialDeriv (hds i)) x
  have h2 := integral_newtonKernel_mul_laplacian (ψ := fun t => ρ (x - t))
    (hρ.comp (contDiff_const.sub contDiff_id)) (hρs.comp_homeomorph (Homeomorph.subLeft x))
  simp only [laplacian_comp_const_sub hρ, sub_zero] at h2
  rw [h1, newtonPotential_eq_integral, h2]

/-! ### Decay at infinity -/

/-- `ρ` vanishes outside the ball `|x| ≤ R`. -/
def SupportedInRadius (ρ : ℝ³ → ℝ) (R : ℝ) : Prop :=
  ∀ y, R < radius y → ρ y = 0

theorem _root_.HasCompactSupport.exists_supportedInRadius (hρs : HasCompactSupport ρ) :
    ∃ R > 0, SupportedInRadius ρ R := by
  obtain ⟨C, hC⟩ := hρs.isCompact.exists_bound_of_continuousOn
    (continuous_radius (d := 3)).continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun y hy => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  exact absurd ((le_abs_self _).trans (hC y hmem)) (not_le.2 ((le_max_left C 1).trans_lt hy))

theorem sub_le_radius_sub_of_supported (hy : radius y ≤ R) (x : ℝ³) :
    radius x - R ≤ radius (x - y) :=
  le_trans (by linarith) (radius_sub_le_radius_sub x y)

/-- `|φ(x)| ≤ (∫|ρ|)/(2π|x|)` for `|x| ≥ 2R`. -/
theorem abs_newtonPotential_le (hρ : Continuous ρ) (hρs : HasCompactSupport ρ)
    (hR : SupportedInRadius ρ R) (hx : 2 * R ≤ radius x) (hx0 : 0 < radius x) :
    |newtonPotential ρ x| ≤ (2 * π * radius x)⁻¹ * ∫ y, |ρ y| := by
  rw [newtonPotential, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hρ.integrable_of_hasCompactSupport hρs).abs.const_mul _) (ae_of_all _ fun y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (newtonKernel_nonneg _), Real.norm_eq_abs]
  rcases le_or_gt (radius y) R with hy | hy
  swap
  · simp [hR y hy]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h := sub_le_radius_sub_of_supported hy x
  rw [newtonKernel, one_div]
  refine inv_anti₀ (by positivity) ?_
  nlinarith [Real.pi_pos]

theorem contDiffAt_newtonKernel (hx : x ≠ 0) {n : ℕ∞ω} : ContDiffAt ℝ n newtonKernel x := by
  rw [funext newtonKernel_eq]
  exact contDiffAt_const.mul (contDiffAt_radiusSq_rpow hx _)

/-- The derivative of the Newton kernel away from the origin. -/
theorem partialDeriv_newtonKernel (hx : x ≠ 0) (i : Fin 3) :
    DifferentiableAt ℝ newtonKernel x ∧
      partialDeriv i newtonKernel x = -(x i / (4 * π * radius x ^ 3)) := by
  refine ⟨(contDiffAt_newtonKernel hx (n := 1)).differentiableAt one_ne_zero, ?_⟩
  have h3 : radiusSq x ^ (-(3 / 2) : ℝ) = (radius x ^ 3)⁻¹ := by
    rw [← radius_sq, ← Real.rpow_natCast (radius x) 2, ← Real.rpow_mul (radius_nonneg x),
      ← Real.rpow_natCast (radius x) 3, ← Real.rpow_neg (radius_nonneg x)]
    norm_num
  rw [funext newtonKernel_eq, partialDeriv_const_mul _
      ((contDiffAt_radiusSq_rpow hx _ (n := 1)).differentiableAt one_ne_zero),
    partialDeriv_radiusSq_rpow hx, show (-(1 / 2) : ℝ) - 1 = -(3 / 2) by norm_num, h3]
  ring

/-- The Newton kernel is harmonic away from the origin. -/
theorem isHarmonicOn_newtonKernel : IsHarmonicOn newtonKernel {0}ᶜ := by
  refine ⟨fun x hx => (contDiffAt_newtonKernel hx).contDiffWithinAt, fun x hx => ?_⟩
  have hfun : newtonKernel = fun y => (4 * π)⁻¹ * (radiusSq y + 0) ^ (-(1 / 2) : ℝ) := by
    funext y
    rw [add_zero, newtonKernel_eq]
  rw [hfun, laplacian_inv_radius (by simpa using radiusSq_pos hx)]
  simp

theorem abs_partialDeriv_newtonKernel_le (hx : x ≠ 0) (i : Fin 3) :
    |partialDeriv i newtonKernel x| ≤ (4 * π * radius x ^ 2)⁻¹ := by
  have hr := radius_pos hx
  rw [(partialDeriv_newtonKernel hx i).2, abs_neg, abs_div,
    abs_of_pos (by positivity : 0 < 4 * π * radius x ^ 3), div_le_iff₀ (by positivity)]
  refine (abs_apply_le_radius x i).trans_eq ?_
  field_simp

/-- `|∂_i φ(x)| ≤ (∫|ρ|)/(π|x|²)` for `|x| > 2R`: differentiation under the integral. -/
theorem abs_partialDeriv_newtonPotential_le (hρ : ContDiff ℝ 1 ρ) (hρs : HasCompactSupport ρ)
    (hR : SupportedInRadius ρ R) (hR0 : 0 ≤ R) (hx : 2 * R < radius x) (i : Fin 3) :
    |partialDeriv i (newtonPotential ρ) x| ≤ (π * radius x ^ 2)⁻¹ * ∫ y, |ρ y| := by
  set e : ℝ³ := Pi.single i 1
  have h0 : x + (0 : ℝ) • e = x := by simp
  have hx0 : 0 < radius x := lt_of_le_of_lt (by positivity) hx
  set s : Set ℝ := {t | 2 * R < radius (x + t • e) ∧ radius x / √2 < radius (x + t • e)} with hs
  have hs0 : s ∈ 𝓝 (0 : ℝ) := by
    have hc : Tendsto (fun t : ℝ => radius (x + t • e)) (𝓝 0) (𝓝 (radius x)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by rw [h0])
    refine (hc.eventually_const_lt hx).and (hc.eventually_const_lt ?_)
    exact div_lt_self hx0 (by rw [Real.lt_sqrt zero_le_one]; norm_num)
  have hne : ∀ t ∈ s, ∀ y, radius y ≤ R → x + t • e - y ≠ 0 ∧
      (radius x / √2) / 2 ≤ radius (x + t • e - y) := by
    intro t ht y hy
    have h1 := sub_le_radius_sub_of_supported hy (x + t • e)
    have h2 : 0 < radius x / √2 := by positivity
    have h3 : (radius x / √2) / 2 ≤ radius (x + t • e - y) := by linarith [ht.1, ht.2]
    refine ⟨fun h => ?_, h3⟩
    rw [h, radius_zero] at h3
    linarith
  have hline : ∀ t ∈ s, ∀ y, radius y ≤ R →
      HasDerivAt (fun u : ℝ => newtonKernel (x + u • e - y))
        (partialDeriv i newtonKernel (x + t • e - y)) t := by
    intro t ht y hy
    have hd := (partialDeriv_newtonKernel (hne t ht y hy).1 i).1
    have he : x + t • e - y = (x - y) + t • e := by abel
    rw [he] at hd ⊢
    simpa only [add_sub_right_comm] using hasDerivAt_line_partialDeriv hd
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρs
  have hbound : ∀ t ∈ s, ∀ y,
      ‖partialDeriv i newtonKernel (x + t • e - y) * ρ y‖ ≤ 2 / (π * radius x ^ 2) * |ρ y| := by
    intro t ht y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt (radius y) R with hy | hy
    swap
    · simp [hR y hy]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    obtain ⟨hz, hr⟩ := hne t ht y hy
    refine (abs_partialDeriv_newtonKernel_le hz i).trans ?_
    have h2 : (radius x / √2 / 2) ^ 2 = radius x ^ 2 / 8 := by
      rw [div_pow, div_pow, Real.sq_sqrt zero_le_two]
      ring
    have h3 := pow_le_pow_left₀ (by positivity) hr 2
    rw [h2] at h3
    rw [inv_eq_one_div, div_le_div_iff₀ (by have := radius_pos hz; positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable
      (fun y => newtonKernel (x + t • e - y) * ρ y) volume := fun t =>
    ((measurable_newtonKernel.comp (measurable_const.sub measurable_id)).mul
      hρ.continuous.measurable).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable
      (fun y => partialDeriv i newtonKernel (x + (0 : ℝ) • e - y) * ρ y) volume := by
    have hm : Measurable (partialDeriv i newtonKernel) := measurable_fderiv_apply_const ℝ _ _
    exact ((hm.comp (measurable_const.sub measurable_id)).mul
      hρ.continuous.measurable).aestronglyMeasurable
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t y => newtonKernel (x + t • e - y) * ρ y)
    (F' := fun t y => partialDeriv i newtonKernel (x + t • e - y) * ρ y)
    (x₀ := (0 : ℝ)) (s := s) (bound := fun y => 2 / (π * radius x ^ 2) * |ρ y|) hs0
    (Eventually.of_forall hmeas)
    (by simpa only [h0] using integrable_newtonKernel_sub_mul hρ.continuous hρs x) hmeas'
    (ae_of_all _ fun y t ht => hbound t ht y) (hρi.abs.const_mul _)
    (ae_of_all _ fun y t ht => by
      rcases le_or_gt (radius y) R with hy | hy
      · exact (hline t ht y hy).mul_const _
      · simpa [hR y hy] using hasDerivAt_const t (0 : ℝ))).2
  have hφ := hasDerivAt_line_partialDeriv (f := newtonPotential ρ) (x := x) (i := i) (t := 0)
    (((contDiff_newtonPotential (n := 1) hρ hρs).differentiable one_ne_zero) _)
  have heq := hφ.unique hder
  rw [h0] at heq
  -- at `t = 0` the estimate is better than the uniform one
  rw [heq, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hρi.abs.const_mul _) (ae_of_all _ fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_or_gt (radius y) R with hy | hy
  swap
  · simp [hR y hy]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 := sub_le_radius_sub_of_supported hy x
  have h2 : radius x / 2 ≤ radius (x - y) := by linarith
  have hz : x - y ≠ 0 := by
    intro h
    rw [h, radius_zero] at h2
    linarith
  refine (abs_partialDeriv_newtonKernel_le hz i).trans (inv_anti₀ (by positivity) ?_)
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith [Real.pi_pos]

end PhysicsMath.Mathematics
