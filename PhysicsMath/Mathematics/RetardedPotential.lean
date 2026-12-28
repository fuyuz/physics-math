module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import PhysicsMath.Mathematics.NewtonPotential

/-!
# The retarded potential in three dimensions

The integral `∫ f(x - (|z|, z))/(4π|z|) dz` of a function `f` on `ℝ × ℝ³`, whose value at
`x = (t, y)` only uses `f` on the past light cone `(t - |z|, y - z)` of `x`. Pure analysis; no
physical assumption is used.

The function `f` is assumed to vanish outside a cylinder `|y| ≤ R`. Then every derivative in `x`
falls on `f`, since the kernel `1/|z|` is locally integrable.

The wave equation is proved without surface integrals: `|z|` is regularized as `√(|z|² + ε²)`.
With `u(z) = g(√(|z|² + ε²), z)` the combination `(Δg - ∂_0² g)/(4π√(|z|² + ε²))` is `GΔu`, minus
a total divergence, plus two terms that vanish as `ε → 0`.

## Main definitions
- `retardedPotential f`, `SpatiallySupported f R`

## Main results
- `contDiff_retardedPotential`, `partialDeriv_retardedPotential`
- `integral_newtonKernel_mul_wave`: `∫ G (Δg - ∂_0² g)(|z|, z) dz = -g(0)`
- `wave_retardedPotential`: `(∂_0² - Δ) φ = f`

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §6.4
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

namespace PhysicsMath.Mathematics

/-- Points of three-dimensional space. -/
local notation "ℝ³" => (Fin 3 → ℝ)
/-- Points of `ℝ × ℝ³`; the component `0` is the time. -/
local notation "ℝ⁴" => (Fin 4 → ℝ)

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ⁴ → E} {g : ℝ⁴ → ℝ} {R : ℝ} {x : ℝ⁴}

/-- The point `(|z|, z)` of the light cone. -/
noncomputable def lightShift (z : ℝ³) : ℝ⁴ :=
  Fin.cons (radius z) z

/-- The retarded potential `∫ f(x - (|z|, z))/(4π|z|) dz`. -/
noncomputable def retardedPotential (f : ℝ⁴ → E) (x : ℝ⁴) : E :=
  ∫ z : ℝ³, newtonKernel z • f (x - lightShift z)

/-- `f` vanishes outside the cylinder `|y| ≤ R`. -/
def SpatiallySupported (f : ℝ⁴ → E) (R : ℝ) : Prop :=
  ∀ y, R < radius (Fin.tail y) → f y = 0

@[fun_prop]
theorem continuous_lightShift : Continuous lightShift :=
  continuous_radius.finCons continuous_id

@[simp]
theorem lightShift_zero_apply (z : ℝ³) : lightShift z 0 = radius z :=
  rfl

@[simp]
theorem tail_lightShift (z : ℝ³) : Fin.tail (lightShift z) = z :=
  Fin.tail_cons (α := fun _ => ℝ) _ _

theorem tail_sub (x y : ℝ⁴) : Fin.tail (x - y) = Fin.tail x - Fin.tail y :=
  rfl

theorem continuous_tail : Continuous fun x : ℝ⁴ => (Fin.tail x : ℝ³) :=
  continuous_pi fun i => continuous_apply i.succ

theorem radius_tail_le (x : ℝ⁴) : radius (Fin.tail x : ℝ³) ≤ 2 * ‖x‖ := by
  refine (radius_le_mul_norm _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by norm_num))
  · rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => norm_le_pi_norm x i.succ

omit [NormedSpace ℝ E] in
theorem SpatiallySupported.apply_sub_eq_zero (hf : SpatiallySupported f R) {z : ℝ³}
    (hz : R + radius (Fin.tail x : ℝ³) < radius z) : f (x - lightShift z) = 0 := by
  refine hf _ ?_
  rw [tail_sub, tail_lightShift]
  have h := radius_sub_le_radius_sub z (Fin.tail x : ℝ³)
  rw [radius_sub_comm] at h
  linarith

/-- Near every point the integrand lives in a fixed compact set and is bounded there. -/
theorem SpatiallySupported.exists_bound (hs : SpatiallySupported f R) (hf : Continuous f)
    (x₀ : ℝ⁴) : ∃ K : Set ℝ³, IsCompact K ∧ ∃ C : ℝ, ∀ x ∈ ball x₀ 1, ∀ z,
      ‖newtonKernel z • f (x - lightShift z)‖ ≤ K.indicator (fun z => newtonKernel z * C) z := by
  set M := R + 2 * (‖x₀‖ + 1)
  set K : Set ℝ³ := closedBall 0 M with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  have hL : IsCompact ((fun p : ℝ⁴ × ℝ³ => p.1 - lightShift p.2) '' (closedBall x₀ 1 ×ˢ K)) :=
    ((isCompact_closedBall x₀ 1).prod hK).image
      (continuous_fst.sub (continuous_lightShift.comp continuous_snd))
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨K, hK, C, fun x hx z => ?_⟩
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz, norm_smul, Real.norm_of_nonneg (newtonKernel_nonneg z)]
    exact mul_le_mul_of_nonneg_left
      (hC _ ⟨(x, z), ⟨ball_subset_closedBall hx, hz⟩, rfl⟩) (newtonKernel_nonneg z)
  · rw [indicator_of_notMem hz, hs.apply_sub_eq_zero, smul_zero, norm_zero]
    have h1 : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' x x₀
      rw [mem_ball_iff_norm] at hx
      linarith
    have h2 : M < ‖z‖ := by simpa [hKdef] using hz
    have h3 := radius_tail_le x
    have h4 := norm_le_radius z
    simp only [M] at h2
    linarith

theorem integrable_indicator_newtonKernel {K : Set ℝ³} (hK : IsCompact K) (C : ℝ) :
    Integrable (K.indicator fun z => newtonKernel z * C) :=
  IntegrableOn.integrable_indicator
    (Integrable.mul_const (locallyIntegrable_newtonKernel.integrableOn_isCompact hK) C)
    hK.measurableSet

theorem aestronglyMeasurable_retarded (hf : Continuous f) (x : ℝ⁴) :
    AEStronglyMeasurable (fun z => newtonKernel z • f (x - lightShift z)) volume :=
  measurable_newtonKernel.aestronglyMeasurable.smul
    (hf.comp (continuous_const.sub continuous_lightShift)).aestronglyMeasurable

theorem integrable_retarded (hf : Continuous f) (hs : SpatiallySupported f R) (x : ℝ⁴) :
    Integrable fun z => newtonKernel z • f (x - lightShift z) := by
  obtain ⟨K, hK, C, hC⟩ := hs.exists_bound hf x
  exact (integrable_indicator_newtonKernel hK C).mono' (aestronglyMeasurable_retarded hf x)
    (ae_of_all _ (hC x (mem_ball_self one_pos)))

theorem continuous_retardedPotential (hf : Continuous f) (hs : SpatiallySupported f R) :
    Continuous (retardedPotential f) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨K, hK, C, hC⟩ := hs.exists_bound hf x₀
  refine continuousAt_of_dominated (Eventually.of_forall (aestronglyMeasurable_retarded hf)) ?_
    (integrable_indicator_newtonKernel hK C) (ae_of_all _ fun z => ?_)
  · filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
    exact ae_of_all _ (hC x hx)
  · exact ((hf.comp (continuous_id.sub continuous_const)).const_smul (newtonKernel z)).continuousAt

theorem SpatiallySupported.fderiv (hs : SpatiallySupported f R) :
    SpatiallySupported (fderiv ℝ f) R := by
  intro y hy
  have h : f =ᶠ[𝓝 y] fun _ => (0 : E) := by
    have ho : IsOpen {w : ℝ⁴ | R < radius (Fin.tail w : ℝ³)} :=
      isOpen_lt continuous_const (continuous_radius.comp continuous_tail)
    filter_upwards [ho.mem_nhds hy] with w hw
    exact hs w hw
  rw [h.fderiv_eq]
  exact fderiv_const_apply 0

theorem SpatiallySupported.partialDeriv (hs : SpatiallySupported f R) (μ : Fin 4) :
    SpatiallySupported (partialDeriv μ f) R := fun y hy => by
  rw [PhysicsMath.Mathematics.partialDeriv, hs.fderiv y hy, _root_.zero_apply]

/-- The derivative of the retarded potential is the retarded potential of the derivative. -/
theorem hasFDerivAt_retardedPotential (hf : ContDiff ℝ 1 f) (hs : SpatiallySupported f R)
    (x₀ : ℝ⁴) :
    HasFDerivAt (retardedPotential f) (retardedPotential (fderiv ℝ f) x₀) x₀ := by
  have hd : Continuous (_root_.fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨K, hK, C, hC⟩ := hs.fderiv.exists_bound hd x₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ one_pos)
    (F := fun x z => newtonKernel z • f (x - lightShift z))
    (F' := fun x z => newtonKernel z • _root_.fderiv ℝ f (x - lightShift z))
    (Eventually.of_forall (aestronglyMeasurable_retarded hf.continuous))
    (integrable_retarded hf.continuous hs x₀) (aestronglyMeasurable_retarded hd x₀)
    (ae_of_all _ fun z x hx => hC x hx z) (integrable_indicator_newtonKernel hK C)
    (ae_of_all _ fun z x _ => ?_)
  have h : HasFDerivAt (fun x => f (x - lightShift z)) (_root_.fderiv ℝ f (x - lightShift z)) x :=
    (hasFDerivAt_comp_sub (lightShift z)).2 (hf.differentiable one_ne_zero _).hasFDerivAt
  exact h.const_smul (newtonKernel z)

/-- The retarded potential of a `Cⁿ` function is `Cⁿ`. -/
theorem contDiff_retardedPotential (n : ℕ) (hf : ContDiff ℝ n f) (hs : SpatiallySupported f R) :
    ContDiff ℝ n (retardedPotential f) := by
  induction n generalizing E with
  | zero =>
    exact contDiff_zero.2 (continuous_retardedPotential (contDiff_zero.1 hf) hs)
  | succ n ih =>
    have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    push_cast at hf ⊢
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨retardedPotential (_root_.fderiv ℝ f), ?_,
      hasFDerivAt_retardedPotential h1 hs⟩
    exact ih (hf.fderiv_right le_rfl) hs.fderiv

theorem partialDeriv_retardedPotential (hf : ContDiff ℝ 1 f) (hs : SpatiallySupported f R)
    [CompleteSpace E] (μ : Fin 4) :
    partialDeriv μ (retardedPotential f) = retardedPotential (partialDeriv μ f) := by
  funext x
  rw [partialDeriv, (hasFDerivAt_retardedPotential hf hs x).fderiv, retardedPotential,
    ContinuousLinearMap.integral_apply
      (integrable_retarded (hf.continuous_fderiv one_ne_zero) hs.fderiv x)]
  rfl

/-- The retarded potential at `x` only depends on `f` on the past light cone of `x`. -/
theorem retardedPotential_congr {f f' : ℝ⁴ → E} {x : ℝ⁴}
    (h : ∀ z, f (x - lightShift z) = f' (x - lightShift z)) :
    retardedPotential f x = retardedPotential f' x := by
  simp only [retardedPotential, h]

theorem retardedPotential_eq_zero_of_lt {t₀ : ℝ} (hf : ∀ y : ℝ⁴, y 0 < t₀ → f y = 0)
    (hx : x 0 < t₀) : retardedPotential f x = 0 := by
  have h : ∀ z, f (x - lightShift z) = 0 := fun z => by
    refine hf _ ?_
    rw [Pi.sub_apply, lightShift_zero_apply]
    linarith [radius_nonneg z]
  simp [retardedPotential, h]

/-! ### The regularized light cone -/

section Cone

variable {ε : ℝ}

/-- The regularized length `√(|z|² + ε²)`. -/
noncomputable def regRadius (ε : ℝ) (z : ℝ³) : ℝ :=
  √(radiusSq z + ε ^ 2)

/-- The point `(√(|z|² + ε²), z)`. -/
noncomputable def regShift (ε : ℝ) (z : ℝ³) : ℝ⁴ :=
  Fin.cons (regRadius ε z) z

theorem regRadius_pos (hε : 0 < ε) (z : ℝ³) : 0 < regRadius ε z :=
  Real.sqrt_pos.2 (radiusSq_add_sq_pos hε z)

theorem regRadius_sq (ε : ℝ) (z : ℝ³) : regRadius ε z ^ 2 = radiusSq z + ε ^ 2 :=
  Real.sq_sqrt (add_nonneg (radiusSq_nonneg z) (sq_nonneg ε))

theorem radius_le_regRadius (ε : ℝ) (z : ℝ³) : radius z ≤ regRadius ε z :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

theorem abs_le_regRadius (ε : ℝ) (z : ℝ³) : |ε| ≤ regRadius ε z := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (radiusSq_nonneg z))

theorem regKernel_eq_inv_regRadius (ε : ℝ) (z : ℝ³) :
    regKernel ε z = (4 * π)⁻¹ * (regRadius ε z)⁻¹ := by
  rw [regKernel, regRadius, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (add_nonneg (radiusSq_nonneg z) (sq_nonneg ε))]

theorem contDiff_regRadius (hε : 0 < ε) {n : ℕ∞ω} : ContDiff ℝ n (regRadius ε) :=
  (contDiff_radiusSq.add contDiff_const).sqrt fun z => (radiusSq_add_sq_pos hε z).ne'

theorem continuous_regShift : Continuous fun p : ℝ × ℝ³ => regShift p.1 p.2 := by
  refine Continuous.finCons ?_ continuous_snd
  unfold regRadius
  fun_prop

@[simp]
theorem regShift_zero_left (z : ℝ³) : regShift 0 z = lightShift z := by
  simp [regShift, lightShift, regRadius, radius]

@[simp]
theorem tail_regShift (ε : ℝ) (z : ℝ³) : Fin.tail (regShift ε z) = z :=
  Fin.tail_cons (α := fun _ => ℝ) _ _

/-- The embedding `z ↦ (0, z)`. -/
def spaceEmbedding : ℝ³ →L[ℝ] ℝ⁴ :=
  ContinuousLinearMap.pi (Fin.cons 0 fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)

@[simp]
theorem spaceEmbedding_apply (z : ℝ³) : spaceEmbedding z = Fin.cons 0 z := by
  funext μ
  refine Fin.cases ?_ (fun i => ?_) μ <;> simp [spaceEmbedding]

theorem spaceEmbedding_single (i : Fin 3) :
    spaceEmbedding (Pi.single i 1) = Pi.single i.succ 1 := by
  rw [spaceEmbedding_apply]
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp [(Fin.succ_ne_zero i).symm]
  · simp [Pi.single_apply, Fin.succ_inj]

theorem regShift_eq (ε : ℝ) :
    regShift ε = fun z => spaceEmbedding z + regRadius ε z • (Pi.single 0 1 : ℝ⁴) := by
  funext z μ
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp [regShift, Fin.succ_ne_zero]

theorem partialDeriv_regRadius (hε : 0 < ε) (i : Fin 3) (z : ℝ³) :
    partialDeriv i (regRadius ε) z = z i / regRadius ε z := by
  have hpos := radiusSq_add_sq_pos hε z
  have h : regRadius ε = fun y => (radiusSq y + ε ^ 2) ^ (1 / 2 : ℝ) :=
    funext fun y => Real.sqrt_eq_rpow _
  have h2 : (radiusSq z + ε ^ 2) ^ ((1 / 2 : ℝ) - 1) = (regRadius ε z)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hpos.le,
      ← Real.sqrt_eq_rpow, regRadius]
  conv_lhs => rw [h]
  rw [partialDeriv_radiusSq_add_rpow i hpos.ne', h2]
  ring

/-- The chain rule along the regularized cone: `∂_i [h(s, z)] = ∂_i h + (z_i/s) ∂_0 h`. -/
theorem partialDeriv_comp_regShift (hε : 0 < ε) {h : ℝ⁴ → ℝ} (hh : Differentiable ℝ h)
    (i : Fin 3) (z : ℝ³) :
    partialDeriv i (fun w => h (regShift ε w)) z
      = partialDeriv i.succ h (regShift ε z)
        + z i / regRadius ε z * partialDeriv 0 h (regShift ε z) := by
  have hr : HasFDerivAt (regRadius ε) (fderiv ℝ (regRadius ε) z) z :=
    ((contDiff_regRadius (n := 1) hε).differentiable one_ne_zero z).hasFDerivAt
  have hc : HasFDerivAt (regShift ε)
      (spaceEmbedding + (fderiv ℝ (regRadius ε) z).smulRight (Pi.single 0 1 : ℝ⁴)) z := by
    rw [regShift_eq]
    exact spaceEmbedding.hasFDerivAt.add (hr.smul_const _)
  have hcomp : HasFDerivAt (fun w => h (regShift ε w))
      ((fderiv ℝ h (regShift ε z)).comp
        (spaceEmbedding + (fderiv ℝ (regRadius ε) z).smulRight (Pi.single 0 1 : ℝ⁴))) z :=
    (hh _).hasFDerivAt.comp z hc
  have h1 : fderiv ℝ (regRadius ε) z (Pi.single i 1) = z i / regRadius ε z :=
    partialDeriv_regRadius hε i z
  rw [partialDeriv, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, spaceEmbedding_single, h1,
    smul_eq_mul]
  rfl

end Cone

/-! ### The wave equation -/

/-- `Δg - ∂_0² g`. -/
noncomputable def waveDefect (g : ℝ⁴ → ℝ) (y : ℝ⁴) : ℝ :=
  (∑ i : Fin 3, partialDeriv i.succ (partialDeriv i.succ g) y) - partialDeriv 0 (partialDeriv 0 g) y

theorem continuous_partialDeriv_partialDeriv (hg : ContDiff ℝ 2 g) (μ ν : Fin 4) :
    Continuous (partialDeriv μ (partialDeriv ν g)) :=
  continuous_partialDeriv (contDiff_partialDeriv (n := 1) hg)

theorem continuous_waveDefect (hg : ContDiff ℝ 2 g) : Continuous (waveDefect g) :=
  (continuous_finsetSum _ fun _ _ => continuous_partialDeriv_partialDeriv hg _ _).sub
    (continuous_partialDeriv_partialDeriv hg _ _)

theorem SpatiallySupported.waveDefect (hs : SpatiallySupported g R) :
    SpatiallySupported (waveDefect g) R := fun y hy => by
  have h : ∀ μ : Fin 4, PhysicsMath.Mathematics.partialDeriv μ
      (PhysicsMath.Mathematics.partialDeriv μ g) y = 0 :=
    fun μ => (hs.partialDeriv μ).partialDeriv μ y hy
  simp [PhysicsMath.Mathematics.waveDefect, h]

/-- The identity behind the wave equation, on the regularized cone:
`G_ε (Δg - ∂_0² g) = G_ε Δu - (2/4π) ∇·(z v/s²) - (ε²/s³) ∂_0² g/4π + 3 (ε²/s⁴) v/4π`. -/
theorem regKernel_mul_waveDefect {ε : ℝ} (hε : 0 < ε) (hg : ContDiff ℝ 2 g) (z : ℝ³) :
    regKernel ε z * waveDefect g (regShift ε z)
      = regKernel ε z * laplacian (fun w => g (regShift ε w)) z
        - 2 * (4 * π)⁻¹ * (∑ i, partialDeriv i
            (fun w => w i * (partialDeriv 0 g (regShift ε w) * (regRadius ε w ^ 2)⁻¹)) z)
        - (4 * π)⁻¹ * (ε ^ 2 / regRadius ε z ^ 3 * partialDeriv 0 (partialDeriv 0 g) (regShift ε z))
        + 3 * (4 * π)⁻¹ * (ε ^ 2 / regRadius ε z ^ 4 * partialDeriv 0 g (regShift ε z)) := by
  have hs : regRadius ε z ≠ 0 := (regRadius_pos hε z).ne'
  have hd : ∀ μ, Differentiable ℝ (partialDeriv μ g) := fun μ =>
    (contDiff_partialDeriv (n := 1) hg).differentiable one_ne_zero
  have hg1 : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hrad : Differentiable ℝ (regRadius ε) :=
    (contDiff_regRadius (n := 1) hε).differentiable one_ne_zero
  have hcone : Differentiable ℝ (regShift ε) := by
    rw [regShift_eq]
    exact spaceEmbedding.differentiable.add (hrad.smul_const _)
  have hcomp : ∀ h : ℝ⁴ → ℝ, Differentiable ℝ h → Differentiable ℝ fun w => h (regShift ε w) :=
    fun h hh => hh.comp hcone
  have hcoord : ∀ i : Fin 3, HasFDerivAt (fun w : ℝ³ => w i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) z := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
  have hcoordd : ∀ k : Fin 3, partialDeriv k (fun w : ℝ³ => w k) z = 1 := fun i => by
    simp [partialDeriv, (hcoord i).fderiv]
  have hinv : ∀ (i : Fin 3) (m : ℕ),
      DifferentiableAt ℝ (fun w => (regRadius ε w ^ m)⁻¹) z ∧
      partialDeriv i (fun w => (regRadius ε w ^ m)⁻¹) z
        = -(m * z i / regRadius ε z ^ (m + 2)) := by
    intro i m
    have h1 := ((hasDerivAt_pow m (regRadius ε z)).inv (pow_ne_zero m hs)).comp_hasFDerivAt z
      (hrad z).hasFDerivAt
    have h2 : HasFDerivAt (fun w => (regRadius ε w ^ m)⁻¹)
        ((-(m * regRadius ε z ^ (m - 1)) / (regRadius ε z ^ m) ^ 2) •
          fderiv ℝ (regRadius ε) z) z := h1
    have h3 : fderiv ℝ (regRadius ε) z (Pi.single i 1) = z i / regRadius ε z :=
      partialDeriv_regRadius hε i z
    refine ⟨h2.differentiableAt, ?_⟩
    rw [partialDeriv, h2.fderiv, _root_.smul_apply, smul_eq_mul, h3]
    cases m with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel]
      field_simp
      ring
  have hmul : ∀ (i : Fin 3) (a b : ℝ³ → ℝ), DifferentiableAt ℝ a z → DifferentiableAt ℝ b z →
      partialDeriv i (fun w => a w * b w) z
        = a z * partialDeriv i b z + b z * partialDeriv i a z := by
    intro i a b ha hb
    simp only [partialDeriv, fderiv_fun_mul ha hb, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul]
  have hlap : ∀ i : Fin 3,
      partialDeriv i (partialDeriv i fun w => g (regShift ε w)) z
      = partialDeriv i.succ (partialDeriv i.succ g) (regShift ε z)
        + z i / regRadius ε z * partialDeriv 0 (partialDeriv i.succ g) (regShift ε z)
        + (z i / regRadius ε z *
            (partialDeriv i.succ (partialDeriv 0 g) (regShift ε z)
              + z i / regRadius ε z * partialDeriv 0 (partialDeriv 0 g) (regShift ε z))
          + partialDeriv 0 g (regShift ε z)
            * ((regRadius ε z)⁻¹ - z i ^ 2 / regRadius ε z ^ 3)) := by
    intro i
    have h1 : (partialDeriv i fun w => g (regShift ε w))
        = fun w => partialDeriv i.succ g (regShift ε w)
          + w i * (regRadius ε w ^ 1)⁻¹ * partialDeriv 0 g (regShift ε w) := by
      funext w
      rw [partialDeriv_comp_regShift hε hg1, pow_one, div_eq_mul_inv]
    have hq : DifferentiableAt ℝ (fun w => w i * (regRadius ε w ^ 1)⁻¹) z :=
      (hcoord i).differentiableAt.fun_mul (hinv i 1).1
    rw [h1, partialDeriv_add (hcomp _ (hd _) z) (hq.fun_mul (hcomp _ (hd 0) z)),
      partialDeriv_comp_regShift hε (hd _), hmul i _ _ hq (hcomp _ (hd 0) z),
      partialDeriv_comp_regShift hε (hd 0),
      hmul i _ _ (hcoord i).differentiableAt (hinv i 1).1, hcoordd, (hinv i 1).2]
    push_cast
    field_simp
    ring
  have hflux : ∀ i : Fin 3, partialDeriv i
        (fun w => w i * (partialDeriv 0 g (regShift ε w) * (regRadius ε w ^ 2)⁻¹)) z
      = partialDeriv 0 g (regShift ε z) * ((regRadius ε z ^ 2)⁻¹ - 2 * z i ^ 2 / regRadius ε z ^ 4)
        + z i / regRadius ε z ^ 2 *
          (partialDeriv i.succ (partialDeriv 0 g) (regShift ε z)
            + z i / regRadius ε z * partialDeriv 0 (partialDeriv 0 g) (regShift ε z)) := by
    intro i
    rw [hmul i _ _ (hcoord i).differentiableAt ((hcomp _ (hd 0) z).fun_mul (hinv i 2).1), hcoordd,
      hmul i _ _ (hcomp _ (hd 0) z) (hinv i 2).1, partialDeriv_comp_regShift hε (hd 0),
      (hinv i 2).2]
    push_cast
    field_simp
    ring
  have hsw : ∀ i : Fin 3, partialDeriv 0 (partialDeriv i.succ g) (regShift ε z)
      = partialDeriv i.succ (partialDeriv 0 g) (regShift ε z) :=
    fun i => partialDeriv_comm hg _ _ _
  have hsq : regRadius ε z ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + ε ^ 2 := by
    rw [regRadius_sq, radiusSq, Fin.sum_univ_three]
  have he : ε ^ 2 = regRadius ε z ^ 2 - (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by
    rw [hsq]
    ring
  rw [regKernel_eq_inv_regRadius]
  simp only [laplacian, waveDefect, hlap, hflux, hsw, Fin.sum_univ_three]
  rw [he]
  field_simp
  ring

/-- `1/|z|²` is locally integrable in three dimensions. -/
theorem locallyIntegrable_inv_radius_sq :
    LocallyIntegrable fun z : ℝ³ => (radius z ^ 2)⁻¹ := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2) (by simp)
    (by rw [Module.finrank_fin_fun]; norm_num)
    (ae_of_all _ fun z => ?_)
    (continuous_radius.measurable.pow_const 2).inv.aestronglyMeasurable
  rw [Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)), one_mul,
    Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  exact inv_anti₀ (pow_pos (norm_pos_iff.2 hz) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_radius z) 2)

/-- On the regularized cone a spatially supported function lives in a fixed ball. -/
theorem SpatiallySupported.apply_regShift_eq_zero {h : ℝ⁴ → ℝ} (hs : SpatiallySupported h R)
    (ε : ℝ) {z : ℝ³} (hz : z ∉ closedBall (0 : ℝ³) R) : h (regShift ε z) = 0 := by
  refine hs _ ?_
  rw [tail_regShift]
  have h1 : R < ‖z‖ := by simpa using hz
  exact h1.trans_le (norm_le_radius z)

/-- A continuous spatially supported function is bounded on the regularized cones. -/
theorem SpatiallySupported.exists_bound_regShift {h : ℝ⁴ → ℝ} (hs : SpatiallySupported h R)
    (hh : Continuous h) : ∃ C, 0 ≤ C ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ z, |h (regShift ε z)| ≤ C := by
  have hK : IsCompact ((fun p : ℝ × ℝ³ => regShift p.1 p.2) ''
      (Icc (0 : ℝ) 1 ×ˢ closedBall 0 R)) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image continuous_regShift
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun ε hε z => ?_⟩
  by_cases hz : z ∈ closedBall (0 : ℝ³) R
  · exact (hC _ ⟨(ε, z), ⟨hε, hz⟩, rfl⟩).trans (le_max_left _ _)
  · rw [hs.apply_regShift_eq_zero ε hz, abs_zero]
    exact le_max_right _ _

/-- **The retarded potential inverts the wave operator**:
`∫ (Δg - ∂_0² g)(|z|, z)/(4π|z|) dz = -g(0)`. -/
theorem integral_newtonKernel_mul_wave (hg : ContDiff ℝ 2 g) (hs : SpatiallySupported g R) :
    ∫ z, newtonKernel z * waveDefect g (lightShift z) = -g 0 := by
  have hgc : Continuous g := hg.continuous
  have h1c : Continuous (partialDeriv 0 g) := continuous_partialDeriv (hg.of_le one_le_two)
  have h2c : Continuous (partialDeriv 0 (partialDeriv 0 g)) :=
    continuous_partialDeriv_partialDeriv hg 0 0
  have h1s := hs.partialDeriv 0
  have h2s := h1s.partialDeriv 0
  have hDc := continuous_waveDefect hg
  have hDs := hs.waveDefect
  obtain ⟨C0, -, hC0⟩ := hs.exists_bound_regShift hgc
  obtain ⟨C1, hC1p, hC1⟩ := h1s.exists_bound_regShift h1c
  obtain ⟨C2, hC2p, hC2⟩ := h2s.exists_bound_regShift h2c
  obtain ⟨CD, -, hCD⟩ := hDs.exists_bound_regShift hDc
  set K : Set ℝ³ := closedBall 0 R with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  have hIoo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcone : ∀ (h : ℝ⁴ → ℝ), Continuous h → ∀ ε : ℝ, Continuous fun z => h (regShift ε z) :=
    fun h hh ε => hh.comp (continuous_regShift.comp (continuous_const.prodMk continuous_id))
  have hlim : ∀ (h : ℝ⁴ → ℝ), Continuous h → ∀ z,
      Tendsto (fun ε => h (regShift ε z)) (𝓝[>] 0) (𝓝 (h (lightShift z))) := by
    intro h hh z
    have hc : Continuous fun ε : ℝ => h (regShift ε z) :=
      hh.comp (continuous_regShift.comp (continuous_id.prodMk continuous_const))
    have := hc.tendsto 0
    rw [regShift_zero_left] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hGlim : ∀ z : ℝ³, z ≠ 0 →
      Tendsto (fun ε => regKernel ε z) (𝓝[>] 0) (𝓝 (newtonKernel z)) := by
    intro z hz
    rw [newtonKernel_eq]
    refine Tendsto.const_mul _ (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have h3 : Tendsto (fun ε : ℝ => radiusSq z + ε ^ 2) (𝓝 0) (𝓝 (radiusSq z)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact h3.rpow_const (Or.inl (radiusSq_pos hz).ne')
  -- the left side tends to the integral over the light cone
  have hL : Tendsto (fun ε => ∫ z, regKernel ε z * waveDefect g (regShift ε z)) (𝓝[>] 0)
      (𝓝 (∫ z, newtonKernel z * waveDefect g (lightShift z))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (K.indicator fun z => newtonKernel z * CD) ?_ ?_
      (integrable_indicator_newtonKernel hK CD) ?_
    · filter_upwards [hIoo] with ε hε
      exact ((contDiff_regKernel (n := 0) hε.1).continuous.mul
        (hcone _ hDc ε)).aestronglyMeasurable
    · filter_upwards [hIoo] with ε hε
      filter_upwards [Measure.ae_ne volume (0 : ℝ³)] with z hz
      by_cases hzK : z ∈ K
      · rw [indicator_of_mem hzK, norm_mul, Real.norm_of_nonneg (regKernel_nonneg _ _),
          Real.norm_eq_abs]
        exact mul_le_mul (regKernel_le_newtonKernel ε hz) (hCD ε (Ioo_subset_Icc_self hε) z)
          (abs_nonneg _) (newtonKernel_nonneg z)
      · rw [indicator_of_notMem hzK, hDs.apply_regShift_eq_zero ε hzK, mul_zero, norm_zero]
    · filter_upwards [Measure.ae_ne volume (0 : ℝ³)] with z hz
      exact (hGlim z hz).mul (hlim _ hDc z)
  -- the four terms on the right side
  have hA : Tendsto (fun ε => ∫ w, newtonMollifier w * g (regShift ε (ε • w))) (𝓝[>] 0)
      (𝓝 (∫ w, newtonMollifier w * g 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w => ‖newtonMollifier w‖ * C0) ?_ ?_ (integrable_newtonMollifier.norm.mul_const C0) ?_
    · filter_upwards with ε
      exact integrable_newtonMollifier.aestronglyMeasurable.mul
        ((hcone _ hgc ε).comp (continuous_const_smul ε)).aestronglyMeasurable
    · filter_upwards [hIoo] with ε hε
      filter_upwards with w
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC0 ε (Ioo_subset_Icc_self hε) _) (norm_nonneg _)
    · filter_upwards with w
      refine Tendsto.const_mul _ (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      have hc : Continuous fun ε : ℝ => g (regShift ε (ε • w)) :=
        hgc.comp (continuous_regShift.comp (continuous_id.prodMk (continuous_id.smul
          continuous_const)))
      refine hc.tendsto' _ _ ?_
      have : regShift 0 ((0 : ℝ) • w) = 0 := by
        rw [regShift_zero_left, zero_smul]
        funext μ
        refine Fin.cases ?_ (fun i => ?_) μ <;> simp [lightShift]
      rw [this]
  have hB : Tendsto (fun ε => ∫ z, ε ^ 2 / regRadius ε z ^ 3
      * partialDeriv 0 (partialDeriv 0 g) (regShift ε z)) (𝓝[>] 0) (𝓝 (∫ _ : ℝ³, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (K.indicator fun z => newtonKernel z * (4 * π * C2)) ?_ ?_
      (integrable_indicator_newtonKernel hK _) ?_
    · filter_upwards [hIoo] with ε hε
      exact ((continuous_const.div ((contDiff_regRadius (n := 0) hε.1).continuous.pow 3)
        fun z => pow_ne_zero 3 (regRadius_pos hε.1 z).ne').mul
          (hcone _ h2c ε)).aestronglyMeasurable
    · filter_upwards [hIoo] with ε hε
      filter_upwards [Measure.ae_ne volume (0 : ℝ³)] with z hz
      by_cases hzK : z ∈ K
      swap
      · rw [indicator_of_notMem hzK, h2s.apply_regShift_eq_zero ε hzK, mul_zero, norm_zero]
      have hr := radius_pos hz
      have hs' := regRadius_pos hε.1 z
      have hle : ε ^ 2 / regRadius ε z ^ 3 ≤ (radius z)⁻¹ := by
        have he : ε ≤ regRadius ε z := (le_abs_self ε).trans (abs_le_regRadius ε z)
        have h3 : ε ^ 2 / regRadius ε z ^ 3 ≤ (regRadius ε z)⁻¹ := by
          rw [div_le_iff₀ (pow_pos hs' 3)]
          have : (regRadius ε z)⁻¹ * regRadius ε z ^ 3 = regRadius ε z ^ 2 := by
            field_simp
          rw [this]
          exact pow_le_pow_left₀ hε.1.le he 2
        exact h3.trans (inv_anti₀ hr (radius_le_regRadius ε z))
      have hG : newtonKernel z * (4 * π * C2) = (radius z)⁻¹ * C2 := by
        rw [newtonKernel]
        field_simp
      rw [indicator_of_mem hzK, norm_mul,
        Real.norm_of_nonneg (div_nonneg (sq_nonneg ε) (pow_pos hs' 3).le), Real.norm_eq_abs, hG]
      exact mul_le_mul hle (hC2 ε (Ioo_subset_Icc_self hε) z) (abs_nonneg _)
        (inv_nonneg.2 hr.le)
    · filter_upwards [Measure.ae_ne volume (0 : ℝ³)] with z hz
      have h3 : Tendsto (fun ε : ℝ => ε ^ 2 / regRadius ε z ^ 3) (𝓝 0)
          (𝓝 (0 ^ 2 / regRadius 0 z ^ 3)) := by
        refine (continuous_pow 2).continuousAt.div ?_ (pow_ne_zero 3 ?_)
        · unfold regRadius
          fun_prop
        · simpa [regRadius] using (Real.sqrt_pos.2 (radiusSq_pos hz)).ne'
      rw [zero_pow two_ne_zero, zero_div] at h3
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds h3).mul (hlim _ h2c z)
  have hC : Tendsto (fun ε => ∫ z, ε ^ 2 / regRadius ε z ^ 4 * partialDeriv 0 g (regShift ε z))
      (𝓝[>] 0) (𝓝 (∫ _ : ℝ³, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (K.indicator fun z => (radius z ^ 2)⁻¹ * C1) ?_ ?_
      (IntegrableOn.integrable_indicator
        (Integrable.mul_const (locallyIntegrable_inv_radius_sq.integrableOn_isCompact hK) C1)
        hK.measurableSet) ?_
    · filter_upwards [hIoo] with ε hε
      exact ((continuous_const.div ((contDiff_regRadius (n := 0) hε.1).continuous.pow 4)
        fun z => pow_ne_zero 4 (regRadius_pos hε.1 z).ne').mul
          (hcone _ h1c ε)).aestronglyMeasurable
    · filter_upwards [hIoo] with ε hε
      filter_upwards [Measure.ae_ne volume (0 : ℝ³)] with z hz
      by_cases hzK : z ∈ K
      swap
      · rw [indicator_of_notMem hzK, h1s.apply_regShift_eq_zero ε hzK, mul_zero, norm_zero]
      have hr := radius_pos hz
      have hs' := regRadius_pos hε.1 z
      have hle : ε ^ 2 / regRadius ε z ^ 4 ≤ (radius z ^ 2)⁻¹ := by
        have he : ε ≤ regRadius ε z := (le_abs_self ε).trans (abs_le_regRadius ε z)
        have h3 : ε ^ 2 / regRadius ε z ^ 4 ≤ (regRadius ε z ^ 2)⁻¹ := by
          rw [div_le_iff₀ (pow_pos hs' 4)]
          have : (regRadius ε z ^ 2)⁻¹ * regRadius ε z ^ 4 = regRadius ε z ^ 2 := by
            field_simp
          rw [this]
          exact pow_le_pow_left₀ hε.1.le he 2
        exact h3.trans (inv_anti₀ (pow_pos hr 2)
          (pow_le_pow_left₀ hr.le (radius_le_regRadius ε z) 2))
      rw [indicator_of_mem hzK, norm_mul,
        Real.norm_of_nonneg (div_nonneg (sq_nonneg ε) (pow_pos hs' 4).le), Real.norm_eq_abs]
      exact mul_le_mul hle (hC1 ε (Ioo_subset_Icc_self hε) z) (abs_nonneg _)
        (inv_nonneg.2 (sq_nonneg _))
    · filter_upwards [Measure.ae_ne volume (0 : ℝ³)] with z hz
      have h3 : Tendsto (fun ε : ℝ => ε ^ 2 / regRadius ε z ^ 4) (𝓝 0)
          (𝓝 (0 ^ 2 / regRadius 0 z ^ 4)) := by
        refine (continuous_pow 2).continuousAt.div ?_ (pow_ne_zero 4 ?_)
        · unfold regRadius
          fun_prop
        · simpa [regRadius] using (Real.sqrt_pos.2 (radiusSq_pos hz)).ne'
      rw [zero_pow two_ne_zero, zero_div] at h3
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds h3).mul (hlim _ h1c z)
  rw [integral_mul_const, integral_newtonMollifier, one_mul] at hA
  rw [integral_zero] at hB hC
  have hR : Tendsto (fun ε => ∫ z, regKernel ε z * waveDefect g (regShift ε z)) (𝓝[>] 0)
      (𝓝 (-g 0 - (4 * π)⁻¹ * 0 + 3 * (4 * π)⁻¹ * 0)) := by
    refine ((hA.neg.sub (hB.const_mul _)).add (hC.const_mul _)).congr' ?_
    filter_upwards [hIoo] with ε hε
    have hε0 := hε.1
    have hrad : ContDiff ℝ 2 (regRadius ε) := contDiff_regRadius hε0
    have hcone2 : ContDiff ℝ 2 (regShift ε) := by
      rw [regShift_eq]
      exact spaceEmbedding.contDiff.add (hrad.smul contDiff_const)
    have hu : ContDiff ℝ 2 fun z => g (regShift ε z) := hg.comp hcone2
    have hus : HasCompactSupport fun z => g (regShift ε z) :=
      HasCompactSupport.intro hK fun z hz => hs.apply_regShift_eq_zero ε hz
    set W : Fin 3 → ℝ³ → ℝ := fun i w =>
      w i * (partialDeriv 0 g (regShift ε w) * (regRadius ε w ^ 2)⁻¹) with hW
    have hWc : ∀ i, ContDiff ℝ 1 (W i) := fun i =>
      (contDiff_pi.1 contDiff_id i).mul
        (((contDiff_partialDeriv (n := 1) hg).comp (hcone2.of_le one_le_two)).mul
          (((hrad.of_le one_le_two).pow 2).inv fun z => pow_ne_zero 2 (regRadius_pos hε0 z).ne'))
    have hWs : ∀ i, HasCompactSupport (W i) := fun i =>
      HasCompactSupport.intro hK fun z hz => by
        simp only [hW, h1s.apply_regShift_eq_zero ε hz, zero_mul, mul_zero]
    have hGc : Continuous (regKernel ε) := (contDiff_regKernel (n := 0) hε0).continuous
    have i1 : Integrable fun z => regKernel ε z * laplacian (fun w => g (regShift ε w)) z :=
      integrable_mul_of_hasCompactSupport hGc (continuous_laplacian hu)
        (hasCompactSupport_laplacian hus)
    have i2 : ∀ i, Integrable fun z => partialDeriv i (W i) z := fun i =>
      (continuous_partialDeriv (hWc i)).integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv (hWs i))
    have i2s : Integrable fun z => ∑ i, partialDeriv i (W i) z :=
      integrable_finsetSum _ fun i _ => i2 i
    have i3 : Integrable fun z => ε ^ 2 / regRadius ε z ^ 3
        * partialDeriv 0 (partialDeriv 0 g) (regShift ε z) := by
      refine ((continuous_const.div ((contDiff_regRadius (n := 0) hε0).continuous.pow 3)
        fun z => pow_ne_zero 3 (regRadius_pos hε0 z).ne').mul
          (hcone _ h2c ε)).integrable_of_hasCompactSupport ?_
      exact HasCompactSupport.intro hK fun z hz => by
        simp only [Pi.mul_apply, h2s.apply_regShift_eq_zero ε hz, mul_zero]
    have i4 : Integrable fun z => ε ^ 2 / regRadius ε z ^ 4 * partialDeriv 0 g (regShift ε z) := by
      refine ((continuous_const.div ((contDiff_regRadius (n := 0) hε0).continuous.pow 4)
        fun z => pow_ne_zero 4 (regRadius_pos hε0 z).ne').mul
          (hcone _ h1c ε)).integrable_of_hasCompactSupport ?_
      exact HasCompactSupport.intro hK fun z hz => by
        simp only [Pi.mul_apply, h1s.apply_regShift_eq_zero ε hz, mul_zero]
    have hdiv : ∫ z, ∑ i, partialDeriv i (W i) z = 0 := by
      rw [integral_finsetSum _ fun i _ => i2 i]
      exact Finset.sum_eq_zero fun i _ => integral_partialDeriv_eq_zero (hWc i) (hWs i) i
    rw [integral_congr_ae (ae_of_all _ fun z => regKernel_mul_waveDefect hε0 hg z)]
    rw [integral_add ((i1.sub' (i2s.const_mul _)).sub' (i3.const_mul _)) (i4.const_mul _),
      integral_sub (i1.sub' (i2s.const_mul _)) (i3.const_mul _),
      integral_sub i1 (i2s.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, hdiv, integral_regKernel_mul_laplacian hu hus hε0, mul_zero, sub_zero]
  have := tendsto_nhds_unique hL hR
  rw [this]
  ring

/-- **The wave equation** `(∂_0² - Δ) φ = ρ` for the retarded potential `φ` of a `C²` function `ρ`
that vanishes outside a cylinder. -/
theorem wave_retardedPotential {ρ : ℝ⁴ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hs : SpatiallySupported ρ R)
    (x : ℝ⁴) :
    partialDeriv 0 (partialDeriv 0 (retardedPotential ρ)) x
      - ∑ i : Fin 3, partialDeriv i.succ (partialDeriv i.succ (retardedPotential ρ)) x = ρ x := by
  have hd : ∀ μ, ContDiff ℝ 1 (partialDeriv μ ρ) := fun μ => contDiff_partialDeriv (n := 1) hρ
  have hdd : ∀ μ, Continuous (partialDeriv μ (partialDeriv μ ρ)) := fun μ =>
    continuous_partialDeriv_partialDeriv hρ μ μ
  have hdds : ∀ μ, SpatiallySupported (partialDeriv μ (partialDeriv μ ρ)) R := fun μ =>
    (hs.partialDeriv μ).partialDeriv μ
  have h2 : ∀ μ, partialDeriv μ (partialDeriv μ (retardedPotential ρ)) x
      = retardedPotential (partialDeriv μ (partialDeriv μ ρ)) x := by
    intro μ
    rw [partialDeriv_retardedPotential (hρ.of_le one_le_two) hs,
      partialDeriv_retardedPotential (hd μ) (hs.partialDeriv μ)]
  -- apply the identity on the cone to `y ↦ ρ (x - y)`
  set g : ℝ⁴ → ℝ := fun y => ρ (x - y) with hgdef
  have hg : ContDiff ℝ 2 g := hρ.comp (contDiff_const.sub contDiff_id)
  have hgs : SpatiallySupported g (R + radius (Fin.tail x : ℝ³)) := by
    intro y hy
    refine hs _ ?_
    rw [tail_sub]
    have h := radius_sub_le_radius_sub (Fin.tail y : ℝ³) (Fin.tail x)
    rw [radius_sub_comm] at h
    linarith
  have hfirst : ∀ (μ : Fin 4) (f : ℝ⁴ → ℝ), Differentiable ℝ f →
      (partialDeriv μ fun y => f (x - y)) = fun y => -partialDeriv μ f (x - y) := by
    intro μ f hf
    funext y
    have h : HasFDerivAt (fun y => f (x - y))
        ((fderiv ℝ f (x - y)).comp (-ContinuousLinearMap.id ℝ ℝ⁴)) y :=
      (hf (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    simp [partialDeriv, h.fderiv]
  have hsecond : ∀ μ y, partialDeriv μ (partialDeriv μ g) y
      = partialDeriv μ (partialDeriv μ ρ) (x - y) := by
    intro μ y
    rw [hgdef, hfirst μ ρ (hρ.differentiable two_ne_zero), partialDeriv_neg,
      hfirst μ _ ((hd μ).differentiable one_ne_zero), neg_neg]
  have h := integral_newtonKernel_mul_wave hg hgs
  have hint : ∀ μ, Integrable fun z =>
      newtonKernel z * partialDeriv μ (partialDeriv μ ρ) (x - lightShift z) := fun μ => by
    simpa only [smul_eq_mul] using integrable_retarded (hdd μ) (hdds μ) x
  have hsum : Integrable fun z => ∑ i : Fin 3,
      newtonKernel z * partialDeriv i.succ (partialDeriv i.succ ρ) (x - lightShift z) :=
    integrable_finsetSum _ fun i _ => hint _
  have e : ∀ z, newtonKernel z * waveDefect g (lightShift z)
      = (∑ i : Fin 3, newtonKernel z * partialDeriv i.succ (partialDeriv i.succ ρ)
          (x - lightShift z))
        - newtonKernel z * partialDeriv 0 (partialDeriv 0 ρ) (x - lightShift z) := by
    intro z
    simp only [waveDefect, hsecond, mul_sub, Finset.mul_sum]
  rw [integral_congr_ae (ae_of_all _ e), integral_sub hsum (hint 0),
    integral_finsetSum _ fun i _ => hint _] at h
  have h0 : g 0 = ρ x := by simp [hgdef]
  simp only [h2, retardedPotential, smul_eq_mul]
  linarith

end PhysicsMath.Mathematics
