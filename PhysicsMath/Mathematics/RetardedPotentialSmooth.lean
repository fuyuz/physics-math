module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import PhysicsMath.Mathematics.NewtonPotential

/-!
# The retarded potential in three dimensions: definition and derivatives

The integral `∫ f(x - (|z|, z))/(4π|z|) dz` of a function `f` on `ℝ × ℝ³`, whose value at
`x = (t, y)` only uses `f` on the past light cone `(t - |z|, y - z)` of `x`. Pure analysis; no
physical assumption is used.

The function `f` is assumed to vanish outside a cylinder `|y| ≤ R`. Then every derivative in `x`
falls on `f`, since the kernel `1/|z|` is locally integrable. The file ends with the regularized
light cone `√(|z|² + ε²)`, with which the wave equation is proved in `RetardedPotential.lean`.

## Main definitions
- `retardedPotential f`, `SpatiallySupported f R`

## Main results
- `contDiff_retardedPotential`, `partialDeriv_retardedPotential`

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
    (μ : Fin 4) :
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

end PhysicsMath.Mathematics
