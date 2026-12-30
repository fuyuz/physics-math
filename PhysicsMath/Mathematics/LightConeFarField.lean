module

public import PhysicsMath.Mathematics.FarField
public import PhysicsMath.Mathematics.SliceIntegrals

/-!
# The retarded potential far away

For a unit vector `n` and fixed `u`, the retarded potential `φ` of a function `f` on `ℝ × ℝ³` that
vanishes outside a cylinder satisfies, as `r → ∞`,
`r φ(u + r, r n) → (1/4π) ∫ f(u + n·y, y) dy`.
For a function that changes slowly the right side is close to `(1/4π) ∫ f(u, y) dy`. Pure analysis;
no physical assumption is used.

## Main definitions
- `retardedSlice n f u = ∫ f(u + n·y, y) dy`

## Main results
- `hasDerivAt_retardedSlice`, `retardedSlice_partialDeriv_succ`
- `tendsto_mul_retardedPotential`
- `abs_integral_retardedSlice_sub_le`: the error of neglecting the retardation inside the support
-/

@[expose] public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real Matrix

namespace PhysicsMath.Mathematics

variable {f : (Fin 4 → ℝ) → ℝ} {R : ℝ} {n : Fin 3 → ℝ}

/-! ### The retarded slice -/

/-- The integral `∫ f(u + n·y, y) dy` over the light front with the normal `(1, n)`. -/
noncomputable def retardedSlice (n : Fin 3 → ℝ) (f : (Fin 4 → ℝ) → ℝ) (u : ℝ) : ℝ :=
  ∫ y : Fin 3 → ℝ, f (Fin.cons (u + n ⬝ᵥ y) y)

/-- `g(x) = f(x⁰ + n·x, x)`, whose slices are the light fronts of `f`. -/
private def shear (n : Fin 3 → ℝ) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  f (Fin.cons (x 0 + n ⬝ᵥ Fin.tail x) (Fin.tail x))

private noncomputable def shearL (n : Fin 3 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi <| Fin.cons
    (ContinuousLinearMap.proj 0 + ∑ i : Fin 3, n i • ContinuousLinearMap.proj i.succ)
    fun i => ContinuousLinearMap.proj i.succ

private theorem shear_eq (n : Fin 3 → ℝ) (f : (Fin 4 → ℝ) → ℝ) : shear n f = f ∘ shearL n := by
  funext x
  refine congrArg f (funext fun μ => ?_)
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [shearL, dotProduct, Fin.tail]
  · simp [shearL, Fin.tail]

private theorem contDiff_shear {m : WithTop ℕ∞} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (shear n f) := by
  rw [shear_eq]
  exact hf.comp (shearL n).contDiff

private theorem spatiallySupported_shear (hs : SpatiallySupported f R) :
    SpatiallySupported (shear n f) R := fun x hx => by
  refine hs _ ?_
  rwa [Fin.tail_cons (α := fun _ => ℝ)]

private theorem sliceIntegral_shear (n : Fin 3 → ℝ) (f : (Fin 4 → ℝ) → ℝ) :
    sliceIntegral (shear n f) (fun _ => 1) = retardedSlice n f := by
  funext u
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [shear, Fin.tail_cons (α := fun _ => ℝ), Fin.cons_zero, mul_one]

private theorem partialDeriv_shear (hf : Differentiable ℝ f) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (shear n f) x
      = fderiv ℝ f (shearL n x) (shearL n (Pi.single μ 1)) := by
  have h := (hf (shearL n x)).hasFDerivAt.comp x (shearL n).hasFDerivAt
  rw [shear_eq, partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply]

private theorem partialDeriv_zero_shear (hf : Differentiable ℝ f) :
    partialDeriv 0 (shear n f) = shear n (partialDeriv 0 f) := by
  funext x
  have e : shearL n (Pi.single 0 1) = Pi.single 0 1 := by
    funext μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp [shearL, Fin.succ_ne_zero]
    · simp [shearL, Fin.succ_ne_zero]
  rw [partialDeriv_shear hf, e, shear_eq, Function.comp_apply, partialDeriv]

private theorem partialDeriv_succ_shear (hf : Differentiable ℝ f) (i : Fin 3) (x : Fin 4 → ℝ) :
    partialDeriv i.succ (shear n f) x
      = shear n (partialDeriv i.succ f) x + n i * shear n (partialDeriv 0 f) x := by
  have e : shearL n (Pi.single i.succ 1) = Pi.single i.succ 1 + n i • Pi.single 0 1 := by
    funext μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [shearL, Pi.single_apply, Fin.succ_inj, (Fin.succ_ne_zero i).symm]
    · simp [shearL, Pi.single_apply, Fin.succ_inj, Fin.succ_ne_zero]
  rw [partialDeriv_shear hf, e, map_add, map_smul, shear_eq, shear_eq, smul_eq_mul]
  rfl

theorem hasDerivAt_retardedSlice (hf : ContDiff ℝ 1 f) (hs : SpatiallySupported f R) (u : ℝ) :
    HasDerivAt (retardedSlice n f) (retardedSlice n (partialDeriv 0 f) u) u := by
  have h := hasDerivAt_sliceIntegral (w := fun _ => (1 : ℝ)) (contDiff_shear (n := n) hf)
    (spatiallySupported_shear hs) continuous_const u
  rwa [partialDeriv_zero_shear (hf.differentiable one_ne_zero), sliceIntegral_shear,
    sliceIntegral_shear] at h

theorem contDiff_retardedSlice (hf : ContDiff ℝ ∞ f) (hs : SpatiallySupported f R) :
    ContDiff ℝ ∞ (retardedSlice n f) := by
  rw [← sliceIntegral_shear]
  exact contDiff_sliceIntegral (contDiff_shear hf) (spatiallySupported_shear hs) continuous_const

/-- On a light front a space derivative is a time derivative:
`∫ ∂_i f(u + n·y, y) dy = -n_i ∫ ∂_0 f(u + n·y, y) dy`. -/
theorem retardedSlice_partialDeriv_succ (hf : ContDiff ℝ 1 f) (hs : SpatiallySupported f R)
    (i : Fin 3) (u : ℝ) :
    retardedSlice n (partialDeriv i.succ f) u = -(n i * retardedSlice n (partialDeriv 0 f) u) := by
  have hd := hf.differentiable one_ne_zero
  have h := sliceIntegral_partialDeriv_succ (w := fun _ => (1 : ℝ)) (contDiff_shear (n := n) hf)
    (spatiallySupported_shear hs) contDiff_const i u
  have h0 : partialDeriv i (fun _ : Fin 3 → ℝ => (1 : ℝ)) = fun _ => 0 :=
    funext fun y => partialDeriv_const i 1 y
  have hi : ∀ μ, Integrable fun y =>
      shear n (partialDeriv μ f) (Fin.cons u y) * (1 : ℝ) := fun μ =>
    (spatiallySupported_shear (hs.partialDeriv μ)).integrable_slice
      (contDiff_shear (m := 0) (contDiff_zero.2 (continuous_partialDeriv hf))).continuous
      continuous_const u
  have e : sliceIntegral (partialDeriv i.succ (shear n f)) (fun _ => 1) u
      = retardedSlice n (partialDeriv i.succ f) u + n i * retardedSlice n (partialDeriv 0 f) u := by
    rw [← sliceIntegral_shear, ← sliceIntegral_shear]
    simp only [sliceIntegral]
    rw [← integral_const_mul, ← integral_add (hi i.succ) ((hi 0).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [partialDeriv_succ_shear hd]
    ring
  have z : sliceIntegral (shear n f) (fun _ => 0) u = 0 := by
    simp [sliceIntegral]
  rw [h0, z, neg_zero, e] at h
  linarith

/-! ### The far field -/

/-- **The far field of a retarded potential**:
`r φ(u + r, r n) → (1/4π) ∫ f(u + n·y, y) dy`. -/
theorem tendsto_mul_retardedPotential (hf : Continuous f) (hs : SpatiallySupported f R)
    (hn : radius n = 1) (u : ℝ) :
    Tendsto (fun r => r * retardedPotential f (Fin.cons (u + r) (r • n))) atTop
      (𝓝 ((4 * π)⁻¹ * retardedSlice n f u)) := by
  unfold retardedSlice
  set b := max R 0 with hb
  have hs' : ∀ (t : ℝ) (y : Fin 3 → ℝ), b < radius y → f (Fin.cons t y) = 0 := fun t y hy => by
    refine hs _ ?_
    rw [Fin.tail_cons (α := fun _ => ℝ)]
    exact (le_max_left _ _).trans_lt hy
  -- substitute `z = r n - y`
  have hrw : ∀ r, r * retardedPotential f (Fin.cons (u + r) (r • n))
      = ∫ y : Fin 3 → ℝ, r * newtonKernel (r • n - y)
          * f (Fin.cons (u - (radius (r • n - y) - r)) y) := by
    intro r
    rw [retardedPotential, ← integral_sub_left_eq_self _ volume (r • n), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have e : (Fin.cons (u + r) (r • n) : Fin 4 → ℝ) - lightShift (r • n - y)
        = Fin.cons (u - (radius (r • n - y) - r)) y := by
      funext μ
      refine Fin.cases ?_ (fun i => ?_) μ
      · simp only [lightShift, Pi.sub_apply, Fin.cons_zero]
        ring
      · simp only [lightShift, Pi.sub_apply, Fin.cons_succ]
        ring
    simp only [e, smul_eq_mul]
    ring
  simp only [hrw, ← integral_const_mul (4 * π)⁻¹]
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := u - b) (b := u + b)).prod
    (isCompact_closedBall (0 : Fin 3 → ℝ) b)).exists_bound_of_continuousOn
    (hf.comp continuous_finCons_prod).continuousOn
  refine tendsto_integral_filter_of_dominated_convergence
    ((closedBall (0 : Fin 3 → ℝ) b).indicator fun _ => (4 * π)⁻¹ * 2 * C) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun r => ?_
    refine Measurable.aestronglyMeasurable (Measurable.mul (Measurable.const_mul
      (measurable_newtonKernel.comp (measurable_const.sub measurable_id)) _) ?_)
    refine (hf.comp (continuous_finCons_prod.comp (Continuous.prodMk ?_ continuous_id))).measurable
    exact continuous_const.sub ((continuous_radius.comp
      (continuous_const.sub continuous_id)).sub continuous_const)
  · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * b)] with r hr0 hrb
    refine ae_of_all _ fun y => ?_
    rcases lt_or_ge b (radius y) with hy | hy
    · rw [hs' _ _ hy, mul_zero, norm_zero]
      refine indicator_nonneg (fun _ _ => ?_) _
      have h0 : (0 : ℝ) ≤ C := by
        have hb0 : 0 ≤ b := le_max_right _ _
        exact (norm_nonneg _).trans (hC (u, 0)
          ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hb0⟩)
      positivity
    · have hmem : y ∈ closedBall (0 : Fin 3 → ℝ) b :=
        mem_closedBall_zero_iff.2 ((norm_le_radius y).trans hy)
      rw [indicator_of_mem hmem]
      have hd := abs_le.1 ((abs_radius_smul_sub_sub_le hn hr0.le y).trans hy)
      have hdist : r / 2 ≤ radius (r • n - y) := by linarith [hd.1]
      have hpos : 0 < radius (r • n - y) := (half_pos hr0).trans_le hdist
      have hk : r * newtonKernel (r • n - y) ≤ (4 * π)⁻¹ * 2 := by
        have e : r * newtonKernel (r • n - y) = (4 * π)⁻¹ * (r / radius (r • n - y)) := by
          rw [newtonKernel]
          field_simp
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ hpos]
        linarith
      have hft : ‖f (Fin.cons (u - (radius (r • n - y) - r)) y)‖ ≤ C :=
        hC (u - (radius (r • n - y) - r), y)
          ⟨⟨by linarith [hd.2], by linarith [hd.1]⟩, hmem⟩
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hr0.le (newtonKernel_nonneg _))]
      exact mul_le_mul hk hft (norm_nonneg _) (by positivity)
  · exact (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  · refine ae_of_all _ fun y => ?_
    have hk : Tendsto (fun r => r * newtonKernel (r • n - y)) atTop (𝓝 ((4 * π)⁻¹)) := by
      have h := ((tendsto_radius_smul_sub_div hn y).inv₀ one_ne_zero).const_mul (4 * π)⁻¹
      rw [inv_one, mul_one] at h
      refine h.congr' (Eventually.of_forall fun r => ?_)
      simp only [newtonKernel, inv_div]
      ring
    refine hk.mul ?_
    have h := (tendsto_radius_smul_sub_sub hn y).const_sub u
    rw [sub_neg_eq_add] at h
    exact ((hf.comp (continuous_finCons_prod.comp
      (continuous_id.prodMk continuous_const))).tendsto _).comp h

/-- **Slow sources**: if `|∂_0 f(u + s, y)| ≤ M(y)` for `|s| ≤ R`, then neglecting the retardation
inside the support changes `∫ f(u + n·y, y) dy` by at most `R ∫ M`. -/
theorem abs_integral_retardedSlice_sub_le (hf : ContDiff ℝ 1 f) (hs : SpatiallySupported f R)
    (hR : 0 ≤ R) (hn : radius n = 1) (u : ℝ) {M : (Fin 3 → ℝ) → ℝ} (hM : Integrable M)
    (hbound : ∀ y, ∀ s ∈ Icc (-R) R, |partialDeriv 0 f (Fin.cons (u + s) y)| ≤ M y) :
    |retardedSlice n f u - ∫ y : Fin 3 → ℝ, f (Fin.cons u y)| ≤ R * ∫ y, M y := by
  unfold retardedSlice
  have hb : ∀ y : Fin 3 → ℝ, R < radius y → ∀ t, f (Fin.cons t y) = 0 := fun y hy t => by
    refine hs _ ?_
    rwa [Fin.tail_cons (α := fun _ => ℝ)]
  have hsupp : ∀ g : (Fin 3 → ℝ) → ℝ, Continuous g →
      Integrable fun y => f (Fin.cons (g y) y) := fun g hg => by
    refine (hf.continuous.comp (continuous_finCons_prod.comp (hg.prodMk continuous_id))
      ).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) R) fun y hy => ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact hb y (hy.trans_le (norm_le_radius y)) _
  have h1 := hsupp (fun y => u + n ⬝ᵥ y)
    (continuous_const.add (continuous_const.dotProduct continuous_id))
  have h2 := hsupp (fun _ => u) continuous_const
  rw [← integral_sub h1 h2, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hM.const_mul R) (ae_of_all _ fun y => ?_)
  have hM0 : 0 ≤ M y := (abs_nonneg _).trans (hbound y 0 ⟨by linarith, hR⟩)
  rcases lt_or_ge R (radius y) with hy | hy
  · rw [hb y hy, hb y hy, sub_zero, norm_zero]
    exact mul_nonneg hR hM0
  have hdot : |n ⬝ᵥ y| ≤ R := by
    have h := abs_dotProduct_le_radius_mul n y
    rw [hn, one_mul] at h
    exact h.trans hy
  have hline : ∀ s : ℝ, HasDerivAt (fun r => f (Fin.cons (u + r) y))
      (partialDeriv 0 f (Fin.cons (u + s) y)) s := by
    intro s
    have hc : HasDerivAt (fun r : ℝ => (Fin.cons (u + r) y : Fin 4 → ℝ)) (Pi.single 0 1) s := by
      refine hasDerivAt_pi.2 fun μ => ?_
      refine Fin.cases ?_ (fun i => ?_) μ
      · simp only [Fin.cons_zero, Pi.single_eq_same]
        exact (hasDerivAt_id' s).const_add u
      · simpa [Fin.succ_ne_zero] using hasDerivAt_const s (y i)
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hc
  have h := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => f (Fin.cons (u + r) y)) (C := M y)
    (fun s _ => (hline s).hasDerivWithinAt) (fun s hs' => hbound y s hs')
    (x := 0) (y := n ⬝ᵥ y) ⟨by linarith, hR⟩ (abs_le.1 hdot)
  simp only [add_zero, sub_zero, Real.norm_eq_abs] at h ⊢
  refine h.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hdot hM0

end PhysicsMath.Mathematics
