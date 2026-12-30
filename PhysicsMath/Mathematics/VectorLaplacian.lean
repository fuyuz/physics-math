module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.RadialLaplacianPointwise

/-!
# The Laplacian of vector-valued functions on `Fin d → ℝ`, and integrals of translates

`vecLaplacian f = ∑ ∂_i ∂_i f` for a function with values in a normed space, its action on radial
complex functions, and differentiation of `q ↦ ∫ g(y) F(q - ι(y)) dμ(y)` for a kernel `F` that is
smooth on an open set. Pure analysis; no physical assumption is used.

## Main definitions
- `vecLaplacian f`: `Δf`

## Main results
- `vecLaplacian_sub`, `vecLaplacian_sum`, `vecLaplacian_comp_sub`: linearity and translations
- `vecLaplacian_partialDeriv`: `Δ` commutes with `∂_j` for a `C³` function
- `vecLaplacian_comp_radius`: `Δ u(r) = u'' + (d - 1) u'/r` for complex `u`
- `hasFDerivAt_integral_translate`: differentiation under the integral sign
- `partialDeriv_integral_translate`, `contDiffOn_integral_translate`
-/

@[expose] public section

open MeasureTheory Metric Set Filter Complex
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Laplacian `Δf = ∑ ∂_i ∂_i f` of a function with values in a normed space. -/
noncomputable def vecLaplacian (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) : E :=
  ∑ i, partialDeriv i (partialDeriv i f) x

theorem vecLaplacian_congr_of_eventuallyEq {f g : (Fin d → ℝ) → E} {x : Fin d → ℝ}
    (h : f =ᶠ[𝓝 x] g) : vecLaplacian f x = vecLaplacian g x :=
  Finset.sum_congr rfl fun i _ =>
    partialDeriv_congr_of_eventuallyEq (partialDeriv_eventuallyEq h i) i

/-- The Laplacian commutes with the partial derivatives of a `C³` function. -/
theorem vecLaplacian_partialDeriv {f : (Fin d → ℝ) → E} {x : Fin d → ℝ} (hf : ContDiffAt ℝ 3 f x)
    (j : Fin d) : vecLaplacian (partialDeriv j f) x = partialDeriv j (vecLaplacian f) x := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 f y := hf.eventually (by simp)
  have hd : ∀ i : Fin d, ContDiffAt ℝ 2 (partialDeriv i f) x := fun i =>
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have h : ∀ i, partialDeriv i (partialDeriv i (partialDeriv j f)) x
      = partialDeriv j (partialDeriv i (partialDeriv i f)) x := by
    intro i
    have e : partialDeriv i (partialDeriv j f) =ᶠ[𝓝 x] partialDeriv j (partialDeriv i f) := by
      filter_upwards [hev] with y hy
      exact partialDeriv_comm_of_contDiffAt (hy.of_le (by norm_num)) _ _
    rw [partialDeriv_congr_of_eventuallyEq e]
    exact partialDeriv_comm_of_contDiffAt (hd i) _ _
  have hs : vecLaplacian f = fun y => ∑ i, partialDeriv i (partialDeriv i f) y := rfl
  rw [hs, partialDeriv_sum fun i _ => differentiableAt_partialDeriv_of_contDiffAt (hd i) i]
  exact Finset.sum_congr rfl fun i _ => h i

/-- A real-linear continuous map commutes with the Laplacian of a `C²` function. -/
theorem vecLaplacian_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : (Fin d → ℝ) → E} {x : Fin d → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    vecLaplacian (fun y => L (f y)) x = L (vecLaplacian f x) := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  rw [vecLaplacian, vecLaplacian, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : partialDeriv i (fun y => L (f y)) =ᶠ[𝓝 x] fun y => L (partialDeriv i f y) := by
    filter_upwards [hev] with y hy
    exact partialDeriv_clm_comp L (hy.differentiableAt two_ne_zero) i
  rw [partialDeriv_congr_of_eventuallyEq e,
    partialDeriv_clm_comp L (differentiableAt_partialDeriv_of_contDiffAt hf i) i]

theorem vecLaplacian_sub {f g : (Fin d → ℝ) → E} {x : Fin d → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    vecLaplacian (fun y => f y - g y) x = vecLaplacian f x - vecLaplacian g x := by
  have ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y a b
    exact ⟨a.differentiableAt two_ne_zero, b.differentiableAt two_ne_zero⟩
  rw [vecLaplacian, vecLaplacian, vecLaplacian, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : partialDeriv i (fun y => f y - g y)
      =ᶠ[𝓝 x] fun y => partialDeriv i f y - partialDeriv i g y := by
    filter_upwards [ev] with y hy
    exact partialDeriv_sub hy.1 hy.2
  rw [partialDeriv_congr_of_eventuallyEq e,
    partialDeriv_sub (differentiableAt_partialDeriv_of_contDiffAt hf i)
      (differentiableAt_partialDeriv_of_contDiffAt hg i)]

theorem vecLaplacian_sum {ι : Type*} {s : Finset ι} {f : ι → (Fin d → ℝ) → E} {x : Fin d → ℝ}
    (hf : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x) :
    vecLaplacian (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, vecLaplacian (f j) x := by
  have ev : ∀ᶠ y in 𝓝 x, ∀ j ∈ s, DifferentiableAt ℝ (f j) y := by
    rw [Filter.eventually_all_finset]
    exact fun j hj => ((hf j hj).eventually (by simp)).mono fun y h =>
      h.differentiableAt two_ne_zero
  simp only [vecLaplacian]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : partialDeriv i (fun y => ∑ j ∈ s, f j y)
      =ᶠ[𝓝 x] fun y => ∑ j ∈ s, partialDeriv i (f j) y := by
    filter_upwards [ev] with y hy
    exact partialDeriv_sum hy
  rw [partialDeriv_congr_of_eventuallyEq e, partialDeriv_sum fun j hj =>
    differentiableAt_partialDeriv_of_contDiffAt (hf j hj) i]

/-- The Laplacian commutes with translations. -/
theorem vecLaplacian_comp_sub (f : (Fin d → ℝ) → E) (a x : Fin d → ℝ) :
    vecLaplacian (fun y => f (y - a)) x = vecLaplacian f (x - a) := by
  have h : ∀ (g : (Fin d → ℝ) → E) (i : Fin d),
      partialDeriv i (fun y => g (y - a)) = fun z => partialDeriv i g (z - a) :=
    fun g i => funext fun z => by rw [partialDeriv, partialDeriv, fderiv_comp_sub a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h f i, h _ i]

theorem vecLaplacian_eq_laplacian (f : (Fin d → ℝ) → ℝ) : vecLaplacian f = laplacian f :=
  rfl

/-- **The Laplacian of a complex radial function** away from the origin. -/
theorem vecLaplacian_comp_radius {u u' : ℝ → ℂ} {a : ℂ} {x : Fin d → ℝ} (hx : x ≠ 0)
    (hu : ∀ᶠ r in 𝓝 (radius x), HasDerivAt u (u' r) r) (hu' : HasDerivAt u' a (radius x))
    (h2 : ContDiffAt ℝ 2 (fun y => u (radius y)) x) :
    vecLaplacian (fun y => u (radius y)) x = a + (d - 1) * u' (radius x) / radius x := by
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (vecLaplacian (fun y => u (radius y)) x)
      = L a + (d - 1) * L (u' (radius x)) / radius x := by
    intro L
    rw [← vecLaplacian_clm_comp L h2, vecLaplacian_eq_laplacian]
    exact laplacian_comp_radius (u := fun r => L (u r)) (u' := fun r => L (u' r)) hx
      (hu.mono fun r hr => L.hasFDerivAt.comp_hasDerivAt r hr)
      (L.hasFDerivAt.comp_hasDerivAt _ hu')
  have e : ((d : ℂ) - 1) * u' (radius x) / radius x
      = ((((d : ℝ) - 1) / radius x : ℝ) : ℂ) * u' (radius x) := by
    push_cast
    ring
  rw [e]
  refine Complex.ext ?_ ?_
  · have h := key reCLM
    simp only [reCLM_apply] at h
    rw [h, add_re, re_ofReal_mul]
    ring
  · have h := key imCLM
    simp only [imCLM_apply] at h
    rw [h, add_im, im_ofReal_mul]
    ring

/-! ### Integrals of translates of a kernel -/

section Translate

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] {μ : Measure Y} {S : Set (Fin d → ℝ)} {K : Set Y}
  {ι : Y → Fin d → ℝ} {g : Y → ℂ}

/-- The points `q` for which `q - ι y` lies in `S` for every `y` in `K`. -/
def translateDomain (S : Set (Fin d → ℝ)) (ι : Y → Fin d → ℝ) (K : Set Y) : Set (Fin d → ℝ) :=
  {q | ∀ y ∈ K, q - ι y ∈ S}

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y] in
theorem isOpen_translateDomain (hS : IsOpen S) (hι : Continuous ι) (hK : IsCompact K) :
    IsOpen (translateDomain S ι K) := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  refine hK.eventually_forall_of_forall_eventually (P := fun p y => p - ι y ∈ S) fun y hy => ?_
  exact (continuous_fst.sub (hι.comp continuous_snd)).continuousAt.preimage_mem_nhds
    (hS.mem_nhds (hq y hy))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

private theorem aestronglyMeasurable_translate [T2Space Y] {F : (Fin d → ℝ) → G}
    (hF : ContinuousOn F S) (hι : Continuous ι) (hK : IsCompact K) (hg : Integrable g μ)
    (hg0 : ∀ y ∉ K, g y = 0) {q : Fin d → ℝ} (hq : q ∈ translateDomain S ι K) :
    AEStronglyMeasurable (fun y => g y • F (q - ι y)) μ := by
  have e : (fun y => g y • F (q - ι y)) = K.indicator fun y => g y • F (q - ι y) := by
    funext y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hg0 y hy, zero_smul]
  rw [e, aestronglyMeasurable_indicator_iff hK.measurableSet]
  refine (hg.aestronglyMeasurable.restrict).smul ?_
  exact (hF.comp (continuous_const.sub hι).continuousOn hq).aestronglyMeasurable hK.measurableSet

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
  [NormedSpace ℂ G] in
private theorem exists_bound_translate {F : (Fin d → ℝ) → G} (hF : ContinuousOn F S)
    (hι : Continuous ι) (hK : IsCompact K) {T : Set (Fin d → ℝ)} (hT : IsCompact T)
    (hTS : T ⊆ translateDomain S ι K) : ∃ C, ∀ q ∈ T, ∀ y ∈ K, ‖F (q - ι y)‖ ≤ C := by
  have hc : ContinuousOn (fun p : (Fin d → ℝ) × Y => F (p.1 - ι p.2)) (T ×ˢ K) :=
    hF.comp (continuous_fst.sub (hι.comp continuous_snd)).continuousOn
      fun p hp => hTS hp.1 p.2 hp.2
  obtain ⟨C, hC⟩ := (hT.prod hK).exists_bound_of_continuousOn hc
  exact ⟨C, fun q hq y hy => hC (q, y) ⟨hq, hy⟩⟩

omit [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] in
private theorem norm_smul_translate_le {F : (Fin d → ℝ) → G} {q : Fin d → ℝ} {C : ℝ}
    (hC : ∀ y ∈ K, ‖F (q - ι y)‖ ≤ C) (hg0 : ∀ y ∉ K, g y = 0) (y : Y) :
    ‖g y • F (q - ι y)‖ ≤ ‖g y‖ * C := by
  by_cases hy : y ∈ K
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)
  · simp [hg0 y hy]

/-- The integral of translates of a kernel converges. -/
theorem integrable_translate [T2Space Y] {F : (Fin d → ℝ) → G} (hF : ContinuousOn F S)
    (hι : Continuous ι) (hK : IsCompact K) (hg : Integrable g μ) (hg0 : ∀ y ∉ K, g y = 0)
    {q : Fin d → ℝ} (hq : q ∈ translateDomain S ι K) :
    Integrable (fun y => g y • F (q - ι y)) μ := by
  obtain ⟨C, hC⟩ := exists_bound_translate hF hι hK isCompact_singleton
    (singleton_subset_iff.2 hq)
  exact (hg.norm.mul_const C).mono' (aestronglyMeasurable_translate hF hι hK hg hg0 hq)
    (ae_of_all _ (norm_smul_translate_le (hC q rfl) hg0))

/-- **Differentiation under the integral sign** for translates of a kernel that is `C¹` on an open
set. -/
theorem hasFDerivAt_integral_translate [T2Space Y] {F : (Fin d → ℝ) → G} (hS : IsOpen S)
    (hF : ContDiffOn ℝ 1 F S) (hι : Continuous ι) (hK : IsCompact K) (hg : Integrable g μ)
    (hg0 : ∀ y ∉ K, g y = 0) {q : Fin d → ℝ} (hq : q ∈ translateDomain S ι K) :
    HasFDerivAt (fun p => ∫ y, g y • F (p - ι y) ∂μ)
      (∫ y, g y • fderiv ℝ F (q - ι y) ∂μ) q := by
  have hF' : ContinuousOn (fderiv ℝ F) S := hF.continuousOn_fderiv_of_isOpen hS le_rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_translateDomain hS hι hK) q hq
  have hsub : closedBall q (ε / 2) ⊆ translateDomain S ι K :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  obtain ⟨C, hC⟩ := exists_bound_translate hF' hι hK (isCompact_closedBall q (ε / 2)) hsub
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun p y => g y • F (p - ι y)) (F' := fun p y => g y • fderiv ℝ F (p - ι y))
    (bound := fun y => ‖g y‖ * C) (s := closedBall q (ε / 2))
    (closedBall_mem_nhds q (half_pos hε)) ?_
    (integrable_translate hF.continuousOn hι hK hg hg0 hq)
    (aestronglyMeasurable_translate hF' hι hK hg hg0 hq)
    (ae_of_all _ fun y p hp => norm_smul_translate_le (hC p hp) hg0 y) (hg.norm.mul_const C)
    (ae_of_all _ fun y p hp => ?_)
  · filter_upwards [closedBall_mem_nhds q (half_pos hε)] with p hp
    exact aestronglyMeasurable_translate hF.continuousOn hι hK hg hg0 (hsub hp)
  · by_cases hy : y ∈ K
    · have hd : DifferentiableAt ℝ F (p - ι y) :=
        (hF.contDiffAt (hS.mem_nhds (hsub hp y hy))).differentiableAt one_ne_zero
      exact (hd.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const (ι y))).const_smul (g y)
    · simp only [hg0 y hy, zero_smul]
      exact hasFDerivAt_const _ _

/-- A partial derivative of the integral is the integral of the partial derivative. -/
theorem partialDeriv_integral_translate [T2Space Y] [CompleteSpace G] {F : (Fin d → ℝ) → G}
    (hS : IsOpen S) (hF : ContDiffOn ℝ 1 F S) (hι : Continuous ι) (hK : IsCompact K)
    (hg : Integrable g μ) (hg0 : ∀ y ∉ K, g y = 0) {q : Fin d → ℝ}
    (hq : q ∈ translateDomain S ι K) (i : Fin d) :
    partialDeriv i (fun p => ∫ y, g y • F (p - ι y) ∂μ) q
      = ∫ y, g y • partialDeriv i F (q - ι y) ∂μ := by
  have hint := integrable_translate (hF.continuousOn_fderiv_of_isOpen hS le_rfl) hι hK hg hg0 hq
  rw [partialDeriv, (hasFDerivAt_integral_translate hS hF hι hK hg hg0 hq).fderiv,
    ContinuousLinearMap.integral_apply hint]
  rfl

/-- The integral of translates of a smooth kernel is smooth. -/
theorem contDiffOn_integral_translate [T2Space Y] {F : (Fin d → ℝ) → G} (hS : IsOpen S)
    (hι : Continuous ι) (hK : IsCompact K) (hg : Integrable g μ) (hg0 : ∀ y ∉ K, g y = 0)
    (n : ℕ) (hF : ContDiffOn ℝ n F S) :
    ContDiffOn ℝ n (fun p => ∫ y, g y • F (p - ι y) ∂μ) (translateDomain S ι K) := by
  have hV := isOpen_translateDomain hS hι hK
  induction n generalizing G with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero] at hF ⊢
    refine fun q hq => ContinuousAt.continuousWithinAt ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV q hq
    have hsub : closedBall q (ε / 2) ⊆ translateDomain S ι K :=
      (closedBall_subset_ball (half_lt_self hε)).trans hball
    obtain ⟨C, hC⟩ := exists_bound_translate hF hι hK (isCompact_closedBall q (ε / 2)) hsub
    refine continuousAt_of_dominated (bound := fun y => ‖g y‖ * C) ?_ ?_ (hg.norm.mul_const C) ?_
    · filter_upwards [closedBall_mem_nhds q (half_pos hε)] with p hp
      exact aestronglyMeasurable_translate hF hι hK hg hg0 (hsub hp)
    · filter_upwards [closedBall_mem_nhds q (half_pos hε)] with p hp
      exact ae_of_all _ (norm_smul_translate_le (hC p hp) hg0)
    · refine ae_of_all _ fun y => ?_
      by_cases hy : y ∈ K
      · have h : ContinuousAt (fun p => p - ι y) q :=
          (continuous_id.sub continuous_const).continuousAt
        have h' : ContinuousAt F ((fun p => p - ι y) q) := hF.continuousAt (hS.mem_nhds (hq y hy))
        exact (ContinuousAt.comp (f := fun p => p - ι y) (g := F) h' h).const_smul (g y)
      · simp only [hg0 y hy, zero_smul]
        exact continuousAt_const
  | succ n ih =>
    rw [Nat.cast_succ] at hF ⊢
    have h1 : ContDiffOn ℝ 1 F S := hF.of_le le_add_self
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hV).2 ⟨fun q hq =>
      (hasFDerivAt_integral_translate hS h1 hι hK hg hg0
        hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (ih ((contDiffOn_succ_iff_fderiv_of_isOpen hS).1 hF).2.2).congr fun q hq => ?_
    exact (hasFDerivAt_integral_translate hS h1 hι hK hg hg0 hq).fderiv

end Translate

end PhysicsMath.Mathematics
