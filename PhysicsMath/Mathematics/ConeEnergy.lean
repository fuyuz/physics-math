module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhysicsMath.Mathematics.CompactParametricDeriv

/-!
# The energy method in a shrinking cone

Let `∂ₜe + div S = 0` with an energy density `e` and a flux `S` that is never larger than `e`. If
`e` vanishes on the ball of radius `R` around `x₀` at the time `0`, then it vanishes in the cone
`0 ≤ t`, `t + |x - x₀| < R`. The proof shows that `∫ w e dx` does not increase for a smooth weight
`w` whose support shrinks with speed `1`, so that no condition on `e` at infinity is needed. Pure
analysis; no physical assumption is used.

## Main results
- `eq_zero_of_cone_of_conservation`
- `exists_lt_forall_ball_eq_zero`: a ball on which a function of compact support vanishes
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ContDiff

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- The energy weighted with `expNegInvGlue (R - s - σ y)` does not increase, if `σ` is a
function with gradient `n` of length at most `1` that bounds the distance from `x₀`. -/
private theorem exists_hasDerivAt_weighted_energy_nonpos (b : OrthonormalBasis ι ℝ E)
    {e : ℝ × E → ℝ} {S : ι → ℝ × E → ℝ} (he : ContDiff ℝ 1 e) (hS : ∀ i, ContDiff ℝ 1 (S i))
    (hflux : ∀ p (n : ι → ℝ), ∑ i, n i ^ 2 ≤ 1 → 0 ≤ e p + ∑ i, n i * S i p)
    {x₀ : E} {R : ℝ}
    (hcons : ∀ s y, 0 ≤ s → s + ‖y - x₀‖ < R →
      fderiv ℝ e (s, y) (1, 0) + ∑ i, fderiv ℝ (S i) (s, y) (0, b i) = 0)
    {σ : E → ℝ} {n : ι → E → ℝ} (hσc : ContDiff ℝ 1 σ) (hσr : ∀ y, ‖y - x₀‖ ≤ σ y)
    (hσd : ∀ i y, fderiv ℝ σ y (b i) = n i y) (hnc : ∀ i, Continuous (n i))
    (hnσ : ∀ y, ∑ i, n i y ^ 2 ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ∃ D ≤ 0, HasDerivAt (fun q => ∫ y, expNegInvGlue (R - q - σ y) * e (q, y)) D s := by
  have hg : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff
  set w : ℝ × E → ℝ := fun p => expNegInvGlue (R - p.1 - σ p.2) with hw
  have hwc : ContDiff ℝ 1 w :=
    hg.comp ((contDiff_const.sub contDiff_fst).sub (hσc.comp contDiff_snd))
  set F : ℝ × E → ℝ := fun p => w p * e p with hF
  have hFc : ContDiff ℝ 1 F := hwc.mul he
  set K : Set E := closedBall x₀ (R + 1) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hχ0 : ∀ s, -1 < s → ∀ y ∉ K, R - s - σ y < 0 := by
    intro s hs y hy
    have h1 : R + 1 < ‖y - x₀‖ := by simpa [hK, dist_eq_norm] using hy
    linarith [hσr y]
  have hwK : ∀ s, -1 < s → ∀ y ∉ K, w (s, y) = 0 := fun s hs y hy =>
    expNegInvGlue.zero_of_nonpos (hχ0 s hs y hy).le
  have hsub : ∀ q ∈ ball s 1, ∀ y ∉ K, F (q, y) = 0 := by
    intro q hq y hy
    rw [mem_ball, Real.dist_eq] at hq
    simp only [hF, hwK q (by linarith [(abs_lt.1 hq).1]) y hy, zero_mul]
  refine ⟨_, ?_, hasDerivAt_integral_prod hFc hKc one_pos hsub⟩
  set a : E → ℝ := fun y => deriv expNegInvGlue (R - s - σ y) with ha
  set W : E → ℝ := fun y => w (s, y) with hW
  have hslice : ContDiff ℝ 1 fun y : E => ((s, y) : ℝ × E) := contDiff_prodMk_right s
  have hWc : ContDiff ℝ 1 W := hwc.comp hslice
  have hWs : HasCompactSupport W :=
    HasCompactSupport.intro hKc fun y hy => hwK s (by linarith) y hy
  have has : HasCompactSupport a := by
    refine HasCompactSupport.intro hKc fun y hy => ?_
    have h1 : expNegInvGlue =ᶠ[𝓝 (R - s - σ y)] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (hχ0 s (by linarith) y hy)] with q hq
      exact expNegInvGlue.zero_of_nonpos (le_of_lt hq)
    simp only [ha, h1.deriv_eq, deriv_const]
  have hac : Continuous a :=
    (hg.continuous_deriv le_rfl).comp (continuous_const.sub hσc.continuous)
  have hgd : ∀ q : ℝ, HasDerivAt expNegInvGlue (deriv expNegInvGlue q) q := fun q =>
    (hg.differentiable one_ne_zero q).hasDerivAt
  -- the derivatives of the weight
  have hWi : ∀ i y, fderiv ℝ W y (b i) = -(a y * n i y) := by
    intro i y
    have h1 : HasFDerivAt W (a y • -(fderiv ℝ σ y)) y :=
      (hgd _).comp_hasFDerivAt y
        ((hσc.differentiable one_ne_zero y).hasFDerivAt.const_sub (R - s))
    rw [h1.fderiv, _root_.smul_apply, _root_.neg_apply, hσd, smul_eq_mul, mul_neg]
  have hWt : ∀ y, fderiv ℝ w (s, y) (1, 0) = -a y := by
    intro y
    have h1 := (hwc.differentiable one_ne_zero (s, y)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))
    have h2 : HasDerivAt (fun q => w (q, y)) (a y * -1) s :=
      (hgd _).comp s (((hasDerivAt_id' s).const_sub R).sub_const (σ y))
    rw [h1.unique h2, mul_neg_one]
  -- integrability
  have hci : ∀ f : E → ℝ, Continuous f → Integrable fun y => W y * f y := fun f hf =>
    (hWc.continuous.mul hf).integrable_of_hasCompactSupport hWs.mul_right
  have hai : ∀ f : E → ℝ, Continuous f → Integrable fun y => a y * f y := fun f hf =>
    (hac.mul hf).integrable_of_hasCompactSupport has.mul_right
  have hdc : ∀ (f : ℝ × E → ℝ), ContDiff ℝ 1 f → ∀ v : ℝ × E,
      Continuous fun y => fderiv ℝ f (s, y) v := fun f hf v =>
    ((hf.continuous_fderiv one_ne_zero).comp hslice.continuous).clm_apply continuous_const
  have hSd : ∀ i y, fderiv ℝ (fun z => S i (s, z)) y (b i)
      = fderiv ℝ (S i) (s, y) (0, b i) := by
    intro i y
    have h1 := ((hS i).differentiable one_ne_zero (s, y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right s y)
    exact DFunLike.congr_fun h1.fderiv (b i)
  -- integration by parts in space
  have hparts : ∀ i, ∫ y, W y * fderiv ℝ (S i) (s, y) (0, b i)
      = ∫ y, a y * (n i y * S i (s, y)) := by
    intro i
    have hSs : ContDiff ℝ 1 fun y => S i (s, y) := (hS i).comp hslice
    have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := W)
      (g := fun y => S i (s, y)) (v := b i)
      (by
        refine ((hai _ ((hnc i).mul hSs.continuous)).neg).congr (ae_of_all _ fun y => ?_)
        simp only [Pi.neg_apply, Pi.mul_apply, hWi, neg_mul, mul_assoc])
      (by
        refine (hci _ (hdc _ (hS i) (0, b i))).congr (ae_of_all _ fun y => ?_)
        simp only [hSd])
      (hci _ hSs.continuous) (fun y _ => hWc.differentiable one_ne_zero y)
      (fun y _ => hSs.differentiable one_ne_zero y)
    simp only [hSd, hWi, neg_mul, integral_neg, neg_neg, mul_assoc] at key
    exact key
  have i1 : Integrable fun y => a y * e (s, y) := hai _ (he.continuous.comp hslice.continuous)
  have i2 : ∀ i, Integrable fun y => W y * fderiv ℝ (S i) (s, y) (0, b i) := fun i =>
    hci _ (hdc _ (hS i) _)
  have i3 : ∀ i, Integrable fun y => a y * (n i y * S i (s, y)) := fun i =>
    hai _ ((hnc i).mul ((hS i).continuous.comp hslice.continuous))
  -- the time derivative of the integrand, with the conservation law inside the cone
  have hdF : ∀ y, fderiv ℝ F (s, y) (1, 0)
      = -(a y * e (s, y)) - ∑ i, W y * fderiv ℝ (S i) (s, y) (0, b i) := by
    intro y
    have h1 : fderiv ℝ F (s, y) (1, 0)
        = W y * fderiv ℝ e (s, y) (1, 0) - a y * e (s, y) := by
      rw [hF, fderiv_fun_mul (hwc.differentiable one_ne_zero _)
        (he.differentiable one_ne_zero _)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hWt, hW]
      ring
    have h2 : W y * fderiv ℝ e (s, y) (1, 0)
        = -∑ i, W y * fderiv ℝ (S i) (s, y) (0, b i) := by
      rcases le_or_gt (R - s - σ y) 0 with hc | hc
      · have : W y = 0 := expNegInvGlue.zero_of_nonpos hc
        simp [this]
      · rw [eq_neg_of_add_eq_zero_left (hcons s y hs (by linarith [hσr y])), mul_neg,
          Finset.mul_sum]
    rw [h1, h2]
    ring
  have i2s : Integrable fun y => ∑ i, W y * fderiv ℝ (S i) (s, y) (0, b i) :=
    integrable_finsetSum _ fun i _ => i2 i
  have i3s : Integrable fun y => ∑ i, a y * (n i y * S i (s, y)) :=
    integrable_finsetSum _ fun i _ => i3 i
  have hD : ∫ y, fderiv ℝ F (s, y) (1, 0)
      = -∫ y, a y * (e (s, y) + ∑ i, n i y * S i (s, y)) := by
    have j1 : Integrable fun y => -(a y * e (s, y)) := i1.neg
    simp only [hdF, mul_add, Finset.mul_sum]
    rw [integral_sub j1 i2s, integral_neg, integral_add i1 i3s,
      integral_finsetSum _ fun i _ => i2 i, integral_finsetSum _ fun i _ => i3 i,
      Finset.sum_congr rfl fun i _ => hparts i]
    ring
  rw [hD, neg_nonpos]
  exact integral_nonneg fun y =>
    mul_nonneg expNegInvGlue.monotone.deriv_nonneg (hflux _ _ (hnσ y))

/-- **Local conservation with a flux not larger than the density gives propagation with speed at
most `1`.** The space directions are those of the orthonormal basis `b`. The flux condition says
that `e + n · S ≥ 0` for `|n| ≤ 1`; conservation is needed only inside the cone. -/
theorem eq_zero_of_cone_of_conservation (b : OrthonormalBasis ι ℝ E) {e : ℝ × E → ℝ}
    {S : ι → ℝ × E → ℝ} (he : ContDiff ℝ 1 e) (hS : ∀ i, ContDiff ℝ 1 (S i))
    (hflux : ∀ p (n : ι → ℝ), ∑ i, n i ^ 2 ≤ 1 → 0 ≤ e p + ∑ i, n i * S i p)
    {x₀ x : E} {R t : ℝ}
    (hcons : ∀ s y, 0 ≤ s → s + ‖y - x₀‖ < R →
      fderiv ℝ e (s, y) (1, 0) + ∑ i, fderiv ℝ (S i) (s, y) (0, b i) = 0)
    (h0 : ∀ y, ‖y - x₀‖ < R → e (0, y) = 0) (ht : 0 ≤ t) (hx : t + ‖x - x₀‖ < R) :
    e (t, x) = 0 := by
  have he0 : ∀ p, 0 ≤ e p := fun p => by simpa using hflux p 0 (by simp)
  -- the radius, smoothed
  obtain ⟨ε, hε, hεx⟩ : ∃ ε : ℝ, 0 < ε ∧ ‖x - x₀‖ + ε < R - t :=
    ⟨(R - t - ‖x - x₀‖) / 2, by linarith, by linarith⟩
  set σ : E → ℝ := fun y => √(ε ^ 2 + ‖y - x₀‖ ^ 2) with hσ
  have hpos : ∀ y : E, 0 < ε ^ 2 + ‖y - x₀‖ ^ 2 := fun y =>
    add_pos_of_pos_of_nonneg (pow_pos hε 2) (sq_nonneg _)
  have hσp : ∀ y, 0 < σ y := fun y => Real.sqrt_pos.2 (hpos y)
  have hσc : ContDiff ℝ 1 σ :=
    (contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sqrt fun y => (hpos y).ne'
  have hσr : ∀ y, ‖y - x₀‖ ≤ σ y := fun y =>
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hσx : σ x < R - t := by
    refine lt_of_le_of_lt ((Real.sqrt_le_left (add_nonneg (norm_nonneg _) hε.le)).2 ?_) hεx
    nlinarith [norm_nonneg (x - x₀)]
  -- the gradient of the smoothed radius has length at most `1`
  set n : ι → E → ℝ := fun i y => ⟪y - x₀, b i⟫_ℝ / σ y with hn
  have hσd : ∀ i y, fderiv ℝ σ y (b i) = n i y := by
    intro i y
    have h1 : HasFDerivAt (fun z : E => ε ^ 2 + ‖z - x₀‖ ^ 2)
        (2 • (innerSL ℝ (y - x₀))) y := by
      simpa using ((hasFDerivAt_id y).sub_const x₀).norm_sq.const_add (ε ^ 2)
    rw [(h1.sqrt (hpos y).ne').fderiv]
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      hn, hσ]
    ring
  have hnσ : ∀ y, ∑ i, n i y ^ 2 ≤ 1 := by
    intro y
    simp only [hn, div_pow, ← Finset.sum_div]
    rw [div_le_one (pow_pos (hσp y) 2), b.sum_sq_inner_left]
    exact pow_le_pow_left₀ (norm_nonneg _) (hσr y) 2
  -- the weight and the weighted energy
  have hg : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff
  set w : ℝ × E → ℝ := fun p => expNegInvGlue (R - p.1 - σ p.2) with hw
  have hwc : ContDiff ℝ 1 w :=
    hg.comp ((contDiff_const.sub contDiff_fst).sub (hσc.comp contDiff_snd))
  set F : ℝ × E → ℝ := fun p => w p * e p with hF
  have hFc : ContDiff ℝ 1 F := hwc.mul he
  have hF0 : ∀ q y, 0 ≤ F (q, y) := fun q y => mul_nonneg (expNegInvGlue.nonneg _) (he0 _)
  set K : Set E := closedBall x₀ (R + 1) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hχ0 : ∀ s, -1 < s → ∀ y ∉ K, R - s - σ y < 0 := by
    intro s hs y hy
    have h1 : R + 1 < ‖y - x₀‖ := by simpa [hK, dist_eq_norm] using hy
    linarith [hσr y]
  have hwK : ∀ s, -1 < s → ∀ y ∉ K, w (s, y) = 0 := fun s hs y hy =>
    expNegInvGlue.zero_of_nonpos (hχ0 s hs y hy).le
  set G : ℝ → ℝ := fun s => ∫ y, F (s, y) with hG
  have hnc : ∀ i, Continuous (n i) := fun i =>
    ((continuous_id.sub continuous_const).inner continuous_const).div hσc.continuous
      fun y => (hσp y).ne'
  have hderiv : ∀ s, 0 ≤ s → ∃ D ≤ 0, HasDerivAt G D s := fun s hs =>
    exists_hasDerivAt_weighted_energy_nonpos b he hS hflux hcons hσc hσr hσd hnc hnσ hs
  -- the weighted energy vanishes at the start, so it vanishes later
  have hG0 : G 0 = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    rcases le_or_gt (R - 0 - σ y) 0 with hc | hc
    · have : w (0, y) = 0 := expNegInvGlue.zero_of_nonpos hc
      simp [hF, this]
    · simp [hF, h0 y (by linarith [hσr y])]
  have hGt : G t ≤ 0 := by
    have hanti : AntitoneOn G (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (fun q hq => ?_) (fun q hq => ?_)
        fun q hq => ?_
      · obtain ⟨D, -, hD⟩ := hderiv q hq.1
        exact hD.continuousAt.continuousWithinAt
      · obtain ⟨D, -, hD⟩ := hderiv q (interior_subset hq).1
        exact hD.differentiableAt.differentiableWithinAt
      · obtain ⟨D, hD0, hD⟩ := hderiv q (interior_subset hq).1
        rw [hD.deriv]
        exact hD0
    exact (hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht).trans_eq hG0
  have hFt : F (t, x) = 0 := by
    have hslice : Continuous fun y => F (t, y) :=
      hFc.continuous.comp (continuous_const.prodMk continuous_id)
    have hs : HasCompactSupport fun y => F (t, y) :=
      HasCompactSupport.intro hKc fun y hy => by
        simp only [hF, hwK t (by linarith) y hy, zero_mul]
    have h1 : ∫ y, F (t, y) = 0 := le_antisymm hGt (integral_nonneg (hF0 t))
    rw [integral_eq_zero_iff_of_nonneg (hF0 t) (hslice.integrable_of_hasCompactSupport hs),
      hslice.ae_eq_iff_eq volume (continuous_zero : Continuous (0 : E → ℝ))] at h1
    exact congrFun h1 x
  have hwx : 0 < w (t, x) := expNegInvGlue.pos_of_pos (by linarith)
  exact (mul_eq_zero.1 hFt).resolve_left hwx.ne'

/-- If all points of the support of a function `f` of compact support are further than `r` from
`x`, then `f` vanishes on a ball around `x` with a radius larger than `r`. -/
theorem exists_lt_forall_ball_eq_zero {G F : Type*} [NormedAddCommGroup G] [Zero F] {f : G → F}
    (hf : HasCompactSupport f) {x : G} {r : ℝ} (h : ∀ y ∈ tsupport f, r < ‖x - y‖) :
    ∃ R, r < R ∧ ∀ y, ‖y - x‖ < R → f y = 0 := by
  rcases (tsupport f).eq_empty_or_nonempty with he | hne
  · refine ⟨r + 1, lt_add_one _, fun y _ => image_eq_zero_of_notMem_tsupport ?_⟩
    rw [he]
    exact notMem_empty y
  · obtain ⟨z, hz, hzd⟩ := hf.isCompact.exists_infDist_eq_dist hne x
    refine ⟨‖x - z‖, h z hz, fun y hy => image_eq_zero_of_notMem_tsupport fun hys => ?_⟩
    have h1 := infDist_le_dist_of_mem (x := x) hys
    rw [hzd, dist_eq_norm, dist_eq_norm, norm_sub_rev x y] at h1
    exact absurd hy (not_lt.2 h1)

end PhysicsMath.Mathematics
