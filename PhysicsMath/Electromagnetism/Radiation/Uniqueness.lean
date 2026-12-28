module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PhysicsMath.Electromagnetism.Maxwell.ChargeConservation
public import PhysicsMath.Electromagnetism.Radiation.Poynting
public import PhysicsMath.Electromagnetism.Radiation.Retarded

/-!
# Uniqueness and the finite speed of propagation

The fields of a solution of Maxwell's equations inside the double cone
`|t - t₁| + |x - x₀| < R` are determined by the current in the cone and by the fields on the ball
`|x - x₀| < R` at the time `t₁`. Hence two solutions with the same current whose fields agree at one
time have the same fields at all times, without any condition at infinity, and the retarded
solution is the only one without a field before the source is switched on.

The proof uses the energy `∫ w u dx` with a smooth weight `w` whose support shrinks with the
speed of light. It does not increase, since `|S| ≤ u`; no surface integral is needed.

## Physical assumptions
- The field equations `SolvesMaxwell`, which follow from stationary action.

## Main results
- `fields_eq_zero_of_cone`: the finite speed of propagation
- `fields_eq_of_cone`: the fields in the cone depend only on the current in the cone and on the
  fields on its base
- `fields_eq_of_eq_at_time`: uniqueness
- `fields_eq_retardedSolution`: the retarded solution

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §6.4, §6.7
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §62
-/

@[expose] public section

open MeasureTheory Set Filter Metric PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology ContDiff

namespace PhysicsMath.Electromagnetism.Radiation

variable {A A' : Potential} {J J' : Current}

/-- Differentiation of an integral over space with respect to time. -/
theorem hasDerivAt_integral_space {F : FourVector → ℝ} (hF : ContDiff ℝ 1 F) {K : Set Space}
    (hK : IsCompact K) {t : ℝ} (hs : ∀ s ∈ ball t 1, ∀ y ∉ K, F (Fin.cons s y) = 0) :
    HasDerivAt (fun s => ∫ y, F (Fin.cons s y)) (∫ y, partialDeriv 0 F (Fin.cons t y)) t := by
  have hcons : Continuous fun p : ℝ × Space => (Fin.cons p.1 p.2 : FourVector) :=
    continuous_fst.finCons (A := fun _ : Fin 4 => ℝ) continuous_snd
  have hslice : ∀ s : ℝ, Continuous fun y : Space => (Fin.cons s y : FourVector) := fun s =>
    continuous_const.finCons continuous_id
  have hd : Continuous (partialDeriv 0 F) := continuous_partialDeriv hF
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn
    (hd.comp hcons).continuousOn
  have h0 : ∀ s ∈ ball t 1, ∀ y ∉ K, partialDeriv 0 F (Fin.cons s y) = 0 := by
    intro s hsb y hy
    have ho : IsOpen (ball t 1 ×ˢ Kᶜ) := isOpen_ball.prod hK.isClosed.isOpen_compl
    have h1 : ∀ᶠ p : ℝ × Space in 𝓝 (s, y), F (Fin.cons p.1 p.2) = 0 := by
      filter_upwards [ho.mem_nhds ⟨hsb, hy⟩] with p hp
      exact hs _ hp.1 _ hp.2
    have h2 : ∀ᶠ z in 𝓝 (Fin.cons s y : FourVector), F z = 0 := by
      have hc : Continuous fun z : FourVector => (z 0, (Fin.tail z : Space)) :=
        (continuous_apply 0).prodMk continuous_tail
      have h3 := hc.tendsto (Fin.cons s y)
      rw [Fin.cons_zero, Fin.tail_cons] at h3
      filter_upwards [h3.eventually h1] with z hz
      rwa [Fin.cons_self_tail] at hz
    have h4 : F =ᶠ[𝓝 (Fin.cons s y : FourVector)] fun _ => (0 : ℝ) := h2
    rw [partialDeriv, h4.fderiv_eq]
    simp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s y => F (Fin.cons s y)) (F' := fun s y => partialDeriv 0 F (Fin.cons s y))
    (bound := K.indicator fun _ => C) (ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (hF.continuous.comp (hslice s)).aestronglyMeasurable)
    ((hF.continuous.comp (hslice t)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun y hy => hs t (mem_ball_self one_pos) y hy))
    (hd.comp (hslice t)).aestronglyMeasurable (ae_of_all _ fun y s hsb => ?_)
    (IntegrableOn.integrable_indicator (integrableOn_const hK.measure_lt_top.ne)
      hK.measurableSet) (ae_of_all _ fun y s _ => ?_)).2
  · by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact hC (s, y) ⟨ball_subset_closedBall hsb, hy⟩
    · rw [indicator_of_notMem hy, h0 s hsb y hy, norm_zero]
  · have h1 : HasDerivAt (fun u : ℝ => (Fin.cons u y : FourVector)) (Pi.single 0 1) s := by
      refine hasDerivAt_pi.2 fun μ => ?_
      refine Fin.cases ?_ (fun i => ?_) μ
      · simpa using hasDerivAt_id' s
      · simpa [Fin.succ_ne_zero] using hasDerivAt_const s (y i)
    exact (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1

/-- `u + n · (E × B) ≥ 0` for `|n| ≤ 1`: energy is not transported faster than light. -/
theorem energyDensity_add_flux_nonneg (A : Potential) (x : FourVector) {n : Fin 3 → ℝ}
    (hn : ∑ i, n i ^ 2 ≤ 1) : 0 ≤ energyDensity A x + ∑ i, n i * poyntingVector A x i := by
  simp only [energyDensity, poyntingVector, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hn ⊢
  set E := electricField A x
  set B := magneticField A x
  have hB : 0 ≤ (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) * (1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith [sq_nonneg (E 0 + (B 1 * n 2 - B 2 * n 1)), sq_nonneg (E 1 + (B 2 * n 0 - B 0 * n 2)),
    sq_nonneg (E 2 + (B 0 * n 1 - B 1 * n 0)), sq_nonneg (B 0 * n 0 + B 1 * n 1 + B 2 * n 2), hB]

theorem energyDensity_nonneg (A : Potential) (x : FourVector) : 0 ≤ energyDensity A x :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) zero_le_two

theorem fields_eq_zero_of_energyDensity_eq_zero {x : FourVector} (h : energyDensity A x = 0) :
    electricField A x = 0 ∧ magneticField A x = 0 := by
  have h1 : ∑ i, electricField A x i ^ 2 + ∑ i, magneticField A x i ^ 2 = 0 := by
    rw [energyDensity] at h
    linarith
  obtain ⟨hE, hB⟩ := (add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun i _ => sq_nonneg (electricField A x i))
    (Finset.sum_nonneg fun i _ => sq_nonneg (magneticField A x i))).1 h1
  constructor
  · funext i
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hE i (Finset.mem_univ i))
  · funext i
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hB i (Finset.mem_univ i))

/-- **Finite speed of propagation.** If there is no current in the double cone
`|t - t₁| + |x - x₀| < R` and no field on its base at the time `t₁`, then there is no field in the
cone. -/
theorem fields_eq_zero_of_cone (h : SolvesMaxwell J A) {t₁ R : ℝ} {x₀ : Space}
    (hJ : ∀ z : FourVector, |z 0 - t₁| + radius (spatial z - x₀) < R → currentDensity J z = 0)
    (h0 : ∀ y, radius (y - x₀) < R →
      electricField A (Fin.cons t₁ y) = 0 ∧ magneticField A (Fin.cons t₁ y) = 0)
    {x : FourVector} (hx : |x 0 - t₁| + radius (spatial x - x₀) < R) :
    electricField A x = 0 ∧ magneticField A x = 0 := by
  -- the direction of time `s`, the elapsed time `τ` and the smoothing `ε`
  obtain ⟨s, hs2, τ, hτ0, hsτ⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ ∃ τ, 0 ≤ τ ∧ x 0 = t₁ + s * τ := by
    rcases le_total t₁ (x 0) with hle | hle
    · exact ⟨1, one_pow 2, x 0 - t₁, sub_nonneg.2 hle, by ring⟩
    · exact ⟨-1, by norm_num, t₁ - x 0, sub_nonneg.2 hle, by ring⟩
  have habs : |s| = 1 := by
    have : |s| ^ 2 = 1 := by rw [sq_abs, hs2]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg s) two_ne_zero).1 this
  have hτ : |x 0 - t₁| = τ := by
    rw [hsτ, add_sub_cancel_left, abs_mul, habs, one_mul, abs_of_nonneg hτ0]
  set r := radius (spatial x - x₀) with hr
  set ε := (R - τ - r) / 2 with hεdef
  have hε : 0 < ε := by
    rw [hτ] at hx
    rw [hεdef]
    linarith
  set σ : Space → ℝ := fun y => regRadius ε (y - x₀) with hσ
  have hσc : ContDiff ℝ 1 σ := (contDiff_regRadius hε).comp (contDiff_id.sub contDiff_const)
  have hσr : ∀ y, radius (y - x₀) ≤ σ y := fun y => radius_le_regRadius _ _
  have hσx : σ (spatial x) < R - τ := by
    have h1 : regRadius ε (spatial x - x₀) ≤ r + ε := by
      rw [regRadius, Real.sqrt_le_left (add_nonneg (radius_nonneg _) hε.le), ← radius_sq, ← hr]
      nlinarith [radius_nonneg (spatial x - x₀)]
    simp only [hσ]
    linarith
  -- the weight and the weighted energy
  set w : ℝ → Space → ℝ := fun t y => expNegInvGlue (R - t - σ y) with hw
  set G : ℝ → ℝ := fun t => ∫ y, w t y * energyDensity A (Fin.cons (t₁ + s * t) y) with hG
  set F : FourVector → ℝ := fun z =>
    w (z 0) (spatial z) * energyDensity A (Fin.cons (t₁ + s * z 0) (spatial z)) with hF
  have hsp : ∀ (t : ℝ) (y : Space), spatial (Fin.cons t y) = y := spatial_cons
  have hFG : G = fun t => ∫ y, F (Fin.cons t y) := by
    funext t
    simp only [hG, hF, Fin.cons_zero, hsp]
  have hg : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff
  have hwc : ContDiff ℝ 1 fun z : FourVector => w (z 0) (spatial z) :=
    hg.comp ((contDiff_const.sub (contDiff_pi.1 contDiff_id 0)).sub (hσc.comp spatial.contDiff))
  set L : FourVector → FourVector := fun z => Fin.cons (t₁ + s * z 0) (spatial z) with hL
  have hLc : ContDiff ℝ 1 L := by
    refine contDiff_pi.2 fun μ => ?_
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact contDiff_const.add (contDiff_const.mul (contDiff_pi.1 contDiff_id 0))
    · exact contDiff_pi.1 spatial.contDiff i
  have huc : ContDiff ℝ 1 (energyDensity A) := contDiff_energyDensity h.contDiff
  have hFc : ContDiff ℝ 1 F := hwc.mul (huc.comp hLc)
  set K : Set Space := (fun y => y - x₀) ⁻¹' closedBall 0 (R + 1) with hKdef
  have hK : IsCompact K := by
    have : K = (Homeomorph.subRight x₀) ⁻¹' closedBall (0 : Space) (R + 1) := rfl
    rw [this, Homeomorph.isCompact_preimage]
    exact isCompact_closedBall _ _
  have hwK : ∀ t, -1 < t → ∀ y ∉ K, w t y = 0 := by
    intro t ht y hy
    refine expNegInvGlue.zero_of_nonpos ?_
    have h1 : R + 1 < ‖y - x₀‖ := by simpa [hKdef] using hy
    have h2 := (norm_le_radius (y - x₀)).trans (hσr y)
    linarith
  -- on the support of the weight there is no current
  have hsupp : ∀ t, 0 ≤ t → ∀ y, σ y < R - t →
      currentDensity J (Fin.cons (t₁ + s * t) y) = 0 := by
    intro t ht y hy
    refine hJ _ ?_
    rw [Fin.cons_zero, hsp, add_sub_cancel_left, abs_mul, habs, one_mul, abs_of_nonneg ht]
    linarith [hσr y]
  have hderiv : ∀ t, 0 ≤ t → ∃ D ≤ 0, HasDerivAt G D t := by
    intro t ht
    have hFs : ∀ q ∈ ball t 1, ∀ y ∉ K, F (Fin.cons q y) = 0 := by
      intro q hq y hy
      have h1 : -1 < q := by
        rw [mem_ball, Real.dist_eq] at hq
        linarith [(abs_lt.1 hq).1]
      simp only [hF, Fin.cons_zero, hsp, hwK q h1 y hy, zero_mul]
    have hder := hasDerivAt_integral_space hFc hK hFs
    rw [← hFG] at hder
    refine ⟨_, ?_, hder⟩
    set a : Space → ℝ := fun y => deriv expNegInvGlue (R - t - σ y) with ha
    set z : Space → FourVector := fun y => Fin.cons (t₁ + s * t) y with hz
    set S : Fin 3 → Space → ℝ := fun i y => poyntingVector A (z y) i with hS
    have hzc : ContDiff ℝ 1 z := by
      refine contDiff_pi.2 fun μ => ?_
      refine Fin.cases ?_ (fun i => ?_) μ
      · exact contDiff_const
      · exact contDiff_pi.1 contDiff_id i
    have hSc : ∀ i, ContDiff ℝ 1 (S i) := fun i =>
      (contDiff_poyntingVector h.contDiff i).comp hzc
    set v : Space → ℝ := fun y => w t y with hv
    have hvc : ContDiff ℝ 1 v := hg.comp (contDiff_const.sub hσc)
    have hvs : HasCompactSupport v :=
      HasCompactSupport.intro hK fun y hy => hwK t (by linarith) y hy
    have hgd : ∀ q : ℝ, HasDerivAt expNegInvGlue (deriv expNegInvGlue q) q := fun q =>
      (hg.differentiable one_ne_zero q).hasDerivAt
    have hac : Continuous a :=
      (hg.continuous_deriv le_rfl).comp (continuous_const.sub hσc.continuous)
    have has : HasCompactSupport a := by
      refine HasCompactSupport.intro hK fun y hy => ?_
      have h1 : R + 1 < ‖y - x₀‖ := by simpa [hKdef] using hy
      have h2 := (norm_le_radius (y - x₀)).trans (hσr y)
      have h3 : expNegInvGlue =ᶠ[𝓝 (R - t - σ y)] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (show R - t - σ y < 0 by linarith)] with q hq
        exact expNegInvGlue.zero_of_nonpos (le_of_lt hq)
      simp only [ha, h3.deriv_eq, deriv_const]
    -- the gradient of the weight
    have hvd : ∀ i y, partialDeriv i v y = -(a y * partialDeriv i σ y) := by
      intro i y
      have h1 : HasFDerivAt v (deriv expNegInvGlue (R - t - σ y) • (-(fderiv ℝ σ y))) y :=
        (hgd _).comp_hasFDerivAt y
          ((hσc.differentiable one_ne_zero y).hasFDerivAt.const_sub (R - t))
      simp only [partialDeriv, h1.fderiv, _root_.smul_apply, _root_.neg_apply, smul_eq_mul, ha,
        mul_neg]
    have hσg : ∀ y, ∑ i, (partialDeriv i σ y) ^ 2 ≤ 1 := by
      intro y
      have h1 : ∀ i, partialDeriv i σ y = (y - x₀) i / σ y := by
        intro i
        have h2 : HasFDerivAt σ (fderiv ℝ (regRadius ε) (y - x₀)) y := by
          have h3 : HasFDerivAt (regRadius ε) (fderiv ℝ (regRadius ε) (y - x₀)) (y - x₀) :=
            ((contDiff_regRadius (n := 1) hε).differentiable one_ne_zero _).hasFDerivAt
          exact (hasFDerivAt_comp_sub x₀).2 h3
        rw [partialDeriv, h2.fderiv]
        exact partialDeriv_regRadius hε i (y - x₀)
      have hpos : 0 < σ y := regRadius_pos hε _
      simp only [h1, div_pow]
      rw [← Finset.sum_div, div_le_one (pow_pos hpos 2)]
      have h4 : σ y ^ 2 = radiusSq (y - x₀) + ε ^ 2 := regRadius_sq _ _
      rw [h4]
      exact le_add_of_nonneg_right (sq_nonneg ε)
    -- the time derivative of the integrand
    have hFd : ∀ y, partialDeriv 0 F (Fin.cons t y)
        = -(a y * energyDensity A (z y)) - s * ∑ i : Fin 3, v y * partialDeriv i (S i) y := by
      intro y
      have h1 : HasDerivAt (fun q : ℝ => (Fin.cons q y : FourVector)) (Pi.single 0 1) t := by
        refine hasDerivAt_pi.2 fun μ => ?_
        refine Fin.cases ?_ (fun i => ?_) μ
        · simpa using hasDerivAt_id' t
        · simpa [Fin.succ_ne_zero] using hasDerivAt_const t (y i)
      have h2 : HasDerivAt (fun q => F (Fin.cons q y)) (partialDeriv 0 F (Fin.cons t y)) t :=
        (hFc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1
      have h3 : HasDerivAt (fun q : ℝ => (Fin.cons (t₁ + s * q) y : FourVector))
          (s • (Pi.single 0 1 : FourVector)) t := by
        refine hasDerivAt_pi.2 fun μ => ?_
        refine Fin.cases ?_ (fun i => ?_) μ
        · simpa using ((hasDerivAt_id' t).const_mul s).const_add t₁
        · simpa [Fin.succ_ne_zero] using hasDerivAt_const t (y i)
      have h4 : HasDerivAt (fun q => energyDensity A (Fin.cons (t₁ + s * q) y))
          (s * partialDeriv 0 (energyDensity A) (z y)) t := by
        have := (huc.differentiable one_ne_zero (z y)).hasFDerivAt.comp_hasDerivAt t h3
        rw [map_smul, smul_eq_mul] at this
        exact this
      have h5 : HasDerivAt (fun q => w q y) (a y * -1) t :=
        (hgd _).comp t (((hasDerivAt_id' t).const_sub R).sub_const (σ y))
      have h6 : (fun q => F (Fin.cons q y))
          = fun q => w q y * energyDensity A (Fin.cons (t₁ + s * q) y) := by
        funext q
        simp only [hF, Fin.cons_zero, hsp]
      rw [h6] at h2
      rw [h2.unique (h5.mul h4)]
      have h7 : v y * partialDeriv 0 (energyDensity A) (z y)
          = -(v y * spatialDiv (poyntingVector A) (z y)) := by
        rcases lt_or_ge (σ y) (R - t) with hlt | hge
        · have h8 := poynting h (z y)
          rw [hsupp t ht y hlt] at h8
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero] at h8
          rw [eq_neg_of_add_eq_zero_left h8, mul_neg]
        · have : v y = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
          rw [this, zero_mul, zero_mul, neg_zero]
      have h9 : spatialDiv (poyntingVector A) (z y) = ∑ i : Fin 3, partialDeriv i (S i) y := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd : DifferentiableAt ℝ (fun q => poyntingVector A q i) (z y) :=
          (contDiff_poyntingVector h.contDiff i).differentiable one_ne_zero _
        have h10 : HasFDerivAt z ((spaceEmbedding : Space →L[ℝ] FourVector)) y := by
          have : z = fun y' => spaceEmbedding y' + Pi.single 0 (t₁ + s * t) := by
            funext y' μ
            refine Fin.cases ?_ (fun k => ?_) μ <;> simp [hz, Fin.succ_ne_zero]
          rw [this]
          exact spaceEmbedding.hasFDerivAt.add_const _
        have h11 : HasFDerivAt (S i)
            ((fderiv ℝ (fun q => poyntingVector A q i) (z y)).comp spaceEmbedding) y :=
          hd.hasFDerivAt.comp y h10
        rw [partialDeriv, partialDeriv, h11.fderiv, ContinuousLinearMap.comp_apply,
          spaceEmbedding_single]
      have h12 : (∑ i : Fin 3, v y * partialDeriv i (S i) y)
          = v y * spatialDiv (poyntingVector A) (z y) := by
        rw [h9, Finset.mul_sum]
      rw [h12]
      simp only [hv, hz] at h7 ⊢
      linear_combination s * h7
    -- integrate by parts
    have huz : Continuous fun y => energyDensity A (z y) := huc.continuous.comp hzc.continuous
    have i1 : Integrable fun y => a y * energyDensity A (z y) :=
      (hac.mul huz).integrable_of_hasCompactSupport has.mul_right
    have i2 : ∀ i, Integrable fun y => v y * partialDeriv i (S i) y := fun i =>
      (hvc.continuous.mul (continuous_partialDeriv (hSc i))).integrable_of_hasCompactSupport
        hvs.mul_right
    have i3 : ∀ i, Integrable fun y => a y * (partialDeriv i σ y * S i y) := fun i =>
      (hac.mul ((continuous_partialDeriv hσc).mul
        (hSc i).continuous)).integrable_of_hasCompactSupport has.mul_right
    have hparts : ∀ i, ∫ y, v y * partialDeriv i (S i) y
        = ∫ y, a y * (partialDeriv i σ y * S i y) := by
      intro i
      have h1 := integral_mul_partialDeriv (hSc i) hvc hvs i
      rw [integral_congr_ae (ae_of_all _ fun y => mul_comm (v y) (partialDeriv i (S i) y)),
        ← neg_eq_iff_eq_neg.2 h1, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hvd]
      ring
    have i2s : Integrable fun y => ∑ i, v y * partialDeriv i (S i) y :=
      integrable_finsetSum _ fun i _ => i2 i
    have i3s : Integrable fun y => ∑ i, a y * (partialDeriv i σ y * S i y) :=
      integrable_finsetSum _ fun i _ => i3 i
    have hD : ∫ y, partialDeriv 0 F (Fin.cons t y)
        = -∫ y, a y * (energyDensity A (z y) + ∑ i, s * partialDeriv i σ y * S i y) := by
      have e : ∀ y, a y * (energyDensity A (z y) + ∑ i, s * partialDeriv i σ y * S i y)
          = a y * energyDensity A (z y) + s * ∑ i, a y * (partialDeriv i σ y * S i y) := by
        intro y
        simp only [Fin.sum_univ_three]
        ring
      have n1 : Integrable fun y => -(a y * energyDensity A (z y)) := i1.neg
      rw [integral_congr_ae (ae_of_all _ hFd), integral_congr_ae (ae_of_all _ e),
        integral_sub n1 (i2s.const_mul s), integral_add i1 (i3s.const_mul s), integral_neg,
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => i2 i,
        integral_finsetSum _ fun i _ => i3 i, Finset.sum_congr rfl fun i _ => hparts i]
      ring
    rw [hD]
    refine neg_nonpos.2 (integral_nonneg fun y => ?_)
    refine mul_nonneg (expNegInvGlue.monotone.deriv_nonneg) ?_
    refine energyDensity_add_flux_nonneg A (z y) (n := fun i => s * partialDeriv i σ y) ?_
    simp only [mul_pow, hs2, one_mul]
    exact hσg y
  -- the weighted energy vanishes initially, so it vanishes at the time of `x`
  have hG0 : G 0 = 0 := by
    have : ∀ y, w 0 y * energyDensity A (Fin.cons (t₁ + s * 0) y) = 0 := by
      intro y
      rcases lt_or_ge (σ y) R with hlt | hge
      · obtain ⟨hE, hB⟩ := h0 y ((hσr y).trans_lt hlt)
        rw [mul_zero, add_zero]
        simp [energyDensity, hE, hB]
      · have : w 0 y = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
        rw [this, zero_mul]
    simp only [hG, this, integral_zero]
  have hanti : AntitoneOn G (Icc 0 τ) := by
    have hd : ∀ t ∈ Icc 0 τ, DifferentiableAt ℝ G t := fun t ht => by
      obtain ⟨D, -, hD⟩ := hderiv t ht.1
      exact hD.differentiableAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableWithinAt) fun t ht => ?_
    obtain ⟨D, hD0, hD⟩ := hderiv t (interior_subset ht).1
    rw [hD.deriv]
    exact hD0
  have hnn : ∀ y, 0 ≤ w τ y * energyDensity A (Fin.cons (t₁ + s * τ) y) := fun y =>
    mul_nonneg (expNegInvGlue.nonneg _) (energyDensity_nonneg _ _)
  have hGτ : G τ = 0 := by
    refine le_antisymm ?_ (integral_nonneg hnn)
    rw [← hG0]
    exact hanti ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
  have hcont : Continuous fun y => w τ y * energyDensity A (Fin.cons (t₁ + s * τ) y) :=
    (hg.continuous.comp (continuous_const.sub hσc.continuous)).mul
      (huc.continuous.comp (continuous_const.finCons continuous_id))
  have hint : Integrable fun y => w τ y * energyDensity A (Fin.cons (t₁ + s * τ) y) :=
    hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun y hy => by rw [hwK τ (by linarith) y hy, zero_mul])
  have hzero := (integral_eq_zero_iff_of_nonneg hnn hint).1 hGτ
  have heq := (Continuous.ae_eq_iff_eq volume hcont continuous_const).1 hzero
  have hx0 := congrFun heq (spatial x)
  have hxc : (Fin.cons (t₁ + s * τ) (spatial x) : FourVector) = x := by
    rw [← hsτ]
    exact Fin.cons_self_tail x
  rw [hxc] at hx0
  have hwpos : 0 < w τ (spatial x) := expNegInvGlue.pos_of_pos (by linarith)
  exact fields_eq_zero_of_energyDensity_eq_zero
    ((mul_eq_zero.1 hx0).resolve_left hwpos.ne')

/-! ### Differences of solutions -/

theorem fieldStrength_sub (hA : Differentiable ℝ A) (hA' : Differentiable ℝ A') (x : FourVector)
    (μ ν : Fin 4) :
    fieldStrength (A - A') x μ ν = fieldStrength A x μ ν - fieldStrength A' x μ ν := by
  have h : ∀ μ ν : Fin 4, partialDeriv μ (fun y => (A - A') y ν) x
      = partialDeriv μ (fun y => A y ν) x - partialDeriv μ (fun y => A' y ν) x := fun μ ν =>
    partialDeriv_sub (differentiable_pi.1 hA ν x) (differentiable_pi.1 hA' ν x)
  simp only [fieldStrength, h]
  ring

theorem electricField_sub (hA : Differentiable ℝ A) (hA' : Differentiable ℝ A') (x : FourVector) :
    electricField (A - A') x = electricField A x - electricField A' x :=
  funext fun _ => fieldStrength_sub hA hA' _ _ _

theorem magneticField_sub (hA : Differentiable ℝ A) (hA' : Differentiable ℝ A') (x : FourVector) :
    magneticField (A - A') x = magneticField A x - magneticField A' x := by
  funext i
  fin_cases i <;> exact fieldStrength_sub hA hA' _ _ _

/-- **Superposition**: the difference of two solutions solves Maxwell's equations for the
difference of the currents. -/
theorem SolvesMaxwell.sub (h : SolvesMaxwell J A) (h' : SolvesMaxwell J' A') :
    SolvesMaxwell (J - J') (A - A') := by
  refine ⟨h.contDiff.sub h'.contDiff, fun x ν => ?_⟩
  have hd := h.contDiff.differentiable two_ne_zero
  have hd' := h'.contDiff.differentiable two_ne_zero
  have e : ∀ μ, partialDeriv μ (fun y => fieldStrengthUp (A - A') y μ ν) x
      = partialDeriv μ (fun y => fieldStrengthUp A y μ ν) x
        - partialDeriv μ (fun y => fieldStrengthUp A' y μ ν) x := by
    intro μ
    have h1 : (fun y => fieldStrengthUp (A - A') y μ ν)
        = fun y => fieldStrengthUp A y μ ν - fieldStrengthUp A' y μ ν := by
      funext y
      simp only [fieldStrengthUp, fieldStrength_sub hd hd', mul_sub]
    rw [h1, partialDeriv_sub
      ((contDiff_fieldStrengthUp (n := 1) h.contDiff μ ν).differentiable one_ne_zero x)
      ((contDiff_fieldStrengthUp (n := 1) h'.contDiff μ ν).differentiable one_ne_zero x)]
  simp only [e, Finset.sum_sub_distrib, h.equation, h'.equation, Pi.sub_apply]

/-- The fields in the double cone `|t - t₁| + |x - x₀| < R` are determined by the current density
in the cone and by the fields on its base. -/
theorem fields_eq_of_cone (h : SolvesMaxwell J A) (h' : SolvesMaxwell J' A') {t₁ R : ℝ}
    {x₀ : Space}
    (hJ : ∀ z : FourVector, |z 0 - t₁| + radius (spatial z - x₀) < R →
      currentDensity J z = currentDensity J' z)
    (h0 : ∀ y, radius (y - x₀) < R →
      electricField A (Fin.cons t₁ y) = electricField A' (Fin.cons t₁ y)
        ∧ magneticField A (Fin.cons t₁ y) = magneticField A' (Fin.cons t₁ y))
    {x : FourVector} (hx : |x 0 - t₁| + radius (spatial x - x₀) < R) :
    electricField A x = electricField A' x ∧ magneticField A x = magneticField A' x := by
  have hd := h.contDiff.differentiable two_ne_zero
  have hd' := h'.contDiff.differentiable two_ne_zero
  have := fields_eq_zero_of_cone (SolvesMaxwell.sub h h') (t₁ := t₁) (R := R) (x₀ := x₀)
    (fun z hz => by
      funext i
      have := congrFun (hJ z hz) i
      simp only [currentDensity] at this
      simp [currentDensity, this])
    (fun y hy => by
      rw [electricField_sub hd hd', magneticField_sub hd hd', (h0 y hy).1, (h0 y hy).2,
        sub_self, sub_self]
      exact ⟨rfl, rfl⟩) hx
  rwa [electricField_sub hd hd', magneticField_sub hd hd', sub_eq_zero, sub_eq_zero] at this

/-- **Uniqueness**: two solutions with the same current whose fields agree at one time have the
same fields at all times. -/
theorem fields_eq_of_eq_at_time (h : SolvesMaxwell J A) (h' : SolvesMaxwell J A') {t₁ : ℝ}
    (h0 : ∀ y, electricField A (Fin.cons t₁ y) = electricField A' (Fin.cons t₁ y)
      ∧ magneticField A (Fin.cons t₁ y) = magneticField A' (Fin.cons t₁ y)) (x : FourVector) :
    electricField A x = electricField A' x ∧ magneticField A x = magneticField A' x :=
  fields_eq_of_cone h h' (t₁ := t₁) (R := |x 0 - t₁| + radius (spatial x - 0) + 1) (x₀ := 0)
    (fun _ _ => rfl) (fun y _ => h0 y) (lt_add_one _)

/-- **The retarded solution** is the only one whose fields vanish at a time before the source is
switched on. -/
theorem fields_eq_retardedSolution (h : SolvesMaxwell J A) {R t₀ t₁ : ℝ} (hJ : ContDiff ℝ 2 J)
    (hs : SpatiallySupported J R) (hon : ∀ y : FourVector, y 0 < t₀ → J y = 0) (ht : t₁ < t₀)
    (h0 : ∀ y, electricField A (Fin.cons t₁ y) = 0 ∧ magneticField A (Fin.cons t₁ y) = 0)
    (x : FourVector) :
    electricField A x = electricField (retardedSolution J) x
      ∧ magneticField A x = magneticField (retardedSolution J) x := by
  -- the current of a solution is conserved
  have hc := h.isStationary.partialDeriv_current (hJ.of_le one_le_two)
  refine fields_eq_of_eq_at_time h (solvesMaxwell_retardedSolution hJ hs hc) (t₁ := t₁)
    (fun y => ?_) x
  have hlt : (Fin.cons t₁ y : FourVector) 0 < t₀ := by rwa [Fin.cons_zero]
  rw [electricField_retardedSolution_eq_zero hon hlt,
    magneticField_retardedSolution_eq_zero hon hlt]
  exact h0 y

end PhysicsMath.Electromagnetism.Radiation
