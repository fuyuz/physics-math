module

public import PhysicsMath.Mathematics.PoissonCovering
public import PhysicsMath.StatisticalMechanics.Nucleation.Avrami

/-!
# Bubbles in an inflating universe (Guth and Weinberg)

Bubbles are created at the constant rate `Γ` per physical volume and time from the time `0` on,
the universe expands with `a = e^{Ht}`, and the walls move with the speed of light (`c = 1`). The
mean number of bubbles that have reached a given point at the time `t` is
`I(t) = (4πΓ/(3H⁴)) (Ht - 11/6 + 3 e^{-Ht} - (3/2) e^{-2Ht} + (1/3) e^{-3Ht})`, and the
probability that none has is `e^{-I}`. It tends to zero for every rate `Γ > 0`: every point is
reached with probability one. Still the mean physical volume of the old phase, `e^{3Ht - I(t)}` per
unit of comoving volume, grows without bound if `Γ/H⁴ < 9/(4π)`, and in this sense the transition
does not complete. It tends to zero if `Γ/H⁴ > 9/(4π)`.

## Physical assumptions
The nucleation of bubbles is a Poisson process with the given rate, the expansion is exactly
exponential and unaffected by the bubbles, and the walls move with the speed of light from a
bubble of vanishing initial size.

## Main definitions
- `comovingRadius H t s`, `pastCone H x t`
- `inflationIntensity Γ H Ω`: the intensity of the nuclei per comoving volume and time
- `bubbleCount Γ H t`, `oldPhaseVolume Γ H t`

## Main results
- `probability_not_reached`: the probability that a point is still in the old phase is `e^{-I(t)}`
- `bubbleCount_eq`: the closed form
- `tendsto_exp_neg_bubbleCount`: the probability tends to zero
- `tendsto_oldPhaseVolume_atTop`, `tendsto_oldPhaseVolume_zero`

## Not covered
Collisions of the walls and their energy, and whether the reheated universe is homogeneous.
Percolation: the threshold for the bubbles to form an infinite connected cluster is another,
smaller value of `Γ/H⁴`.

## References
- A. H. Guth, E. J. Weinberg, *Could the universe have recovered from a slow first-order phase
  transition?*, Nucl. Phys. B **212**, 321 (1983), doi 10.1016/0550-3213(83)90307-3
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
  PhysicsMath.StatisticalMechanics.Nucleation
open scoped Topology ENNReal

namespace PhysicsMath.ClassicalFieldTheory.VacuumDecay

variable {Γ H t : ℝ}

/-- The comoving radius `(e^{-Hs} - e^{-Ht})/H` at the time `t` of a bubble created at the time
`s`: the comoving distance that light travels from `s` to `t`. -/
noncomputable def comovingRadius (H t s : ℝ) : ℝ := (exp (-(H * s)) - exp (-(H * t))) / H

/-- The past cone of the comoving point `x` at the time `t`: the places and times at which the
creation of a bubble has reached `x` by the time `t`. -/
def pastCone (H : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | p.2 ∈ Icc 0 t ∧ dist p.1 x ≤ comovingRadius H t p.2}

/-- The intensity of the nuclei on a region `Ω`, per comoving volume and time: the rate `Γ` per
physical volume times `a³ = e^{3Hs}`. -/
noncomputable def inflationIntensity (Γ H : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  (volume.restrict Ω).withDensity fun p => ENNReal.ofReal (Γ * exp (3 * H * p.2))

/-- The **mean number of bubbles** that have reached a point at the time `t`. -/
noncomputable def bubbleCount (Γ H t : ℝ) : ℝ :=
  ∫ s in (0)..t, Γ * exp (3 * H * s) * (4 * π / 3 * comovingRadius H t s ^ 3)

theorem comovingRadius_nonneg (hH : 0 < H) {s : ℝ} (hs : s ≤ t) : 0 ≤ comovingRadius H t s :=
  div_nonneg (sub_nonneg.2 (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hs hH.le)))) hH.le

theorem isClosed_pastCone (H : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    IsClosed (pastCone H x t) := by
  refine (isClosed_Icc.preimage continuous_snd).inter
    (isClosed_le (continuous_fst.dist continuous_const) ?_)
  unfold comovingRadius
  fun_prop

/-- The measure of the past cone is the mean number of bubbles. -/
theorem inflationIntensity_pastCone (hΓ : 0 ≤ Γ) (hH : 0 < H) (ht : 0 ≤ t)
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} {x : EuclideanSpace ℝ (Fin 3)}
    (hΩ : pastCone H x t ⊆ Ω) :
    inflationIntensity Γ H Ω (pastCone H x t) = ENNReal.ofReal (bubbleCount Γ H t) := by
  have hm := (isClosed_pastCone H x t).measurableSet
  have hf : Measurable fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      ENNReal.ofReal (Γ * exp (3 * H * p.2)) := by fun_prop
  have hslice : ∀ s, (∫⁻ y, (pastCone H x t).indicator
        (fun p => ENNReal.ofReal (Γ * exp (3 * H * p.2))) (y, s))
      = (Icc 0 t).indicator (fun s => ENNReal.ofReal
        (Γ * exp (3 * H * s) * (4 * π / 3 * comovingRadius H t s ^ 3))) s := by
    intro s
    by_cases hs : s ∈ Icc 0 t
    · have e : (fun y => (pastCone H x t).indicator
            (fun p => ENNReal.ofReal (Γ * exp (3 * H * p.2))) (y, s))
          = (Metric.closedBall x (comovingRadius H t s)).indicator
            fun _ => ENNReal.ofReal (Γ * exp (3 * H * s)) := by
        funext y
        by_cases hy : dist y x ≤ comovingRadius H t s
        · rw [indicator_of_mem (show (y, s) ∈ pastCone H x t from ⟨hs, hy⟩),
            indicator_of_mem (Metric.mem_closedBall.2 hy)]
        · rw [indicator_of_notMem (show (y, s) ∉ pastCone H x t from fun h => hy h.2),
            indicator_of_notMem (mt Metric.mem_closedBall.1 hy)]
      have hr := comovingRadius_nonneg hH hs.2
      rw [e, lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
        indicator_of_mem hs, EuclideanSpace.volume_closedBall_fin_three,
        ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · have e : (fun y => (pastCone H x t).indicator
          (fun p => ENNReal.ofReal (Γ * exp (3 * H * p.2))) (y, s)) = fun _ => 0 :=
        funext fun y => indicator_of_notMem (fun h : (y, s) ∈ pastCone H x t => hs h.1) _
      rw [e, lintegral_zero, indicator_of_notMem hs]
  have hc : Continuous fun s => Γ * exp (3 * H * s) * (4 * π / 3 * comovingRadius H t s ^ 3) := by
    unfold comovingRadius
    fun_prop
  rw [inflationIntensity, withDensity_apply _ hm, Measure.restrict_restrict hm,
    inter_eq_left.2 hΩ, ← lintegral_indicator hm, Measure.volume_eq_prod,
    lintegral_prod_symm _ (hf.indicator hm).aemeasurable]
  simp only [hslice]
  rw [lintegral_indicator measurableSet_Icc, bubbleCount, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal
      hc.integrableOn_Icc]
  refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs => ?_
  have := comovingRadius_nonneg hH hs.2
  positivity

/-- **The probability that a point is still in the old phase** at the time `t` is `e^{-I(t)}`, for
the Poisson process of the nuclei on any region `Ω` that contains the past cone and on which the
intensity is finite. -/
theorem probability_not_reached (hΓ : 0 ≤ Γ) (hH : 0 < H) (ht : 0 ≤ t)
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} [IsFiniteMeasure (inflationIntensity Γ H Ω)]
    {x : EuclideanSpace ℝ (Fin 3)} (hΩ : pastCone H x t ⊆ Ω) :
    poissonProcess (inflationIntensity Γ H Ω) {c | ∀ i, c.2 i ∉ pastCone H x t}
      = ENNReal.ofReal (exp (-bubbleCount Γ H t)) := by
  have h0 : 0 ≤ bubbleCount Γ H t := by
    refine intervalIntegral.integral_nonneg ht fun s hs => ?_
    have := comovingRadius_nonneg hH hs.2
    positivity
  rw [poissonProcess_avoid _ (isClosed_pastCone H x t).measurableSet,
    inflationIntensity_pastCone hΓ hH ht hΩ, ENNReal.toReal_ofReal h0]

/-- There is a region as in `probability_not_reached`: the past cone itself. -/
theorem isFiniteMeasure_inflationIntensity_pastCone (hΓ : 0 ≤ Γ) (hH : 0 < H) (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    IsFiniteMeasure (inflationIntensity Γ H (pastCone H x t)) := by
  refine ⟨?_⟩
  have h := inflationIntensity_pastCone hΓ hH ht (Ω := pastCone H x t) (x := x) subset_rfl
  have hm := (isClosed_pastCone H x t).measurableSet
  have e : inflationIntensity Γ H (pastCone H x t) univ
      = inflationIntensity Γ H (pastCone H x t) (pastCone H x t) := by
    rw [inflationIntensity, withDensity_apply _ MeasurableSet.univ, withDensity_apply _ hm,
      Measure.restrict_univ, Measure.restrict_restrict hm, inter_self]
  rw [e, h]
  exact ENNReal.ofReal_lt_top

/-- **The mean number of bubbles**
`I(t) = (4πΓ/(3H⁴)) (Ht - 11/6 + 3 e^{-Ht} - (3/2) e^{-2Ht} + (1/3) e^{-3Ht})`. -/
theorem bubbleCount_eq (hH : H ≠ 0) (Γ t : ℝ) :
    bubbleCount Γ H t = 4 * π * Γ / (3 * H ^ 4) * (H * t - 11 / 6 + 3 * exp (-(H * t))
      - 3 / 2 * exp (-(H * t)) ^ 2 + 1 / 3 * exp (-(H * t)) ^ 3) := by
  set q := exp (-(H * t)) with hq
  set F : ℝ → ℝ := fun s => 4 * π * Γ / (3 * H ^ 3)
    * (s - 3 * q * exp (H * s) / H + 3 * q ^ 2 * exp (H * s) ^ 2 / (2 * H)
      - q ^ 3 * exp (H * s) ^ 3 / (3 * H)) with hF
  have hd : ∀ s, HasDerivAt F
      (Γ * exp (3 * H * s) * (4 * π / 3 * comovingRadius H t s ^ 3)) s := by
    intro s
    have he : HasDerivAt (fun s => exp (H * s)) (exp (H * s) * H) s := by
      simpa using ((hasDerivAt_id s).const_mul H).exp
    have h := ((((hasDerivAt_id s).sub ((he.const_mul (3 * q)).div_const H)).add
      (((he.fun_pow 2).const_mul (3 * q ^ 2)).div_const (2 * H))).sub
      (((he.fun_pow 3).const_mul (q ^ 3)).div_const (3 * H))).const_mul
      (4 * π * Γ / (3 * H ^ 3))
    refine h.congr_deriv ?_
    have h3 : exp (3 * H * s) = exp (H * s) ^ 3 := by
      rw [← exp_natCast_mul]
      push_cast
      ring_nf
    have hn : exp (-(H * s)) = (exp (H * s))⁻¹ := exp_neg _
    rw [comovingRadius, ← hq, h3, hn]
    have := (exp_pos (H * s)).ne'
    push_cast
    field_simp
    ring
  have hc : Continuous fun s => Γ * exp (3 * H * s) * (4 * π / 3 * comovingRadius H t s ^ 3) := by
    unfold comovingRadius
    fun_prop
  have h1 : exp (H * t) * q = 1 := by rw [hq, ← exp_add, add_neg_cancel, exp_zero]
  rw [bubbleCount, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _)]
  simp only [hF, mul_zero, exp_zero, one_pow, mul_one, zero_sub]
  have e2 : q ^ 2 * exp (H * t) ^ 2 = 1 := by rw [← mul_pow, mul_comm q, h1, one_pow]
  have e3 : q ^ 3 * exp (H * t) ^ 3 = 1 := by rw [← mul_pow, mul_comm q, h1, one_pow]
  rw [show 3 * q * exp (H * t) = 3 by rw [mul_assoc, mul_comm q, h1, mul_one],
    show 3 * q ^ 2 * exp (H * t) ^ 2 = 3 by rw [mul_assoc, e2, mul_one], e3]
  field_simp
  ring

/-- The count grows like `(4πΓ/(3H³)) t`. -/
private theorem tendsto_bubbleCount_sub (hH : 0 < H) (Γ : ℝ) :
    Tendsto (fun t => bubbleCount Γ H t - 4 * π * Γ / (3 * H ^ 3) * t) atTop
      (𝓝 (4 * π * Γ / (3 * H ^ 4) * (-(11 / 6)))) := by
  have hq : Tendsto (fun t => exp (-(H * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hH)
  have h := (((((hq.const_mul 3).const_add (-(11 / 6 : ℝ))).sub
    ((hq.pow 2).const_mul (3 / 2))).add ((hq.pow 3).const_mul (1 / 3))).const_mul
    (4 * π * Γ / (3 * H ^ 4)))
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at h
  refine h.congr fun t => ?_
  rw [bubbleCount_eq hH.ne']
  have := hH.ne'
  field_simp
  ring

/-- **Every point is reached in the end**: the probability of the old phase tends to zero. -/
theorem tendsto_exp_neg_bubbleCount (hΓ : 0 < Γ) (hH : 0 < H) :
    Tendsto (fun t => exp (-bubbleCount Γ H t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => 4 * π * Γ / (3 * H ^ 3) * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h2 := (tendsto_bubbleCount_sub hH Γ).add_atTop h1
  refine tendsto_exp_neg_atTop_nhds_zero.comp (h2.congr fun t => ?_)
  ring

/-- The mean **physical volume of the old phase** per unit of comoving volume, `a³ e^{-I}`. -/
noncomputable def oldPhaseVolume (Γ H t : ℝ) : ℝ := exp (3 * H * t) * exp (-bubbleCount Γ H t)

private theorem oldPhaseVolume_eq (Γ H t : ℝ) :
    oldPhaseVolume Γ H t = exp ((3 * H - 4 * π * Γ / (3 * H ^ 3)) * t
      - (bubbleCount Γ H t - 4 * π * Γ / (3 * H ^ 3) * t)) := by
  rw [oldPhaseVolume, ← exp_add]
  congr 1
  ring

private theorem rate_eq (hH : 0 < H) (Γ : ℝ) :
    3 * H - 4 * π * Γ / (3 * H ^ 3) = 4 * π * H / 3 * (9 / (4 * π) - Γ / H ^ 4) := by
  have := hH.ne'
  have := pi_pos.ne'
  field_simp
  ring

/-- **The mean volume of the old phase grows without bound** if `Γ/H⁴ < 9/(4π)`, although every
point is reached with probability one (`tendsto_exp_neg_bubbleCount`): in this sense the transition
does not complete. -/
theorem tendsto_oldPhaseVolume_atTop (hH : 0 < H) (h : Γ / H ^ 4 < 9 / (4 * π)) :
    Tendsto (oldPhaseVolume Γ H) atTop atTop := by
  have hc : 0 < 3 * H - 4 * π * Γ / (3 * H ^ 3) := by
    rw [rate_eq hH]
    have := pi_pos
    exact mul_pos (by positivity) (sub_pos.2 h)
  have h1 := (tendsto_bubbleCount_sub hH Γ).neg.add_atTop (tendsto_id.const_mul_atTop hc)
  refine tendsto_exp_atTop.comp (h1.congr fun t => ?_) |>.congr fun t =>
    (oldPhaseVolume_eq Γ H t).symm
  simp only [id_eq]
  ring

/-- **The old phase disappears** if `Γ/H⁴ > 9/(4π)`. -/
theorem tendsto_oldPhaseVolume_zero (hH : 0 < H) (h : 9 / (4 * π) < Γ / H ^ 4) :
    Tendsto (oldPhaseVolume Γ H) atTop (𝓝 0) := by
  have hc : 3 * H - 4 * π * Γ / (3 * H ^ 3) < 0 := by
    rw [rate_eq hH]
    have := pi_pos
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 h)
  have h1 := (tendsto_bubbleCount_sub hH Γ).neg.add_atBot (tendsto_id.const_mul_atTop_of_neg hc)
  refine tendsto_exp_atBot.comp (h1.congr fun t => ?_) |>.congr fun t =>
    (oldPhaseVolume_eq Γ H t).symm
  simp only [id_eq]
  ring

end PhysicsMath.ClassicalFieldTheory.VacuumDecay
