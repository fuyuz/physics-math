module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PhysicsMath.ParticlePhysics.VacuumPolarization.RunningCharge

/-!
# The polarization function in the complex plane and its dispersion relation

`Π̂(z) = (2α/π) ∫₀¹ x (1-x) log (1 - x (1-x) z/m²) dx` is analytic off the cut `[4 m², ∞)`, the
energies at which a pair can be produced. Above the threshold

`Im Π̂(s + i0) = -(α/3) √(1 - 4m²/s) (1 + 2m²/s)`,

and `Π̂` is recovered from this jump by the dispersion relation
`Π̂(q²) = (q²/π) ∫_{4m²}^∞ Im Π̂(s+i0)/(s (s - q²)) ds` for `q² < 4 m²`.

## Physical assumptions
Those of `Tensor.lean`; no postulate is added.

## Main definitions
- `complexPolarization α m z`, `absorptivePart α m s`

## Main results
- `analyticOnNhd_complexPolarization`
- `complexPolarization_ofReal`: below the threshold it is real
- `tendsto_im_complexPolarization`: the value above the cut
- `dispersion_relation`

## References
- J. Schwinger, *Quantum Electrodynamics. II. Vacuum Polarization and Self-Energy*, Phys. Rev.
  75, 651 (1949)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open Complex MeasureTheory Set Filter Metric
open scoped Real Topology

variable {α m s q2 x : ℝ}

/-- **The polarization function of a complex argument**,
`Π̂(z) = (2α/π) ∫₀¹ x (1-x) log (1 - x (1-x) z/m²) dx`. -/
noncomputable def complexPolarization (α m : ℝ) (z : ℂ) : ℂ :=
  2 * α / π * ∫ x in (0 : ℝ)..1,
    ((x * (1 - x) : ℝ) : ℂ) * log (1 - ((x * (1 - x) : ℝ) : ℂ) * z / (m : ℂ) ^ 2)

/-- The imaginary part of `Π̂` just above the cut, `-(α/3) √(1 - 4m²/s) (1 + 2m²/s)`. -/
noncomputable def absorptivePart (α m s : ℝ) : ℝ :=
  -(α / 3) * √(1 - 4 * m ^ 2 / s) * (1 + 2 * m ^ 2 / s)

/-! ### Below the threshold -/

/-- Below the threshold `Π̂` is real. -/
theorem complexPolarization_ofReal (α : ℝ) (hm : m ≠ 0) (hq : q2 < 4 * m ^ 2) :
    complexPolarization α m q2 = renormalizedPolarization α m q2 := by
  unfold complexPolarization renormalizedPolarization
  have h : ∫ x in (0 : ℝ)..1,
        ((x * (1 - x) : ℝ) : ℂ) * log (1 - ((x * (1 - x) : ℝ) : ℂ) * q2 / (m : ℂ) ^ 2)
      = ((∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log (1 - x * (1 - x) * q2 / m ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [ofReal_mul (x * (1 - x)), ofReal_log (one_sub_mul_div_pos hm hq hx).le]
    push_cast
    ring_nf
  rw [h]
  push_cast
  ring

/-! ### Analyticity -/

private theorem arg_mem_slitPlane (hm : m ≠ 0) {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < 4 * m ^ 2)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    1 - ((x * (1 - x) : ℝ) : ℂ) * z / (m : ℂ) ^ 2 ∈ slitPlane := by
  have hm2 : (m : ℂ) ^ 2 = ((m ^ 2 : ℝ) : ℂ) := (ofReal_pow m 2).symm
  have hre : (1 - ((x * (1 - x) : ℝ) : ℂ) * z / (m : ℂ) ^ 2).re
      = 1 - x * (1 - x) * z.re / m ^ 2 := by
    rw [hm2, sub_re, one_re, div_ofReal_re, re_ofReal_mul]
  have him : (1 - ((x * (1 - x) : ℝ) : ℂ) * z / (m : ℂ) ^ 2).im
      = -(x * (1 - x) * z.im / m ^ 2) := by
    rw [hm2, sub_im, one_im, div_ofReal_im, im_ofReal_mul, zero_sub]
  rw [mem_slitPlane_iff, hre, him]
  rcases (mul_one_sub_nonneg hx).eq_or_lt with h0 | h0
  · exact Or.inl (by simp [← h0])
  rcases hz with hz | hz
  · exact Or.inr (neg_ne_zero.2 (div_ne_zero (mul_ne_zero h0.ne' hz) (pow_ne_zero 2 hm)))
  · exact Or.inl (one_sub_mul_div_pos hm hz hx)

/-- **`Π̂` is analytic off the cut `[4 m², ∞)`.** -/
theorem analyticOnNhd_complexPolarization (α : ℝ) (hm : m ≠ 0) :
    AnalyticOnNhd ℂ (complexPolarization α m) {z | z.im ≠ 0 ∨ z.re < 4 * m ^ 2} := by
  have hopen : IsOpen {z : ℂ | z.im ≠ 0 ∨ z.re < 4 * m ^ 2} :=
    (isOpen_ne_fun continuous_im continuous_const).union
      (isOpen_lt continuous_re continuous_const)
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hopen
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen z hz
  set w : ℂ → ℝ → ℂ := fun z x => 1 - ((x * (1 - x) : ℝ) : ℂ) * z / (m : ℂ) ^ 2 with hw
  set F : ℂ → ℝ → ℂ := fun z x => ((x * (1 - x) : ℝ) : ℂ) * log (w z x) with hF
  set F' : ℂ → ℝ → ℂ := fun z x => ((x * (1 - x) : ℝ) : ℂ)
    * (-(((x * (1 - x) : ℝ) : ℂ) / (m : ℂ) ^ 2) / w z x) with hF'
  have hK : closedBall z (r / 2) ⊆ {z : ℂ | z.im ≠ 0 ∨ z.re < 4 * m ^ 2} :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hw0 : ∀ z' ∈ closedBall z (r / 2), ∀ x ∈ Icc (0 : ℝ) 1, w z' x ∈ slitPlane :=
    fun z' hz' x hx => arg_mem_slitPlane hm (hK hz') hx
  have hwc : Continuous fun p : ℂ × ℝ => w p.1 p.2 := by
    simp only [hw]
    fun_prop
  have hF'c : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2)
      (closedBall z (r / 2) ×ˢ Icc (0 : ℝ) 1) := by
    simp only [hF']
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) hwc.continuousOn ?_)
    exact fun p hp => slitPlane_ne_zero (hw0 p.1 hp.1 p.2 hp.2)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z (r / 2)).prod
    isCompact_Icc).exists_bound_of_continuousOn hF'c
  have hFc : ∀ z' ∈ closedBall z (r / 2), ContinuousOn (F z') (uIcc 0 1) := by
    intro z' hz'
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.clog ?_ (hw0 z' hz'))
    exact (hwc.comp (Continuous.prodMk_right z')).continuousOn
  have hz2 : z ∈ closedBall z (r / 2) := mem_closedBall_self (half_pos hr).le
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := z) (a := 0) (b := 1) (bound := fun _ => C)
    (s := ball z (r / 2)) (ball_mem_nhds _ (half_pos hr)) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · exact (h.const_mul (2 * α / π : ℂ)).differentiableAt
  · filter_upwards [ball_mem_nhds z (half_pos hr)] with z' hz'
    exact ((hFc z' (ball_subset_closedBall hz')).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  · exact (hFc z hz2).intervalIntegrable
  · have : Measurable (F' z) := by
      simp only [hF', hw]
      fun_prop
    exact this.aestronglyMeasurable
  · refine ae_of_all _ fun x hx z' hz' => ?_
    rw [uIoc_of_le zero_le_one] at hx
    exact hC (z', x) ⟨ball_subset_closedBall hz', Ioc_subset_Icc_self hx⟩
  · refine ae_of_all _ fun x hx z' hz' => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have h0 := hw0 z' (ball_subset_closedBall hz') x (Ioc_subset_Icc_self hx)
    have h1 : HasDerivAt (fun z => w z x) (-(((x * (1 - x) : ℝ) : ℂ) / (m : ℂ) ^ 2)) z' := by
      have := (((hasDerivAt_id z').const_mul ((x * (1 - x) : ℝ) : ℂ)).div_const
        ((m : ℂ) ^ 2)).const_sub 1
      rw [mul_one] at this
      exact this
    exact (h1.clog h0).const_mul _

/-! ### The cut -/

/-- The values of the parameter at which the momentum `s` is above the threshold of the
intermediate state. -/
private theorem lt_mul_iff_mem_Ioo (hs : 4 * m ^ 2 < s) (x : ℝ) :
    m ^ 2 < x * (1 - x) * s
      ↔ x ∈ Ioo ((1 - √(1 - 4 * m ^ 2 / s)) / 2) ((1 + √(1 - 4 * m ^ 2 / s)) / 2) := by
  have hs0 : 0 < s := (by positivity : (0 : ℝ) ≤ 4 * m ^ 2).trans_lt hs
  set β := √(1 - 4 * m ^ 2 / s) with hβ
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have h1 : 0 ≤ 1 - 4 * m ^ 2 / s := sub_nonneg.2 ((div_le_one hs0).2 hs.le)
  have hm2 : m ^ 2 = s * (1 - β ^ 2) / 4 := by
    rw [hβ, Real.sq_sqrt h1]
    field_simp
    ring
  have e : x * (1 - x) * s - m ^ 2 = s * ((β / 2) ^ 2 - (x - 1 / 2) ^ 2) := by
    rw [hm2]
    ring
  rw [← sub_pos, e, mul_pos_iff_of_pos_left hs0, sub_pos,
    sq_lt_sq, abs_of_nonneg (by positivity : 0 ≤ β / 2), abs_lt, mem_Ioo]
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

private theorem setIntegral_above_threshold (hs : 4 * m ^ 2 < s) :
    ∫ x in Ioc (0 : ℝ) 1, {x | m ^ 2 < x * (1 - x) * s}.indicator (fun x => x * (1 - x)) x
      = √(1 - 4 * m ^ 2 / s) * (1 + 2 * m ^ 2 / s) / 6 := by
  have hs0 : 0 < s := (by positivity : (0 : ℝ) ≤ 4 * m ^ 2).trans_lt hs
  set β := √(1 - 4 * m ^ 2 / s) with hβ
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have h1 : 0 ≤ 1 - 4 * m ^ 2 / s := sub_nonneg.2 ((div_le_one hs0).2 hs.le)
  have hβ1 : β ≤ 1 := Real.sqrt_le_one.2 (sub_le_self _ (by positivity))
  have hset : {x : ℝ | m ^ 2 < x * (1 - x) * s} = Ioo ((1 - β) / 2) ((1 + β) / 2) :=
    Set.ext fun x => lt_mul_iff_mem_Ioo hs x
  have hsub : Ioo ((1 - β) / 2) ((1 + β) / 2) ⊆ Ioc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hset, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have e : ∀ x : ℝ, x * (1 - x) = x - x ^ 2 := fun x => by ring
  simp only [e]
  rw [intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun x => x ^ 2)
    (continuous_id.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _),
    integral_id, integral_pow]
  have hm2 : 2 * m ^ 2 / s = (1 - β ^ 2) / 2 := by
    rw [hβ, Real.sq_sqrt h1]
    ring
  rw [hm2]
  push_cast
  ring

/-- The argument of the logarithm in `Π̂(s + iη)`. -/
private noncomputable def cutArg (m s η x : ℝ) : ℂ :=
  1 - ((x * (1 - x) : ℝ) : ℂ) * (s + η * I) / (m : ℂ) ^ 2

private theorem cutArg_eq (m s η x : ℝ) :
    cutArg m s η x = ((1 - x * (1 - x) * s / m ^ 2 : ℝ) : ℂ)
      + ((-(x * (1 - x) * η / m ^ 2) : ℝ) : ℂ) * I := by
  unfold cutArg
  push_cast
  ring

private theorem continuous_cutArg (m s x : ℝ) : Continuous fun η => cutArg m s η x := by
  unfold cutArg
  fun_prop

private theorem im_complexPolarization_add (α s : ℝ) (hm : m ≠ 0) {η : ℝ} (hη : 0 < η) :
    (complexPolarization α m (s + η * I)).im
      = 2 * α / π * ∫ x in (0 : ℝ)..1, x * (1 - x) * (cutArg m s η x).arg := by
  have hint : IntervalIntegrable
      (fun x => ((x * (1 - x) : ℝ) : ℂ) * log (cutArg m s η x)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.clog ?_ fun x hx => ?_)
    · unfold cutArg
      fun_prop
    · refine arg_mem_slitPlane hm (Or.inl ?_) hx
      simpa using hη.ne'
  have e : (2 * α / π : ℂ) = ((2 * α / π : ℝ) : ℂ) := by
    rw [ofReal_div, ofReal_mul, ofReal_ofNat]
  have h := Complex.imCLM.intervalIntegral_comp_comm hint
  simp only [Complex.imCLM_apply, im_ofReal_mul, log_im] at h
  rw [complexPolarization, e, im_ofReal_mul]
  unfold cutArg at h ⊢
  rw [h]

/-- The imaginary part of the integrand has the limit `-π x (1-x)` above the threshold and `0`
below it. -/
private theorem tendsto_mul_arg_cutArg (hm : m ≠ 0) (hs0 : 0 < s)
    (hx : x * (1 - x) * s ≠ m ^ 2) :
    Tendsto (fun η => x * (1 - x) * (cutArg m s η x).arg) (𝓝[>] 0)
      (𝓝 (-π * {x | m ^ 2 < x * (1 - x) * s}.indicator (fun x => x * (1 - x)) x)) := by
  have hm2 : 0 < m ^ 2 := by positivity
  have hre0 : Tendsto (fun η => cutArg m s η x) (𝓝[>] 0)
      (𝓝 ((1 - x * (1 - x) * s / m ^ 2 : ℝ) : ℂ)) := by
    have h0 : cutArg m s 0 x = ((1 - x * (1 - x) * s / m ^ 2 : ℝ) : ℂ) := by
      rw [cutArg_eq]
      simp
    rw [← h0]
    exact ((continuous_cutArg m s x).tendsto 0).mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hx with h | h
  · have hpos : 0 < 1 - x * (1 - x) * s / m ^ 2 := sub_pos.2 ((div_lt_one hm2).2 h)
    have harg := (continuousAt_arg (ofReal_mem_slitPlane.2 hpos)).tendsto.comp hre0
    rw [arg_ofReal_of_nonneg hpos.le] at harg
    have e : -π * {x | m ^ 2 < x * (1 - x) * s}.indicator (fun x => x * (1 - x)) x
        = x * (1 - x) * 0 := by
      rw [indicator_of_notMem (show x ∉ {x : ℝ | m ^ 2 < x * (1 - x) * s} from
        not_lt.2 h.le), mul_zero, mul_zero]
    rw [e]
    exact harg.const_mul _
  · have hneg : 1 - x * (1 - x) * s / m ^ 2 < 0 := sub_neg.2 ((one_lt_div hm2).2 h)
    have hy : 0 < x * (1 - x) := pos_of_mul_pos_left (hm2.trans h) hs0.le
    have hwithin : Tendsto (fun η => cutArg m s η x) (𝓝[>] 0)
        (𝓝[{z : ℂ | z.im < 0}] ((1 - x * (1 - x) * s / m ^ 2 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hre0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      rw [cutArg_eq, add_im, im_ofReal_mul, ofReal_im, I_im, mul_one, zero_add]
      exact neg_neg_of_pos (div_pos (mul_pos hy hη) hm2)
    have harg := (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := ((1 - x * (1 - x) * s / m ^ 2 : ℝ) : ℂ))
      (by rwa [ofReal_re]) (ofReal_im _)).comp hwithin
    have e : -π * {x | m ^ 2 < x * (1 - x) * s}.indicator (fun x => x * (1 - x)) x
        = x * (1 - x) * -π := by
      rw [indicator_of_mem (show x ∈ {x : ℝ | m ^ 2 < x * (1 - x) * s} from h), mul_comm]
    rw [e]
    exact harg.const_mul _

/-- **The value of `Im Π̂` above the cut**: for `s > 4 m²`,
`Im Π̂(s + iη) → -(α/3) √(1 - 4m²/s) (1 + 2m²/s)` as `η → 0⁺`. -/
theorem tendsto_im_complexPolarization (α : ℝ) (hm : m ≠ 0) (hs : 4 * m ^ 2 < s) :
    Tendsto (fun η : ℝ => (complexPolarization α m (s + η * I)).im) (𝓝[>] 0)
      (𝓝 (absorptivePart α m s)) := by
  have hm2 : 0 < m ^ 2 := by positivity
  have hs0 : 0 < s := (by positivity : (0 : ℝ) ≤ 4 * m ^ 2).trans_lt hs
  have hs0 : 0 < s := (by positivity : (0 : ℝ) ≤ 4 * m ^ 2).trans_lt hs
  have hlim : Tendsto (fun η => ∫ x in (0 : ℝ)..1, x * (1 - x) * (cutArg m s η x).arg) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..1,
        -π * {x | m ^ 2 < x * (1 - x) * s}.indicator (fun x => x * (1 - x)) x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => π)
      ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun η => ?_
      have : Measurable fun x => x * (1 - x) * (cutArg m s η x).arg := by
        refine Measurable.mul (by fun_prop) (measurable_arg.comp ?_)
        unfold cutArg
        fun_prop
      exact this.aestronglyMeasurable
    · refine Eventually.of_forall fun η => ae_of_all _ fun x hx => ?_
      rw [uIoc_of_le zero_le_one] at hx
      have h0 := mul_one_sub_nonneg (Ioc_subset_Icc_self hx)
      have h1 : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (abs_arg_le_pi _)
    · have hfin : ∀ᵐ x : ℝ, x * (1 - x) * s ≠ m ^ 2 := by
        have h : {x : ℝ | x * (1 - x) * s = m ^ 2}.Finite := by
          set β := √(1 - 4 * m ^ 2 / s) with hβ
          refine (Set.toFinite {(1 - β) / 2, (1 + β) / 2}).subset fun x hx => ?_
          have h1 : 0 ≤ 1 - 4 * m ^ 2 / s := sub_nonneg.2 ((div_le_one hs0).2 hs.le)
          have hβ2 : β ^ 2 * s = s - 4 * m ^ 2 := by
            rw [hβ, Real.sq_sqrt h1]
            field_simp
          have h2 : (x - (1 - β) / 2) * (x - (1 + β) / 2) * s = 0 := by
            have hx' : x * (1 - x) * s = m ^ 2 := hx
            linear_combination -hx' - hβ2 / 4
          rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hs0.ne') with h3 | h3
          · exact Or.inl (sub_eq_zero.1 h3)
          · exact Or.inr (sub_eq_zero.1 h3)
        simpa using h.countable.ae_notMem volume
      filter_upwards [hfin] with x hx _
      exact tendsto_mul_arg_cutArg hm hs0 hx
  have hval : 2 * α / π * ∫ x in (0 : ℝ)..1,
        -π * {x | m ^ 2 < x * (1 - x) * s}.indicator (fun x => x * (1 - x)) x
      = absorptivePart α m s := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_above_threshold hs, absorptivePart]
    have := Real.pi_pos.ne'
    field_simp
    ring
  rw [← hval]
  refine (hlim.const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  exact (im_complexPolarization_add α s hm hη).symm

/-! ### The dispersion relation -/

private theorem integrableOn_dispersion_kernel {a q : ℝ} (ha : 0 < a) (hq : q < a) :
    IntegrableOn (fun s => (s * (s - q))⁻¹) (Ioi a) := by
  set c : ℝ := min 1 ((a - q) / a) with hc
  have hc0 : 0 < c := lt_min one_pos (div_pos (sub_pos.2 hq) ha)
  have hbig : IntegrableOn (fun s : ℝ => c⁻¹ * s ^ (-2 : ℝ)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).const_mul _
  refine hbig.mono' ?_ ?_
  · have : Measurable fun s : ℝ => (s * (s - q))⁻¹ := by fun_prop
    exact this.aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun s (hs : a < s) => ?_
    have hs0 : 0 < s := ha.trans hs
    have h1 : c * s ≤ s - q := by
      rcases le_or_gt q 0 with h | h
      · have := mul_le_mul_of_nonneg_right (min_le_left 1 ((a - q) / a) : c ≤ 1) hs0.le
        linarith
      · have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 ((a - q) / a) : c ≤ _) hs0.le
        have h3 : (a - q) / a * s ≤ s - q := by
          rw [div_mul_eq_mul_div, div_le_iff₀ ha]
          nlinarith [mul_le_mul_of_nonneg_left hs.le h.le]
        exact h2.trans h3
    have h4 : 0 < s - q := (mul_pos hc0 hs0).trans_le h1
    have e : c⁻¹ * s ^ (-2 : ℝ) = (s * (c * s))⁻¹ := by
      rw [Real.rpow_neg hs0.le, Real.rpow_two, ← mul_inv]
      congr 1
      ring
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (mul_pos hs0 h4)), e]
    exact inv_anti₀ (mul_pos hs0 (mul_pos hc0 hs0)) (mul_le_mul_of_nonneg_left h1 hs0.le)

private theorem integral_Ioi_dispersion_kernel {a q : ℝ} (ha : 0 < a) (hq : q < a) :
    ∫ s in Ioi a, q * (s * (s - q))⁻¹ = -Real.log (1 - q / a) := by
  set F : ℝ → ℝ := fun s => Real.log (1 - q / s) with hF
  have hpos : ∀ s, a ≤ s → 0 < 1 - q / s := fun s hs => by
    have hs0 : 0 < s := ha.trans_le hs
    rw [sub_pos, div_lt_one hs0]
    exact hq.trans_le hs
  have hderiv : ∀ s ∈ Ici a, HasDerivAt F (q * (s * (s - q))⁻¹) s := by
    intro s (hs : a ≤ s)
    have hs0 : 0 < s := ha.trans_le hs
    have hsq : s - q ≠ 0 := (sub_pos.2 (hq.trans_le hs)).ne'
    have h := (((hasDerivAt_inv hs0.ne').const_mul q).const_sub 1).log (hpos s hs).ne'
    refine h.congr_deriv ?_
    have e : 1 - q * s⁻¹ = (s - q) / s := by
      field_simp
    rw [e]
    field_simp
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => 1 - q / s) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_sub (1 : ℝ)
    simpa using h.log one_ne_zero
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((integrableOn_dispersion_kernel ha hq).const_mul _) hlim, zero_sub]

/-- **The dispersion relation**: for `q² < 4 m²`,
`Π̂(q²) = (q²/π) ∫_{4m²}^∞ Im Π̂(s + i0)/(s (s - q²)) ds`. -/
theorem dispersion_relation (α : ℝ) (hm : m ≠ 0) (hq : q2 < 4 * m ^ 2) :
    renormalizedPolarization α m q2
      = q2 / π * ∫ s in Ioi (4 * m ^ 2), absorptivePart α m s / (s * (s - q2)) := by
  have hm2 : 0 < m ^ 2 := by positivity
  have h4 : (0 : ℝ) < 4 * m ^ 2 := by positivity
  set f : ℝ → ℝ → ℝ := fun x s =>
    {x | m ^ 2 < x * (1 - x) * s}.indicator (fun x => x * (1 - x)) x * (s * (s - q2))⁻¹ with hf
  have hK := integrableOn_dispersion_kernel h4 hq
  have hfi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (4 * m ^ 2)))) := by
    have hbound := (integrable_const (μ := volume.restrict (Ioc (0 : ℝ) 1)) (1 : ℝ)).mul_prod
      hK.norm
    refine hbound.mono' ?_ ?_
    · have : Measurable (Function.uncurry f) := by
        have e : Function.uncurry f
            = fun p : ℝ × ℝ => {p : ℝ × ℝ | m ^ 2 < p.1 * (1 - p.1) * p.2}.indicator
              (fun p => p.1 * (1 - p.1)) p * (p.2 * (p.2 - q2))⁻¹ := by
          funext p
          simp only [Function.uncurry, hf, indicator_apply, mem_ofPred_eq]
        rw [e]
        exact ((by fun_prop : Measurable fun p : ℝ × ℝ => p.1 * (1 - p.1)).indicator
          (measurableSet_lt measurable_const (by fun_prop))).mul (by fun_prop)
      exact this.aestronglyMeasurable
    · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioi)]
      refine ae_of_all _ fun p hp => ?_
      have h0 := mul_one_sub_nonneg (Ioc_subset_Icc_self hp.1)
      have h1 : p.1 * (1 - p.1) ≤ 1 := by nlinarith [hp.1.1, hp.1.2]
      simp only [Function.uncurry, hf, norm_mul, one_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      refine (norm_indicator_le_norm_self (fun x : ℝ => x * (1 - x)) _).trans ?_
      rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  -- the integral over `s` at fixed parameter
  have hinner : ∀ x ∈ Ioc (0 : ℝ) 1, q2 * ∫ s in Ioi (4 * m ^ 2), f x s
      = -(x * (1 - x) * Real.log (1 - x * (1 - x) * q2 / m ^ 2)) := by
    intro x hx
    rcases (mul_one_sub_nonneg (Ioc_subset_Icc_self hx)).eq_or_lt with h0 | h0
    · have : ∀ s, f x s = 0 := fun s => by
        simp [hf, indicator_apply, ← h0]
      simp [this, ← h0]
    set y := x * (1 - x) with hy
    have hy4 : y ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    set a := m ^ 2 / y with ha
    have ha4 : 4 * m ^ 2 ≤ a := by
      rw [ha, le_div_iff₀ h0]
      nlinarith [mul_le_mul_of_nonneg_left hy4 h4.le]
    have ha0 : 0 < a := h4.trans_le ha4
    have hfe : ∀ s, f x s = (Ioi a).indicator (fun s => y * (s * (s - q2))⁻¹) s := by
      intro s
      have hiff : m ^ 2 < y * s ↔ a < s := by
        rw [ha, div_lt_iff₀' h0]
      simp only [hf, indicator_apply, mem_ofPred_eq, mem_Ioi, ← hy, hiff, ite_mul, zero_mul]
    simp only [hfe]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi ha4),
      integral_const_mul, ← mul_assoc, mul_comm q2, mul_assoc, ← integral_const_mul,
      integral_Ioi_dispersion_kernel ha0 (hq.trans_le ha4), ha, div_div_eq_mul_div,
      mul_comm q2, mul_neg]
  -- the integral over the parameter at fixed `s`
  have houter : ∀ s ∈ Ioi (4 * m ^ 2), ∫ x in Ioc (0 : ℝ) 1, f x s
      = √(1 - 4 * m ^ 2 / s) * (1 + 2 * m ^ 2 / s) / 6 * (s * (s - q2))⁻¹ := by
    intro s hs
    simp only [hf]
    rw [integral_mul_const, setIntegral_above_threshold hs]
  have hswap := integral_integral_swap hfi
  have hL : renormalizedPolarization α m q2
      = -(2 * α / π) * (q2 * ∫ x in Ioc (0 : ℝ) 1, ∫ s in Ioi (4 * m ^ 2), f x s) := by
    have h : ∫ x in Ioc (0 : ℝ) 1, x * (1 - x) * Real.log (1 - x * (1 - x) * q2 / m ^ 2)
        = -(q2 * ∫ x in Ioc (0 : ℝ) 1, ∫ s in Ioi (4 * m ^ 2), f x s) := by
      rw [← integral_const_mul, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [hinner x hx, neg_neg]
    rw [renormalizedPolarization, intervalIntegral.integral_of_le zero_le_one, h]
    ring
  have hR : ∫ s in Ioi (4 * m ^ 2), absorptivePart α m s / (s * (s - q2))
      = -(2 * α) * ∫ s in Ioi (4 * m ^ 2), ∫ x in Ioc (0 : ℝ) 1, f x s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [houter s hs, absorptivePart]
    ring
  rw [hL, hR, hswap]
  ring

end PhysicsMath.ParticlePhysics.VacuumPolarization
