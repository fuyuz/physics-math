module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PhysicsMath.ParticlePhysics.VacuumPolarization.Renormalized

/-!
# The running charge

The charge that a probe of spacelike momentum `q² = -Q²` sees is `α(Q) = α/(1 - Π̂(-Q²))`:

`1/α(Q) = 1/α - (2/π) ∫₀¹ x (1-x) log (1 + x (1-x) Q²/m²) dx`.

It increases with `Q`. For `Q ≪ m` the change is `α Q²/(15π m²)`, for `Q ≫ m` it is
`(α/3π) (log (Q²/m²) - 5/3)`. The formula is meant below the scale of `LandauScale.lean`.

## Physical assumptions
Those of `Tensor.lean` and the chain of loops of `ChargeRenormalization.lean` (inputs that
describe the interaction); no postulate is added.

## Main definitions
- `vacuumShift m Q = Π̂(-Q²)/α`, `runningCharge α m Q`

## Main results
- `inv_runningCharge`, `strictMonoOn_runningCharge`
- `vacuumShift_le`, `le_vacuumShift`, `tendsto_vacuumShift_div`: small `Q`
- `vacuumShift_sub_log_mem`: large `Q`
- `abs_inv_heavy_field_le`: a heavy field decouples

## Not covered
Higher loops, and fields that are not free fermions.

## References
- M. Gell-Mann, F. E. Low, *Quantum Electrodynamics at Small Distances*, Phys. Rev. 95, 1300
  (1954)
- T. Appelquist, J. Carazzone, *Infrared singularities and massive fields*, Phys. Rev. D 11,
  2856 (1975)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open MeasureTheory Set Filter
open scoped Real Topology

variable {α m Q x : ℝ}

/-- `Π̂(-Q²)/α = (2/π) ∫₀¹ x (1-x) log (1 + x (1-x) Q²/m²) dx`. -/
noncomputable def vacuumShift (m Q : ℝ) : ℝ := renormalizedPolarization 1 m (-Q ^ 2)

/-- **The running charge** `α(Q) = α/(1 - Π̂(-Q²))`. -/
noncomputable def runningCharge (α m Q : ℝ) : ℝ :=
  α / (1 - renormalizedPolarization α m (-Q ^ 2))

theorem renormalizedPolarization_eq_mul (α m q2 : ℝ) :
    renormalizedPolarization α m q2 = α * renormalizedPolarization 1 m q2 := by
  unfold renormalizedPolarization
  ring

theorem renormalizedPolarization_neg_sq (α m Q : ℝ) :
    renormalizedPolarization α m (-Q ^ 2) = α * vacuumShift m Q :=
  renormalizedPolarization_eq_mul _ _ _

theorem runningCharge_eq (α m Q : ℝ) : runningCharge α m Q = α / (1 - α * vacuumShift m Q) := by
  rw [runningCharge, renormalizedPolarization_neg_sq]

theorem vacuumShift_eq (m Q : ℝ) :
    vacuumShift m Q = 2 / π * ∫ x in (0 : ℝ)..1,
      x * (1 - x) * Real.log (1 + x * (1 - x) * Q ^ 2 / m ^ 2) := by
  unfold vacuumShift renormalizedPolarization
  rw [mul_one]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  congr 2
  ring

/-- **The inverse coupling**:
`1/α(Q) = 1/α - (2/π) ∫₀¹ x (1-x) log (1 + x (1-x) Q²/m²) dx`. -/
theorem inv_runningCharge (hα : α ≠ 0) (m Q : ℝ) :
    (runningCharge α m Q)⁻¹ = α⁻¹ - 2 / π * ∫ x in (0 : ℝ)..1,
      x * (1 - x) * Real.log (1 + x * (1 - x) * Q ^ 2 / m ^ 2) := by
  rw [runningCharge_eq, inv_div, ← vacuumShift_eq, sub_div, mul_div_cancel_left₀ _ hα, one_div]

theorem mul_one_sub_nonneg (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ x * (1 - x) :=
  mul_nonneg hx.1 (sub_nonneg.2 hx.2)

private theorem one_le_arg (m Q : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    1 ≤ 1 + x * (1 - x) * Q ^ 2 / m ^ 2 :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg (mul_one_sub_nonneg hx) (sq_nonneg _))
    (sq_nonneg _))

private theorem continuousOn_integrand (m Q : ℝ) :
    ContinuousOn (fun x => x * (1 - x) * Real.log (1 + x * (1 - x) * Q ^ 2 / m ^ 2))
      (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => ?_)
  exact (one_pos.trans_le (one_le_arg m Q hx)).ne'

private theorem integral_sq_mul_one_sub_sq :
    ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ 2 = 1 / 30 := by
  have e : ∀ x : ℝ, (x * (1 - x)) ^ 2 = x ^ 2 - 2 * x ^ 3 + x ^ 4 := fun x => by ring
  have h : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 1 := fun f hf =>
    hf.intervalIntegrable _ _
  simp only [e]
  rw [intervalIntegral.integral_add (h _ (by fun_prop)) (h _ (by fun_prop)),
    intervalIntegral.integral_sub (h _ (by fun_prop)) (h _ (by fun_prop)),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

private theorem integral_cube_mul_one_sub_cube :
    ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ 3 = 1 / 140 := by
  have e : ∀ x : ℝ, (x * (1 - x)) ^ 3 = x ^ 3 - 3 * x ^ 4 + 3 * x ^ 5 - x ^ 6 :=
    fun x => by ring
  have h : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 1 := fun f hf =>
    hf.intervalIntegrable _ _
  simp only [e]
  rw [intervalIntegral.integral_sub (h _ (by fun_prop)) (h _ (by fun_prop)),
    intervalIntegral.integral_add (h _ (by fun_prop)) (h _ (by fun_prop)),
    intervalIntegral.integral_sub (h _ (by fun_prop)) (h _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow, integral_pow, integral_pow]
  norm_num

theorem vacuumShift_nonneg (m Q : ℝ) : 0 ≤ vacuumShift m Q := by
  rw [vacuumShift_eq]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_)
  exact mul_nonneg (mul_one_sub_nonneg hx) (Real.log_nonneg (one_le_arg m Q hx))

theorem vacuumShift_zero (m : ℝ) : vacuumShift m 0 = 0 := by
  simp [vacuumShift_eq]

/-- **Small momenta, upper bound**: `Π̂(-Q²) ≤ α Q²/(15π m²)`. -/
theorem vacuumShift_le (m Q : ℝ) : vacuumShift m Q ≤ Q ^ 2 / (15 * π * m ^ 2) := by
  have h : ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log (1 + x * (1 - x) * Q ^ 2 / m ^ 2)
      ≤ ∫ x in (0 : ℝ)..1, Q ^ 2 / m ^ 2 * (x * (1 - x)) ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (continuousOn_integrand m Q).intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    have h1 := Real.log_le_sub_one_of_pos (one_pos.trans_le (one_le_arg m Q hx))
    rw [add_sub_cancel_left] at h1
    refine (mul_le_mul_of_nonneg_left h1 (mul_one_sub_nonneg hx)).trans_eq ?_
    ring
  rw [intervalIntegral.integral_const_mul, integral_sq_mul_one_sub_sq] at h
  rw [vacuumShift_eq]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  field_simp
  ring

/-- **Small momenta, lower bound**:
`Π̂(-Q²) ≥ (α Q²/(15π m²)) (1 - 3 Q²/(28 m²))`. -/
theorem le_vacuumShift (m Q : ℝ) :
    Q ^ 2 / (15 * π * m ^ 2) * (1 - 3 * Q ^ 2 / (28 * m ^ 2)) ≤ vacuumShift m Q := by
  set t : ℝ := Q ^ 2 / m ^ 2 with ht
  have ht0 : 0 ≤ t := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h : ∫ x in (0 : ℝ)..1, (t * (x * (1 - x)) ^ 2 - t ^ 2 / 2 * (x * (1 - x)) ^ 3)
      ≤ ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log (1 + x * (1 - x) * Q ^ 2 / m ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (continuousOn_integrand m Q).intervalIntegrable fun x hx => ?_
    set y : ℝ := x * (1 - x) * Q ^ 2 / m ^ 2 with hy
    have hy0 : 0 ≤ y := by
      have := one_le_arg m Q hx
      linarith
    have hlog : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
      refine le_trans ?_ (Real.le_log_one_add_of_nonneg hy0)
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_nonneg hy0 3]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hlog (mul_one_sub_nonneg hx))
    rw [hy, ht]
    ring
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sq_mul_one_sub_sq,
    integral_cube_mul_one_sub_cube] at h
  rw [vacuumShift_eq]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  have e : Q ^ 2 / (15 * π * m ^ 2) = t / (15 * π) := by
    rw [ht, div_div, mul_comm (m ^ 2)]
  have e' : 3 * Q ^ 2 / (28 * m ^ 2) = 3 / 28 * t := by
    rw [ht]
    ring
  rw [e, e']
  field_simp
  ring

/-- **The leading change at small momenta**: `Π̂(-Q²)/(α Q²/(15π m²)) → 1` as `Q → 0`. -/
theorem tendsto_vacuumShift_div (hm : m ≠ 0) :
    Tendsto (fun Q => vacuumShift m Q / (Q ^ 2 / (15 * π * m ^ 2))) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto (fun Q : ℝ => 1 - 3 * Q ^ 2 / (28 * m ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous fun Q : ℝ => 1 - 3 * Q ^ 2 / (28 * m ^ 2) := by fun_prop
    have := hc.tendsto 0
    rw [zero_pow two_ne_zero, mul_zero, zero_div, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hpos : ∀ Q : ℝ, Q ≠ 0 → 0 < Q ^ 2 / (15 * π * m ^ 2) := fun Q hQ => by
    have := Real.pi_pos
    positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with Q hQ
    rw [le_div_iff₀ (hpos Q hQ), mul_comm]
    exact le_vacuumShift m Q
  · filter_upwards [self_mem_nhdsWithin] with Q hQ
    rw [div_le_one (hpos Q hQ)]
    exact vacuumShift_le m Q

/-! ### Large momenta -/

private theorem continuous_mul_mul_log :
    Continuous fun x : ℝ => x * (x * Real.log x) :=
  continuous_id.mul Real.continuous_mul_log

private theorem integral_mul_one_sub_mul_log :
    ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log x = -(5 / 36) := by
  set F : ℝ → ℝ := fun x => x * (x * Real.log x) / 2 - x ^ 2 / 4
    - (x ^ 2 * (x * Real.log x) / 3 - x ^ 3 / 9) with hF
  have hFc : Continuous F := by
    have := Real.continuous_mul_log
    fun_prop
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (x * (1 - x) * Real.log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hl : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log x + 1) x :=
      Real.hasDerivAt_mul_log hx0
    have h := ((((hasDerivAt_id x).mul hl).div_const 2).sub ((hasDerivAt_pow 2 x).div_const 4)).sub
      ((((hasDerivAt_pow 2 x).mul hl).div_const 3).sub ((hasDerivAt_pow 3 x).div_const 9))
    refine h.congr_deriv ?_
    simp only [id]
    push_cast
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x * (1 - x) * Real.log x) volume 0 1 := by
    have e : (fun x : ℝ => x * (1 - x) * Real.log x)
        = fun x => (1 - x) * (x * Real.log x) := by
      funext x
      ring
    rw [e]
    exact ((continuous_const.sub continuous_id).mul
      Real.continuous_mul_log).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFc.continuousOn hderiv
    hint]
  norm_num [hF]

/-- `∫₀¹ x (1-x) log (x (1-x)) dx = -5/18`. -/
private theorem integral_mul_one_sub_mul_log_mul :
    IntervalIntegrable (fun x : ℝ => x * (1 - x) * Real.log (x * (1 - x))) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log (x * (1 - x)) = -(5 / 18) := by
  have hc : Continuous fun x : ℝ => x * (1 - x) * Real.log (x * (1 - x)) :=
    Real.continuous_mul_log.comp (by fun_prop : Continuous fun x : ℝ => x * (1 - x))
  have h1 : IntervalIntegrable (fun x : ℝ => x * (1 - x) * Real.log x) volume 0 1 := by
    have e : (fun x : ℝ => x * (1 - x) * Real.log x)
        = fun x => (1 - x) * (x * Real.log x) := by
      funext x
      ring
    rw [e]
    exact ((continuous_const.sub continuous_id).mul
      Real.continuous_mul_log).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => x * (1 - x) * Real.log (1 - x)) volume 0 1 := by
    have e : (fun x : ℝ => x * (1 - x) * Real.log (1 - x))
        = fun x => x * ((1 - x) * Real.log (1 - x)) := by
      funext x
      ring
    rw [e]
    exact (continuous_id.mul (Real.continuous_mul_log.comp
      (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hrefl : ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log (1 - x)
      = ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log x := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => x * (1 - x) * Real.log x) (a := 0) (b := 1) 1
    rw [sub_self, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [sub_sub_cancel]
    ring
  refine ⟨hc.intervalIntegrable _ _, ?_⟩
  have hsplit : ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log (x * (1 - x))
      = ∫ x in (0 : ℝ)..1, (x * (1 - x) * Real.log x + x * (1 - x) * Real.log (1 - x)) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    rcases eq_or_ne (1 - x) 0 with h | h
    · simp [h]
    rw [Real.log_mul h0 h]
    ring
  rw [hsplit, intervalIntegral.integral_add h1 h2, hrefl, integral_mul_one_sub_mul_log]
  norm_num

/-- **Large momenta**:
`0 ≤ Π̂(-Q²) - (α/3π) (log (Q²/m²) - 5/3) ≤ 2 α m²/(π Q²)`. -/
theorem vacuumShift_sub_log_mem (hm : m ≠ 0) (hQ : Q ≠ 0) :
    vacuumShift m Q - 1 / (3 * π) * (Real.log (Q ^ 2 / m ^ 2) - 5 / 3)
      ∈ Icc 0 (2 * m ^ 2 / (π * Q ^ 2)) := by
  set t : ℝ := Q ^ 2 / m ^ 2 with ht
  have ht0 : 0 < t := by positivity
  set R : ℝ → ℝ := fun x => x * (1 - x) * Real.log (1 + x * (1 - x) * Q ^ 2 / m ^ 2)
    - x * (1 - x) * Real.log t - x * (1 - x) * Real.log (x * (1 - x)) with hR
  have hi1 : IntervalIntegrable (fun x : ℝ => x * (1 - x) * Real.log t) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi0 := (continuousOn_integrand m Q).intervalIntegrable (μ := volume)
  have hi2 := integral_mul_one_sub_mul_log_mul.1
  have hRi : IntervalIntegrable R volume 0 1 := (hi0.sub hi1).sub hi2
  have hRval : ∫ x in (0 : ℝ)..1, R x
      = (∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log (1 + x * (1 - x) * Q ^ 2 / m ^ 2))
        - 1 / 6 * Real.log t + 5 / 18 := by
    simp only [hR]
    rw [intervalIntegral.integral_sub (hi0.sub hi1) hi2, intervalIntegral.integral_sub hi0 hi1,
      intervalIntegral.integral_mul_const, integral_mul_one_sub,
      integral_mul_one_sub_mul_log_mul.2, sub_neg_eq_add]
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ R x ∧ R x ≤ t⁻¹ := by
    intro x hx
    rcases (mul_one_sub_nonneg hx).eq_or_lt with h | h
    · simp only [hR, ← h, zero_mul, sub_zero]
      exact ⟨le_rfl, inv_nonneg.2 ht0.le⟩
    set y := x * (1 - x) with hy
    have hyt : 0 < y * t := mul_pos h ht0
    have e : R x = y * Real.log (1 + (y * t)⁻¹) := by
      have e1 : 1 + y * Q ^ 2 / m ^ 2 = (y * t) * (1 + (y * t)⁻¹) := by
        rw [mul_add, mul_inv_cancel₀ hyt.ne', ht]
        ring
      have h2 : 0 < 1 + (y * t)⁻¹ := by positivity
      simp only [hR, ← hy]
      rw [e1, Real.log_mul hyt.ne' h2.ne', Real.log_mul h.ne' ht0.ne']
      ring
    have h1 : 1 ≤ 1 + (y * t)⁻¹ := le_add_of_nonneg_right (inv_nonneg.2 hyt.le)
    rw [e]
    refine ⟨mul_nonneg h.le (Real.log_nonneg h1), ?_⟩
    have h2 := Real.log_le_sub_one_of_pos (one_pos.trans_le h1)
    rw [add_sub_cancel_left] at h2
    refine (mul_le_mul_of_nonneg_left h2 h.le).trans_eq ?_
    rw [mul_inv, mul_inv_cancel_left₀ h.ne']
  have hlo : 0 ≤ ∫ x in (0 : ℝ)..1, R x :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx => (hbound x hx).1
  have hhi : ∫ x in (0 : ℝ)..1, R x ≤ t⁻¹ := by
    have := intervalIntegral.integral_mono_on zero_le_one hRi
      (_root_.intervalIntegrable_const) fun x hx => (hbound x hx).2
    simpa using this
  have key : vacuumShift m Q - 1 / (3 * π) * (Real.log t - 5 / 3)
      = 2 / π * ∫ x in (0 : ℝ)..1, R x := by
    rw [hRval, vacuumShift_eq]
    ring
  rw [key]
  refine ⟨mul_nonneg (by positivity) hlo, ?_⟩
  refine (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq ?_
  rw [ht]
  field_simp

/-- `Π̂(-Q²) - (α/3π) (log (Q²/m²) - 5/3) → 0` as `Q → ∞`. -/
theorem tendsto_vacuumShift_sub_log (hm : m ≠ 0) :
    Tendsto (fun Q => vacuumShift m Q - 1 / (3 * π) * (Real.log (Q ^ 2 / m ^ 2) - 5 / 3)) atTop
      (𝓝 0) := by
  have h : Tendsto (fun Q : ℝ => 2 * m ^ 2 / (π * Q ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop Real.pi_pos)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with Q hQ
    exact (vacuumShift_sub_log_mem hm hQ.ne').1
  · filter_upwards [eventually_gt_atTop 0] with Q hQ
    exact (vacuumShift_sub_log_mem hm hQ.ne').2

/-! ### Monotonicity -/

theorem strictMonoOn_vacuumShift (hm : m ≠ 0) : StrictMonoOn (vacuumShift m) (Ici 0) := by
  intro a (ha : 0 ≤ a) b _ hab
  rw [vacuumShift_eq, vacuumShift_eq]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have harg : ∀ x ∈ Icc (0 : ℝ) 1,
      1 + x * (1 - x) * a ^ 2 / m ^ 2 ≤ 1 + x * (1 - x) * b ^ 2 / m ^ 2 := fun x hx => by
    have := mul_one_sub_nonneg hx
    gcongr
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos
    ((uIcc_of_le (zero_le_one' ℝ)) ▸ continuousOn_integrand m a)
    ((uIcc_of_le (zero_le_one' ℝ)) ▸ continuousOn_integrand m b) (fun x hx => ?_)
    ⟨1 / 2, by norm_num, ?_⟩
  · have hx' := Ioc_subset_Icc_self hx
    exact mul_le_mul_of_nonneg_left (Real.log_le_log
      (one_pos.trans_le (one_le_arg m a hx')) (harg x hx')) (mul_one_sub_nonneg hx')
  · have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
    have hm2 : 0 < m ^ 2 := by positivity
    refine mul_lt_mul_of_pos_left (Real.log_lt_log
      (one_pos.trans_le (one_le_arg m a (by norm_num))) ?_) (by norm_num)
    gcongr

/-- **The running charge increases with the momentum**, as long as `Π̂ < 1`. -/
theorem strictMonoOn_runningCharge (hα : 0 < α) (hm : m ≠ 0) :
    StrictMonoOn (runningCharge α m) {Q | 0 ≤ Q ∧ α * vacuumShift m Q < 1} := by
  intro a ha b hb hab
  rw [runningCharge_eq, runningCharge_eq]
  have h := mul_lt_mul_of_pos_left (strictMonoOn_vacuumShift hm ha.1 hb.1 hab) hα
  exact div_lt_div_of_pos_left hα (sub_pos.2 hb.2) (by linarith)

/-! ### Decoupling -/

/-- **A heavy field decouples**: a field of the mass `M`, charge `z` and `N` colours changes
`1/α(Q)` by at most `N z² Q²/(15π M²)`. Here `P` is the value of `Π̂` of all other fields. -/
theorem abs_inv_heavy_field_le (hα : α ≠ 0) (N : ℕ) (z M Q P : ℝ) :
    |(α / (1 - (P + N * z ^ 2 * renormalizedPolarization α M (-Q ^ 2))))⁻¹
        - (α / (1 - P))⁻¹| ≤ N * z ^ 2 * (Q ^ 2 / (15 * π * M ^ 2)) := by
  have e : (α / (1 - (P + N * z ^ 2 * renormalizedPolarization α M (-Q ^ 2))))⁻¹
      - (α / (1 - P))⁻¹ = -(N * z ^ 2 * vacuumShift M Q) := by
    rw [renormalizedPolarization_neg_sq, inv_div, inv_div]
    field_simp
    ring
  have h0 : 0 ≤ (N : ℝ) * z ^ 2 := by positivity
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg h0 (vacuumShift_nonneg M Q))]
  exact mul_le_mul_of_nonneg_left (vacuumShift_le M Q) h0

end PhysicsMath.ParticlePhysics.VacuumPolarization
