module

public import PhysicsMath.ParticlePhysics.Unification.BetaCoefficients
public import PhysicsMath.ParticlePhysics.Unification.RunningCoupling
public import PhysicsMath.ParticlePhysics.VacuumPolarization.RunningCharge

/-!
# The beta function of quantum electrodynamics at one loop

`Q d(1/α)/dQ = -(2/3π) h(Q/m)` with `h = 6 ∫₀¹ x² (1-x)² Q²/(m² + x (1-x) Q²) dx`, which grows
from `0` to `1`. In terms of `e = √(4πα)`: `Q de/dQ = b e³/(16π²)` with `b = (4/3) h`. For several
fields of charges `z_f` with `N_f` colours, `b = (4/3) ∑ N_f z_f² h_f`: the coefficient
`runningCoefficient` of `Unification/BetaCoefficients.lean` for the fermions of a `U(1)`, one
Dirac field being two chiral ones. For `m → 0` at fixed `α(Q₀)` the running charge becomes the
solution of the one-loop equation with `b = 4/3`.

## Physical assumptions
Those of `RunningCharge.lean`; no postulate is added.

## Main definitions
- `screeningRate m Q`: `h`
- `fieldsPolarization α N z m q²`, `fieldsCharge α N z m Q`

## Main results
- `hasDerivAt_inv_runningCharge`, `screeningRate_lt_one`, `screeningRate_le`,
  `tendsto_screeningRate`
- `hasDerivAt_charge`: `Q de/dQ = b e³/(16π²)`
- `hasDerivAt_fieldsCharge`: the same for several fields, with `runningCoefficient`
- `tendsto_runningCharge_fixed_reference`, `isOneLoopRunning_massless`

## References
- M. Gell-Mann, F. E. Low, *Quantum Electrodynamics at Small Distances*, Phys. Rev. 95, 1300
  (1954)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open MeasureTheory Set Filter Metric PhysicsMath.ParticlePhysics.Unification
open scoped Real Topology

variable {α m Q : ℝ}

/-- `h(Q/m) = 6 ∫₀¹ x² (1-x)² Q²/(m² + x (1-x) Q²) dx`, the share of the full rate at which the
charge runs at the momentum `Q`. -/
noncomputable def screeningRate (m Q : ℝ) : ℝ :=
  6 * ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ 2 * Q ^ 2 / (m ^ 2 + x * (1 - x) * Q ^ 2)

private theorem den_pos (hm : m ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (Q : ℝ) :
    0 < m ^ 2 + x * (1 - x) * Q ^ 2 := by
  have h1 : 0 < m ^ 2 := by positivity
  have h2 := mul_nonneg (mul_one_sub_nonneg hx) (sq_nonneg Q)
  linarith

private theorem continuousOn_rate (hm : m ≠ 0) (Q : ℝ) :
    ContinuousOn (fun x => (x * (1 - x)) ^ 2 * Q ^ 2 / (m ^ 2 + x * (1 - x) * Q ^ 2))
      (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (den_pos hm hx Q).ne'

theorem hasDerivAt_vacuumShift (hm : m ≠ 0) (hQ : Q ≠ 0) :
    HasDerivAt (vacuumShift m) (2 / (3 * π) * screeningRate m Q / Q) Q := by
  have hm2 : 0 < m ^ 2 := by positivity
  set F : ℝ → ℝ → ℝ := fun Q x => x * (1 - x) * Real.log (1 + x * (1 - x) * Q ^ 2 / m ^ 2) with hF
  set F' : ℝ → ℝ → ℝ := fun Q x =>
    x * (1 - x) * (2 * (x * (1 - x)) * Q / (m ^ 2 + x * (1 - x) * Q ^ 2)) with hF'
  have hmeas : ∀ Q : ℝ, AEStronglyMeasurable (F Q) (volume.restrict (uIoc 0 1)) := fun Q => by
    have : Measurable (F Q) := by
      simp only [hF]
      fun_prop
    exact this.aestronglyMeasurable
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := Q) (a := 0) (b := 1)
    (bound := fun _ => 2 * (|Q| + 1) / m ^ 2) (s := ball Q 1) (ball_mem_nhds _ one_pos)
    (Eventually.of_forall hmeas) ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · have e : vacuumShift m = fun Q => 2 / π * ∫ x in (0 : ℝ)..1, F Q x :=
      funext fun Q => vacuumShift_eq m Q
    rw [e]
    refine (h.const_mul (2 / π)).congr_deriv ?_
    have e2 : ∫ x in (0 : ℝ)..1, F' Q x = 2 / Q * ∫ x in (0 : ℝ)..1,
        (x * (1 - x)) ^ 2 * Q ^ 2 / (m ^ 2 + x * (1 - x) * Q ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hF']
      field_simp
    rw [e2, screeningRate]
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.log (by fun_prop) fun x hx => ?_))
    rw [uIcc_of_le zero_le_one] at hx
    have := div_nonneg (mul_nonneg (mul_one_sub_nonneg hx) (sq_nonneg Q)) hm2.le
    linarith
  · have : Measurable (F' Q) := by
      simp only [hF']
      fun_prop
    exact this.aestronglyMeasurable
  · refine ae_of_all _ fun x hx P hP => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have hx' := Ioc_subset_Icc_self hx
    have h0 := mul_one_sub_nonneg hx'
    have h1 : x * (1 - x) ≤ 1 := by nlinarith [hx'.1, hx'.2]
    have hd := den_pos hm hx' P
    have hP' : |P| ≤ |Q| + 1 := by
      have := (abs_sub_abs_le_abs_sub P Q).trans (mem_ball_iff_norm.1 hP).le
      linarith
    have hle : m ^ 2 ≤ m ^ 2 + x * (1 - x) * P ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg h0 (sq_nonneg _))
    simp only [hF']
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_div, abs_of_pos hd, abs_mul, abs_mul,
      abs_two, abs_of_nonneg h0]
    refine (mul_le_of_le_one_left (by positivity) h1).trans ?_
    refine div_le_div₀ (by positivity) ?_ hm2 hle
    refine mul_le_mul ?_ hP' (abs_nonneg _) (by norm_num)
    linarith
  · refine ae_of_all _ fun x hx P _ => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have hx' := Ioc_subset_Icc_self hx
    have hd := den_pos hm hx' P
    have hpos : 0 < 1 + x * (1 - x) * P ^ 2 / m ^ 2 := by
      have := div_nonneg (mul_nonneg (mul_one_sub_nonneg hx') (sq_nonneg P)) hm2.le
      linarith
    have h1 := ((((hasDerivAt_pow 2 P).const_mul (x * (1 - x))).div_const (m ^ 2)).const_add
      1).log hpos.ne'
    refine (h1.const_mul (x * (1 - x))).congr_deriv ?_
    simp only [hF']
    push_cast
    field_simp

/-- **The beta function**: `Q d(1/α)/dQ = -(2/3π) h(Q/m)`. -/
theorem hasDerivAt_inv_runningCharge (hα : α ≠ 0) (hm : m ≠ 0) (hQ : Q ≠ 0) :
    HasDerivAt (fun Q => (runningCharge α m Q)⁻¹) (-(2 / (3 * π) * screeningRate m Q) / Q) Q := by
  have e : (fun Q => (runningCharge α m Q)⁻¹) = fun Q => α⁻¹ - vacuumShift m Q := by
    funext Q
    rw [inv_runningCharge hα, vacuumShift_eq]
  rw [e, neg_div]
  exact (hasDerivAt_vacuumShift hm hQ).const_sub _

/-! ### The size of the rate -/

theorem screeningRate_nonneg (m Q : ℝ) : 0 ≤ screeningRate m Q := by
  refine mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_)
  have := mul_one_sub_nonneg hx
  positivity

/-- `h ≤ Q²/(5 m²)`: at small momenta the charge hardly runs. -/
theorem screeningRate_le (hm : m ≠ 0) (Q : ℝ) : screeningRate m Q ≤ Q ^ 2 / (5 * m ^ 2) := by
  have hm2 : 0 < m ^ 2 := by positivity
  have h : ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ 2 * Q ^ 2 / (m ^ 2 + x * (1 - x) * Q ^ 2)
      ≤ ∫ x in (0 : ℝ)..1, Q ^ 2 / m ^ 2 * (x - x ^ 2) ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (continuousOn_rate hm Q).intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    have h0 := mul_one_sub_nonneg hx
    refine (div_le_div_of_nonneg_left (by positivity) hm2
      (le_add_of_nonneg_right (mul_nonneg h0 (sq_nonneg _)))).trans_eq ?_
    ring
  have e : ∀ x : ℝ, (x - x ^ 2) ^ 2 = x ^ 2 - 2 * x ^ 3 + x ^ 4 := fun x => by ring
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 1 := fun f hf =>
    hf.intervalIntegrable _ _
  have hv : ∫ x in (0 : ℝ)..1, (x - x ^ 2) ^ 2 = 1 / 30 := by
    simp only [e]
    rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    norm_num
  rw [intervalIntegral.integral_const_mul, hv] at h
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
  field_simp
  ring

/-- `1 - h ≤ 6 m²/Q²` and `h < 1`. -/
theorem screeningRate_mem (hm : m ≠ 0) (hQ : Q ≠ 0) :
    1 - 6 * m ^ 2 / Q ^ 2 ≤ screeningRate m Q ∧ screeningRate m Q < 1 := by
  have hm2 : 0 < m ^ 2 := by positivity
  have hQ2 : 0 < Q ^ 2 := by positivity
  set R : ℝ → ℝ := fun x => x * (1 - x) * m ^ 2 / (m ^ 2 + x * (1 - x) * Q ^ 2) with hR
  have hRc : ContinuousOn R (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (den_pos hm hx Q).ne'
  have hsum : ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ 2 * Q ^ 2 / (m ^ 2 + x * (1 - x) * Q ^ 2)
      = 1 / 6 - ∫ x in (0 : ℝ)..1, R x := by
    rw [← integral_mul_one_sub, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) hRc.intervalIntegrable]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hd := (den_pos hm hx Q).ne'
    simp only [hR]
    field_simp
    ring
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ R x ∧ R x ≤ m ^ 2 / Q ^ 2 := by
    intro x hx
    have h0 := mul_one_sub_nonneg hx
    have hd := den_pos hm hx Q
    refine ⟨div_nonneg (mul_nonneg h0 hm2.le) hd.le, ?_⟩
    rw [hR, div_le_div_iff₀ hd hQ2]
    nlinarith [mul_nonneg hm2.le hm2.le]
  have hhi : ∫ x in (0 : ℝ)..1, R x ≤ m ^ 2 / Q ^ 2 := by
    have := intervalIntegral.integral_mono_on zero_le_one hRc.intervalIntegrable
      (_root_.intervalIntegrable_const (μ := volume)) fun x hx => (hbound x hx).2
    simpa using this
  have hpos : 0 < ∫ x in (0 : ℝ)..1, R x := by
    refine intervalIntegral.integral_pos one_pos ((uIcc_of_le (zero_le_one' ℝ)) ▸ hRc)
      (fun x hx => (hbound x (Ioc_subset_Icc_self hx)).1) ⟨1 / 2, by norm_num, ?_⟩
    have hd := den_pos hm (x := 1 / 2) (by norm_num) Q
    exact div_pos (mul_pos (by norm_num) hm2) hd
  unfold screeningRate
  rw [hsum]
  constructor
  · have e : 6 * m ^ 2 / Q ^ 2 = 6 * (m ^ 2 / Q ^ 2) := by ring
    rw [e]
    linarith
  · linarith

/-- **At large momenta the rate is the full one**: `h → 1`. -/
theorem tendsto_screeningRate (hm : m ≠ 0) : Tendsto (screeningRate m) atTop (𝓝 1) := by
  have h : Tendsto (fun Q : ℝ => 1 - 6 * m ^ 2 / Q ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).const_sub (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with Q hQ
    exact (screeningRate_mem hm hQ.ne').1
  · filter_upwards [eventually_gt_atTop 0] with Q hQ
    exact (screeningRate_mem hm hQ.ne').2.le

/-! ### The charge -/

/-- The derivative of `e = √(4πα)` from the derivative of `1/α`. -/
private theorem hasDerivAt_sqrt_four_pi {f : ℝ → ℝ} {Q D : ℝ} (hf : HasDerivAt f D Q)
    (hpos : 0 < f Q) :
    HasDerivAt (fun Q => √(4 * π * (f Q)⁻¹))
      (-D * √(4 * π * (f Q)⁻¹) ^ 3 / (8 * π)) Q := by
  have hπ := Real.pi_pos
  have h0 : 0 < 4 * π * (f Q)⁻¹ := mul_pos (by positivity) (inv_pos.2 hpos)
  have h := ((hf.fun_inv hpos.ne').const_mul (4 * π)).sqrt h0.ne'
  refine h.congr_deriv ?_
  set e := √(4 * π * (f Q)⁻¹) with he
  have he0 : 0 < e := Real.sqrt_pos.2 h0
  have hsq : e ^ 2 = 4 * π * (f Q)⁻¹ := Real.sq_sqrt h0.le
  have hf' : f Q = 4 * π / e ^ 2 := by
    rw [hsq]
    field_simp
  rw [hf']
  field_simp
  ring

/-- **`Q de/dQ = b e³/(16π²)` with `b = (4/3) h`** for `e = √(4πα(Q))`. -/
theorem hasDerivAt_charge (hα : 0 < α) (hm : m ≠ 0) (hQ : Q ≠ 0)
    (h1 : α * vacuumShift m Q < 1) :
    HasDerivAt (fun Q => √(4 * π * runningCharge α m Q))
      (4 / 3 * screeningRate m Q * √(4 * π * runningCharge α m Q) ^ 3 / (16 * π ^ 2) / Q) Q := by
  have hpos : 0 < (runningCharge α m Q)⁻¹ := by
    rw [runningCharge_eq]
    exact inv_pos.2 (div_pos hα (sub_pos.2 h1))
  have h := hasDerivAt_sqrt_four_pi (hasDerivAt_inv_runningCharge hα.ne' hm hQ) hpos
  simp only [inv_inv] at h
  refine h.congr_deriv ?_
  have := Real.pi_pos.ne'
  field_simp
  ring

/-! ### Several fields -/

variable {κ : Type*} [Fintype κ] (N : κ → ℕ) (z mass : κ → ℝ)

/-- `Π̂` of several fields of the charges `z_f` (in units of the elementary charge) with `N_f`
colours and the masses `mass f`. -/
noncomputable def fieldsPolarization (α : ℝ) (N : κ → ℕ) (z mass : κ → ℝ) (q2 : ℝ) : ℝ :=
  ∑ f, N f * z f ^ 2 * renormalizedPolarization α (mass f) q2

/-- The running charge of several fields. -/
noncomputable def fieldsCharge (α : ℝ) (N : κ → ℕ) (z mass : κ → ℝ) (Q : ℝ) : ℝ :=
  α / (1 - fieldsPolarization α N z mass (-Q ^ 2))

/-- **The coefficient of the running coupling**: `Q de/dQ = b e³/(16π²)` with
`b = runningCoefficient 0 (∑ 2 N_f z_f² h_f) 0 = (4/3) ∑ N_f z_f² h_f`: each Dirac field counts
as two chiral fermions with the index `z_f²`. -/
theorem hasDerivAt_fieldsCharge (hα : 0 < α) (hm : ∀ f, mass f ≠ 0) (hQ : Q ≠ 0)
    (h1 : fieldsPolarization α N z mass (-Q ^ 2) < 1) :
    HasDerivAt (fun Q => √(4 * π * fieldsCharge α N z mass Q))
      (runningCoefficient 0 (∑ f, 2 * (N f * z f ^ 2 * screeningRate (mass f) Q)) 0
        * √(4 * π * fieldsCharge α N z mass Q) ^ 3 / (16 * π ^ 2) / Q) Q := by
  have e : (fun Q => (fieldsCharge α N z mass Q)⁻¹)
      = fun Q => α⁻¹ - ∑ f, N f * z f ^ 2 * vacuumShift (mass f) Q := by
    funext Q
    have e1 : fieldsPolarization α N z mass (-Q ^ 2)
        = α * ∑ f, N f * z f ^ 2 * vacuumShift (mass f) Q := by
      rw [fieldsPolarization, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by
        rw [renormalizedPolarization_neg_sq]
        ring
    rw [fieldsCharge, e1, inv_div, sub_div, mul_div_cancel_left₀ _ hα.ne', one_div]
  have hd : HasDerivAt (fun Q => (fieldsCharge α N z mass Q)⁻¹)
      (-∑ f, N f * z f ^ 2 * (2 / (3 * π) * screeningRate (mass f) Q / Q)) Q := by
    rw [e]
    exact (HasDerivAt.fun_sum fun f _ =>
      (hasDerivAt_vacuumShift (hm f) hQ).const_mul _).const_sub _
  have hpos : 0 < (fieldsCharge α N z mass Q)⁻¹ :=
    inv_pos.2 (div_pos hα (sub_pos.2 h1))
  have h := hasDerivAt_sqrt_four_pi hd hpos
  simp only [inv_inv, neg_neg] at h
  refine h.congr_deriv ?_
  have hsum : ∑ f, (N f : ℝ) * z f ^ 2 * (2 / (3 * π) * screeningRate (mass f) Q / Q)
      = 1 / (3 * π * Q) * ∑ f, 2 * (N f * z f ^ 2 * screeningRate (mass f) Q) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by
      field_simp
  rw [hsum, runningCoefficient]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-! ### The limit of a massless field -/

/-- The charge at `Q` follows from the charge `a₀ = α(Q₀)` at another momentum. -/
theorem runningCharge_eq_of_reference (hα : α ≠ 0) (m Q₀ Q : ℝ) :
    runningCharge α m Q
      = ((runningCharge α m Q₀)⁻¹ - (vacuumShift m Q - vacuumShift m Q₀))⁻¹ := by
  have h : ∀ Q, (runningCharge α m Q)⁻¹ = α⁻¹ - vacuumShift m Q := fun Q => by
    rw [inv_runningCharge hα, vacuumShift_eq]
  rw [← inv_inv (runningCharge α m Q), h, h]
  congr 1
  ring

/-- The difference of `Π̂/α` between two momenta tends to `(2/3π) log (Q/Q₀)` as `m → 0`. -/
theorem tendsto_vacuumShift_sub_mass_zero {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (hQ : 0 < Q) :
    Tendsto (fun m => vacuumShift m Q - vacuumShift m Q₀) (𝓝[>] 0)
      (𝓝 (2 / (3 * π) * Real.log (Q / Q₀))) := by
  have hR : ∀ P : ℝ, 0 < P → Tendsto (fun m => vacuumShift m P
      - 1 / (3 * π) * (Real.log (P ^ 2 / m ^ 2) - 5 / 3)) (𝓝[>] 0) (𝓝 0) := by
    intro P hP
    have h : Tendsto (fun m : ℝ => 2 * m ^ 2 / (π * P ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun m : ℝ => 2 * m ^ 2 / (π * P ^ 2) := by fun_prop
      have := hc.tendsto 0
      rw [zero_pow two_ne_zero, mul_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
      exact (vacuumShift_sub_log_mem hm.ne' hP.ne').1
    · filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
      exact (vacuumShift_sub_log_mem hm.ne' hP.ne').2
  have h := ((hR Q hQ).sub (hR Q₀ hQ₀)).add_const (2 / (3 * π) * Real.log (Q / Q₀))
  rw [sub_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
  rw [Real.log_div (pow_ne_zero 2 hQ.ne') hm2, Real.log_div (pow_ne_zero 2 hQ₀.ne') hm2,
    Real.log_div hQ.ne' hQ₀.ne', Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- **Massless limit**: at a fixed charge `a₀` at `Q₀` the running charge tends, as `m → 0`, to
the solution of the one-loop equation with `b = 4/3` and the scale
`Λ = scaleLambda (4/3) Q₀ a₀`, below that scale. -/
theorem tendsto_runningCharge_of_mass_zero {Q₀ a₀ : ℝ} (hQ₀ : 0 < Q₀) (ha : 0 < a₀)
    (hQ : 0 < Q) (hQΛ : Q < scaleLambda (4 / 3) Q₀ a₀) :
    Tendsto (fun m => (a₀⁻¹ - (vacuumShift m Q - vacuumShift m Q₀))⁻¹) (𝓝[>] 0)
      (𝓝 (Unification.alpha (runningSolution (4 / 3) (scaleLambda (4 / 3) Q₀ a₀) Q))) := by
  set Λ := scaleLambda (4 / 3) Q₀ a₀ with hΛ
  have hπ := Real.pi_pos
  have hΛ0 : 0 < Λ := mul_pos hQ₀ (Real.exp_pos _)
  have hlog : Real.log (Q / Λ) < 0 :=
    Real.log_neg (div_pos hQ hΛ0) ((div_lt_one hΛ0).2 hQΛ)
  have hL : 0 < -(4 / 3) * Real.log (Q / Λ) := mul_pos_of_neg_of_neg (by norm_num) hlog
  have e : (Unification.alpha (runningSolution (4 / 3) Λ Q))⁻¹
      = a₀⁻¹ - 2 / (3 * π) * Real.log (Q / Q₀) := by
    have hΛl : Real.log Λ = Real.log Q₀ + 2 * π / (4 / 3 * a₀) := by
      rw [hΛ, scaleLambda, Real.log_mul hQ₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [inv_alpha_runningSolution hL, Real.log_div hQ.ne' hΛ0.ne', Real.log_div hQ.ne' hQ₀.ne',
      hΛl]
    field_simp
    ring
  have hne : a₀⁻¹ - 2 / (3 * π) * Real.log (Q / Q₀) ≠ 0 := by
    rw [← e, inv_alpha_runningSolution hL]
    have : 0 < -(4 / 3 / (2 * π)) * Real.log (Q / Λ) :=
      mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) hlog
    exact this.ne'
  have h := ((tendsto_vacuumShift_sub_mass_zero hQ₀ hQ).const_sub a₀⁻¹).inv₀ hne
  rwa [← e, inv_inv] at h

/-- **Massless limit of the running charge**: if the coupling `α m` at long distances is chosen
such that the charge at `Q₀` is `a₀` for every mass, the running charge at `Q` tends to the
solution of the one-loop equation with `b = 4/3`. -/
theorem tendsto_runningCharge_fixed_reference {Q₀ a₀ : ℝ} (hQ₀ : 0 < Q₀) (ha : 0 < a₀)
    (hQ : 0 < Q) (hQΛ : Q < scaleLambda (4 / 3) Q₀ a₀) {α : ℝ → ℝ}
    (h : ∀ᶠ m in 𝓝[>] 0, runningCharge (α m) m Q₀ = a₀) :
    Tendsto (fun m => runningCharge (α m) m Q) (𝓝[>] 0)
      (𝓝 (Unification.alpha (runningSolution (4 / 3) (scaleLambda (4 / 3) Q₀ a₀) Q))) := by
  refine (tendsto_runningCharge_of_mass_zero hQ₀ ha hQ hQΛ).congr' ?_
  filter_upwards [h] with m hm
  have hα : α m ≠ 0 := fun h0 => ha.ne' (by rw [← hm, h0, runningCharge, zero_div])
  rw [runningCharge_eq_of_reference hα m Q₀ Q, hm]

/-- The limit solves the one-loop equation with `b = 4/3`. -/
theorem isOneLoopRunning_massless {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (a₀ : ℝ) :
    IsOneLoopRunning (4 / 3) (runningSolution (4 / 3) (scaleLambda (4 / 3) Q₀ a₀))
      {μ | 0 < μ ∧ 0 < -(4 / 3) * Real.log (μ / scaleLambda (4 / 3) Q₀ a₀)} :=
  isOneLoopRunning_runningSolution _ (mul_pos hQ₀ (Real.exp_pos _))

end PhysicsMath.ParticlePhysics.VacuumPolarization
