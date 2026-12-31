module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Electromagnetism.ParticleBeams.RelativisticMotion

/-!
# The motion of an electron in an undulator (Motz)

An electron (charge `q = -e`) flies through the field `B = B₀ cos(k z) ŷ`. Its energy is constant,
`γ v_x = K sin(kz)` with the strength `K = -qB₀/(mk)`, and it needs for every period `λ = 2π/k`
of the magnet the same time `T`. The waves that it sends from successive periods are retarded by
`T - λ n_z` in the direction `n`; `UndulatorSpectrum.lean` adds them up.

## Physical assumptions
- Inputs that describe the system: the field of the magnet on the path (it solves Maxwell's
  equations only approximately) and no radiation reaction.

Units with `c = 1`.

## Main definitions
- `undulatorField`, `undulatorStrength`, `undulatorPeriodTime`, `IsUndulatorPassage`

## Main results
- `exists_isUndulatorPassage`
- `IsUndulatorPassage.velocity_x`, `velocity_z`, `periodic`, `periodic_x`
- `IsUndulatorPassage.retardation`

## References
- H. Motz, *Applications of the radiation from fast electron beams*, J. Appl. Phys. **22**, 527
  (1951), doi 10.1063/1.1700002
-/

@[expose] public section

open Matrix Real Filter MeasureTheory Set PhysicsMath.Electromagnetism.Electrostatics
  PhysicsMath.Electromagnetism.ChargesInFields
open scoped Topology

namespace PhysicsMath.Electromagnetism.ParticleBeams

/-- The field `B₀ cos(kz)` across the path. -/
noncomputable def undulatorField (B₀ k : ℝ) (_ : ℝ) (y : Space) : Space :=
  ![0, B₀ * cos (k * y 2), 0]

/-- The **strength** `K = -qB₀/(mk)`, positive for electrons in a positive field. -/
noncomputable def undulatorStrength (q m B₀ k : ℝ) : ℝ := -(q * B₀) / (m * k)

/-- The square of the velocity along the axis at the place `z`. -/
noncomputable def axialSpeedSq (γ K k z : ℝ) : ℝ := 1 - (1 + K ^ 2 * sin (k * z) ^ 2) / γ ^ 2

/-- The time for one period of the magnet, `∫₀^λ dz / v_z`. -/
noncomputable def undulatorPeriodTime (γ K k : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..2 * π / k, (√(axialSpeedSq γ K k z))⁻¹

variable {q m B₀ k γ K : ℝ} {x v : ℝ → Space}

theorem axialSpeedSq_pos (hK : 1 + K ^ 2 < γ ^ 2) (z : ℝ) : 0 < axialSpeedSq γ K k z := by
  have h0 : 0 < γ ^ 2 := by linarith [sq_nonneg K]
  rw [axialSpeedSq, sub_pos, div_lt_one h0]
  have := mul_le_of_le_one_right (sq_nonneg K) (sin_sq_le_one (k * z))
  linarith

theorem continuous_inv_axialSpeed (hK : 1 + K ^ 2 < γ ^ 2) :
    Continuous fun z => (√(axialSpeedSq γ K k z))⁻¹ := by
  have h : Continuous (axialSpeedSq γ K k) := by
    unfold axialSpeedSq
    fun_prop
  exact h.sqrt.inv₀ fun z => (sqrt_pos.2 (axialSpeedSq_pos hK z)).ne'

/-- The data of an electron that enters the magnet at `z = 0` along the axis, with the energy
`γ m`, strong enough to pass. -/
structure IsUndulatorPassage (q m B₀ k γ : ℝ) (x v : ℝ → Space) : Prop where
  /-- The equation of motion. -/
  motion : IsRelativisticChargeMotion q m 0 (undulatorField B₀ k) x v
  mass_pos : 0 < m
  wave_pos : 0 < k
  /-- `γ` is the Lorentz factor. -/
  gamma_eq : γ = (√(1 - v 0 ⬝ᵥ v 0))⁻¹
  /-- The electron is never turned back. -/
  passes : 1 + undulatorStrength q m B₀ k ^ 2 < γ ^ 2
  start : x 0 2 = 0
  start_vx : v 0 0 = 0
  start_vy : v 0 1 = 0
  forward : 0 < v 0 2

/-- The motion along the axis: `z' = v_z(z)`, the inverse of the time of flight. -/
private theorem exists_axial_motion (hK : 1 + K ^ 2 < γ ^ 2) :
    ∃ Z : ℝ → ℝ, Z 0 = 0 ∧ ∀ t, HasDerivAt Z (√(axialSpeedSq γ K k (Z t))) t := by
  set f := fun z => (√(axialSpeedSq γ K k z))⁻¹ with hf
  have hc : Continuous f := continuous_inv_axialSpeed hK
  have hf1 : ∀ z, 1 ≤ f z := fun z => by
    refine (one_le_inv₀ (sqrt_pos.2 (axialSpeedSq_pos hK z))).2 (sqrt_le_one.2 ?_)
    exact sub_le_self _ (by positivity)
  set F := fun z => ∫ y in (0 : ℝ)..z, f y with hF
  have hd : ∀ z, HasDerivAt F (f z) z := fun z => (hc.integral_hasStrictDerivAt 0 z).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun z => (hd z).continuousAt
  have hmono : StrictMono F :=
    strictMono_of_hasDerivAt_pos hd fun z => one_pos.trans_le (hf1 z)
  have hge : Monotone fun z => F z - z :=
    monotone_of_hasDerivAt_nonneg (fun z => (hd z).sub (hasDerivAt_id' z))
      fun z => sub_nonneg.2 (hf1 z)
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hsurj : Function.Surjective F := by
    intro t
    refine mem_range_of_exists_le_of_exists_ge hFc ⟨min t 0, ?_⟩ ⟨max t 0, ?_⟩
    · have := hge (min_le_right t 0)
      simp only [hF0, sub_zero] at this
      exact (sub_nonpos.1 this).trans (min_le_left _ _)
    · have := hge (le_max_right t 0)
      simp only [hF0, sub_zero] at this
      exact (le_max_left _ _).trans (sub_nonneg.1 this)
  set e := hmono.orderIsoOfSurjective F hsurj with he
  have hFe : ∀ t, F (e.symm t) = t := fun t => e.apply_symm_apply t
  refine ⟨e.symm, hmono.injective ((hFe 0).trans hF0.symm), fun t => ?_⟩
  refine (HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hd (e.symm t))
    (one_pos.trans_le (hf1 _)).ne' (Eventually.of_forall hFe)).congr_deriv ?_
  exact inv_inv _

private theorem hasDerivAt_axialSpeed (hK : 1 + K ^ 2 < γ ^ 2) {Z : ℝ → ℝ} {t : ℝ}
    (hZ : HasDerivAt Z (√(axialSpeedSq γ K k (Z t))) t) :
    HasDerivAt (fun s => √(axialSpeedSq γ K k (Z s)))
      (-(K ^ 2 * sin (k * Z t) * cos (k * Z t) * k) / γ ^ 2) t := by
  have h1 := ((hZ.const_mul k).sin).pow 2
  have hs : HasDerivAt (fun s => axialSpeedSq γ K k (Z s))
      (-(K ^ 2 * (2 * sin (k * Z t)
        * (cos (k * Z t) * (k * √(axialSpeedSq γ K k (Z t)))))) / γ ^ 2) t := by
    refine ((((h1.const_mul (K ^ 2)).const_add 1).div_const (γ ^ 2)).const_sub 1).congr_deriv ?_
    push_cast
    ring
  have hw0 : √(axialSpeedSq γ K k (Z t)) ≠ 0 := (sqrt_pos.2 (axialSpeedSq_pos hK _)).ne'
  refine (hs.sqrt (axialSpeedSq_pos hK _).ne').congr_deriv ?_
  field_simp

/-- **Such passages exist** for every energy above the threshold. -/
theorem exists_isUndulatorPassage (q B₀ : ℝ) (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (hK : 1 + undulatorStrength q m B₀ k ^ 2 < γ ^ 2) :
    ∃ x v : ℝ → Space, IsUndulatorPassage q m B₀ k γ x v := by
  set K := undulatorStrength q m B₀ k with hKd
  obtain ⟨Z, hZ0, hZ⟩ := exists_axial_motion (k := k) hK
  set w := fun z => √(axialSpeedSq γ K k z) with hw
  have hwc : Continuous w := by
    simp only [hw, axialSpeedSq]
    fun_prop
  set u := fun z : ℝ => K * sin (k * z) / γ with hu
  have huc : Continuous fun t => u (Z t) := (by fun_prop : Continuous u).comp
    (continuous_iff_continuousAt.2 fun t => (hZ t).continuousAt)
  set x : ℝ → Space := fun t => ![∫ s in (0 : ℝ)..t, u (Z s), 0, Z t] with hx
  set v : ℝ → Space := fun t => ![u (Z t), 0, w (Z t)] with hv
  have hsq : ∀ t, v t ⬝ᵥ v t = 1 - (γ ^ 2)⁻¹ := fun t => by
    have h := sq_sqrt (axialSpeedSq_pos (k := k) hK (Z t)).le
    simp only [hv, dotProduct, Fin.sum_univ_three, cons_val, hw, hu]
    rw [← sq, ← sq, ← sq, h, axialSpeedSq]
    ring
  have hγ1 : 0 < (γ ^ 2)⁻¹ := by positivity
  have hmk : q * B₀ = -(K * (m * k)) := by
    rw [hKd, undulatorStrength, div_mul_cancel₀ _ (mul_ne_zero hm.ne' hk.ne'), neg_neg]
  have hpos : ∀ t, HasDerivAt x (v t) t := fun t => by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact (huc.integral_hasStrictDerivAt 0 t).hasDerivAt
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hZ t
  have hmot : IsChargeMotion q (m * (√(1 - √(1 - (γ ^ 2)⁻¹) ^ 2))⁻¹) 0
      (undulatorField B₀ k) x v := by
    have h1 : 1 - (γ ^ 2)⁻¹ = v 0 ⬝ᵥ v 0 := (hsq 0).symm
    have h0 : 0 ≤ 1 - (γ ^ 2)⁻¹ := by
      rw [h1]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hM : (√(1 - √(1 - (γ ^ 2)⁻¹) ^ 2))⁻¹ = γ := by
      rw [sq_sqrt h0, sub_sub_cancel, sqrt_inv, inv_inv, sqrt_sq hγ.le]
    rw [hM]
    refine ⟨hpos, fun t => hasDerivAt_pi.2 fun i => ?_⟩
    have hdu : HasDerivAt (fun s => u (Z s)) (K * (cos (k * Z t) * (k * w (Z t))) / γ) t :=
      ((((hZ t).const_mul k).sin).const_mul K).div_const γ
    fin_cases i <;>
      simp only [hv, hx, undulatorField, Pi.smul_apply, Pi.zero_apply, zero_add, smul_eq_mul,
        cross_apply, cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero,
        sub_zero, sub_self]
    · refine (hdu.const_mul (m * γ)).congr_deriv ?_
      field_simp
      linear_combination (w (Z t) * cos (k * Z t)) * hmk
    · exact hasDerivAt_const t _
    · have hdw := hasDerivAt_axialSpeed (k := k) hK (hZ t)
      refine (hdw.const_mul (m * γ)).congr_deriv ?_
      simp only [hu]
      field_simp
      linear_combination (-(K * sin (k * Z t) * cos (k * Z t))) * hmk
  have hV : √(1 - (γ ^ 2)⁻¹) ^ 2 < 1 := by
    have h0 : 0 ≤ 1 - (γ ^ 2)⁻¹ := by
      rw [← hsq 0]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [sq_sqrt h0]
    linarith
  have h0 : 0 ≤ 1 - (γ ^ 2)⁻¹ := by
    rw [← hsq 0]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hrel := isRelativisticChargeMotion_of_isChargeMotion hmot hV
    fun t => (hsq t).trans (sq_sqrt h0).symm
  refine ⟨x, v, hrel, hm, hk, ?_, hK, ?_, ?_, ?_, ?_⟩
  · rw [hsq, sub_sub_cancel, sqrt_inv, inv_inv, sqrt_sq hγ.le]
  · simp [hx, hZ0]
  · simp [hv, hu, hZ0]
  · simp [hv]
  · simp only [hv, hZ0, cons_val, hw]
    exact sqrt_pos.2 (axialSpeedSq_pos hK _)

namespace IsUndulatorPassage

variable (h : IsUndulatorPassage q m B₀ k γ x v)

include h

theorem gamma_pos : 0 < γ := by
  rw [h.gamma_eq]
  exact inv_pos.2 (sqrt_pos.2 (sub_pos.2 (h.motion.subluminal 0)))

private theorem velocity_components (t : ℝ) :
    HasDerivAt (fun s => v s 0) (q / (m * γ) * -(v t 2 * (B₀ * cos (k * x t 2)))) t ∧
      HasDerivAt (fun s => v s 1) 0 t := by
  have hc := h.motion.isChargeMotion h.mass_pos.ne'
  rw [← h.gamma_eq] at hc
  have hv := hasDerivAt_pi.1
    (hc.hasDerivAt_velocity (mul_ne_zero h.mass_pos.ne' h.gamma_pos.ne') t)
  constructor
  · refine (hv 0).congr_deriv ?_
    simp [undulatorField, cross_apply]
  · refine (hv 1).congr_deriv ?_
    simp [undulatorField, cross_apply]

theorem velocity_y (t : ℝ) : v t 1 = 0 := by
  have e := is_const_of_deriv_eq_zero
    (fun s => (h.velocity_components s).2.differentiableAt)
    (fun s => (h.velocity_components s).2.deriv) t 0
  rw [e, h.start_vy]

/-- **The transverse velocity**: `γ v_x = K sin(kz)`. -/
theorem velocity_x (t : ℝ) :
    γ * v t 0 = undulatorStrength q m B₀ k * sin (k * x t 2) := by
  have hm := h.mass_pos.ne'
  have hk := h.wave_pos.ne'
  have hγ := h.gamma_pos.ne'
  have hd : ∀ s, HasDerivAt
      (fun s => γ * v s 0 - undulatorStrength q m B₀ k * sin (k * x s 2)) 0 s := fun s => by
    have hz := hasDerivAt_pi.1 (h.motion.position s) 2
    refine (((h.velocity_components s).1.const_mul γ).sub
      (((hz.const_mul k).sin).const_mul _)).congr_deriv ?_
    rw [undulatorStrength]
    field_simp
    ring
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [h.start_vx, h.start] at e
  simpa [sub_eq_zero] using e

/-- The velocity along the axis is `√(1 - (1 + K² sin² kz)/γ²)`: it never changes sign. -/
theorem velocity_z (t : ℝ) :
    v t 2 = √(axialSpeedSq γ (undulatorStrength q m B₀ k) k (x t 2)) := by
  have hγ := h.gamma_pos.ne'
  have hsq : ∀ s, v s 2 ^ 2
      = axialSpeedSq γ (undulatorStrength q m B₀ k) k (x s 2) := fun s => by
    have hsp := h.motion.speed_const h.mass_pos.ne' s
    have hV : 1 - v 0 ⬝ᵥ v 0 = (γ ^ 2)⁻¹ := by
      rw [h.gamma_eq, inv_pow, inv_inv, sq_sqrt (sub_pos.2 (h.motion.subluminal 0)).le]
    have hx : v s 0 = undulatorStrength q m B₀ k * sin (k * x s 2) / γ := by
      rw [← h.velocity_x, mul_div_cancel_left₀ _ hγ]
    have hd : v s ⬝ᵥ v s = v s 0 ^ 2 + v s 1 ^ 2 + v s 2 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, sq]
    rw [hd, h.velocity_y, hx, div_pow, mul_pow] at hsp
    rw [axialSpeedSq, add_div, one_div]
    linear_combination hsp - hV
  have hne : ∀ s, v s 2 ≠ 0 := fun s h0 => by
    have := axialSpeedSq_pos (k := k) h.passes (x s 2)
    rw [← hsq s, h0] at this
    simp at this
  have hcont : Continuous fun s => v s 2 := by
    have hc := h.motion.isChargeMotion h.mass_pos.ne'
    rw [← h.gamma_eq] at hc
    exact continuous_iff_continuousAt.2 fun s => (hasDerivAt_pi.1
      (hc.hasDerivAt_velocity (mul_ne_zero h.mass_pos.ne' hγ) s) 2).continuousAt
  have hpos : 0 < v t 2 := by
    by_contra hle
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨t, not_lt.1 hle⟩
      ⟨0, h.forward.le⟩
    exact hne s hs
  rw [← hsq, sqrt_sq hpos.le]

/-- **The time of flight**: `t = ∫₀^{z(t)} dz / v_z`. -/
theorem integral_eq_time (t : ℝ) :
    ∫ z in (0 : ℝ)..x t 2, (√(axialSpeedSq γ (undulatorStrength q m B₀ k) k z))⁻¹ = t := by
  set f := fun z => (√(axialSpeedSq γ (undulatorStrength q m B₀ k) k z))⁻¹ with hf
  have hc : Continuous f := continuous_inv_axialSpeed h.passes
  have hd : ∀ s, HasDerivAt (fun s => (∫ z in (0 : ℝ)..x s 2, f z) - s) 0 s := fun s => by
    have hz := hasDerivAt_pi.1 (h.motion.position s) 2
    refine (((hc.integral_hasStrictDerivAt 0 (x s 2)).hasDerivAt.comp s hz).sub
      (hasDerivAt_id' s)).congr_deriv ?_
    rw [h.velocity_z, hf]
    exact sub_eq_zero.2 (inv_mul_cancel₀ (sqrt_pos.2 (axialSpeedSq_pos h.passes _)).ne')
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [h.start, intervalIntegral.integral_same, sub_zero] at e
  exact sub_eq_zero.1 e

/-- **The motion repeats**: after the time `T` the electron is one period further, with the same
velocity across. -/
theorem periodic (t : ℝ) :
    x (t + undulatorPeriodTime γ (undulatorStrength q m B₀ k) k) 2 = x t 2 + 2 * π / k ∧
      v (t + undulatorPeriodTime γ (undulatorStrength q m B₀ k) k) 0 = v t 0 := by
  set K := undulatorStrength q m B₀ k with hK
  set T := undulatorPeriodTime γ K k with hT
  set f := fun z => (√(axialSpeedSq γ K k z))⁻¹ with hf
  have hk := h.wave_pos.ne'
  have hc : Continuous f := continuous_inv_axialSpeed h.passes
  have hp : Function.Periodic f (2 * π / k) := fun z => by
    have e : k * (z + 2 * π / k) = k * z + 2 * π := by
      field_simp
    simp only [hf, axialSpeedSq, e, sin_add_two_pi]
  have hmono : StrictMono fun z => ∫ y in (0 : ℝ)..z, f y :=
    strictMono_of_hasDerivAt_pos (fun z => (hc.integral_hasStrictDerivAt 0 z).hasDerivAt)
      fun z => inv_pos.2 (sqrt_pos.2 (axialSpeedSq_pos h.passes z))
  have hz : x (t + T) 2 = x t 2 + 2 * π / k := by
    refine hmono.injective ?_
    have h1 := h.integral_eq_time (t + T)
    have h2 := h.integral_eq_time t
    have h3 := hp.intervalIntegral_add_eq_add 0 (x t 2) fun a b => hc.intervalIntegrable a b
    rw [zero_add] at h3
    rw [h1, h3, h2, hT, undulatorPeriodTime]
  refine ⟨hz, mul_left_cancel₀ h.gamma_pos.ne' ?_⟩
  have e : k * (x t 2 + 2 * π / k) = k * x t 2 + 2 * π := by
    field_simp
  rw [h.velocity_x, h.velocity_x, hz, e, sin_add_two_pi]

/-- The electron returns to the same distance from the axis after each period. -/
theorem periodic_x (t : ℝ) :
    x (t + undulatorPeriodTime γ (undulatorStrength q m B₀ k) k) 0 = x t 0 := by
  set K := undulatorStrength q m B₀ k with hK
  set T := undulatorPeriodTime γ K k with hT
  have hk := h.wave_pos.ne'
  have hγ := h.gamma_pos.ne'
  have hd : ∀ s, HasDerivAt (fun s => x (s + T) 0 - x s 0) 0 s := fun s => by
    have h1 := (hasDerivAt_pi.1 (h.motion.position (s + T)) 0).comp_add_const s T
    refine (h1.sub (hasDerivAt_pi.1 (h.motion.position s) 0)).congr_deriv ?_
    rw [(h.periodic s).2, sub_self]
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [zero_add] at e
  refine sub_eq_zero.1 (e.trans (sub_eq_zero.2 ?_))
  -- the displacement in one period, as an integral over `z`
  have hF : ∀ s, HasDerivAt (fun s => x s 0
      - ∫ z in (0 : ℝ)..x s 2, K * sin (k * z) / γ * (√(axialSpeedSq γ K k z))⁻¹) 0 s := by
    intro s
    have hc : Continuous fun z => K * sin (k * z) / γ * (√(axialSpeedSq γ K k z))⁻¹ :=
      (by fun_prop : Continuous fun z => K * sin (k * z) / γ).mul
        (continuous_inv_axialSpeed h.passes)
    have hz := hasDerivAt_pi.1 (h.motion.position s) 2
    refine ((hasDerivAt_pi.1 (h.motion.position s) 0).sub
      ((hc.integral_hasStrictDerivAt 0 (x s 2)).hasDerivAt.comp s hz)).congr_deriv ?_
    rw [h.velocity_z, ← h.velocity_x, mul_div_cancel_left₀ _ hγ, inv_mul_cancel_right₀
      (sqrt_pos.2 (axialSpeedSq_pos h.passes _)).ne', sub_self]
  have e' := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
    (fun s => (hF s).deriv) T 0
  have hz : x T 2 = 2 * π / k := by
    have := (h.periodic 0).1
    rwa [zero_add, h.start, zero_add] at this
  have hzero : ∫ z in (0 : ℝ)..2 * π / k,
      K * sin (k * z) / γ * (√(axialSpeedSq γ K k z))⁻¹ = 0 := by
    set g := fun z => K * sin (k * z) / γ * (√(axialSpeedSq γ K k z))⁻¹ with hg
    have hodd : ∀ z, g (2 * π / k - z) = -g z := fun z => by
      have e : k * (2 * π / k - z) = 2 * π - k * z := by
        field_simp
      simp only [hg, axialSpeedSq, e, sin_two_pi_sub]
      rw [neg_sq]
      ring
    have h1 := intervalIntegral.integral_comp_sub_left g (a := 0) (b := 2 * π / k) (2 * π / k)
    simp only [sub_self, sub_zero, hodd, intervalIntegral.integral_neg] at h1
    linarith
  rw [hz, h.start, hzero, intervalIntegral.integral_same, sub_zero, sub_zero] at e'
  exact e'

/-- The electron stays in its plane. -/
theorem position_y (t s : ℝ) : x t 1 = x s 1 := by
  have hd : ∀ s, HasDerivAt (fun s => x s 1) 0 s := fun s => by
    have h1 := hasDerivAt_pi.1 (h.motion.position s) 1
    rwa [h.velocity_y] at h1
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t s

/-- **Retardation**: the wave that leaves the next period in the direction `n` arrives later by
`T - λ n_z`, for every `n`, since the electron returns to the same place across the axis. -/
theorem retardation (n : Space) (t : ℝ) :
    (t + undulatorPeriodTime γ (undulatorStrength q m B₀ k) k
        - n ⬝ᵥ x (t + undulatorPeriodTime γ (undulatorStrength q m B₀ k) k))
      - (t - n ⬝ᵥ x t)
      = undulatorPeriodTime γ (undulatorStrength q m B₀ k) k - 2 * π / k * n 2 := by
  simp only [dotProduct, Fin.sum_univ_three, h.periodic_x, (h.periodic t).1,
    h.position_y (t + undulatorPeriodTime γ (undulatorStrength q m B₀ k) k) t]
  ring

end IsUndulatorPassage

end PhysicsMath.Electromagnetism.ParticleBeams
