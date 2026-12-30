module

public import PhysicsMath.Relativity.BlackHoles.Rotating.Ergosphere

/-!
# The dragging of frames

A particle or signal that keeps `r` and `u` has the angular velocity `Ω = dφ/dv`, which is also
`dφ/dt` in the coordinates of Boyer and Lindquist. It is causal exactly if `Ω` lies between
`Ω_- ` and `Ω_+`, the roots of `g_φφ Ω² + 2 g_vφ Ω + g_vv = 0`. In the ergosphere both have the
sign of `a`: nothing can stand still against the rotation. At the horizon both tend to `Ω_H`. A
particle without angular momentum has `Ω = 2 M a r/A` with `A = (r² + a²)² - Δ a² (1 - u²)`, so
`Ω ≈ 2 J/r³` far away, with `J = M a` (Lense and Thirring).

## Physical assumptions
- Signals move on causal curves: matter and light do not move faster than light.

## Inputs
The metric and the time orientation of `Horizons.lean`.

## Main definitions
- `kerrA`, `kerrOmegaMinus`, `kerrOmegaPlus`

## Main results
- `causal_at_fixed_radius_iff`
- `kerrOmegaMinus_mul_kerrOmegaPlus_pos`, `mul_kerrOmegaMinus_pos`
- `tendsto_kerrOmegaPlus_horizon`, `tendsto_kerrOmegaMinus_horizon`
- `angularVelocity_of_zero_angularMomentum`, `tendsto_lenseThirring`

## References
- J. M. Bardeen, W. H. Press, S. A. Teukolsky, *Rotating Black Holes: Locally Nonrotating Frames,
  Energy Extraction, and Scalar Synchrotron Radiation*, Astrophys. J. 178, 347 (1972),
  doi 10.1086/151796
-/

@[expose] public section

open scoped Matrix Topology
open Filter

namespace PhysicsMath.Relativity.BlackHoles

/-- `A = (r² + a²)² - Δ a² (1 - u²)`, so that `g_φφ = -(1 - u²) A/Σ`. -/
def kerrA (M a r u : ℝ) : ℝ := (r ^ 2 + a ^ 2) ^ 2 - kerrDelta M a r * a ^ 2 * (1 - u ^ 2)

/-- The smallest angular velocity `Ω_- = (2 M a r - Σ √Δ/√(1 - u²))/A` of a causal curve at fixed
`r` and `u`, in units of `1/length`. -/
noncomputable def kerrOmegaMinus (M a r u : ℝ) : ℝ :=
  (2 * M * a * r - kerrSigma a r u * √(kerrDelta M a r) / √(1 - u ^ 2)) / kerrA M a r u

/-- The largest angular velocity `Ω_+ = (2 M a r + Σ √Δ/√(1 - u²))/A` of a causal curve at fixed
`r` and `u`, in units of `1/length`. -/
noncomputable def kerrOmegaPlus (M a r u : ℝ) : ℝ :=
  (2 * M * a * r + kerrSigma a r u * √(kerrDelta M a r) / √(1 - u ^ 2)) / kerrA M a r u

variable {M a r u rh : ℝ}

/-- `A = (r² + a²) Σ + 2 M r a² (1 - u²)` is positive for `M r ≥ 0`. -/
theorem kerrA_pos (hM : 0 ≤ M * r) (hS : 0 < kerrSigma a r u) (hu : u ^ 2 < 1) :
    0 < kerrA M a r u := by
  have e : kerrA M a r u
      = (r ^ 2 + a ^ 2) * kerrSigma a r u + 2 * (M * r) * (a ^ 2 * (1 - u ^ 2)) := by
    unfold kerrA kerrSigma kerrDelta
    ring
  have h1 : 0 < r ^ 2 + a ^ 2 := by
    refine hS.trans_le ?_
    have : a ^ 2 * u ^ 2 ≤ a ^ 2 := mul_le_of_le_one_right (sq_nonneg a) hu.le
    unfold kerrSigma
    linarith
  have h2 : 0 ≤ a ^ 2 * (1 - u ^ 2) := mul_nonneg (sq_nonneg a) (sub_nonneg.2 hu.le)
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos h1 hS) (mul_nonneg (mul_nonneg two_pos.le hM) h2)

private theorem sq_root_term (hD : 0 ≤ kerrDelta M a r) (hu : u ^ 2 < 1) :
    (kerrSigma a r u * √(kerrDelta M a r) / √(1 - u ^ 2)) ^ 2
      = kerrSigma a r u ^ 2 * kerrDelta M a r / (1 - u ^ 2) := by
  rw [div_pow, mul_pow, Real.sq_sqrt hD, Real.sq_sqrt (sub_nonneg.2 hu.le)]

/-- The product `Ω_- Ω_+ = g_vv/g_φφ`. -/
theorem kerrOmegaMinus_mul_kerrOmegaPlus (hD : 0 ≤ kerrDelta M a r) (hu : u ^ 2 < 1)
    (hA : kerrA M a r u ≠ 0) :
    kerrOmegaMinus M a r u * kerrOmegaPlus M a r u
      = -(kerrSigma a r u - 2 * M * r) / ((1 - u ^ 2) * kerrA M a r u) := by
  have hs : 1 - u ^ 2 ≠ 0 := (sub_pos.2 hu).ne'
  have key : (2 * M * a * r) ^ 2 - kerrSigma a r u ^ 2 * kerrDelta M a r / (1 - u ^ 2)
      = -(kerrSigma a r u - 2 * M * r) * kerrA M a r u / (1 - u ^ 2) := by
    field_simp
    unfold kerrA kerrSigma kerrDelta
    ring
  have h : kerrOmegaMinus M a r u * kerrOmegaPlus M a r u
      = ((2 * M * a * r) ^ 2 - kerrSigma a r u ^ 2 * kerrDelta M a r / (1 - u ^ 2))
        / kerrA M a r u ^ 2 := by
    rw [← sq_root_term hD hu, kerrOmegaMinus, kerrOmegaPlus]
    ring
  rw [h, key]
  field_simp

/-- **A causal curve with fixed `r` and `u`** has `Ω = w^φ/w^v` between `Ω_-` and `Ω_+`. -/
theorem causal_at_fixed_radius_iff (hD : 0 ≤ kerrDelta M a r) (hS : kerrSigma a r u ≠ 0)
    (hu : u ^ 2 < 1) (hA : 0 < kerrA M a r u) (hSp : 0 < kerrSigma a r u) {w : Fin 4 → ℝ}
    (h0 : w 0 ≠ 0) (h1 : w 1 = 0) (h2 : w 2 = 0) :
    0 ≤ w ⬝ᵥ (kerrMatrix M a r u *ᵥ w)
      ↔ kerrOmegaMinus M a r u ≤ w 3 / w 0 ∧ w 3 / w 0 ≤ kerrOmegaPlus M a r u := by
  have hs : 0 < 1 - u ^ 2 := sub_pos.2 hu
  set Ω := w 3 / w 0 with hΩ
  have h3 : w 3 = Ω * w 0 := by
    rw [hΩ]
    field_simp
  have hq : w ⬝ᵥ (kerrMatrix M a r u *ᵥ w)
      = w 0 ^ 2 * ((1 - u ^ 2) * kerrA M a r u / kerrSigma a r u)
        * ((Ω - kerrOmegaMinus M a r u) * (kerrOmegaPlus M a r u - Ω)) := by
    have e : (Ω - kerrOmegaMinus M a r u) * (kerrOmegaPlus M a r u - Ω)
        = -Ω ^ 2 + Ω * (4 * M * a * r / kerrA M a r u)
          - kerrOmegaMinus M a r u * kerrOmegaPlus M a r u := by
      have : kerrOmegaMinus M a r u + kerrOmegaPlus M a r u
          = 4 * M * a * r / kerrA M a r u := by
        rw [kerrOmegaMinus, kerrOmegaPlus]
        ring
      rw [← this]
      ring
    rw [e, kerrOmegaMinus_mul_kerrOmegaPlus hD hu hA.ne']
    simp [kerrMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_four, h1, h2, h3]
    have := hA.ne'
    field_simp
    unfold kerrA kerrSigma kerrDelta
    ring
  have hpos : 0 < w 0 ^ 2 * ((1 - u ^ 2) * kerrA M a r u / kerrSigma a r u) :=
    mul_pos (pow_two_pos_of_ne_zero h0) (div_pos (mul_pos hs hA) hSp)
  have hle : kerrOmegaMinus M a r u ≤ kerrOmegaPlus M a r u := by
    refine div_le_div_of_nonneg_right ?_ hA.le
    have : 0 ≤ kerrSigma a r u * √(kerrDelta M a r) / √(1 - u ^ 2) := by positivity
    linarith
  rw [hq, mul_nonneg_iff_of_pos_left hpos, mul_nonneg_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨sub_nonneg.1 h₁, sub_nonneg.1 h₂⟩
    · constructor <;> linarith
  · exact fun ⟨h₁, h₂⟩ => Or.inl ⟨sub_nonneg.2 h₁, sub_nonneg.2 h₂⟩

/-- **In the ergosphere `Ω_-` and `Ω_+` have the same sign**, where `Δ ≥ 0`. -/
theorem kerrOmegaMinus_mul_kerrOmegaPlus_pos (hD : 0 ≤ kerrDelta M a r)
    (hS : 0 < kerrSigma a r u) (hu : u ^ 2 < 1) (hA : 0 < kerrA M a r u)
    (he : kerrMatrix M a r u 0 0 < 0) :
    0 < kerrOmegaMinus M a r u * kerrOmegaPlus M a r u := by
  have h : kerrSigma a r u - 2 * M * r < 0 := by
    have e : kerrMatrix M a r u 0 0 = (kerrSigma a r u - 2 * M * r) / kerrSigma a r u := by
      simp [kerrMatrix, sub_div, hS.ne']
    rw [e, div_lt_iff₀ hS, zero_mul] at he
    exact he
  rw [kerrOmegaMinus_mul_kerrOmegaPlus hD hu hA.ne']
  exact div_pos (neg_pos.2 h) (mul_pos (sub_pos.2 hu) hA)

/-- In the ergosphere outside the horizon every causal curve with fixed `r`, `u` turns in the sense
of the rotation of the hole. -/
theorem mul_kerrOmegaMinus_pos (ha : a ≠ 0) (hD : 0 ≤ kerrDelta M a r)
    (hS : 0 < kerrSigma a r u) (hu : u ^ 2 < 1) (hM : 0 ≤ M * r)
    (he : kerrMatrix M a r u 0 0 < 0) : 0 < a * kerrOmegaMinus M a r u := by
  have hA := kerrA_pos hM hS hu
  have hprod := kerrOmegaMinus_mul_kerrOmegaPlus_pos hD hS hu hA he
  have hMr : 0 < M * r := by
    refine hM.lt_of_ne fun h => ?_
    have e : kerrMatrix M a r u 0 0 = 1 := by
      have : 2 * M * r = 0 := by rw [mul_assoc, ← h, mul_zero]
      simp [kerrMatrix, this]
    linarith
  have hsum : 0 < a * (kerrOmegaMinus M a r u + kerrOmegaPlus M a r u) := by
    have e : a * (kerrOmegaMinus M a r u + kerrOmegaPlus M a r u)
        = 4 * (M * r) * a ^ 2 / kerrA M a r u := by
      rw [kerrOmegaMinus, kerrOmegaPlus]
      ring
    rw [e]
    exact div_pos (mul_pos (mul_pos (by norm_num) hMr) (pow_two_pos_of_ne_zero ha)) hA
  rcases mul_pos_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    rcases lt_or_gt_of_ne ha with h | h
    all_goals nlinarith

private theorem kerrOmega_horizon (hD : kerrDelta M a rh = 0) (hr : rh ^ 2 + a ^ 2 ≠ 0) :
    2 * M * a * rh / kerrA M a rh u = kerrOmegaH a rh := by
  have hM : 2 * M * rh = rh ^ 2 + a ^ 2 := by
    unfold kerrDelta at hD
    linarith
  have e : 2 * M * a * rh = a * (rh ^ 2 + a ^ 2) := by
    rw [← hM]
    ring
  rw [kerrA, hD, zero_mul, zero_mul, sub_zero, e, kerrOmegaH]
  field_simp

private theorem tendsto_kerrOmega (hD : kerrDelta M a rh = 0) (hr : rh ^ 2 + a ^ 2 ≠ 0) (σ : ℝ) :
    Tendsto (fun r => (2 * M * a * r + σ * (kerrSigma a r u * √(kerrDelta M a r)
      / √(1 - u ^ 2))) / kerrA M a r u) (𝓝 rh) (𝓝 (kerrOmegaH a rh)) := by
  have hA : kerrA M a rh u ≠ 0 := by
    rw [kerrA, hD, zero_mul, zero_mul, sub_zero]
    exact pow_ne_zero 2 hr
  have hΔ : Continuous fun r => kerrDelta M a r := by
    unfold kerrDelta
    fun_prop
  have hSc : Continuous fun r => kerrSigma a r u := by
    unfold kerrSigma
    fun_prop
  have hAc : Continuous fun r => kerrA M a r u := by
    unfold kerrA
    fun_prop
  have h : ContinuousAt (fun r => (2 * M * a * r + σ * (kerrSigma a r u * √(kerrDelta M a r)
      / √(1 - u ^ 2))) / kerrA M a r u) rh :=
    ((continuous_const.mul continuous_id).add (continuous_const.mul
      ((hSc.mul hΔ.sqrt).div_const _))).continuousAt.div hAc.continuousAt hA
  have h0 := h.tendsto
  rwa [hD, Real.sqrt_zero, mul_zero, zero_div, mul_zero, add_zero,
    kerrOmega_horizon hD hr] at h0

/-- **At the horizon `Ω_+` tends to the angular velocity of the horizon.** -/
theorem tendsto_kerrOmegaPlus_horizon (hD : kerrDelta M a rh = 0) (hr : rh ^ 2 + a ^ 2 ≠ 0) :
    Tendsto (fun r => kerrOmegaPlus M a r u) (𝓝 rh) (𝓝 (kerrOmegaH a rh)) := by
  simpa only [kerrOmegaPlus, one_mul] using tendsto_kerrOmega (u := u) hD hr 1

/-- **At the horizon `Ω_-` tends to the angular velocity of the horizon.** -/
theorem tendsto_kerrOmegaMinus_horizon (hD : kerrDelta M a rh = 0) (hr : rh ^ 2 + a ^ 2 ≠ 0) :
    Tendsto (fun r => kerrOmegaMinus M a r u) (𝓝 rh) (𝓝 (kerrOmegaH a rh)) := by
  simpa only [kerrOmegaMinus, neg_one_mul, ← sub_eq_add_neg] using
    tendsto_kerrOmega (u := u) hD hr (-1)

/-- **A particle without angular momentum** `g_φμ w^μ = 0` at fixed `r` is dragged with
`Ω = w^φ/w^v = 2 M a r/A`. -/
theorem angularVelocity_of_zero_angularMomentum (hS : kerrSigma a r u ≠ 0) (hu : 1 - u ^ 2 ≠ 0)
    (hA : kerrA M a r u ≠ 0) {w : Fin 4 → ℝ} (h0 : w 0 ≠ 0) (h1 : w 1 = 0)
    (hL : (kerrMatrix M a r u *ᵥ w) 3 = 0) : w 3 / w 0 = 2 * M * a * r / kerrA M a r u := by
  have e : (kerrMatrix M a r u *ᵥ w) 3
      = (1 - u ^ 2) / kerrSigma a r u * (2 * M * a * r * w 0 - kerrA M a r u * w 3) := by
    simp [kerrMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h1, kerrA]
    ring
  rw [e, mul_eq_zero, or_iff_right (div_ne_zero hu hS), sub_eq_zero] at hL
  rw [div_eq_div_iff h0 hA, hL, mul_comm]

/-- **Lense and Thirring**: far away a particle without angular momentum turns with
`Ω ≈ 2 M a/r³ = 2 J/r³`. -/
theorem tendsto_lenseThirring (M a u : ℝ) :
    Tendsto (fun r => r ^ 3 * (2 * M * a * r / kerrA M a r u)) atTop (𝓝 (2 * M * a)) := by
  have hx : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h : Tendsto (fun x : ℝ => 2 * M * a
      / ((1 + a ^ 2 * x ^ 2) ^ 2 - (1 - 2 * M * x + a ^ 2 * x ^ 2) * a ^ 2 * (1 - u ^ 2) * x ^ 2))
      (𝓝 0) (𝓝 (2 * M * a)) := by
    have hc : ContinuousAt (fun x : ℝ => 2 * M * a
        / ((1 + a ^ 2 * x ^ 2) ^ 2 - (1 - 2 * M * x + a ^ 2 * x ^ 2) * a ^ 2 * (1 - u ^ 2)
          * x ^ 2)) 0 :=
      continuousAt_const.div (by fun_prop) (by norm_num)
    simpa using hc.tendsto
  refine (h.comp hx).congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
  have hr' := hr.ne'
  have e : (1 + a ^ 2 * r⁻¹ ^ 2) ^ 2
      - (1 - 2 * M * r⁻¹ + a ^ 2 * r⁻¹ ^ 2) * a ^ 2 * (1 - u ^ 2) * r⁻¹ ^ 2
      = kerrA M a r u / r ^ 4 := by
    unfold kerrA kerrDelta
    field_simp
  rw [Function.comp_apply, e, div_div_eq_mul_div]
  ring

end PhysicsMath.Relativity.BlackHoles
