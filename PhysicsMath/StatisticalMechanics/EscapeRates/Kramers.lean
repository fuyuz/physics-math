module

public import PhysicsMath.Mathematics.LaplaceBarrier
public import PhysicsMath.StatisticalMechanics.EscapeRates.MeanPassageTime

/-!
# Kramers' formula for the escape over a barrier

A Brownian particle with strong friction starts at the bottom `x_m` of a well of the potential `U`
and has to cross the barrier at `x_M > x_m`; there is a reflecting wall at `a < x_m`, and the
passage is completed at `b > x_M`. At low temperature the mean first passage time is
`τ(x_m) ~ (2πγ/√(U''(x_m) |U''(x_M)|)) e^{ΔU/T}`, `ΔU = U(x_M) - U(x_m)`. The exponent is the
height of the barrier, as in Arrhenius' law, and the prefactor, which does not depend on `T`, is
given by the curvatures of the potential at the bottom of the well and at the top of the barrier.

The barrier is assumed to be the highest one: `U(y) - U(z)` over `a ≤ z ≤ y ≤ b`, `x_m ≤ y`,
takes its largest value only at `(y, z) = (x_M, x_m)`.

## Physical assumptions
The backward equation of the mean first passage time (`IsMeanPassageTime`, an input, see
`MeanPassageTime.lean`), with a potential of class `C²`.

Not covered: inertia (the corrections of Kramers for moderate friction and the turnover to the
regime of small friction), several dimensions, several barriers of the same height, barriers with
`U'' = 0`, the passage time of the diffusion itself and the exponential distribution of the escape
time.

## Main results
- `isEquivalent_meanPassageTime`: **Kramers' formula**
- `IsMeanPassageTime.isEquivalent_kramers`: the same for solutions of the backward equation
- `IsMeanPassageTime.tendsto_mul_log`: `T log τ(x_m) → ΔU`

## References
- H. A. Kramers, *Brownian motion in a field of force and the diffusion model of chemical
  reactions*, Physica **7**, 284 (1940)
- P. Hänggi, P. Talkner, M. Borkovec, *Reaction-rate theory: fifty years after Kramers*,
  Rev. Mod. Phys. **62**, 251 (1990)
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.EscapeRates

variable {γ a b xm xM : ℝ} {U : ℝ → ℝ} {τ τ' : ℝ → ℝ → ℝ}

/-- Kramers' expression `(2πγ/√(U''(x_m) |U''(x_M)|)) e^{(U(x_M) - U(x_m))/T}`. -/
noncomputable def kramersTime (γ : ℝ) (U : ℝ → ℝ) (xm xM T : ℝ) : ℝ :=
  2 * Real.pi * γ / √(deriv (deriv U) xm * |deriv (deriv U) xM|)
    * Real.exp ((U xM - U xm) / T)

/-- **Kramers' formula**: `τ(x_m) ~ (2πγ/√(U''(x_m) |U''(x_M)|)) e^{ΔU/T}` as `T → 0⁺`. -/
theorem isEquivalent_meanPassageTime (γ : ℝ) (hU : ContDiff ℝ 2 U) (ha : a < xm)
    (hmM : xm < xM) (hb : xM < b) (h2m : 0 < deriv (deriv U) xm)
    (h2M : deriv (deriv U) xM < 0)
    (hmax : ∀ y z, a ≤ z → z ≤ y → y ≤ b → xm ≤ y → (y, z) ≠ (xM, xm) →
      U y - U z < U xM - U xm) :
    (fun T => meanPassageTime γ T U a b xm) ~[𝓝[>] 0] kramersTime γ U xm xM := by
  have h := isEquivalent_integral_integral_exp_sub hU ha hmM hb h2m h2M hmax
  have h' := (IsEquivalent.refl (u := fun T : ℝ => γ / T) (l := 𝓝[>] (0 : ℝ))).mul h
  have h'' := IsEquivalent.congr_left (w := fun T => meanPassageTime γ T U a b xm) h' <|
    Eventually.of_forall fun T => by
      simp only [Pi.mul_apply, meanPassageTime]
      congr 1
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      rw [← Real.exp_add]
      congr 1
      ring
  refine h''.congr_right ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  have hT0 := hT.ne'
  simp only [Pi.mul_apply, kramersTime]
  field_simp

/-- **Kramers' formula for the solutions of the backward equation.** -/
theorem IsMeanPassageTime.isEquivalent_kramers
    (h : ∀ T, 0 < T → IsMeanPassageTime γ T U a b (τ T) (τ' T)) (hγ : γ ≠ 0)
    (hU : ContDiff ℝ 2 U) (ha : a < xm) (hmM : xm < xM) (hb : xM < b)
    (h2m : 0 < deriv (deriv U) xm) (h2M : deriv (deriv U) xM < 0)
    (hmax : ∀ y z, a ≤ z → z ≤ y → y ≤ b → xm ≤ y → (y, z) ≠ (xM, xm) →
      U y - U z < U xM - U xm) :
    (fun T => τ T xm) ~[𝓝[>] 0] kramersTime γ U xm xM := by
  refine (isEquivalent_meanPassageTime γ hU ha hmM hb h2m h2M hmax).congr_left ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  exact ((h T hT).eq_meanPassageTime hγ hT.ne' (hU.of_le one_le_two)
    ⟨ha.le, (hmM.trans hb).le⟩).symm

/-- **The exponent of the mean first passage time is the height of the barrier**:
`T log τ(x_m) → ΔU` as `T → 0⁺`. -/
theorem IsMeanPassageTime.tendsto_mul_log
    (h : ∀ T, 0 < T → IsMeanPassageTime γ T U a b (τ T) (τ' T)) (hγ : 0 < γ)
    (hU : ContDiff ℝ 2 U) (ha : a < xm) (hmM : xm < xM) (hb : xM < b)
    (h2m : 0 < deriv (deriv U) xm) (h2M : deriv (deriv U) xM < 0)
    (hmax : ∀ y z, a ≤ z → z ≤ y → y ≤ b → xm ≤ y → (y, z) ≠ (xM, xm) →
      U y - U z < U xM - U xm) :
    Tendsto (fun T => T * Real.log (τ T xm)) (𝓝[>] 0) (𝓝 (U xM - U xm)) := by
  have he := IsMeanPassageTime.isEquivalent_kramers h hγ.ne' hU ha hmM hb h2m h2M hmax
  set C := 2 * Real.pi * γ / √(deriv (deriv U) xm * |deriv (deriv U) xM|) with hC
  have hC0 : 0 < C := div_pos (mul_pos Real.two_pi_pos hγ)
    (Real.sqrt_pos.2 (mul_pos h2m (abs_pos.2 h2M.ne)))
  have hk : ∀ T, kramersTime γ U xm xM T = C * Real.exp ((U xM - U xm) / T) := fun _ => rfl
  have hk0 : ∀ T, kramersTime γ U xm xM T ≠ 0 := fun T => by
    rw [hk]
    exact (mul_pos hC0 (Real.exp_pos _)).ne'
  have hratio := (isEquivalent_iff_tendsto_one (Eventually.of_forall hk0)).1 he
  have h0 : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun T => T * Real.log (((fun T => τ T xm) / kramersTime γ U xm xM) T)
      + T * Real.log C + (U xM - U xm)) (𝓝[>] 0) (𝓝 (0 * Real.log 1 + 0 * Real.log C
        + (U xM - U xm))) :=
    ((h0.mul (hratio.log one_ne_zero)).add (h0.mul_const _)).add_const _
  simp only [zero_mul, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hratio.eventually_ne one_ne_zero] with T (hT : 0 < T) hne
  rw [Pi.div_apply] at hne ⊢
  have hτ : τ T xm ≠ 0 := (div_ne_zero_iff.1 hne).1
  rw [Real.log_div hτ (hk0 T), hk, Real.log_mul hC0.ne' (Real.exp_ne_zero _), Real.log_exp]
  have hT0 := hT.ne'
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.EscapeRates
