module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Interference around a thin solenoid

Outside an infinitely thin solenoid with the flux `Φ` along the `z` axis there is no magnetic
field, but the vector potential `A = (Φ/2π) (−y, x)/(x² + y²)` cannot be removed: its circulation
along a closed path that avoids the axis is `Φ` times the winding number of the path. Two
amplitudes that reach a point along paths which together go once around the solenoid interfere
with the additional relative phase `qΦ/ħ`.

## Physical input
The thin solenoid with the potential above (an idealization), and the rule that an amplitude for a
particle of charge `q` that travels along the path `γ` acquires the factor `e^{(iq/ħ) ∫_γ A}`, the
minimal coupling in the approximation in which the particle follows the path. Both are inputs, not
postulates. A point of the plane is a complex number `x + iy`.

## Main definitions
- `solenoidX`, `solenoidY`: the components of the vector potential
- `IsAvoidingPath γ γ'`: a continuously differentiable path that does not meet the axis
- `circulation Φ γ γ'`: `∫ A · dγ` over the parameters from `0` to `1`

## Main results
- `hasDerivAt_solenoidY_sub`: **no field** outside the axis
- `path_eq_mul_exp`: the lift of the angle
- `exists_circulation_eq`: **the circulation of a closed path is `Φ` times an integer**, the
  winding number of Mathlib (`circulation_eq_windingNumber`)
- `circulation_circle`: a path that goes `k` times around a circle has the circulation `kΦ`
- `interference_pattern`: **the pattern is shifted by the phase `qΦ/ħ`**
- `interference_flux_quantum`: by one full period for `Φ = 2πħ/q`

## Not covered
The solution of Schrödinger's equation around the solenoid (the scattering amplitude of Aharonov
and Bohm), and solenoids of finite radius.

## References
- Y. Aharonov, D. Bohm, *Significance of Electromagnetic Potentials in the Quantum Theory*, Phys.
  Rev. 115, 485 (1959), doi 10.1103/PhysRev.115.485
- T. T. Wu, C. N. Yang, *Concept of nonintegrable phase factors and global formulation of gauge
  fields*, Phys. Rev. D 12, 3845 (1975), doi 10.1103/PhysRevD.12.3845
-/

@[expose] public section

open MeasureTheory intervalIntegral
open scoped Real unitInterval

namespace PhysicsMath.QuantumMechanics.GaugePotentials

variable {Φ q ħ : ℝ}

/-- The `x` component `−(Φ/2π) y/(x² + y²)` of the potential of a thin solenoid. -/
noncomputable def solenoidX (Φ x y : ℝ) : ℝ := -(Φ / (2 * π) * y / (x ^ 2 + y ^ 2))

/-- The `y` component `(Φ/2π) x/(x² + y²)` of the potential of a thin solenoid. -/
noncomputable def solenoidY (Φ x y : ℝ) : ℝ := Φ / (2 * π) * x / (x ^ 2 + y ^ 2)

/-- **No magnetic field** away from the axis: `∂_x A_y = ∂_y A_x`, so `∂_x A_y − ∂_y A_x = 0`. -/
theorem hasDerivAt_solenoidY_sub (Φ : ℝ) {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    ∃ B : ℝ, HasDerivAt (fun x => solenoidY Φ x y) B x
      ∧ HasDerivAt (fun y => solenoidX Φ x y) B y := by
  refine ⟨Φ / (2 * π) * (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2, ?_, ?_⟩
  · have := ((hasDerivAt_id x).const_mul (Φ / (2 * π))).div
      ((hasDerivAt_pow 2 x).add_const (y ^ 2)) h
    simp only [id_eq, mul_one] at this
    refine this.congr_deriv ?_
    norm_num
    ring
  · have := (((hasDerivAt_id y).const_mul (Φ / (2 * π))).div
      ((hasDerivAt_pow 2 y).const_add (x ^ 2)) h).neg
    simp only [id_eq, mul_one] at this
    refine this.congr_deriv ?_
    norm_num
    ring

/-- A continuously differentiable path `γ` in the plane, with the velocity `γ'`, that does not
meet the axis of the solenoid. -/
structure IsAvoidingPath (γ γ' : ℝ → ℂ) : Prop where
  /-- `γ'` is the velocity of `γ`. -/
  hasDerivAt : ∀ t, HasDerivAt γ (γ' t) t
  /-- The velocity is continuous. -/
  continuous : Continuous γ'
  /-- The path does not meet the axis. -/
  ne_zero : ∀ t, γ t ≠ 0

/-- The line integral `∫ A · dγ` of the potential over the parameters from `0` to `1`. -/
noncomputable def circulation (Φ : ℝ) (γ γ' : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (solenoidX Φ (γ t).re (γ t).im * (γ' t).re
    + solenoidY Φ (γ t).re (γ t).im * (γ' t).im)

variable {γ γ' γ₁ γ₁' γ₂ γ₂' : ℝ → ℂ}

theorem IsAvoidingPath.continuous_path (h : IsAvoidingPath γ γ') : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t => (h.hasDerivAt t).continuousAt

theorem IsAvoidingPath.continuous_logDeriv (h : IsAvoidingPath γ γ') :
    Continuous fun t => γ' t / γ t :=
  h.continuous.div h.continuous_path h.ne_zero

/-- The circulation is `Φ/2π` times the change of the angle, `∫ Im (γ'/γ)`. -/
theorem circulation_eq (h : IsAvoidingPath γ γ') (Φ : ℝ) :
    circulation Φ γ γ' = Φ / (2 * π) * (∫ t in (0 : ℝ)..1, γ' t / γ t).im := by
  have e : (∫ t in (0 : ℝ)..1, γ' t / γ t).im = ∫ t in (0 : ℝ)..1, (γ' t / γ t).im :=
    (Complex.imCLM.intervalIntegral_comp_comm
      (h.continuous_logDeriv.intervalIntegrable 0 1)).symm
  rw [e, circulation, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  have hn : (γ t).re ^ 2 + (γ t).im ^ 2 = Complex.normSq (γ t) := by
    rw [Complex.normSq_apply, sq, sq]
  rw [solenoidX, solenoidY, hn, Complex.div_im]
  ring

/-- **The lift of the angle**: `γ(t) = γ(0) e^{∫₀ᵗ γ'/γ}`. The imaginary part of the integral is
the angle through which the path has turned, the real part is the logarithm of the growth of the
distance from the axis. -/
theorem path_eq_mul_exp (h : IsAvoidingPath γ γ') (t : ℝ) :
    γ t = γ 0 * Complex.exp (∫ s in (0 : ℝ)..t, γ' s / γ s) := by
  set L : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, γ' s / γ s with hL
  have hLd : ∀ t, HasDerivAt L (γ' t / γ t) t := fun t =>
    (h.continuous_logDeriv.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd : ∀ t, HasDerivAt (fun t => γ t * Complex.exp (-L t)) 0 t := by
    intro t
    refine ((h.hasDerivAt t).mul (hLd t).neg.cexp).congr_deriv ?_
    have := h.ne_zero t
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0
  have h0 : L 0 = 0 := integral_same
  rw [h0, neg_zero, Complex.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Complex.exp_add]
  simp only [hL, neg_add_cancel, Complex.exp_zero, mul_one]

/-- **The circulation along a closed path is `Φ` times an integer**, the number of times the path
winds around the solenoid. -/
theorem exists_circulation_eq (h : IsAvoidingPath γ γ') (hc : γ 1 = γ 0) :
    ∃ n : ℤ, (∫ t in (0 : ℝ)..1, γ' t / γ t) = n * (2 * π * Complex.I)
      ∧ ∀ Φ, circulation Φ γ γ' = Φ * n := by
  have he : Complex.exp (∫ t in (0 : ℝ)..1, γ' t / γ t) = 1 := by
    have := path_eq_mul_exp h 1
    rw [hc] at this
    exact mul_left_cancel₀ (h.ne_zero 0) (this.symm.trans (mul_one _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  refine ⟨n, hn, fun Φ => ?_⟩
  have e : ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by
    simp [Complex.mul_im]
  rw [circulation_eq h, hn, e]
  have := Real.pi_ne_zero
  field_simp

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The integer is the winding number of Mathlib of the loop of the angle
`t ↦ Im ∫₀ᵗ γ'/γ` in `ℝ/2πℤ`. -/
theorem circulation_eq_windingNumber (h : IsAvoidingPath γ γ')
    (θ : Path (0 : AddCircle (2 * π)) 0)
    (hθ : ∀ t : I, θ t = (((∫ s in (0 : ℝ)..(t : ℝ), γ' s / γ s).im : ℝ) : AddCircle (2 * π)))
    (Φ : ℝ) : circulation Φ γ γ' = Φ * AddCircle.windingNumber (.of (.mk θ)) := by
  have hcont : Continuous fun t : ℝ => (∫ s in (0 : ℝ)..t, γ' s / γ s).im :=
    Complex.continuous_im.comp (continuous_iff_continuousAt.mpr fun t =>
      (h.continuous_logDeriv.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)
  have hw := AddCircle.windingNumber_eq_div θ
    ⟨fun t : I => (∫ s in (0 : ℝ)..(t : ℝ), γ' s / γ s).im, hcont.comp continuous_subtypeVal⟩
    (funext fun t => (hθ t).symm)
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, integral_same,
    Complex.zero_im, sub_zero] at hw
  rw [hw, circulation_eq h]
  ring

/-- A circle around the axis, run through `k` times. -/
theorem isAvoidingPath_circle (k : ℤ) {r : ℝ} (hr : r ≠ 0) :
    IsAvoidingPath (fun t => r * Complex.exp ((2 * π * k * t : ℝ) * Complex.I))
      (fun t => r * (Complex.exp ((2 * π * k * t : ℝ) * Complex.I)
        * ((2 * π * k : ℝ) * Complex.I))) where
  hasDerivAt t := by
    have h := ((((hasDerivAt_id t).const_mul (2 * π * k)).ofReal_comp).mul_const Complex.I).cexp
    simp only [id_eq, mul_one] at h
    exact h.const_mul _
  continuous := by fun_prop
  ne_zero t := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (Complex.exp_ne_zero _)

/-- The circulation along a circle that is run through `k` times is `kΦ`. -/
theorem circulation_circle (Φ : ℝ) (k : ℤ) {r : ℝ} (hr : r ≠ 0) :
    circulation Φ (fun t => r * Complex.exp ((2 * π * k * t : ℝ) * Complex.I))
      (fun t => r * (Complex.exp ((2 * π * k * t : ℝ) * Complex.I)
        * ((2 * π * k : ℝ) * Complex.I))) = Φ * k := by
  have h := isAvoidingPath_circle k hr
  have e : ∀ t : ℝ, r * (Complex.exp ((2 * π * k * t : ℝ) * Complex.I)
        * ((2 * π * k : ℝ) * Complex.I)) / (r * Complex.exp ((2 * π * k * t : ℝ) * Complex.I))
      = ((2 * π * k : ℝ) : ℂ) * Complex.I := by
    intro t
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have := Complex.exp_ne_zero (((2 * π * k * t : ℝ) : ℂ) * Complex.I)
    field_simp
  rw [circulation_eq h]
  simp only [e, intervalIntegral.integral_const, sub_zero, one_smul, Complex.mul_I_im,
    Complex.ofReal_re]
  have := Real.pi_ne_zero
  field_simp

/-- The intensity where the amplitudes `ψ₁`, `ψ₂` of two paths, each with the phase of its path,
are added. -/
noncomputable def intensity (q ħ Φ : ℝ) (ψ₁ ψ₂ : ℂ) (γ₁ γ₁' γ₂ γ₂' : ℝ → ℂ) : ℝ :=
  ‖Complex.exp ((q / ħ * circulation Φ γ₁ γ₁' : ℝ) * Complex.I) * ψ₁
    + Complex.exp ((q / ħ * circulation Φ γ₂ γ₂' : ℝ) * Complex.I) * ψ₂‖ ^ 2

/-- Two paths with common end points differ in circulation by `Φ` times the winding number of the
closed path `γ₂/γ₁`, which has the angle of `γ₂` minus the angle of `γ₁`. -/
theorem circulation_sub (h₁ : IsAvoidingPath γ₁ γ₁') (h₂ : IsAvoidingPath γ₂ γ₂') (Φ : ℝ) :
    IsAvoidingPath (γ₂ / γ₁) (fun t => (γ₂' t * γ₁ t - γ₂ t * γ₁' t) / γ₁ t ^ 2)
      ∧ circulation Φ γ₂ γ₂' - circulation Φ γ₁ γ₁'
        = circulation Φ (γ₂ / γ₁) (fun t => (γ₂' t * γ₁ t - γ₂ t * γ₁' t) / γ₁ t ^ 2) := by
  have hq : IsAvoidingPath (γ₂ / γ₁) (fun t => (γ₂' t * γ₁ t - γ₂ t * γ₁' t) / γ₁ t ^ 2) :=
    { hasDerivAt := fun t => (h₂.hasDerivAt t).div (h₁.hasDerivAt t) (h₁.ne_zero t)
      continuous := ((h₂.continuous.mul h₁.continuous_path).sub
        (h₂.continuous_path.mul h₁.continuous)).div (h₁.continuous_path.pow 2)
        fun t => pow_ne_zero 2 (h₁.ne_zero t)
      ne_zero := fun t => div_ne_zero (h₂.ne_zero t) (h₁.ne_zero t) }
  have e : ∀ t, (γ₂' t * γ₁ t - γ₂ t * γ₁' t) / γ₁ t ^ 2 / (γ₂ / γ₁) t
      = γ₂' t / γ₂ t - γ₁' t / γ₁ t := by
    intro t
    have := h₁.ne_zero t
    have := h₂.ne_zero t
    rw [Pi.div_apply]
    field_simp
  refine ⟨hq, ?_⟩
  rw [circulation_eq h₁, circulation_eq h₂, circulation_eq hq]
  simp only [e]
  rw [integral_sub (h₂.continuous_logDeriv.intervalIntegrable 0 1)
    (h₁.continuous_logDeriv.intervalIntegrable 0 1), Complex.sub_im, mul_sub]

/-- **The interference pattern around the solenoid**: if the two paths lead from the same point to
the same point and together go once around the solenoid (the closed path `γ₂/γ₁` has the
circulation `Φ`), the intensity is `|ψ₁ + e^{iqΦ/ħ} ψ₂|²`. -/
theorem interference_pattern (h₁ : IsAvoidingPath γ₁ γ₁') (h₂ : IsAvoidingPath γ₂ γ₂')
    (honce : circulation Φ (γ₂ / γ₁) (fun t => (γ₂' t * γ₁ t - γ₂ t * γ₁' t) / γ₁ t ^ 2) = Φ)
    (ψ₁ ψ₂ : ℂ) : intensity q ħ Φ ψ₁ ψ₂ γ₁ γ₁' γ₂ γ₂'
      = ‖ψ₁ + Complex.exp ((q * Φ / ħ : ℝ) * Complex.I) * ψ₂‖ ^ 2 := by
  have h := (circulation_sub h₁ h₂ Φ).2
  rw [honce, sub_eq_iff_eq_add] at h
  have e : Complex.exp ((q / ħ * circulation Φ γ₂ γ₂' : ℝ) * Complex.I)
      = Complex.exp ((q / ħ * circulation Φ γ₁ γ₁' : ℝ) * Complex.I)
        * Complex.exp ((q * Φ / ħ : ℝ) * Complex.I) := by
    rw [h, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [intensity, e, mul_assoc, ← mul_add, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **One flux quantum** `Φ = 2πħ/q` shifts the pattern by a full period: it is the pattern without
flux. -/
theorem interference_flux_quantum (hq : q ≠ 0) (hħ : ħ ≠ 0) (ψ₁ ψ₂ : ℂ) :
    ‖ψ₁ + Complex.exp ((q * (2 * π * ħ / q) / ħ : ℝ) * Complex.I) * ψ₂‖ ^ 2
      = ‖ψ₁ + ψ₂‖ ^ 2 := by
  have e : q * (2 * π * ħ / q) / ħ = 2 * π := by field_simp
  rw [e, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, one_mul]

end PhysicsMath.QuantumMechanics.GaugePotentials
