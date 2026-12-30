module

public import PhysicsMath.Mathematics.BrownianIntegral
public import PhysicsMath.Mathematics.SwitchingSign
public import PhysicsMath.QuantumMechanics.MagneticResonance.Echoes

/-!
# Echoes of spins that diffuse in a field gradient

In a field with the gradient `g` the frequency of a spin at the position `x` is `g x`. If the spin
moves by Brownian motion with `⟨x(t)²⟩ = 2Dt`, its phase is `∫ f(s) g x(s) ds`, where the sign `f`
flips at every turn by `π`. This phase is a Gaussian variable with the variance
`2Dg² ∫₀ᵗ F²`, `F(s) = ∫ₛᵗ f`. So the free induction signal is `e^{-g²Dt³/3}`, Hahn's echo at `2τ`
is `e^{-(2/3) g²Dτ³}`, and `n` echoes with turns at `τ, 3τ, …` give at `t = 2nτ`
`e^{-(1/3) g²Dτ²t}` (Carr and Purcell): at a fixed time the loss vanishes when the pulses become
dense.

## Physical assumptions
Lindblad's equation, through `Bloch.lean`, for the relaxation `e^{-t/T₂}`.

## Inputs
The position of a spin is `√(2D)` times a Brownian motion (a model of the surroundings; it is not
derived here); the gradient `g`; short pulses as in `Pulses.lean`.

## Main definitions
- `freeCoherence`, `pulsedCoherence`: the transverse magnetization of a spin whose frequency
  depends on the time, without and with turns by `π`

## Main results
- `hasDerivAt_freeCoherence`: the equation `z' = (iω(t) - 1/T₂) z`
- `pulsedCoherence_eq`: with turns the phase is `∫ f ω`
- `integral_pulsedCoherence_diffusion`: **the signal of a diffusing spin**
- `freeInduction_diffusion`, `carrPurcell_diffusion`: `e^{-g²Dt³/3}` and `e^{-(1/3) g²Dτ²t}`
- `tendsto_carrPurcell`: **dense pulses remove the loss by diffusion**

## Not covered
Restricted diffusion, a flow, pulses of finite length or with errors.

## References
- E. L. Hahn, *Spin Echoes*, Phys. Rev. **80**, 580 (1950)
- H. Y. Carr, E. M. Purcell, *Effects of Diffusion on Free Precession in Nuclear Magnetic Resonance
  Experiments*, Phys. Rev. **94**, 630 (1954)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ComplexConjugate NNReal

namespace PhysicsMath.QuantumMechanics.MagneticResonance

open Mathematics

variable {ω : ℝ → ℝ} {T₂ x y T : ℝ} {a : ℕ → ℝ} {n : ℕ} {z : ℂ}

/-! ### A frequency that depends on the time -/

/-- The transverse magnetization at the time `y` of a spin with the frequency `ω` that had the
value `z` at the time `x`. -/
noncomputable def freeCoherence (ω : ℝ → ℝ) (T₂ x y : ℝ) (z : ℂ) : ℂ :=
  Real.exp (-(y - x) / T₂) * Complex.exp ((∫ s in x..y, ω s : ℝ) * Complex.I) * z

@[simp]
theorem freeCoherence_self (ω : ℝ → ℝ) (T₂ x : ℝ) (z : ℂ) : freeCoherence ω T₂ x x z = z := by
  simp [freeCoherence]

/-- `z' = (iω(t) - 1/T₂) z`. -/
theorem hasDerivAt_freeCoherence (hω : Continuous ω) (T₂ x y : ℝ) (z : ℂ) :
    HasDerivAt (fun y => freeCoherence ω T₂ x y z)
      ((ω y * Complex.I - (T₂⁻¹ : ℝ)) * freeCoherence ω T₂ x y z) y := by
  have h1 : HasDerivAt (fun y => Real.exp (-(y - x) / T₂))
      (-(Real.exp (-(y - x) / T₂) / T₂)) y := by
    refine (((hasDerivAt_id y).sub_const x).neg.div_const T₂).exp.congr_deriv ?_
    simp only [Pi.neg_apply, id]
    ring
  have h2 := (((hω.integral_hasStrictDerivAt x y).hasDerivAt.ofReal_comp).mul_const
    Complex.I).cexp
  refine ((h1.ofReal_comp.mul h2).mul_const z).congr_deriv ?_
  simp only [freeCoherence]
  push_cast
  ring

/-- The transverse magnetization at the time `T` with turns by `π` at the times `a 0, …, a (n-1)`:
free evolution between the turns, and each turn conjugates. -/
noncomputable def pulsedCoherence (ω : ℝ → ℝ) (T₂ : ℝ) (a : ℕ → ℝ) (z : ℂ) : ℕ → ℝ → ℂ
  | 0, T => freeCoherence ω T₂ 0 T z
  | n + 1, T => freeCoherence ω T₂ (a n) T (conj (pulsedCoherence ω T₂ a z n (a n)))

/-- After `n` turns the magnetization is damped by `e^{-T/T₂}`, has the switched phase, and is
conjugated `n` times. -/
theorem pulsedCoherence_eq (ω : ℝ → ℝ) (T₂ : ℝ) (a : ℕ → ℝ) (z : ℂ) (n : ℕ) (T : ℝ) :
    pulsedCoherence ω T₂ a z n T = Real.exp (-T / T₂)
      * Complex.exp ((switchedPhase a ω n T : ℝ) * Complex.I) * (conj^[n]) z := by
  induction n generalizing T with
  | zero => simp [pulsedCoherence, freeCoherence, switchedPhase]
  | succ n ih =>
    have he : Real.exp (-T / T₂) = Real.exp (-(T - a n) / T₂) * Real.exp (-a n / T₂) := by
      rw [← Real.exp_add]
      ring_nf
    have hp : Complex.exp ((switchedPhase a ω (n + 1) T : ℝ) * Complex.I)
        = Complex.exp ((∫ s in a n..T, ω s : ℝ) * Complex.I)
          * Complex.exp (-((switchedPhase a ω n (a n) : ℝ) * Complex.I)) := by
      rw [← Complex.exp_add, switchedPhase]
      push_cast
      ring_nf
    rw [pulsedCoherence, ih, freeCoherence, Function.iterate_succ_apply', he, hp, map_mul,
      map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, Complex.ofReal_mul]
    ring

/-! ### Diffusion -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {g D : ℝ}

/-- The frequency `g x(t)` of a spin that diffuses, `x = √(2D) W`. -/
noncomputable def diffusingFrequency (g D : ℝ) (W : ℝ≥0 → Ω → ℝ) (o : Ω) (s : ℝ) : ℝ :=
  g * √(2 * D) * path W o s

/-- **The signal of a diffusing spin** with turns by `π` at increasing times before `T`: the loss is
`e^{-g²D ∫₀ᵀ F²}`, where `F s` is the integral of the switching sign from `s` to `T`. -/
theorem integral_pulsedCoherence_diffusion (hW : IsPreBrownianReal W P)
    (hc : ∀ o, Continuous (W · o)) (h0 : ∀ o, W 0 o = 0) (hD : 0 ≤ D) (ha : Monotone a)
    (ha0 : 0 ≤ a 0) (hT : 0 ≤ T) (haT : ∀ j < n, a j ≤ T) (z : ℂ) :
    ∫ o, pulsedCoherence (diffusingFrequency g D W o) T₂ a z n T ∂P
      = Real.exp (-T / T₂)
        * Real.exp (-(g ^ 2 * D * ∫ s in 0..T, (∫ u in s..T, switchSign a n u) ^ 2))
        * (conj^[n]) z := by
  have hlaw := hasLaw_integral_mul_brownian hW hc h0 hT (intervalIntegrable_switchSign a n 0 T)
  set X : Ω → ℝ := fun o => ∫ s in 0..T, switchSign a n s * path W o s with hX
  set V : ℝ := ∫ s in 0..T, (∫ u in s..T, switchSign a n u) ^ 2 with hV
  have hV0 : 0 ≤ V := intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
  have hph : ∀ o, switchedPhase a (diffusingFrequency g D W o) n T = g * √(2 * D) * X o := by
    intro o
    have hcont : Continuous (diffusingFrequency g D W o) :=
      (continuous_path (hc o)).const_mul _
    rw [switchedPhase_eq_integral ha ha0 (fun x y => hcont.intervalIntegrable x y) haT, hX,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [diffusingFrequency]
    ring
  have hcf : ∫ o, Complex.exp ((g * √(2 * D) * X o : ℝ) * Complex.I) ∂P
      = Real.exp (-(g ^ 2 * D * V)) := by
    have h1 : charFun (P.map X) (g * √(2 * D))
        = ∫ o, Complex.exp ((g * √(2 * D) * X o : ℝ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map hlaw.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      simp only [Complex.ofReal_mul]
    rw [← h1, hlaw.map_eq, charFun_gaussianReal, Real.coe_toNNReal _ hV0, Complex.ofReal_exp]
    congr 1
    have h2 : √(2 * D) ^ 2 = 2 * D := sq_sqrt (by positivity)
    have h3 : ((g * √(2 * D) : ℝ) : ℂ) ^ 2 = ((g ^ 2 * (2 * D) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, mul_pow, h2]
    rw [h3]
    push_cast
    ring
  simp only [pulsedCoherence_eq, hph]
  rw [integral_mul_const, integral_const_mul, hcf]

/-- **The free induction signal of a diffusing spin** in a gradient is `e^{-g²Dt³/3}`. -/
theorem freeInduction_diffusion (hW : IsPreBrownianReal W P) (hc : ∀ o, Continuous (W · o))
    (h0 : ∀ o, W 0 o = 0) (hD : 0 ≤ D) (hT : 0 ≤ T) (z : ℂ) :
    ∫ o, freeCoherence (diffusingFrequency g D W o) T₂ 0 T z ∂P
      = Real.exp (-T / T₂) * Real.exp (-(g ^ 2 * D * T ^ 3 / 3)) * z := by
  have h := integral_pulsedCoherence_diffusion (T₂ := T₂) (g := g) (a := fun _ => 0) (n := 0)
    hW hc h0 hD monotone_const le_rfl hT (fun j hj => absurd hj (Nat.not_lt_zero j)) z
  have hV : ∫ s in 0..T, (∫ u in s..T, switchSign (fun _ => 0) 0 u) ^ 2 = T ^ 3 / 3 := by
    simp only [switchSign_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [intervalIntegral.integral_comp_sub_left (fun s => s ^ 2), sub_self, sub_zero,
      integral_pow]
    ring
  rw [hV, ← mul_div_assoc] at h
  exact h

/-- **Carr and Purcell**: with `n` turns at `τ, 3τ, …, (2n-1)τ` the echo at `t = 2nτ` is reduced by
diffusion by the factor `e^{-(1/3) g²Dτ²t}`. -/
theorem carrPurcell_diffusion (hW : IsPreBrownianReal W P) (hc : ∀ o, Continuous (W · o))
    (h0 : ∀ o, W 0 o = 0) (hD : 0 ≤ D) {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) (z : ℂ) :
    ∫ o, pulsedCoherence (diffusingFrequency g D W o) T₂ (oddTimes τ) z n (2 * n * τ) ∂P
      = Real.exp (-(2 * n * τ) / T₂)
        * Real.exp (-(g ^ 2 * D * τ ^ 2 * (2 * n * τ) / 3)) * (conj^[n]) z := by
  have ha0 : 0 ≤ oddTimes τ 0 := by simpa [oddTimes] using hτ
  rw [integral_pulsedCoherence_diffusion hW hc h0 hD (monotone_oddTimes hτ) ha0
    (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) hτ) (fun j hj => oddTimes_le hτ hj) z]
  have h := integral_sq_switchRemainder hτ n
  simp only [switchRemainder] at h
  rw [h]
  have e : g ^ 2 * D * (n * (2 * τ ^ 3 / 3)) = g ^ 2 * D * τ ^ 2 * (2 * n * τ) / 3 := by ring
  rw [e]

/-- **Hahn's echo of a diffusing spin** at `2τ` is reduced by `e^{-(2/3) g²Dτ³}`. -/
theorem hahnEcho_diffusion (hW : IsPreBrownianReal W P) (hc : ∀ o, Continuous (W · o))
    (h0 : ∀ o, W 0 o = 0) (hD : 0 ≤ D) {τ : ℝ} (hτ : 0 ≤ τ) (z : ℂ) :
    ∫ o, pulsedCoherence (diffusingFrequency g D W o) T₂ (oddTimes τ) z 1 (2 * τ) ∂P
      = Real.exp (-(2 * τ) / T₂) * Real.exp (-(2 / 3 * g ^ 2 * D * τ ^ 3)) * conj z := by
  have h := carrPurcell_diffusion (T₂ := T₂) (g := g) hW hc h0 hD hτ 1 z
  rw [Nat.cast_one, mul_one] at h
  have e : g ^ 2 * D * τ ^ 2 * (2 * τ) / 3 = 2 / 3 * g ^ 2 * D * τ ^ 3 := by ring
  rw [e] at h
  exact h

/-- **Dense pulses**: at a fixed time `t` the loss by diffusion with `n` turns tends to `1`. -/
theorem tendsto_carrPurcell (g D t : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (-(g ^ 2 * D * (t / (2 * n)) ^ 2 * t / 3))) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => t / (2 * n)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have h2 := ((((h.pow 2).const_mul (g ^ 2 * D)).mul_const t).div_const 3).neg
  have h3 := h2.rexp
  simpa using h3

end PhysicsMath.QuantumMechanics.MagneticResonance
