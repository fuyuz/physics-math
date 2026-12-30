module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import PhysicsMath.Mathematics.GammaModulus
public import PhysicsMath.Mathematics.GaussianMellin
public import PhysicsMath.QuantumMechanics.LandauZener.Equation

/-!
# The exact solution of the linear sweep

For a coupling `g > 0` the equations of `Equation.lean` are solved by integrals: with
`ω = e^(iπ/4)`, `z = ω t` and `U_s(z) = e^(-z²/4) ∫_0^∞ x^(s-1) e^(-x²/2 - x z) dx`,
`φ₂(t) = U_(1+ig²)(z)` and `φ₁(t) = (ω g)⁻¹ (U_(2+ig²)(z) + z U_(1+ig²)(z))`.
`φ₁` is the continuation of `g U_(ig²)(z) / ω⁻¹` to the line `Re s = 0`. The solution `φ` ends in the
first state: `φ₂ → 0` for `t → ∞`.

## Physical assumptions
The Schrödinger equation with the Hamiltonian of `Equation.lean`.

## Main definitions
- `sweepFirst g`, `sweepSecond g`: `φ₁`, `φ₂`

## Main results
- `isSweepSolution_sweep`: they solve the equations
- `tendsto_sweepSecond`: `φ₂ → 0` for `t → ∞`
- `norm_sweepFirst_zero_sq`, `norm_sweepSecond_zero_sq`: `|φ₁(0)|² = π / (2 sinh(π g² / 2))` and
  `|φ₂(0)|² = π / (2 cosh(π g² / 2))`

## References
- C. Zener, *Non-adiabatic crossing of energy levels*, Proc. R. Soc. Lond. A 137, 696 (1932)
- E. Majorana, *Atomi orientati in campo magnetico variabile*, Nuovo Cimento 9, 43 (1932)
-/

@[expose] public section

open Complex Filter PhysicsMath.Mathematics
open scoped ComplexConjugate Topology

namespace PhysicsMath.QuantumMechanics.LandauZener

/-- `ω = e^(iπ/4)`, the square root of `i`. -/
noncomputable def sweepPhase : ℂ := cexp ((Real.pi / 4 : ℝ) * I)

theorem sweepPhase_mul_self : sweepPhase * sweepPhase = I := by
  have h : ((Real.pi / 4 : ℝ) : ℂ) * I + (Real.pi / 4 : ℝ) * I = Real.pi / 2 * I := by
    push_cast
    ring
  rw [sweepPhase, ← Complex.exp_add, h, exp_pi_div_two_mul_I]

theorem sweepPhase_ne_zero : sweepPhase ≠ 0 := Complex.exp_ne_zero _

theorem norm_sweepPhase : ‖sweepPhase‖ = 1 := norm_exp_ofReal_mul_I _

theorem sweepPhase_re_pos : 0 < sweepPhase.re := by
  rw [sweepPhase, exp_ofReal_mul_I_re, Real.cos_pi_div_four]
  positivity

/-- `U_s(z) = e^(-z²/4) F_s(z)`, up to `Γ(s)` the parabolic cylinder function `D_(-s)`. -/
noncomputable def weberFunction (s z : ℂ) : ℂ := cexp (-(z ^ 2 / 4)) * gaussianMellin s z

/-- `U_s' = -(z/2) U_s - U_(s+1)`. -/
theorem hasDerivAt_weberFunction {s : ℂ} (hs : 0 < s.re) (z : ℂ) :
    HasDerivAt (weberFunction s) (-(z / 2) * weberFunction s z - weberFunction (s + 1) z) z := by
  have h : HasDerivAt (fun w : ℂ => -(w ^ 2 / 4)) (-(z / 2)) z := by
    refine ((hasDerivAt_pow 2 z).div_const 4).neg.congr_deriv ?_
    push_cast
    ring
  refine (h.cexp.mul (hasDerivAt_gaussianMellin hs z)).congr_deriv ?_
  simp only [weberFunction]
  ring

/-- The exact solution: the amplitude of the first state. -/
noncomputable def sweepFirst (g t : ℝ) : ℂ :=
  (sweepPhase * g)⁻¹ * (weberFunction ((g ^ 2 : ℝ) * I + 1 + 1) (sweepPhase * t)
    + sweepPhase * t * weberFunction ((g ^ 2 : ℝ) * I + 1) (sweepPhase * t))

/-- The exact solution: the amplitude of the second state. -/
noncomputable def sweepSecond (g t : ℝ) : ℂ :=
  weberFunction ((g ^ 2 : ℝ) * I + 1) (sweepPhase * t)

private theorem re_order_one (g : ℝ) : ((g ^ 2 : ℝ) * I + 1 : ℂ).re = 1 := by
  rw [add_re, re_ofReal_mul, I_re, mul_zero, zero_add, one_re]

private theorem re_order_two (g : ℝ) : ((g ^ 2 : ℝ) * I + 1 + 1 : ℂ).re = 2 := by
  rw [add_re, re_order_one, one_re]
  norm_num

/-- **The integrals solve the equations of the sweep.** -/
theorem isSweepSolution_sweep {g : ℝ} (hg : g ≠ 0) :
    IsSweepSolution g (sweepFirst g) (sweepSecond g) := by
  set s : ℂ := (g ^ 2 : ℝ) * I with hs
  have h1 : 0 < (s + 1).re := by rw [hs, re_order_one]; exact one_pos
  have h2 : 0 < (s + 1 + 1).re := by rw [hs, re_order_two]; exact two_pos
  have hg' : (g : ℂ) ≠ 0 := ofReal_ne_zero.2 hg
  have hω := sweepPhase_ne_zero
  have hd : ∀ (f : ℂ → ℂ) (f' : ℂ) (t : ℝ), HasDerivAt f f' (sweepPhase * t) →
      HasDerivAt (fun t : ℝ => f (sweepPhase * t)) (f' * sweepPhase) t := fun f f' t hf => by
    have h := hf.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).const_mul sweepPhase)
    rw [mul_one] at h
    exact h.comp_ofReal
  have hrec : ∀ z, weberFunction (s + 1 + 1 + 1) z
      = (s + 1) * weberFunction (s + 1) z - z * weberFunction (s + 1 + 1) z := fun z => by
    have h := mul_gaussianMellin h1 z
    have e1 : s + 1 + 2 = s + 1 + 1 + 1 := by ring
    rw [e1] at h
    simp only [weberFunction]
    linear_combination (-cexp (-(z ^ 2 / 4))) * h
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have hV : HasDerivAt (fun z => weberFunction (s + 1 + 1) z + z * weberFunction (s + 1) z)
        (-(sweepPhase * t / 2) * (weberFunction (s + 1 + 1) (sweepPhase * t)
          + sweepPhase * t * weberFunction (s + 1) (sweepPhase * t))
          - s * weberFunction (s + 1) (sweepPhase * t)) (sweepPhase * t) := by
      refine ((hasDerivAt_weberFunction h2 _).add
        ((hasDerivAt_id _).mul (hasDerivAt_weberFunction h1 _))).congr_deriv ?_
      simp only [hrec]
      ring
    refine ((hd _ _ t hV).const_mul (sweepPhase * g)⁻¹).congr_deriv ?_
    have hsg : s = (g : ℂ) * g * I := by
      rw [hs]
      push_cast
      ring
    simp only [sweepFirst, sweepSecond, ← hs]
    field_simp
    rw [hsg, ← sweepPhase_mul_self]
    ring
  · refine (hd _ _ t (hasDerivAt_weberFunction h1 _)).congr_deriv ?_
    simp only [sweepFirst, sweepSecond, ← hs, conj_ofReal]
    field_simp
    rw [← sweepPhase_mul_self]
    ring

/-- **The solution `φ` ends in the first state**: `φ₂ → 0` for `t → ∞`. -/
theorem tendsto_sweepSecond (g : ℝ) : Tendsto (sweepSecond g) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t => (sweepPhase.re)⁻¹ * t⁻¹) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul (sweepPhase.re)⁻¹)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hz : 0 < (sweepPhase * t).re := by
    rw [re_mul_ofReal]
    exact mul_pos sweepPhase_re_pos ht
  have he : ‖cexp (-((sweepPhase * t) ^ 2 / 4))‖ = 1 := by
    have h : -((sweepPhase * t) ^ 2 / 4) = (-(t ^ 2 / 4) : ℝ) * I := by
      rw [mul_pow, pow_two sweepPhase, sweepPhase_mul_self]
      push_cast
      ring
    rw [h, norm_exp_ofReal_mul_I]
  rw [sweepSecond, weberFunction, norm_mul, he, one_mul]
  refine (norm_gaussianMellin_le (re_order_one g) hz).trans_eq ?_
  rw [re_mul_ofReal, one_div, mul_inv]

/-- `|φ₂(0)|² = π / (2 cosh(π g² / 2))`. -/
theorem norm_sweepSecond_zero_sq (g : ℝ) :
    ‖sweepSecond g 0‖ ^ 2 = Real.pi / (2 * Real.cosh (Real.pi * g ^ 2 / 2)) := by
  have h1 : 0 < ((g ^ 2 : ℝ) * I + 1 : ℂ).re := by rw [re_order_one]; exact one_pos
  have hG : ((g ^ 2 : ℝ) * I + 1 : ℂ) / 2 = 1 / 2 + (g ^ 2 / 2 : ℝ) * I := by
    push_cast
    ring
  have h2 : ‖(2 : ℂ) ^ (((g ^ 2 : ℝ) * I + 1) / 2 - 1)‖ ^ 2 = 2⁻¹ := by
    have h := norm_cpow_eq_rpow_re_of_pos two_pos (((g ^ 2 : ℝ) * I + 1) / 2 - 1)
    rw [ofReal_ofNat] at h
    have hr : (((g ^ 2 : ℝ) * I + 1 : ℂ) / 2 - 1).re = -(1 / 2) := by
      rw [sub_re, div_ofNat_re, re_order_one, one_re]
      norm_num
    rw [h, hr, ← Real.rpow_mul_natCast zero_le_two]
    norm_num [Real.rpow_neg_one]
  have h0 : weberFunction ((g ^ 2 : ℝ) * I + 1) 0 = gaussianMellin ((g ^ 2 : ℝ) * I + 1) 0 := by
    rw [weberFunction, zero_pow two_ne_zero, zero_div, neg_zero, Complex.exp_zero, one_mul]
  rw [sweepSecond, ofReal_zero, mul_zero, h0, gaussianMellin_zero h1, norm_mul, mul_pow, h2, hG,
    norm_Gamma_half_add_mul_I_sq, mul_div_assoc']
  ring_nf

/-- `|φ₁(0)|² = π / (2 sinh(π g² / 2))`. -/
theorem norm_sweepFirst_zero_sq {g : ℝ} (hg : g ≠ 0) :
    ‖sweepFirst g 0‖ ^ 2 = Real.pi / (2 * Real.sinh (Real.pi * g ^ 2 / 2)) := by
  have h2 : 0 < ((g ^ 2 : ℝ) * I + 1 + 1 : ℂ).re := by rw [re_order_two]; exact two_pos
  have hG : ((g ^ 2 : ℝ) * I + 1 + 1 : ℂ) / 2 = 1 + (g ^ 2 / 2 : ℝ) * I := by
    push_cast
    ring
  have hp : ‖(2 : ℂ) ^ (((g ^ 2 : ℝ) * I + 1 + 1) / 2 - 1)‖ = 1 := by
    have h := norm_cpow_eq_rpow_re_of_pos two_pos (((g ^ 2 : ℝ) * I + 1 + 1) / 2 - 1)
    rw [ofReal_ofNat] at h
    have hr : (((g ^ 2 : ℝ) * I + 1 + 1 : ℂ) / 2 - 1).re = 0 := by
      rw [sub_re, div_ofNat_re, re_order_two, one_re]
      norm_num
    rw [h, hr, Real.rpow_zero]
  have h0 : ∀ s, weberFunction s 0 = gaussianMellin s 0 := fun s => by
    rw [weberFunction, zero_pow two_ne_zero, zero_div, neg_zero, Complex.exp_zero, one_mul]
  have hx : g ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hg) two_ne_zero
  rw [sweepFirst, ofReal_zero, mul_zero, zero_mul, add_zero, h0, gaussianMellin_zero h2,
    norm_mul, norm_mul, hp, one_mul, norm_inv, norm_mul, norm_sweepPhase, one_mul, mul_pow, hG,
    norm_Gamma_one_add_mul_I_sq hx, norm_real, inv_pow, Real.norm_eq_abs, sq_abs,
    ← mul_div_assoc]
  field_simp

end PhysicsMath.QuantumMechanics.LandauZener
