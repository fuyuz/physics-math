module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The exponential mean of a sine

`∫₀^∞ (ds/τ) e^{-s/τ} sin ωs = x/(1 + x²)` with `x = ωτ`, and `x/(1 + x²)` decreases for `x ≥ 1`.
Pure analysis; no physical assumption is used.

## Main results
- `integral_exp_div_mul_sin`
- `strictAntiOn_div_one_add_sq`
-/

@[expose] public section

open MeasureTheory Set Real

namespace PhysicsMath.Mathematics

/-- `∫₀^∞ (ds/τ) e^{-s/τ} sin ωs = ωτ/(1 + ω²τ²)`. -/
theorem integral_exp_div_mul_sin {τ : ℝ} (hτ : 0 < τ) (ω : ℝ) :
    ∫ s in Ioi (0 : ℝ), exp (-s / τ) / τ * sin (ω * s) = ω * τ / (1 + (ω * τ) ^ 2) := by
  set z : ℂ := -(τ : ℂ)⁻¹ + ω * Complex.I with hz
  have re : z.re < 0 := by
    simpa [hz, ← Complex.ofReal_inv] using inv_pos.2 hτ
  have h := integral_exp_mul_complex_Ioi re 0
  have i := integrableOn_exp_mul_complex_Ioi re 0
  have im : ∀ s : ℝ, (Complex.exp (z * s)).im = exp (-s / τ) * sin (ω * s) := by
    intro s
    have re' : (z * s).re = -s / τ := by
      simp [hz, ← Complex.ofReal_inv]
      ring
    have im' : (z * s).im = ω * s := by
      simp [hz, ← Complex.ofReal_inv]
    rw [Complex.exp_im, re', im']
  have h2 := congrArg Complex.im h
  rw [show (∫ s in Ioi (0 : ℝ), Complex.exp (z * s)).im
      = ∫ s in Ioi (0 : ℝ), (Complex.exp (z * s)).im from (integral_im i).symm] at h2
  simp only [im, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h2
  have value : (-1 / z).im = ω * τ ^ 2 / (1 + (ω * τ) ^ 2) := by
    have zre : z.re = -τ⁻¹ := by simp [hz, ← Complex.ofReal_inv]
    have zim : z.im = ω := by simp [hz, ← Complex.ofReal_inv]
    have h1 : (1 : ℝ) + (ω * τ) ^ 2 ≠ 0 := by positivity
    rw [Complex.div_im, Complex.normSq_apply, zre, zim]
    have := hτ.ne'
    simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_mul, zero_div, Complex.neg_re,
      Complex.one_re, zero_sub]
    field_simp
  rw [value] at h2
  simp only [div_mul_eq_mul_div]
  rw [integral_div, h2]
  have := hτ.ne'
  field_simp

/-- `x/(1 + x²)` decreases for `x ≥ 1`. -/
theorem strictAntiOn_div_one_add_sq : StrictAntiOn (fun x : ℝ => x / (1 + x ^ 2)) (Ici 1) := by
  intro x (hx : 1 ≤ x) y (hy : 1 ≤ y) hxy
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (y - x) * (x * y - 1) :=
    mul_pos (sub_pos.2 hxy) (sub_pos.2 (by nlinarith))
  nlinarith

end PhysicsMath.Mathematics
