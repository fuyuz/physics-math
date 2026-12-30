module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The modulus of the Gamma function on two vertical lines

`|Γ(1/2 + i x)|² = π / cosh(π x)` and `|Γ(1 + i x)|² = π x / sinh(π x)`, from Euler's reflection
formula. Pure analysis; no physical assumption is used.
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- `|Γ(1/2 + i x)|² = π / cosh(π x)`. -/
theorem norm_Gamma_half_add_mul_I_sq (x : ℝ) :
    ‖Gamma (1 / 2 + x * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * x) := by
  have hc : 1 - (1 / 2 + x * I) = conj (1 / 2 + x * I : ℂ) := by
    rw [map_add, map_mul, map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]
    ring
  have h := Gamma_mul_Gamma_one_sub (1 / 2 + x * I)
  have hs : sin (Real.pi * (1 / 2 + x * I)) = cosh (Real.pi * x) := by
    have e : (Real.pi : ℂ) * (1 / 2 + x * I) = Real.pi * x * I + Real.pi / 2 := by ring
    rw [e, sin_add_pi_div_two, cos_mul_I]
  rw [hc, Gamma_conj, mul_conj', hs] at h
  exact_mod_cast h

/-- `|Γ(1 + i x)|² = π x / sinh(π x)`. -/
theorem norm_Gamma_one_add_mul_I_sq {x : ℝ} (hx : x ≠ 0) :
    ‖Gamma (1 + x * I)‖ ^ 2 = Real.pi * x / Real.sinh (Real.pi * x) := by
  have hxI : (x : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hx) I_ne_zero
  have hc : conj (1 + x * I : ℂ) = 1 - x * I := by
    rw [map_add, map_mul, map_one, conj_ofReal, conj_I]
    ring
  have h := Gamma_mul_Gamma_one_sub (x * I)
  have hs : sin (Real.pi * (x * I)) = sinh (Real.pi * x) * I := by
    rw [← mul_assoc, sin_mul_I]
  have h2 : Gamma (1 + x * I) * Gamma (1 - x * I) = Real.pi * x / sinh (Real.pi * x) := by
    rw [add_comm, Gamma_add_one _ hxI, mul_assoc, h, hs, mul_div_assoc',
      mul_right_comm, mul_div_mul_right _ _ I_ne_zero, mul_comm (x : ℂ)]
  rw [← hc, Gamma_conj, mul_conj'] at h2
  exact_mod_cast h2

end PhysicsMath.Mathematics
