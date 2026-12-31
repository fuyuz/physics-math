module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Combinations of a cosine and a sine, and the absolute value of a function with a simple zero

The largest value of `a cos x + b sin x` is `√(a² + b²)`, and `|g|` is not differentiable where `g`
vanishes with a derivative that is not zero. Pure analysis; no physical assumption is used.

## Main results
- `isGreatest_cos_sin_combination`
- `not_differentiableAt_abs_of_hasDerivAt`
-/

@[expose] public section

open Real Asymptotics

namespace PhysicsMath.Mathematics

/-- The largest value of `a cos x + b sin x` is `√(a² + b²)`. -/
theorem isGreatest_cos_sin_combination (a b : ℝ) :
    IsGreatest (Set.range fun x => a * cos x + b * sin x) √(a ^ 2 + b ^ 2) := by
  constructor
  · set z : ℂ := ⟨a, b⟩ with hz
    have hn : ‖z‖ = √(a ^ 2 + b ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, pow_two, pow_two]
    have ha : ‖z‖ * cos z.arg = a := Complex.norm_mul_cos_arg z
    have hb : ‖z‖ * sin z.arg = b := Complex.norm_mul_sin_arg z
    refine ⟨z.arg, ?_⟩
    have h : a * cos z.arg + b * sin z.arg
        = ‖z‖ * (cos z.arg ^ 2 + sin z.arg ^ 2) := by
      linear_combination (-cos z.arg) * ha - sin z.arg * hb
    simp only [h, cos_sq_add_sin_sq, mul_one, hn]
  · rintro _ ⟨x, rfl⟩
    refine le_sqrt_of_sq_le ?_
    have h : (a ^ 2 + b ^ 2) * (cos x ^ 2 + sin x ^ 2)
        = (a * cos x + b * sin x) ^ 2 + (a * sin x - b * cos x) ^ 2 := by ring
    rw [cos_sq_add_sin_sq, mul_one] at h
    rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- `|g|` has a kink at a simple zero of `g`. -/
theorem not_differentiableAt_abs_of_hasDerivAt {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x)
    (h0 : g x = 0) (h' : g' ≠ 0) : ¬DifferentiableAt ℝ (fun y => |g y|) x := by
  intro hd
  have hmin : IsLocalMin (fun y => |g y|) x :=
    Filter.Eventually.of_forall fun y => by simp [h0]
  have h := hd.hasDerivAt
  rw [hmin.deriv_eq_zero, hasDerivAt_iff_isLittleO] at h
  simp only [h0, abs_zero, sub_zero, smul_zero] at h
  have h2 : HasDerivAt g 0 x := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [h0, sub_zero, smul_zero]
    have h3 : (fun y => ‖g y‖) =o[nhds x] fun y => y - x := by simpa only [norm_eq_abs] using h
    exact h3.of_norm_left
  exact h' (hg.unique h2)

end PhysicsMath.Mathematics
