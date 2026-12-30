module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The function `4 arctan (f/g)`

Its sine, cosine and first two derivatives. Pure analysis; no physical assumption is used.

## Main results
- `sin_four_arctan`, `one_sub_cos_four_arctan`
- `hasDerivAt_four_arctan_div`, `hasDerivAt_deriv_four_arctan_div`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

/-- `sin (4 arctan h) = 4h(1 - h²)/(1 + h²)²`. -/
theorem sin_four_arctan (h : ℝ) :
    sin (4 * arctan h) = 4 * h * (1 - h ^ 2) / (1 + h ^ 2) ^ 2 := by
  have h1 : (0 : ℝ) < 1 + h ^ 2 := by positivity
  have h2 : √(1 + h ^ 2) ^ 2 = 1 + h ^ 2 := sq_sqrt h1.le
  have h3 : √(1 + h ^ 2) ≠ 0 := (sqrt_pos.2 h1).ne'
  have hs : sin (2 * arctan h) = 2 * h / (1 + h ^ 2) := by
    rw [sin_two_mul, sin_arctan, cos_arctan]
    field_simp
    rw [h2]
  have hc : cos (2 * arctan h) = (1 - h ^ 2) / (1 + h ^ 2) := by
    rw [cos_two_mul, cos_arctan, div_pow, h2]
    field_simp
    ring
  rw [show 4 * arctan h = 2 * (2 * arctan h) by ring, sin_two_mul, hs, hc]
  field_simp
  ring

/-- `1 - cos (4 arctan h) = 8h²/(1 + h²)²`. -/
theorem one_sub_cos_four_arctan (h : ℝ) :
    1 - cos (4 * arctan h) = 8 * h ^ 2 / (1 + h ^ 2) ^ 2 := by
  have h1 : (0 : ℝ) < 1 + h ^ 2 := by positivity
  have h2 : √(1 + h ^ 2) ^ 2 = 1 + h ^ 2 := sq_sqrt h1.le
  have h3 : √(1 + h ^ 2) ≠ 0 := (sqrt_pos.2 h1).ne'
  have hs : sin (2 * arctan h) = 2 * h / (1 + h ^ 2) := by
    rw [sin_two_mul, sin_arctan, cos_arctan]
    field_simp
    rw [h2]
  rw [show 4 * arctan h = 2 * (2 * arctan h) by ring, cos_two_mul, cos_sq', hs]
  field_simp
  ring

/-- `∂ (4 arctan (f/g)) = 4 (f' g - f g')/(f² + g²)`. -/
theorem hasDerivAt_four_arctan_div {f g : ℝ → ℝ} {f' g' s : ℝ} (hf : HasDerivAt f f' s)
    (hg : HasDerivAt g g' s) (h0 : g s ≠ 0) :
    HasDerivAt (fun r => 4 * arctan (f r / g r))
      (4 * ((f' * g s - f s * g') / (f s ^ 2 + g s ^ 2))) s := by
  have h1 : f s ^ 2 + g s ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)).ne'
  refine (((hf.div hg h0).arctan).const_mul 4).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

/-- `∂² (4 arctan (f/g))`. -/
theorem hasDerivAt_deriv_four_arctan_div {f g f' g' : ℝ → ℝ} {f'' g'' s : ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hg : ∀ r, HasDerivAt g (g' r) r) (h0 : ∀ r, g r ≠ 0)
    (hf' : HasDerivAt f' f'' s) (hg' : HasDerivAt g' g'' s) :
    HasDerivAt (deriv fun r => 4 * arctan (f r / g r))
      (4 * (((f'' * g s - f s * g'') * (f s ^ 2 + g s ^ 2)
        - (f' s * g s - f s * g' s) * (2 * (f s * f' s + g s * g' s)))
          / (f s ^ 2 + g s ^ 2) ^ 2)) s := by
  have h1 : f s ^ 2 + g s ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero (h0 s))).ne'
  have hd : (deriv fun r => 4 * arctan (f r / g r))
      = fun r => 4 * ((f' r * g r - f r * g' r) / (f r ^ 2 + g r ^ 2)) :=
    funext fun r => (hasDerivAt_four_arctan_div (hf r) (hg r) (h0 r)).deriv
  rw [hd]
  have hN := (hf'.mul (hg s)).sub ((hf s).mul hg')
  have hD := ((hf s).fun_pow 2).add ((hg s).fun_pow 2)
  refine ((hN.div hD h1).const_mul 4).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  push_cast
  ring

theorem hasDerivAt_sinh_mul (a k x : ℝ) :
    HasDerivAt (fun y => a * sinh (k * y)) (a * k * cosh (k * x)) x := by
  refine ((((hasDerivAt_id x).const_mul k).sinh).const_mul a).congr_deriv ?_
  simp only [id]
  ring

theorem hasDerivAt_cosh_mul (a k x : ℝ) :
    HasDerivAt (fun y => a * cosh (k * y)) (a * k * sinh (k * x)) x := by
  refine ((((hasDerivAt_id x).const_mul k).cosh).const_mul a).congr_deriv ?_
  simp only [id]
  ring

theorem hasDerivAt_sin_mul (a k x : ℝ) :
    HasDerivAt (fun y => a * sin (k * y)) (a * k * cos (k * x)) x := by
  refine ((((hasDerivAt_id x).const_mul k).sin).const_mul a).congr_deriv ?_
  simp only [id]
  ring

theorem hasDerivAt_cos_mul (a k x : ℝ) :
    HasDerivAt (fun y => a * cos (k * y)) (-(a * k) * sin (k * x)) x := by
  refine ((((hasDerivAt_id x).const_mul k).cos).const_mul a).congr_deriv ?_
  simp only [id]
  ring

end PhysicsMath.Mathematics
