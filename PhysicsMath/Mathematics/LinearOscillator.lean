module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The equation `y'' + μ y = 0`

The two solutions with initial values `(1, 0)` and `(0, 1)`, for every real `μ`, and the proof that
every solution is a combination of them. Pure analysis; no physical assumption is used.

## Main results
- `eq_cosMode_add_sinMode`
-/

@[expose] public section

open Real
open scoped ContDiff

namespace PhysicsMath.Mathematics

/-- The solution of `y'' + μ y = 0` with `y 0 = 1`, `y' 0 = 0`: `cos √μ t` for `μ > 0`,
`cosh √(-μ) t` for `μ < 0` and `1` for `μ = 0`. -/
noncomputable def cosMode (μ t : ℝ) : ℝ :=
  if 0 < μ then cos (√μ * t) else if μ < 0 then cosh (√(-μ) * t) else 1

/-- The solution of `y'' + μ y = 0` with `y 0 = 0`, `y' 0 = 1`: `sin √μ t / √μ` for `μ > 0`,
`sinh √(-μ) t / √(-μ)` for `μ < 0` and `t` for `μ = 0`. -/
noncomputable def sinMode (μ t : ℝ) : ℝ :=
  if 0 < μ then sin (√μ * t) / √μ else if μ < 0 then sinh (√(-μ) * t) / √(-μ) else t

variable {μ : ℝ}

theorem cosMode_of_pos (h : 0 < μ) : cosMode μ = fun t => cos (√μ * t) :=
  funext fun _ => ite_eq_left h

theorem sinMode_of_pos (h : 0 < μ) : sinMode μ = fun t => sin (√μ * t) / √μ :=
  funext fun _ => ite_eq_left h

theorem cosMode_of_neg (h : μ < 0) : cosMode μ = fun t => cosh (√(-μ) * t) :=
  funext fun _ => by rw [cosMode, ite_eq_right h.not_gt, ite_eq_left h]

theorem sinMode_of_neg (h : μ < 0) : sinMode μ = fun t => sinh (√(-μ) * t) / √(-μ) :=
  funext fun _ => by rw [sinMode, ite_eq_right h.not_gt, ite_eq_left h]

@[simp]
theorem cosMode_zero_param : cosMode 0 = fun _ => 1 :=
  funext fun _ => by simp [cosMode]

@[simp]
theorem sinMode_zero_param : sinMode 0 = fun t => t :=
  funext fun _ => by simp [sinMode]

@[simp]
theorem cosMode_zero_time : cosMode μ 0 = 1 := by
  unfold cosMode
  split_ifs <;> simp

@[simp]
theorem sinMode_zero_time : sinMode μ 0 = 0 := by
  unfold sinMode
  split_ifs <;> simp

theorem hasDerivAt_sinMode (μ t : ℝ) : HasDerivAt (sinMode μ) (cosMode μ t) t := by
  rcases lt_trichotomy μ 0 with h | rfl | h
  · have hk : √(-μ) ≠ 0 := (sqrt_pos.2 (neg_pos.2 h)).ne'
    rw [sinMode_of_neg h, cosMode_of_neg h]
    have := (((hasDerivAt_id t).const_mul √(-μ)).sinh).div_const √(-μ)
    simpa [hk] using this
  · simpa using hasDerivAt_id' t
  · have hk : √μ ≠ 0 := (sqrt_pos.2 h).ne'
    rw [sinMode_of_pos h, cosMode_of_pos h]
    have := (((hasDerivAt_id t).const_mul √μ).sin).div_const √μ
    simpa [hk] using this

theorem hasDerivAt_cosMode (μ t : ℝ) : HasDerivAt (cosMode μ) (-μ * sinMode μ t) t := by
  rcases lt_trichotomy μ 0 with h | rfl | h
  · have hk : √(-μ) ≠ 0 := (sqrt_pos.2 (neg_pos.2 h)).ne'
    have hsq : √(-μ) ^ 2 = -μ := sq_sqrt (neg_pos.2 h).le
    rw [sinMode_of_neg h, cosMode_of_neg h]
    refine (((hasDerivAt_id t).const_mul √(-μ)).cosh).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
    rw [hsq]
    ring
  · simpa using hasDerivAt_const t (1 : ℝ)
  · have hk : √μ ≠ 0 := (sqrt_pos.2 h).ne'
    have hsq : √μ ^ 2 = μ := sq_sqrt h.le
    rw [sinMode_of_pos h, cosMode_of_pos h]
    refine (((hasDerivAt_id t).const_mul √μ).cos).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
    rw [hsq]
    ring

theorem contDiff_cosMode (μ : ℝ) : ContDiff ℝ 2 (cosMode μ) := by
  rcases lt_trichotomy μ 0 with h | rfl | h
  · rw [cosMode_of_neg h]; fun_prop
  · rw [cosMode_zero_param]; fun_prop
  · rw [cosMode_of_pos h]; fun_prop

theorem contDiff_sinMode (μ : ℝ) : ContDiff ℝ 2 (sinMode μ) := by
  rcases lt_trichotomy μ 0 with h | rfl | h
  · rw [sinMode_of_neg h]; fun_prop
  · rw [sinMode_zero_param]; fun_prop
  · rw [sinMode_of_pos h]; fun_prop

theorem deriv_sinMode (μ : ℝ) : deriv (sinMode μ) = cosMode μ :=
  funext fun t => (hasDerivAt_sinMode μ t).deriv

theorem deriv_cosMode (μ : ℝ) : deriv (cosMode μ) = fun t => -μ * sinMode μ t :=
  funext fun t => (hasDerivAt_cosMode μ t).deriv

/-- `C² + μ S² = 1`. -/
theorem cosMode_sq_add (μ t : ℝ) : cosMode μ t ^ 2 + μ * sinMode μ t ^ 2 = 1 := by
  have hd : ∀ s, HasDerivAt (fun s => cosMode μ s ^ 2 + μ * sinMode μ s ^ 2) 0 s := fun s => by
    refine (((hasDerivAt_cosMode μ s).pow 2).add
      (((hasDerivAt_sinMode μ s).pow 2).const_mul μ)).congr_deriv ?_
    push_cast
    ring
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa using this

/-- **Every solution of `y'' + μ y = 0`** is `y 0 · C + y' 0 · S`. Here `v = y'`. -/
theorem eq_cosMode_add_sinMode {y v : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (-μ * y t) t) (t : ℝ) :
    y t = y 0 * cosMode μ t + v 0 * sinMode μ t := by
  set w : ℝ → ℝ := fun t => y t - (y 0 * cosMode μ t + v 0 * sinMode μ t) with hw
  set u : ℝ → ℝ := fun t => v t - (y 0 * (-μ * sinMode μ t) + v 0 * cosMode μ t) with hu
  have hwd : ∀ s, HasDerivAt w (u s) s := fun s =>
    (hy s).sub (((hasDerivAt_cosMode μ s).const_mul _).add ((hasDerivAt_sinMode μ s).const_mul _))
  have hud : ∀ s, HasDerivAt u (-μ * w s) s := fun s => by
    refine ((hv s).sub ((((hasDerivAt_sinMode μ s).const_mul (-μ)).const_mul _).add
      ((hasDerivAt_cosMode μ s).const_mul _))).congr_deriv ?_
    simp only [hw]
    ring
  -- two first integrals, which vanish at time `0`
  have hconst : ∀ f : ℝ → ℝ, (∀ s, HasDerivAt f 0 s) → f 0 = 0 → f t = 0 := fun f hf h0 => by
    rw [is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0,
      h0]
  have h1 : u t * cosMode μ t + μ * w t * sinMode μ t = 0 := by
    refine hconst (fun s => u s * cosMode μ s + μ * w s * sinMode μ s) (fun s => ?_) ?_
    · refine (((hud s).mul (hasDerivAt_cosMode μ s)).add
        (((hwd s).const_mul μ).mul (hasDerivAt_sinMode μ s))).congr_deriv ?_
      ring
    · simp [hu, hw]
  have h2 : u t * sinMode μ t - w t * cosMode μ t = 0 := by
    refine hconst (fun s => u s * sinMode μ s - w s * cosMode μ s) (fun s => ?_) ?_
    · refine (((hud s).mul (hasDerivAt_sinMode μ s)).sub
        ((hwd s).mul (hasDerivAt_cosMode μ s))).congr_deriv ?_
      ring
    · simp [hu, hw]
  have : w t = 0 := by
    linear_combination (-(w t)) * cosMode_sq_add μ t + sinMode μ t * h1 - cosMode μ t * h2
  exact sub_eq_zero.1 this

end PhysicsMath.Mathematics
