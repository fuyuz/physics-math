module

public import PhysicsMath.Mathematics.ScaleHardy
public import PhysicsMath.PlasmaPhysics.Confinement.Pinches

/-!
# Field lines, resonant surfaces and Suydam's condition

The field lines of a straight pinch are helices on the cylinders `r = const`. In a column that is
periodic along the axis with the period `2πR` a line returns to its start after `m` periods and `n`
turns around the axis iff the **safety factor** `q = r B_z/(R B_θ)` equals `m/n`. The phase
`mθ - nz/R` of a helical disturbance is then constant along the line (`k·B = 0`), so that the
disturbance does not bend the field there. Near such a surface the pressure gradient competes with
the change of `q` from surface to surface. Suydam's necessary condition for stability is
`r B_z² (q'/q)² + 8 p' ≥ 0`.

## Physical assumptions
The pinches of `Pinches.lean`. **An input that is not derived here**: for a displacement localized
near a resonant surface the potential energy is, up to a positive factor,
`∫ (x² ξ'(x)² - D ξ(x)²) dx` with `x` the distance from the surface and
`D = -2 p' q²/(r B_z² q'²)` (Suydam 1958). `isSuydam_iff_localForm_nonneg` is a statement about this
form; that the form follows from `potentialEnergy` is not proved.

## Main definitions
- `helicalLine f g r θ₀ z₀`, `safetyFactor f g R`
- `suydamParameter r Bz p' q q'`

## Main results
- `isFieldLine_helicalLine`
- `exists_line_closes_iff`: **a line closes after `m` periods iff `q = m/n`**
- `helical_phase_const_iff`: a helical phase is constant along the line iff `q = m/n`
- `suydamParameter_le_iff`: `D ≤ ¼` iff `r B_z² (q'/q)² + 8 p' ≥ 0`
- `isSuydam_iff_localForm_nonneg`: the local form is nonnegative iff Suydam's condition holds

## Not covered
- The derivation of the local form, the Mercier criterion of toroidal devices, shear of the field
  at a boundary (Kruskal and Shafranov's limit `q(a) > 1`).

## References
- B. R. Suydam, *Stability of a linear pinch*, J. Nucl. Energy **7**, 275 (1958)
-/

@[expose] public section

open Matrix MeasureTheory PhysicsMath.Mathematics
open scoped ContDiff Real

namespace PhysicsMath.PlasmaPhysics

/-- The helix on the cylinder of radius `r` along which `θ` advances by `f(r²)` and `z` by `g(r²)`
per unit of the parameter. -/
noncomputable def helicalLine (f g : ℝ → ℝ) (r θ₀ z₀ : ℝ) (s : ℝ) : Fin 3 → ℝ :=
  ![r * Real.cos (θ₀ + f (r ^ 2) * s), r * Real.sin (θ₀ + f (r ^ 2) * s), z₀ + g (r ^ 2) * s]

/-- The **safety factor** `q = r B_z/(R B_θ) = g/(R f)` of the surface of radius `r`. -/
noncomputable def safetyFactor (f g : ℝ → ℝ) (R r : ℝ) : ℝ := g (r ^ 2) / (R * f (r ^ 2))

variable {f g : ℝ → ℝ} {r R θ₀ z₀ : ℝ}

/-- These helices are the field lines of the pinch. -/
theorem isFieldLine_helicalLine (f g : ℝ → ℝ) (r θ₀ z₀ : ℝ) :
    IsFieldLine (pinchField f g) (helicalLine f g r θ₀ z₀) := by
  intro s
  have hr : radSq (helicalLine f g r θ₀ z₀ s) = r ^ 2 := by
    show (r * Real.cos (θ₀ + f (r ^ 2) * s)) ^ 2 + (r * Real.sin (θ₀ + f (r ^ 2) * s)) ^ 2 = r ^ 2
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (θ₀ + f (r ^ 2) * s)
  have hθ : HasDerivAt (fun s => θ₀ + f (r ^ 2) * s) (f (r ^ 2)) s :=
    (((hasDerivAt_id' s).const_mul (f (r ^ 2))).const_add θ₀).congr_deriv (mul_one _)
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · refine (hθ.cos.const_mul r).congr_deriv ?_
    simp only [pinchField, Fin.zero_eta, Matrix.cons_val, hr]
    simp only [helicalLine, Matrix.cons_val]
    ring
  · refine (hθ.sin.const_mul r).congr_deriv ?_
    simp only [pinchField, Fin.mk_one, Matrix.cons_val, hr]
    simp only [helicalLine, Matrix.cons_val]
    ring
  · refine (((hasDerivAt_id' s).const_mul (g (r ^ 2))).const_add z₀).congr_deriv ?_
    simp only [pinchField, hr, Fin.reduceFinMk, Matrix.cons_val, mul_one]

/-- **A field line closes after `m` periods and `n` turns iff `q = m/n`**: there is a parameter at
which `θ` has advanced by `2πn` and `z` by `2πRm`. -/
theorem exists_line_closes_iff (hf : f (r ^ 2) ≠ 0) (hR : R ≠ 0) {m n : ℤ} (hn : n ≠ 0) :
    (∃ s, helicalLine f g r θ₀ z₀ s 2 = z₀ + 2 * π * R * m ∧ f (r ^ 2) * s = 2 * π * n)
      ↔ safetyFactor f g R r = m / n := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hz : ∀ s, helicalLine f g r θ₀ z₀ s 2 = z₀ + g (r ^ 2) * s := fun s => rfl
  simp only [hz, add_right_inj]
  rw [safetyFactor, div_eq_div_iff (mul_ne_zero hR hf) hn']
  constructor
  · rintro ⟨s, h1, h2⟩
    refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
    linear_combination f (r ^ 2) * h1 - g (r ^ 2) * h2
  · intro h
    refine ⟨2 * π * n / f (r ^ 2), ?_, mul_div_cancel₀ _ hf⟩
    rw [mul_div_assoc', div_eq_iff hf]
    linear_combination 2 * π * h

/-- **Resonance**, `k·B = 0`: the phase `mθ - nz/R` of a helical disturbance, with the mode number
`m` around the axis and `n` along it, is constant along the field lines of a surface iff
`q = m/n`. -/
theorem helical_phase_const_iff (hf : f (r ^ 2) ≠ 0) (hR : R ≠ 0) {m n : ℤ} (hn : n ≠ 0) :
    (∀ s, m * (θ₀ + f (r ^ 2) * s) - n * (helicalLine f g r θ₀ z₀ s 2) / R
        = m * θ₀ - n * z₀ / R)
      ↔ safetyFactor f g R r = m / n := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hz : ∀ s, helicalLine f g r θ₀ z₀ s 2 = z₀ + g (r ^ 2) * s := fun s => rfl
  have e : ∀ s, m * (θ₀ + f (r ^ 2) * s) - n * (helicalLine f g r θ₀ z₀ s 2) / R
      = m * θ₀ - n * z₀ / R + s * (m * f (r ^ 2) - n * g (r ^ 2) / R) := by
    intro s
    rw [hz]
    ring
  simp only [e, add_eq_left]
  rw [safetyFactor, div_eq_div_iff (mul_ne_zero hR hf) hn']
  constructor
  · intro h
    have h1 := h 1
    rw [one_mul, sub_eq_zero, eq_div_iff hR] at h1
    linear_combination -h1
  · intro h s
    have : m * f (r ^ 2) - n * g (r ^ 2) / R = 0 := by
      rw [sub_eq_zero, eq_div_iff hR]
      linear_combination -h
    rw [this, mul_zero]

/-! ### Suydam's condition -/

/-- The coefficient `D = -2 p' q²/(r B_z² q'²)` of the local energy at a resonant surface. -/
noncomputable def suydamParameter (r Bz p' q q' : ℝ) : ℝ :=
  -(2 * p' * q ^ 2) / (r * Bz ^ 2 * q' ^ 2)

/-- `D ≤ ¼` is Suydam's condition `r B_z² (q'/q)² + 8 p' ≥ 0`. -/
theorem suydamParameter_le_iff {r Bz p' q q' : ℝ} (hr : 0 < r) (hBz : Bz ≠ 0) (hq : q ≠ 0)
    (hq' : q' ≠ 0) :
    suydamParameter r Bz p' q q' ≤ 1 / 4 ↔ 0 ≤ r * Bz ^ 2 * (q' / q) ^ 2 + 8 * p' := by
  have hd : 0 < r * Bz ^ 2 * q' ^ 2 :=
    mul_pos (mul_pos hr (sq_pos_of_ne_zero hBz)) (sq_pos_of_ne_zero hq')
  have hq2 := sq_pos_of_ne_zero hq
  have e : r * Bz ^ 2 * (q' / q) ^ 2 + 8 * p'
      = (r * Bz ^ 2 * q' ^ 2 + 8 * p' * q ^ 2) / q ^ 2 := by
    field_simp
  rw [e, le_div_iff₀ hq2, zero_mul, suydamParameter, div_le_iff₀ hd]
  constructor
  · intro h
    linear_combination 4 * h
  · intro h
    linear_combination h / 4

/-- **Suydam's criterion for the local energy**: the form `∫ (x² ξ'² - D ξ²)` is nonnegative for all
compactly supported displacements iff `r B_z² (q'/q)² + 8 p' ≥ 0`. -/
theorem isSuydam_iff_localForm_nonneg {r Bz p' q q' : ℝ} (hr : 0 < r) (hBz : Bz ≠ 0) (hq : q ≠ 0)
    (hq' : q' ≠ 0) :
    (∀ ξ : ℝ → ℝ, ContDiff ℝ 1 ξ → HasCompactSupport ξ →
        suydamParameter r Bz p' q q' * ∫ x, ξ x ^ 2 ≤ ∫ x, x ^ 2 * deriv ξ x ^ 2)
      ↔ 0 ≤ r * Bz ^ 2 * (q' / q) ^ 2 + 8 * p' := by
  rw [hardy_form_nonneg_iff, suydamParameter_le_iff hr hBz hq hq']

end PhysicsMath.PlasmaPhysics
