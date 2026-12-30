module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.CrossProductCalculus
public import PhysicsMath.Mathematics.Tanhc

/-!
# Unit vectors in Mercator coordinates

The unit vector `(cos ψ / cosh u, sin ψ / cosh u, tanh u)` with the azimuth `ψ`; `u = ±∞` are the
two poles. The explicit solutions for a moment in an axial field and the profiles of domain walls
have this form. Pure geometry; no physical assumption is used.

## Main definitions
- `sphereProfile u ψ`

## Main results
- `hasDerivAt_sphereProfile`
- `eq_sphereProfile_of_unit`: every unit vector but the poles has this form
-/

@[expose] public section

open Real Matrix PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The unit vector `(cos ψ / cosh u, sin ψ / cosh u, tanh u)`. -/
noncomputable def sphereProfile (u ψ : ℝ) : Fin 3 → ℝ :=
  ![cos ψ / cosh u, sin ψ / cosh u, Real.tanh u]

/-- The derivative of `sphereProfile u ψ` with respect to `u`. -/
noncomputable def sphereProfileDu (u ψ : ℝ) : Fin 3 → ℝ :=
  ![-(Real.tanh u * cos ψ / cosh u), -(Real.tanh u * sin ψ / cosh u), 1 / cosh u ^ 2]

/-- The derivative of `sphereProfile u ψ` with respect to `ψ`. -/
noncomputable def sphereProfileDpsi (u ψ : ℝ) : Fin 3 → ℝ :=
  ![-(sin ψ / cosh u), cos ψ / cosh u, 0]

theorem sphereProfile_dotProduct_self (u ψ : ℝ) :
    sphereProfile u ψ ⬝ᵥ sphereProfile u ψ = 1 := by
  have hc := (cosh_pos u).ne'
  simp only [sphereProfile, dotProduct, Fin.sum_univ_three, cons_val, tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination sin_sq_add_cos_sq ψ - cosh_sq_sub_sinh_sq u

theorem hasDerivAt_sphereProfile {u ψ : ℝ → ℝ} {u' ψ' t : ℝ} (hu : HasDerivAt u u' t)
    (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun t => sphereProfile (u t) (ψ t))
      (u' • sphereProfileDu (u t) (ψ t) + ψ' • sphereProfileDpsi (u t) (ψ t)) t := by
  have hc := (cosh_pos (u t)).ne'
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;>
    simp only [sphereProfile, sphereProfileDu, sphereProfileDpsi, Fin.reduceFinMk, cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · refine (hψ.cos.div hu.cosh hc).congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · refine (hψ.sin.div hu.cosh hc).congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · exact ((hasDerivAt_tanh (u t)).comp t hu).congr_deriv (by ring)

/-- A unit vector whose third component is `tanh u` has this form. -/
theorem eq_sphereProfile_of_unit {m : Fin 3 → ℝ} (hm : m ⬝ᵥ m = 1) {u : ℝ}
    (hu : m 2 = Real.tanh u) : ∃ ψ, m = sphereProfile u ψ := by
  have hc := (cosh_pos u).ne'
  set w : ℂ := ⟨m 0 * cosh u, m 1 * cosh u⟩ with hw
  have h1 : (m 0 * cosh u) ^ 2 + (m 1 * cosh u) ^ 2 = 1 := by
    have h2 : (m 2 * cosh u) = sinh u := by
      rw [hu, tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hc]
    simp only [dotProduct, Fin.sum_univ_three] at hm
    linear_combination cosh u ^ 2 * hm + cosh_sq_sub_sinh_sq u - (m 2 * cosh u + sinh u) * h2
  have hn : ‖w‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, hw]
    simp only
    rw [← sq, ← sq, h1, sqrt_one]
  have hw0 : w ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact one_ne_zero
  refine ⟨w.arg, funext fun i => ?_⟩
  fin_cases i <;> simp only [sphereProfile, Fin.reduceFinMk, cons_val]
  · rw [Complex.cos_arg hw0, hn, div_one, hw, mul_div_cancel_right₀ _ hc]
  · rw [Complex.sin_arg, hn, div_one, hw, mul_div_cancel_right₀ _ hc]
  · exact hu

end PhysicsMath.CondensedMatter.Micromagnetism
