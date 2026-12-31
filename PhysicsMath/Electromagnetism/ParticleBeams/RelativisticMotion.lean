module

public import PhysicsMath.Electromagnetism.ChargesInFields.Motion

/-!
# The relativistic motion of a charge in given fields

`x' = v`, `d(γmv)/dt = q (E + v × B)` with `γ = 1/√(1 - v²)` and `|v| < 1`. In a magnetic field
alone the speed is constant, so the motion is that of `Motion.lean` with the mass `γm`.

## Physical assumptions
- **Newton's second law for the relativistic momentum with the Lorentz force**, fields given
  (the field of the particle and its radiation are neglected). It follows from stationary action
  for a potential force (`Relativity/Dynamics/`); for the Lorentz force it is an input here.

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `IsRelativisticChargeMotion q m E B x v`

## Main results
- `IsRelativisticChargeMotion.speed_const`, `IsRelativisticChargeMotion.isChargeMotion`

## References
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open Matrix PhysicsMath.Electromagnetism.Electrostatics
  PhysicsMath.Electromagnetism.ChargesInFields

namespace PhysicsMath.Electromagnetism.ParticleBeams

/-- A motion of a particle of mass `m` and charge `q` with the relativistic momentum
`γmv`. -/
structure IsRelativisticChargeMotion (q m : ℝ) (E B : ℝ → Space → Space) (x v : ℝ → Space) :
    Prop where
  /-- `v` is the velocity. -/
  position : ∀ t, HasDerivAt x (v t) t
  /-- The particle is slower than light. -/
  subluminal : ∀ t, v t ⬝ᵥ v t < 1
  /-- Newton's equation for the momentum `γmv` with the Lorentz force. -/
  newton : ∀ t, HasDerivAt (fun s => (m * (√(1 - v s ⬝ᵥ v s))⁻¹) • v s)
    (q • (E t (x t) + v t ⨯₃ B t (x t))) t

variable {q m : ℝ} {E B : ℝ → Space → Space} {x v : ℝ → Space}

namespace IsRelativisticChargeMotion

/-- **In a magnetic field alone the speed is constant.** -/
theorem speed_const (h : IsRelativisticChargeMotion q m 0 B x v) (hm : m ≠ 0) (t : ℝ) :
    v t ⬝ᵥ v t = v 0 ⬝ᵥ v 0 := by
  set p : ℝ → Space := fun s => (m * (√(1 - v s ⬝ᵥ v s))⁻¹) • v s with hp
  have hsq : ∀ s, p s ⬝ᵥ p s = m ^ 2 * ((1 - v s ⬝ᵥ v s)⁻¹ - 1) := fun s => by
    have h1 : 0 < 1 - v s ⬝ᵥ v s := sub_pos.2 (h.subluminal s)
    simp only [hp, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hs : (√(1 - v s ⬝ᵥ v s))⁻¹ * (√(1 - v s ⬝ᵥ v s))⁻¹ = (1 - v s ⬝ᵥ v s)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h1.le]
    have h2 : (1 - v s ⬝ᵥ v s)⁻¹ * v s ⬝ᵥ v s = (1 - v s ⬝ᵥ v s)⁻¹ - 1 := by
      have := h1.ne'
      field_simp
      ring
    linear_combination (m ^ 2 * (v s ⬝ᵥ v s)) * hs + m ^ 2 * h2
  have hd : ∀ s, HasDerivAt (fun s => p s ⬝ᵥ p s) 0 s := fun s => by
    have hps := hasDerivAt_pi.1 (h.newton s)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hps i).mul (hps i)
    refine hsum.congr_deriv ?_
    simp only [Fin.sum_univ_three, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
      cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [hsq, hsq] at e
  have e' := mul_left_cancel₀ (pow_ne_zero 2 hm) e
  have e'' := inv_injective (sub_left_injective e')
  exact sub_right_injective e''

/-- In a magnetic field alone the motion is that of a particle of the constant mass `γm`. -/
theorem isChargeMotion (h : IsRelativisticChargeMotion q m 0 B x v) (hm : m ≠ 0) :
    IsChargeMotion q (m * (√(1 - v 0 ⬝ᵥ v 0))⁻¹) 0 B x v := by
  refine ⟨h.position, fun t => ?_⟩
  refine (h.newton t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [h.speed_const hm s]

end IsRelativisticChargeMotion

/-- A motion with constant speed under the Lorentz force with the mass `γm` is a relativistic
motion. -/
theorem isRelativisticChargeMotion_of_isChargeMotion {V : ℝ}
    (h : IsChargeMotion q (m * (√(1 - V ^ 2))⁻¹) E B x v) (hV : V ^ 2 < 1)
    (hv : ∀ t, v t ⬝ᵥ v t = V ^ 2) : IsRelativisticChargeMotion q m E B x v := by
  refine ⟨h.position, fun t => (hv t).trans_lt hV, fun t => ?_⟩
  refine (h.newton t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [hv s]

end PhysicsMath.Electromagnetism.ParticleBeams
