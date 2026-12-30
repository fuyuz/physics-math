module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The restricted three-body problem

Two bodies of masses `1 - μ` and `μ` move on circles around their common centre of mass, at the
distance `1`, with `G(m₁ + m₂) = 1`, hence with angular velocity `1`. A third body without mass
moves in the same plane. In the frame which turns with the two bodies, these rest at `-μ` and
`1 - μ`, and the third body obeys `z'' + 2i z' = F(z)`.

## Physical assumptions
Newton's equation and law of gravitation, for point bodies. Approximations: the third body does
not act on the other two, these move on circles, and all motion is in one plane.

## Main definitions
- `gravity`, `rotatingForce`, `IsRestrictedMotion`, `potential`, `jacobiConstant`

## Main results
- `primaries_solve`: the two circular motions solve the problem of the two bodies
- `IsRestrictedMotion.inertial`, `isRestrictedMotion_of_inertial`: the equations in the turning
  frame are those of Newton in the fixed frame
- `IsRestrictedMotion.jacobiConstant_eq`: **Jacobi's integral** `2U(z) - |z'|²`
- `IsRestrictedMotion.le_two_mul_potential`: the body stays where `2U ≥ C`
- `IsRestrictedMotion.norm_sub_lt`: **Hill's zones**: it cannot cross a circle on which `2U < C`

## References
- G. W. Hill, *Researches in the Lunar Theory*, Am. J. Math. **1**, 5 (1878),
  doi 10.2307/2369430
-/

@[expose] public section

open Complex Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.ClassicalMechanics.ThreeBodies

/-- The attraction, per mass, of bodies of masses `1 - μ` at `b₁` and `μ` at `b₂`. -/
noncomputable def gravity (μ : ℝ) (b₁ b₂ z : ℂ) : ℂ :=
  -(((1 - μ) / ‖z - b₁‖ ^ 3) • (z - b₁)) - (μ / ‖z - b₂‖ ^ 3) • (z - b₂)

/-- The force in the turning frame without that of Coriolis: centrifugal force and attraction of
the two bodies at `-μ` and `1 - μ`. -/
noncomputable def rotatingForce (μ : ℝ) (z : ℂ) : ℂ :=
  z + gravity μ ((-μ : ℝ) : ℂ) ((1 - μ : ℝ) : ℂ) z

/-- A motion of the third body in the turning frame, with velocity `w`, which does not hit the two
bodies. -/
structure IsRestrictedMotion (μ : ℝ) (z w : ℝ → ℂ) : Prop where
  /-- The third body does not hit the first one. -/
  ne_first : ∀ t, z t ≠ ((-μ : ℝ) : ℂ)
  /-- It does not hit the second one. -/
  ne_second : ∀ t, z t ≠ ((1 - μ : ℝ) : ℂ)
  /-- `w` is the velocity. -/
  hasDerivAt_position : ∀ t, HasDerivAt z (w t) t
  /-- Newton's equation with the force of Coriolis `-2i z'`. -/
  hasDerivAt_velocity : ∀ t, HasDerivAt w (rotatingForce μ (z t) - 2 * I * w t) t

/-- The potential `U = |z|²/2 + (1 - μ)/r₁ + μ/r₂`. -/
noncomputable def potential (μ : ℝ) (z : ℂ) : ℝ :=
  ‖z‖ ^ 2 / 2 + (1 - μ) / ‖z - ((-μ : ℝ) : ℂ)‖ + μ / ‖z - ((1 - μ : ℝ) : ℂ)‖

/-- **Jacobi's constant** `C = 2U(z) - |z'|²`. -/
noncomputable def jacobiConstant (μ : ℝ) (z w : ℝ → ℂ) (t : ℝ) : ℝ :=
  2 * potential μ (z t) - ‖w t‖ ^ 2

variable {μ : ℝ} {z w : ℝ → ℂ}

private theorem hasDerivAt_exp_I (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (I * s)) (I * exp (I * t)) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  refine (h.const_mul I).cexp.congr_deriv ?_
  ring

private theorem norm_exp_I (t : ℝ) : ‖exp (I * t)‖ = 1 := by
  rw [mul_comm, norm_exp_ofReal_mul_I]

/-- **The two bodies**: the circles `b₁ = -μe^{it}`, `b₂ = (1 - μ)e^{it}` have these velocities and
each body is accelerated by the attraction of the other (`G(m₁ + m₂) = 1`). -/
theorem primaries_solve (μ t : ℝ) :
    let b₁ : ℝ → ℂ := fun s => ((-μ : ℝ) : ℂ) * exp (I * s)
    let b₂ : ℝ → ℂ := fun s => ((1 - μ : ℝ) : ℂ) * exp (I * s)
    HasDerivAt (fun s => I * b₁ s) (-((μ / ‖b₁ t - b₂ t‖ ^ 3) • (b₁ t - b₂ t))) t ∧
      HasDerivAt (fun s => I * b₂ s) (-(((1 - μ) / ‖b₂ t - b₁ t‖ ^ 3) • (b₂ t - b₁ t))) t ∧
      HasDerivAt b₁ (I * b₁ t) t ∧ HasDerivAt b₂ (I * b₂ t) t := by
  intro b₁ b₂
  have e : b₂ t - b₁ t = exp (I * t) := by
    simp only [b₁, b₂]
    push_cast
    ring
  have d : ∀ c : ℂ, HasDerivAt (fun s : ℝ => c * exp (I * s)) (I * (c * exp (I * t))) t := fun c =>
    ((hasDerivAt_exp_I t).const_mul c).congr_deriv (by ring)
  refine ⟨?_, ?_, d _, d _⟩
  · refine ((d _).const_mul I).congr_deriv ?_
    rw [norm_sub_rev, e, show b₁ t - b₂ t = -exp (I * t) by rw [← e, neg_sub], norm_exp_I,
      real_smul]
    push_cast
    linear_combination -((μ : ℂ) * exp (I * t)) * I_sq
  · refine ((d _).const_mul I).congr_deriv ?_
    rw [e, norm_exp_I, real_smul]
    push_cast
    linear_combination (1 - (μ : ℂ)) * exp (I * t) * I_sq

private theorem gravity_rotate (μ t : ℝ) (b₁ b₂ z : ℂ) :
    gravity μ (b₁ * exp (I * t)) (b₂ * exp (I * t)) (z * exp (I * t))
      = gravity μ b₁ b₂ z * exp (I * t) := by
  simp only [gravity, ← sub_mul, norm_mul, norm_exp_I, mul_one, real_smul]
  ring

/-- **The fixed frame**: `x = z e^{it}` obeys Newton's equation with the attraction of the two
moving bodies. -/
theorem IsRestrictedMotion.inertial (h : IsRestrictedMotion μ z w) (t : ℝ) :
    HasDerivAt (fun s => z s * exp (I * s)) ((w t + I * z t) * exp (I * t)) t ∧
      HasDerivAt (fun s => (w s + I * z s) * exp (I * s))
        (gravity μ (((-μ : ℝ) : ℂ) * exp (I * t)) (((1 - μ : ℝ) : ℂ) * exp (I * t))
          (z t * exp (I * t))) t := by
  constructor
  · refine ((h.hasDerivAt_position t).mul (hasDerivAt_exp_I t)).congr_deriv ?_
    ring
  · refine (((h.hasDerivAt_velocity t).add ((h.hasDerivAt_position t).const_mul I)).mul
      (hasDerivAt_exp_I t)).congr_deriv ?_
    rw [gravity_rotate, rotatingForce, Pi.add_apply]
    linear_combination (z t * exp (I * t)) * I_sq

/-- Conversely, a motion `x` in the fixed frame under the attraction of the two moving bodies which
avoids them gives a motion `z = x e^{-it}` in the turning frame. -/
theorem isRestrictedMotion_of_inertial {x v : ℝ → ℂ}
    (h1 : ∀ t : ℝ, x t ≠ ((-μ : ℝ) : ℂ) * exp (I * t))
    (h2 : ∀ t : ℝ, x t ≠ ((1 - μ : ℝ) : ℂ) * exp (I * t)) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t : ℝ, HasDerivAt v
      (gravity μ (((-μ : ℝ) : ℂ) * exp (I * t)) (((1 - μ : ℝ) : ℂ) * exp (I * t)) (x t)) t) :
    IsRestrictedMotion μ (fun t => x t * exp (-(I * t)))
      (fun t => v t * exp (-(I * t)) - I * (x t * exp (-(I * t)))) := by
  have c : ∀ t : ℝ, exp (-(I * t)) * exp (I * t) = 1 := fun t => by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => exp (-(I * s))) (-(I * exp (-(I * t)))) t :=
    fun t => by
      have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      refine (h.const_mul I).fun_neg.cexp.congr_deriv ?_
      ring
  have dz : ∀ t, HasDerivAt (fun t => x t * exp (-(I * t)))
      (v t * exp (-(I * t)) - I * (x t * exp (-(I * t)))) t := fun t =>
    ((hx t).mul (d t)).congr_deriv (by ring)
  have ne : ∀ (b : ℂ) (t : ℝ), x t ≠ b * exp (I * t) → x t * exp (-(I * t)) ≠ b :=
    fun b t h e => h <| by rw [← e, mul_assoc, c, mul_one]
  refine ⟨fun t => ne _ t (h1 t), fun t => ne _ t (h2 t), dz, fun t => ?_⟩
  refine (((hv t).mul (d t)).sub ((dz t).const_mul I)).congr_deriv ?_
  have e : x t = x t * exp (-(I * t)) * exp (I * t) := by rw [mul_assoc, c, mul_one]
  conv_lhs => rw [e, gravity_rotate]
  rw [rotatingForce, ← e]
  linear_combination gravity μ ((-μ : ℝ) : ℂ) ((1 - μ : ℝ) : ℂ) (x t * exp (-(I * t))) * c t
    - (x t * exp (-(I * t))) * I_sq

/-! ### Jacobi's integral and the zones of Hill -/

private theorem hasDerivAt_inv_norm_sub {c : ℂ} {t : ℝ} {d : ℂ} (hz : HasDerivAt z d t)
    (hc : z t ≠ c) :
    HasDerivAt (fun s => ‖z s - c‖⁻¹) (-(⟪z t - c, d⟫_ℝ / ‖z t - c‖ ^ 3)) t := by
  have h0 : ‖z t - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hc)
  have h2 := (hz.sub_const c).norm_sq.sqrt (pow_ne_zero 2 h0)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h2
  refine (h2.inv h0).congr_deriv ?_
  field_simp

theorem IsRestrictedMotion.hasDerivAt_potential (h : IsRestrictedMotion μ z w) (t : ℝ) :
    HasDerivAt (fun s => potential μ (z s)) ⟪rotatingForce μ (z t), w t⟫_ℝ t := by
  have hz := h.hasDerivAt_position t
  have h0 := (hz.norm_sq).div_const 2
  have h1 := (hasDerivAt_inv_norm_sub hz (h.ne_first t)).const_mul (1 - μ)
  have h2 := (hasDerivAt_inv_norm_sub hz (h.ne_second t)).const_mul μ
  refine ((h0.add h1).add h2).congr_deriv ?_
  simp only [rotatingForce, gravity, inner_add_left, inner_sub_left, inner_neg_left,
    real_inner_smul_left]
  ring

/-- **Jacobi's constant is constant.** -/
theorem IsRestrictedMotion.jacobiConstant_eq (h : IsRestrictedMotion μ z w) (t s : ℝ) :
    jacobiConstant μ z w t = jacobiConstant μ z w s := by
  have d : ∀ t, HasDerivAt (jacobiConstant μ z w) 0 t := fun t => by
    refine (((h.hasDerivAt_potential t).const_mul 2).sub
      (h.hasDerivAt_velocity t).norm_sq).congr_deriv ?_
    have c : ⟪w t, 2 * I * w t⟫_ℝ = 0 := by
      rw [Complex.inner]
      simp
      ring
    rw [inner_sub_right, c, sub_zero, real_inner_comm, sub_self]
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t s

/-- **The zero-velocity curves**: a body with Jacobi's constant `C` stays where `2U ≥ C`. -/
theorem IsRestrictedMotion.le_two_mul_potential (h : IsRestrictedMotion μ z w) (t : ℝ) :
    jacobiConstant μ z w 0 ≤ 2 * potential μ (z t) := by
  rw [h.jacobiConstant_eq 0 t, jacobiConstant]
  linarith [sq_nonneg ‖w t‖]

/-- **Hill's stability**: if `2U < C` on the circle of radius `ρ` around a point `c`, a body with
Jacobi's constant `C` which is inside the circle at the time `0` stays inside for ever. -/
theorem IsRestrictedMotion.norm_sub_lt (h : IsRestrictedMotion μ z w) {c : ℂ} {ρ : ℝ}
    (hρ : ∀ p : ℂ, ‖p - c‖ = ρ → 2 * potential μ p < jacobiConstant μ z w 0)
    (h0 : ‖z 0 - c‖ < ρ) (t : ℝ) : ‖z t - c‖ < ρ := by
  by_contra ht
  have hc : Continuous fun s => ‖z s - c‖ :=
    ((continuous_iff_continuousAt.2 fun s => (h.hasDerivAt_position s).continuousAt).sub
      continuous_const).norm
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hc.continuousOn
    (mem_uIcc_of_le h0.le (not_lt.1 ht))
  exact (h.le_two_mul_potential s).not_gt (hρ _ hs)

end PhysicsMath.ClassicalMechanics.ThreeBodies
