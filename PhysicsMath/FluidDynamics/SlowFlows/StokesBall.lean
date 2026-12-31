module

public import PhysicsMath.ContinuumMechanics.Foundations.Basic
public import PhysicsMath.Mathematics.DipoleHarmonic
public import PhysicsMath.Mathematics.InverseRadiusDerivatives
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.SphereMoments

/-!
# Slow flow around a ball: Stokes' law

A ball of radius `a` is at rest at the origin, in a fluid that far away moves with the velocity
`U`. With `n = x/|x|` and `r = |x|`, the flow
`u = U - (3a/4r) (U + (U·n) n) - (a³/4r³) (U - 3 (U·n) n)` with the pressure
`p = -(3/2) μ a (U·n)/r²` solves the equations of Stokes, vanishes on the ball and tends to `U`
far away. The force of the fluid per area of the surface is the same vector `3μU/2a` everywhere,
so the whole force is `6πμaU`.

The flow is given here, not found: that it is the only solution with these boundary values is not
proved.

## Physical assumptions
The equations describe a system (`IsStokesFlow`); they are not postulates.
- The equations of Stokes, `μ Δu = ∇p` and `∇·u = 0`: the equations of Navier and Stokes of an
  incompressible Newtonian fluid without the inertia of the fluid, for a flow that does not change
  in time. An approximation for slow flows and small bodies.
- The stress `-p 1 + μ (∇u + ∇uᵀ)` of an incompressible Newtonian fluid.
- No slip: the fluid at the surface of the ball is at rest.

## Main definitions
- `IsStokesFlow`, `stokesStress`, `ballVelocity`, `ballPressure`, `ballForce`

## Main results
- `isStokesFlow_ball`: the flow solves the equations of Stokes outside of the origin
- `ballVelocity_of_radius_eq`, `tendsto_ballVelocity`: the boundary values
- `stokesStress_ball_mulVec`: the traction on the surface is `3μU/2a`
- `ballForce_eq`: **Stokes' law**, the force is `6πμaU`

## Not covered
Uniqueness, the inertia of the fluid (Oseen's correction), unsteady flows, other shapes.

## References
- G. G. Stokes, *On the Effect of the Internal Friction of Fluids on the Motion of Pendulums*,
  Trans. Camb. Phil. Soc. **9**, part II, 8 (1851)
-/

@[expose] public section

open MeasureTheory Filter Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped Topology ContDiff

namespace PhysicsMath.FluidDynamics.SlowFlows

/-- A steady **flow of Stokes** with the viscosity `μ`, the velocity `u` and the pressure `p` in the
open region `S`. -/
structure IsStokesFlow (μ : ℝ) (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : (Fin 3 → ℝ) → ℝ)
    (S : Set (Fin 3 → ℝ)) : Prop where
  isOpen : IsOpen S
  contDiffOn_velocity : ∀ i, ContDiffOn ℝ 2 (fun x => u x i) S
  contDiffOn_pressure : ContDiffOn ℝ 1 p S
  /-- The force of viscosity balances the force of the pressure. -/
  momentum : ∀ x ∈ S, ∀ i, μ * laplacian (fun y => u y i) x = partialDeriv i p x
  /-- The fluid is incompressible. -/
  div_free : ∀ x ∈ S, ∑ i, partialDeriv i (fun y => u y i) x = 0

/-- The stress `-p 1 + μ (∇u + ∇uᵀ)` of a steady incompressible flow. -/
noncomputable def stokesStress (μ : ℝ) (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -(p x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    + isotropicStress 0 μ (Matrix.of fun i j => partialDeriv j (fun y => u y i) x)

/-- The velocity of the slow flow around a ball of radius `a`, with the velocity `U` far away. -/
noncomputable def ballVelocity (a : ℝ) (U x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i =>
  U i - 3 * a / 4 * (U i * invRadius x ^ 1 + (U ⬝ᵥ x) * x i * invRadius x ^ 3)
    - a ^ 3 / 4 * (U i * invRadius x ^ 3 - 3 * ((U ⬝ᵥ x) * x i * invRadius x ^ 5))

/-- The pressure `-(3/2) μ a (U·x)/|x|³` of the slow flow around a ball. -/
noncomputable def ballPressure (μ a : ℝ) (U x : Fin 3 → ℝ) : ℝ :=
  -(3 / 2) * μ * a * ((U ⬝ᵥ x) * invRadius x ^ 3)

variable {a μ : ℝ} {U x : Fin 3 → ℝ}

private theorem contDiffOn_invRadius :
    ContDiffOn ℝ 2 (invRadius (d := 3)) {0}ᶜ := fun _ hx =>
  (contDiffAt_invRadius (n := 2) hx).contDiffWithinAt

theorem contDiffOn_ballVelocity (a : ℝ) (U : Fin 3 → ℝ) (i : Fin 3) :
    ContDiffOn ℝ 2 (fun x => ballVelocity a U x i) {0}ᶜ := by
  have q := contDiffOn_invRadius
  have g : ContDiffOn ℝ 2 (fun x : Fin 3 → ℝ => (U ⬝ᵥ x) * x i) {0}ᶜ :=
    ((contDiff_dot (n := 2) U).mul (contDiff_pi.1 contDiff_id i)).contDiffOn
  exact (contDiffOn_const.sub (contDiffOn_const.mul
    ((contDiffOn_const.mul (q.pow 1)).add (g.mul (q.pow 3))))).sub
    (contDiffOn_const.mul ((contDiffOn_const.mul (q.pow 3)).sub
      (contDiffOn_const.mul (g.mul (q.pow 5)))))

/-- The derivatives `∂_j u_i` of the flow around the ball. -/
theorem partialDeriv_ballVelocity (hx : x ≠ 0) (i j : Fin 3) :
    partialDeriv j (fun y => ballVelocity a U y i) x
      = -(3 * a / 4) * (-(U i * x j * invRadius x ^ 3) + U j * x i * invRadius x ^ 3
          + (U ⬝ᵥ x) * (if i = j then 1 else 0) * invRadius x ^ 3
          - 3 * (U ⬝ᵥ x) * x i * x j * invRadius x ^ 5)
        - a ^ 3 / 4 * (-(3 * U i * x j * invRadius x ^ 5)
          - 3 * (U j * x i * invRadius x ^ 5
            + (U ⬝ᵥ x) * (if i = j then 1 else 0) * invRadius x ^ 5
            - 5 * (U ⬝ᵥ x) * x i * x j * invRadius x ^ 7)) := by
  have q1 := (differentiableAt_invRadius_pow hx 1).const_mul (U i)
  have q3 := (differentiableAt_invRadius_pow hx 3).const_mul (U i)
  have g3 := differentiableAt_dot_mul_coord_mul_invRadius_pow hx U i 3
  have g5 := (differentiableAt_dot_mul_coord_mul_invRadius_pow hx U i 5).const_mul (3 : ℝ)
  have A := (q1.fun_add g3).const_mul (3 * a / 4)
  have B := (q3.fun_sub g5).const_mul (a ^ 3 / 4)
  unfold ballVelocity
  rw [partialDeriv_sub ((differentiableAt_const _).fun_sub A) B,
    partialDeriv_sub (differentiableAt_const _) A, partialDeriv_const,
    partialDeriv_const_mul _ (q1.fun_add g3), partialDeriv_const_mul _ (q3.fun_sub g5),
    partialDeriv_add q1 g3, partialDeriv_sub q3 g5,
    partialDeriv_const_mul _ (differentiableAt_invRadius_pow hx 1),
    partialDeriv_const_mul _ (differentiableAt_invRadius_pow hx 3),
    partialDeriv_const_mul _ (differentiableAt_dot_mul_coord_mul_invRadius_pow hx U i 5),
    partialDeriv_invRadius_pow hx, partialDeriv_invRadius_pow hx,
    partialDeriv_dot_mul_coord_mul_invRadius_pow hx,
    partialDeriv_dot_mul_coord_mul_invRadius_pow hx]
  push_cast
  ring

/-- The Laplacian of the flow around the ball. -/
theorem laplacian_ballVelocity (hx : x ≠ 0) (i : Fin 3) :
    laplacian (fun y => ballVelocity a U y i) x
      = -(3 * a / 2) * U i * invRadius x ^ 3
        + 9 * a / 2 * ((U ⬝ᵥ x) * x i * invRadius x ^ 5) := by
  have cq : ∀ k : ℕ, ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ => invRadius y ^ k) x := fun k =>
    (contDiffAt_invRadius (n := 2) hx).pow k
  have cg : ∀ k : ℕ, ContDiffAt ℝ 2
      (fun y : Fin 3 → ℝ => (U ⬝ᵥ y) * y i * invRadius y ^ k) x := fun k =>
    (((contDiff_dot (n := 2) U).mul (contDiff_pi.1 contDiff_id i)).contDiffAt).mul (cq k)
  have c0 : ContDiffAt ℝ 2 (fun _ : Fin 3 → ℝ => U i) x := contDiffAt_const
  have c1 := c0.add ((contDiffAt_const (c := -(3 * a / 4) * U i)).mul (cq 1))
  have c2 := c1.add ((contDiffAt_const (c := -(3 * a / 4))).mul (cg 3))
  have c3 := c2.add ((contDiffAt_const (c := -(a ^ 3 / 4) * U i)).mul (cq 3))
  have e : (fun y => ballVelocity a U y i) = fun y => U i
      + -(3 * a / 4) * U i * invRadius y ^ 1
      + -(3 * a / 4) * ((U ⬝ᵥ y) * y i * invRadius y ^ 3)
      + -(a ^ 3 / 4) * U i * invRadius y ^ 3
      + 3 * a ^ 3 / 4 * ((U ⬝ᵥ y) * y i * invRadius y ^ 5) := by
    funext y
    simp only [ballVelocity]
    ring
  rw [e, laplacian_add_const_mul c3 (cg 5), laplacian_add_const_mul c2 (cq 3),
    laplacian_add_const_mul c1 (cg 3), laplacian_add_const_mul c0 (cq 1), laplacian_const,
    laplacian_invRadius_pow hx, laplacian_invRadius_pow hx,
    laplacian_dot_mul_coord_mul_invRadius_pow hx, laplacian_dot_mul_coord_mul_invRadius_pow hx]
  push_cast
  ring

theorem partialDeriv_ballPressure (hx : x ≠ 0) (i : Fin 3) :
    partialDeriv i (ballPressure μ a U) x
      = -(3 / 2) * μ * a * (U i * invRadius x ^ 3 - 3 * (U ⬝ᵥ x) * x i * invRadius x ^ 5) := by
  have h : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => U ⬝ᵥ y) x :=
    ((contDiff_dot (n := 1) U).differentiable one_ne_zero) x
  unfold ballPressure
  rw [partialDeriv_const_mul _ (h.fun_mul (differentiableAt_invRadius_pow hx 3)),
    partialDeriv_mul h (differentiableAt_invRadius_pow hx 3), partialDeriv_dot,
    partialDeriv_invRadius_pow hx]
  push_cast
  ring

/-- **The flow around a ball solves the equations of Stokes** everywhere outside of the centre. -/
theorem isStokesFlow_ball (μ a : ℝ) (U : Fin 3 → ℝ) :
    IsStokesFlow μ (ballVelocity a U) (ballPressure μ a U) {0}ᶜ where
  isOpen := isOpen_compl_singleton
  contDiffOn_velocity := contDiffOn_ballVelocity a U
  contDiffOn_pressure :=
    contDiffOn_const.mul (((contDiff_dot (n := 1) U).contDiffOn).mul
      ((contDiffOn_invRadius.of_le one_le_two).pow 3))
  momentum x hx i := by
    rw [laplacian_ballVelocity hx, partialDeriv_ballPressure hx]
    ring
  div_free x hx := by
    have h1 : invRadius x ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = 1 := by
      rw [← invRadius_sq_mul_radiusSq hx, radiusSq, Fin.sum_univ_three]
    simp only [partialDeriv_ballVelocity hx, Fin.sum_univ_three, ite_true, dotProduct]
    linear_combination (9 * a / 4 * (U 0 * x 0 + U 1 * x 1 + U 2 * x 2) * invRadius x ^ 3
      - 15 * a ^ 3 / 4 * (U 0 * x 0 + U 1 * x 1 + U 2 * x 2) * invRadius x ^ 5) * h1

/-- **No slip**: the fluid is at rest on the surface of the ball. -/
theorem ballVelocity_of_radius_eq (ha : 0 < a) (U : Fin 3 → ℝ) (hx : radius x = a) :
    ballVelocity a U x = 0 := by
  funext i
  simp only [ballVelocity, invRadius, hx, Pi.zero_apply]
  field_simp
  ring

/-- Far from the ball the velocity is `U`. -/
theorem tendsto_ballVelocity (a : ℝ) (U : Fin 3 → ℝ) :
    Tendsto (ballVelocity a U) (cocompact (Fin 3 → ℝ)) (𝓝 U) := by
  have hq : Tendsto (invRadius (d := 3)) (cocompact (Fin 3 → ℝ)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_radius_cocompact
  refine tendsto_pi_nhds.2 fun i => ?_
  -- `x_i/|x|` and `(U·x)/|x|` stay bounded
  have hb : ∀ x : Fin 3 → ℝ, ∀ j, |x j * invRadius x| ≤ 1 := fun x j => by
    rw [abs_mul, invRadius, abs_inv, abs_of_nonneg (radius_nonneg x), ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (abs_apply_le_radius x j) (radius_nonneg x)
  have hg : ∀ k : ℕ, k ≠ 0 → Tendsto
      (fun x => (U ⬝ᵥ x) * x i * invRadius x ^ (k + 2)) (cocompact (Fin 3 → ℝ)) (𝓝 0) := by
    intro k hk
    have hbd : ∀ x : Fin 3 → ℝ, ‖(U ⬝ᵥ (invRadius x • x)) * (x i * invRadius x)‖
        ≤ ∑ j, |U j| := by
      intro x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (mul_le_mul ?_ (hb x i) (abs_nonneg _)
        (Finset.sum_nonneg fun j _ => abs_nonneg (U j))).trans_eq (mul_one _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, Pi.smul_apply, smul_eq_mul, mul_comm (invRadius x)]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb x j)
    have h0 : Tendsto (fun x : Fin 3 → ℝ => invRadius x ^ k) (cocompact (Fin 3 → ℝ)) (𝓝 0) := by
      simpa [zero_pow hk] using hq.pow k
    refine (h0.zero_mul_isBoundedUnder_le (isBoundedUnder_of
      ⟨∑ j, |U j|, hbd⟩)).congr fun x => ?_
    rw [dotProduct_smul, smul_eq_mul]
    ring
  have h1 : Tendsto (fun x : Fin 3 → ℝ => U i * invRadius x ^ 1) (cocompact (Fin 3 → ℝ))
      (𝓝 0) := by simpa using (hq.pow 1).const_mul (U i)
  have h3 : Tendsto (fun x : Fin 3 → ℝ => U i * invRadius x ^ 3) (cocompact (Fin 3 → ℝ))
      (𝓝 0) := by simpa using (hq.pow 3).const_mul (U i)
  have h := (tendsto_const_nhds (x := U i)).sub ((h1.add (hg 1 one_ne_zero)).const_mul (3 * a / 4))
    |>.sub ((h3.sub ((hg 3 three_ne_zero).const_mul 3)).const_mul (a ^ 3 / 4))
  simpa [ballVelocity] using h

/-- The symmetrized gradient applied to the position, with `q = 1/|x|`. -/
private theorem sum_gradient_add_mul (hx : x ≠ 0) (i : Fin 3) :
    ∑ j, (partialDeriv j (fun y => ballVelocity a U y i) x
        + partialDeriv i (fun y => ballVelocity a U y j) x) * x j
      = -(3 * a / 4) * (2 * (U ⬝ᵥ x) * x i * invRadius x ^ 3
          - 6 * (U ⬝ᵥ x) * x i * radiusSq x * invRadius x ^ 5)
        - a ^ 3 / 4 * (-(6 * U i * radiusSq x * invRadius x ^ 5)
          - 12 * (U ⬝ᵥ x) * x i * invRadius x ^ 5
          + 30 * (U ⬝ᵥ x) * x i * radiusSq x * invRadius x ^ 7) := by
  simp only [partialDeriv_ballVelocity hx, Fin.sum_univ_three, radiusSq, dotProduct]
  fin_cases i <;> simp [Fin.ext_iff] <;> ring

/-- **The traction on the surface** of the ball, the force of the fluid per area, is the same
vector `3μU/2a` at every point. -/
theorem stokesStress_ball_mulVec (ha : 0 < a) (μ : ℝ) (U : Fin 3 → ℝ) (hx : radius x = a) :
    stokesStress μ (ballVelocity a U) (ballPressure μ a U) x *ᵥ (a⁻¹ • x)
      = (3 * μ / (2 * a)) • U := by
  have hx0 : x ≠ 0 := fun h => ha.ne' (by rw [← hx, h, radius_zero])
  have hq : invRadius x = a⁻¹ := by rw [invRadius, hx]
  have hS : radiusSq x = a ^ 2 := by rw [← radius_sq, hx]
  funext i
  have split : (stokesStress μ (ballVelocity a U) (ballPressure μ a U) x *ᵥ (a⁻¹ • x)) i
      = a⁻¹ * (-(ballPressure μ a U x) * x i + μ * ∑ j,
        (partialDeriv j (fun y => ballVelocity a U y i) x
          + partialDeriv i (fun y => ballVelocity a U y j) x) * x j) := by
    simp only [stokesStress, isotropicStress, zero_mul, zero_smul, zero_add, add_mulVec,
      smul_mulVec, one_mulVec, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      add_mul _ _ (x _), Finset.sum_add_distrib]
  rw [split, sum_gradient_add_mul hx0, ballPressure, hq, hS, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The force of the fluid on the ball: the traction `σ n` summed over the surface. -/
noncomputable def ballForce (μ a : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∫ n, a ^ 2 • (stokesStress μ (ballVelocity a U) (ballPressure μ a U) (a • n) *ᵥ n)
    ∂sphereMeasure 3

/-- **Stokes' law**: the force of the slow flow on the ball is `6πμaU`. -/
theorem ballForce_eq (ha : 0 < a) (μ : ℝ) (U : Fin 3 → ℝ) :
    ballForce μ a U = (6 * Real.pi * μ * a) • U := by
  have h : (fun n => a ^ 2 • (stokesStress μ (ballVelocity a U) (ballPressure μ a U) (a • n)
      *ᵥ n)) =ᵐ[sphereMeasure 3] fun _ => (3 * μ * a / 2) • U := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have hr : radius (a • n) = a := by
      rw [radius_smul, abs_of_pos ha, radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one, mul_one]
    have h := stokesStress_ball_mulVec ha μ U hr
    rw [inv_smul_smul₀ ha.ne'] at h
    rw [h, smul_smul]
    congr 1
    field_simp
  rw [ballForce, integral_congr_ae h, integral_const, sphereMeasure_three_real_univ, smul_smul]
  congr 1
  ring

end PhysicsMath.FluidDynamics.SlowFlows
