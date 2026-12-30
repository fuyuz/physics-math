module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import PhysicsMath.FluidDynamics.Ideal.Calculus
public import PhysicsMath.Mathematics.ProductRule

/-!
# Potential vorticity of a rotating shallow layer

A shallow layer over a flat bottom with the depth `h` and the horizontal velocity `(u, v)` obeys
`Du/Dt − f v = −g ∂ₓh`, `Dv/Dt + f u = −g ∂_yh`, `Dh/Dt = −h (∂ₓu + ∂_yv)`, with `x = x₁`,
`y = x₂` and `D/Dt = ∂ₜ + u ∂ₓ + v ∂_y`. Then the **potential vorticity** `q = (ζ + f)/h`,
`ζ = ∂ₓv − ∂_yu`, of every particle is constant: `Dq/Dt = 0`.

## Physical assumptions
The equations of the **shallow layer** (`IsShallowLayerFlow`): long waves and hydrostatic pressure
are inputs that describe the system. The layer is nowhere dry, `h > 0`.

## Main definitions
- `horizontalVelocity`, `IsShallowLayerFlow`, `potentialVorticity`

## Main results
- `IsShallowLayerFlow.materialDeriv_potentialVorticity`: `Dq/Dt = 0`
- `IsShallowLayerFlow.potentialVorticity_eq_of_path`: `q` is constant along the paths of the
  particles

## Not covered
Ertel's theorem for a continuously stratified fluid, and a bottom that is not flat.
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics PhysicsMath.FluidDynamics.Ideal

namespace PhysicsMath.FluidDynamics.Rotating

/-- The velocity `(u, v, 0)` of the layer. -/
def horizontalVelocity (u v : ScalarField) : VectorField := fun x => ![u x, v x, 0]

/-- The **nonlinear equations of a rotating shallow layer** over a flat bottom. -/
structure IsShallowLayerFlow (f g : ℝ) (u v h : ScalarField) : Prop where
  contDiff_velocity_one : ContDiff ℝ 2 u
  contDiff_velocity_two : ContDiff ℝ 2 v
  contDiff_depth : ContDiff ℝ 2 h
  depth_pos : ∀ x, 0 < h x
  /-- `Du/Dt − f v = −g ∂ₓh`. -/
  momentum_one : ∀ x, materialDeriv (horizontalVelocity u v) u x - f * v x
    = -(g * partialDeriv 1 h x)
  /-- `Dv/Dt + f u = −g ∂_yh`. -/
  momentum_two : ∀ x, materialDeriv (horizontalVelocity u v) v x + f * u x
    = -(g * partialDeriv 2 h x)
  /-- Conservation of mass, `Dh/Dt = −h (∂ₓu + ∂_yv)`. -/
  mass : ∀ x, materialDeriv (horizontalVelocity u v) h x
    = -(h x * (partialDeriv 1 u x + partialDeriv 2 v x))

/-- The **potential vorticity** `(∂ₓv − ∂_yu + f)/h`. -/
noncomputable def potentialVorticity (f : ℝ) (u v h : ScalarField) : ScalarField :=
  fun x => (partialDeriv 1 v x - partialDeriv 2 u x + f) / h x

private theorem materialDeriv_horizontal (u v a : ScalarField) (x : Event) :
    materialDeriv (horizontalVelocity u v) a x
      = partialDeriv 0 a x + u x * partialDeriv 1 a x + v x * partialDeriv 2 a x := by
  simp only [materialDeriv, horizontalVelocity, Fin.sum_univ_three, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
    add_zero]
  ring

namespace IsShallowLayerFlow

variable {f g : ℝ} {u v h : ScalarField}

private theorem differentiable_vorticity (H : IsShallowLayerFlow f g u v h) :
    Differentiable ℝ fun y => partialDeriv 1 v y - partialDeriv 2 u y + f :=
  ((((contDiff_partialDeriv (n := 1) H.contDiff_velocity_two).sub
    (contDiff_partialDeriv (n := 1) H.contDiff_velocity_one)).differentiable one_ne_zero).add_const
      f)

theorem differentiable_potentialVorticity (H : IsShallowLayerFlow f g u v h) :
    Differentiable ℝ (potentialVorticity f u v h) := by
  intro x
  unfold potentialVorticity
  simp only [div_eq_mul_inv]
  exact (H.differentiable_vorticity x).mul
    ((H.contDiff_depth.differentiable two_ne_zero x).inv (H.depth_pos x).ne')

/-- The equation of the vorticity: `Dζ/Dt = −(ζ + f) (∂ₓu + ∂_yv)`. -/
private theorem vorticity_equation (H : IsShallowLayerFlow f g u v h) (x : Event) :
    materialDeriv (horizontalVelocity u v)
        (fun y => partialDeriv 1 v y - partialDeriv 2 u y + f) x
      = -((partialDeriv 1 v x - partialDeriv 2 u x + f)
        * (partialDeriv 1 u x + partialDeriv 2 v x)) := by
  have du : DifferentiableAt ℝ u x := H.contDiff_velocity_one.differentiable two_ne_zero x
  have dv : DifferentiableAt ℝ v x := H.contDiff_velocity_two.differentiable two_ne_zero x
  have d1 : ∀ κ : Fin 4, DifferentiableAt ℝ (partialDeriv κ u) x := fun κ =>
    (contDiff_partialDeriv (n := 1) H.contDiff_velocity_one).differentiable one_ne_zero x
  have d2 : ∀ κ : Fin 4, DifferentiableAt ℝ (partialDeriv κ v) x := fun κ =>
    (contDiff_partialDeriv (n := 1) H.contDiff_velocity_two).differentiable one_ne_zero x
  have dh : ∀ κ : Fin 4, DifferentiableAt ℝ (partialDeriv κ h) x := fun κ =>
    (contDiff_partialDeriv (n := 1) H.contDiff_depth).differentiable one_ne_zero x
  -- the derivatives of the two equations of motion
  have e1 : (fun y => partialDeriv 0 u y + u y * partialDeriv 1 u y + v y * partialDeriv 2 u y
      - f * v y) = fun y => -g * partialDeriv 1 h y := by
    funext y
    rw [← materialDeriv_horizontal, H.momentum_one, neg_mul]
  have e2 : (fun y => partialDeriv 0 v y + u y * partialDeriv 1 v y + v y * partialDeriv 2 v y
      + f * u y) = fun y => -g * partialDeriv 2 h y := by
    funext y
    rw [← materialDeriv_horizontal, H.momentum_two, neg_mul]
  have expand : ∀ (a : ScalarField), (∀ κ : Fin 4, DifferentiableAt ℝ (partialDeriv κ a) x) →
      ∀ κ : Fin 4, partialDeriv κ
          (fun y => partialDeriv 0 a y + u y * partialDeriv 1 a y + v y * partialDeriv 2 a y) x
        = partialDeriv κ (partialDeriv 0 a) x
          + (partialDeriv κ u x * partialDeriv 1 a x + u x * partialDeriv κ (partialDeriv 1 a) x)
          + (partialDeriv κ v x * partialDeriv 2 a x
            + v x * partialDeriv κ (partialDeriv 2 a) x) := by
    intro a ha κ
    have p1 : DifferentiableAt ℝ (fun y => u y * partialDeriv 1 a y) x := du.mul (ha 1)
    have p2 : DifferentiableAt ℝ (fun y => v y * partialDeriv 2 a y) x := dv.mul (ha 2)
    have p3 : DifferentiableAt ℝ (fun y => partialDeriv 0 a y + u y * partialDeriv 1 a y) x :=
      (ha 0).add p1
    rw [partialDeriv_add p3 p2, partialDeriv_add (ha 0) p1, partialDeriv_mul du (ha 1),
      partialDeriv_mul dv (ha 2)]
  have adv : ∀ (a : ScalarField), (∀ κ : Fin 4, DifferentiableAt ℝ (partialDeriv κ a) x) →
      DifferentiableAt ℝ
        (fun y => partialDeriv 0 a y + u y * partialDeriv 1 a y + v y * partialDeriv 2 a y) x :=
    fun a ha => ((ha 0).add (du.mul (ha 1))).add (dv.mul (ha 2))
  have f1 := congrArg (fun a => partialDeriv 2 a x) e1
  have f2 := congrArg (fun a => partialDeriv 1 a x) e2
  rw [partialDeriv_sub (adv u d1) (dv.const_mul f), expand u d1, partialDeriv_const_mul _ dv,
    partialDeriv_const_mul _ (dh 1)] at f1
  rw [partialDeriv_add (adv v d2) (du.const_mul f), expand v d2, partialDeriv_const_mul _ du,
    partialDeriv_const_mul _ (dh 2), partialDeriv_comm H.contDiff_depth 1 2] at f2
  have dζ : ∀ κ : Fin 4,
      partialDeriv κ (fun y => partialDeriv 1 v y - partialDeriv 2 u y + f) x
        = partialDeriv κ (partialDeriv 1 v) x - partialDeriv κ (partialDeriv 2 u) x := by
    intro κ
    have p : DifferentiableAt ℝ (fun y => partialDeriv 1 v y - partialDeriv 2 u y) x :=
      (d2 1).sub (d1 2)
    rw [partialDeriv_add p (differentiableAt_const f), partialDeriv_const, add_zero,
      partialDeriv_sub (d2 1) (d1 2)]
  rw [materialDeriv_horizontal, dζ, dζ, dζ]
  rw [partialDeriv_comm H.contDiff_velocity_two 1 0] at f2
  rw [partialDeriv_comm H.contDiff_velocity_one 2 0] at f1
  rw [partialDeriv_comm H.contDiff_velocity_two 1 2] at f2
  rw [partialDeriv_comm H.contDiff_velocity_one 2 1] at f1
  linear_combination f2 - f1

/-- **The potential vorticity of every particle is constant**: `D/Dt [(ζ + f)/h] = 0`. -/
theorem materialDeriv_potentialVorticity (H : IsShallowLayerFlow f g u v h) (x : Event) :
    materialDeriv (horizontalVelocity u v) (potentialVorticity f u v h) x = 0 := by
  set ζ : ScalarField := fun y => partialDeriv 1 v y - partialDeriv 2 u y + f with hζ
  have dζ := H.differentiable_vorticity x
  have dh : DifferentiableAt ℝ h x := H.contDiff_depth.differentiable two_ne_zero x
  have h0 := (H.depth_pos x).ne'
  have q : ∀ κ : Fin 4, partialDeriv κ (potentialVorticity f u v h) x
      = (partialDeriv κ ζ x * h x - ζ x * partialDeriv κ h x) / h x ^ 2 := by
    intro κ
    have d : HasFDerivAt (potentialVorticity f u v h)
        (ζ x • ((-(h x ^ 2)⁻¹) • fderiv ℝ h x) + (h x)⁻¹ • fderiv ℝ ζ x) x :=
      dζ.hasFDerivAt.mul ((hasDerivAt_inv h0).comp_hasFDerivAt x dh.hasFDerivAt)
    rw [partialDeriv, d.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, partialDeriv]
    field_simp
    ring
  have ez := H.vorticity_equation x
  have eh := H.mass x
  rw [materialDeriv_horizontal] at ez eh ⊢
  rw [q, q, q]
  have hz : ζ x = partialDeriv 1 v x - partialDeriv 2 u x + f := rfl
  rw [← hz] at ez
  field_simp
  linear_combination h x * ez - ζ x * eh

/-- The potential vorticity is constant along the path `γ` of a particle. -/
theorem potentialVorticity_eq_of_path (H : IsShallowLayerFlow f g u v h)
    {γ : ℝ → Fin 3 → ℝ} (hγ : ∀ t, HasDerivAt γ (horizontalVelocity u v (event t (γ t))) t)
    (t t' : ℝ) :
    potentialVorticity f u v h (event t (γ t))
      = potentialVorticity f u v h (event t' (γ t')) := by
  have d : ∀ s, HasDerivAt (fun r => potentialVorticity f u v h (event r (γ r))) 0 s := by
    intro s
    have h1 := hasDerivAt_along (f := potentialVorticity f u v h)
      (H.differentiable_potentialVorticity _) (hasDerivAt_id' s) (hγ s)
    rw [one_mul] at h1
    exact h1.congr_deriv (H.materialDeriv_potentialVorticity _)
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t t'

end IsShallowLayerFlow

end PhysicsMath.FluidDynamics.Rotating
