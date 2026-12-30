module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import PhysicsMath.FluidDynamics.Rotating.Frame
public import PhysicsMath.Mathematics.ProductRule

/-!
# Euler's equations in a rotating frame

`v, p, ρ` solve Euler's equations with the body force `b` in the frame at rest **if and only if**
the fields in the rotating frame (`Frame.lean`) solve them with the body force `R(−Ωt) b` and the
additional accelerations `−2Ω × u` (**Coriolis**) and `Ω² (y₁, y₂, 0)` (**centrifugal**). The
centrifugal acceleration is a gradient and belongs to the pressure if the density is constant.
The Coriolis acceleration does no work.

## Physical assumptions
`SolvesEuler` (`Ideal/Euler.lean`).

## Main results
- `solvesEuler_rotating_iff`
- `solvesEuler_centrifugal_iff`: the centrifugal force is part of the pressure
- `materialDeriv_kineticEnergy_rotating`: the balance of kinetic energy has no term with `Ω`

## Not covered
Angular velocities that change in time, and axes other than the third.
-/

@[expose] public section

open Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics PhysicsMath.FluidDynamics.Ideal

namespace PhysicsMath.FluidDynamics.Rotating

variable {Ω lam μ : ℝ} {ρ p : ScalarField} {v b : VectorField}

/-- **Euler's equations in the rotating frame**: the fields at rest solve them with the body force
`b` iff the rotating fields solve them with the body force `R(−Ωt) b` and the accelerations of
Coriolis, `−2Ω × u`, and of the centrifugal force. -/
theorem solvesEuler_rotating_iff :
    SolvesEuler (fun x => ρ (rotatingEvent Ω x)) (rotatingVelocity Ω v)
        (fun x => p (rotatingEvent Ω x))
        (rotatingForce Ω b - coriolis Ω (rotatingVelocity Ω v) + centrifugal Ω)
      ↔ SolvesEuler ρ v p b := by
  have key : ContDiff ℝ 1 v → ContDiff ℝ 1 p → ∀ x : Event,
      (∀ i, ρ (rotatingEvent Ω x)
          * materialDeriv (rotatingVelocity Ω v) (fun y => rotatingVelocity Ω v y i) x
        = -partialDeriv i.succ (fun y => p (rotatingEvent Ω y)) x + ρ (rotatingEvent Ω x)
          * (rotatingForce Ω b - coriolis Ω (rotatingVelocity Ω v) + centrifugal Ω) x i) ↔
      ∀ i, ρ (rotatingEvent Ω x) * materialDeriv v (fun y => v y i) (rotatingEvent Ω x)
        = -partialDeriv i.succ p (rotatingEvent Ω x)
          + ρ (rotatingEvent Ω x) * b (rotatingEvent Ω x) i := by
    intro cv cp x
    set z := rotatingEvent Ω x with hz
    set r : Fin 3 → ℝ := fun j => ρ z * materialDeriv v (fun y => v y j) z
      + partialDeriv j.succ p z - ρ z * b z j with hr
    have e : ∀ i, ρ z * materialDeriv (rotatingVelocity Ω v)
          (fun y => rotatingVelocity Ω v y i) x
        - (-partialDeriv i.succ (fun y => p (rotatingEvent Ω y)) x
          + ρ z * (rotatingForce Ω b - coriolis Ω (rotatingVelocity Ω v) + centrifugal Ω) x i)
        = rotateBack Ω (x 0) r i := by
      intro i
      rw [materialDeriv_rotatingVelocity (cv.differentiable one_ne_zero _),
        partialDeriv_succ_pressure (cp.differentiable one_ne_zero _), ← hz]
      simp only [Pi.add_apply, Pi.sub_apply, rotatingForce, ← hz]
      fin_cases i <;> simp [rotateBack, hr] <;> ring
    refine (forall_congr' fun i => sub_eq_zero.symm).trans ?_
    simp only [e, forall_rotateBack_eq_zero]
    refine forall_congr' fun i => ?_
    rw [← sub_eq_zero (a := ρ z * _), hr]
    refine Iff.of_eq (congrArg (· = 0) ?_)
    ring
  constructor
  · intro H
    have cv := (contDiff_rotatingVelocity_iff Ω v).1 H.contDiff_velocity
    have cp := (contDiff_comp_rotating_iff Ω p).1 H.contDiff_pressure
    refine ⟨cv, cp, fun y i => ?_⟩
    obtain ⟨x, rfl⟩ := rotatingEvent_surjective Ω y
    exact (key cv cp x).1 (H.eq x) i
  · intro H
    exact ⟨contDiff_rotatingVelocity Ω H.contDiff_velocity,
      (contDiff_comp_rotating_iff Ω p).2 H.contDiff_pressure,
      fun x i => (key H.contDiff_velocity H.contDiff_pressure x).2 (H.eq _) i⟩

/-- **The centrifugal force is part of the pressure** for a constant density: `p` may be replaced
by `p − ρ₀ Ω² (y₁² + y₂²)/2`. -/
theorem solvesEuler_centrifugal_iff {ρ₀ : ℝ} {u : VectorField} :
    SolvesEuler (fun _ => ρ₀) u p (b + centrifugal Ω) ↔
      SolvesEuler (fun _ => ρ₀) u (fun x => p x - ρ₀ * Ω ^ 2 / 2 * (x 1 ^ 2 + x 2 ^ 2)) b := by
  set P : ScalarField := fun x => ρ₀ * Ω ^ 2 / 2 * (x 1 ^ 2 + x 2 ^ 2) with hP
  have c : ContDiff ℝ 1 P := by
    have q : ∀ i : Fin 4, ContDiff ℝ 1 fun y : Event => y i := fun i =>
      contDiff_pi.1 contDiff_id i
    exact contDiff_const.mul (((q 1).pow 2).add ((q 2).pow 2))
  have dP : ∀ (x : Event) (i : Fin 3), partialDeriv i.succ P x = ρ₀ * centrifugal Ω x i := by
    intro x i
    have q : ∀ j : Fin 4, DifferentiableAt ℝ (fun y : Event => y j) x := fun j =>
      differentiableAt_apply j x
    have d1 : DifferentiableAt ℝ (fun y : Event => y 1 * y 1) x := (q 1).mul (q 1)
    have d2 : DifferentiableAt ℝ (fun y : Event => y 2 * y 2) x := (q 2).mul (q 2)
    have d : DifferentiableAt ℝ (fun y : Event => y 1 * y 1 + y 2 * y 2) x := d1.add d2
    have n : (2 : Fin 3).succ = 3 := rfl
    simp only [hP, sq (_ : ℝ)]
    rw [partialDeriv_const_mul _ d, partialDeriv_add d1 d2, partialDeriv_mul (q 1) (q 1),
      partialDeriv_mul (q 2) (q 2)]
    simp only [partialDeriv_coord]
    fin_cases i <;> simp [centrifugal, n] <;> ring
  have e : ∀ q : ScalarField, ContDiff ℝ 1 q → ∀ (x : Event) (i : Fin 3),
      partialDeriv i.succ (fun y => q y - P y) x
        = partialDeriv i.succ q x - ρ₀ * centrifugal Ω x i := fun q hq x i => by
    rw [partialDeriv_sub (hq.differentiable one_ne_zero x) (c.differentiable one_ne_zero x), dP]
  constructor
  · intro H
    refine ⟨H.contDiff_velocity, H.contDiff_pressure.sub c, fun x i => ?_⟩
    rw [H.eq x i, e p H.contDiff_pressure, Pi.add_apply, Pi.add_apply]
    ring
  · intro H
    have cp : ContDiff ℝ 1 p := by
      have h := H.contDiff_pressure.add c
      simpa only [hP, sub_add_cancel] using h
    refine ⟨H.contDiff_velocity, cp, fun x i => ?_⟩
    rw [H.eq x i, e p cp, Pi.add_apply, Pi.add_apply]
    ring

/-- **The Coriolis force does no work**: the kinetic energy of a particle changes by the work of
the pressure and of the body force alone. -/
theorem materialDeriv_kineticEnergy_rotating {u : VectorField}
    (h : SolvesEuler ρ u p (b - coriolis Ω u)) (x : Event) :
    ρ x * materialDeriv u (fun y => (∑ i, u y i ^ 2) / 2) x
      = -(∑ i, u x i * partialDeriv i.succ p x) + ρ x * ∑ i, u x i * b x i := by
  have du : ∀ i, DifferentiableAt ℝ (fun y => u y i) x := fun i =>
    (contDiff_pi.1 h.contDiff_velocity i).differentiable one_ne_zero x
  have d : ∀ κ : Fin 4, partialDeriv κ (fun y => (∑ i, u y i ^ 2) / 2) x
      = ∑ i, u x i * partialDeriv κ (fun y => u y i) x := by
    intro κ
    have q : ∀ i, DifferentiableAt ℝ (fun y => u y i * u y i) x := fun i => (du i).mul (du i)
    have s : DifferentiableAt ℝ (fun y => ∑ i, u y i * u y i) x :=
      DifferentiableAt.fun_sum fun i _ => q i
    have t : ∀ i, partialDeriv κ (fun y => u y i * u y i) x
        = 2 * (u x i * partialDeriv κ (fun y => u y i) x) := fun i => by
      rw [partialDeriv_mul (du i) (du i)]
      ring
    simp only [sq]
    rw [partialDeriv_div_const s, partialDeriv_sum fun i _ => q i]
    simp only [t, ← Finset.mul_sum]
    ring
  have m : materialDeriv u (fun y => (∑ i, u y i ^ 2) / 2) x
      = ∑ i, u x i * materialDeriv u (fun y => u y i) x := by
    simp only [materialDeriv, d, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e : ∀ i, ρ x * (u x i * materialDeriv u (fun y => u y i) x)
      = -(u x i * partialDeriv i.succ p x) + ρ x * (u x i * b x i)
        - ρ x * (u x i * coriolis Ω u x i) := fun i => by
    rw [mul_left_comm, h.eq x i, Pi.sub_apply, Pi.sub_apply]
    ring
  have w : ∑ i, u x i * coriolis Ω u x i = 0 := by
    simp [coriolis, Fin.sum_univ_three]
    ring
  rw [m, Finset.mul_sum]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum (f := fun i => u x i * coriolis Ω u x i), w, mul_zero, sub_zero,
    ← Finset.mul_sum]

end PhysicsMath.FluidDynamics.Rotating
