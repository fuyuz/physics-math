module

public import PhysicsMath.FluidDynamics.Rotating.Frame
public import PhysicsMath.FluidDynamics.Viscous.NavierStokes

/-!
# The Navier–Stokes equations in a rotating frame

The Laplacian and the divergence are the same in both frames, so the Navier–Stokes equations with
constant viscosities change in the same way as Euler's equations (`FrameEuler.lean`).

## Physical assumptions
`SolvesNavierStokes` (`Viscous/NavierStokes.lean`).

## Main results
- `solvesNavierStokes_rotating_iff`

## Not covered
Viscosities that depend on the position.
-/

@[expose] public section

open Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics PhysicsMath.FluidDynamics.Ideal
  PhysicsMath.FluidDynamics.Viscous

namespace PhysicsMath.FluidDynamics.Rotating

variable {Ω lam μ : ℝ} {ρ p : ScalarField} {v b : VectorField}

private theorem spatialLaplacian_comp_rotating {a : ScalarField} (ha : ContDiff ℝ 2 a)
    (x : Event) :
    spatialLaplacian (fun y => a (rotatingEvent Ω y)) x
      = spatialLaplacian a (rotatingEvent Ω x) := by
  have d : Differentiable ℝ a := ha.differentiable two_ne_zero
  have dd : ∀ κ : Fin 4, Differentiable ℝ (partialDeriv κ a) := fun κ =>
    (contDiff_partialDeriv (n := 1) ha).differentiable one_ne_zero
  have h := sin_sq_add_cos_sq (Ω * x 0)
  have first : ∀ (y : Event) (i : Fin 3), partialDeriv i.succ (fun y => a (rotatingEvent Ω y)) y
      = rotateBack Ω (y 0) (fun j => partialDeriv j.succ a (rotatingEvent Ω y)) i := fun y i =>
    partialDeriv_succ_pressure (d _) i
  set G : VectorField := fun y j => partialDeriv j.succ a y with hG
  have dG : DifferentiableAt ℝ G (rotatingEvent Ω x) :=
    differentiableAt_pi.2 fun j => dd j.succ _
  have second : ∀ i : Fin 3, partialDeriv i.succ
      (partialDeriv i.succ fun y => a (rotatingEvent Ω y)) x
      = partialDeriv i.succ (fun y => rotateBack Ω (y 0) (G (rotatingEvent Ω y)) i) x := by
    intro i
    rw [show (partialDeriv i.succ fun y => a (rotatingEvent Ω y))
      = fun y => rotateBack Ω (y 0) (G (rotatingEvent Ω y)) i from funext fun y => first y i]
  have q := fun κ => partialDeriv_rotateBack (w := G) dG κ
  have chain : ∀ (j : Fin 3) (κ : Fin 4),
      partialDeriv κ (fun y => G (rotatingEvent Ω y) j) x
        = partialDeriv κ (fun y => partialDeriv j.succ a (rotatingEvent Ω y)) x :=
    fun _ _ => rfl
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have e3 : (2 : Fin 3).succ = 3 := rfl
  simp only [spatialLaplacian, second, Fin.sum_univ_three, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, e3, (q _).1, (q _).2.1, (q _).2.2, Pi.single_eq_of_ne n10.symm,
    Pi.single_eq_of_ne n20.symm, mul_zero, zero_mul, add_zero, sub_zero, chain,
    partialDeriv_comp_rotating (dd _ _), Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val]
  rw [partialDeriv_comm ha 2 1]
  linear_combination (partialDeriv 1 (partialDeriv 1 a) (rotatingEvent Ω x)
    + partialDeriv 2 (partialDeriv 2 a) (rotatingEvent Ω x)) * h

private theorem spatialDiv_rotatingVelocity {x : Event}
    (hv : DifferentiableAt ℝ v (rotatingEvent Ω x)) :
    spatialDiv (rotatingVelocity Ω v) x = spatialDiv v (rotatingEvent Ω x) := by
  have h := sin_sq_add_cos_sq (Ω * x 0)
  have dv : ∀ i, DifferentiableAt ℝ (fun y => v y i) (rotatingEvent Ω x) := fun i =>
    differentiableAt_pi.1 hv i
  have p := fun κ => partialDeriv_rotatingVelocity (v := v) hv κ
  have q := fun κ => partialDeriv_rotateBack (w := v) hv κ
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have e3 : (2 : Fin 3).succ = 3 := rfl
  simp only [spatialDiv, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3,
    (p _).1, (p _).2.1, (p _).2.2, (q _).1, (q _).2.1, (q _).2.2,
    Pi.single_eq_of_ne n10.symm, Pi.single_eq_of_ne n20.symm,
    Pi.single_eq_of_ne (show (2 : Fin 4) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (1 : Fin 4) ≠ 2 by decide), mul_zero, zero_mul, add_zero,
    sub_zero, partialDeriv_comp_rotating (dv _), Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val]
  linear_combination (partialDeriv 1 (fun y => v y 0) (rotatingEvent Ω x)
    + partialDeriv 2 (fun y => v y 1) (rotatingEvent Ω x)) * h

private theorem spatialLaplacian_rotatingVelocity (hv : ContDiff ℝ 2 v) (x : Event) (i : Fin 3) :
    spatialLaplacian (fun y => rotatingVelocity Ω v y i) x
      = rotateBack Ω (x 0)
          (fun j => spatialLaplacian (fun y => v y j) (rotatingEvent Ω x)) i := by
  have d : Differentiable ℝ v := hv.differentiable two_ne_zero
  have hvi : ∀ j, ContDiff ℝ 2 fun y => v y j := contDiff_pi.1 hv
  have hV : ∀ j, ContDiff ℝ 2 fun y => v (rotatingEvent Ω y) j := fun j =>
    (hvi j).comp (contDiff_rotating Ω)
  have lap : ∀ j, ∑ k : Fin 3, partialDeriv k.succ
      (partialDeriv k.succ fun y => v (rotatingEvent Ω y) j) x
      = spatialLaplacian (fun y => v y j) (rotatingEvent Ω x) := fun j =>
    spatialLaplacian_comp_rotating (hvi j) x
  have dd : ∀ (j : Fin 3) (κ : Fin 4),
      DifferentiableAt ℝ (partialDeriv κ fun y => v (rotatingEvent Ω y) j) x := fun j κ =>
    (contDiff_partialDeriv (n := 1) (hV j)).differentiable one_ne_zero x
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have e3 : (2 : Fin 3).succ = 3 := rfl
  have zero : ∀ k : Fin 3, (Pi.single k.succ 1 : Event) 0 = 0 := fun k => by
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm]
  -- the first derivatives, as functions
  set c : Event → ℝ := fun y => cos (Ω * y 0) with hc
  set s : Event → ℝ := fun y => sin (Ω * y 0) with hs
  have first : ∀ k : Fin 3,
      (partialDeriv k.succ (fun y => rotatingVelocity Ω v y 0)
        = fun y => rotateBack Ω (y 0)
          (fun j => partialDeriv k.succ (fun z => v (rotatingEvent Ω z) j) y) 0
          + Ω * (Pi.single k.succ 1 : Event) 2)
      ∧ (partialDeriv k.succ (fun y => rotatingVelocity Ω v y 1)
        = fun y => rotateBack Ω (y 0)
          (fun j => partialDeriv k.succ (fun z => v (rotatingEvent Ω z) j) y) 1
          - Ω * (Pi.single k.succ 1 : Event) 1)
      ∧ partialDeriv k.succ (fun y => rotatingVelocity Ω v y 2)
        = fun y => partialDeriv k.succ (fun z => v (rotatingEvent Ω z) 2) y := by
    intro k
    refine ⟨funext fun y => ?_, funext fun y => ?_, funext fun y => ?_⟩
    · rw [(partialDeriv_rotatingVelocity (d _) _).1, (partialDeriv_rotateBack (d _) _).1,
        zero k]
      simp [rotateBack]
    · rw [(partialDeriv_rotatingVelocity (d _) _).2.1, (partialDeriv_rotateBack (d _) _).2.1,
        zero k]
      simp [rotateBack]
    · rw [(partialDeriv_rotatingVelocity (d _) _).2.2, (partialDeriv_rotateBack (d _) _).2.2]
  have time : ∀ (k : Fin 3) (a b : ℝ) (F G : ScalarField), DifferentiableAt ℝ F x →
      DifferentiableAt ℝ G x →
      partialDeriv k.succ (fun y => a * (c y * F y) + b * (s y * G y)) x
        = a * (c x * partialDeriv k.succ F x) + b * (s x * partialDeriv k.succ G x) := by
    intro k a b F G hF hG
    have q : HasFDerivAt (fun y : Event => y 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
      hasFDerivAt_apply 0 x
    have θ := q.const_mul Ω
    have h : HasFDerivAt (fun y => a * (c y * F y) + b * (s y * G y)) _ x :=
      ((θ.cos.mul hF.hasFDerivAt).const_mul a).add ((θ.sin.mul hG.hasFDerivAt).const_mul b)
    rw [partialDeriv, h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      zero k, mul_zero, add_zero, c, s, partialDeriv]
  have dθ : DifferentiableAt ℝ (fun y : Event => Ω * y 0) x :=
    (differentiableAt_apply 0 x).const_mul Ω
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, spatialLaplacian]
  · have e : ∀ k : Fin 3, partialDeriv k.succ
        (partialDeriv k.succ fun y => rotatingVelocity Ω v y 0) x
        = c x * partialDeriv k.succ (partialDeriv k.succ fun y => v (rotatingEvent Ω y) 0) x
          + s x * partialDeriv k.succ
            (partialDeriv k.succ fun y => v (rotatingEvent Ω y) 1) x := by
      intro k
      have h := time k 1 1 _ _ (dd 0 k.succ) (dd 1 k.succ)
      simp only [one_mul] at h
      have r : DifferentiableAt ℝ (fun y => c y
            * partialDeriv k.succ (fun z => v (rotatingEvent Ω z) 0) y
          + s y * partialDeriv k.succ (fun z => v (rotatingEvent Ω z) 1) y) x :=
        (dθ.cos.mul (dd 0 _)).add (dθ.sin.mul (dd 1 _))
      rw [(first k).1, ← h]
      exact (partialDeriv_add r (differentiableAt_const _)).trans
        (by rw [partialDeriv_const, add_zero])
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, lap]
    rfl
  · have e : ∀ k : Fin 3, partialDeriv k.succ
        (partialDeriv k.succ fun y => rotatingVelocity Ω v y 1) x
        = -(s x * partialDeriv k.succ (partialDeriv k.succ fun y => v (rotatingEvent Ω y) 0) x)
          + c x * partialDeriv k.succ
            (partialDeriv k.succ fun y => v (rotatingEvent Ω y) 1) x := by
      intro k
      have h := time k 1 (-1) _ _ (dd 1 k.succ) (dd 0 k.succ)
      have r : DifferentiableAt ℝ (fun y => 1 * (c y
            * partialDeriv k.succ (fun z => v (rotatingEvent Ω z) 1) y)
          + -1 * (s y * partialDeriv k.succ (fun z => v (rotatingEvent Ω z) 0) y)) x :=
        ((dθ.cos.mul (dd 1 _)).const_mul 1).add ((dθ.sin.mul (dd 0 _)).const_mul (-1))
      have f : (fun y => rotateBack Ω (y 0)
            (fun j => partialDeriv k.succ (fun z => v (rotatingEvent Ω z) j) y) 1
            - Ω * (Pi.single k.succ 1 : Event) 1)
          = fun y => (1 * (c y * partialDeriv k.succ (fun z => v (rotatingEvent Ω z) 1) y)
              + -1 * (s y * partialDeriv k.succ (fun z => v (rotatingEvent Ω z) 0) y))
            - Ω * (Pi.single k.succ 1 : Event) 1 := by
        funext y
        simp only [rotateBack, Matrix.cons_val_one, Matrix.cons_val_zero, c, s]
        ring
      rw [(first k).2.1, f, partialDeriv_sub r (differentiableAt_const _), partialDeriv_const,
        sub_zero, h]
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, lap, ← neg_mul]
    rfl
  · have e : ∀ k : Fin 3, partialDeriv k.succ
        (partialDeriv k.succ fun y => rotatingVelocity Ω v y 2) x
        = partialDeriv k.succ (partialDeriv k.succ fun y => v (rotatingEvent Ω y) 2) x :=
      fun k => by rw [(first k).2.2]
    simp only [e, lap]
    rfl

/-- **The Navier–Stokes equations in the rotating frame**: the same as for Euler's equations, with
constant viscosities. -/
theorem solvesNavierStokes_rotating_iff :
    SolvesNavierStokes lam μ (fun x => ρ (rotatingEvent Ω x)) (rotatingVelocity Ω v)
        (fun x => p (rotatingEvent Ω x))
        (rotatingForce Ω b - coriolis Ω (rotatingVelocity Ω v) + centrifugal Ω)
      ↔ SolvesNavierStokes lam μ ρ v p b := by
  have key : ContDiff ℝ 2 v → ContDiff ℝ 1 p → ∀ x : Event,
      (∀ i, ρ (rotatingEvent Ω x)
          * materialDeriv (rotatingVelocity Ω v) (fun y => rotatingVelocity Ω v y i) x
        = -partialDeriv i.succ (fun y => p (rotatingEvent Ω y)) x
          + μ * spatialLaplacian (fun y => rotatingVelocity Ω v y i) x
          + (lam + μ) * partialDeriv i.succ (spatialDiv (rotatingVelocity Ω v)) x
          + ρ (rotatingEvent Ω x)
            * (rotatingForce Ω b - coriolis Ω (rotatingVelocity Ω v) + centrifugal Ω) x i) ↔
      ∀ i, ρ (rotatingEvent Ω x) * materialDeriv v (fun y => v y i) (rotatingEvent Ω x)
        = -partialDeriv i.succ p (rotatingEvent Ω x)
          + μ * spatialLaplacian (fun y => v y i) (rotatingEvent Ω x)
          + (lam + μ) * partialDeriv i.succ (spatialDiv v) (rotatingEvent Ω x)
          + ρ (rotatingEvent Ω x) * b (rotatingEvent Ω x) i := by
    intro cv cp x
    have dv := cv.differentiable two_ne_zero
    have ddiv : Differentiable ℝ (spatialDiv v) :=
      (contDiff_spatialDiv (m := 1) cv).differentiable one_ne_zero
    have div : spatialDiv (rotatingVelocity Ω v) = fun y => spatialDiv v (rotatingEvent Ω y) :=
      funext fun y => spatialDiv_rotatingVelocity (dv _)
    set z := rotatingEvent Ω x with hz
    set r : Fin 3 → ℝ := fun j => ρ z * materialDeriv v (fun y => v y j) z
      + partialDeriv j.succ p z - μ * spatialLaplacian (fun y => v y j) z
      - (lam + μ) * partialDeriv j.succ (spatialDiv v) z - ρ z * b z j with hr
    have e : ∀ i, ρ z * materialDeriv (rotatingVelocity Ω v)
          (fun y => rotatingVelocity Ω v y i) x
        - (-partialDeriv i.succ (fun y => p (rotatingEvent Ω y)) x
          + μ * spatialLaplacian (fun y => rotatingVelocity Ω v y i) x
          + (lam + μ) * partialDeriv i.succ (spatialDiv (rotatingVelocity Ω v)) x
          + ρ z * (rotatingForce Ω b - coriolis Ω (rotatingVelocity Ω v) + centrifugal Ω) x i)
        = rotateBack Ω (x 0) r i := by
      intro i
      rw [materialDeriv_rotatingVelocity (dv _),
        partialDeriv_succ_pressure (cp.differentiable one_ne_zero _),
        spatialLaplacian_rotatingVelocity cv, div, partialDeriv_succ_pressure (ddiv _), ← hz]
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

end PhysicsMath.FluidDynamics.Rotating
