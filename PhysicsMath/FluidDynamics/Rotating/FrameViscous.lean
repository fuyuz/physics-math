module

public import PhysicsMath.FluidDynamics.Rotating.Frame
public import PhysicsMath.FluidDynamics.Viscous.NavierStokes
public import PhysicsMath.Mathematics.ProductRule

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

/-- A factor that depends on time only commutes with the spatial derivatives. -/
private theorem partialDeriv_time_mul {g : ℝ → ℝ} {F : ScalarField} {y : Event}
    (hg : DifferentiableAt ℝ g (y 0)) (hF : DifferentiableAt ℝ F y) (k : Fin 3) :
    partialDeriv k.succ (fun z => g (z 0) * F z) y = g (y 0) * partialDeriv k.succ F y := by
  have h : HasFDerivAt (fun z : Event => g (z 0)) _ y :=
    hg.hasDerivAt.comp_hasFDerivAt y
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 y)
  have z : partialDeriv k.succ (fun z : Event => g (z 0)) y = 0 := by
    rw [partialDeriv, h.fderiv]
    simp
  rw [partialDeriv_mul h.differentiableAt hF, z, zero_mul, zero_add]

/-- The Laplacian of a combination of two fields with coefficients that depend on time only, plus
a term linear in a coordinate. -/
private theorem spatialLaplacian_time_combination {c s : ℝ → ℝ} (hc : Differentiable ℝ c)
    (hs : Differentiable ℝ s) {F G : ScalarField} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (a : ℝ) (i : Fin 4) (x : Event) :
    spatialLaplacian (fun y => c (y 0) * F y + s (y 0) * G y + a * y i) x
      = c (x 0) * spatialLaplacian F x + s (x 0) * spatialLaplacian G x := by
  have dF := hF.differentiable two_ne_zero
  have dG := hG.differentiable two_ne_zero
  have dF' : ∀ κ, Differentiable ℝ (partialDeriv κ F) := fun κ =>
    (contDiff_partialDeriv (n := 1) hF).differentiable one_ne_zero
  have dG' : ∀ κ, Differentiable ℝ (partialDeriv κ G) := fun κ =>
    (contDiff_partialDeriv (n := 1) hG).differentiable one_ne_zero
  have t : Differentiable ℝ fun y : Event => y 0 := fun y => differentiableAt_apply 0 y
  have comb : ∀ {P Q : ScalarField}, Differentiable ℝ P → Differentiable ℝ Q → ∀ (k : Fin 3) y,
      partialDeriv k.succ (fun y => c (y 0) * P y + s (y 0) * Q y) y
        = c (y 0) * partialDeriv k.succ P y + s (y 0) * partialDeriv k.succ Q y := by
    intro P Q hP hQ k y
    have i1 : DifferentiableAt ℝ (fun y => c (y 0) * P y) y := ((hc.comp t).mul hP) y
    have i2 : DifferentiableAt ℝ (fun y => s (y 0) * Q y) y := ((hs.comp t).mul hQ) y
    rw [partialDeriv_add i1 i2, partialDeriv_time_mul (hc _) (hP _),
      partialDeriv_time_mul (hs _) (hQ _)]
  have second : ∀ k : Fin 3, partialDeriv k.succ
      (partialDeriv k.succ fun y => c (y 0) * F y + s (y 0) * G y + a * y i) x
      = c (x 0) * partialDeriv k.succ (partialDeriv k.succ F) x
        + s (x 0) * partialDeriv k.succ (partialDeriv k.succ G) x := by
    intro k
    have first : (partialDeriv k.succ fun y => c (y 0) * F y + s (y 0) * G y + a * y i)
        = fun y => (c (y 0) * partialDeriv k.succ F y + s (y 0) * partialDeriv k.succ G y)
          + a * (Pi.single k.succ 1 : Event) i := by
      funext y
      have i1 : DifferentiableAt ℝ (fun y => c (y 0) * F y + s (y 0) * G y) y :=
        (((hc.comp t).mul dF).add ((hs.comp t).mul dG)) y
      have i2 : DifferentiableAt ℝ (fun y : Event => y i) y := differentiableAt_apply i y
      rw [partialDeriv_add i1 (i2.const_mul a), comb dF dG, partialDeriv_const_mul _ i2,
        partialDeriv_coord]
    have j : DifferentiableAt ℝ
        (fun y => c (y 0) * partialDeriv k.succ F y + s (y 0) * partialDeriv k.succ G y) x :=
      (((hc.comp t).mul (dF' _)).add ((hs.comp t).mul (dG' _))) x
    rw [first, partialDeriv_add j (differentiableAt_const _), partialDeriv_const, add_zero,
      comb (dF' _) (dG' _)]
  simp only [spatialLaplacian, second, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem spatialLaplacian_rotatingVelocity (hv : ContDiff ℝ 2 v) (x : Event) (i : Fin 3) :
    spatialLaplacian (fun y => rotatingVelocity Ω v y i) x
      = rotateBack Ω (x 0)
          (fun j => spatialLaplacian (fun y => v y j) (rotatingEvent Ω x)) i := by
  have hV : ∀ j, ContDiff ℝ 2 fun y => v (rotatingEvent Ω y) j := fun j =>
    (contDiff_pi.1 hv j).comp (contDiff_rotating Ω)
  have lap : ∀ j, spatialLaplacian (fun y => v (rotatingEvent Ω y) j) x
      = spatialLaplacian (fun y => v y j) (rotatingEvent Ω x) := fun j =>
    spatialLaplacian_comp_rotating (contDiff_pi.1 hv j) x
  have hc : Differentiable ℝ fun t => cos (Ω * t) := by fun_prop
  have hs : Differentiable ℝ fun t => sin (Ω * t) := by fun_prop
  have h0 : Differentiable ℝ fun _ : ℝ => (0 : ℝ) := differentiable_const _
  fin_cases i
  · have e : (fun y => rotatingVelocity Ω v y 0) = fun y =>
        cos (Ω * y 0) * v (rotatingEvent Ω y) 0 + sin (Ω * y 0) * v (rotatingEvent Ω y) 1
          + Ω * y 2 := rfl
    exact e ▸ (spatialLaplacian_time_combination hc hs (hV 0) (hV 1) Ω 2 x).trans
      (by rw [lap, lap]; simp [rotateBack])
  · have e : (fun y => rotatingVelocity Ω v y 1) = fun y =>
        -sin (Ω * y 0) * v (rotatingEvent Ω y) 0 + cos (Ω * y 0) * v (rotatingEvent Ω y) 1
          + -Ω * y 1 := by
      funext y
      rw [neg_mul Ω]
      rfl
    exact e ▸ (spatialLaplacian_time_combination (c := fun t => -sin (Ω * t)) hs.neg hc (hV 0)
      (hV 1) (-Ω) 1 x).trans (by rw [lap, lap]; simp [rotateBack])
  · have e : (fun y => rotatingVelocity Ω v y 2) = fun y =>
        1 * v (rotatingEvent Ω y) 2 + 0 * v (rotatingEvent Ω y) 2 + 0 * y 0 := by
      funext y
      simp [rotatingVelocity, rotateBack]
    exact e ▸ (spatialLaplacian_time_combination (c := fun _ => 1) (s := fun _ => 0)
      (differentiable_const _) h0 (hV 2) (hV 2) 0 0 x).trans
      (by rw [lap]; simp [rotateBack])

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
