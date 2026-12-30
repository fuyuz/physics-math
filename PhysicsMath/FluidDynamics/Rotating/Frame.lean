module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.FluidDynamics.Ideal.Euler
public import PhysicsMath.FluidDynamics.Rotating.Basic
public import PhysicsMath.FluidDynamics.Viscous.NavierStokes
public import PhysicsMath.Mathematics.ProductRule

/-!
# The equations of fluids in a rotating frame

Let `R(θ)` be the rotation by `θ` about the third axis. The fields seen in the frame that rotates
with the angular velocity `Ω` are `u(t, y) = R(−Ωt) v(t, R(Ωt) y) − Ω × y`, `p(t, R(Ωt) y)`, and
so on. Then `v, p, ρ` solve Euler's (or the Navier–Stokes) equations with the body force `b` in
the frame at rest **if and only if** the rotating fields solve the same equations with the body
force `R(−Ωt) b` and the additional accelerations `−2Ω × u` (**Coriolis**) and
`Ω² (y₁, y₂, 0)` (**centrifugal**). The centrifugal acceleration is a gradient and belongs to the
pressure if the density is constant. The Coriolis acceleration does no work.

## Physical assumptions
`SolvesEuler` (`Ideal/Euler.lean`) and `SolvesNavierStokes` (`Viscous/NavierStokes.lean`).

## Main definitions
- `rotateBack`, `rotatingEvent`, `rotatingVelocity`, `rotatingForce`, `centrifugal`

## Main results
- `solvesEuler_rotating_iff`, `solvesNavierStokes_rotating_iff`
- `solvesEuler_centrifugal_iff`: the centrifugal force is part of the pressure
- `materialDeriv_kineticEnergy_rotating`: the balance of kinetic energy has no term with `Ω`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §39
-/

@[expose] public section

open Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics PhysicsMath.FluidDynamics.Ideal
  PhysicsMath.FluidDynamics.Viscous

namespace PhysicsMath.FluidDynamics.Rotating

/-- The components `R(−Ωt) w` of a vector in the frame that rotates with `Ω`. -/
noncomputable def rotateBack (Ω t : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![cos (Ω * t) * w 0 + sin (Ω * t) * w 1, -sin (Ω * t) * w 0 + cos (Ω * t) * w 1, w 2]

/-- The event `(t, R(Ωt) y)` of the frame at rest that has the coordinates `(t, y)` in the
rotating frame. -/
noncomputable def rotatingEvent (Ω : ℝ) (x : Event) : Event :=
  ![x 0, cos (Ω * x 0) * x 1 - sin (Ω * x 0) * x 2,
    sin (Ω * x 0) * x 1 + cos (Ω * x 0) * x 2, x 3]

/-- The velocity `R(−Ωt) v(t, R(Ωt) y) − Ω × y` in the rotating frame. -/
noncomputable def rotatingVelocity (Ω : ℝ) (v : VectorField) : VectorField :=
  fun x => rotateBack Ω (x 0) (v (rotatingEvent Ω x)) + ![Ω * x 2, -(Ω * x 1), 0]

/-- A body force per mass in the rotating frame, `R(−Ωt) b(t, R(Ωt) y)`. -/
noncomputable def rotatingForce (Ω : ℝ) (b : VectorField) : VectorField :=
  fun x => rotateBack Ω (x 0) (b (rotatingEvent Ω x))

/-- The **centrifugal acceleration** `Ω² (y₁, y₂, 0)`. -/
def centrifugal (Ω : ℝ) : VectorField := fun x => ![Ω ^ 2 * x 1, Ω ^ 2 * x 2, 0]

variable {Ω lam μ : ℝ} {ρ p : ScalarField} {v b : VectorField}

theorem rotatingEvent_neg (Ω : ℝ) (x : Event) : rotatingEvent (-Ω) (rotatingEvent Ω x) = x := by
  have h := sin_sq_add_cos_sq (Ω * x 0)
  funext κ
  fin_cases κ <;> simp [rotatingEvent]
  · linear_combination x 1 * h
  · linear_combination x 2 * h

theorem rotatingVelocity_neg (Ω : ℝ) (v : VectorField) :
    rotatingVelocity (-Ω) (rotatingVelocity Ω v) = v := by
  funext x i
  have h := sin_sq_add_cos_sq (Ω * x 0)
  have e := rotatingEvent_neg (-Ω) x
  rw [neg_neg] at e
  have t : rotatingEvent (-Ω) x 0 = x 0 := rfl
  simp only [rotatingVelocity, t, e]
  fin_cases i <;> simp [rotateBack, rotatingEvent]
  · linear_combination (v x 0 + Ω * x 2) * h
  · linear_combination (v x 1 - Ω * x 1) * h

private theorem contDiff_rotating {n : WithTop ℕ∞} (Ω : ℝ) :
    ContDiff ℝ n (rotatingEvent Ω) := by
  have p : ∀ i : Fin 4, ContDiff ℝ n fun x : Event => x i := fun i => contDiff_pi.1 contDiff_id i
  have a : ContDiff ℝ n fun x : Event => Ω * x 0 := contDiff_const.mul (p 0)
  refine contDiff_pi.2 fun κ => ?_
  fin_cases κ
  exacts [p 0, (a.cos.mul (p 1)).sub (a.sin.mul (p 2)), (a.sin.mul (p 1)).add (a.cos.mul (p 2)),
    p 3]

private theorem contDiff_rotatingVelocity {n : WithTop ℕ∞} (Ω : ℝ) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (rotatingVelocity Ω v) := by
  have p : ∀ i : Fin 4, ContDiff ℝ n fun x : Event => x i := fun i => contDiff_pi.1 contDiff_id i
  have a : ContDiff ℝ n fun x : Event => Ω * x 0 := contDiff_const.mul (p 0)
  have V : ∀ i, ContDiff ℝ n fun x => v (rotatingEvent Ω x) i := fun i =>
    (contDiff_pi.1 hv i).comp (contDiff_rotating Ω)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact ((a.cos.mul (V 0)).add (a.sin.mul (V 1))).add (contDiff_const.mul (p 2))
  · exact ((a.sin.neg.mul (V 0)).add (a.cos.mul (V 1))).add (contDiff_const.mul (p 1)).neg
  · exact (V 2).add contDiff_const

/-- The chain rule for a field seen in the rotating frame. -/
private theorem partialDeriv_comp_rotating {a : ScalarField} {x : Event}
    (ha : DifferentiableAt ℝ a (rotatingEvent Ω x)) (κ : Fin 4) :
    let z := rotatingEvent Ω x
    let c := cos (Ω * x 0)
    let s := sin (Ω * x 0)
    partialDeriv κ (fun y => a (rotatingEvent Ω y)) x
      = (![partialDeriv 0 a z + Ω * (z 1 * partialDeriv 2 a z - z 2 * partialDeriv 1 a z),
          c * partialDeriv 1 a z + s * partialDeriv 2 a z,
          -s * partialDeriv 1 a z + c * partialDeriv 2 a z,
          partialDeriv 3 a z] : Fin 4 → ℝ) κ := by
  intro z c s
  set e : Event := Pi.single κ 1 with he
  have q : ∀ i : Fin 4, HasFDerivAt (fun y : Event => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x := fun i =>
    hasFDerivAt_apply i x
  have θ := (q 0).const_mul Ω
  have d : DifferentiableAt ℝ (rotatingEvent Ω) x :=
    (contDiff_rotating (n := 1) Ω).differentiable one_ne_zero x
  have dc : ∀ i : Fin 4, fderiv ℝ (rotatingEvent Ω) x e i
      = fderiv ℝ (fun y => rotatingEvent Ω y i) x e := fun i => by
    have h := (hasFDerivAt_pi'.1 d.hasFDerivAt i).fderiv
    rw [h]
    rfl
  have w : fderiv ℝ (rotatingEvent Ω) x e
      = ![e 0, c * e 1 - s * e 2 - Ω * e 0 * z 2, s * e 1 + c * e 2 + Ω * e 0 * z 1, e 3] := by
    funext i
    rw [dc]
    fin_cases i
    · have h : HasFDerivAt (fun y => rotatingEvent Ω y 0) _ x := q 0
      change fderiv ℝ (fun y => rotatingEvent Ω y 0) x e = e 0
      rw [h.fderiv]
      rfl
    · have h : HasFDerivAt (fun y => rotatingEvent Ω y 1) _ x :=
        (θ.cos.mul (q 1)).sub (θ.sin.mul (q 2))
      change fderiv ℝ (fun y => rotatingEvent Ω y 1) x e = c * e 1 - s * e 2 - Ω * e 0 * z 2
      rw [h.fderiv]
      simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, z, c, s, rotatingEvent, Matrix.cons_val]
      ring
    · have h : HasFDerivAt (fun y => rotatingEvent Ω y 2) _ x :=
        (θ.sin.mul (q 1)).add (θ.cos.mul (q 2))
      change fderiv ℝ (fun y => rotatingEvent Ω y 2) x e = s * e 1 + c * e 2 + Ω * e 0 * z 1
      rw [h.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, z, c, s, rotatingEvent, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    · have h : HasFDerivAt (fun y => rotatingEvent Ω y 3) _ x := q 3
      change fderiv ℝ (fun y => rotatingEvent Ω y 3) x e = e 3
      rw [h.fderiv]
      rfl
  have h := (ha.hasFDerivAt.comp x d.hasFDerivAt).fderiv
  rw [partialDeriv, show (fun y => a (rotatingEvent Ω y)) = a ∘ rotatingEvent Ω from rfl, h,
    ContinuousLinearMap.comp_apply, w, fderiv_apply_eq_sum]
  change ∑ i, _ * partialDeriv i a z = _
  simp only [Fin.sum_univ_four, he, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  fin_cases κ <;> simp
  ring

/-- **The material derivative is the same in both frames** for a scalar. -/
private theorem materialDeriv_comp_rotating {a : ScalarField} {x : Event}
    (ha : DifferentiableAt ℝ a (rotatingEvent Ω x)) :
    materialDeriv (rotatingVelocity Ω v) (fun y => a (rotatingEvent Ω y)) x
      = materialDeriv v a (rotatingEvent Ω x) := by
  have h := sin_sq_add_cos_sq (Ω * x 0)
  simp only [materialDeriv, partialDeriv_comp_rotating ha, Fin.sum_univ_three,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, rotatingVelocity, rotateBack,
    Pi.add_apply]
  simp only [rotatingEvent, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set c := cos (Ω * x 0)
  set s := sin (Ω * x 0)
  set z : Event := ![x 0, c * x 1 - s * x 2, s * x 1 + c * x 2, x 3]
  linear_combination (v z 0 * partialDeriv 1 a z + v z 1 * partialDeriv 2 a z) * h

/-- The components of the rotating velocity, with the trigonometric functions as factors. -/
private theorem partialDeriv_rotateBack {w : VectorField} {x : Event}
    (hw : DifferentiableAt ℝ w (rotatingEvent Ω x)) (κ : Fin 4) :
    let c := cos (Ω * x 0)
    let s := sin (Ω * x 0)
    let t : ℝ := (Pi.single κ 1 : Event) 0
    let D := fun i => partialDeriv κ (fun y => w (rotatingEvent Ω y) i) x
    let V := w (rotatingEvent Ω x)
    partialDeriv κ (fun y => rotateBack Ω (y 0) (w (rotatingEvent Ω y)) 0) x
        = c * D 0 + s * D 1 + Ω * t * (-s * V 0 + c * V 1)
      ∧ partialDeriv κ (fun y => rotateBack Ω (y 0) (w (rotatingEvent Ω y)) 1) x
        = -s * D 0 + c * D 1 - Ω * t * (c * V 0 + s * V 1)
      ∧ partialDeriv κ (fun y => rotateBack Ω (y 0) (w (rotatingEvent Ω y)) 2) x = D 2 := by
  intro c s t D V
  have q : HasFDerivAt (fun y : Event => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x := hasFDerivAt_apply 0 x
  have θ := q.const_mul Ω
  have dV : ∀ i, DifferentiableAt ℝ (fun y => w (rotatingEvent Ω y) i) x := fun i =>
    (differentiableAt_pi.1 hw i).comp x
      ((contDiff_rotating (n := 1) Ω).differentiable one_ne_zero x)
  have h0 : HasFDerivAt (fun y => rotateBack Ω (y 0) (w (rotatingEvent Ω y)) 0) _ x :=
    (θ.cos.mul (dV 0).hasFDerivAt).add (θ.sin.mul (dV 1).hasFDerivAt)
  have h1 : HasFDerivAt (fun y => rotateBack Ω (y 0) (w (rotatingEvent Ω y)) 1) _ x :=
    (θ.sin.neg.mul (dV 0).hasFDerivAt).add (θ.cos.mul (dV 1).hasFDerivAt)
  refine ⟨?_, ?_, rfl⟩
  · rw [partialDeriv, h0.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      D, V, t, c, s, partialDeriv]
    ring
  · rw [partialDeriv, h1.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.neg_apply, D, V, t, c, s, partialDeriv]
    ring

private theorem partialDeriv_coordinate (a : ℝ) (i κ : Fin 4) (x : Event) :
    partialDeriv κ (fun y : Event => a * y i) x = a * (Pi.single κ 1 : Event) i := by
  have h : HasFDerivAt (fun y : Event => a * y i)
      (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x :=
    (hasFDerivAt_apply i x).const_mul a
  rw [partialDeriv, h.fderiv]
  rfl

private theorem partialDeriv_rotatingVelocity {x : Event}
    (hv : DifferentiableAt ℝ v (rotatingEvent Ω x)) (κ : Fin 4) :
    (partialDeriv κ (fun y => rotatingVelocity Ω v y 0) x
        = partialDeriv κ (fun y => rotateBack Ω (y 0) (v (rotatingEvent Ω y)) 0) x
          + Ω * (Pi.single κ 1 : Event) 2)
      ∧ (partialDeriv κ (fun y => rotatingVelocity Ω v y 1) x
        = partialDeriv κ (fun y => rotateBack Ω (y 0) (v (rotatingEvent Ω y)) 1) x
          - Ω * (Pi.single κ 1 : Event) 1)
      ∧ partialDeriv κ (fun y => rotatingVelocity Ω v y 2) x
        = partialDeriv κ (fun y => rotateBack Ω (y 0) (v (rotatingEvent Ω y)) 2) x := by
  have p : ∀ i : Fin 4, DifferentiableAt ℝ (fun y : Event => y i) x := fun i =>
    differentiableAt_apply i x
  have dV : ∀ i, DifferentiableAt ℝ (fun y => v (rotatingEvent Ω y) i) x := fun i =>
    (differentiableAt_pi.1 hv i).comp x
      ((contDiff_rotating (n := 1) Ω).differentiable one_ne_zero x)
  have θ : DifferentiableAt ℝ (fun y : Event => Ω * y 0) x := (p 0).const_mul Ω
  have r0 : DifferentiableAt ℝ (fun y => rotateBack Ω (y 0) (v (rotatingEvent Ω y)) 0) x :=
    (θ.cos.mul (dV 0)).add (θ.sin.mul (dV 1))
  have r1 : DifferentiableAt ℝ (fun y => rotateBack Ω (y 0) (v (rotatingEvent Ω y)) 1) x :=
    (θ.sin.neg.mul (dV 0)).add (θ.cos.mul (dV 1))
  have e0 : (fun y => rotatingVelocity Ω v y 0)
      = fun y => rotateBack Ω (y 0) (v (rotatingEvent Ω y)) 0 + Ω * y 2 := rfl
  have e1 : (fun y => rotatingVelocity Ω v y 1)
      = fun y => rotateBack Ω (y 0) (v (rotatingEvent Ω y)) 1 - Ω * y 1 := by
    funext y
    simp [rotatingVelocity, sub_eq_add_neg]
  have e2 : (fun y => rotatingVelocity Ω v y 2)
      = fun y => rotateBack Ω (y 0) (v (rotatingEvent Ω y)) 2 := by
    funext y
    simp [rotatingVelocity]
  refine ⟨?_, ?_, by rw [e2]⟩
  · rw [e0, partialDeriv_add r0 ((p 2).const_mul Ω), partialDeriv_coordinate]
  · rw [e1, partialDeriv_sub r1 ((p 1).const_mul Ω), partialDeriv_coordinate]

/-- **The acceleration in the rotating frame**:
`Du/Dt = R(−Ωt) Dv/Dt − 2Ω × u + Ω² (y₁, y₂, 0)`. -/
theorem materialDeriv_rotatingVelocity {x : Event}
    (hv : DifferentiableAt ℝ v (rotatingEvent Ω x)) (i : Fin 3) :
    materialDeriv (rotatingVelocity Ω v) (fun y => rotatingVelocity Ω v y i) x
      = rotateBack Ω (x 0)
          (fun j => materialDeriv v (fun y => v y j) (rotatingEvent Ω x)) i
        - coriolis Ω (rotatingVelocity Ω v) x i + centrifugal Ω x i := by
  have m : ∀ j : Fin 3, materialDeriv (rotatingVelocity Ω v)
      (fun y => v (rotatingEvent Ω y) j) x
        = materialDeriv v (fun y => v y j) (rotatingEvent Ω x) := fun j =>
    materialDeriv_comp_rotating (a := fun y => v y j) (differentiableAt_pi.1 hv j)
  have split : ∀ j : Fin 3, materialDeriv v (fun y => v y j) (rotatingEvent Ω x)
      = partialDeriv 0 (fun y => v (rotatingEvent Ω y) j) x
        + ∑ k : Fin 3, rotatingVelocity Ω v x k
          * partialDeriv k.succ (fun y => v (rotatingEvent Ω y) j) x := fun j => (m j).symm
  have p := fun κ => partialDeriv_rotatingVelocity (v := v) hv κ
  have q := fun κ => partialDeriv_rotateBack (w := v) hv κ
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have e3 : (2 : Fin 3).succ = 3 := rfl
  have r : ∀ w : Fin 3 → ℝ, rotateBack Ω (x 0) w 0 = cos (Ω * x 0) * w 0 + sin (Ω * x 0) * w 1
      ∧ rotateBack Ω (x 0) w 1 = -sin (Ω * x 0) * w 0 + cos (Ω * x 0) * w 1
      ∧ rotateBack Ω (x 0) w 2 = w 2 := fun w => ⟨rfl, rfl, rfl⟩
  have u0 : rotatingVelocity Ω v x 0
      = rotateBack Ω (x 0) (v (rotatingEvent Ω x)) 0 + Ω * x 2 := rfl
  have u1 : rotatingVelocity Ω v x 1
      = rotateBack Ω (x 0) (v (rotatingEvent Ω x)) 1 - Ω * x 1 := by
    simp [rotatingVelocity, sub_eq_add_neg]
  have c0 : coriolis Ω (rotatingVelocity Ω v) x 0 = -(2 * Ω * rotatingVelocity Ω v x 1) := rfl
  have c1 : coriolis Ω (rotatingVelocity Ω v) x 1 = 2 * Ω * rotatingVelocity Ω v x 0 := rfl
  have c2 : coriolis Ω (rotatingVelocity Ω v) x 2 = 0 := rfl
  have z0 : centrifugal Ω x 0 = Ω ^ 2 * x 1 := rfl
  have z1 : centrifugal Ω x 1 = Ω ^ 2 * x 2 := rfl
  have z2 : centrifugal Ω x 2 = 0 := rfl
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, materialDeriv, (r _).1, (r _).2.1,
      (r _).2.2, c0, c1, c2, z0, z1, z2] <;>
    simp only [← materialDeriv.eq_def v, split] <;>
    simp only [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3, (p _).1,
      (p _).2.1, (p _).2.2, (q _).1, (q _).2.1, (q _).2.2, u0, u1, (r _).1, (r _).2.1,
      Pi.single_eq_same, Pi.single_eq_of_ne n10, Pi.single_eq_of_ne n20,
      Pi.single_eq_of_ne n10.symm, Pi.single_eq_of_ne n20.symm,
      Pi.single_eq_of_ne n30.symm,
      Pi.single_eq_of_ne (show (2 : Fin 4) ≠ 1 by decide),
      Pi.single_eq_of_ne (show (1 : Fin 4) ≠ 2 by decide),
      Pi.single_eq_of_ne (show (1 : Fin 4) ≠ 3 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 4) ≠ 3 by decide)] <;>
    ring

private theorem partialDeriv_succ_pressure {x : Event}
    (hp : DifferentiableAt ℝ p (rotatingEvent Ω x)) (i : Fin 3) :
    partialDeriv i.succ (fun y => p (rotatingEvent Ω y)) x
      = rotateBack Ω (x 0) (fun j => partialDeriv j.succ p (rotatingEvent Ω x)) i := by
  rw [partialDeriv_comp_rotating hp]
  fin_cases i <;> rfl

/-- A vector vanishes exactly if its components in the rotating frame vanish. -/
private theorem forall_rotateBack_eq_zero (Ω t : ℝ) (w : Fin 3 → ℝ) :
    (∀ i, rotateBack Ω t w i = 0) ↔ ∀ i, w i = 0 := by
  have h := sin_sq_add_cos_sq (Ω * t)
  simp only [rotateBack, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨?_, ?_, c⟩
    · linear_combination cos (Ω * t) * a - sin (Ω * t) * b - w 0 * h
    · linear_combination sin (Ω * t) * a + cos (Ω * t) * b - w 1 * h
  · rintro ⟨a, b, c⟩
    simp [a, b, c]

private theorem rotatingEvent_surjective (Ω : ℝ) : Function.Surjective (rotatingEvent Ω) :=
  fun x => ⟨rotatingEvent (-Ω) x, by simpa using rotatingEvent_neg (-Ω) x⟩

private theorem contDiff_comp_rotating_iff {n : WithTop ℕ∞} (Ω : ℝ) (a : ScalarField) :
    ContDiff ℝ n (fun x => a (rotatingEvent Ω x)) ↔ ContDiff ℝ n a := by
  refine ⟨fun h => ?_, fun h => h.comp (contDiff_rotating Ω)⟩
  have e : a = fun x => a (rotatingEvent Ω (rotatingEvent (-Ω) x)) := by
    funext x
    have := rotatingEvent_neg (-Ω) x
    rw [neg_neg] at this
    rw [this]
  rw [e]
  exact h.comp (contDiff_rotating (-Ω))

private theorem contDiff_rotatingVelocity_iff {n : WithTop ℕ∞} (Ω : ℝ) (v : VectorField) :
    ContDiff ℝ n (rotatingVelocity Ω v) ↔ ContDiff ℝ n v :=
  ⟨fun h => rotatingVelocity_neg Ω v ▸ contDiff_rotatingVelocity (-Ω) h,
    contDiff_rotatingVelocity Ω⟩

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
