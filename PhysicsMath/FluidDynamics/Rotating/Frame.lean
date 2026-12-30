module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.FluidDynamics.Ideal.Euler
public import PhysicsMath.FluidDynamics.Rotating.Basic

/-!
# Fields in a rotating frame

Let `R(θ)` be the rotation by `θ` about the third axis. The velocity seen in the frame that rotates
with the angular velocity `Ω` is `u(t, y) = R(−Ωt) v(t, R(Ωt) y) − Ω × y`. Its acceleration is
`Du/Dt = R(−Ωt) Dv/Dt − 2Ω × u + Ω² (y₁, y₂, 0)`.
Kinematics only; no physical assumption is used.

## Main definitions
- `rotateBack`, `rotatingEvent`, `rotatingVelocity`, `rotatingForce`, `centrifugal`

## Main results
- `materialDeriv_rotatingVelocity`: the acceleration in the rotating frame
-/

@[expose] public section

open Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics PhysicsMath.FluidDynamics.Ideal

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

/-- The change of coordinates is smooth. -/
theorem contDiff_rotating {n : WithTop ℕ∞} (Ω : ℝ) :
    ContDiff ℝ n (rotatingEvent Ω) := by
  have p : ∀ i : Fin 4, ContDiff ℝ n fun x : Event => x i := fun i => contDiff_pi.1 contDiff_id i
  have a : ContDiff ℝ n fun x : Event => Ω * x 0 := contDiff_const.mul (p 0)
  refine contDiff_pi.2 fun κ => ?_
  fin_cases κ
  exacts [p 0, (a.cos.mul (p 1)).sub (a.sin.mul (p 2)), (a.sin.mul (p 1)).add (a.cos.mul (p 2)),
    p 3]

/-- The rotating velocity is as smooth as the velocity. -/
theorem contDiff_rotatingVelocity {n : WithTop ℕ∞} (Ω : ℝ) (hv : ContDiff ℝ n v) :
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
theorem partialDeriv_comp_rotating {a : ScalarField} {x : Event}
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
theorem partialDeriv_rotateBack {w : VectorField} {x : Event}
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

/-- The derivatives of the rotating velocity. -/
theorem partialDeriv_rotatingVelocity {x : Event}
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

/-- The pressure gradient in the rotating frame. -/
theorem partialDeriv_succ_pressure {x : Event}
    (hp : DifferentiableAt ℝ p (rotatingEvent Ω x)) (i : Fin 3) :
    partialDeriv i.succ (fun y => p (rotatingEvent Ω y)) x
      = rotateBack Ω (x 0) (fun j => partialDeriv j.succ p (rotatingEvent Ω x)) i := by
  rw [partialDeriv_comp_rotating hp]
  fin_cases i <;> rfl

/-- A vector vanishes exactly if its components in the rotating frame vanish. -/
theorem forall_rotateBack_eq_zero (Ω t : ℝ) (w : Fin 3 → ℝ) :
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

/-- Every event is seen in the rotating frame. -/
theorem rotatingEvent_surjective (Ω : ℝ) : Function.Surjective (rotatingEvent Ω) :=
  fun x => ⟨rotatingEvent (-Ω) x, by simpa using rotatingEvent_neg (-Ω) x⟩

/-- A scalar field is as smooth in both frames. -/
theorem contDiff_comp_rotating_iff {n : WithTop ℕ∞} (Ω : ℝ) (a : ScalarField) :
    ContDiff ℝ n (fun x => a (rotatingEvent Ω x)) ↔ ContDiff ℝ n a := by
  refine ⟨fun h => ?_, fun h => h.comp (contDiff_rotating Ω)⟩
  have e : a = fun x => a (rotatingEvent Ω (rotatingEvent (-Ω) x)) := by
    funext x
    have := rotatingEvent_neg (-Ω) x
    rw [neg_neg] at this
    rw [this]
  rw [e]
  exact h.comp (contDiff_rotating (-Ω))

/-- The velocity is as smooth in both frames. -/
theorem contDiff_rotatingVelocity_iff {n : WithTop ℕ∞} (Ω : ℝ) (v : VectorField) :
    ContDiff ℝ n (rotatingVelocity Ω v) ↔ ContDiff ℝ n v :=
  ⟨fun h => rotatingVelocity_neg Ω v ▸ contDiff_rotatingVelocity (-Ω) h,
    contDiff_rotatingVelocity Ω⟩

end PhysicsMath.FluidDynamics.Rotating
