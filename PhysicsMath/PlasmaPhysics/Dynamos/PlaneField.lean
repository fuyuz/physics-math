module

public import PhysicsMath.PlasmaPhysics.Dynamos.Induction

/-!
# A plane field has no dynamo

For a flow and a magnetic field in the plane `(x₁, x₂)` that do not depend on `x₃`, the field is
given by a potential `A`, `B = (∂₂A, -∂₁A, 0)`, and the induction equation follows from
`∂_t A + v·∇A = η ΔA`: the potential is carried by the flow and diffuses. For an incompressible
flow and periodic fields, such a field cannot be sustained: see `PlaneFieldDecay.lean`.

## Physical assumptions
The equations describe a system (`IsPlaneAdvection`); they are not postulates.
- The induction equation with a constant resistivity, for a given velocity (`Induction.lean`).
- The flow is in the plane, incompressible, and like the potential independent of `x₃`.
- The solution is defined for all times.

## Main definitions
- `planeField`, `IsPlaneAdvection`

## Main results
- `IsPlaneAdvection.solvesResistiveInduction`: the field solves the induction equation

## Not covered
Fields with a component out of the plane.

## References
- T. G. Cowling, *The Magnetic Field of Sunspots*, Mon. Not. R. Astron. Soc. **94**, 39 (1933)
- Ya. B. Zeldovich, *The magnetic field in the two-dimensional motion of a conducting turbulent
  liquid*, Sov. Phys. JETP **4**, 460 (1957)
-/

@[expose] public section

open MeasureTheory Set Real Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

/-- The magnetic field `(∂₂A, -∂₁A, 0)` of the potential `A`. -/
noncomputable def planeField (A : ScalarField) : VectorField :=
  fun x => ![partialDeriv 2 A x, -partialDeriv 1 A x, 0]

/-- The potential `A` of a plane field in a plane incompressible flow `v`:
`∂_t A + v·∇A = η ΔA`, and nothing depends on `x₃`. -/
structure IsPlaneAdvection (η : ℝ) (v : VectorField) (A : ScalarField) : Prop where
  contDiff_velocity : ContDiff ℝ 1 v
  contDiff_potential : ContDiff ℝ 2 A
  /-- The flow stays in the plane. -/
  velocity_plane : ∀ x, v x 2 = 0
  potential_invariant : ∀ x, partialDeriv 3 A x = 0
  velocity_invariant : ∀ x i, partialDeriv 3 (fun y => v y i) x = 0
  div_free : ∀ x, spatialDiv v x = 0
  eq : ∀ x, materialDeriv v A x = η * spatialLaplacian A x

variable {η : ℝ} {v : VectorField} {A : ScalarField} {G : Fin 2 → ℝ}

/-- **The field of the potential solves the induction equation** with resistance. -/
theorem IsPlaneAdvection.solvesResistiveInduction (h : IsPlaneAdvection η v A)
    (hA : ContDiff ℝ 3 A) : SolvesResistiveInduction η v (planeField A) := by
  have hd : ∀ κ : Fin 4, ContDiff ℝ 2 (partialDeriv κ A) := fun κ =>
    contDiff_partialDeriv (n := 2) hA
  have hB : ContDiff ℝ 2 (planeField A) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact hd 2
    · exact (hd 1).neg
    · exact contDiff_const
  refine ⟨h.contDiff_velocity, hB, fun x i => ?_⟩
  set w : ScalarField := fun y => partialDeriv 0 A y - η * spatialLaplacian A y with hw
  have hcross : (fun y => v y ⨯₃ planeField A y) = fun y => ![0, 0, w y] := by
    funext y
    have e := h.eq y
    have e1 : (0 : Fin 3).succ = 1 := rfl
    have e2 : (1 : Fin 3).succ = 2 := rfl
    have e3 : (2 : Fin 3).succ = 3 := rfl
    simp only [materialDeriv, Fin.sum_univ_three, e1, e2, e3, h.velocity_plane, zero_mul,
      add_zero] at e
    have : w y = v y 0 * (-partialDeriv 1 A y) - v y 1 * partialDeriv 2 A y := by
      simp only [hw]
      linear_combination e
    rw [cross_apply, this]
    simp [planeField, h.velocity_plane]
  have hlapd : ∀ κ : Fin 4, spatialLaplacian (partialDeriv κ A) x
      = partialDeriv κ (spatialLaplacian A) x := by
    intro κ
    have e : spatialLaplacian A
        = fun y => ∑ j : Fin 3, partialDeriv j.succ (partialDeriv j.succ A) y := rfl
    have hdd : ∀ j : Fin 3, ContDiff ℝ 1 (partialDeriv j.succ (partialDeriv j.succ A)) :=
      fun j => contDiff_partialDeriv (n := 1) (hd _)
    rw [e, partialDeriv_sum fun j _ => (hdd j).differentiable one_ne_zero x]
    refine Finset.sum_congr rfl fun j _ => ?_
    have c : partialDeriv j.succ (partialDeriv κ A) = partialDeriv κ (partialDeriv j.succ A) :=
      funext fun y => partialDeriv_comm (hA.of_le (by norm_num)) _ _ _
    rw [c]
    exact partialDeriv_comm (hd _) _ _ _
  have hlapc : Differentiable ℝ (spatialLaplacian A) :=
    (ContDiff.sum fun j (_ : j ∈ Finset.univ) =>
      contDiff_partialDeriv (n := 1) (i := Fin.succ j) (hd j.succ)).differentiable one_ne_zero
  have hw' : ∀ κ : Fin 4, partialDeriv κ w x
      = partialDeriv 0 (partialDeriv κ A) x - η * spatialLaplacian (partialDeriv κ A) x := by
    intro κ
    rw [hw, partialDeriv_sub ((hd 0).differentiable two_ne_zero x) ((hlapc x).const_mul _),
      partialDeriv_const_mul _ (hlapc x), hlapd,
      partialDeriv_comm (hA.of_le (by norm_num)) κ 0]
  have hw3 : partialDeriv 3 (fun _ : Event => (0 : ℝ)) x = 0 := partialDeriv_const _ _ _
  rw [hcross]
  have z : spatialLaplacian (fun _ : Event => (0 : ℝ)) x = 0 := by
    have h0 : ∀ κ : Fin 4, partialDeriv κ (fun _ : Event => (0 : ℝ)) = fun _ => 0 := fun κ =>
      funext fun y => partialDeriv_const κ (0 : ℝ) y
    simp only [spatialLaplacian, h0, partialDeriv_const, Finset.sum_const_zero]
  have hneg : spatialLaplacian (fun y => -partialDeriv 1 A y) x
      = -spatialLaplacian (partialDeriv 1 A) x := by
    have e : ∀ j : Fin 3, partialDeriv j.succ (fun y => -partialDeriv 1 A y)
        = fun y => -partialDeriv j.succ (partialDeriv 1 A) y := fun j =>
      funext fun y => partialDeriv_neg
    simp only [spatialLaplacian, e, partialDeriv_neg, Finset.sum_neg_distrib]
  fin_cases i
  · simp only [Fin.zero_eta, planeField, spatialCurl, cons_val_zero, cons_val_one, cons_val,
      partialDeriv_const]
    rw [hw']
    ring
  · simp only [Fin.mk_one, planeField, spatialCurl, cons_val_one, cons_val_zero, cons_val,
      partialDeriv_neg, partialDeriv_const, hneg]
    rw [hw']
    ring
  · simp [planeField, spatialCurl, z]

end PhysicsMath.PlasmaPhysics
