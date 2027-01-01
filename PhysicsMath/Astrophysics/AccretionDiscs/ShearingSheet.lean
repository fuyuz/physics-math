module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import PhysicsMath.FluidDynamics.Rotating.Basic
public import PhysicsMath.PlasmaPhysics.Magnetohydrodynamics.Basic

/-!
# The local equations of a magnetized disc

Near one radius of a disc, in the frame that rotates with the angular velocity `Ω` there, the gas
has the shear flow `-q Ω x ŷ` (`x` radial, `y` azimuthal, `z` vertical; `q = -d ln Ω/d ln r`,
`3/2` for Kepler) in the field `B₀ ẑ`. Horizontal disturbances `u`, `b` that depend only on `z` and
`t` obey four linear equations, and together with the total pressure `p + |b|²/2 = const` they are
**exact** solutions of the nonlinear equations of incompressible ideal magnetohydrodynamics.

## Physical assumptions
- Ideal magnetohydrodynamics (`PlasmaPhysics/Magnetohydrodynamics/Basic.lean`) with a constant
  density `ρ`, incompressible, in the rotating frame with the Coriolis force and the **tidal force**
  `2 q Ω² x x̂` of gravity and the centrifugal force, expanded at one radius (an input).
  The vertical component of gravity is left out. Heaviside–Lorentz units.

## Main definitions
- `SolvesShearingSheetMHD ρ Ω q v B p`: the full nonlinear equations
- `SolvesLocalDisc Ω q ρ B₀ ux uy bx bφ`: the four local equations, for real or complex amplitudes
- `shearVelocity`, `shearField`, `shearPressure`

## Main results
- `solvesShearingSheetMHD_iff`: the four equations are exactly the full equations for these fields

## Not covered
Vertical stratification, compressibility, resistivity and viscosity, the turbulence that follows.

## References
- S. A. Balbus, J. F. Hawley, *A powerful local shear instability in weakly magnetized disks. I*,
  Astrophys. J. **376**, 214 (1991)
- J. Goodman, G. Xu, *Parasitic instabilities in magnetized, differentially rotating disks*,
  Astrophys. J. **432**, 213 (1994)
-/

@[expose] public section

open Function Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.FluidDynamics.Rotating PhysicsMath.PlasmaPhysics

namespace PhysicsMath.Astrophysics.AccretionDiscs

/-- The four **local equations** of a magnetized disc for the horizontal velocity `(ux, uy)` and
field `(bx, bφ)` of disturbances that depend on `(t, z)`; `bφ` is the azimuthal component `b_y`.
The fields are real, or complex for plane waves. -/
structure SolvesLocalDisc {𝕜 : Type*} [RCLike 𝕜] (Ω q ρ B₀ : ℝ) (ux uy bx bφ : ℝ → ℝ → 𝕜) :
    Prop where
  contDiff_ux : ContDiff ℝ 1 (uncurry ux)
  contDiff_uy : ContDiff ℝ 1 (uncurry uy)
  contDiff_bx : ContDiff ℝ 1 (uncurry bx)
  contDiff_bφ : ContDiff ℝ 1 (uncurry bφ)
  /-- `∂_t u_x - 2Ω u_y = (B₀/ρ) ∂_z b_x`. -/
  momentum_x : ∀ t z, deriv (fun s => ux s z) t - 2 * (Ω : 𝕜) * uy t z
    = (B₀ : 𝕜) / (ρ : 𝕜) * deriv (bx t) z
  /-- `∂_t u_y + (2-q) Ω u_x = (B₀/ρ) ∂_z b_y`. -/
  momentum_y : ∀ t z, deriv (fun s => uy s z) t + (2 - (q : 𝕜)) * (Ω : 𝕜) * ux t z
    = (B₀ : 𝕜) / (ρ : 𝕜) * deriv (bφ t) z
  /-- `∂_t b_x = B₀ ∂_z u_x`. -/
  induction_x : ∀ t z, deriv (fun s => bx s z) t = (B₀ : 𝕜) * deriv (ux t) z
  /-- `∂_t b_y = B₀ ∂_z u_y - q Ω b_x`. -/
  induction_y : ∀ t z, deriv (fun s => bφ s z) t
    = (B₀ : 𝕜) * deriv (uy t) z - (q : 𝕜) * (Ω : 𝕜) * bx t z

/-- The velocity: the shear flow `-qΩx ŷ` plus the horizontal disturbance. The coordinates of an
event are `(t, x, y, z)`. -/
def shearVelocity (Ω q : ℝ) (ux uy : ℝ → ℝ → ℝ) : VectorField :=
  fun x => ![ux (x 0) (x 3), -(q * Ω * x 1) + uy (x 0) (x 3), 0]

/-- The magnetic field: the vertical field `B₀` plus the horizontal disturbance. -/
def shearField (B₀ : ℝ) (bx bφ : ℝ → ℝ → ℝ) : VectorField :=
  fun x => ![bx (x 0) (x 3), bφ (x 0) (x 3), B₀]

/-- The gas pressure `P - |b|²/2`: the total pressure is uniform. -/
noncomputable def shearPressure (P : ℝ) (bx bφ : ℝ → ℝ → ℝ) : ScalarField :=
  fun x => P - (bx (x 0) (x 3) ^ 2 + bφ (x 0) (x 3) ^ 2) / 2

/-- The force per mass in the rotating frame: Coriolis `-2Ω ẑ × v` and the tidal force
`2qΩ² x x̂`. -/
def sheetForce (Ω q : ℝ) (v : VectorField) : VectorField :=
  fun x => -coriolis Ω v x + ![2 * q * Ω ^ 2 * x 1, 0, 0]

/-- The equations of incompressible ideal magnetohydrodynamics with the constant density `ρ` in the
rotating frame of the shearing sheet. -/
structure SolvesShearingSheetMHD (ρ Ω q : ℝ) (v B : VectorField) (p : ScalarField) : Prop where
  continuity : SolvesContinuity (fun _ => ρ) v
  induction : SolvesInduction v B
  contDiff_pressure : ContDiff ℝ 1 p
  div_velocity : ∀ x, spatialDiv v x = 0
  div_field : ∀ x, spatialDiv B x = 0
  /-- Mass times acceleration is the force of the pressure and the field and of `sheetForce`. -/
  momentum : SolvesMomentum (fun _ => ρ) v (mhdStress p B) (sheetForce Ω q v)

variable {Ω q ρ B₀ P : ℝ} {ux uy bx bφ f : ℝ → ℝ → ℝ}

private theorem contDiff_coordinate (i : Fin 4) : ContDiff ℝ 1 fun x : Event => x i :=
  contDiff_pi.1 contDiff_id i

private theorem contDiff_planar (hf : ContDiff ℝ 1 (uncurry f)) :
    ContDiff ℝ 1 fun x : Event => f (x 0) (x 3) :=
  hf.comp ((contDiff_coordinate 0).prodMk (contDiff_coordinate 3))

/-- The partial derivatives of a field that depends only on `t` and `z`. -/
private theorem partialDeriv_planar (hf : ContDiff ℝ 1 (uncurry f)) (x : Event) (κ : Fin 4) :
    partialDeriv κ (fun y : Event => f (y 0) (y 3)) x
      = (![deriv (fun s => f s (x 3)) (x 0), 0, 0, deriv (f (x 0)) (x 3)] : Fin 4 → ℝ) κ := by
  have hd := (hf.differentiable one_ne_zero (x 0, x 3)).hasFDerivAt
  have hL : HasFDerivAt (fun y : Event => (y 0, y 3))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)) x :=
    (hasFDerivAt_apply 0 x).prodMk (hasFDerivAt_apply 3 x)
  have ht : HasDerivAt (fun s => f s (x 3)) (fderiv ℝ (uncurry f) (x 0, x 3) (1, 0)) (x 0) :=
    hd.comp_hasDerivAt (f := fun s => (s, x 3)) (x 0)
      ((hasDerivAt_id' (x 0)).prodMk (hasDerivAt_const _ _))
  have hz : HasDerivAt (f (x 0)) (fderiv ℝ (uncurry f) (x 0, x 3) (0, 1)) (x 3) :=
    hd.comp_hasDerivAt (f := fun s => (x 0, s)) (x 3)
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' (x 3)))
  have h : HasFDerivAt (fun y : Event => f (y 0) (y 3))
      ((fderiv ℝ (uncurry f) (x 0, x 3)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3))) x :=
    HasFDerivAt.comp (g := uncurry f) x hd hL
  rw [partialDeriv, h.fderiv, ht.deriv, hz.deriv]
  fin_cases κ <;> simp [Prod.mk_zero_zero]

private theorem partialDeriv_coordinate (x : Event) (κ : Fin 4) (c : ℝ) :
    partialDeriv κ (fun y : Event => c * y 1) x = if κ = 1 then c else 0 := by
  have h : HasFDerivAt (fun y : Event => c * y 1)
      (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
    (hasFDerivAt_apply 1 x).const_mul c
  rw [partialDeriv, h.fderiv]
  simp [Pi.single_apply, eq_comm]

private theorem contDiff_shearVelocity (hx : ContDiff ℝ 1 (uncurry ux))
    (hy : ContDiff ℝ 1 (uncurry uy)) : ContDiff ℝ 1 (shearVelocity Ω q ux uy) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_planar hx
  · exact (contDiff_const.mul (contDiff_coordinate 1)).neg.add (contDiff_planar hy)
  · exact contDiff_const

private theorem contDiff_shearField (hx : ContDiff ℝ 1 (uncurry bx))
    (hy : ContDiff ℝ 1 (uncurry bφ)) : ContDiff ℝ 1 (shearField B₀ bx bφ) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_planar hx
  · exact contDiff_planar hy
  · exact contDiff_const

/-- The partial derivatives of the velocity. -/
private theorem partialDeriv_shearVelocity (hx : ContDiff ℝ 1 (uncurry ux))
    (hy : ContDiff ℝ 1 (uncurry uy)) (x : Event) (κ : Fin 4) :
    partialDeriv κ (fun y => shearVelocity Ω q ux uy y 0) x
        = (![deriv (fun s => ux s (x 3)) (x 0), 0, 0, deriv (ux (x 0)) (x 3)] : Fin 4 → ℝ) κ ∧
      partialDeriv κ (fun y => shearVelocity Ω q ux uy y 1) x
        = (![deriv (fun s => uy s (x 3)) (x 0), -(q * Ω), 0, deriv (uy (x 0)) (x 3)]
            : Fin 4 → ℝ) κ ∧
      partialDeriv κ (fun y => shearVelocity Ω q ux uy y 2) x = 0 := by
  refine ⟨partialDeriv_planar hx x κ, ?_, partialDeriv_const κ (0 : ℝ) x⟩
  have e : (fun y => shearVelocity Ω q ux uy y 1)
      = fun y => -(q * Ω) * y 1 + uy (y 0) (y 3) := by
    funext y
    simp [shearVelocity]
  rw [e, partialDeriv_add
    (((contDiff_const.mul (contDiff_coordinate 1)).differentiable one_ne_zero) x)
    ((contDiff_planar hy).differentiable one_ne_zero x), partialDeriv_coordinate,
    partialDeriv_planar hy]
  fin_cases κ <;> simp

private theorem partialDeriv_shearField (hx : ContDiff ℝ 1 (uncurry bx))
    (hy : ContDiff ℝ 1 (uncurry bφ)) (x : Event) (κ : Fin 4) :
    partialDeriv κ (fun y => shearField B₀ bx bφ y 0) x
        = (![deriv (fun s => bx s (x 3)) (x 0), 0, 0, deriv (bx (x 0)) (x 3)] : Fin 4 → ℝ) κ ∧
      partialDeriv κ (fun y => shearField B₀ bx bφ y 1) x
        = (![deriv (fun s => bφ s (x 3)) (x 0), 0, 0, deriv (bφ (x 0)) (x 3)] : Fin 4 → ℝ) κ ∧
      partialDeriv κ (fun y => shearField B₀ bx bφ y 2) x = 0 :=
  ⟨partialDeriv_planar hx x κ, partialDeriv_planar hy x κ, partialDeriv_const κ B₀ x⟩

private theorem div_shearVelocity (hx : ContDiff ℝ 1 (uncurry ux))
    (hy : ContDiff ℝ 1 (uncurry uy)) (x : Event) :
    spatialDiv (shearVelocity Ω q ux uy) x = 0 := by
  simp [spatialDiv, Fin.sum_univ_three, partialDeriv_shearVelocity hx hy,
    show (2 : Fin 3).succ = 3 from rfl]

private theorem div_shearField (hx : ContDiff ℝ 1 (uncurry bx))
    (hy : ContDiff ℝ 1 (uncurry bφ)) (x : Event) :
    spatialDiv (shearField B₀ bx bφ) x = 0 := by
  simp [spatialDiv, Fin.sum_univ_three, partialDeriv_shearField hx hy,
    show (2 : Fin 3).succ = 3 from rfl]

/-- The components of the induction equation. -/
private theorem curl_shear (hux : ContDiff ℝ 1 (uncurry ux)) (huy : ContDiff ℝ 1 (uncurry uy))
    (hbx : ContDiff ℝ 1 (uncurry bx)) (hbz : ContDiff ℝ 1 (uncurry bφ)) (x : Event) :
    spatialCurl (fun y => shearVelocity Ω q ux uy y ⨯₃ shearField B₀ bx bφ y) x
      = ![B₀ * deriv (ux (x 0)) (x 3),
          B₀ * deriv (uy (x 0)) (x 3) - q * Ω * bx (x 0) (x 3), 0] := by
  have hv := contDiff_pi.1 (contDiff_shearVelocity (Ω := Ω) (q := q) hux huy)
  have hB := contDiff_pi.1 (contDiff_shearField (B₀ := B₀) hbx hbz)
  have dv := fun i => (hv i).differentiable one_ne_zero x
  have dB := fun i => (hB i).differentiable one_ne_zero x
  have hc : ∀ (κ : Fin 4) (i j : Fin 3),
      partialDeriv κ (fun y => shearVelocity Ω q ux uy y i * shearField B₀ bx bφ y j
          - shearVelocity Ω q ux uy y j * shearField B₀ bx bφ y i) x
        = partialDeriv κ (fun y => shearVelocity Ω q ux uy y i) x * shearField B₀ bx bφ x j
          + shearVelocity Ω q ux uy x i * partialDeriv κ (fun y => shearField B₀ bx bφ y j) x
          - (partialDeriv κ (fun y => shearVelocity Ω q ux uy y j) x * shearField B₀ bx bφ x i
            + shearVelocity Ω q ux uy x j
              * partialDeriv κ (fun y => shearField B₀ bx bφ y i) x) := by
    intro κ i j
    rw [partialDeriv_sub ((dv i).fun_mul (dB j)) ((dv j).fun_mul (dB i)),
      partialDeriv_mul (dv i) (dB j), partialDeriv_mul (dv j) (dB i)]
  funext i
  fin_cases i <;>
    simp only [spatialCurl, cross_apply, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, hc, partialDeriv_shearVelocity hux huy,
      partialDeriv_shearField hbx hbz] <;>
    simp [shearVelocity, shearField] <;> ring

private theorem contDiff_shearPressure (hbx : ContDiff ℝ 1 (uncurry bx))
    (hbz : ContDiff ℝ 1 (uncurry bφ)) : ContDiff ℝ 1 (shearPressure P bx bφ) :=
  contDiff_const.sub ((((contDiff_planar hbx).pow 2).add ((contDiff_planar hbz).pow 2)).div_const
    2)

/-- The flow has no sources, so that the constant density obeys the continuity equation. -/
private theorem solvesContinuity_shearVelocity (ρ : ℝ) (hux : ContDiff ℝ 1 (uncurry ux))
    (huy : ContDiff ℝ 1 (uncurry uy)) :
    SolvesContinuity (fun _ => ρ) (shearVelocity Ω q ux uy) := by
  have hv := contDiff_shearVelocity (Ω := Ω) (q := q) hux huy
  refine ⟨contDiff_const, hv, fun x => ?_⟩
  have e : spatialDiv (fun y j => ρ * shearVelocity Ω q ux uy y j) x
      = ρ * spatialDiv (shearVelocity Ω q ux uy) x := by
    simp only [spatialDiv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      partialDeriv_const_mul ρ ((contDiff_pi.1 hv i).differentiable one_ne_zero x)
  rw [partialDeriv_const, e, div_shearVelocity hux huy, mul_zero, add_zero]

/-- The total pressure `p + |B|²/2` is uniform: its partial derivatives vanish. -/
private theorem partialDeriv_totalPressure_shear (hbx : ContDiff ℝ 1 (uncurry bx))
    (hbz : ContDiff ℝ 1 (uncurry bφ)) (x : Event) (κ : Fin 4) :
    partialDeriv κ (shearPressure P bx bφ) x
      + partialDeriv κ (fun y => shearField B₀ bx bφ y ⬝ᵥ shearField B₀ bx bφ y / 2) x = 0 := by
  have hB2 : ContDiff ℝ 1 fun y => shearField B₀ bx bφ y ⬝ᵥ shearField B₀ bx bφ y / 2 := by
    have := contDiff_pi.1 (contDiff_shearField (B₀ := B₀) hbx hbz)
    simp only [dotProduct, Fin.sum_univ_three]
    exact ((((this 0).mul (this 0)).add ((this 1).mul (this 1))).add
      ((this 2).mul (this 2))).div_const _
  rw [← partialDeriv_add ((contDiff_shearPressure hbx hbz).differentiable one_ne_zero x)
    (hB2.differentiable one_ne_zero x)]
  have e : (fun y => shearPressure P bx bφ y
        + shearField B₀ bx bφ y ⬝ᵥ shearField B₀ bx bφ y / 2) = fun _ => P + B₀ ^ 2 / 2 := by
    funext y
    simp only [shearPressure, shearField, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e, partialDeriv_const]

/-- The force of the pressure and of the field is the tension of the vertical field,
`B₀ ∂_z b`. -/
private theorem tensorDivergence_mhdStress_shear (hbx : ContDiff ℝ 1 (uncurry bx))
    (hbz : ContDiff ℝ 1 (uncurry bφ)) (x : Event) (i : Fin 3) :
    tensorDivergence (mhdStress (shearPressure P bx bφ) (shearField B₀ bx bφ)) x i
      = (![B₀ * deriv (bx (x 0)) (x 3), B₀ * deriv (bφ (x 0)) (x 3), 0] : Fin 3 → ℝ) i := by
  have hp := (contDiff_shearPressure (P := P) hbx hbz).differentiable one_ne_zero x
  have hB := (contDiff_shearField (B₀ := B₀) hbx hbz).differentiable one_ne_zero x
  have hc : convectiveDeriv (shearField B₀ bx bφ) (shearField B₀ bx bφ) x i
      = (![B₀ * deriv (bx (x 0)) (x 3), B₀ * deriv (bφ (x 0)) (x 3), 0] : Fin 3 → ℝ) i := by
    fin_cases i <;>
      simp only [convectiveDeriv, Fin.sum_univ_three, Fin.reduceFinMk, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl,
        partialDeriv_shearField hbx hbz] <;>
      simp [shearField]
  rw [tensorDivergence_mhdStress hp hB (div_shearField hbx hbz x), magneticForce_eq hB,
    Pi.sub_apply, hc]
  simp only [spatialGradient]
  linear_combination -partialDeriv_totalPressure_shear (P := P) (B₀ := B₀) hbx hbz x i.succ

/-- The induction equation at one event. -/
private theorem induction_shear_iff (hux : ContDiff ℝ 1 (uncurry ux))
    (huy : ContDiff ℝ 1 (uncurry uy)) (hbx : ContDiff ℝ 1 (uncurry bx))
    (hbz : ContDiff ℝ 1 (uncurry bφ)) (x : Event) :
    (∀ i, partialDeriv 0 (fun y => shearField B₀ bx bφ y i) x
        = spatialCurl (fun y => shearVelocity Ω q ux uy y ⨯₃ shearField B₀ bx bφ y) x i) ↔
      deriv (fun s => bx s (x 3)) (x 0) = B₀ * deriv (ux (x 0)) (x 3) ∧
        deriv (fun s => bφ s (x 3)) (x 0)
          = B₀ * deriv (uy (x 0)) (x 3) - q * Ω * bx (x 0) (x 3) := by
  rw [curl_shear hux huy hbx hbz, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [partialDeriv_shearField hbx hbz]

/-- The balance of momentum at one event. -/
private theorem momentum_shear_iff (hρ : ρ ≠ 0) (hux : ContDiff ℝ 1 (uncurry ux))
    (huy : ContDiff ℝ 1 (uncurry uy)) (hbx : ContDiff ℝ 1 (uncurry bx))
    (hbz : ContDiff ℝ 1 (uncurry bφ)) (x : Event) :
    (∀ i, ρ * materialDeriv (shearVelocity Ω q ux uy) (fun y => shearVelocity Ω q ux uy y i) x
        = tensorDivergence (mhdStress (shearPressure P bx bφ) (shearField B₀ bx bφ)) x i
          + ρ * sheetForce Ω q (shearVelocity Ω q ux uy) x i) ↔
      deriv (fun s => ux s (x 3)) (x 0) - 2 * Ω * uy (x 0) (x 3)
          = B₀ / ρ * deriv (bx (x 0)) (x 3) ∧
        deriv (fun s => uy s (x 3)) (x 0) + (2 - q) * Ω * ux (x 0) (x 3)
          = B₀ / ρ * deriv (bφ (x 0)) (x 3) := by
  simp only [tensorDivergence_mhdStress_shear hbx hbz, materialDeriv, Fin.sum_univ_three,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl]
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, partialDeriv_shearVelocity hux huy]
  simp only [shearVelocity, sheetForce, coriolis, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.add_apply, Pi.neg_apply, mul_zero, add_zero, neg_zero, and_true]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hρ, eq_div_iff hρ]
  refine and_congr ?_ ?_ <;> constructor <;> intro h <;> linear_combination h

/-- **The local equations are exact**: the shear flow with the disturbances and the uniform total
pressure solves the nonlinear equations of incompressible magnetohydrodynamics in the rotating frame
if and only if the disturbances obey the four linear equations. -/
theorem solvesShearingSheetMHD_iff (hρ : ρ ≠ 0) (hux : ContDiff ℝ 1 (uncurry ux))
    (huy : ContDiff ℝ 1 (uncurry uy)) (hbx : ContDiff ℝ 1 (uncurry bx))
    (hbz : ContDiff ℝ 1 (uncurry bφ)) :
    SolvesShearingSheetMHD ρ Ω q (shearVelocity Ω q ux uy) (shearField B₀ bx bφ)
        (shearPressure P bx bφ) ↔
      SolvesLocalDisc Ω q ρ B₀ ux uy bx bφ := by
  have hv := contDiff_shearVelocity (Ω := Ω) (q := q) hux huy
  have hB := contDiff_shearField (B₀ := B₀) hbx hbz
  have hp := contDiff_shearPressure (P := P) hbx hbz
  constructor
  · intro h
    have hi := fun t z => (induction_shear_iff hux huy hbx hbz ![t, 0, 0, z]).1 (h.induction.eq _)
    have hm := fun t z =>
      (momentum_shear_iff hρ hux huy hbx hbz ![t, 0, 0, z]).1 (h.momentum.eq _)
    refine ⟨hux, huy, hbx, hbz, fun t z => ?_, fun t z => ?_, fun t z => ?_, fun t z => ?_⟩
    · simpa using (hm t z).1
    · simpa using (hm t z).2
    · simpa using (hi t z).1
    · simpa using (hi t z).2
  · intro h
    refine ⟨solvesContinuity_shearVelocity ρ hux huy,
      ⟨hv, hB, fun x => (induction_shear_iff hux huy hbx hbz x).2 ⟨?_, ?_⟩⟩, hp,
      div_shearVelocity hux huy, div_shearField hbx hbz,
      ⟨hv, contDiff_mhdStress hp hB,
        fun x => (momentum_shear_iff hρ hux huy hbx hbz x).2 ⟨?_, ?_⟩⟩⟩
    · simpa using h.induction_x (x 0) (x 3)
    · simpa using h.induction_y (x 0) (x 3)
    · simpa using h.momentum_x (x 0) (x 3)
    · simpa using h.momentum_y (x 0) (x 3)

end PhysicsMath.Astrophysics.AccretionDiscs
