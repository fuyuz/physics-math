module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.ContinuumMechanics.Foundations.Equations
public import PhysicsMath.Electromagnetism.Maxwell.ThreeVector
public import PhysicsMath.Mathematics.CrossCurl

/-!
# Ideal magnetohydrodynamics

A conducting fluid without resistance in a magnetic field. In the rest frame of each part of the
fluid there is no electric field (Ohm's law with infinite conductivity), so `E = -v × B`, and
Faraday's law becomes the **induction equation** `∂_t B = ∇ × (v × B)`. The force per volume of the
field on the fluid is `j × B` with `j = ∇ × B`; with the balance of momentum of an ideal fluid this
gives `ρ (∂_t v + (v·∇) v) = -∇p + (∇ × B) × B`.

## Physical assumptions
The equations describe a system (`SolvesIdealMHD`); they are not postulates of this file.
- Maxwell's equations (`faraday`, `SolvesMaxwell.ampere`) in Heaviside–Lorentz units with `c = 1`.
- Ideal Ohm's law `E = -v × B`: no resistance, and no Hall or electron pressure terms. It is an
  approximation and is not derived from the motion of the particles.
- The balance of mass (`SolvesContinuity`) and Cauchy's equation of motion of an ideal fluid
  (`ContinuumMechanics/`, `FluidDynamics/Ideal/`), with the force of the field.
- The fluid is neutral and slow: the displacement current `∂_t E` and the force on a net charge are
  neglected.

The relation between pressure and density (an equation of state, or incompressibility) is left open.

## Main definitions
- `SolvesInduction v B`: the induction equation
- `magneticForce B`: `(∇ × B) × B`
- `mhdStress p B`: the stress `-(p + B²/2) δ_ij + B_i B_j`
- `SolvesIdealMHD ρ v p B`: the equations of ideal magnetohydrodynamics

## Main results
- `solvesInduction_of_faraday`: ideal Ohm's law and Faraday's law give the induction equation
- `magneticForce_eq`: `(∇ × B) × B = (B·∇) B - ∇(B²/2)`
- `tensorDivergence_mhdStress`: for `∇·B = 0` the force of the field and of the pressure is the
  divergence of `mhdStress`: a pressure `B²/2` and a tension `B_i B_j` along the lines
- `SolvesIdealMHD.solvesMomentum`, `solvesIdealMHD_of_solvesMomentum`: the equation of motion is
  Cauchy's equation with this stress
- `SolvesInduction.spatialDiv_eq`: `∇·B` does not change in time, so `∇·B = 0` is preserved

## Not covered
- Resistance, viscosity, reconnection, shocks and other discontinuities.
- Boundaries and confined plasmas, their equilibria and instabilities.
- The derivation of the equations from the motion of the particles.

## References
- H. Alfvén, *Existence of electromagnetic-hydrodynamic waves*, Nature **150**, 405 (1942)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.Electromagnetism.Maxwell
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

/-- The force per volume `(∇ × B) × B` of a magnetic field on the currents that generate it, when
the displacement current is neglected. -/
noncomputable def magneticForce (B : VectorField) (x : Event) : Fin 3 → ℝ :=
  spatialCurl B x ⨯₃ B x

/-- The stress of a conducting ideal fluid: the pressure `p` and the pressure `B²/2` of the field,
and the tension `B_i B_j` along the field lines. -/
noncomputable def mhdStress (p : ScalarField) (B : VectorField) : TensorField :=
  fun x => Matrix.of fun i j => -(if i = j then p x + B x ⬝ᵥ B x / 2 else 0) + B x i * B x j

/-- The **induction equation** `∂_t B = ∇ × (v × B)` of a perfectly conducting fluid with the
velocity `v`. -/
structure SolvesInduction (v B : VectorField) : Prop where
  contDiff_velocity : ContDiff ℝ 1 v
  contDiff_field : ContDiff ℝ 1 B
  /-- The field changes by the curl of `v × B`. -/
  eq : ∀ x i, partialDeriv 0 (fun y => B y i) x = spatialCurl (fun y => v y ⨯₃ B y) x i

/-- The equations of **ideal magnetohydrodynamics** for the density `ρ`, the velocity `v`, the
pressure `p` and the magnetic field `B`. -/
structure SolvesIdealMHD (ρ : ScalarField) (v : VectorField) (p : ScalarField) (B : VectorField) :
    Prop where
  /-- Balance of mass. -/
  continuity : SolvesContinuity ρ v
  /-- Faraday's law with ideal Ohm's law. -/
  induction : SolvesInduction v B
  contDiff_pressure : ContDiff ℝ 1 p
  /-- There are no magnetic charges. -/
  div_free : ∀ x, spatialDiv B x = 0
  /-- Mass times acceleration is the force of the pressure and of the magnetic field. -/
  momentum : ∀ x i, ρ x * materialDeriv v (fun y => v y i) x
    = -partialDeriv i.succ p x + magneticForce B x i

variable {ρ p : ScalarField} {v B : VectorField}

/-- **Ideal Ohm's law and Faraday's law give the induction equation**: if the fields of a potential
satisfy `E = -v × B`, then `∂_t B = ∇ × (v × B)`. -/
theorem solvesInduction_of_faraday {A : Potential} (hA : ContDiff ℝ 2 A) (hv : ContDiff ℝ 1 v)
    (hE : ∀ x, electricField A x = -(v x ⨯₃ magneticField A x)) :
    SolvesInduction v (magneticField A) := by
  have hB : ContDiff ℝ 1 (magneticField A) := by
    refine contDiff_pi.2 fun i => ?_
    have h := contDiff_fieldStrength (n := 1) hA
    fin_cases i <;> exact h _ _
  refine ⟨hv, hB, fun x i => ?_⟩
  have h := faraday hA x i
  have hc : spatialCurl (electricField A) x i
      = -spatialCurl (fun y => v y ⨯₃ magneticField A y) x i := by
    have he : electricField A = fun y => -(v y ⨯₃ magneticField A y) := funext hE
    rw [he]
    fin_cases i <;>
      simp only [spatialCurl, Pi.neg_apply, partialDeriv_neg, Fin.reduceFinMk,
        Matrix.cons_val] <;> ring
  linear_combination h - hc

/-- `(∇ × B) × B = (B·∇) B - ∇(B²/2)`: tension and pressure of the field. -/
theorem magneticForce_eq {x : Event} (hB : DifferentiableAt ℝ B x) :
    magneticForce B x
      = convectiveDeriv B B x - spatialGradient (fun y => B y ⬝ᵥ B y / 2) x :=
  spatialCurl_cross_self hB

/-- For a field without sources, the force of the pressure and of the magnetic field is the
divergence of the stress `mhdStress`. -/
theorem tensorDivergence_mhdStress {x : Event} (hp : DifferentiableAt ℝ p x)
    (hB : DifferentiableAt ℝ B x) (hdiv : spatialDiv B x = 0) (i : Fin 3) :
    tensorDivergence (mhdStress p B) x i = -partialDeriv i.succ p x + magneticForce B x i := by
  have hB' := differentiableAt_pi.1 hB
  have hsq : DifferentiableAt ℝ (fun y => B y ⬝ᵥ B y / 2) x := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact ((((hB' 0).mul (hB' 0)).add ((hB' 1).mul (hB' 1))).add
      ((hB' 2).mul (hB' 2))).mul_const _
  have hterm : ∀ j, partialDeriv j.succ (fun y => mhdStress p B y i j) x
      = -(if i = j then partialDeriv j.succ p x
            + partialDeriv j.succ (fun y => B y ⬝ᵥ B y / 2) x else 0)
        + (partialDeriv j.succ (fun y => B y i) x * B x j
          + B x i * partialDeriv j.succ (fun y => B y j) x) := by
    intro j
    have hm : DifferentiableAt ℝ (fun y => B y i * B y j) x := (hB' i).mul (hB' j)
    have hq : DifferentiableAt ℝ
        (fun y => -(if i = j then p y + B y ⬝ᵥ B y / 2 else 0)) x := by
      split
      · exact (hp.add hsq).neg
      · exact differentiableAt_const _
    simp only [mhdStress, Matrix.of_apply]
    rw [partialDeriv_add hq hm, partialDeriv_mul (hB' i) (hB' j), partialDeriv_neg]
    split
    · rw [partialDeriv_add hp hsq]
    · rw [partialDeriv_const]
  have hdiv' : ∑ j, partialDeriv j.succ (fun y => B y j) x * B x i = 0 := by
    rw [← Finset.sum_mul]
    exact mul_eq_zero_of_left hdiv _
  rw [magneticForce_eq hB]
  simp only [tensorDivergence, hterm, Finset.sum_add_distrib, hdiv', add_zero,
    Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.sub_apply,
    convectiveDeriv, spatialGradient, mul_comm (B x _)]
  ring

theorem contDiff_mhdStress (hp : ContDiff ℝ 1 p) (hB : ContDiff ℝ 1 B) (i j : Fin 3) :
    ContDiff ℝ 1 fun x => mhdStress p B x i j := by
  have hB' := contDiff_pi.1 hB
  simp only [mhdStress, Matrix.of_apply]
  refine ContDiff.add ?_ ((hB' i).mul (hB' j))
  split
  · simp only [dotProduct, Fin.sum_univ_three]
    exact (hp.add (((((hB' 0).mul (hB' 0)).add ((hB' 1).mul (hB' 1))).add
      ((hB' 2).mul (hB' 2))).div_const _)).neg
  · exact contDiff_const

/-- **The equation of motion is Cauchy's equation** with the stress `mhdStress`. -/
theorem SolvesIdealMHD.solvesMomentum (h : SolvesIdealMHD ρ v p B) :
    SolvesMomentum ρ v (mhdStress p B) 0 := by
  refine ⟨h.induction.contDiff_velocity,
    contDiff_mhdStress h.contDiff_pressure h.induction.contDiff_field, fun x i => ?_⟩
  rw [tensorDivergence_mhdStress (h.contDiff_pressure.differentiable one_ne_zero x)
    (h.induction.contDiff_field.differentiable one_ne_zero x) (h.div_free x),
    h.momentum x i, Pi.zero_apply, Pi.zero_apply, mul_zero, add_zero]

/-- Conversely, the balance of mass, the induction equation, `∇·B = 0` and Cauchy's equation with
the stress `mhdStress` give the equations of ideal magnetohydrodynamics. -/
theorem solvesIdealMHD_of_solvesMomentum (hc : SolvesContinuity ρ v) (hi : SolvesInduction v B)
    (hp : ContDiff ℝ 1 p) (hdiv : ∀ x, spatialDiv B x = 0)
    (hm : SolvesMomentum ρ v (mhdStress p B) 0) : SolvesIdealMHD ρ v p B := by
  refine ⟨hc, hi, hp, hdiv, fun x i => ?_⟩
  rw [hm.eq x i, tensorDivergence_mhdStress (hp.differentiable one_ne_zero x)
    (hi.contDiff_field.differentiable one_ne_zero x) (hdiv x), Pi.zero_apply, Pi.zero_apply,
    mul_zero, add_zero]

/-- **`∇·B` does not change in time**: a field without magnetic charges at one time has none at any
time. -/
theorem SolvesInduction.spatialDiv_eq (h : SolvesInduction v B) (hv : ContDiff ℝ 2 v)
    (hB : ContDiff ℝ 2 B) (t t' : ℝ) (y : Fin 3 → ℝ) :
    spatialDiv B (event t y) = spatialDiv B (event t' y) := by
  have hvB : ContDiff ℝ 2 fun x => v x ⨯₃ B x := by
    have hv' := contDiff_pi.1 hv
    have hB' := contDiff_pi.1 hB
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val] <;>
      exact ((hv' _).mul (hB' _)).sub ((hv' _).mul (hB' _))
  have hzero : ∀ x, partialDeriv 0 (spatialDiv B) x = 0 := by
    intro x
    rw [partialDeriv_spatialDiv hB]
    have he : (fun y i => partialDeriv 0 (fun z => B z i) y)
        = spatialCurl (fun x => v x ⨯₃ B x) := funext fun y => funext fun i => h.eq y i
    rw [he, spatialDiv_spatialCurl hvB]
  have hd : Differentiable ℝ (spatialDiv B) :=
    (contDiff_spatialDiv (m := 1) hB).differentiable one_ne_zero
  have hder : ∀ s : ℝ, HasDerivAt (fun r => spatialDiv B (event r y)) 0 s := by
    intro s
    have hc : HasDerivAt (fun r => event r y) (Pi.single 0 1) s := by
      refine hasDerivAt_pi.2 fun κ => ?_
      refine Fin.cases ?_ (fun i => ?_) κ
      · simpa using hasDerivAt_id' s
      · simpa [Fin.succ_ne_zero] using hasDerivAt_const s (y i)
    exact ((hd _).hasFDerivAt.comp_hasDerivAt s hc).congr_deriv (hzero _)
  exact is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv)
    t t'

end PhysicsMath.PlasmaPhysics
