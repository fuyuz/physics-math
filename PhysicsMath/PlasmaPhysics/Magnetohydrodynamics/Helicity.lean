module

public import PhysicsMath.ContinuumMechanics.Foundations.BalanceLaw
public import PhysicsMath.PlasmaPhysics.Magnetohydrodynamics.Basic

/-!
# Magnetic helicity

With a vector potential `A`, `B = ∇ × A`, the density `A · B` of the magnetic helicity obeys a
local conservation law in ideal magnetohydrodynamics,
`∂_t (A·B) + ∇·((A·B) v + (φ - v·A) B) = 0`.

## Physical assumptions
- Ideal Ohm's law for the potentials: `E = -∂_t A - ∇φ = -v × B`, that is
  `∂_t A = v × (∇ × A) - ∇φ` (`SolvesPotentialInduction`). The scalar potential `φ` fixes the
  gauge and is arbitrary.
- Nothing about the density, the pressure or the motion of the fluid.

## Main definitions
- `SolvesPotentialInduction v A φ`: the induction equation for the vector potential
- `helicityFlux v A φ`: `(A·B) v + (φ - v·A) B`

## Main results
- `SolvesPotentialInduction.solvesInduction`: then `B = ∇ × A` solves the induction equation
- `SolvesPotentialInduction.helicity_conservation`: **the local conservation of helicity**
- `SolvesPotentialInduction.isBalanced_helicity`: the integral form, for every box

## Not covered
- The total helicity of a bounded plasma and its gauge invariance, which need boundary conditions.
- The topological meaning of the helicity as a linking number, and Taylor's relaxation.

## References
- L. Woltjer, *A theorem on force-free magnetic fields*, Proc. Natl. Acad. Sci. USA **44**,
  489 (1958)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.Electromagnetism.Maxwell
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

/-- **Ideal Ohm's law for the potentials**: `∂_t A = v × (∇ × A) - ∇φ`, with a twice continuously
differentiable vector potential `A` and scalar potential `φ`. -/
structure SolvesPotentialInduction (v A : VectorField) (φ : ScalarField) : Prop where
  contDiff_velocity : ContDiff ℝ 1 v
  contDiff_vectorPotential : ContDiff ℝ 2 A
  contDiff_scalarPotential : ContDiff ℝ 2 φ
  /-- `-∂_t A - ∇φ = -v × (∇ × A)`. -/
  eq : ∀ x i, partialDeriv 0 (fun y => A y i) x
    = (v x ⨯₃ spatialCurl A x) i - partialDeriv i.succ φ x

/-- The flux `(A·B) v + (φ - v·A) B` of the magnetic helicity, with `B = ∇ × A`. -/
noncomputable def helicityFlux (v A : VectorField) (φ : ScalarField) : VectorField :=
  fun x => (A x ⬝ᵥ spatialCurl A x) • v x + (φ x - v x ⬝ᵥ A x) • spatialCurl A x

variable {v A : VectorField} {φ : ScalarField}

private theorem contDiff_dotProduct {f g : VectorField} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 fun x => f x ⬝ᵥ g x :=
  ContDiff.sum fun i _ => (contDiff_pi.1 hf i).mul (contDiff_pi.1 hg i)

private theorem contDiff_cross {f g : VectorField} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 fun x => f x ⨯₃ g x := by
  have hf' := contDiff_pi.1 hf
  have hg' := contDiff_pi.1 hg
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val] <;>
    exact ((hf' _).mul (hg' _)).sub ((hf' _).mul (hg' _))

/-- The time derivative of `∇ × A` is the curl of the electric part `v × B` of `∂_t A`. -/
theorem SolvesPotentialInduction.partialDeriv_zero_curl (h : SolvesPotentialInduction v A φ)
    (x : Event) (i : Fin 3) :
    partialDeriv 0 (fun y => spatialCurl A y i) x
      = spatialCurl (fun y => v y ⨯₃ spatialCurl A y) x i := by
  have hA := h.contDiff_vectorPotential
  have hB : ContDiff ℝ 1 (spatialCurl A) := contDiff_spatialCurl (m := 1) hA
  have hE : ContDiff ℝ 1 fun y => v y ⨯₃ spatialCurl A y :=
    contDiff_cross h.contDiff_velocity hB
  have hφ : ContDiff ℝ 1 (spatialGradient φ) :=
    contDiff_pi.2 fun i => contDiff_spatialGradient (m := 1) h.contDiff_scalarPotential i
  -- time and space derivatives commute
  have hcomm : partialDeriv 0 (fun y => spatialCurl A y i) x
      = spatialCurl (fun y j => partialDeriv 0 (fun z => A z j) y) x i := by
    have hAj := contDiff_pi.1 hA
    have hd : ∀ (μ : Fin 4) (j : Fin 3), DifferentiableAt ℝ (partialDeriv μ fun y => A y j) x :=
      fun _ j => (contDiff_partialDeriv (n := 1) (hAj j)).differentiable one_ne_zero x
    fin_cases i <;>
      simp only [spatialCurl, Fin.reduceFinMk, Matrix.cons_val, partialDeriv_sub (hd _ _) (hd _ _),
        partialDeriv_comm (hAj _) 0]
  have he : (fun y j => partialDeriv 0 (fun z => A z j) y)
      = (fun y => v y ⨯₃ spatialCurl A y) - spatialGradient φ := by
    funext y j
    exact h.eq y j
  rw [hcomm, he, spatialCurl_sub (hE.differentiable one_ne_zero x)
    (hφ.differentiable one_ne_zero x), spatialCurl_spatialGradient h.contDiff_scalarPotential,
    Pi.zero_apply, sub_zero]

/-- The field `B = ∇ × A` of the potential solves the induction equation. -/
theorem SolvesPotentialInduction.solvesInduction (h : SolvesPotentialInduction v A φ) :
    SolvesInduction v (spatialCurl A) :=
  ⟨h.contDiff_velocity, contDiff_spatialCurl (m := 1) h.contDiff_vectorPotential,
    h.partialDeriv_zero_curl⟩

/-- **Conservation of magnetic helicity**: `∂_t (A·B) + ∇·((A·B) v + (φ - v·A) B) = 0`. -/
theorem SolvesPotentialInduction.helicity_conservation (h : SolvesPotentialInduction v A φ)
    (x : Event) :
    partialDeriv 0 (fun y => A y ⬝ᵥ spatialCurl A y) x + spatialDiv (helicityFlux v A φ) x = 0 := by
  set B := spatialCurl A with hBdef
  have hA := h.contDiff_vectorPotential
  have hB : ContDiff ℝ 1 B := contDiff_spatialCurl (m := 1) hA
  set E : VectorField := fun y => -(v y ⨯₃ B y) with hEdef
  have hE : ContDiff ℝ 1 E := (contDiff_cross h.contDiff_velocity hB).neg
  have hAd : DifferentiableAt ℝ A x := hA.differentiable two_ne_zero x
  have hBd : DifferentiableAt ℝ B x := hB.differentiable one_ne_zero x
  have hEd : DifferentiableAt ℝ E x := hE.differentiable one_ne_zero x
  have hφd : DifferentiableAt ℝ φ x := h.contDiff_scalarPotential.differentiable two_ne_zero x
  have hAi := differentiableAt_pi.1 hAd
  have hBi := differentiableAt_pi.1 hBd
  -- the flux in terms of the electric field
  have hflux : helicityFlux v A φ = (fun y => φ y • B y) + fun y => E y ⨯₃ A y := by
    funext y i
    fin_cases i <;>
      simp [helicityFlux, ← hBdef, hEdef, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  have hEA : DifferentiableAt ℝ (fun y => E y ⨯₃ A y) x :=
    (contDiff_cross hE (hA.of_le one_le_two)).differentiable one_ne_zero x
  have hφB : DifferentiableAt ℝ (fun y => φ y • B y) x := hφd.smul hBd
  have hdivB : spatialDiv B x = 0 := spatialDiv_spatialCurl hA x
  -- the time derivative of the helicity density
  have ht : partialDeriv 0 (fun y => A y ⬝ᵥ B y) x
      = (v x ⨯₃ B x - spatialGradient φ x) ⬝ᵥ B x - A x ⬝ᵥ spatialCurl E x := by
    have hcurlE : ∀ i, spatialCurl E x i = -partialDeriv 0 (fun y => B y i) x := by
      intro i
      have he : E = (-1 : ℝ) • fun y => v y ⨯₃ B y := by
        funext y
        simp only [hEdef, Pi.smul_apply, neg_one_smul]
      rw [h.partialDeriv_zero_curl x i, he, spatialCurl_const_smul
        ((contDiff_cross h.contDiff_velocity hB).differentiable one_ne_zero x), neg_one_smul]
    have hAt : ∀ i, partialDeriv 0 (fun y => A y i) x
        = (v x ⨯₃ B x - spatialGradient φ x) i := fun i => h.eq x i
    have hsum : (fun y => A y ⬝ᵥ B y) = fun y => ∑ i, A y i * B y i := by
      funext y
      simp only [dotProduct]
    rw [hsum, partialDeriv_sum (f := fun i y => A y i * B y i) fun i _ => (hAi i).mul (hBi i)]
    simp only [dotProduct, hcurlE, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialDeriv_mul (hAi i) (hBi i), hAt i]
  have horth : (v x ⨯₃ B x) ⬝ᵥ B x = 0 := by
    rw [dotProduct_comm, dot_cross_self]
  have hEB : E x ⬝ᵥ B x = 0 := by
    rw [hEdef]
    simp only [neg_dotProduct, horth, neg_zero]
  rw [ht, hflux, spatialDiv_add hφB hEA, spatialDiv_smul hφd hBd, spatialDiv_cross hEd hAd,
    hdivB, ← hBdef, sub_dotProduct, horth, hEB]
  ring

/-- **The integral form of the conservation of helicity**: the helicity in every box changes only
by the flux through its surface. -/
theorem SolvesPotentialInduction.isBalanced_helicity (h : SolvesPotentialInduction v A φ) :
    IsBalanced (fun x => A x ⬝ᵥ spatialCurl A x) (helicityFlux v A φ) 0 := by
  have hA := h.contDiff_vectorPotential.of_le one_le_two
  have hB : ContDiff ℝ 1 (spatialCurl A) :=
    contDiff_spatialCurl (m := 1) h.contDiff_vectorPotential
  have hρ := contDiff_dotProduct hA hB
  have hq : ContDiff ℝ 1 (helicityFlux v A φ) :=
    (hρ.smul h.contDiff_velocity).add (((h.contDiff_scalarPotential.of_le one_le_two).sub
      (contDiff_dotProduct h.contDiff_velocity hA)).smul hB)
  exact (isBalanced_iff hρ hq (s := 0) continuous_const).2 h.helicity_conservation

end PhysicsMath.PlasmaPhysics
