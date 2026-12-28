module

public import PhysicsMath.Electromagnetism.Maxwell.ThreeVector
public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# Time-independent fields: electrostatics and magnetostatics

For potentials and currents that do not depend on time, Maxwell's equations separate into
Poisson's equation `-Δφ = ρ` for the scalar potential and `∇ × (∇ × a) = j` for the vector
potential. The electric field is `E = -∇φ` and the magnetic field `B = ∇ × a`.

Units are Heaviside–Lorentz with `c = 1`, as in `Maxwell/Basic.lean`. Points of space are
functions `Fin 3 → ℝ`, the index `i` standing for the spacetime index `i.succ`.

## Physical assumptions
- None beyond the Maxwell theory: `SolvesMaxwell`, which follows from stationary action.
- That the sources and potentials do not depend on time describes the system.

Not covered in this directory: matter in fields (`Matter/`) and radiation (`Radiation/`). Of
conductors only the boundary condition of a constant potential is used.

## Main results
- `solvesMaxwell_static_iff`: Maxwell's equations ↔ Poisson's equation and `∇ × (∇ × a) = j`
- `electricField_static`, `magneticField_static`: `E = -∇φ`, `B = ∇ × a`
- `eq_staticPotential`: every time-independent potential has this form

## References
- J. D. Jackson, *Classical Electrodynamics*, §1.7, §5.4
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Electrostatics

/-- Points of three-dimensional space. -/
abbrev Space := Fin 3 → ℝ

/-- The spatial part of an event. -/
def spatial : FourVector →L[ℝ] Space :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ

@[simp]
theorem spatial_apply (x : FourVector) (i : Fin 3) : spatial x i = x i.succ :=
  rfl

@[simp]
theorem spatial_cons (t : ℝ) (y : Space) : spatial (Fin.cons t y) = y := by
  funext i
  simp

/-- The time-independent potential with scalar potential `φ` and vector potential `a`. -/
def staticPotential (φ : Space → ℝ) (a : Space → Space) : Potential :=
  fun x => Fin.cons (φ (spatial x)) fun i => -a (spatial x) i

/-- The time-independent current with charge density `ρ` and current density `j`. -/
def staticCurrent (ρ : Space → ℝ) (j : Space → Space) : Current :=
  fun x => Fin.cons (ρ (spatial x)) (j (spatial x))

/-- The curl `∇ × V` of a vector field on space. -/
noncomputable def curl (V : Space → Space) (y : Space) : Space :=
  ![partialDeriv 1 (fun z => V z 2) y - partialDeriv 2 (fun z => V z 1) y,
    partialDeriv 2 (fun z => V z 0) y - partialDeriv 0 (fun z => V z 2) y,
    partialDeriv 0 (fun z => V z 1) y - partialDeriv 1 (fun z => V z 0) y]

/-- The gradient field `-∇φ`. -/
noncomputable def negGrad (φ : Space → ℝ) (y : Space) : Space :=
  fun i => -partialDeriv i φ y

/-- The divergence `∇ · V`. -/
noncomputable def divergence (V : Space → Space) (y : Space) : ℝ :=
  ∑ i, partialDeriv i (fun z => V z i) y

/-- `∇ · (-∇φ) = -Δφ`. -/
theorem divergence_negGrad (φ : Space → ℝ) (y : Space) :
    divergence (negGrad φ) y = -laplacian φ y := by
  simp only [divergence, negGrad, laplacian, partialDeriv_neg, Finset.sum_neg_distrib]

variable {φ ρ : Space → ℝ} {a j : Space → Space}

theorem partialDeriv_succ_comp_spatial {f : Space → ℝ} {x : FourVector}
    (hf : DifferentiableAt ℝ f (spatial x)) (i : Fin 3) :
    partialDeriv i.succ (fun y => f (spatial y)) x = partialDeriv i f (spatial x) := by
  have h : HasFDerivAt (fun y => f (spatial y)) ((fderiv ℝ f (spatial x)).comp spatial) x :=
    hf.hasFDerivAt.comp x spatial.hasFDerivAt
  have he : spatial (Pi.single i.succ 1) = Pi.single i 1 := by
    funext k
    simp [Pi.single_apply, Fin.succ_inj]
  simp [partialDeriv, h.fderiv, he]

theorem partialDeriv_zero_comp_spatial {f : Space → ℝ} {x : FourVector}
    (hf : DifferentiableAt ℝ f (spatial x)) :
    partialDeriv 0 (fun y => f (spatial y)) x = 0 := by
  have h : HasFDerivAt (fun y => f (spatial y)) ((fderiv ℝ f (spatial x)).comp spatial) x :=
    hf.hasFDerivAt.comp x spatial.hasFDerivAt
  have he : spatial (Pi.single 0 1) = 0 := by
    funext k
    simp [Fin.succ_ne_zero]
  simp [partialDeriv, h.fderiv, he]

theorem contDiff_staticPotential {n : ℕ∞ω} (hφ : ContDiff ℝ n φ) (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (staticPotential φ a) := by
  refine contDiff_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact hφ.comp spatial.contDiff
  · exact ((contDiff_pi.1 ha i).comp spatial.contDiff).neg

/-- A static potential is as smooth as `φ` and `a`. -/
theorem contDiff_of_contDiff_staticPotential {n : ℕ∞ω}
    (h : ContDiff ℝ n (staticPotential φ a)) : ContDiff ℝ n φ ∧ ContDiff ℝ n a := by
  set ι : Space →L[ℝ] FourVector := ContinuousLinearMap.pi (Fin.cons 0 fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) with hι
  have hs : ∀ y, spatial (ι y) = y := fun y => by
    funext i
    simp [hι]
  constructor
  · have := (contDiff_pi.1 h 0).comp ι.contDiff
    simpa only [staticPotential, Fin.cons_zero, Function.comp_def, hs] using this
  · refine contDiff_pi.2 fun i => ?_
    have := ((contDiff_pi.1 h i.succ).comp ι.contDiff).neg
    simpa only [staticPotential, Fin.cons_succ, Function.comp_def, hs, neg_neg] using this

/-- Every potential that does not depend on time is a `staticPotential`. -/
theorem eq_staticPotential {A : Potential} (hA : ∀ x, A x = A (Fin.cons 0 (spatial x))) :
    A = staticPotential (fun y => A (Fin.cons 0 y) 0)
      (fun y i => -A (Fin.cons 0 y) i.succ) := by
  funext x μ
  rw [hA x]
  refine Fin.cases ?_ (fun i => ?_) μ <;> simp [staticPotential]

/-- `E = -∇φ`. -/
theorem electricField_static (hφ : Differentiable ℝ φ) (ha : Differentiable ℝ a) (x : FourVector) :
    electricField (staticPotential φ a) x = negGrad φ (spatial x) := by
  funext i
  have h1 : partialDeriv i.succ (fun y => staticPotential φ a y 0) x
      = partialDeriv i φ (spatial x) :=
    partialDeriv_succ_comp_spatial (hφ _) i
  have h2 : partialDeriv 0 (fun y => staticPotential φ a y i.succ) x = 0 := by
    simp only [staticPotential, Fin.cons_succ]
    rw [partialDeriv_neg,
      partialDeriv_zero_comp_spatial (f := fun z => a z i) (differentiable_pi.1 ha i _), neg_zero]
  simp only [electricField, fieldStrength, h1, h2, negGrad, zero_sub]

/-- For a field that does not depend on the time, `spatialDiv` of `Mathematics/` is the
divergence on space. -/
theorem spatialDiv_comp_spatial {V : Space → Space} {x : FourVector}
    (hV : DifferentiableAt ℝ V (spatial x)) :
    spatialDiv (fun y => V (spatial y)) x = divergence V (spatial x) :=
  Finset.sum_congr rfl fun i _ =>
    partialDeriv_succ_comp_spatial (f := fun z => V z i) (differentiableAt_pi.1 hV i) i

/-- For a field that does not depend on the time, `spatialCurl` of `Mathematics/` is the curl on
space. -/
theorem spatialCurl_comp_spatial {V : Space → Space} {x : FourVector}
    (hV : DifferentiableAt ℝ V (spatial x)) :
    spatialCurl (fun y => V (spatial y)) x = curl V (spatial x) := by
  have h : ∀ m k : Fin 3, partialDeriv m.succ (fun y => V (spatial y) k) x
      = partialDeriv m (fun z => V z k) (spatial x) := fun m k =>
    partialDeriv_succ_comp_spatial (f := fun z => V z k) (differentiableAt_pi.1 hV k) m
  simp only [spatialCurl, curl, ← h, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]

/-- `B = ∇ × a`. -/
theorem magneticField_static (ha : Differentiable ℝ a) (x : FourVector) :
    magneticField (staticPotential φ a) x = curl a (spatial x) := by
  have h : vectorPotential (staticPotential φ a) = fun y => a (spatial y) := by
    funext y i
    simp [vectorPotential, staticPotential]
  rw [magneticField_eq_curl, h, spatialCurl_comp_spatial (ha _)]

/-- `∇ × (∇ × a) = ∇(∇ · a) - Δa`. -/
theorem curl_curl (ha : ContDiff ℝ 2 a) (y : Space) (i : Fin 3) :
    curl (curl a) y i
      = partialDeriv i (divergence a) y - laplacian (fun z => a z i) y := by
  have hk : ∀ k, ContDiff ℝ 2 fun z => a z k := contDiff_pi.1 ha
  have hd : ∀ m k : Fin 3, DifferentiableAt ℝ (partialDeriv m fun z => a z k) y := fun m k =>
    (contDiff_partialDeriv (n := 1) (hk k)).differentiable one_ne_zero y
  have hdiv : partialDeriv i (divergence a) y
      = ∑ k, partialDeriv k (partialDeriv i fun z => a z k) y := by
    unfold divergence
    rw [partialDeriv_sum fun k _ => hd k k]
    exact Finset.sum_congr rfl fun k _ => partialDeriv_comm (hk k) i k y
  rw [hdiv]
  simp only [laplacian, Fin.sum_univ_three]
  fin_cases i <;> simp [curl, partialDeriv_sub (hd _ _) (hd _ _)] <;> ring

/-- The left side of the field equations for `ν = 0` is `∇ · E`. -/
theorem sum_partialDeriv_fieldStrengthUp_zero {A : Potential} (hA : ContDiff ℝ 2 A)
    (x : FourVector) :
    ∑ μ, partialDeriv μ (fun y => fieldStrengthUp A y μ 0) x
      = spatialDiv (electricField A) x := by
  simp only [partialDeriv_fieldStrengthUp hA, Fin.sum_univ_four]
  simp only [metricSign, fieldStrength_self, partialDeriv_const, mul_zero, zero_add,
    partialDeriv_fieldStrength_swap A _ _ 0]
  simp [spatialDiv, electricField, Fin.sum_univ_three]

/-- The left side of the field equations for a spatial index is `∇ × B - ∂_t E`. -/
theorem sum_partialDeriv_fieldStrengthUp_succ {A : Potential} (hA : ContDiff ℝ 2 A)
    (x : FourVector) (i : Fin 3) :
    ∑ μ, partialDeriv μ (fun y => fieldStrengthUp A y μ i.succ) x
      = spatialCurl (magneticField A) x i - partialDeriv 0 (fun y => electricField A y i) x := by
  simp only [partialDeriv_fieldStrengthUp hA, Fin.sum_univ_four]
  fin_cases i <;>
    simp [spatialCurl, magneticField, electricField, metricSign,
      partialDeriv_fieldStrength_swap A _ 1 2, partialDeriv_fieldStrength_swap A _ 2 3,
      partialDeriv_fieldStrength_swap A _ 3 1] <;>
    ring

/-- **Static Maxwell equations**: for time-independent potentials and currents, Maxwell's equations
are Poisson's equation `-Δφ = ρ` together with `∇ × (∇ × a) = j`. -/
theorem solvesMaxwell_static_iff (hφ : ContDiff ℝ 2 φ) (ha : ContDiff ℝ 2 a) :
    SolvesMaxwell (staticCurrent ρ j) (staticPotential φ a) ↔
      (∀ y, -laplacian φ y = ρ y) ∧ ∀ y, curl (curl a) y = j y := by
  have hA := contDiff_staticPotential hφ ha
  have hdφ : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hda : Differentiable ℝ a := ha.differentiable two_ne_zero
  have hE : electricField (staticPotential φ a) = fun x => negGrad φ (spatial x) :=
    funext (electricField_static hdφ hda)
  have hB : magneticField (staticPotential φ a) = fun x => curl a (spatial x) :=
    funext (magneticField_static hda)
  have hgrad : ∀ i, Differentiable ℝ fun z => negGrad φ z i := fun i =>
    ((contDiff_partialDeriv (n := 1) hφ).differentiable one_ne_zero).neg
  have hcurl : ∀ i, Differentiable ℝ fun z => curl a z i := by
    have hd : ∀ m k : Fin 3, Differentiable ℝ (partialDeriv m fun z => a z k) := fun m k =>
      (contDiff_partialDeriv (n := 1) (contDiff_pi.1 ha k)).differentiable one_ne_zero
    intro i
    fin_cases i <;> exact (hd _ _).sub (hd _ _)
  have h0 : ∀ x, ∑ μ, partialDeriv μ (fun y => fieldStrengthUp (staticPotential φ a) y μ 0) x
      = -laplacian φ (spatial x) := by
    intro x
    rw [sum_partialDeriv_fieldStrengthUp_zero hA, hE, ← divergence_negGrad]
    exact Finset.sum_congr rfl fun i _ => partialDeriv_succ_comp_spatial (hgrad i _) i
  have h1 : ∀ x (i : Fin 3),
      ∑ μ, partialDeriv μ (fun y => fieldStrengthUp (staticPotential φ a) y μ i.succ) x
        = curl (curl a) (spatial x) i := by
    intro x i
    rw [sum_partialDeriv_fieldStrengthUp_succ hA, hE, hB,
      partialDeriv_zero_comp_spatial (f := fun z => negGrad φ z i) (hgrad i _), sub_zero]
    have h : ∀ k m : Fin 3, partialDeriv k.succ (fun y => curl a (spatial y) m) x
        = partialDeriv k (fun z => curl a z m) (spatial x) := fun k m =>
      partialDeriv_succ_comp_spatial (f := fun z => curl a z m) (hcurl m _) k
    fin_cases i
    · exact congrArg₂ (· - ·) (h 1 2) (h 2 1)
    · exact congrArg₂ (· - ·) (h 2 0) (h 0 2)
    · exact congrArg₂ (· - ·) (h 0 1) (h 1 0)
  constructor
  · intro h
    constructor
    · intro y
      have := h.equation (Fin.cons 0 y) 0
      rwa [h0, spatial_cons, staticCurrent, Fin.cons_zero, spatial_cons] at this
    · intro y
      funext i
      have := h.equation (Fin.cons 0 y) i.succ
      rwa [h1, spatial_cons, staticCurrent, Fin.cons_succ, spatial_cons] at this
  · rintro ⟨hP, hC⟩
    refine ⟨hA, fun x ν => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) ν
    · rw [h0]
      exact hP _
    · rw [h1, hC]
      rfl

end PhysicsMath.Electromagnetism.Electrostatics
