module

public import PhysicsMath.Electromagnetism.Matter.Macroscopic

/-!
# The electrodynamics of an axion field

The term `-g a F F̃/4 = g a E·B` added to the Lagrangian of the electromagnetic field gives

`∇·E = ρ - g ∇a·B`, `∇×B - ∂_t E = j + g (∂_t a B + ∇a × E)`

with the other two equations unchanged (Sikivie). These are the macroscopic equations of Maxwell
for matter with the polarization `P = g a B` and the magnetization `M = g a E`, that is
`D = E + g a B` and `H = B - g a E`. A constant `a` changes nothing.

The axion is a **hypothetical** particle: it has not been observed.

## Physical assumptions
The field equations with the coupling to an axion field `a` are the **input** that describes the
model, here in the form of `IsAxionSolution`; they are not derived from an action.

## Main definitions
- `IsAxionSolution g a ρ j E B`, `spatialGradient a`

## Main results
- `isAxionSolution_iff_macroscopic`
- `isAxionSolution_const_iff`

## Not covered
The equation of the axion field with the source `g E·B`; the derivation from stationary action.

## References
- P. Sikivie, *Experimental Tests of the "Invisible" Axion*, Phys. Rev. Lett. **51**, 1415 (1983),
  doi 10.1103/PhysRevLett.51.1415
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open PhysicsMath.Electromagnetism.Matter

namespace PhysicsMath.ParticlePhysics.Axions

/-- The gradient `∇a` of a field on spacetime. -/
noncomputable def spatialGradient (a : FourVector → ℝ) (x : FourVector) : Fin 3 → ℝ :=
  fun i => partialDeriv i.succ a x

/-- **Maxwell's equations with an axion field** `a` with the coupling `g`. -/
structure IsAxionSolution (g : ℝ) (a ρ : FourVector → ℝ) (j E B : Field) : Prop where
  /-- `∇·E = ρ - g ∇a·B`. -/
  gauss : ∀ x, spatialDiv E x = ρ x - g * (spatialGradient a x ⬝ᵥ B x)
  /-- `∇×B - ∂_t E = j + g (∂_t a B + ∇a × E)`. -/
  ampere : ∀ x i, spatialCurl B x i - partialDeriv 0 (fun y => E y i) x
    = j x i + g * (partialDeriv 0 a x * B x i + (spatialGradient a x ⨯₃ E x) i)
  gauss_magnetism : ∀ x, spatialDiv B x = 0
  faraday : ∀ x i, spatialCurl E x i + partialDeriv 0 (fun y => B y i) x = 0

variable {g : ℝ} {a ρ : FourVector → ℝ} {j E B : Field}

private theorem partialDeriv_coupling (g : ℝ) (ha : Differentiable ℝ a) {F : Field}
    (hF : Differentiable ℝ F) (μ : Fin 4) (i : Fin 3) (x : FourVector) :
    partialDeriv μ (fun y => (g * a y) * F y i) x
      = g * (partialDeriv μ a x * F x i + a x * partialDeriv μ (fun y => F y i) x) := by
  have h1 := (ha x).hasFDerivAt
  have h2 := (differentiable_pi.1 hF i x).hasFDerivAt
  have h := (h1.const_mul g).mul h2
  unfold partialDeriv
  rw [show (fun y => g * a y * F y i) = (fun y => g * a y) * fun y => F y i from rfl, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem spatialDiv_coupling (g : ℝ) (ha : Differentiable ℝ a) {F : Field}
    (hF : Differentiable ℝ F) (x : FourVector) :
    spatialDiv (fun y i => (g * a y) * F y i) x
      = g * (spatialGradient a x ⬝ᵥ F x) + g * a x * spatialDiv F x := by
  simp only [spatialDiv, spatialGradient, dotProduct, partialDeriv_coupling g ha hF,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem spatialCurl_coupling (g : ℝ) (ha : Differentiable ℝ a) {F : Field}
    (hF : Differentiable ℝ F) (x : FourVector) (i : Fin 3) :
    spatialCurl (fun y i => (g * a y) * F y i) x i
      = g * (spatialGradient a x ⨯₃ F x) i + g * a x * spatialCurl F x i := by
  fin_cases i <;>
  · simp only [spatialCurl, spatialGradient, cross_apply, partialDeriv_coupling g ha hF,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc]
    ring

/-- **The equations with an axion field are the macroscopic equations** with `P = g a B` and
`M = g a E`. -/
theorem isAxionSolution_iff_macroscopic (g : ℝ) (ha : Differentiable ℝ a)
    (hE : Differentiable ℝ E) (hB : Differentiable ℝ B) :
    IsAxionSolution g a ρ j E B ↔
      IsMacroscopicSolution ρ j (fun x i => (g * a x) * B x i) (fun x i => (g * a x) * E x i)
        E B := by
  have hP : Differentiable ℝ fun x i => (g * a x) * B x i :=
    differentiable_pi.2 fun i => (ha.const_mul g).mul (differentiable_pi.1 hB i)
  have hM : Differentiable ℝ fun x i => (g * a x) * E x i :=
    differentiable_pi.2 fun i => (ha.const_mul g).mul (differentiable_pi.1 hE i)
  rw [← isMaxwellSolution_bound_iff hP hM hE hB]
  -- with `∇·B = 0` and Faraday's law the bound sources are those of the axion
  have hρ : (∀ x, spatialDiv B x = 0) → ∀ x,
      ρ x - spatialDiv (fun y i => (g * a y) * B y i) x
        = ρ x - g * (spatialGradient a x ⬝ᵥ B x) := fun h x => by
    rw [spatialDiv_coupling g ha hB, h, mul_zero, add_zero]
  have hj : (∀ x i, spatialCurl E x i + partialDeriv 0 (fun y => B y i) x = 0) → ∀ x i,
      j x i + (partialDeriv 0 (fun y => (g * a y) * B y i) x
          + spatialCurl (fun y i => (g * a y) * E y i) x i)
        = j x i + g * (partialDeriv 0 a x * B x i + (spatialGradient a x ⨯₃ E x) i) :=
    fun h x i => by
      rw [partialDeriv_coupling g ha hB, spatialCurl_coupling g ha hE,
        eq_neg_of_add_eq_zero_left (h x i)]
      ring
  constructor
  · intro h
    exact ⟨fun x => (h.gauss x).trans (hρ h.gauss_magnetism x).symm,
      fun x i => (h.ampere x i).trans (hj h.faraday x i).symm, h.gauss_magnetism, h.faraday⟩
  · intro h
    exact ⟨fun x => (h.gauss x).trans (hρ h.gauss_magnetism x),
      fun x i => (h.ampere x i).trans (hj h.faraday x i), h.gauss_magnetism, h.faraday⟩

/-- **A constant axion field changes nothing.** -/
theorem isAxionSolution_const_iff (g a₀ : ℝ) :
    IsAxionSolution g (fun _ => a₀) ρ j E B ↔ IsMaxwellSolution ρ j E B := by
  have h0 : ∀ (μ : Fin 4) (x : FourVector), partialDeriv μ (fun _ => a₀) x = 0 := fun μ x => by
    rw [partialDeriv, fderiv_fun_const]
    rfl
  have h1 : ∀ x, spatialGradient (fun _ => a₀) x = 0 := fun x => funext fun i => h0 _ x
  have hg : ∀ x, ρ x - g * (spatialGradient (fun _ => a₀) x ⬝ᵥ B x) = ρ x := fun x => by
    rw [h1, zero_dotProduct, mul_zero, sub_zero]
  have ha : ∀ x i, j x i + g * (partialDeriv 0 (fun _ => a₀) x * B x i
      + (spatialGradient (fun _ => a₀) x ⨯₃ E x) i) = j x i := fun x i => by
    rw [h0, h1, map_zero, LinearMap.zero_apply, Pi.zero_apply, zero_mul, add_zero, mul_zero,
      add_zero]
  constructor
  · intro h
    exact ⟨fun x => (h.gauss x).trans (hg x), fun x i => (h.ampere x i).trans (ha x i),
      h.gauss_magnetism, h.faraday⟩
  · intro h
    exact ⟨fun x => (h.gauss x).trans (hg x).symm, fun x i => (h.ampere x i).trans (ha x i).symm,
      h.gauss_magnetism, h.faraday⟩

end PhysicsMath.ParticlePhysics.Axions
