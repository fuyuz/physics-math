module

public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Electromagnetism.Maxwell.Bianchi
public import PhysicsMath.Electromagnetism.Maxwell.StationaryAction
public import PhysicsMath.Mathematics.ProductRule

/-!
# Maxwell's equations for the electric and magnetic fields

The equations in terms of `E`, `B`, the charge density `ρ = J⁰` and the current density `j`, in
Heaviside–Lorentz units with `c = 1`:

- `div E = ρ`
- `curl B - ∂_t E = j`
- `div B = 0`
- `curl E + ∂_t B = 0`

Spatial vectors are functions `Fin 3 → ℝ`, the index `i` standing for the spacetime index
`i.succ`; the time derivative is `∂_0`.

## Physical assumptions
- The principle of stationary action, `IsStationary`, for the first two equations. The last two
  hold for every `C²` potential.

## Main results
- `electricField_eq`, `magneticField_eq_curl`: `E = -∇φ - ∂_t A` and `B = ∇ × A`
- `IsStationary.gauss`, `IsStationary.ampere`, `gauss_magnetism`, `faraday`: the four equations
- `spatialDiv_cross`, `poynting_of_ampere_faraday`: the divergence of `E × H` and the identity
  behind Poynting's theorem
- `lagrangianDensity_eq_fields`: `ℒ = (E² - B²)/2 - ρφ + j · A`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §26, §30
- J. D. Jackson, *Classical Electrodynamics*, §11.9
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff
open Matrix

namespace PhysicsMath.Electromagnetism.Maxwell

/-- The scalar potential `φ = A_0`. -/
def scalarPotential (A : Potential) (x : FourVector) : ℝ :=
  A x 0

/-- The vector potential `A^i = -A_i`. -/
def vectorPotential (A : Potential) (x : FourVector) : Fin 3 → ℝ :=
  fun i => -A x i.succ

/-- The charge density `ρ = J⁰`. -/
def chargeDensity (J : Current) (x : FourVector) : ℝ :=
  J x 0

/-- The current density `j^i = J^i`. -/
def currentDensity (J : Current) (x : FourVector) : Fin 3 → ℝ :=
  fun i => J x i.succ

/-- The divergence `∇ · V` of a spatial vector field. -/
noncomputable def spatialDiv (V : FourVector → Fin 3 → ℝ) (x : FourVector) : ℝ :=
  ∑ i : Fin 3, partialDeriv i.succ (fun y => V y i) x

/-- The curl `∇ × V` of a spatial vector field. -/
noncomputable def spatialCurl (V : FourVector → Fin 3 → ℝ) (x : FourVector) : Fin 3 → ℝ :=
  ![partialDeriv 2 (fun y => V y 2) x - partialDeriv 3 (fun y => V y 1) x,
    partialDeriv 3 (fun y => V y 0) x - partialDeriv 1 (fun y => V y 2) x,
    partialDeriv 1 (fun y => V y 1) x - partialDeriv 2 (fun y => V y 0) x]

variable {A : Potential} {J : Current}

/-! ### Energy -/

/-- `∇ · (E × H) = H · (∇ × E) - E · (∇ × H)`. -/
theorem spatialDiv_cross {E H : FourVector → Fin 3 → ℝ} {x : FourVector}
    (hE : DifferentiableAt ℝ E x) (hH : DifferentiableAt ℝ H x) :
    spatialDiv (fun y => E y ⨯₃ H y) x = H x ⬝ᵥ spatialCurl E x - E x ⬝ᵥ spatialCurl H x := by
  have hE' := differentiableAt_pi.1 hE
  have hH' := differentiableAt_pi.1 hH
  have key : ∀ (μ : Fin 4) (a b c d : Fin 3),
      partialDeriv μ (fun y => E y a * H y b - E y c * H y d) x
        = partialDeriv μ (fun y => E y a) x * H x b + E x a * partialDeriv μ (fun y => H y b) x
          - (partialDeriv μ (fun y => E y c) x * H x d
            + E x c * partialDeriv μ (fun y => H y d) x) := by
    intro μ a b c d
    have h1 : DifferentiableAt ℝ (fun y => E y a * H y b) x := (hE' a).mul (hH' b)
    have h2 : DifferentiableAt ℝ (fun y => E y c * H y d) x := (hE' c).mul (hH' d)
    rw [partialDeriv_sub h1 h2, partialDeriv_mul (hE' a) (hH' b), partialDeriv_mul (hE' c) (hH' d)]
  simp only [spatialDiv, Fin.sum_univ_three, cross_apply, Matrix.cons_val, key,
    dotProduct, spatialCurl, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  ring

/-- The identity behind **Poynting's theorem**, for fields that satisfy
`∇ × H - ε ∂_t E = j` and `∇ × E + μ ∂_t H = 0` at a point:
`∂_t (E·εE + H·μH)/2 + ∇ · (E × H) = -j · E`. -/
theorem poynting_of_ampere_faraday {ε μ : ℝ} {E H j : FourVector → Fin 3 → ℝ}
    {x : FourVector} (hE : DifferentiableAt ℝ E x)
    (hH : DifferentiableAt ℝ H x)
    (ampere : ∀ i, spatialCurl H x i - ε * partialDeriv 0 (fun y => E y i) x = j x i)
    (faraday : ∀ i, spatialCurl E x i + μ * partialDeriv 0 (fun y => H y i) x = 0) :
    partialDeriv 0 (fun y => (E y ⬝ᵥ (ε • E y) + H y ⬝ᵥ (μ • H y)) / 2) x
      + spatialDiv (fun y => E y ⨯₃ H y) x
      = -(j x ⬝ᵥ E x) := by
  have hE' := differentiableAt_pi.1 hE
  have hH' := differentiableAt_pi.1 hH
  have hu : (fun y => (E y ⬝ᵥ (ε • E y) + H y ⬝ᵥ (μ • H y)) / 2) = fun y => (1 / 2) * ∑ i : Fin 3,
      (ε * (E y i * E y i) + μ * (H y i * H y i)) := by
    funext y
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  have hterm : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun y => ε * (E y i * E y i) + μ * (H y i * H y i)) x := fun i =>
    (((hE' i).mul (hE' i)).const_mul ε).add (((hH' i).mul (hH' i)).const_mul μ)
  have h0 : partialDeriv 0 (fun y => (E y ⬝ᵥ (ε • E y) + H y ⬝ᵥ (μ • H y)) / 2) x = ∑ i : Fin 3,
      (ε * E x i * partialDeriv 0 (fun y => E y i) x
        + μ * H x i * partialDeriv 0 (fun y => H y i) x) := by
    rw [hu, partialDeriv_const_mul _ (DifferentiableAt.fun_sum fun i _ => hterm i),
      partialDeriv_sum fun i _ => hterm i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : DifferentiableAt ℝ (fun y => E y i * E y i) x := (hE' i).mul (hE' i)
    have h2 : DifferentiableAt ℝ (fun y => H y i * H y i) x := (hH' i).mul (hH' i)
    rw [partialDeriv_add (h1.const_mul ε) (h2.const_mul μ), partialDeriv_const_mul _ h1,
      partialDeriv_const_mul _ h2, partialDeriv_mul (hE' i) (hE' i),
      partialDeriv_mul (hH' i) (hH' i)]
    ring
  have ha : ∀ i, spatialCurl H x i = j x i + ε * partialDeriv 0 (fun y => E y i) x := fun i => by
    linear_combination ampere i
  have hf : ∀ i, spatialCurl E x i = -(μ * partialDeriv 0 (fun y => H y i) x) := fun i => by
    linear_combination faraday i
  rw [h0, spatialDiv_cross hE hH]
  simp only [dotProduct, ha, hf, Fin.sum_univ_three]
  ring

/-! ### Maxwell's equations -/

/-- `E = -∇φ - ∂_t A`. -/
theorem electricField_eq (A : Potential) (x : FourVector) (i : Fin 3) :
    electricField A x i = -partialDeriv i.succ (scalarPotential A) x
      - partialDeriv 0 (fun y => vectorPotential A y i) x := by
  simp only [electricField, fieldStrength, vectorPotential, partialDeriv_neg]
  change _ = -partialDeriv i.succ (fun y => A y 0) x - _
  ring

/-- `B = ∇ × A`. -/
theorem magneticField_eq_curl (A : Potential) (x : FourVector) :
    magneticField A x = spatialCurl (vectorPotential A) x := by
  funext i
  fin_cases i <;>
    simp [magneticField, spatialCurl, fieldStrength, vectorPotential, partialDeriv_neg] <;> ring

/-- `∂_κ F_μν = -∂_κ F_νμ`. -/
theorem partialDeriv_fieldStrength_swap (A : Potential) (κ μ ν : Fin 4) (x : FourVector) :
    partialDeriv κ (fun y => fieldStrength A y μ ν) x
      = -partialDeriv κ (fun y => fieldStrength A y ν μ) x := by
  rw [← partialDeriv_neg]
  simp only [← fieldStrength_antisymm]

theorem partialDeriv_fieldStrengthUp (hA : ContDiff ℝ 2 A) (κ μ ν : Fin 4) (x : FourVector) :
    partialDeriv κ (fun y => fieldStrengthUp A y μ ν) x
      = metricSign μ * metricSign ν * partialDeriv κ (fun y => fieldStrength A y μ ν) x :=
  partialDeriv_const_mul _
    ((contDiff_fieldStrength (n := 1) hA μ ν).differentiable one_ne_zero x)

/-- **Gauss's law** `∇ · E = ρ`. -/
theorem SolvesMaxwell.gauss (h : SolvesMaxwell J A) (x : FourVector) :
    spatialDiv (electricField A) x = chargeDensity J x := by
  have h0 := h.equation x 0
  simp only [partialDeriv_fieldStrengthUp h.contDiff, Fin.sum_univ_four] at h0
  simp only [metricSign, fieldStrength_self, partialDeriv_const, mul_zero, zero_add,
    partialDeriv_fieldStrength_swap A _ _ 0] at h0
  simp only [spatialDiv, electricField, chargeDensity, Fin.sum_univ_three]
  simpa using h0

/-- **Ampère–Maxwell law** `∇ × B - ∂_t E = j`. -/
theorem SolvesMaxwell.ampere (h : SolvesMaxwell J A) (x : FourVector) (i : Fin 3) :
    spatialCurl (magneticField A) x i - partialDeriv 0 (fun y => electricField A y i) x
      = currentDensity J x i := by
  have h0 := h.equation x i.succ
  simp only [partialDeriv_fieldStrengthUp h.contDiff, Fin.sum_univ_four] at h0
  simp only [currentDensity, ← h0]
  fin_cases i <;>
    simp [spatialCurl, magneticField, electricField, metricSign,
      partialDeriv_fieldStrength_swap A _ 1 2, partialDeriv_fieldStrength_swap A _ 2 3,
      partialDeriv_fieldStrength_swap A _ 3 1] <;>
    ring

/-- **Gauss's law for magnetism** `∇ · B = 0`: there are no magnetic charges. -/
theorem gauss_magnetism (hA : ContDiff ℝ 2 A) (x : FourVector) :
    spatialDiv (magneticField A) x = 0 := by
  have h := partialDeriv_fieldStrength_cyclic hA 1 2 3 x
  simp only [spatialDiv, magneticField, Fin.sum_univ_three]
  simp [partialDeriv_fieldStrength_swap A _ 3 2, partialDeriv_fieldStrength_swap A _ 1 3,
    partialDeriv_fieldStrength_swap A _ 2 1]
  linear_combination -h

/-- **Faraday's law of induction** `∇ × E + ∂_t B = 0`. -/
theorem faraday (hA : ContDiff ℝ 2 A) (x : FourVector) (i : Fin 3) :
    spatialCurl (electricField A) x i + partialDeriv 0 (fun y => magneticField A y i) x = 0 := by
  fin_cases i
  · have h := partialDeriv_fieldStrength_cyclic hA 0 2 3 x
    simp [spatialCurl, magneticField, electricField,
      partialDeriv_fieldStrength_swap A _ 3 2]
    simp only [partialDeriv_fieldStrength_swap A _ 3 0] at h
    linear_combination -h
  · have h := partialDeriv_fieldStrength_cyclic hA 0 3 1 x
    simp [spatialCurl, magneticField, electricField,
      partialDeriv_fieldStrength_swap A _ 1 3]
    simp only [partialDeriv_fieldStrength_swap A _ 1 0] at h
    linear_combination -h
  · have h := partialDeriv_fieldStrength_cyclic hA 0 1 2 x
    simp [spatialCurl, magneticField, electricField,
      partialDeriv_fieldStrength_swap A _ 2 1]
    simp only [partialDeriv_fieldStrength_swap A _ 2 0] at h
    linear_combination -h

/-- **Gauss's law** from stationary action. -/
theorem IsStationary.gauss (h : IsStationary J A) (x : FourVector) :
    spatialDiv (electricField A) x = chargeDensity J x :=
  h.solvesMaxwell.gauss x

/-- **Ampère–Maxwell law** from stationary action. -/
theorem IsStationary.ampere (h : IsStationary J A) (x : FourVector) (i : Fin 3) :
    spatialCurl (magneticField A) x i - partialDeriv 0 (fun y => electricField A y i) x
      = currentDensity J x i :=
  h.solvesMaxwell.ampere x i

/-- In terms of the fields, `ℒ = (E² - B²)/2 - ρφ + j · A`. -/
theorem lagrangianDensity_eq_fields (A : Potential) (J : Current) (x : FourVector) :
    lagrangianDensity A J x
      = (∑ i, electricField A x i ^ 2 - ∑ i, magneticField A x i ^ 2) / 2
        - chargeDensity J x * scalarPotential A x
        + ∑ i, currentDensity J x i * vectorPotential A x i := by
  simp only [lagrangianDensity, fieldStrengthUp, electricField, magneticField, chargeDensity,
    scalarPotential, currentDensity, vectorPotential, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [metricSign, fieldStrength_antisymm A x 1 0, fieldStrength_antisymm A x 2 0,
    fieldStrength_antisymm A x 3 0, fieldStrength_antisymm A x 1 2,
    fieldStrength_antisymm A x 2 3, fieldStrength_antisymm A x 3 1]
  ring

end PhysicsMath.Electromagnetism.Maxwell
