module

public import PhysicsMath.ClassicalFieldTheory.Vortices.Fields

/-!
# The stress of a straight vortex in spacetime: tension equals energy per length

A field configuration of the abelian Higgs model in spacetime that does not depend on `t` and `z`,
given by a solution in the plane `(x, y)`, has the stress `T_00 = -T_33 = ` energy density of the
plane, and `T_03 = T_13 = T_23 = T_01 = T_02 = 0`. So its tension is its energy per length, and the
string looks the same to every observer who moves along it.

The coordinates are `(t, x, y, z)` with the signature `(+,-,-,-)` and `c = 1`, the covariant
derivative is `D_μ = ∂_μ - i A_μ`.

## Physical assumptions
The stress tensor of the fields
`T_μν = Re(\bar{D_μΦ} D_νΦ) - η^αβ F_μα F_νβ - η_μν L`, with the Lagrangian
`L = η^αβ Re(\bar{D_αΦ} D_βΦ)/2 - F_αβ F^αβ/4 - (β/8)(1 - |Φ|²)²`, is an input that describes the
system.

## Main definitions
- `spacetimeStress β A Φ`
- `staticField φ`, `staticPotential A`: the string along the `z` axis
- `zBoost w`

## Main results
- `spacetimeStress_static_time`, `spacetimeStress_static_axis`: `T_00 = -T_33 = ` density
- `spacetimeStress_static_mixed`
- `zBoost_spacetimeStress`: invariance under boosts along the string

## References
- H. B. Nielsen, P. Olesen, *Vortex-line models for dual strings*, Nucl. Phys. B **61**, 45 (1973),
  doi 10.1016/0550-3213(73)90350-7
-/

@[expose] public section

open Complex Real PhysicsMath.Mathematics Matrix
open scoped ComplexConjugate

namespace PhysicsMath.ClassicalFieldTheory.Vortices

variable {φ : (Fin 2 → ℝ) → ℂ} {A : (Fin 2 → ℝ) → Fin 2 → ℝ} {x : Fin 4 → ℝ} {β w : ℝ}

/-- Minkowski's metric `diag(1, -1, -1, -1)`; it is its own inverse. -/
def minkowskiSign (μ : Fin 4) : ℝ := if μ = 0 then 1 else -1

/-- `D_μΦ = ∂_μΦ - i A_μ Φ` in spacetime. -/
noncomputable def spacetimeCovDeriv (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (Φ : (Fin 4 → ℝ) → ℂ)
    (μ : Fin 4) (x : Fin 4 → ℝ) : ℂ :=
  partialDeriv μ Φ x - I * A x μ * Φ x

/-- The field strength `F_μν = ∂_μ A_ν - ∂_ν A_μ`. -/
noncomputable def higgsFieldStrength (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  partialDeriv μ (fun y => A y ν) x - partialDeriv ν (fun y => A y μ) x

/-- The Lagrangian density of the abelian Higgs model. -/
noncomputable def higgsLagrangian (β : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (Φ : (Fin 4 → ℝ) → ℂ)
    (x : Fin 4 → ℝ) : ℝ :=
  (∑ α, minkowskiSign α * normSq (spacetimeCovDeriv A Φ α x)) / 2
    - (∑ α, ∑ γ, minkowskiSign α * minkowskiSign γ * higgsFieldStrength A α γ x ^ 2) / 4
    - β / 8 * (1 - normSq (Φ x)) ^ 2

/-- The **stress tensor** `T_μν` of the fields. -/
noncomputable def spacetimeStress (β : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (Φ : (Fin 4 → ℝ) → ℂ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    (conj (spacetimeCovDeriv A Φ μ x) * spacetimeCovDeriv A Φ ν x).re
      - (∑ α, minkowskiSign α * higgsFieldStrength A μ α x * higgsFieldStrength A ν α x)
      - (if μ = ν then minkowskiSign μ else 0) * higgsLagrangian β A Φ x

/-- The coordinates `(x, y)` of a point of spacetime. -/
noncomputable def planeCoords : (Fin 4 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (j.castSucc.succ : Fin 4)

/-- The field of the string along the `z` axis. -/
noncomputable def staticField (φ : (Fin 2 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ := φ (planeCoords x)

/-- The potential of the string along the `z` axis: `A_t = A_z = 0`. -/
noncomputable def staticPotential (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, A (planeCoords x) 0, A (planeCoords x) 1, 0]

private theorem planeCoords_apply (x : Fin 4 → ℝ) : planeCoords x = ![x 1, x 2] := by
  ext j
  fin_cases j <;> rfl

private theorem partialDeriv_planeCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} (hf : DifferentiableAt ℝ f (planeCoords x)) (μ : Fin 4) :
    partialDeriv μ (fun y => f (planeCoords y)) x
      = fderiv ℝ f (planeCoords x) (planeCoords (Pi.single μ 1)) := by
  have h := (hf.hasFDerivAt.comp x planeCoords.hasFDerivAt).fderiv
  rw [partialDeriv]
  change (fderiv ℝ (f ∘ planeCoords) x) _ = _
  rw [h]
  rfl

private theorem planeCoords_single (μ : Fin 4) :
    planeCoords (Pi.single μ 1) = ![0, ![1, 0], ![0, 1], 0] μ := by
  rw [planeCoords_apply]
  fin_cases μ <;> ext j <;> fin_cases j <;> simp

private theorem single_zero : (Pi.single 0 1 : Fin 2 → ℝ) = ![1, 0] := by
  ext j
  fin_cases j <;> simp

private theorem single_one : (Pi.single 1 1 : Fin 2 → ℝ) = ![0, 1] := by
  ext j
  fin_cases j <;> simp

private theorem covDeriv_static (hφ : DifferentiableAt ℝ φ (planeCoords x)) (μ : Fin 4) :
    spacetimeCovDeriv (staticPotential A) (staticField φ) μ x
      = ![0, covDeriv A φ 0 (planeCoords x), covDeriv A φ 1 (planeCoords x), 0] μ := by
  have h : partialDeriv μ (staticField φ) x
      = fderiv ℝ φ (planeCoords x) (planeCoords (Pi.single μ 1)) := partialDeriv_planeCoords hφ μ
  rw [spacetimeCovDeriv, h, planeCoords_single]
  fin_cases μ <;>
    simp [covDeriv, partialDeriv, staticPotential, staticField, single_zero, single_one]

private theorem higgsFieldStrength_static
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) (planeCoords x)) (μ ν : Fin 4) :
    higgsFieldStrength (staticPotential A) μ ν x
      = magneticField A (planeCoords x)
        * ((if μ = 1 ∧ ν = 2 then 1 else 0) - if μ = 2 ∧ ν = 1 then 1 else 0) := by
  have h : ∀ μ ν : Fin 4, partialDeriv μ (fun y => staticPotential A y ν) x
      = ![0, fderiv ℝ (fun y => A y 0) (planeCoords x) (planeCoords (Pi.single μ 1)),
          fderiv ℝ (fun y => A y 1) (planeCoords x) (planeCoords (Pi.single μ 1)), 0] ν := by
    intro μ ν
    fin_cases ν
    · simp [staticPotential, partialDeriv]
    · exact partialDeriv_planeCoords (f := fun y => A y 0) (hA 0) μ
    · exact partialDeriv_planeCoords (f := fun y => A y 1) (hA 1) μ
    · simp [staticPotential, partialDeriv]
  rw [higgsFieldStrength, h, h, planeCoords_single, planeCoords_single]
  fin_cases μ <;> fin_cases ν <;>
    simp [magneticField, partialDeriv, single_zero, single_one]

/-- The Lagrangian of the static string is minus the energy density in the plane. -/
theorem higgsLagrangian_static (hφ : DifferentiableAt ℝ φ (planeCoords x))
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) (planeCoords x)) :
    higgsLagrangian β (staticPotential A) (staticField φ) x
      = -vortexDensity β A φ (planeCoords x) := by
  simp only [higgsLagrangian, covDeriv_static hφ, higgsFieldStrength_static hA, vortexDensity,
    Fin.sum_univ_four, Fin.sum_univ_two, staticField, minkowskiSign]
  simp
  ring

/-- `T_00` is the energy density of the plane. -/
theorem spacetimeStress_static_time (hφ : DifferentiableAt ℝ φ (planeCoords x))
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) (planeCoords x)) :
    spacetimeStress β (staticPotential A) (staticField φ) x 0 0
      = vortexDensity β A φ (planeCoords x) := by
  rw [spacetimeStress, of_apply, higgsLagrangian_static hφ hA]
  simp [covDeriv_static hφ, higgsFieldStrength_static hA, minkowskiSign]

/-- **Tension equals energy per length**: the stress `T_33` along the string is minus the energy
density. -/
theorem spacetimeStress_static_axis (hφ : DifferentiableAt ℝ φ (planeCoords x))
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) (planeCoords x)) :
    spacetimeStress β (staticPotential A) (staticField φ) x 3 3
      = -vortexDensity β A φ (planeCoords x) := by
  rw [spacetimeStress, of_apply, higgsLagrangian_static hφ hA]
  simp [covDeriv_static hφ, higgsFieldStrength_static hA, minkowskiSign]

/-- The components of the stress that mix `t` or `z` with another direction vanish. -/
theorem spacetimeStress_static_mixed (hφ : DifferentiableAt ℝ φ (planeCoords x))
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) (planeCoords x)) {μ ν : Fin 4}
    (h : μ = 0 ∨ μ = 3) (hne : μ ≠ ν) :
    spacetimeStress β (staticPotential A) (staticField φ) x μ ν = 0 ∧
      spacetimeStress β (staticPotential A) (staticField φ) x ν μ = 0 := by
  constructor <;> rw [spacetimeStress, of_apply] <;> rcases h with rfl | rfl <;>
    simp [covDeriv_static hφ, higgsFieldStrength_static hA, hne, hne.symm]

/-- The boost along the `z` axis with the rapidity `w`. -/
noncomputable def zBoost (w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh w, 0, 0, Real.sinh w; 0, 1, 0, 0; 0, 0, 1, 0; Real.sinh w, 0, 0, Real.cosh w]

/-- **The string looks the same to every observer who moves along it**: its stress is invariant
under the boosts along the string. -/
theorem zBoost_spacetimeStress (hφ : DifferentiableAt ℝ φ (planeCoords x))
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) (planeCoords x)) (w : ℝ) :
    (zBoost w)ᵀ * spacetimeStress β (staticPotential A) (staticField φ) x * zBoost w
      = spacetimeStress β (staticPotential A) (staticField φ) x := by
  set T := spacetimeStress β (staticPotential A) (staticField φ) x with hT
  have h00 : T 0 0 = vortexDensity β A φ (planeCoords x) := spacetimeStress_static_time hφ hA
  have h33 : T 3 3 = -vortexDensity β A φ (planeCoords x) := spacetimeStress_static_axis hφ hA
  have h0 : ∀ ν, (0 : Fin 4) ≠ ν → T 0 ν = 0 ∧ T ν 0 = 0 := fun ν hν =>
    spacetimeStress_static_mixed hφ hA (Or.inl rfl) hν
  have h3 : ∀ ν, (3 : Fin 4) ≠ ν → T 3 ν = 0 ∧ T ν 3 = 0 := fun ν hν =>
    spacetimeStress_static_mixed hφ hA (Or.inr rfl) hν
  have hc := Real.cosh_sq_sub_sinh_sq w
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, zBoost, h00, h33, (h0 1 (by decide)).1,
      (h0 1 (by decide)).2, (h0 2 (by decide)).1, (h0 2 (by decide)).2, (h0 3 (by decide)).1,
      (h0 3 (by decide)).2, (h3 1 (by decide)).1, (h3 1 (by decide)).2, (h3 2 (by decide)).1,
      (h3 2 (by decide)).2] <;>
    first
    | ring1
    | linear_combination vortexDensity β A φ (planeCoords x) * hc
    | linear_combination -vortexDensity β A φ (planeCoords x) * hc

end PhysicsMath.ClassicalFieldTheory.Vortices
