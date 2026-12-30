module

public import PhysicsMath.Relativity.Cosmology.HubbleRate

/-!
# A homogeneous scalar field in an expanding universe

A real scalar field `φ` with the potential `V`. Its stress-energy tensor is
`T_ab = ∂_a φ ∂_b φ - g_ab (½ g^cd ∂_c φ ∂_d φ - V(φ))`; that this is the stress-energy tensor of
the action `∫ √|det g| (½ g^ab ∂_a φ ∂_b φ - V(φ))` is proved in `Inflation/ScalarAction.lean`.

A field that depends on `x⁰` only is a perfect fluid with `ε = φ'²/2 + V`, `p = φ'²/2 - V`. The
Friedmann equations then imply the field equation `φ'' + 3 H φ' + V'(φ) = 0` where `φ' ≠ 0`, and
for `Λ = 0` the expansion accelerates exactly if `φ'² < V(φ)`: this is inflation.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`).

## Inputs
The symmetric form of the metric, the scalar field with its potential, and that the field is
homogeneous. Units of `φ` and `V` are such that the action is as above.

## Main definitions
- `scalarLagrangian`, `scalarStressEnergy`
- `fieldEnergyDensity`, `fieldPressure`

## Main results
- `scalarStressEnergy_flrwMetric`: a homogeneous field is a comoving perfect fluid
- `satisfiesEinsteinEquation_scalarField_iff`
- `scalarField_equation`: `φ'' + 3 H φ' + V'(φ) = 0`
- `hasDerivAt_hubbleRate_scalarField`: `H' = -κ φ'²/2 + k/a²`
- `scalarField_acceleration`, `scalarField_accelerates_iff`

## Not covered
The field equation where `φ' = 0`, which does not follow from Einstein's equation; inhomogeneous
fields. A free inhomogeneous field in a given expansion is in `Cosmology/Fluctuations/`, the field
together with the perturbations of the metric, to first order, in `Cosmology/Perturbations/`.

## References
- A. H. Guth, *Inflationary universe: A possible solution to the horizon and flatness problems*,
  Phys. Rev. D 23, 347 (1981)
- A. D. Linde, *A new inflationary universe scenario: A possible solution of the horizon,
  flatness, homogeneity, isotropy and primordial monopole problems*, Phys. Lett. B 108, 389 (1982)
- A. Albrecht, P. J. Steinhardt, *Cosmology for Grand Unified Theories with Radiatively Induced
  Symmetry Breaking*, Phys. Rev. Lett. 48, 1220 (1982)
-/

@[expose] public section

open scoped Matrix Topology
open PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

/-- The Lagrangian density `½ g^ab ∂_a φ ∂_b φ - V(φ)` of a scalar field. -/
noncomputable def scalarLagrangian {n : ℕ} (g : ChartMetric n) (V : ℝ → ℝ)
    (φ : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  (fun a => partialDeriv a φ y) ⬝ᵥ (g.inverse y *ᵥ fun b => partialDeriv b φ y) / 2 - V (φ y)

/-- The **stress-energy tensor of a scalar field**,
`T_ab = ∂_a φ ∂_b φ - g_ab (½ g^cd ∂_c φ ∂_d φ - V(φ))`. -/
noncomputable def scalarStressEnergy {n : ℕ} (g : ChartMetric n) (V : ℝ → ℝ)
    (φ : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (fun a => partialDeriv a φ y) (fun b => partialDeriv b φ y)
    - scalarLagrangian g V φ y • g.toFun y

/-- The energy density `φ'²/2 + V(φ)` of a homogeneous field. -/
noncomputable def fieldEnergyDensity (V φ : ℝ → ℝ) (t : ℝ) : ℝ := deriv φ t ^ 2 / 2 + V (φ t)

/-- The pressure `φ'²/2 - V(φ)` of a homogeneous field. -/
noncomputable def fieldPressure (V φ : ℝ → ℝ) (t : ℝ) : ℝ := deriv φ t ^ 2 / 2 - V (φ t)

variable {a : ScaleFactor} {k Λ κ t : ℝ} {V φ : ℝ → ℝ} {y : Fin 4 → ℝ}

/-- **A homogeneous scalar field is a comoving perfect fluid** with `ε = φ'²/2 + V` and
`p = φ'²/2 - V`. -/
theorem scalarStressEnergy_flrwMetric (hy : y ∈ flrwDomain a k)
    (hφ : DifferentiableAt ℝ φ (y 0)) :
    scalarStressEnergy (flrwMetric a k) V (fun z => φ (z 0)) y
      = comovingFluid a k (fieldEnergyDensity V φ) (fieldPressure V φ) y := by
  have hd : (fun c => partialDeriv c (fun z : Fin 4 → ℝ => φ (z 0)) y)
      = Pi.single 0 (deriv φ (y 0)) := by
    funext c
    rw [partialDeriv_coord (F := φ) hφ.hasDerivAt, Pi.single_apply]
  have hinv : (flrwMetric a k).inverse y
      = Matrix.diagonal fun i => (flrwDiagonal a k i y)⁻¹ := ChartMetric.inverse_ofDiagonal hy
  have hL : scalarLagrangian (flrwMetric a k) V (fun z => φ (z 0)) y
      = fieldPressure V φ (y 0) := by
    rw [scalarLagrangian, hd, hinv, single_dotProduct, Matrix.mulVec_diagonal,
      flrwDiagonal_zero, Pi.single_eq_same, fieldPressure]
    ring
  rw [scalarStressEnergy, hL, hd, flrwMetric_toFun, comovingFluid_eq]
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · subst hi
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, flrwDiagonal_zero, smul_eq_mul, ↓reduceIte, fieldPressure,
        fieldEnergyDensity]
      ring
    · simp [Matrix.vecMulVec_apply, hi]
  · have h : (Pi.single 0 (deriv φ (y 0)) : Fin 4 → ℝ) i
        * (Pi.single 0 (deriv φ (y 0)) : Fin 4 → ℝ) j = 0 := by
      by_cases hi : i = 0
      · subst hi
        simp [Ne.symm hij]
      · simp [hi]
    simp [Matrix.vecMulVec_apply, hij, h]

/-- Einstein's equation with a homogeneous scalar field is equivalent to the Friedmann equations
with `ε = φ'²/2 + V` and `p = φ'²/2 - V`. -/
theorem satisfiesEinsteinEquation_scalarField_iff
    (hφ : ∀ t ∈ a.times, DifferentiableAt ℝ φ t) :
    SatisfiesEinsteinEquation (flrwMetric a k) Λ κ
        (scalarStressEnergy (flrwMetric a k) V fun z => φ (z 0))
      ↔ ∀ t ∈ a.times,
        FriedmannEquations a k Λ κ (fieldEnergyDensity V φ) (fieldPressure V φ) t := by
  rw [← satisfiesEinsteinEquation_flrwMetric_iff]
  refine forall₂_congr fun y (hy : y ∈ flrwDomain a k) => ?_
  rw [scalarStressEnergy_flrwMetric hy (hφ _ hy.1)]

/-- The continuity equation of a homogeneous field, `φ' (φ'' + 3 H φ' + V'(φ)) = 0`, if the
Friedmann equations hold near the time `t`. -/
theorem deriv_mul_scalarField_equation
    (h : ∀ᶠ s in 𝓝 t,
      FriedmannEquations a k Λ κ (fieldEnergyDensity V φ) (fieldPressure V φ) s)
    (hκ : κ ≠ 0) (ht : t ∈ a.times) {φ'' V' : ℝ} (hφ : DifferentiableAt ℝ φ t)
    (hφ' : HasDerivAt (deriv φ) φ'' t) (hV : HasDerivAt V V' (φ t)) :
    deriv φ t * (φ'' + 3 * hubbleRate a t * deriv φ t + V') = 0 := by
  have h1 : HasDerivAt (fieldEnergyDensity V φ) (deriv φ t * φ'' + V' * deriv φ t) t := by
    refine (((hφ'.fun_pow 2).div_const 2).fun_add (hV.comp t hφ.hasDerivAt)).congr_deriv ?_
    push_cast
    ring
  have h2 := h1.unique (hasDerivAt_energyDensity_of_eventually h hκ ht)
  have h3 : fieldEnergyDensity V φ t + fieldPressure V φ t = deriv φ t ^ 2 := by
    rw [fieldEnergyDensity, fieldPressure]
    ring
  rw [h3, ← hubbleRate] at h2
  linear_combination h2

/-- **The field equation** `φ'' + 3 H φ' + V'(φ) = 0` of the inflaton, where `φ' ≠ 0`. -/
theorem scalarField_equation
    (h : ∀ᶠ s in 𝓝 t,
      FriedmannEquations a k Λ κ (fieldEnergyDensity V φ) (fieldPressure V φ) s)
    (hκ : κ ≠ 0) (ht : t ∈ a.times) {φ'' V' : ℝ} (hφ : DifferentiableAt ℝ φ t)
    (hφ' : HasDerivAt (deriv φ) φ'' t) (hV : HasDerivAt V V' (φ t)) (h0 : deriv φ t ≠ 0) :
    φ'' + 3 * hubbleRate a t * deriv φ t + V' = 0 :=
  (mul_eq_zero.1 (deriv_mul_scalarField_equation h hκ ht hφ hφ' hV)).resolve_left h0

/-- `H' = -κ φ'²/2 + k/a²`. -/
theorem hasDerivAt_hubbleRate_scalarField
    (h : FriedmannEquations a k Λ κ (fieldEnergyDensity V φ) (fieldPressure V φ) t)
    (ht : t ∈ a.times) :
    HasDerivAt (hubbleRate a) (-(κ * deriv φ t ^ 2) / 2 + k / a.toFun t ^ 2) t := by
  refine (h.hasDerivAt_hubbleRate ht).congr_deriv ?_
  rw [fieldEnergyDensity, fieldPressure]
  ring

/-- `a''/a = κ (V(φ) - φ'²)/3 + Λ/3`. -/
theorem scalarField_acceleration
    (h : FriedmannEquations a k Λ κ (fieldEnergyDensity V φ) (fieldPressure V φ) t) :
    deriv (deriv a.toFun) t / a.toFun t = κ * (V (φ t) - deriv φ t ^ 2) / 3 + Λ / 3 := by
  rw [h.acceleration, fieldEnergyDensity, fieldPressure]
  ring

/-- **The condition for inflation**: without a cosmological constant the expansion accelerates if
and only if `φ'² < V(φ)`. -/
theorem scalarField_accelerates_iff
    (h : FriedmannEquations a k 0 κ (fieldEnergyDensity V φ) (fieldPressure V φ) t)
    (hκ : 0 < κ) (ht : t ∈ a.times) :
    0 < deriv (deriv a.toFun) t ↔ deriv φ t ^ 2 < V (φ t) := by
  have h1 := scalarField_acceleration h
  rw [zero_div, add_zero] at h1
  rw [← div_pos_iff_of_pos_right (a.pos t ht), h1, div_pos_iff_of_pos_right three_pos,
    mul_pos_iff_of_pos_left hκ, sub_pos]

end PhysicsMath.Relativity.Cosmology
