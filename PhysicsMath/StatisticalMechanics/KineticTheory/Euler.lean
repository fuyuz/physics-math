module

public import PhysicsMath.FluidDynamics.Ideal.Calculus
public import PhysicsMath.FluidDynamics.Ideal.Euler
public import PhysicsMath.StatisticalMechanics.KineticTheory.BalanceLaws
public import PhysicsMath.StatisticalMechanics.KineticTheory.HTheorem

/-!
# Euler's equations for a gas in local equilibrium

If the distribution is a Maxwell distribution at every point and time, the stress is a pressure
`p = n T`, the heat flux vanishes, and the fields `ρ = m n`, `u`, `T` satisfy the compressible
Euler equations of an ideal monatomic gas with `e = (3/2) T/m`. The entropy per mass is constant
along the flow: `p ρ^{-5/3}` does not change.

A solution of the Boltzmann equation that is exactly a local Maxwell distribution is special:
the Maxwell distribution must also solve the free transport equation. That gases are *close* to
local equilibrium when collisions are frequent, and that the Euler equations then hold
approximately (the hydrodynamic limit), is **not** proved here.

## Physical assumptions
- The Boltzmann equation (`SolvesBoltzmann`, `Postulates.lean`).
- `f` is a local Maxwell distribution everywhere (an assumption about the particular state).

## Main results
- `numberDensity_maxwellian`, ...: the fields of a Maxwell distribution
- `SolvesBoltzmann.solvesContinuity_of_maxwellian`, `SolvesBoltzmann.solvesEuler_of_maxwellian`
- `SolvesBoltzmann.energy_of_maxwellian`, `SolvesBoltzmann.variance_of_maxwellian`
- `SolvesBoltzmann.isentropic_of_maxwellian`: `D(p ρ^{-5/3})/Dt = 0`

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  chapter "Hydrodynamical Limits"
- E. M. Lifshitz, L. P. Pitaevskii, *Physical Kinetics*, §5
-/

@[expose] public section

open MeasureTheory Real Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.ContinuumMechanics.Thermodynamics PhysicsMath.FluidDynamics.Ideal
open scoped Matrix

namespace PhysicsMath.StatisticalMechanics.KineticTheory

/-! ### The fields of a Maxwell distribution -/

section Fields

variable {f : PhaseDensity} {y : Event} {n θ m : ℝ} {u : Velocity}
  (hf : f y = maxwellian n u θ) (hθ : 0 < θ)
include hf hθ

theorem numberDensity_maxwellian : numberDensity f y = n := by
  rw [numberDensity, hf, integral_maxwellian hθ]

theorem meanVelocity_maxwellian (hn : n ≠ 0) : meanVelocity f y = u := by
  funext i
  have h1 : Integrable fun v => v i * maxwellian n u θ v :=
    integrable_mul_maxwellian hθ n u (isPolyBounded_apply i) (continuous_apply i)
  have h2 : Integrable fun v => maxwellian n u θ v := by
    simpa using integrable_mul_maxwellian hθ n u (isPolyBounded_const 1) continuous_const
  have h := integral_sub_maxwellian hθ n u i
  simp only [sub_mul] at h
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul, integral_maxwellian hθ,
    sub_eq_zero] at h
  rw [meanVelocity, numberDensity_maxwellian hf hθ, hf, h, mul_div_cancel_right₀ _ hn]

omit hf in
private theorem integral_radiusSq_sub_maxwellian :
    ∫ v, radiusSq (v - u) * maxwellian n u θ v = 3 * n * θ := by
  have hi : ∀ i : Fin 3, Integrable fun v => (v i - u i) * (v i - u i) * maxwellian n u θ v :=
    fun i => integrable_mul_maxwellian hθ n u
      ((isPolyBounded_sub_apply u i).mul (isPolyBounded_sub_apply u i)) (by fun_prop)
  have e : (fun v => radiusSq (v - u) * maxwellian n u θ v)
      = fun v => ∑ i, (v i - u i) * (v i - u i) * maxwellian n u θ v := by
    funext v
    simp only [radiusSq, Finset.sum_mul, sq, Pi.sub_apply]
  rw [e, integral_finsetSum _ fun i _ => hi i]
  simp only [integral_sub_mul_sub_maxwellian hθ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem kineticStress_maxwellian (hn : n ≠ 0) :
    kineticStress m f y = -(m * n * θ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  rw [kineticStress, Matrix.of_apply, meanVelocity_maxwellian hf hθ hn, hf,
    integral_sub_mul_sub_maxwellian hθ, Matrix.smul_apply, Matrix.one_apply]
  split <;> simp [mul_assoc]

theorem specificEnergy_maxwellian (hn : n ≠ 0) : specificEnergy f y = 3 / 2 * θ := by
  rw [specificEnergy, meanVelocity_maxwellian hf hθ hn, numberDensity_maxwellian hf hθ, hf,
    integral_radiusSq_sub_maxwellian hθ]
  field_simp

theorem thermalVariance_maxwellian (hn : n ≠ 0) : thermalVariance f y = θ := by
  rw [thermalVariance, meanVelocity_maxwellian hf hθ hn, numberDensity_maxwellian hf hθ, hf,
    integral_radiusSq_sub_maxwellian hθ]
  field_simp

/-- A Maxwell distribution is its own local Maxwell distribution. -/
theorem localMaxwellian_maxwellian (hn : n ≠ 0) : localMaxwellian f y = f y := by
  rw [localMaxwellian, numberDensity_maxwellian hf hθ, meanVelocity_maxwellian hf hθ hn,
    thermalVariance_maxwellian hf hθ hn, hf]

theorem heatFlux_maxwellian (hn : n ≠ 0) : heatFlux m f y = 0 := by
  funext i
  have hi : ∀ j : Fin 3,
      Integrable fun v => (v i - u i) * (v j - u j) * (v j - u j) * maxwellian n u θ v :=
    fun j => integrable_mul_maxwellian hθ n u (((isPolyBounded_sub_apply u i).mul
      (isPolyBounded_sub_apply u j)).mul (isPolyBounded_sub_apply u j)) (by fun_prop)
  have e : (fun v => (v i - u i) * radiusSq (v - u) * maxwellian n u θ v)
      = fun v => ∑ j, (v i - u i) * (v j - u j) * (v j - u j) * maxwellian n u θ v := by
    funext v
    simp only [radiusSq, Finset.sum_mul, Finset.mul_sum, sq, Pi.sub_apply, ← mul_assoc]
  rw [heatFlux, meanVelocity_maxwellian hf hθ hn, hf, e, integral_finsetSum _ fun j _ => hi j]
  simp [integral_sub_cubed_maxwellian hθ]

end Fields

/-! ### Material derivative -/

/-- The material derivative is the derivative in the direction `(1, v)` of spacetime. -/
theorem materialDeriv_eq_fderiv (v : VectorField) (h : ScalarField) (y : Event) :
    materialDeriv v h y = fderiv ℝ h y (event 1 (v y)) := by
  rw [materialDeriv, fderiv_apply_eq_sum, Fin.sum_univ_succ]
  change _ = 1 * partialDeriv 0 h y + ∑ j, v y j * partialDeriv j.succ h y
  rw [one_mul, Fin.sum_univ_succ (f := fun j => v y j * partialDeriv j.succ h y)]

/-! ### Solutions in local equilibrium -/

variable {B : Velocity → Velocity → ℝ} {g : VectorField} {f : PhaseDensity}
  {n θ : ScalarField} {u : VectorField} {m : ℝ}

/-- A **local Maxwell distribution**: at every event `f` is the Maxwell distribution with the
density `n y`, the velocity `u y` and the variance `θ y = T y / m`. -/
structure IsLocalMaxwellian (f : PhaseDensity) (n : ScalarField) (u : VectorField)
    (θ : ScalarField) : Prop where
  density_pos : ∀ y, 0 < n y
  variance_pos : ∀ y, 0 < θ y
  eq : ∀ y, f y = maxwellian (n y) (u y) (θ y)

namespace IsLocalMaxwellian

variable (h : IsLocalMaxwellian f n u θ)
include h

theorem numberDensity_eq : numberDensity f = n :=
  funext fun y => numberDensity_maxwellian (h.eq y) (h.variance_pos y)

theorem meanVelocity_eq : meanVelocity f = u :=
  funext fun y => meanVelocity_maxwellian (h.eq y) (h.variance_pos y) (h.density_pos y).ne'

theorem massDensity_eq (m : ℝ) : massDensity m f = fun y => m * n y :=
  funext fun y => by rw [massDensity, h.numberDensity_eq]

theorem specificEnergy_eq : specificEnergy f = fun y => 3 / 2 * θ y :=
  funext fun y =>
    specificEnergy_maxwellian (h.eq y) (h.variance_pos y) (h.density_pos y).ne'

theorem isIdealStress (m : ℝ) :
    IsIdealStress (fun y => m * n y * θ y) (kineticStress m f) := fun y =>
  kineticStress_maxwellian (h.eq y) (h.variance_pos y) (h.density_pos y).ne'

theorem numberDensity_pos (y : Event) : 0 < numberDensity f y := by
  rw [h.numberDensity_eq]; exact h.density_pos y

private theorem numberDensity_ne_zero (y : Event) : numberDensity f y ≠ 0 :=
  (h.numberDensity_pos y).ne'

theorem contDiff (hd : HasGaussianDecay f) :
    ContDiff ℝ 1 n ∧ ContDiff ℝ 1 u ∧ ContDiff ℝ 1 θ := by
  have hn := h.numberDensity_pos
  refine ⟨h.numberDensity_eq ▸ contDiff_numberDensity hd,
    h.meanVelocity_eq ▸ contDiff_meanVelocity hd fun y => (hn y).ne', ?_⟩
  have e : θ = fun y => 2 / 3 * specificEnergy f y := by
    funext y
    rw [h.specificEnergy_eq]
    ring
  rw [e]
  exact contDiff_const.mul (contDiff_specificEnergy hd fun y => (hn y).ne')

end IsLocalMaxwellian

/-- A solution of the Boltzmann equation in local equilibrium solves the transport equation without
collisions. -/
theorem SolvesBoltzmann.satisfiesTransport_zero_of_maxwellian (hf : SolvesBoltzmann B g f)
    (h : IsLocalMaxwellian f n u θ) : SatisfiesTransport g f 0 := fun y v => by
  refine (hf.eq y v).trans ?_
  change collisionOperator B (f y) v = 0
  rw [h.eq y, collisionOperator_maxwellian]

private theorem conserves_zero : ConservesCollisionInvariants 0 := fun y a b c => by
  simp

variable (hf : SolvesBoltzmann B g f) (h : IsLocalMaxwellian f n u θ) (hd : HasGaussianDecay f)
include hf h hd

/-- **The continuity equation** for `ρ = m n`. -/
theorem SolvesBoltzmann.solvesContinuity_of_maxwellian (m : ℝ) :
    SolvesContinuity (fun y => m * n y) u := by
  have hmass := isMassConserved hd h.numberDensity_ne_zero
    (hf.satisfiesTransport_zero_of_maxwellian h) conserves_zero m
  rw [h.massDensity_eq, h.meanVelocity_eq] at hmass
  obtain ⟨hn, hu, _⟩ := h.contDiff hd
  exact (isMassConserved_iff (contDiff_const.mul hn) hu).1 hmass

private theorem momentum_balanced_of_maxwellian (m : ℝ) (hg : Continuous g) :
    IsMomentumBalanced (fun y => m * n y) u (kineticStress m f) g := by
  have hmom := isMomentumBalanced (m := m) hd h.numberDensity_ne_zero
    (hf.satisfiesTransport_zero_of_maxwellian h) conserves_zero hg
  rwa [h.massDensity_eq, h.meanVelocity_eq] at hmom

/-- **Euler's equation** `ρ (∂_t u + u·∇u) = -∇p + ρ g` with `ρ = m n` and `p = n T = m n θ`. -/
theorem SolvesBoltzmann.solvesEuler_of_maxwellian (m : ℝ) (hg : Continuous g) :
    SolvesEuler (fun y => m * n y) u (fun y => m * n y * θ y) g := by
  obtain ⟨hn, hu, _⟩ := h.contDiff hd
  have hσ : ∀ i j, ContDiff ℝ 1 fun x => kineticStress m f x i j := fun i j =>
    contDiff_kineticStress hd h.numberDensity_ne_zero i j
  exact (h.isIdealStress m).solvesMomentum_iff.1
    ((isMomentumBalanced_iff (contDiff_const.mul hn) hu hσ hg
      ((isMassConserved_iff (contDiff_const.mul hn) hu).2
        (hf.solvesContinuity_of_maxwellian h hd m))).1
      (momentum_balanced_of_maxwellian hf h hd m hg))

/-- **The balance of internal energy** `ρ De/Dt = -p ∇·u` with `e = (3/2) θ = (3/2) T/m`. -/
theorem SolvesBoltzmann.energy_of_maxwellian (m : ℝ) (hg : Continuous g) (y : Event) :
    m * n y * materialDeriv u (fun z => 3 / 2 * θ z) y
      = -(m * n y * θ y) * spatialDiv u y := by
  obtain ⟨hn, hu, hθ⟩ := h.contDiff hd
  have hρ : ContDiff ℝ 1 fun z => m * n z := contDiff_const.mul hn
  have hσ : ∀ i j, ContDiff ℝ 1 fun x => kineticStress m f x i j := fun i j =>
    contDiff_kineticStress hd h.numberDensity_ne_zero i j
  have hen := isEnergyBalanced (m := m) hd h.numberDensity_ne_zero
    (hf.satisfiesTransport_zero_of_maxwellian h) conserves_zero hg
  have hq : heatFlux m f = 0 := funext fun z =>
    heatFlux_maxwellian (h.eq z) (h.variance_pos z) (h.density_pos z).ne'
  rw [h.massDensity_eq, h.meanVelocity_eq, h.specificEnergy_eq, hq] at hen
  have he : ContDiff ℝ 1 fun z => 3 / 2 * θ z := contDiff_const.mul hθ
  have key := (isEnergyBalanced_iff (q := 0) (r := 0) hρ he hu hσ contDiff_const hg
    continuous_const
    ((isMassConserved_iff hρ hu).2 (hf.solvesContinuity_of_maxwellian h hd m))
    (momentum_balanced_of_maxwellian hf h hd m hg)).1 hen y
  have hsp : stressPower (kineticStress m f) u y = -(m * n y * θ y) * spatialDiv u y := by
    rw [← trace_gradient, stressPower, h.isIdealStress m y, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.one_apply, Matrix.diag]
  have hdiv : spatialDiv (0 : VectorField) y = 0 := by
    simp [spatialDiv]
  rw [key, hsp, hdiv, Pi.zero_apply, mul_zero, sub_zero, add_zero]

/-- The temperature follows `Dθ/Dt = -(2/3) θ ∇·u`. -/
theorem SolvesBoltzmann.variance_of_maxwellian (hg : Continuous g) (y : Event) :
    materialDeriv u θ y = -(2 / 3) * θ y * spatialDiv u y := by
  obtain ⟨_, _, hθ⟩ := h.contDiff hd
  have key := hf.energy_of_maxwellian h hd 1 hg y
  have e : materialDeriv u (fun z => 3 / 2 * θ z) y = 3 / 2 * materialDeriv u θ y := by
    rw [materialDeriv_eq_fderiv, materialDeriv_eq_fderiv,
      fderiv_const_mul (hθ.differentiable one_ne_zero y), _root_.smul_apply, smul_eq_mul]
  rw [e] at key
  refine mul_left_cancel₀ (h.density_pos y).ne' ?_
  linear_combination (2 / 3 : ℝ) * key

/-- **The flow is isentropic**: `p ρ^{-5/3}` is constant along the flow. -/
theorem SolvesBoltzmann.isentropic_of_maxwellian (m : ℝ) (hg : Continuous g) (y : Event) :
    materialDeriv u (fun z => (m * n z * θ z) * (m * n z) ^ (-(5 / 3) : ℝ)) y = 0 := by
  obtain ⟨hn, hu, hθ⟩ := h.contDiff hd
  have hρ : ContDiff ℝ 1 fun z => m * n z := contDiff_const.mul hn
  rcases eq_or_ne m 0 with rfl | hm
  · simp [materialDeriv]
  have hρ0 : ∀ z, m * n z ≠ 0 := fun z => mul_ne_zero hm (h.density_pos z).ne'
  have e : (fun z => (m * n z * θ z) * (m * n z) ^ (-(5 / 3) : ℝ))
      = fun z => θ z * (m * n z) ^ (-(2 / 3) : ℝ) := by
    funext z
    have h1 : (m * n z) ^ (-(2 / 3) : ℝ) = m * n z * (m * n z) ^ (-(5 / 3) : ℝ) := by
      rw [show (-(2 / 3) : ℝ) = -(5 / 3) + 1 by norm_num, rpow_add_one (hρ0 z), mul_comm]
    rw [h1]; ring
  -- the continuity equation as `Dρ/Dt = -ρ ∇·u`
  have hc : materialDeriv u (fun z => m * n z) y = -(m * n y) * spatialDiv u y := by
    have h1 := (hf.solvesContinuity_of_maxwellian h hd m).eq y
    have h2 := transport (hf.solvesContinuity_of_maxwellian h hd m)
      (f := fun _ => 1) contDiff_const y
    simp only [mul_one] at h2
    have h3 : materialDeriv u (fun _ => (1 : ℝ)) y = 0 := by
      simp [materialDeriv]
    rw [h3, mul_zero, h1] at h2
    have h4 : spatialDiv (fun z j => m * n z * u z j) y
        = (∑ j, u y j * partialDeriv j.succ (fun z => m * n z) y)
          + m * n y * spatialDiv u y := by
      rw [spatialDiv, spatialDiv, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [partialDeriv_mul (hρ.differentiable one_ne_zero y)
        ((contDiff_pi.1 hu j).differentiable one_ne_zero y)]
      ring
    rw [materialDeriv]
    linear_combination h1 - h4
  have hD := hf.variance_of_maxwellian h hd hg y
  have hpow : HasFDerivAt (fun z => (m * n z) ^ (-(2 / 3) : ℝ))
      ((-(2 / 3) * (m * n y) ^ (-(2 / 3) - 1 : ℝ)) • fderiv ℝ (fun z => m * n z) y) y :=
    ((hρ.differentiable one_ne_zero y).hasFDerivAt).rpow_const (Or.inl (hρ0 y))
  have hmul := ((hθ.differentiable one_ne_zero y).hasFDerivAt).fun_mul hpow
  have h5 : (m * n y) ^ (-(2 / 3) : ℝ) = (m * n y) ^ (-(2 / 3) - 1 : ℝ) * (m * n y) := by
    rw [rpow_sub_one (hρ0 y), div_mul_cancel₀ _ (hρ0 y)]
  rw [materialDeriv_eq_fderiv] at hc hD ⊢
  rw [e, hmul.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [hc, hD, h5]
  ring

end PhysicsMath.StatisticalMechanics.KineticTheory
