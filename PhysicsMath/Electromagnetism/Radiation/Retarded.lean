module

public import PhysicsMath.Electromagnetism.Electrostatics.Poisson
public import PhysicsMath.Electromagnetism.Maxwell.ChargeConservation
public import PhysicsMath.Electromagnetism.Radiation.Lorenz
public import PhysicsMath.Mathematics.RetardedPotential

/-!
# Retarded potentials solve Maxwell's equations

The potential
`A^μ(t, x) = ∫ J^μ(t - |z|, x - z)/(4π|z|) dz`
of a conserved `C²` current that stays inside a cylinder `|x| ≤ R` is in the Lorenz gauge and solves
Maxwell's equations. Charge conservation is necessary for any solution
(`Maxwell/ChargeConservation.lean`), so it is not an extra restriction. The potential at an event
depends only on the current on the past light cone of the event.

## Physical assumptions
- None beyond the Maxwell theory, `SolvesMaxwell`, which follows from stationary action.
- The current describes the system. It is assumed to be `C²` and to vanish for `|x| > R` with one
  radius `R` for all times. Charges that move away without bound are not covered.

Among all solutions the retarded one is singled out by the absence of a field before the source is
switched on: see `Uniqueness.lean`.

## Main definitions
- `retardedSolution J`

## Main results
- `lorenzDivergence_retardedSolution`: the Lorenz gauge condition
- `solvesMaxwell_retardedSolution`: Maxwell's equations
- `retardedSolution_staticCurrent`: for static sources the Coulomb potential and its magnetic
  analogue
- `retardedSolution_congr`, `electricField_retardedSolution_eq_zero`: causality

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §6.4, §6.5
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §62
-/

@[expose] public section

open MeasureTheory Filter PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology ContDiff Real

namespace PhysicsMath.Electromagnetism.Radiation

/-- The retarded potential of the current `J`, with covariant components
`A_μ = η_μμ ∫ J^μ(x - (|z|, z))/(4π|z|) dz`. -/
noncomputable def retardedSolution (J : Current) : Potential :=
  fun x μ => metricSign μ * retardedPotential (fun y => J y μ) x

variable {J J' : Current} {R : ℝ}

theorem SpatiallySupported.component (hs : SpatiallySupported J R) (μ : Fin 4) :
    SpatiallySupported (fun y => J y μ) R :=
  fun y hy => by simp [hs y hy]

theorem contDiff_retardedSolution (hJ : ContDiff ℝ 2 J) (hs : SpatiallySupported J R) :
    ContDiff ℝ 2 (retardedSolution J) :=
  contDiff_pi.2 fun μ => contDiff_const.mul
    (contDiff_retardedPotential 2 (contDiff_pi.1 hJ μ) (SpatiallySupported.component hs μ))

/-- A retarded potential of a conserved current is in the **Lorenz gauge** `∂_μ A^μ = 0`. -/
theorem lorenzDivergence_retardedSolution (hJ : ContDiff ℝ 1 J) (hs : SpatiallySupported J R)
    (hc : ∀ x, ∑ μ, partialDeriv μ (fun y => J y μ) x = 0) (x : FourVector) :
    lorenzDivergence (retardedSolution J) x = 0 := by
  have hJμ : ∀ μ, ContDiff ℝ 1 fun y => J y μ := contDiff_pi.1 hJ
  have hsμ := SpatiallySupported.component hs
  have h1 : ∀ μ, metricSign μ * partialDeriv μ (fun y => retardedSolution J y μ) x
      = retardedPotential (partialDeriv μ fun y => J y μ) x := by
    intro μ
    have hsq : metricSign μ * metricSign μ = 1 := by fin_cases μ <;> simp [metricSign]
    have hd := contDiff_retardedPotential 1 (hJμ μ) (hsμ μ)
    have h : (fun y => retardedSolution J y μ)
        = fun y => metricSign μ * retardedPotential (fun w => J w μ) y := rfl
    rw [h, partialDeriv_const_mul _ (hd.differentiable (by simp) x), ← mul_assoc, hsq, one_mul,
      partialDeriv_retardedPotential (hJμ μ) (hsμ μ)]
  have hi : ∀ μ, Integrable fun z => newtonKernel z
      • partialDeriv μ (fun y => J y μ) (x - lightShift z) := fun μ =>
    integrable_retarded (continuous_partialDeriv (hJμ μ)) ((hsμ μ).partialDeriv μ) x
  simp only [lorenzDivergence, h1, retardedPotential]
  rw [← integral_finsetSum _ fun μ _ => hi μ]
  simp only [← Finset.smul_sum, hc, smul_zero, integral_zero]

/-- **The retarded potential solves Maxwell's equations.** -/
theorem solvesMaxwell_retardedSolution (hJ : ContDiff ℝ 2 J) (hs : SpatiallySupported J R)
    (hc : ∀ x, ∑ μ, partialDeriv μ (fun y => J y μ) x = 0) :
    SolvesMaxwell J (retardedSolution J) := by
  have hA := contDiff_retardedSolution hJ hs
  refine ⟨hA, fun x ν => ?_⟩
  rw [sum_partialDeriv_fieldStrengthUp_of_lorenz hA.contDiffAt
    (Eventually.of_forall (lorenzDivergence_retardedSolution (hJ.of_le one_le_two) hs hc))]
  have hJν : ContDiff ℝ 2 fun y => J y ν := contDiff_pi.1 hJ ν
  have hsν := SpatiallySupported.component hs ν
  have hφ := contDiff_retardedPotential 2 hJν hsν
  have h2 : ∀ μ : Fin 4, partialDeriv μ (partialDeriv μ fun y => retardedSolution J y ν) x
      = metricSign ν
        * partialDeriv μ (partialDeriv μ (retardedPotential fun y => J y ν)) x := by
    intro μ
    have h : (partialDeriv μ fun y => retardedSolution J y ν)
        = fun y => metricSign ν * partialDeriv μ (retardedPotential fun w => J w ν) y :=
      funext fun y => partialDeriv_const_mul _ (hφ.differentiable two_ne_zero y)
    rw [h, partialDeriv_const_mul _
      ((contDiff_partialDeriv (n := 1) hφ).differentiable one_ne_zero x)]
  have hsq : metricSign ν * metricSign ν = 1 := by fin_cases ν <;> simp [metricSign]
  have hwave := wave_retardedPotential hJν hsν x
  have hbox : dalembertian (fun y => retardedSolution J y ν) x = metricSign ν * J x ν := by
    rw [← hwave]
    simp only [dalembertian, h2, Fin.sum_univ_four, Fin.sum_univ_three]
    have s1 : (1 : Fin 3).succ = 2 := rfl
    have s2 : (2 : Fin 3).succ = 3 := rfl
    rw [Fin.succ_zero_eq_one, s1, s2]
    simp [metricSign]
    ring
  rw [hbox, ← mul_assoc, hsq, one_mul]

/-- **Static sources** give the Coulomb potential of the charge density and the corresponding
potential of the current density. -/
theorem retardedSolution_staticCurrent (ρ : Space → ℝ) (j : Space → Space) :
    retardedSolution (staticCurrent ρ j)
      = staticPotential (newtonPotential ρ) fun y i => newtonPotential (fun w => j w i) y := by
  funext x μ
  have h : ∀ (f : Space → ℝ),
      retardedPotential (fun y => f (spatial y)) x = newtonPotential f (spatial x) := by
    intro f
    rw [newtonPotential_eq_integral]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hz : spatial (x - lightShift z) = spatial x - z := by
      rw [map_sub, show lightShift z = Fin.cons (radius z) z from rfl, spatial_cons]
    simp only [hz, smul_eq_mul]
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [retardedSolution, staticCurrent, staticPotential, Fin.cons_zero, h]
    simp [metricSign]
  · have hi : metricSign i.succ = -1 := by fin_cases i <;> rfl
    simp only [retardedSolution, staticCurrent, staticPotential, Fin.cons_succ, hi,
      neg_one_mul, h fun w => j w i]

/-- **Causality**: the potential at the event `x` depends only on the current on the past light
cone `x - (|z|, z)` of `x`. -/
theorem retardedSolution_congr {x : FourVector}
    (h : ∀ z : Space, J (x - lightShift z) = J' (x - lightShift z)) :
    retardedSolution J x = retardedSolution J' x := by
  funext μ
  rw [retardedSolution, retardedSolution,
    retardedPotential_congr (f := fun y => J y μ) (f' := fun y => J' y μ) fun z => by
      rw [h z]]

/-- Before the source is switched on there is no potential. -/
theorem retardedSolution_eq_zero_of_lt {t₀ : ℝ} (hJ : ∀ y : FourVector, y 0 < t₀ → J y = 0)
    {x : FourVector} (hx : x 0 < t₀) : retardedSolution J x = 0 := by
  funext μ
  rw [retardedSolution, retardedPotential_eq_zero_of_lt (t₀ := t₀)
    (fun y hy => by rw [hJ y hy, Pi.zero_apply]) hx, mul_zero, Pi.zero_apply]

/-- Before the source is switched on there is no field. -/
theorem fieldStrength_retardedSolution_eq_zero {t₀ : ℝ}
    (hJ : ∀ y : FourVector, y 0 < t₀ → J y = 0) {x : FourVector} (hx : x 0 < t₀) (μ ν : Fin 4) :
    fieldStrength (retardedSolution J) x μ ν = 0 := by
  have h : ∀ ν : Fin 4, (fun y => retardedSolution J y ν) =ᶠ[𝓝 x] fun _ => 0 := by
    intro ν
    filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually_lt_const hx] with y hy
    rw [retardedSolution_eq_zero_of_lt hJ hy, Pi.zero_apply]
  simp [fieldStrength, partialDeriv, (h _).fderiv_eq]

theorem electricField_retardedSolution_eq_zero {t₀ : ℝ}
    (hJ : ∀ y : FourVector, y 0 < t₀ → J y = 0) {x : FourVector} (hx : x 0 < t₀) :
    electricField (retardedSolution J) x = 0 :=
  funext fun _ => fieldStrength_retardedSolution_eq_zero hJ hx _ _

theorem magneticField_retardedSolution_eq_zero {t₀ : ℝ}
    (hJ : ∀ y : FourVector, y 0 < t₀ → J y = 0) {x : FourVector} (hx : x 0 < t₀) :
    magneticField (retardedSolution J) x = 0 := by
  funext i
  fin_cases i <;> simp [magneticField, fieldStrength_retardedSolution_eq_zero hJ hx]

end PhysicsMath.Electromagnetism.Radiation
