module

public import PhysicsMath.Astrophysics.StructureFormation.Shell
public import PhysicsMath.Relativity.Cosmology.Examples.Flat
public import PhysicsMath.Relativity.Cosmology.Perturbations.FluidWaves

/-!
# Perturbations in a universe of dust, and the effect of Sachs and Wolfe

In a flat universe of dust, `a ∝ η²`, the potential of a wave of any wave number is
`Φ = C + D η⁻⁵`. For `D = 0` the density contrast is `δρ/ρ = -(k²η²/6 + 2) C`: constant while the
wave is much longer than the horizon, and growing like `a` when it is inside, as in Newton's
theory. With the temperature of the light in equilibrium with the dust at the start and the
redshift out of the potential, a long wave is seen with `δT/T = Φ/3` (Sachs and Wolfe).

## Physical assumptions
- Einstein's equation, through the equations of `FluidWaves.lean`.
- The growth equation of Newton's theory (`StructureFormation/Shell.lean`), only for the
  comparison.

## Inputs
As in `FluidWaves.lean`, with matter without pressure. For the effect of Sachs and Wolfe, which is
not derived here: at the start the light has the temperature contrast `δT/T = δρ/(3ρ)` of
equilibrium with the dust, and on its way out of the potential `Φ` it is shifted by `δT/T = Φ`.

## Main definitions
- `sachsWolfeTemperature`

## Main results
- `isFluidBackground_dust`, `isFluidPotential_dust_iff`
- `dust_densityContrast`
- `dust_densityContrast_growth`: the growing part solves Newton's growth equation
- `tendsto_sachsWolfeTemperature`: `δT/T → Φ/3`

## Not covered
The path of the light through the perturbed universe, Doppler and integrated effects, the spectrum
of the background light.

## References
- E. Lifshitz, *On the gravitational stability of the expanding universe*, J. Phys. (USSR) 10, 116
  (1946)
- R. K. Sachs, A. M. Wolfe, *Perturbations of a Cosmological Model and Angular Variations of the
  Microwave Background*, Astrophys. J. 147, 73 (1967)
-/

@[expose] public section

open scoped ContDiff Topology
open Filter Set PhysicsMath.Astrophysics.StructureFormation

namespace PhysicsMath.Relativity.Cosmology

variable {κ k η C : ℝ} {A E W : ℝ → ℝ}

/-- `ℋ = 2/η` for `a = η²`. -/
theorem hubbleRate_dust (hη : 0 < η) : hubbleRate (powerScaleFactor 2) η = 2 / η := by
  have h0 := (powerScaleFactor 2).ne_zero (t := η) hη
  rw [hubbleRate, (powerScaleFactor_deriv 2 hη).1]
  have := hη.ne'
  field_simp

private theorem deriv_hubbleRate_dust (hη : 0 < η) :
    deriv (hubbleRate (powerScaleFactor 2)) η = -(2 / η ^ 2) := by
  have e : hubbleRate (powerScaleFactor 2) =ᶠ[𝓝 η] fun s => 2 * s⁻¹ :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hη) fun s hs => by
      rw [hubbleRate_dust hs, div_eq_mul_inv]
  rw [e.deriv_eq, ((hasDerivAt_inv hη.ne').const_mul 2).deriv]
  ring

private theorem dust_apply (η : ℝ) : (powerScaleFactor 2).toFun η = η ^ 2 :=
  Real.rpow_two η

/-- **Dust**: `a = η²` with `ρ = 12/(κ η⁶)`, `p = 0` solves the background equations. -/
theorem isFluidBackground_dust (hκ : κ ≠ 0) :
    IsFluidBackground (powerScaleFactor 2) κ (fun η => 12 / (κ * η ^ 6)) (fun _ => 0)
      fun _ => 0 := by
  refine ⟨fun η (hη : 0 < η) => ?_, fun η (hη : 0 < η) => ?_, fun η (hη : 0 < η) => ?_,
    fun η _ => ?_⟩
  · exact (differentiableAt_const _).div ((differentiableAt_id.pow 6).const_mul κ)
      (mul_ne_zero hκ (pow_ne_zero 6 hη.ne'))
  · rw [hubbleRate_dust hη, dust_apply]
    have := hη.ne'
    field_simp
    ring
  · rw [hubbleRate_dust hη, deriv_hubbleRate_dust hη, dust_apply]
    have := hη.ne'
    field_simp
    ring
  · exact (hasDerivAt_const η (0 : ℝ)).congr_deriv (zero_mul _).symm

private theorem isFluidPotential_dust_iff_ode :
    IsFluidPotential (powerScaleFactor 2) (fun _ => 0) k A ↔ ∀ η, 0 < η →
      DifferentiableAt ℝ A η ∧ DifferentiableAt ℝ (deriv A) η ∧
        deriv (deriv A) η + 6 / η * deriv A η = 0 := by
  refine forall₂_congr fun η (hη : 0 < η) => and_congr_right' (and_congr_right' ?_)
  have e : deriv (deriv A) η
        + 3 * hubbleRate (powerScaleFactor 2) η * (1 + 0) * deriv A η
        + (0 * k ^ 2 + 2 * deriv (hubbleRate (powerScaleFactor 2)) η
          + (1 + 3 * 0) * hubbleRate (powerScaleFactor 2) η ^ 2) * A η
      = deriv (deriv A) η + 6 / η * deriv A η := by
    rw [hubbleRate_dust hη, deriv_hubbleRate_dust hη]
    ring
  rw [e]

private theorem hasDerivAt_dustMode (C D : ℝ) (hη : 0 < η) :
    HasDerivAt (fun s => C + D * (s ^ 5)⁻¹) (-(5 * D) * (η ^ 6)⁻¹) η := by
  have h0 := hη.ne'
  refine ((((hasDerivAt_pow 5 η).inv (pow_ne_zero 5 h0)).const_mul D).const_add C).congr_deriv ?_
  push_cast
  field_simp

/-- **All potentials in a universe of dust**, for every wave number: `Φ = C + D η⁻⁵`. -/
theorem isFluidPotential_dust_iff :
    IsFluidPotential (powerScaleFactor 2) (fun _ => 0) k A
      ↔ ∃ C D : ℝ, ∀ η, 0 < η → A η = C + D * (η ^ 5)⁻¹ := by
  rw [isFluidPotential_dust_iff_ode]
  constructor
  · intro h
    have h1 : ∀ η ∈ Ioi (0 : ℝ), HasDerivAt (fun s => s ^ 6 * deriv A s) 0 η :=
      fun η (hη : 0 < η) => by
      obtain ⟨-, d2, ode⟩ := h η hη
      refine ((hasDerivAt_pow 6 η).mul d2.hasDerivAt).congr_deriv ?_
      have := hη.ne'
      have e : deriv (deriv A) η = -(6 / η * deriv A η) := by linear_combination ode
      rw [e]
      push_cast
      field_simp
      ring
    obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun η hη => (h1 η hη).differentiableAt.differentiableWithinAt) fun η hη => (h1 η hη).deriv
    have h2 : ∀ η ∈ Ioi (0 : ℝ), HasDerivAt (fun s => A s + c / 5 * (s ^ 5)⁻¹) 0 η :=
      fun η (hη : 0 < η) => by
      have h0 := hη.ne'
      refine ((h η hη).1.hasDerivAt.add
        (((hasDerivAt_pow 5 η).inv (pow_ne_zero 5 h0)).const_mul (c / 5))).congr_deriv ?_
      rw [← hc η hη]
      push_cast
      field_simp
      ring
    obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun η hη => (h2 η hη).differentiableAt.differentiableWithinAt) fun η hη => (h2 η hη).deriv
    exact ⟨C, -(c / 5), fun η hη => by linear_combination hC η hη⟩
  · rintro ⟨C, D, h⟩ η hη
    have e : A =ᶠ[𝓝 η] fun s => C + D * (s ^ 5)⁻¹ :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hη) h
    have e' : deriv A =ᶠ[𝓝 η] fun s => -(5 * D) * (s ^ 6)⁻¹ := by
      filter_upwards [e.eventuallyEq_nhds, Ioi_mem_nhds hη] with s hs hs0
      exact ((hasDerivAt_dustMode C D hs0).congr_of_eventuallyEq hs).deriv
    have h0 := hη.ne'
    have hd : HasDerivAt (deriv A) (30 * D * (η ^ 7)⁻¹) η := by
      refine ((((hasDerivAt_pow 6 η).inv (pow_ne_zero 6 h0)).const_mul
        (-(5 * D))).congr_of_eventuallyEq e').congr_deriv ?_
      push_cast
      field_simp
      ring
    refine ⟨((hasDerivAt_dustMode C D hη).congr_of_eventuallyEq e).differentiableAt,
      hd.differentiableAt, ?_⟩
    rw [hd.deriv, e'.self_of_nhds]
    field_simp
    ring

/-- **The density contrast of the constant potential in dust**:
`δρ/ρ = -(k²η²/6 + 2) C`. -/
theorem dust_densityContrast (hκ : κ ≠ 0)
    (h : IsFluidWaveSolution (powerScaleFactor 2) κ (fun η => 12 / (κ * η ^ 6)) (fun _ => 0)
      (fun _ => 0) k A E W) (hA : ∀ η, 0 < η → A η = C) (hη : 0 < η) :
    E η / (12 / (κ * η ^ 6)) = -((k ^ 2 * η ^ 2 / 6 + 2) * C) := by
  have h1 := h.energy η hη
  have hd : deriv A η = 0 := by
    have e : A =ᶠ[𝓝 η] fun _ => C := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hη) hA
    rw [e.deriv_eq, deriv_const]
  rw [hd, hA η hη, hubbleRate_dust hη, dust_apply] at h1
  have h0 := hη.ne'
  have hE : E η = -(k ^ 2 * C + 12 * C / η ^ 2) * 2 / (κ * η ^ 4) := by
    rw [eq_div_iff (mul_ne_zero hκ (pow_ne_zero 4 h0))]
    field_simp at h1 ⊢
    linear_combination -h1
  rw [hE]
  field_simp
  ring

/-- **As in Newton's theory, the perturbation inside the horizon grows like the scale factor**:
with the time `t = η³/3`, `dt = a dη`, the growing part `δρ/ρ + 2C = -(k²C/6) η²` of the density
contrast solves the growth equation of a dust universe. -/
theorem dust_densityContrast_growth (k C : ℝ) :
    ∃ δ', IsGrowthSolution (fun t => 2 / (3 * t)) (fun t => 2 / (3 * t ^ 2))
      (fun t => -(k ^ 2 * C / 6) * ((3 * t) ^ (1 / 3 : ℝ)) ^ 2) δ' (Ioi 0) := by
  refine isGrowthSolution_dust_iff.2
    ⟨-(k ^ 2 * C / 6) * (3 : ℝ) ^ (2 / 3 : ℝ), 0, fun t ht => ?_⟩
  have e : ((3 * t) ^ (1 / 3 : ℝ)) ^ 2 = (3 : ℝ) ^ (2 / 3 : ℝ) * t ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.mul_rpow (by norm_num) ht.le]
    congr 1
    push_cast
    ring
  rw [e]
  ring

/-- The observed temperature contrast `Φ + δρ/(3ρ)` of the light from a region with the potential
`Φ` and the density contrast `δρ/ρ`: the shift out of the potential and the contrast of
equilibrium with the dust. Both are inputs. -/
noncomputable def sachsWolfeTemperature (potential densityContrast : ℝ) : ℝ :=
  potential + densityContrast / 3

/-- **Sachs and Wolfe**: a wave that is much longer than the horizon is seen with
`δT/T → Φ/3 = C/3`. -/
theorem tendsto_sachsWolfeTemperature (hκ : κ ≠ 0)
    (h : IsFluidWaveSolution (powerScaleFactor 2) κ (fun η => 12 / (κ * η ^ 6)) (fun _ => 0)
      (fun _ => 0) k A E W) (hA : ∀ η, 0 < η → A η = C) :
    Tendsto (fun η => sachsWolfeTemperature (A η) (E η / (12 / (κ * η ^ 6)))) (𝓝[>] 0)
      (𝓝 (C / 3)) := by
  have e : (fun η : ℝ => C / 3 - k ^ 2 * C / 18 * η ^ 2)
      =ᶠ[𝓝[>] 0] fun η => sachsWolfeTemperature (A η) (E η / (12 / (κ * η ^ 6))) :=
    eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => by
      change _ = A η + E η / (12 / (κ * η ^ 6)) / 3
      rw [hA η hη, dust_densityContrast hκ h hA hη]
      ring
  refine Tendsto.congr' e (tendsto_nhdsWithin_of_tendsto_nhds ?_)
  have hc : Continuous fun η : ℝ => C / 3 - k ^ 2 * C / 18 * η ^ 2 := by fun_prop
  simpa using hc.tendsto 0

end PhysicsMath.Relativity.Cosmology
