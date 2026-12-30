module

public import PhysicsMath.StatisticalMechanics.QuantumTransport.Thermoelectric.Seebeck

/-!
# Mott's formula for the thermopower

At low temperature the Seebeck coefficient of a conductor is given by the logarithmic derivative of
its transmission at the Fermi energy:

`S/T → (π²/3) 𝒯'(μ)/𝒯(μ)`.

The limit follows from the moments of `-f'`: `L 0 → 𝒯(μ)/(2π)` and
`L 1 = (π²/3) T² 𝒯'(μ)/(2π) + o(T²)`. No smoothness away from `μ` is needed.

## Physical assumptions
Those of `Conductor`; a transmission that is differentiable at the Fermi energy `μ` and positive
there.

Not covered: the corrections of higher order in `T`, a transmission that jumps at `μ`.

## Main results
- `tendsto_seebeckCoefficient_div`: Mott's formula

## References
- M. Cutler, N. F. Mott, *Observation of Anderson Localization in an Electron Gas*, Phys. Rev.
  **181**, 1336 (1969)
- U. Sivan, Y. Imry, *Multichannel Landauer formula for thermoelectric transport with application
  to thermopower near the mobility edge*, Phys. Rev. B **33**, 551 (1986)
-/

@[expose] public section

open MeasureTheory Filter Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

/-- **Mott's formula**: `S/T → (π²/3) 𝒯'(μ)/𝒯(μ)` for `T → 0`. -/
theorem tendsto_seebeckCoefficient_div {𝒯 : ℝ → ℝ} (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E)
    (h1 : ∀ E, 𝒯 E ≤ 1) {μ 𝒯' : ℝ} (hd : HasDerivAt 𝒯 𝒯' μ) (hpos : 0 < 𝒯 μ) :
    Tendsto (fun T => seebeckCoefficient 𝒯 μ T / T) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 3 * (𝒯' / 𝒯 μ))) := by
  have hb : ∀ x, |𝒯 x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (h0 x)]
    exact h1 x
  have num : Tendsto (fun T => thermalMoment 𝒯 1 μ T / T) (𝓝[>] 0) (𝓝 (π ^ 2 / 3 * 𝒯')) :=
    tendsto_thermalMoment_one_div_of_bounded hm hb hd
  have den : Tendsto (fun T => thermalMoment 𝒯 0 μ T) (𝓝[>] 0) (𝓝 (𝒯 μ)) := by
    have h := tendsto_thermalMoment (l := 𝓝[>] (0 : ℝ)) (μ := fun _ => μ) (T := id) hm
      ⟨1, 0, fun x => by simpa using hb x⟩ tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hd.continuousAt 0
    simpa [integral_fermiWeight] using h
  have h := num.div den hpos.ne'
  rw [mul_div_assoc] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  have hT' := hT.ne'
  have hπ := pi_ne_zero
  rw [Pi.div_apply, seebeckCoefficient, transportCoefficient_eq_thermalMoment 𝒯 μ hT,
    transportCoefficient_eq_thermalMoment 𝒯 μ hT, pow_zero, one_mul, pow_one]
  field_simp

end PhysicsMath.StatisticalMechanics.QuantumTransport
