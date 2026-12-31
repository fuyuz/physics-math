module

public import PhysicsMath.CondensedMatter.ElectronEmission.Thermionic

/-!
# The contact potential of two metals

Two metals in equilibrium have one chemical potential `μ`. Just outside metal `i` an electron at
rest has the energy `μ + W_i`, so between the two surfaces there is the voltage `(W₁ - W₂)/e`. An
electron that goes from one metal to the other has to reach the higher of the two levels, whichever
side it starts from: the two emission currents are equal, and no current flows. With unequal
chemical potentials they are not equal.

## Physical assumptions
- Two metals at one temperature with equal emission constants, each with Fermi's function
  (`Thermionic.lean`).
- Outside metal `i` the potential energy of an electron is `μ_i + W_i`, and it varies monotonically
  in the gap, so that the top of the barrier is the higher of the two: inputs.
- Equilibrium means `μ₁ = μ₂`.

## Main definitions
- `vacuumLevel`, `crossingCurrent`

## Main results
- `vacuumLevel_sub`: the voltage `(W₁ - W₂)/e`
- `crossingCurrent_eq_iff`: **the two currents balance exactly in equilibrium**
- `thermionicCurrent_ne_of_workFunction_ne`: without the contact voltage they would not

## References
- S. Dushman, *Electron Emission from Metals as a Function of Temperature*, Phys. Rev. **21**, 623
  (1923), doi 10.1103/PhysRev.21.623
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ElectronEmission

variable {e m ħ T μ μ₁ μ₂ W₁ W₂ : ℝ}

/-- The energy of an electron at rest just outside a metal with the chemical potential `μ` and the
work function `W`. -/
def vacuumLevel (μ W : ℝ) : ℝ := μ + W

/-- **The voltage between the surfaces** of two metals in equilibrium is `(W₁ - W₂)/e`. -/
theorem vacuumLevel_sub (e μ W₁ W₂ : ℝ) :
    (vacuumLevel μ W₁ - vacuumLevel μ W₂) / e = (W₁ - W₂) / e := by
  unfold vacuumLevel
  ring

/-- The current that leaves a metal with the chemical potential `μ` and reaches a second one: its
electrons have to get over the higher of the two vacuum levels. -/
noncomputable def crossingCurrent (e m ħ T μ top : ℝ) : ℝ := thermionicCurrent e m ħ T (top - μ)

/-- **The two currents are equal if and only if the chemical potentials are.** -/
theorem crossingCurrent_eq_iff (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T) :
    crossingCurrent e m ħ T μ₁ (max (vacuumLevel μ₁ W₁) (vacuumLevel μ₂ W₂))
        = crossingCurrent e m ħ T μ₂ (max (vacuumLevel μ₁ W₁) (vacuumLevel μ₂ W₂))
      ↔ μ₁ = μ₂ := by
  unfold crossingCurrent
  rw [(strictAnti_thermionicCurrent he hm hħ hT).injective.eq_iff, sub_right_inj]

/-- The net flow goes from the higher chemical potential to the lower one. -/
theorem crossingCurrent_lt (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T) (h : μ₂ < μ₁)
    (top : ℝ) : crossingCurrent e m ħ T μ₂ top < crossingCurrent e m ħ T μ₁ top :=
  strictAnti_thermionicCurrent he hm hħ hT (sub_lt_sub_left h top)

/-- **Without a contact voltage there would be a perpetual current**: the emission currents of the
two metals over their own work functions differ. -/
theorem thermionicCurrent_ne_of_workFunction_ne (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ)
    (hT : 0 < T) (h : W₁ ≠ W₂) :
    thermionicCurrent e m ħ T W₁ ≠ thermionicCurrent e m ħ T W₂ :=
  (strictAnti_thermionicCurrent he hm hħ hT).injective.ne h

end PhysicsMath.CondensedMatter.ElectronEmission
