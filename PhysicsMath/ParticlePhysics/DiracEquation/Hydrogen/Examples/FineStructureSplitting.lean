module

public import PhysicsMath.ParticlePhysics.DiracEquation.Hydrogen.FineStructure

/-!
# The fine structure of hydrogen in numbers

With the fine-structure constant `α = 1/137.036` and the rest energy `510998.95 eV` of the electron
as data, the states `2p_{3/2}` lie `4.53 · 10⁻⁵ eV` above `2s_{1/2}` and `2p_{1/2}`; with Planck's
constant `4.135667696 · 10⁻¹⁵ eV s` this is a frequency of `10.95 GHz`. The motion of the nucleus
and the radiative corrections are not included.

## Main results
- `hydrogen_splitting_two`: the interval of the splitting in `eV`
- `hydrogen_splitting_two_frequency`: the frequency in `Hz`
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

/-- **The splitting of the level `n = 2` of hydrogen** is `4.53 · 10⁻⁵ eV`. -/
theorem hydrogen_splitting_two :
    diracAtomEnergy 510998.95 (1 / 137.036) 2 2 - diracAtomEnergy 510998.95 (1 / 137.036) 2 1
      ∈ Set.Ioo (4.528e-5 : ℝ) 4.529e-5 := by
  obtain ⟨h1, h2⟩ := diracAtomEnergy_two_splitting_bounds (M := 510998.95) (ζ := 1 / 137.036)
    (by norm_num) (by norm_num)
  exact ⟨lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num)⟩

/-- **The frequency of this splitting** is `10.95 GHz`. -/
theorem hydrogen_splitting_two_frequency :
    (diracAtomEnergy 510998.95 (1 / 137.036) 2 2 - diracAtomEnergy 510998.95 (1 / 137.036) 2 1)
      / 4.135667696e-15 ∈ Set.Ioo (10.94e9 : ℝ) 10.96e9 := by
  obtain ⟨h1, h2⟩ := hydrogen_splitting_two
  have h : (0 : ℝ) < 4.135667696e-15 := by norm_num
  rw [Set.mem_Ioo, lt_div_iff₀ h, div_lt_iff₀ h]
  exact ⟨lt_trans (by norm_num) h1, lt_trans h2 (by norm_num)⟩

end PhysicsMath.ParticlePhysics.DiracEquation
