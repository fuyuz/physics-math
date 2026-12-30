module

public import PhysicsMath.CondensedMatter.Semiconductors.EffectiveMass

/-!
# A donor in gallium arsenide

GaAs has `m* = 0.067 m` and `ϵ_r = 12.9` (measured, inputs). With the energy `-13.606 eV` and the
radius `0.05292 nm` of hydrogen (inputs), a donor is bound by `5.5 meV` and its radius is `10.2 nm`,
about eighteen times the lattice constant `0.565 nm`, which justifies the effective-mass equation.
Energies are in `eV` and lengths in `nm`.

## Physical assumptions
- Those of `EffectiveMass.lean`; the measured numbers above.

## Main results
- `galliumArsenide_donor`: the donor level lies between `-5.6` and `-5.4 meV`
- `galliumArsenide_radius`: the radius lies between `10.1` and `10.3 nm`
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open PhysicsMath.QuantumMechanics.Hydrogen PhysicsMath.QuantumMechanics.Unbounded

variable (o : HydrogenAtom) (hm : 0 < 0.067 * o.mass)

/-- **The donor of GaAs** is bound by an energy between `5.4` and `5.6 meV`: the eigenvalue of
its ground state. -/
theorem galliumArsenide_donor (hκ : 0 < o.coupling)
    (h : o.groundStateEnergy ∈ Set.Ioo (-13.607) (-13.605)) :
    ∃ E ∈ Set.Ioo (-5.6e-3 : ℝ) (-5.4e-3),
      IsEigenvalue (dielectricAtom o (0.067 * o.mass) hm 12.9).hamiltonian.1 E := by
  have level := isEigenvalue_dielectricAtom o hm 12.9 hκ (by norm_num) one_pos
  rw [Nat.cast_one, one_pow, div_one, mul_div_cancel_right₀ _ o.mass_pos.ne'] at level
  refine ⟨_, ?_, level⟩
  obtain ⟨h1, h2⟩ := h
  constructor <;> norm_num <;> linarith

/-- The radius of the donor of GaAs lies between `10.1` and `10.3 nm`. -/
theorem galliumArsenide_radius (h : o.bohrRadius ∈ Set.Ioo 0.05291 0.05293) :
    (dielectricAtom o (0.067 * o.mass) hm 12.9).bohrRadius ∈ Set.Ioo (10.1 : ℝ) 10.3 := by
  rw [bohrRadius_dielectricAtom, mul_div_cancel_right₀ _ o.mass_pos.ne']
  obtain ⟨h1, h2⟩ := h
  constructor <;> norm_num <;> linarith

end PhysicsMath.CondensedMatter.Semiconductors
