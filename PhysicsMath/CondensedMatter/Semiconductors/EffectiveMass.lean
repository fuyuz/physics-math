module

public import PhysicsMath.QuantumMechanics.Hydrogen.GroundState
public import PhysicsMath.QuantumMechanics.Hydrogen.ExcitedStates

/-!
# Donors and excitons as atoms of hydrogen

An electron bound to a donor moves far compared with the distance of the atoms. It then behaves
like a particle with the **effective mass** `m*` of its band in the Coulomb potential of the donor
charge, screened by the dielectric constant `ϵ_r` of the crystal: an atom of hydrogen with the
mass `m*` and the coupling `κ/ϵ_r`. Its binding energies are `(m*/m)/ϵ_r²` times, and its radius
`ϵ_r/(m*/m)` times those of hydrogen. An electron and a hole that bind each other, an **exciton**,
are such an atom with the reduced mass `m_e m_h/(m_e + m_h)`.

## Physical assumptions
- The Schrödinger equation (`Unbounded/Postulates.lean`).
- The effective-mass equation: an input that describes the model (Wannier; Kohn and Luttinger);
  it is not derived from the Schrödinger equation of a crystal here. For the exciton also the
  separation of the relative motion, with the reduced mass.

## Main results
- `groundStateEnergy_dielectricAtom`, `bohrRadius_dielectricAtom`
- `isEigenvalue_dielectricAtom`: the energies of the screened atom are eigenvalues

## Not covered
The central-cell correction, several valleys and anisotropic masses (which matter for silicon),
the fine structure.

## References
- G. H. Wannier, *The Structure of Electronic Excitation Levels in Insulating Crystals*,
  Phys. Rev. **52**, 191 (1937)
- W. Kohn, J. M. Luttinger, *Theory of Donor States in Silicon*, Phys. Rev. **98**, 915 (1955)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open PhysicsMath.QuantumMechanics.Hydrogen PhysicsMath.QuantumMechanics.Unbounded

/-- The atom `o` in a crystal: its particle has the effective mass `m*`, and the attraction is
screened by the dielectric constant `ϵ_r`. -/
noncomputable def dielectricAtom (o : HydrogenAtom) (mStar : ℝ) (hm : 0 < mStar) (ϵr : ℝ) :
    HydrogenAtom where
  hbar := o.hbar
  mass := mStar
  coupling := o.coupling / ϵr
  hbar_pos := o.hbar_pos
  mass_pos := hm

/-- The reduced mass `m_e m_h/(m_e + m_h)` of an exciton. -/
noncomputable def excitonMass (me mh : ℝ) : ℝ := me * mh / (me + mh)

theorem excitonMass_pos {me mh : ℝ} (he : 0 < me) (hh : 0 < mh) : 0 < excitonMass me mh := by
  unfold excitonMass
  positivity

variable (o : HydrogenAtom) {mStar : ℝ} (hm : 0 < mStar) (ϵr : ℝ)

/-- **The binding energy of a donor**: `(m*/m)/ϵ_r²` times that of hydrogen. -/
theorem groundStateEnergy_dielectricAtom :
    (dielectricAtom o mStar hm ϵr).groundStateEnergy
      = mStar / o.mass / ϵr ^ 2 * o.groundStateEnergy := by
  have h1 := o.mass_pos.ne'
  have h2 := o.hbar_pos.ne'
  simp only [HydrogenAtom.groundStateEnergy, dielectricAtom]
  field_simp

/-- **The radius of a donor**: `ϵ_r/(m*/m)` times that of hydrogen. -/
theorem bohrRadius_dielectricAtom :
    (dielectricAtom o mStar hm ϵr).bohrRadius = ϵr / (mStar / o.mass) * o.bohrRadius := by
  have h1 := o.mass_pos.ne'
  simp only [HydrogenAtom.bohrRadius, dielectricAtom]
  field_simp

/-- **The levels of a donor**, `(m*/m)/ϵ_r²` times `E₁/n²`, are eigenvalues of its Hamiltonian. -/
theorem isEigenvalue_dielectricAtom (hκ : 0 < o.coupling) (hϵ : 0 < ϵr) {n : ℕ} (hn : 0 < n) :
    IsEigenvalue (dielectricAtom o mStar hm ϵr).hamiltonian.1
      (mStar / o.mass / ϵr ^ 2 * o.groundStateEnergy / n ^ 2 : ℝ) := by
  have h := (dielectricAtom o mStar hm ϵr).isEigenvalue_energyLevel
    (div_pos hκ hϵ) hn
  rwa [HydrogenAtom.energyLevel, groundStateEnergy_dielectricAtom] at h

end PhysicsMath.CondensedMatter.Semiconductors
