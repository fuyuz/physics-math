module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import PhysicsMath.GaugeTheory.Lattice.AreaLaw
public import PhysicsMath.GaugeTheory.YangMills.GaugeGroups

/-!
# Confinement at strong coupling for `SU(n)` and `U(1)`

The hypotheses of the area law hold for the gauge groups of particle physics in their defining
representations: `SU(n)` with `n ≥ 2`, whose centre acts by the `n`-th roots of unity, and `U(1)`.

## Physical assumptions
Those of `Lattice/Basic.lean`; the gauge group and the representation are inputs.

## Main results
- `SpecialUnitary.exists_string_tension`: a linear potential between static charges in `SU(n)`
  lattice gauge theory
- `U1.exists_string_tension`: the same for `U(1)`

## References
- K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10, 2445 (1974)
-/

@[expose] public section

open Real Matrix PhysicsMath.GaugeTheory.YangMills

namespace PhysicsMath.GaugeTheory.Lattice

namespace SpecialUnitary

variable (n : ℕ)

noncomputable instance : MeasurableSpace (specialUnitary n) := borel _

instance : BorelSpace (specialUnitary n) := ⟨rfl⟩

instance : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))

instance : SecondCountableTopology (unitaryGroup (Fin n) ℂ) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance : SecondCountableTopology (specialUnitary n) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance : CompactSpace (unitaryGroup (Fin n) ℂ) :=
  isCompact_iff_compactSpace.mp Matrix.isCompact_unitary

instance : IsTopologicalGroup (unitaryGroup (Fin n) ℂ) :=
  inferInstanceAs (IsTopologicalGroup (unitary (Matrix (Fin n) (Fin n) ℂ)))

instance : CompactSpace (specialUnitary n) := by
  have h : IsClosed (specialUnitary n : Set (unitaryGroup (Fin n) ℂ)) :=
    isClosed_eq (continuous_subtypeVal.matrix_det) continuous_const
  exact isCompact_iff_compactSpace.mp h.isCompact

/-- The defining representation of `SU(n)`. -/
def rep : specialUnitary n →* unitaryGroup (Fin n) ℂ := (specialUnitary n).subtype

theorem continuous_rep : Continuous (rep n) := continuous_subtypeVal

/-- The element `ω 1` of the centre of `SU(n)`, for `ω^n = 1`. -/
theorem exists_repMatrix_eq_smul {ω : ℂ} (hω : ω ^ n = 1) (hω1 : ω * star ω = 1) :
    ∃ z : specialUnitary n, repMatrix (rep n) z = ω • 1 := by
  have hu : (ω • 1 : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul, hω1, one_smul]
  refine ⟨⟨⟨ω • 1, hu⟩, ?_⟩, rfl⟩
  rw [mem_specialUnitary, det_smul, det_one, mul_one, Fintype.card_fin, hω]

/-- **Static charges are confined in `SU(n)` lattice gauge theory at strong coupling**: for
`n ≥ 2` and every `σ` the rectangular Wilson loops obey `|⟨W⟩| ≤ exp (-σ R T)` for small `β`,
uniformly in the size of the box. -/
theorem exists_string_tension (hn : 1 < n) (d : ℕ) (σ : ℝ) :
    ∃ β₀ > 0, ∀ β, 0 ≤ β → β < β₀ → ∀ (L : ℕ) (a : Box.Site d L) (μ ν : Fin d) (hμν : μ ≠ ν)
      (R T : ℕ) (hR : (a μ : ℕ) + R ≤ L) (hT : (a ν : ℕ) + T ≤ L), 0 < R → 0 < T →
      ‖expectation (rep n) (Box.boxLattice d L) β
        (wilsonLoop (rep n) (Box.rectangle a hμν hR hT))‖ ≤ exp (-(σ * (R * T))) := by
  have : NeZero n := ⟨by omega⟩
  have hω := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  set ω := Complex.exp (2 * π * Complex.I / n)
  have hstar : ω * star ω = 1 := by
    have h : ‖ω‖ = 1 := hω.norm'_eq_one (NeZero.ne n)
    rw [Complex.star_def, Complex.mul_conj']
    simp [h]
  obtain ⟨z, hz⟩ := exists_repMatrix_eq_smul n hω.pow_eq_one hstar
  exact Box.exists_string_tension (continuous_rep n) hω hn hz d σ

end SpecialUnitary

namespace U1

/-- The representation of `U(1)` by multiplication with the phase. -/
def rep : Circle →* unitaryGroup (Fin 1) ℂ where
  toFun z := ⟨(z : ℂ) • 1, by
    rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
      Complex.mul_conj', Circle.norm_coe]
    simp⟩
  map_one' := Subtype.ext (by simp)
  map_mul' z w := by
    refine Subtype.ext ?_
    change ((z * w : Circle) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      = ((z : ℂ) • 1) * ((w : ℂ) • 1)
    rw [smul_mul_smul_comm, one_mul, Circle.coe_mul]

theorem continuous_rep : Continuous rep :=
  Continuous.subtype_mk (continuous_subtypeVal.smul continuous_const) _

/-- **Static charges are confined in `U(1)` lattice gauge theory at strong coupling.** -/
theorem exists_string_tension (d : ℕ) (σ : ℝ) :
    ∃ β₀ > 0, ∀ β, 0 ≤ β → β < β₀ → ∀ (L : ℕ) (a : Box.Site d L) (μ ν : Fin d) (hμν : μ ≠ ν)
      (R T : ℕ) (hR : (a μ : ℕ) + R ≤ L) (hT : (a ν : ℕ) + T ≤ L), 0 < R → 0 < T →
      ‖expectation rep (Box.boxLattice d L) β
        (wilsonLoop rep (Box.rectangle a hμν hR hT))‖ ≤ exp (-(σ * (R * T))) := by
  have hω : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 two_ne_zero.symm
  have hz : repMatrix rep (Circle.exp π) = (-1 : ℂ) • 1 := by
    change ((Circle.exp π : Circle) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = _
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  exact Box.exists_string_tension continuous_rep hω one_lt_two hz d σ

end U1

end PhysicsMath.GaugeTheory.Lattice
