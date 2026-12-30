module

public import PhysicsMath.Mathematics.PiShear
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import PhysicsMath.StatisticalMechanics.HardSpheres.MatchedFlow

/-!
# The phase space of hard spheres

The states in which no spheres overlap form a measurable set, and the states in which two spheres
touch have volume zero in it.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `phaseSpace ε N`: the states in which no spheres overlap; `separated ε N`: none touch

## Main results
- `volume_phaseSpace_diff_separated`

## References
- R. K. Alexander, *Time evolution for infinitely many hard spheres*, Commun. Math. Phys. **49**
  (1976) 217
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N n : ℕ} {ε R δ T : ℝ} {z : State N} {i j k : Fin N}

/-! ## The phase space -/

/-- The states in which no two spheres overlap. -/
def phaseSpace (ε : ℝ) (N : ℕ) : Set (State N) :=
  {z | ∀ i j, i ≠ j → ε ^ 2 ≤ radiusSq ((z i).1 - (z j).1)}

/-- The states in which no two spheres overlap or touch. -/
def separated (ε : ℝ) (N : ℕ) : Set (State N) :=
  {z | ∀ i j, i ≠ j → ε ^ 2 < radiusSq ((z i).1 - (z j).1)}

theorem separated_subset_phaseSpace : separated ε N ⊆ phaseSpace ε N :=
  fun _ hz i j h => (hz i j h).le

theorem measurable_radiusSq_sub (i j : Fin N) :
    Measurable fun z : State N => radiusSq ((z i).1 - (z j).1) :=
  continuous_radiusSq.measurable.comp
    ((measurable_fst.comp (measurable_pi_apply i)).sub
      (measurable_fst.comp (measurable_pi_apply j)))

private theorem measurableSet_forall_pairs {P : Fin N → Fin N → State N → Prop}
    (h : ∀ i j, MeasurableSet {z | P i j z}) :
    MeasurableSet {z : State N | ∀ i j, i ≠ j → P i j z} := by
  have : {z : State N | ∀ i j, i ≠ j → P i j z} = ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {z | P i j z} := by
    ext z
    simp
  rw [this]
  exact .iInter fun i => .iInter fun j => .iInter fun _ => h i j

theorem measurableSet_phaseSpace (ε : ℝ) (N : ℕ) : MeasurableSet (phaseSpace ε N) :=
  measurableSet_forall_pairs fun i j =>
    measurableSet_le measurable_const (measurable_radiusSq_sub i j)

theorem measurableSet_separated (ε : ℝ) (N : ℕ) : MeasurableSet (separated ε N) :=
  measurableSet_forall_pairs fun i j =>
    measurableSet_lt measurable_const (measurable_radiusSq_sub i j)

private theorem volume_sphere_particle (hε : 0 < ε) (c : Space3) :
    volume {a : Particle | radiusSq (a.1 - c) = ε ^ 2} = 0 := by
  have h : {a : Particle | radiusSq (a.1 - c) = ε ^ 2}
      = ((fun y : Space3 => -c + y) ⁻¹' {r | r ⬝ᵥ r = ε ^ 2}) ×ˢ univ := by
    ext a
    simp [radiusSq_eq_dotProduct_self, neg_add_eq_sub]
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, measure_preimage_add,
    volume_dotProduct_self_eq hε, zero_mul]

/-- **Touching states have no volume.** -/
theorem volume_phaseSpace_diff_separated (hε : 0 < ε) :
    volume (phaseSpace ε N \ separated ε N) = 0 := by
  have h : phaseSpace ε N \ separated ε N ⊆ ⋃ i, ⋃ j, ⋃ _ : i ≠ j,
      {z : State N | radiusSq ((z i).1 - (z j).1) = ε ^ 2} := by
    rintro z ⟨h1, h2⟩
    simp only [separated, mem_ofPred_eq, not_forall, not_lt] at h2
    obtain ⟨i, j, hij, h3⟩ := h2
    simp only [mem_iUnion]
    exact ⟨i, j, hij, le_antisymm h3 (h1 i j hij)⟩
  refine measure_mono_null h (measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => ?_)
  set E : Set (State N) := {z | radiusSq ((z i).1 - (z j).1) = ε ^ 2} with hE
  have hEm : MeasurableSet E := measurableSet_eq_fun (measurable_radiusSq_sub i j)
    measurable_const
  have hm : Measurable (E.indicator (1 : State N → ℝ≥0∞)) := measurable_one.indicator hEm
  rw [← lintegral_indicator_one hEm, ← lintegral_zero (μ := (volume : Measure (State N))),
    volume_pi]
  refine lintegral_eq_of_lmarginal_eq {i} hm measurable_const (funext fun z => ?_)
  rw [lmarginal_singleton, lmarginal_singleton]
  dsimp only
  rw [lintegral_zero]
  have h0 : ∀ᵐ a : Particle, a ∉ {a : Particle | radiusSq (a.1 - (z j).1) = ε ^ 2} :=
    measure_eq_zero_iff_ae_notMem.1 (volume_sphere_particle hε _)
  refine (lintegral_congr_ae (h0.mono fun a ha => ?_)).trans lintegral_zero
  refine indicator_of_notMem (fun h => ha ?_) _
  have h' : radiusSq ((Function.update z i a i).1 - (Function.update z i a j).1) = ε ^ 2 := h
  rwa [Function.update_self, Function.update_of_ne hij.symm] at h'

end PhysicsMath.StatisticalMechanics.HardSpheres
