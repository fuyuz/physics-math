module

public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Data.ZMod.Basic

/-!
# Sums over the points of a periodic lattice

The points `k/N`, `k ∈ (ZMod N)^d`, fill the unit cube `[0,1)^d`. As `N → ∞` the average of a
continuous function over these points tends to its integral over the cube, and the fraction of the
points at which it is at most `E` tends to the volume of the sublevel set, if the level set
`{f = E}` has volume zero.

## Main results
- `tendsto_latticeAverage`
- `tendsto_latticeCount`
- `measurePreserving_centeredRep`: shifting `[1/2,1)` by `-1` maps `[0,1)` onto `[-1/2,1/2)`
-/

@[expose] public section

open MeasureTheory Set Filter Module Submodule
open scoped Topology Pointwise

namespace PhysicsMath.Mathematics

variable {d N : ℕ}

/-- The point `k/N` of the unit cube that belongs to the site `k` of the periodic lattice. -/
noncomputable def latticePoint (k : Fin d → ZMod N) : Fin d → ℝ := fun i => (k i).val / N

/-- The half open unit cube `[0,1)^d`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := univ.pi fun _ => Ico 0 1

theorem latticePoint_mem_unitCube [NeZero N] (k : Fin d → ZMod N) :
    latticePoint k ∈ unitCube d := by
  intro i _
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_lt_one hN).2 ?_⟩
  exact_mod_cast ZMod.val_lt (k i)

theorem latticePoint_injective [NeZero N] :
    Function.Injective (latticePoint : (Fin d → ZMod N) → Fin d → ℝ) := by
  intro k l h
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  funext i
  have h' := congrFun h i
  simp only [latticePoint] at h'
  rw [div_left_inj₀ hN, Nat.cast_inj] at h'
  exact ZMod.val_injective N h'

theorem measurableSet_unitCube : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem isBounded_unitCube : Bornology.IsBounded (unitCube d) :=
  Bornology.IsBounded.pi fun _ => Metric.isBounded_Ico 0 1

theorem volume_frontier_unitCube : volume (frontier (unitCube d)) = 0 :=
  (convex_pi fun _ _ => convex_Ico 0 1).addHaar_frontier volume

theorem volume_unitCube : volume (unitCube d) = 1 := by
  simp [unitCube, volume_pi_pi]

/-- The lattice points of the cube with spacing `1/N` are the points `k/N`. -/
theorem unitCube_inter_smul_span [NeZero N] :
    unitCube d ∩ (N : ℝ)⁻¹ • (span ℤ (range (Pi.basisFun ℝ (Fin d))) : Set (Fin d → ℝ))
      = range (latticePoint : (Fin d → ZMod N) → Fin d → ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have key : ∀ x : Fin d → ℝ,
      x ∈ (N : ℝ)⁻¹ • (span ℤ (range (Pi.basisFun ℝ (Fin d))) : Set (Fin d → ℝ))
        ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = N * x i := by
    intro x
    rw [mem_inv_smul_set_iff₀ hN.ne', SetLike.mem_coe,
      (Pi.basisFun ℝ (Fin d)).mem_span_iff_repr_mem ℤ]
    simp [Set.mem_range]
  ext x
  rw [mem_inter_iff, key]
  constructor
  · rintro ⟨hx, hz⟩
    choose z hz using hz
    have h0 : ∀ i, 0 ≤ z i := fun i => by
      have : (0 : ℝ) ≤ z i := hz i ▸ mul_nonneg hN.le (hx i (mem_univ i)).1
      exact_mod_cast this
    have h1 : ∀ i, (z i).toNat < N := fun i => by
      have : (z i : ℝ) < N := by
        rw [hz i]
        simpa using mul_lt_mul_of_pos_left (hx i (mem_univ i)).2 hN
      have : z i < (N : ℤ) := by exact_mod_cast this
      have := h0 i
      omega
    refine ⟨fun i => ((z i).toNat : ZMod N), funext fun i => ?_⟩
    have h2 : (((z i).toNat : ℕ) : ℝ) = z i := by
      exact_mod_cast Int.toNat_of_nonneg (h0 i)
    rw [latticePoint, ZMod.val_cast_of_lt (h1 i), h2, hz i, mul_div_cancel_left₀ _ hN.ne']
  · rintro ⟨k, rfl⟩
    refine ⟨latticePoint_mem_unitCube k, fun i => ⟨(k i).val, ?_⟩⟩
    rw [latticePoint, mul_div_cancel₀ _ hN.ne', Int.cast_natCast]

/-- **Riemann sums over the periodic lattice**: the average of a continuous function over the
points `k/N` tends to its integral over the unit cube. -/
theorem tendsto_latticeAverage {F : (Fin d → ℝ) → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ => (∑ k : Fin d → ZMod (n + 1), F (latticePoint k)) / ((n : ℝ) + 1) ^ d)
      atTop (𝓝 (∫ x in unitCube d, F x)) := by
  have h := (tendsto_tsum_div_pow_atTop_integral (unitCube d) F hF isBounded_unitCube
    measurableSet_unitCube volume_frontier_unitCube).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  rw [Function.comp_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  congr 1
  have e := unitCube_inter_smul_span (d := d) (N := n + 1)
  rw [Nat.cast_add, Nat.cast_one] at e
  rw [tsum_congr_set_coe F e, tsum_range F latticePoint_injective, tsum_fintype]

/-- **Counting lattice points**: the fraction of the points `k/N` at which the continuous function
`f` is at most `E` tends to the volume of `{x ∈ [0,1)^d | f x ≤ E}`, if the level set has volume
zero. -/
theorem tendsto_latticeCount {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) {E : ℝ}
    (h0 : volume {x ∈ unitCube d | f x = E} = 0) :
    Tendsto (fun n : ℕ =>
        (Nat.card {k : Fin d → ZMod (n + 1) // f (latticePoint k) ≤ E} : ℝ) / ((n : ℝ) + 1) ^ d)
      atTop (𝓝 (volume.real {x ∈ unitCube d | f x ≤ E})) := by
  set s : Set (Fin d → ℝ) := {x ∈ unitCube d | f x ≤ E} with hs
  have hb : Bornology.IsBounded s := isBounded_unitCube.subset (sep_subset _ _)
  have hm : MeasurableSet s :=
    measurableSet_unitCube.inter (isClosed_le hf continuous_const).measurableSet
  have hfr : volume (frontier s) = 0 := by
    have hsub : frontier s ⊆ frontier (unitCube d) ∪ {x ∈ unitCube d | f x = E} := by
      have h1 := frontier_inter_subset (unitCube d) {x : Fin d → ℝ | f x ≤ E}
      intro x hx
      rcases h1 hx with h | h
      · exact Or.inl h.1
      · by_cases hi : x ∈ interior (unitCube d)
        · exact Or.inr ⟨interior_subset hi, frontier_le_subset_eq hf continuous_const h.2⟩
        · exact Or.inl ⟨h.1, hi⟩
    exact measure_mono_null hsub (measure_union_null volume_frontier_unitCube h0)
  have h := (tendsto_card_div_pow_atTop_volume s hb hm hfr).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  rw [Function.comp_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  congr 2
  have e := unitCube_inter_smul_span (d := d) (N := n + 1)
  rw [Nat.cast_add, Nat.cast_one] at e
  have e' : s ∩ ((n : ℝ) + 1)⁻¹ • (span ℤ (range (Pi.basisFun ℝ (Fin d))) : Set (Fin d → ℝ))
      = latticePoint '' {k : Fin d → ZMod (n + 1) | f (latticePoint k) ≤ E} := by
    have : s = unitCube d ∩ {x | f x ≤ E} := rfl
    rw [this, inter_right_comm, e]
    exact (image_preimage_eq_range_inter.trans rfl).symm
  rw [e', Nat.card_image_of_injective latticePoint_injective]
  rfl

/-- The representative in `[-1/2, 1/2)` of a number in `[0,1)` modulo one. -/
noncomputable def centeredRep (t : ℝ) : ℝ := if t < 1 / 2 then t else t - 1

theorem measurable_centeredRep : Measurable centeredRep :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.sub_const 1)

/-- Shifting `[1/2,1)` by `-1` maps the measure of `[0,1)` to that of `[-1/2,1/2)`. -/
theorem measurePreserving_centeredRep :
    MeasurePreserving centeredRep (volume.restrict (Ico 0 1))
      (volume.restrict (Ico (-(1 / 2)) (1 / 2))) := by
  refine ⟨measurable_centeredRep, ?_⟩
  have h1 : volume.restrict (Ico (0 : ℝ) 1)
      = volume.restrict (Ico 0 (1 / 2)) + volume.restrict (Ico (1 / 2) 1) := by
    rw [← Measure.restrict_union (Ico_disjoint_Ico_same) measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
  have h2 : (volume.restrict (Ico (0 : ℝ) (1 / 2))).map centeredRep
      = volume.restrict (Ico 0 (1 / 2)) := by
    have : centeredRep =ᵐ[volume.restrict (Ico (0 : ℝ) (1 / 2))] id :=
      (ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall fun t ht => ite_eq_left ht.2)
    rw [Measure.map_congr this, Measure.map_id]
  have h3 : (volume.restrict (Ico (1 / 2 : ℝ) 1)).map centeredRep
      = volume.restrict (Ico (-(1 / 2)) 0) := by
    have : centeredRep =ᵐ[volume.restrict (Ico (1 / 2 : ℝ) 1)] fun t => t - 1 :=
      (ae_restrict_iff' measurableSet_Ico).2
        (Eventually.of_forall fun t ht => ite_eq_right (not_lt.2 ht.1))
    rw [Measure.map_congr this]
    have h := (measurePreserving_sub_right (volume : Measure ℝ) 1).restrict_preimage
      (measurableSet_Ico (a := -(1 / 2 : ℝ)) (b := 0))
    have hp : (fun t : ℝ => t - 1) ⁻¹' Ico (-(1 / 2)) 0 = Ico (1 / 2) 1 := by
      rw [preimage_sub_const_Ico]
      norm_num
    rw [hp] at h
    exact h.map_eq
  rw [h1, Measure.map_add _ _ measurable_centeredRep, h2, h3, add_comm,
    ← Measure.restrict_union (Ico_disjoint_Ico_same) measurableSet_Ico,
    Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]

/-- An integral over `[0,1)^d` of a function of the centred representatives is an integral over
`[-1/2,1/2)^d`. -/
theorem integral_unitCube_centeredRep (g : (Fin d → ℝ) → ℝ)
    (hg : AEStronglyMeasurable g
      (volume.restrict (univ.pi fun _ : Fin d => Ico (-(1 / 2) : ℝ) (1 / 2)))) :
    ∫ x in unitCube d, g (fun i => centeredRep (x i))
      = ∫ x in univ.pi fun _ : Fin d => Ico (-(1 / 2) : ℝ) (1 / 2), g x := by
  have h := measurePreserving_pi (ι := Fin d) _ _ fun _ => measurePreserving_centeredRep
  rw [← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi, ← volume_pi] at h
  rw [show (∫ x in univ.pi fun _ : Fin d => Ico (-(1 / 2) : ℝ) (1 / 2), g x)
    = ∫ x, g x ∂(volume.restrict (unitCube d)).map (fun x i => centeredRep (x i)) from by
      unfold unitCube; rw [h.map_eq]]
  unfold unitCube
  exact (integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hg)).symm

end PhysicsMath.Mathematics
