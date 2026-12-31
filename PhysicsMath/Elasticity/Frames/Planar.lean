module

public import PhysicsMath.Elasticity.Frames.Rigidity

/-!
# Frames in the plane: Laman's condition

In the plane a frame with two joints at different points has a three-dimensional space of rigid
motions. In a frame without state of self-stress, at most `2 k - 3` bars join any `k ≥ 2` joints
(the necessary direction of Laman's theorem).

## Physical assumptions
Those of `Frames/Basic.lean`; the space is two-dimensional.

## Main definitions
- `Frame.restrict`: the frame of the joints of a set and the bars between them

## Main results
- `Frame.finrank_range_rigidMotion_of_ne`: three rigid motions
- `Frame.card_bars_between_add_three_le`: **Laman's condition**

## Not covered
The sufficient direction of Laman's theorem: a generic frame whose bars satisfy the condition and
number `2 N - 3` is rigid.

## References
- G. Laman, *On graphs and rigidity of plane skeletal structures*, J. Eng. Math. **4**, 331 (1970)
-/

@[expose] public section

open Module PhysicsMath.Mathematics

namespace PhysicsMath.Elasticity.Frames.Frame

variable {E ι β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (F : Frame E ι β)

/-- In the plane, two joints at different points determine a rigid motion. -/
theorem rigidMotion_injective_of_ne (h2 : finrank ℝ E = 2) {i j : ι} (h : F.pos i ≠ F.pos j) :
    Function.Injective F.rigidMotion := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, Ω⟩ hm
  have h0 : ∀ i, a + Ω.1 (F.pos i) = 0 := fun i => congrFun hm i
  have hΩ : Ω.1 = 0 := by
    refine eq_zero_of_mem_skewMaps_of_apply_eq_zero h2 Ω.2 (sub_ne_zero.2 h) ?_
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel ((h0 i).trans (h0 j).symm)
  have ha := h0 i
  rw [hΩ, LinearMap.zero_apply, add_zero] at ha
  exact Prod.ext ha (Subtype.ext hΩ)

/-- **In the plane there are three independent rigid motions** if two joints are at different
points. -/
theorem finrank_range_rigidMotion_of_ne (h2 : finrank ℝ E = 2) {i j : ι}
    (h : F.pos i ≠ F.pos j) : finrank ℝ (LinearMap.range F.rigidMotion) = 3 := by
  rw [LinearMap.finrank_range_of_inj (F.rigidMotion_injective_of_ne h2 h), finrank_prod,
    finrank_skewMaps, h2]
  rfl

/-- A frame in the plane with two joints at different points is rigid if it has at most three
independent zero modes. -/
theorem isRigid_of_finrank_ker_le [Finite ι] (h2 : finrank ℝ E = 2) {i j : ι}
    (h : F.pos i ≠ F.pos j) (h3 : finrank ℝ (LinearMap.ker F.compat) ≤ 3) : F.IsRigid :=
  (Submodule.eq_of_le_of_finrank_le F.range_rigidMotion_le_ker
    (h3.trans (F.finrank_range_rigidMotion_of_ne h2 h).ge)).ge

/-- The frame of the joints in `S` and of the bars with both ends in `S`. -/
def restrict (S : Finset ι) : Frame E S {b // F.src b ∈ S ∧ F.tgt b ∈ S} where
  pos i := F.pos i
  src b := ⟨F.src b.1, b.2.1⟩
  tgt b := ⟨F.tgt b.1, b.2.2⟩
  ne b := F.ne b.1

omit [FiniteDimensional ℝ E] in
/-- Without self-stress in the whole frame, there is none in a part of it. -/
theorem surjective_compat_restrict (S : Finset ι) (h : Function.Surjective F.compat) :
    Function.Surjective (F.restrict S).compat := by
  classical
  intro g
  obtain ⟨u, hu⟩ := h fun b => if hb : F.src b ∈ S ∧ F.tgt b ∈ S then g ⟨b, hb⟩ else 0
  refine ⟨fun i => u i, funext fun b => ?_⟩
  have := congrFun hu b.1
  rw [dite_eq_left b.2] at this
  exact this

/-- **Laman's condition**: in a frame in the plane without state of self-stress at most
`2 k - 3` bars join any `k ≥ 2` joints. -/
theorem card_bars_between_add_three_le [Fintype ι] [Fintype β] [DecidableEq ι]
    (h2 : finrank ℝ E = 2) (h : LinearMap.ker F.forces = ⊥) (S : Finset ι) (hS : 2 ≤ S.card) :
    Nat.card {b // F.src b ∈ S ∧ F.tgt b ∈ S} + 3 ≤ 2 * S.card := by
  classical
  rw [Nat.card_eq_fintype_card]
  rcases isEmpty_or_nonempty {b // F.src b ∈ S ∧ F.tgt b ∈ S} with he | ⟨⟨b⟩⟩
  · rw [Fintype.card_eq_zero]
    omega
  have h1 := (F.restrict S).maxwell_calladine
  have h0 := (F.restrict S).ker_forces_eq_bot_iff_surjective.2
    (F.surjective_compat_restrict S (F.ker_forces_eq_bot_iff_surjective.1 h))
  have h3 := Submodule.finrank_mono (F.restrict S).range_rigidMotion_le_ker
  rw [(F.restrict S).finrank_range_rigidMotion_of_ne h2 (i := ⟨_, b.2.1⟩) (j := ⟨_, b.2.2⟩)
    (F.ne b.1)] at h3
  rw [h0, finrank_bot, h2, Fintype.card_coe] at h1
  omega

end PhysicsMath.Elasticity.Frames.Frame
