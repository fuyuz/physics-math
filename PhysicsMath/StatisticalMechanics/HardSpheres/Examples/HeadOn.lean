module

public import PhysicsMath.StatisticalMechanics.HardSpheres.TwoSpheres

/-!
# A head-on collision of two hard spheres

A sphere of diameter `1` moves with unit velocity towards a second one at rest. They touch at the
time `1`; the first one stops and the second one moves on with the velocity of the first. This is
an example of a motion that satisfies the postulates, with a collision.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main results
- `isHardSphereMotion_headOn`
-/

@[expose] public section

open Set PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.HardSpheres

/-- The first sphere starts at `(-2, 0, 0)` with the velocity `(1, 0, 0)`, the second one is at
rest at the origin. -/
def headOnState : State 2 := ![(![-2, 0, 0], ![1, 0, 0]), (0, 0)]

theorem admissible_headOn : Admissible 1 (headOnState 0 - headOnState 1) :=
  admissible_of_lt (by norm_num [headOnState, dotProduct, Fin.sum_univ_three])

private theorem billiard_headOn {t : ℝ} (ht : 1 ≤ t) :
    billiard 1 t (headOnState 0 - headOnState 1) = (![t - 2, 0, 0] - ![2 * (t - 1), 0, 0],
      ![-1, 0, 0]) := by
  have h0 : headOnState 0 - headOnState 1 = (![-2, 0, 0], ![1, 0, 0]) := by
    simp [headOnState]
  rw [h0]
  have hh : Hits 1 ![-2, 0, 0] ![1, 0, 0] := by
    constructor <;> norm_num [dotProduct, Fin.sum_univ_three]
  have hτ : hitTime 1 ![-2, 0, 0] ![1, 0, 0] = 1 := by
    norm_num [hitTime, dotProduct, Fin.sum_univ_three]
  have hn : reflect (hitNormal 1 ![-2, 0, 0] ![1, 0, 0]) ![1, 0, 0] = ![-1, 0, 0] := by
    funext i
    fin_cases i <;>
      norm_num [reflect, hitNormal, hτ, dotProduct, Fin.sum_univ_three]
  rw [billiard_of_hits (p := (![-2, 0, 0], ![1, 0, 0])) hh (hτ.le.trans ht)]
  simp only [hτ, hn]
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i
  · simp
    ring
  · simp
  · simp

/-- After the collision the first sphere rests and the second one has its velocity. -/
theorem twoFlow_headOn {t : ℝ} (ht : 1 ≤ t) :
    twoFlow 1 t headOnState = ![(![-1, 0, 0], 0), (![t - 1, 0, 0], ![1, 0, 0])] := by
  have hm := isMatching_pairing.matchedFlow_eq (ε := 1) (t := t) (z := headOnState) (i := 0)
    (j := 1) (by decide)
  have hsum : drift t (headOnState 0 + headOnState 1) = (![t - 2, 0, 0], ![1, 0, 0]) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      · simp [drift, headOnState]
        ring
      · simp [drift, headOnState]
      · simp [drift, headOnState]
    · fin_cases i <;> simp [drift, headOnState]
  funext i
  fin_cases i
  · show matchedFlow 1 pairing t headOnState 0 = _
    rw [hm.1, pairState, billiard_headOn ht, hsum]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      · simp
        ring
      · simp
      · simp
    · fin_cases i
      · simp
      · simp
      · simp
  · show matchedFlow 1 pairing t headOnState 1 = _
    rw [hm.2, pairState_swap 1 t (headOnState 0), billiard_headOn ht, hsum]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i <;> simp
    · fin_cases i
      · simp
        norm_num
      · simp
      · simp

/-- **The head-on collision is a motion** of two hard spheres, during any time. -/
theorem isHardSphereMotion_headOn (T : ℝ) :
    IsHardSphereMotion 1 T (fun t i => (twoFlow 1 t headOnState i).1)
      (fun t i => (twoFlow 1 t headOnState i).2) :=
  isHardSphereMotion_twoFlow one_pos admissible_headOn T

end PhysicsMath.StatisticalMechanics.HardSpheres
