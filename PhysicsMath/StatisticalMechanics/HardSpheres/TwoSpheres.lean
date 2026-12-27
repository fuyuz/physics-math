module

public import PhysicsMath.StatisticalMechanics.HardSpheres.Alexander

/-!
# Two hard spheres

The motion of two spheres is defined for all times for every initial state in which they do not
overlap and do not move into one another: the centre of mass moves freely, and the relative
position moves like a point particle outside a fixed ball of radius `ε` (a grazing contact changes
nothing). The motion is unique and preserves `dx₁ dv₁ dx₂ dv₂`.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `twoFlow ε t z`: the state at the time `t`

## Main results
- `isHardSphereMotion_twoFlow`: it is a motion
- `exists_isEternalMotion_two`: also backwards in time, from states without contact
- `IsHardSphereMotion.eq_twoFlow`: it is the only one
- `IsHardSphereMotion.center`: the centre of mass moves freely
- `measurePreserving_twoFlow`: it preserves the phase space volume

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {ε T t : ℝ} {z : State 2} {x v : ℝ → Fin 2 → Space3}

/-- The two spheres are paired with one another. -/
def pairing : Fin 2 → Fin 2 → Bool := fun i j => decide (i ≠ j)

theorem isMatching_pairing : IsMatching pairing := by
  refine ⟨fun i j h => ?_, fun i => by simp [pairing], fun i j k h h' => ?_⟩
  · simp only [pairing, decide_eq_true_eq] at h ⊢
    exact h.symm
  · simp only [pairing, decide_eq_true_eq] at h h'
    revert h h'
    revert i j k
    decide

/-- The state of two spheres at the time `t`. -/
noncomputable def twoFlow (ε t : ℝ) (z : State 2) : State 2 :=
  matchedFlow ε pairing t z

theorem hasBinaryContacts_two (ε : ℝ) (y : Fin 2 → Space3) : HasBinaryContacts ε y := by
  intro i j k h h'
  have h1 := h.1
  have h2 := h'.1
  revert h1 h2
  clear h h'
  revert i j k
  decide

private theorem admissible_pairing (hA : Admissible ε (z 0 - z 1)) :
    ∀ i j, pairing i j = true → Admissible ε (z i - z j) := by
  have hA' : Admissible ε (z 1 - z 0) := by
    rw [← neg_sub]
    unfold Admissible
    simp only [Prod.fst_neg, Prod.snd_neg, neg_dotProduct_neg]
    exact hA
  intro i j h
  fin_cases i <;> fin_cases j
  · simp [pairing] at h
  · exact hA
  · exact hA'
  · simp [pairing] at h

/-- **Two spheres have a motion for all times**, from every state in which they do not overlap
and do not move into one another. -/
theorem isHardSphereMotion_twoFlow (hε : 0 < ε) (hA : Admissible ε (z 0 - z 1)) (T : ℝ) :
    IsHardSphereMotion ε T (fun t i => (twoFlow ε t z i).1) (fun t i => (twoFlow ε t z i).2) := by
  refine isHardSphereMotion_matchedFlow hε isMatching_pairing (admissible_pairing hA)
    fun i j hij h => ?_
  simp [pairing, hij] at h

theorem twoFlow_zero (hA : Admissible ε (z 0 - z 1)) : twoFlow ε 0 z = z :=
  matchedFlow_zero (admissible_pairing hA)

/-- From every state in which the two spheres do not touch there is a motion for all times
`t ∈ ℝ`. -/
theorem exists_isEternalMotion_two (hε : 0 < ε) (hz : z ∈ separated ε 2) :
    ∃ x v : ℝ → Fin 2 → Space3, IsEternalMotion ε x v ∧ ∀ i, (x 0 i, v 0 i) = z i := by
  have h : ∀ y ∈ separated ε 2, IsGlobalMotion ε (fun t i => (twoFlow ε t y i).1)
      (fun t i => (twoFlow ε t y i).2) ∧ ∀ i, twoFlow ε 0 y i = y i := by
    intro y hy
    have hA : Admissible ε (y 0 - y 1) := by
      refine admissible_of_lt ?_
      rw [← radiusSq_eq_dotProduct_self]
      exact hy 0 1 (by decide)
    exact ⟨fun T => isHardSphereMotion_twoFlow hε hA T, fun i => congrFun (twoFlow_zero hA) i⟩
  obtain ⟨h1, h01⟩ := h z hz
  obtain ⟨h2, h02⟩ := h _ (reversed_mem_separated.2 hz)
  refine ⟨_, _, isEternalMotion_join hz h1 h01 h2 h02, fun i => ?_⟩
  simp only [le_refl, ite_true]
  exact h01 i

/-- **It is the only motion** with that initial state. -/
theorem IsHardSphereMotion.eq_twoFlow (h : IsHardSphereMotion ε T x v) (hε : 0 < ε)
    (hx : ∀ i, x 0 i = (z i).1) (hv : ∀ i, v 0 i = (z i).2) (hA : Admissible ε (z 0 - z 1))
    (ht : t ∈ Icc 0 T) (i : Fin 2) : (x t i, v t i) = twoFlow ε t z i := by
  have h0 := twoFlow_zero hA
  have h' := (isHardSphereMotion_twoFlow hε hA T).unique h hε
    (fun _ _ => hasBinaryContacts_two _ _)
    (funext fun i => by rw [h0]; exact hx i) (funext fun i => by rw [h0]; exact hv i) ht
  exact Prod.ext (congrFun h'.1 i) (congrFun h'.2 i)

/-- **The relative motion** is that of a point particle outside a fixed ball of radius `ε`. -/
theorem IsHardSphereMotion.relative (h : IsHardSphereMotion ε T x v) (hε : 0 < ε)
    (hx : ∀ i, x 0 i = (z i).1) (hv : ∀ i, v 0 i = (z i).2) (hA : Admissible ε (z 0 - z 1))
    (ht : t ∈ Icc 0 T) : (x t 0 - x t 1, v t 0 - v t 1) = billiard ε t (z 0 - z 1) := by
  have h0 := h.eq_twoFlow hε hx hv hA ht 0
  have h1 := h.eq_twoFlow hε hx hv hA ht 1
  have hm := isMatching_pairing.matchedFlow_eq (ε := ε) (t := t) (z := z) (i := 0) (j := 1)
    (by decide)
  rw [twoFlow, hm.1] at h0
  rw [twoFlow, hm.2] at h1
  rw [← pairState_sub, ← h0, ← h1]
  rfl

/-- **The centre of mass moves freely.** -/
theorem IsHardSphereMotion.center (h : IsHardSphereMotion ε T x v) (hε : 0 < ε)
    (hx : ∀ i, x 0 i = (z i).1) (hv : ∀ i, v 0 i = (z i).2) (hA : Admissible ε (z 0 - z 1))
    (ht : t ∈ Icc 0 T) : x t 0 + x t 1 = x 0 0 + x 0 1 + t • (v 0 0 + v 0 1) := by
  have h0 := h.eq_twoFlow hε hx hv hA ht 0
  have h1 := h.eq_twoFlow hε hx hv hA ht 1
  have hm := isMatching_pairing.matchedFlow_eq (ε := ε) (t := t) (z := z) (i := 0) (j := 1)
    (by decide)
  rw [twoFlow, hm.1] at h0
  rw [twoFlow, hm.2] at h1
  have e0 : x t 0 = (pairState ε t (z 0) (z 1)).1 := congrArg Prod.fst h0
  have e1 : x t 1 = (pairState ε t (z 1) (z 0)).1 := congrArg Prod.fst h1
  rw [e0, e1, hx, hx, hv, hv, pairState_swap ε t (z 0), pairState]
  simp only [drift, Prod.smul_fst, Prod.fst_add, Prod.fst_sub, Prod.snd_add]
  module

/-- **The motion of two spheres preserves the phase space volume** `dx₁ dv₁ dx₂ dv₂`. -/
theorem measurePreserving_twoFlow (hε : 0 < ε) (ht : 0 ≤ t) :
    MeasurePreserving (twoFlow ε t) (volume.restrict (pairDomain ε pairing))
      (volume.restrict (pairDomain ε pairing)) :=
  measurePreserving_matchedFlow hε ht isMatching_pairing

end PhysicsMath.StatisticalMechanics.HardSpheres
