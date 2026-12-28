module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Dist

/-!
# Moving units along the edges of a connected graph

A *configuration* assigns to every vertex a number of units `0, …, n`. A *move* takes one unit from
a vertex to a neighbour that has room. On a connected graph every two configurations with the same
total number of units are connected by moves.

## Main definitions
- `IsUnitTransfer a b x y`: `b` arises from `a` by taking one unit from `y` to `x`

## Main results
- `reflTransGen_unitMove`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {V : Type*} {n : ℕ}

/-- `b` arises from `a` by taking one unit from the vertex `y` to the vertex `x`. -/
def IsUnitTransfer (a b : V → Fin (n + 1)) (x y : V) : Prop :=
  (b x : ℕ) = a x + 1 ∧ (b y : ℕ) + 1 = a y ∧ ∀ z, z ≠ x → z ≠ y → b z = a z

/-- One unit can be taken from `y` to `x`, as far as the numbers of units allow it. -/
private theorem exists_isUnitTransfer [DecidableEq V] {a : V → Fin (n + 1)} {x y : V}
    (hxy : x ≠ y) (hx : (a x : ℕ) < n) (hy : 0 < (a y : ℕ)) : ∃ b, IsUnitTransfer a b x y := by
  refine ⟨Function.update (Function.update a x ⟨a x + 1, by omega⟩) y
    ⟨a y - 1, by omega⟩, ?_, ?_, fun z h1 h2 => ?_⟩
  · rw [Function.update_of_ne hxy, Function.update_self]
  · rw [Function.update_self]
    exact Nat.sub_add_cancel hy
  · rw [Function.update_of_ne h2, Function.update_of_ne h1]

/-- One move along an edge. -/
def UnitMove (G : SimpleGraph V) (a b : V → Fin (n + 1)) : Prop :=
  ∃ x y, G.Adj x y ∧ IsUnitTransfer a b x y

/-- A unit can be taken along a path, moving one unit on each edge. -/
private theorem exists_reflTransGen_of_isPath [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) : p.IsPath → x ≠ y → ∀ a : V → Fin (n + 1), (a x : ℕ) < n → 0 < (a y : ℕ) →
      ∃ b, Relation.ReflTransGen (UnitMove G) a b ∧ IsUnitTransfer a b x y := by
  induction p with
  | nil => exact fun _ h => absurd rfl h
  | @cons x z y hadj q ih =>
    intro hp hxy a hx hy
    obtain ⟨hq, hxq⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hp
    have hxz : x ≠ z := hadj.ne
    rcases eq_or_ne z y with rfl | hzy
    · obtain ⟨b, hb⟩ := exists_isUnitTransfer hxz hx hy
      exact ⟨b, .single ⟨x, z, hadj, hb⟩, hb⟩
    by_cases hz : 0 < (a z : ℕ)
    · -- first move a unit from `z` to `x`, then one from `y` to `z`
      obtain ⟨b, hb⟩ := exists_isUnitTransfer hxz hx hz
      have hbz : (b z : ℕ) < n := by have := hb.2.1; have := (a z).2; omega
      have hby : b y = a y := hb.2.2 y hxy.symm hzy.symm
      obtain ⟨c, hbc, hc⟩ := ih hq hzy b hbz (by rw [hby]; exact hy)
      have hcx : c x = b x := hc.2.2 x hxz hxy
      refine ⟨c, .head ⟨x, z, hadj, hb⟩ hbc, ?_, ?_, fun w h1 h2 => ?_⟩
      · rw [hcx, hb.1]
      · rw [hc.2.1, hby]
      · rcases eq_or_ne w z with rfl | h3
        · exact Fin.ext (by have := hc.1; have := hb.2.1; omega)
        · rw [hc.2.2 w h3 h2, hb.2.2 w h1 h3]
    · -- `z` is empty: first move a unit from `y` to `z`, then one from `z` to `x`
      have hz0 : (a z : ℕ) = 0 := Nat.eq_zero_of_not_pos hz
      have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hx
      obtain ⟨b, hab, hb⟩ := ih hq hzy a (by rw [hz0]; exact hn) hy
      have hbx : b x = a x := hb.2.2 x hxz hxy
      obtain ⟨c, hc⟩ := exists_isUnitTransfer hxz (a := b) (by rw [hbx]; exact hx)
        (by rw [hb.1]; exact Nat.succ_pos _)
      refine ⟨c, hab.tail ⟨x, z, hadj, hc⟩, ?_, ?_, fun w h1 h2 => ?_⟩
      · rw [hc.1, hbx]
      · rw [hc.2.2 y hxy.symm hzy.symm, hb.2.1]
      · rcases eq_or_ne w z with rfl | h3
        · exact Fin.ext (by have := hc.2.1; have := hb.1; omega)
        · rw [hc.2.2 w h1 h3, hb.2.2 w h3 h2]

/-- **Configurations with the same number of units are connected by moves** along the edges of a
connected graph. -/
theorem reflTransGen_unitMove [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Preconnected) {a c : V → Fin (n + 1)} (h : ∑ x, (a x : ℕ) = ∑ x, (c x : ℕ)) :
    Relation.ReflTransGen (UnitMove G) a c := by
  induction hd : ∑ x, Nat.dist (a x) (c x) using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    by_cases hac : a = c
    · rw [hac]
    -- some vertex has too few units and some vertex too many
    obtain ⟨x, hx⟩ : ∃ x, (a x : ℕ) < c x := by
      by_contra hcon
      push Not at hcon
      obtain ⟨z, hz⟩ := Function.ne_iff.1 hac
      have hlt : (c z : ℕ) < a z := (hcon z).lt_of_ne fun e => hz (Fin.ext e.symm)
      exact (sum_lt_sum (fun w _ => hcon w) ⟨z, mem_univ z, hlt⟩).ne h.symm
    obtain ⟨y, hy⟩ : ∃ y, (c y : ℕ) < a y := by
      by_contra hcon
      push Not at hcon
      exact (sum_lt_sum (fun w _ => hcon w) ⟨x, mem_univ x, hx⟩).ne h
    have hxy : x ≠ y := fun e => by rw [e] at hx; omega
    obtain ⟨p, hp⟩ := (hG x y).exists_isPath
    have hcx := (c x).2
    obtain ⟨b, hab, hb⟩ := exists_reflTransGen_of_isPath p hp hxy a (by omega) (by omega)
    have hsum : ∑ z, (b z : ℕ) = ∑ z, (a z : ℕ) := by
      have hz : ∀ z, (b z : ℕ) + (if z = y then 1 else 0)
          = a z + if z = x then 1 else 0 := by
        intro z
        rcases eq_or_ne z x with rfl | h1
        · rw [ite_eq_right hxy, ite_eq_left rfl, add_zero, hb.1]
        rcases eq_or_ne z y with rfl | h2
        · rw [ite_eq_left rfl, ite_eq_right h1, add_zero, hb.2.1]
        rw [ite_eq_right h1, ite_eq_right h2, hb.2.2 z h1 h2]
      have := sum_congr rfl fun z (_ : z ∈ univ) => hz z
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at this
      omega
    refine hab.trans (ih _ ?_ (hsum.trans h) rfl)
    rw [← hd]
    refine sum_lt_sum (fun z _ => ?_) ⟨x, mem_univ x, ?_⟩
    · rcases eq_or_ne z x with rfl | h1
      · have := hb.1
        simp only [Nat.dist]
        omega
      rcases eq_or_ne z y with rfl | h2
      · have := hb.2.1
        simp only [Nat.dist]
        omega
      rw [hb.2.2 z h1 h2]
    · have := hb.1
      simp only [Nat.dist]
      omega

end PhysicsMath.Mathematics
