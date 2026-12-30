module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The radius of a point of the discrete torus

The distance from the origin of a point of `(ℤ/L)^d` in the maximum norm, and the number of points
at a given distance. Pure mathematics; no physical assumption is used.

## Main definitions
- `torusRadius x`: `max_i |x_i|`, each coordinate taken in `(-L/2, L/2]`

## Main results
- `torusRadius_add_single_le`, `torusRadius_le_add_single`: a step changes it by at most one
- `card_torusRadius_le`: at most `(2n+1)^d` points have radius at most `n`
- `sum_torusRadius_le`: a sum of a function of the radius is bounded by a sum over the radii, with
  at most `(2n+1)^d - (2n-1)^d` points of radius `n`
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {d L : ℕ}

/-- The distance `max_i |x_i|` of `x` from the origin of the torus. -/
def torusRadius (x : Fin d → ZMod L) : ℕ := univ.sup fun i => (x i).valMinAbs.natAbs

theorem torusRadius_le_iff {x : Fin d → ZMod L} {n : ℕ} :
    torusRadius x ≤ n ↔ ∀ i, (x i).valMinAbs.natAbs ≤ n := by
  simp [torusRadius]

theorem natAbs_valMinAbs_le_torusRadius (x : Fin d → ZMod L) (i : Fin d) :
    (x i).valMinAbs.natAbs ≤ torusRadius x :=
  torusRadius_le_iff.1 le_rfl i

theorem torusRadius_zero : torusRadius (0 : Fin d → ZMod L) = 0 :=
  Nat.le_zero.1 (torusRadius_le_iff.2 fun i => by simp)

theorem torusRadius_eq_zero_iff {x : Fin d → ZMod L} : torusRadius x = 0 ↔ x = 0 := by
  rw [← Nat.le_zero, torusRadius_le_iff, funext_iff]
  refine forall_congr' fun _ => ?_
  rw [Nat.le_zero, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, Pi.zero_apply]

theorem torusRadius_le_half [NeZero L] (x : Fin d → ZMod L) : torusRadius x ≤ L / 2 :=
  torusRadius_le_iff.2 fun _ => ZMod.natAbs_valMinAbs_le _

private theorem natAbs_valMinAbs_one_le : (1 : ZMod L).valMinAbs.natAbs ≤ 1 := by
  rcases eq_or_ne L 0 with rfl | hL
  · exact le_of_eq rfl
  have : NeZero L := ⟨hL⟩
  rcases Nat.lt_or_ge 1 L with h | h
  · have h1 := ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 1) (by omega)
    rw [Nat.cast_one] at h1
    rw [h1, Nat.cast_one, Int.natAbs_one]
  · exact (ZMod.natAbs_valMinAbs_le _).trans (by omega)

private theorem torusRadius_add_unit_le (x : Fin d → ZMod L) (i : Fin d)
    {u : ZMod L} (hu : u.valMinAbs.natAbs ≤ 1) :
    torusRadius (x + Pi.single i u) ≤ torusRadius x + 1 := by
  refine torusRadius_le_iff.2 fun j => ?_
  rw [Pi.add_apply]
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same]
    refine (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans ?_)
    exact Nat.add_le_add (natAbs_valMinAbs_le_torusRadius x j) hu
  · rw [Pi.single_eq_of_ne hj, add_zero]
    exact (natAbs_valMinAbs_le_torusRadius x j).trans (Nat.le_succ _)

/-- A step forward increases the radius by at most one. -/
theorem torusRadius_add_single_le (x : Fin d → ZMod L) (i : Fin d) :
    torusRadius (x + Pi.single i 1) ≤ torusRadius x + 1 :=
  torusRadius_add_unit_le x i natAbs_valMinAbs_one_le

/-- A step forward decreases the radius by at most one. -/
theorem torusRadius_le_add_single (x : Fin d → ZMod L) (i : Fin d) :
    torusRadius x ≤ torusRadius (x + Pi.single i 1) + 1 := by
  have h := torusRadius_add_unit_le (x + Pi.single i 1) i
    ((ZMod.natAbs_valMinAbs_neg (1 : ZMod L)).trans_le natAbs_valMinAbs_one_le)
  rwa [add_assoc, ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero] at h

/-- The integer points `[-n, n]^d`. -/
private def intBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(n : ℤ)) n

private theorem card_intBox (d n : ℕ) : #(intBox d n) = (2 * n + 1) ^ d := by
  rw [intBox, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

private theorem valMinAbs_mem_intBox {x : Fin d → ZMod L} {n : ℕ} (h : torusRadius x ≤ n) :
    (fun i => (x i).valMinAbs) ∈ intBox d n := by
  refine Fintype.mem_piFinset.2 fun i => mem_Icc.2 ?_
  have := torusRadius_le_iff.1 h i
  omega

private theorem injective_valMinAbs_comp :
    Function.Injective fun (x : Fin d → ZMod L) i => (x i).valMinAbs := fun _ _ h =>
  funext fun i => ZMod.injective_valMinAbs (congrFun h i)

variable [NeZero L]

/-- At most `(2n+1)^d` points are within distance `n` of the origin. -/
theorem card_torusRadius_le (n : ℕ) :
    #(univ.filter fun x : Fin d → ZMod L => torusRadius x ≤ n) ≤ (2 * n + 1) ^ d := by
  rw [← card_intBox]
  exact card_le_card_of_injOn _ (fun x hx => valMinAbs_mem_intBox (mem_filter.1 hx).2)
    injective_valMinAbs_comp.injOn

/-- At most `(2n+1)^d - (2n-1)^d` points are at distance `n ≥ 1` from the origin. -/
theorem card_torusRadius_eq_le {n : ℕ} (hn : 1 ≤ n) :
    #(univ.filter fun x : Fin d → ZMod L => torusRadius x = n)
      ≤ (2 * n + 1) ^ d - (2 * n - 1) ^ d := by
  have hsub : intBox d (n - 1) ⊆ intBox d n :=
    Fintype.piFinset_subset _ _ fun _ => Icc_subset_Icc (by omega) (by omega)
  have hcard : #(intBox d n \ intBox d (n - 1)) = (2 * n + 1) ^ d - (2 * n - 1) ^ d := by
    rw [card_sdiff_of_subset hsub, card_intBox, card_intBox,
      show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
  rw [← hcard]
  refine card_le_card_of_injOn _ (fun x hx => ?_) injective_valMinAbs_comp.injOn
  have hx' : torusRadius x = n := (mem_filter.1 hx).2
  refine mem_sdiff.2 ⟨valMinAbs_mem_intBox hx'.le, fun h => ?_⟩
  have : torusRadius x ≤ n - 1 := torusRadius_le_iff.2 fun i => by
    have := mem_Icc.1 (Fintype.mem_piFinset.1 h i)
    omega
  omega

/-- A sum of a nonnegative function of the radius is bounded by the sum over the shells. -/
theorem sum_torusRadius_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ x : Fin d → ZMod L, f (torusRadius x)
      ≤ f 0 + ∑ n ∈ Icc 1 (L / 2), (((2 * n + 1) ^ d - (2 * n - 1) ^ d : ℕ) : ℝ) * f n := by
  have hmaps : ∀ x ∈ (univ : Finset (Fin d → ZMod L)),
      torusRadius x ∈ insert 0 (Icc 1 (L / 2)) := by
    intro x _
    have := torusRadius_le_half x
    rcases Nat.eq_zero_or_pos (torusRadius x) with h | h
    · exact mem_insert.2 (.inl h)
    · exact mem_insert_of_mem (mem_Icc.2 ⟨h, this⟩)
  rw [← sum_fiberwise_of_maps_to' hmaps, sum_insert (by simp)]
  refine add_le_add ?_ (sum_le_sum fun n hn => ?_)
  · have h0 : univ.filter (fun x : Fin d → ZMod L => torusRadius x = 0) = {0} := by
      ext x
      simp [torusRadius_eq_zero_iff]
    rw [h0, sum_singleton]
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (card_torusRadius_eq_le (mem_Icc.1 hn).1)) (hf n)

end PhysicsMath.Mathematics
