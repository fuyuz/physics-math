module

public import PhysicsMath.Mathematics.TorusStep
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Reflections of the discrete torus

The torus `(ℤ/L)^d` with `L` even. The pair of planes orthogonal to the direction `i₀` between the
layers `c - 1` and `c`, and half a period further on, cuts it into two halves, and the reflection
`x_{i₀} ↦ 2c - 1 - x_{i₀}` exchanges them. Every bond that joins the two halves joins a site to
its mirror image. A function on the torus can be folded: one half is kept and copied onto the
other. A nonnegative functional that satisfies the inequality of Cauchy and Schwarz for all such
foldings is largest on constants. Pure mathematics; no physical assumption is used.

## Main definitions
- `InHalf i₀ c`, `torusReflect i₀ c`: the half and the reflection
- `foldLow`, `foldHigh`: the two foldings of a function

## Main results
- `apply_bondReflect`, `bondReflect_mem_halfBonds`: the reflection of bonds
- `sum_bonds_reflect`: a sum over bonds split into the two halves and the crossing bonds
- `eq_of_forall_step`: the torus is connected
- `exists_const_ge_of_sq_le_fold`: the largest values are taken on constants
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

variable {d L : ℕ}

/-- The half `{x | 0 ≤ x_{i₀} - c < L/2}` of the torus. -/
def InHalf (i₀ : Fin d) (c : ZMod L) (x : Fin d → ZMod L) : Prop := (x i₀ - c).val < L / 2

instance (i₀ : Fin d) (c : ZMod L) : DecidablePred (InHalf i₀ c) := fun x =>
  inferInstanceAs (Decidable ((x i₀ - c).val < L / 2))

/-- The reflection `x_{i₀} ↦ 2c - 1 - x_{i₀}`. -/
def torusReflect (i₀ : Fin d) (c : ZMod L) (x : Fin d → ZMod L) : Fin d → ZMod L :=
  Function.update x i₀ (2 * c - 1 - x i₀)

variable {i₀ : Fin d} {c : ZMod L}

@[simp]
theorem torusReflect_torusReflect (x : Fin d → ZMod L) :
    torusReflect i₀ c (torusReflect i₀ c x) = x := by
  simp [torusReflect]

theorem torusReflect_add_step_of_ne {i : Fin d} (hi : i ≠ i₀) (x : Fin d → ZMod L) :
    torusReflect i₀ c (x + torusStep i) = torusReflect i₀ c x + torusStep i := by
  funext j
  rcases eq_or_ne j i₀ with rfl | hj
  · simp [torusReflect, torusStep, hi.symm]
  · simp [torusReflect, hj]

theorem torusReflect_add_step_self (x : Fin d → ZMod L) :
    torusReflect i₀ c (x + torusStep i₀) + torusStep i₀ = torusReflect i₀ c x := by
  funext j
  rcases eq_or_ne j i₀ with rfl | hj
  · simp only [torusReflect, torusStep, Pi.add_apply, Function.update_self, Pi.single_eq_same]
    ring
  · simp [torusReflect, torusStep, hj]

/-- The reflection exchanges the two halves. -/
theorem inHalf_torusReflect [NeZero L] (hL : Even L) (x : Fin d → ZMod L) :
    InHalf i₀ c (torusReflect i₀ c x) ↔ ¬ InHalf i₀ c x := by
  obtain ⟨M, hM⟩ := hL
  have hr := ZMod.val_lt (x i₀ - c)
  have h : torusReflect i₀ c x i₀ - c = ((L - 1 - (x i₀ - c).val : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      ZMod.natCast_zmod_val, Nat.cast_one, torusReflect, Function.update_self]
    ring
  rw [InHalf, InHalf, h, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- A bond that joins the two halves joins a site to its mirror image. -/
theorem add_step_eq_torusReflect [NeZero L] (hL : Even L) {x : Fin d → ZMod L} {i : Fin d}
    (h : ¬(InHalf i₀ c x ↔ InHalf i₀ c (x + torusStep i))) :
    x + torusStep i = torusReflect i₀ c x := by
  obtain ⟨M, hM⟩ := hL
  have hi : i = i₀ := by
    by_contra hi
    exact h (by simp [InHalf, torusStep, Ne.symm hi])
  subst hi
  set r := (x i - c).val with hr
  have hrL : r < L := ZMod.val_lt _
  have hcast : (r : ZMod L) = x i - c := ZMod.natCast_zmod_val _
  have h' : (x + torusStep i : Fin d → ZMod L) i - c = ((r + 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_add, Nat.cast_one, hcast, Pi.add_apply, torusStep, Pi.single_eq_same]
    ring
  rw [InHalf, InHalf, h', ZMod.val_natCast, ← hr] at h
  have h2 : ((2 * r + 2 : ℕ) : ZMod L) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    have : r + 1 < L ∨ r + 1 = L := by omega
    rcases this with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at h
      exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
  push_cast [hcast] at h2
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp only [torusReflect, torusStep, Pi.add_apply, Pi.single_eq_same, Function.update_self]
    linear_combination h2
  · simp [torusReflect, torusStep, hj]

/-- The bond that the planes through `c` cut. -/
theorem not_inHalf_iff_add_step [NeZero L] (hL : Even L) (x : Fin d → ZMod L) :
    ¬(InHalf i₀ (x i₀ + 1) x ↔ InHalf i₀ (x i₀ + 1) (x + torusStep i₀)) := by
  have hL2 : 2 ≤ L := by
    obtain ⟨M, hM⟩ := hL
    have := NeZero.ne L
    omega
  have h1 : (x + torusStep i₀ : Fin d → ZMod L) i₀ - (x i₀ + 1) = 0 := by simp [torusStep]
  have h2 : x i₀ - (x i₀ + 1) = ((L - 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
    ring
  rw [InHalf, InHalf, h1, h2, ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- The reflection of a bond. -/
def bondReflect (i₀ : Fin d) (c : ZMod L) (b : (Fin d → ZMod L) × Fin d) :
    (Fin d → ZMod L) × Fin d :=
  if b.2 = i₀ then (torusReflect i₀ c (b.1 + torusStep i₀), i₀)
  else (torusReflect i₀ c b.1, b.2)

theorem bondReflect_bondReflect (b : (Fin d → ZMod L) × Fin d) :
    bondReflect i₀ c (bondReflect i₀ c b) = b := by
  obtain ⟨x, i⟩ := b
  by_cases hi : i = i₀
  · simp [bondReflect, hi, torusReflect_add_step_self]
  · simp [bondReflect, hi]

variable [NeZero L]

/-- The bonds with both ends in the half. -/
def halfBonds (i₀ : Fin d) (c : ZMod L) : Finset ((Fin d → ZMod L) × Fin d) :=
  univ.filter fun b => InHalf i₀ c b.1 ∧ InHalf i₀ c (b.1 + torusStep b.2)

/-- The bonds that join the two halves. -/
def crossingBonds (i₀ : Fin d) (c : ZMod L) : Finset ((Fin d → ZMod L) × Fin d) :=
  univ.filter fun b => ¬(InHalf i₀ c b.1 ↔ InHalf i₀ c (b.1 + torusStep b.2))

/-- The end of a crossing bond that lies in the half. -/
def nearEnd (i₀ : Fin d) (c : ZMod L) (b : (Fin d → ZMod L) × Fin d) : Fin d → ZMod L :=
  if InHalf i₀ c b.1 then b.1 else b.1 + torusStep b.2

theorem inHalf_nearEnd {b : (Fin d → ZMod L) × Fin d} (hb : b ∈ crossingBonds i₀ c) :
    InHalf i₀ c (nearEnd i₀ c b) := by
  rw [crossingBonds, mem_filter] at hb
  unfold nearEnd
  split_ifs with h
  · exact h
  · by_contra h'
    exact hb.2 (iff_of_false h h')

variable {M : Type*} [AddCommMonoid M]

omit [NeZero L] [AddCommMonoid M] in
/-- The reflected bond joins the mirror images of the two ends, so a symmetric weight of the
reflected bond is the weight of the mirrored ends. -/
theorem apply_bondReflect (w : (Fin d → ZMod L) → (Fin d → ZMod L) → M)
    (hw : ∀ x y, w x y = w y x) (b : (Fin d → ZMod L) × Fin d) :
    w (bondReflect i₀ c b).1 ((bondReflect i₀ c b).1 + torusStep (bondReflect i₀ c b).2)
      = w (torusReflect i₀ c b.1) (torusReflect i₀ c (b.1 + torusStep b.2)) := by
  obtain ⟨x, i⟩ := b
  by_cases hi : i = i₀
  · subst hi
    simp only [bondReflect, ite_true, torusReflect_add_step_self]
    exact hw _ _
  · simp only [bondReflect, ite_eq_right hi, torusReflect_add_step_of_ne hi]

/-- The reflection of a bond lies in the half exactly when both ends of the bond lie outside. -/
theorem bondReflect_mem_halfBonds (hL : Even L) (b : (Fin d → ZMod L) × Fin d) :
    bondReflect i₀ c b ∈ halfBonds i₀ c
      ↔ ¬InHalf i₀ c b.1 ∧ ¬InHalf i₀ c (b.1 + torusStep b.2) := by
  obtain ⟨x, i⟩ := b
  rw [halfBonds, mem_filter, and_iff_right (mem_univ _)]
  by_cases hi : i = i₀
  · subst hi
    simp only [bondReflect, ite_true, torusReflect_add_step_self, inHalf_torusReflect hL, and_comm]
  · simp only [bondReflect, ite_eq_right hi, ← torusReflect_add_step_of_ne hi,
      inHalf_torusReflect hL]

/-- **A sum over the bonds** splits into the bonds of one half, their mirror images, and the bonds
that cross the planes. -/
theorem sum_bonds_reflect (hL : Even L) (w : (Fin d → ZMod L) → (Fin d → ZMod L) → M)
    (hw : ∀ x y, w x y = w y x) :
    ∑ b : (Fin d → ZMod L) × Fin d, w b.1 (b.1 + torusStep b.2)
      = ∑ b ∈ halfBonds i₀ c, w b.1 (b.1 + torusStep b.2)
        + ∑ b ∈ halfBonds i₀ c,
            w (torusReflect i₀ c b.1) (torusReflect i₀ c (b.1 + torusStep b.2))
        + ∑ b ∈ crossingBonds i₀ c,
            w (nearEnd i₀ c b) (torusReflect i₀ c (nearEnd i₀ c b)) := by
  set f : (Fin d → ZMod L) × Fin d → M := fun b => w b.1 (b.1 + torusStep b.2) with hf
  set outer := univ.filter fun b : (Fin d → ZMod L) × Fin d =>
    ¬InHalf i₀ c b.1 ∧ ¬InHalf i₀ c (b.1 + torusStep b.2) with houter
  have hsplit : ∑ b, f b
      = ∑ b ∈ halfBonds i₀ c, f b + ∑ b ∈ outer, f b + ∑ b ∈ crossingBonds i₀ c, f b := by
    rw [houter, halfBonds, crossingBonds, sum_filter, sum_filter, sum_filter, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases h1 : InHalf i₀ c b.1 <;> by_cases h2 : InHalf i₀ c (b.1 + torusStep b.2) <;>
      simp [h1, h2]
  -- the bonds outside are the mirror images of those of the half
  have hmirror : ∑ b ∈ outer, f b = ∑ b ∈ halfBonds i₀ c,
      w (torusReflect i₀ c b.1) (torusReflect i₀ c (b.1 + torusStep b.2)) := by
    have hinv : Function.Involutive (bondReflect (L := L) i₀ c) := bondReflect_bondReflect
    refine sum_equiv (hinv.toPerm _) (fun b => ?_) fun b _ => ?_
    · rw [houter, mem_filter, and_iff_right (mem_univ _), Function.Involutive.coe_toPerm,
        bondReflect_mem_halfBonds hL]
    · rw [Function.Involutive.coe_toPerm, ← apply_bondReflect w hw, bondReflect_bondReflect]
  have hcross : ∑ b ∈ crossingBonds i₀ c, f b = ∑ b ∈ crossingBonds i₀ c,
      w (nearEnd i₀ c b) (torusReflect i₀ c (nearEnd i₀ c b)) := by
    refine sum_congr rfl fun b hb => ?_
    rw [crossingBonds, mem_filter] at hb
    have h := add_step_eq_torusReflect hL hb.2
    simp only [hf, nearEnd]
    split_ifs
    · rw [h]
    · rw [h, torusReflect_torusReflect, hw]
  rw [hsplit, hmirror, hcross]

/-! ### Folding -/

variable {α : Type*}

/-- Keep the values on the half and copy them onto the other half. -/
def foldLow (i₀ : Fin d) (c : ZMod L) (h : (Fin d → ZMod L) → α) : (Fin d → ZMod L) → α :=
  fun x => if InHalf i₀ c x then h x else h (torusReflect i₀ c x)

/-- Keep the values outside the half and copy them onto the half. -/
def foldHigh (i₀ : Fin d) (c : ZMod L) (h : (Fin d → ZMod L) → α) : (Fin d → ZMod L) → α :=
  fun x => if InHalf i₀ c x then h (torusReflect i₀ c x) else h x

/-- The two foldings keep every bond inside a half twice and lose the crossing bonds. -/
theorem sum_bonds_fold (hL : Even L) (h : (Fin d → ZMod L) → α) (w : α → α → ℕ)
    (hw : ∀ a b, w a b = w b a) (hw0 : ∀ a, w a a = 0) :
    (∑ b : (Fin d → ZMod L) × Fin d,
        w (foldLow i₀ c h b.1) (foldLow i₀ c h (b.1 + torusStep b.2)))
      + (∑ b : (Fin d → ZMod L) × Fin d,
        w (foldHigh i₀ c h b.1) (foldHigh i₀ c h (b.1 + torusStep b.2)))
      + 2 * ∑ b ∈ crossingBonds i₀ c,
        w (h (nearEnd i₀ c b)) (h (torusReflect i₀ c (nearEnd i₀ c b)))
      = 2 * ∑ b : (Fin d → ZMod L) × Fin d, w (h b.1) (h (b.1 + torusStep b.2)) := by
  have key : ∀ g : (Fin d → ZMod L) → α,
      ∑ b : (Fin d → ZMod L) × Fin d, w (g b.1) (g (b.1 + torusStep b.2))
        = ∑ b ∈ halfBonds i₀ c, w (g b.1) (g (b.1 + torusStep b.2))
          + ∑ b ∈ halfBonds i₀ c,
              w (g (torusReflect i₀ c b.1)) (g (torusReflect i₀ c (b.1 + torusStep b.2)))
          + ∑ b ∈ crossingBonds i₀ c,
              w (g (nearEnd i₀ c b)) (g (torusReflect i₀ c (nearEnd i₀ c b))) := fun g =>
    sum_bonds_reflect hL (fun x y => w (g x) (g y)) fun x y => hw _ _
  have hfold : ∀ g : (Fin d → ZMod L) → α, (∀ x, InHalf i₀ c x → g (torusReflect i₀ c x) = g x) →
      ∑ b : (Fin d → ZMod L) × Fin d, w (g b.1) (g (b.1 + torusStep b.2))
        = 2 * ∑ b ∈ halfBonds i₀ c, w (g b.1) (g (b.1 + torusStep b.2)) := by
    intro g hg
    rw [key g, two_mul]
    have h1 : ∑ b ∈ crossingBonds i₀ c,
        w (g (nearEnd i₀ c b)) (g (torusReflect i₀ c (nearEnd i₀ c b))) = 0 :=
      sum_eq_zero fun b hb => by rw [hg _ (inHalf_nearEnd hb), hw0]
    rw [h1, add_zero]
    refine congrArg _ (sum_congr rfl fun b hb => ?_)
    rw [halfBonds, mem_filter] at hb
    rw [hg _ hb.2.1, hg _ hb.2.2]
  have hlow : ∀ x, InHalf i₀ c x → foldLow i₀ c h x = h x := fun x hx => ite_eq_left hx
  have hhigh : ∀ x, InHalf i₀ c x → foldHigh i₀ c h x = h (torusReflect i₀ c x) :=
    fun x hx => ite_eq_left hx
  have hlow' := hfold (foldLow i₀ c h) fun x hx => by
    rw [hlow x hx, foldLow, ite_eq_right (by rw [inHalf_torusReflect hL]; exact not_not.2 hx),
      torusReflect_torusReflect]
  have hhigh' := hfold (foldHigh i₀ c h) fun x hx => by
    rw [hhigh x hx, foldHigh, ite_eq_right (by rw [inHalf_torusReflect hL]; exact not_not.2 hx)]
  have h1 : ∑ b ∈ halfBonds i₀ c, w (foldLow i₀ c h b.1) (foldLow i₀ c h (b.1 + torusStep b.2))
      = ∑ b ∈ halfBonds i₀ c, w (h b.1) (h (b.1 + torusStep b.2)) := by
    refine sum_congr rfl fun b hb => ?_
    rw [halfBonds, mem_filter] at hb
    rw [hlow _ hb.2.1, hlow _ hb.2.2]
  have h2 : ∑ b ∈ halfBonds i₀ c, w (foldHigh i₀ c h b.1) (foldHigh i₀ c h (b.1 + torusStep b.2))
      = ∑ b ∈ halfBonds i₀ c,
          w (h (torusReflect i₀ c b.1)) (h (torusReflect i₀ c (b.1 + torusStep b.2))) := by
    refine sum_congr rfl fun b hb => ?_
    rw [halfBonds, mem_filter] at hb
    rw [hhigh _ hb.2.1, hhigh _ hb.2.2]
  rw [hlow', hhigh', h1, h2, key h]
  ring

/-- **The torus is connected**: a function that does not change along any bond is constant. -/
theorem eq_of_forall_step {f : (Fin d → ZMod L) → α}
    (hf : ∀ x i, f (x + torusStep i) = f x) (x y : Fin d → ZMod L) : f x = f y := by
  have hn : ∀ (i : Fin d) (n : ℕ) (z : Fin d → ZMod L), f (z + n • torusStep i) = f z := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih => intro z; rw [succ_nsmul, ← add_assoc, hf, ih]
  have hsum : ∀ (s : Finset (Fin d)) (m : Fin d → ℕ) (z : Fin d → ZMod L),
      f (z + ∑ i ∈ s, m i • torusStep i) = f z := by
    intro s m
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => intro z; rw [sum_insert hi, ← add_assoc, ih, hn]
  have hy : x + ∑ i, ((y - x) i).val • torusStep i = y := by
    have h : ∑ i, ((y - x) i).val • (torusStep i : Fin d → ZMod L) = y - x := by
      conv_rhs => rw [← univ_sum_single (y - x)]
      refine sum_congr rfl fun i _ => ?_
      rw [torusStep, ← Pi.single_smul, nsmul_one, ZMod.natCast_zmod_val]
    rw [h, add_sub_cancel]
  rw [← hy, hsum]

/-- Folding at a bond along which `g` changes lowers the total number of changing bonds of the two
foldings below twice that of `g`. -/
private theorem card_changes_fold_lt [DecidableEq α] (hL : Even L) (g : (Fin d → ZMod L) → α)
    (x : Fin d → ZMod L) (i : Fin d) (hbad : g (x + torusStep i) ≠ g x) :
    let W := fun g : (Fin d → ZMod L) → α => ∑ b : (Fin d → ZMod L) × Fin d,
      if g b.1 = g (b.1 + torusStep b.2) then 0 else 1
    W (foldLow i (x i + 1) g) + W (foldHigh i (x i + 1) g) < 2 * W g := by
  intro W
  set c := x i + 1 with hc
  have hcross : (x, i) ∈ crossingBonds i c :=
    mem_filter.2 ⟨mem_univ _, not_inHalf_iff_add_step hL x⟩
  have hfold := sum_bonds_fold (i₀ := i) (c := c) hL g (fun a b => if a = b then 0 else 1)
    (fun a b => by simp only [eq_comm]) (fun a => ite_eq_left rfl)
  have hpos : 0 < ∑ b ∈ crossingBonds i c,
      if g (nearEnd i c b) = g (torusReflect i c (nearEnd i c b)) then 0 else 1 := by
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨(x, i), hcross, ?_⟩
    have h' := add_step_eq_torusReflect hL (mem_filter.1 hcross).2
    have hne : g (nearEnd i c (x, i)) ≠ g (torusReflect i c (nearEnd i c (x, i))) := by
      unfold nearEnd
      split_ifs
      · rw [← h']
        exact Ne.symm hbad
      · rw [h', torusReflect_torusReflect, ← h']
        exact hbad
    rw [ite_eq_right hne]
    exact one_pos
  simp only [W]
  omega

/-- If `z > 0` is at least `x` and `y` and `z² ≤ x y`, then `x` and `y` are at least `z`. -/
private theorem le_and_le_of_sq_le_mul {x y z : ℝ} (hz : 0 < z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxz : x ≤ z) (hyz : y ≤ z) (h : z ^ 2 ≤ x * y) : z ≤ x ∧ z ≤ y := by
  rw [pow_two] at h
  exact ⟨le_of_mul_le_mul_right (h.trans (mul_le_mul_of_nonneg_left hyz hx)) hz,
    le_of_mul_le_mul_left (h.trans (mul_le_mul_of_nonneg_right hxz hy)) hz⟩

/-- **The largest values are taken on constants.** A nonnegative functional with
`Z(h)² ≤ Z(h₋) Z(h₊)` for all foldings is at most its value on a constant taken by `h`. -/
theorem exists_const_ge_of_sq_le_fold (hL : Even L) (Z : ((Fin d → ZMod L) → α) → ℝ)
    (hZ0 : ∀ h, 0 ≤ Z h)
    (hZ : ∀ (i₀ : Fin d) (c : ZMod L) h,
      Z h ^ 2 ≤ Z (foldLow i₀ c h) * Z (foldHigh i₀ c h))
    (h : (Fin d → ZMod L) → α) : ∃ x₀, Z h ≤ Z fun _ => h x₀ := by
  classical
  -- the functions with values among those of `h`
  set S : Finset ((Fin d → ZMod L) → α) :=
    (univ : Finset ((Fin d → ZMod L) → Fin d → ZMod L)).image fun σ => h ∘ σ with hS
  have hmemS : ∀ g : (Fin d → ZMod L) → α, g ∈ S ↔ ∃ σ, h ∘ σ = g := fun g => by simp [hS]
  have hhS : h ∈ S := (hmemS _).2 ⟨id, rfl⟩
  have hfoldS : ∀ (i₀ : Fin d) (c : ZMod L), ∀ g ∈ S,
      foldLow i₀ c g ∈ S ∧ foldHigh i₀ c g ∈ S := by
    intro i₀ c g hg
    obtain ⟨σ, rfl⟩ := (hmemS _).1 hg
    refine ⟨(hmemS _).2 ⟨foldLow i₀ c σ, ?_⟩, (hmemS _).2 ⟨foldHigh i₀ c σ, ?_⟩⟩ <;>
      funext x <;> simp only [foldLow, foldHigh, Function.comp_apply] <;> split_ifs <;> rfl
  obtain ⟨g₀, hg₀, hmax⟩ := S.exists_max_image Z ⟨h, hhS⟩
  rcases le_or_gt (Z g₀) 0 with hzero | hpos
  · exact ⟨0, ((hmax h hhS).trans hzero).trans (hZ0 _)⟩
  -- among the maximizers take one with the fewest changing bonds
  set W : ((Fin d → ZMod L) → α) → ℕ := fun g => ∑ b : (Fin d → ZMod L) × Fin d,
    if g b.1 = g (b.1 + torusStep b.2) then 0 else 1 with hW
  set T := S.filter fun g => Z g₀ ≤ Z g with hT
  obtain ⟨g, hg, hmin⟩ := T.exists_min_image W ⟨g₀, mem_filter.2 ⟨hg₀, le_rfl⟩⟩
  rw [hT, mem_filter] at hg
  -- it is constant: otherwise one of its foldings has fewer changing bonds
  have hconst : ∀ x i, g (x + torusStep i) = g x := by
    intro x i
    by_contra hbad
    obtain ⟨hlS, hhS'⟩ := hfoldS i (x i + 1) g hg.1
    obtain ⟨hl, hh⟩ := le_and_le_of_sq_le_mul hpos (hZ0 _) (hZ0 _) (hmax _ hlS) (hmax _ hhS')
      ((pow_le_pow_left₀ hpos.le hg.2 2).trans (hZ i (x i + 1) g))
    have hWl := hmin _ (mem_filter.2 ⟨hlS, hl⟩)
    have hWh := hmin _ (mem_filter.2 ⟨hhS', hh⟩)
    have hlt : W (foldLow i (x i + 1) g) + W (foldHigh i (x i + 1) g) < 2 * W g :=
      card_changes_fold_lt hL g x i hbad
    omega
  obtain ⟨σ, hσ⟩ := (hmemS _).1 hg.1
  have hgc : g = fun _ => h (σ fun _ => 0) := funext fun x => by
    rw [eq_of_forall_step hconst x fun _ => 0]
    exact (congrFun hσ _).symm
  exact ⟨σ fun _ => 0, (hmax h hhS).trans (hgc ▸ hg.2)⟩

end PhysicsMath.Mathematics
