module

public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.SuccPred
public import Mathlib.Order.SuccPred.Int
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.Ring

/-!
# The simplest cellular automaton of road traffic, solved exactly

Cars on a ring of `L` sites, at most one per site. At every step all cars with an empty site in
front of them move by one site, at the same time. This is the model of Nagel and Schreckenberg
with largest speed one and no randomness (Wolfram's rule 184).

The configuration is the slope of a height `h`, and one step of the height is
`h'(x) = min (h(x-1)) (h(x+1)) + 1`. Hence after `t` steps `h` is given by a discrete formula of
Hopf and Lax, a minimum over the initial values in the light cone. From it follows that after at
most `(L-1)/2` steps exactly `min N (L - N)` cars move in every step, whatever the initial
positions of the `N` cars. Below half filling every car then moves at every step and the pattern
moves forward; above half filling there are jams, and the pattern moves backwards by one site per
step.

## Physical assumptions
The rule of motion: parallel update, a car moves by one site exactly if the site in front of it is
empty. It is the description of the system, not derived from anything.

## Main definitions
- `step η`, `movers η`: the update and the cars that move in it
- `IsHeightOf h η`, `heightStep h`: the height and its update

## Main results
- `particleNumber_step`: the number of cars is conserved
- `IsHeightOf.iterate`, `iterate_heightStep`: the exact solution
- `card_movers_iterate`: **the flow is `min N (L - N)`** after `t` steps if `L ≤ 2t + 2`
- `iterate_step_free`, `iterate_step_jam`: free flow forwards, jams backwards

## Not covered
Larger speeds and several lanes.

## References
- K. Nagel, M. Schreckenberg, *A cellular automaton model for freeway traffic*, J. Phys. I France
  **2**, 2221 (1992)
- V. Belitsky, P. A. Ferrari, *Invariant Measures and Convergence Properties for Cellular Automaton
  184 and Related Processes*, J. Stat. Phys. **118**, 589 (2005)
-/

@[expose] public section

open Finset
open PhysicsMath.StatisticalMechanics.ExclusionProcesses

namespace PhysicsMath.StatisticalMechanics.Traffic

variable {L : ℕ} {η : ZMod L → Bool} {h : ℤ → ℤ}

/-- **One step of the automaton** (`true` is a car, which moves towards larger `x`): an occupied
site stays occupied iff the site in front is occupied, and an empty site becomes occupied iff the
site behind is occupied. All cars are updated at the same time. -/
def step (η : ZMod L → Bool) : ZMod L → Bool :=
  fun x => if η x then η (x + 1) else η (x - 1)

/-- The sites whose car has an empty site in front of it, and therefore moves. -/
def movers [NeZero L] (η : ZMod L → Bool) : Finset (ZMod L) :=
  {x | η x = true ∧ η (x + 1) = false}

theorem mem_movers [NeZero L] {x : ZMod L} :
    x ∈ movers η ↔ η x = true ∧ η (x + 1) = false := by simp [movers]

/-- **The number of cars is conserved.** -/
theorem particleNumber_step [NeZero L] (η : ZMod L → Bool) :
    particleNumber (step η) = particleNumber η := by
  have key : ∀ x, occupation (step η) x
      = occupation η x + (occupation η (x - 1) * (1 - occupation η x)
        - occupation η x * (1 - occupation η (x + 1))) := fun x => by
    unfold occupation step
    cases h0 : η x <;> cases h1 : η (x + 1) <;> cases h2 : η (x - 1) <;> simp
  have shift : ∑ x, occupation η (x - 1) * (1 - occupation η x)
      = ∑ x, occupation η x * (1 - occupation η (x + 1)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod L))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have : ∑ x, occupation (step η) x = ∑ x, occupation η x := by
    simp only [key, sum_add_distrib, sum_sub_distrib, shift, sub_self, add_zero]
  rw [sum_occupation, sum_occupation] at this
  exact_mod_cast this

theorem particleNumber_iterate_step [NeZero L] (η : ZMod L → Bool) (t : ℕ) :
    particleNumber (step^[t] η) = particleNumber η := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', particleNumber_step, ih]

/-- `h` is a height of the configuration `η`: it goes down by one across a car and up by one across
an empty site. -/
def IsHeightOf (h : ℤ → ℤ) (η : ZMod L → Bool) : Prop :=
  ∀ x : ℤ, h (x + 1) - h x = if η x then -1 else 1

/-- Every configuration has a height. -/
theorem exists_isHeightOf (η : ZMod L → Bool) : ∃ h, IsHeightOf h η := by
  set s : ℤ → ℤ := fun x => if η x then -1 else 1 with hs
  refine ⟨fun x => ∑ y ∈ Ico 0 x, s y - ∑ y ∈ Ico x 0, s y, fun x => ?_⟩
  change _ = s x
  rcases le_or_gt 0 x with hx | hx
  · simp only
    rw [Ico_eq_empty (by omega : ¬ x + 1 < 0), Ico_eq_empty (by omega : ¬ x < 0),
      ← Order.succ_eq_add_one, ← insert_Ico_right_eq_Ico_succ hx, sum_insert (by simp)]
    ring
  · simp only
    rw [Ico_eq_empty (by omega : ¬ (0 : ℤ) < x + 1), Ico_eq_empty (by omega : ¬ (0 : ℤ) < x),
      ← insert_Ico_add_one_left_eq_Ico hx, sum_insert (by simp)]
    ring

/-- One step of the height: the smaller of the two neighbouring heights, plus one. -/
def heightStep (h : ℤ → ℤ) (x : ℤ) : ℤ := min (h (x - 1)) (h (x + 1)) + 1

/-- **The step of the height is the step of the automaton.** -/
theorem IsHeightOf.step (hh : IsHeightOf h η) : IsHeightOf (heightStep h) (step η) := by
  intro x
  have h0 := hh (x - 1)
  have h1 := hh x
  have h2 := hh (x + 1)
  rw [sub_add_cancel] at h0
  push_cast at h0 h1 h2 ⊢
  simp only [heightStep, add_sub_cancel_right]
  unfold Traffic.step
  obtain ⟨a, ha⟩ : ∃ a, η ((x : ZMod L) - 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, η (x : ZMod L) = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, η ((x : ZMod L) + 1) = c := ⟨_, rfl⟩
  rw [ha] at h0 ⊢
  rw [hb] at h1 ⊢
  rw [hc] at h2 ⊢
  cases a <;> cases b <;> cases c <;> simp at h0 h1 h2 ⊢ <;> omega

/-- The exact solution, first half: `t` steps of the height belong to `t` steps of the
automaton. -/
theorem IsHeightOf.iterate (hh : IsHeightOf h η) (t : ℕ) :
    IsHeightOf (heightStep^[t] h) (Traffic.step^[t] η) := by
  induction t with
  | zero => exact hh
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.step

/-- **The formula of Hopf and Lax**, second half of the exact solution: after `t` steps the height
at `x` is `t` plus the smallest initial height at `x - t, x - t + 2, …, x + t`. -/
theorem iterate_heightStep (h : ℤ → ℤ) (t : ℕ) (x : ℤ) :
    heightStep^[t] h x
      = (range (t + 1)).inf' nonempty_range_add_one (fun k : ℕ => h (x - t + 2 * k)) + t := by
  have key : ∀ (t : ℕ) (x c : ℤ), c ≤ heightStep^[t] h x ↔ ∀ k ≤ t, c ≤ h (x - t + 2 * k) + t := by
    intro t
    induction t with
    | zero =>
      intro x c
      simp
    | succ t ih =>
      intro x c
      have e : c ≤ heightStep^[t + 1] h x ↔
          c - 1 ≤ heightStep^[t] h (x - 1) ∧ c - 1 ≤ heightStep^[t] h (x + 1) := by
        rw [Function.iterate_succ_apply', heightStep, ← le_min_iff, sub_le_iff_le_add]
      rw [e, ih, ih]
      have e1 : ∀ k : ℕ, x - 1 - t + 2 * k = x - (t + 1 : ℕ) + 2 * k := fun k => by
        push_cast; ring
      have e2 : ∀ k : ℕ, x + 1 - t + 2 * k = x - (t + 1 : ℕ) + 2 * (k + 1 : ℕ) := fun k => by
        push_cast; ring
      simp only [e1, e2]
      constructor
      · rintro ⟨hl, hr⟩ k hk
        rcases hk.lt_or_eq with hk | rfl
        · have := hl k (by omega)
          push_cast at this ⊢
          omega
        · have := hr t le_rfl
          push_cast at this ⊢
          omega
      · intro H
        refine ⟨fun k hk => ?_, fun k hk => ?_⟩
        · have := H k (by omega)
          push_cast at this ⊢
          omega
        · have := H (k + 1) (by omega)
          push_cast at this ⊢
          omega
  refine eq_of_forall_le_iff fun c => ?_
  rw [key, ← sub_le_iff_le_add, le_inf'_iff]
  simp only [mem_range_succ_iff, sub_le_iff_le_add]

private theorem sum_range_natCast [NeZero L] (f : ZMod L → ℤ) :
    ∑ k ∈ range L, f k = ∑ z, f z := by
  refine sum_nbij' (fun k => (k : ZMod L)) ZMod.val (fun _ _ => mem_univ _)
    (fun z _ => mem_range.2 (ZMod.val_lt z)) (fun k hk => ?_) (fun z _ => ?_) fun _ _ => rfl
  · exact ZMod.val_cast_of_lt (mem_range.1 hk)
  · exact ZMod.natCast_zmod_val z

/-- Over one turn of the ring the height grows by `L - 2N`. -/
theorem IsHeightOf.add_length [NeZero L] (hh : IsHeightOf h η) (x : ℤ) :
    h (x + L) = h x + (L - 2 * particleNumber η) := by
  have hper : Function.Periodic (fun x => h (x + L) - h x) 1 := fun x => by
    have h1 := hh (x + L)
    have h2 := hh x
    rw [show ((x + L : ℤ) : ZMod L) = x by simp] at h1
    simp only [add_right_comm x 1]
    omega
  have h0 : h (L : ℕ) - h 0 = L - 2 * particleNumber η := by
    have tel := sum_range_sub (fun k : ℕ => h k) L
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at tel
    rw [sum_congr rfl fun (k : ℕ) _ => hh k] at tel
    simp only [Int.cast_natCast] at tel
    rw [← tel, sum_range_natCast (fun z => if η z then (-1 : ℤ) else 1)]
    have e : ∀ z, (if η z then (-1 : ℤ) else 1) = 1 - 2 * if η z = true then 1 else 0 :=
      fun z => by split_ifs <;> rfl
    simp only [e, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, particleNumber]
  have := hper.int_mul_eq x
  simp only [mul_one, zero_add, Int.cast_id] at this
  omega

/-- After `t` steps with `L ≤ 2t + 2`, and at most half filling, no two cars are neighbours. -/
theorem iterate_step_apply_add_one [NeZero L] (hN : 2 * particleNumber η ≤ L) {t : ℕ}
    (ht : L ≤ 2 * t + 2) {x : ZMod L} (hx : step^[t] η x = true) :
    step^[t] η (x + 1) = false := by
  obtain ⟨h, hh⟩ := exists_isHeightOf η
  obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
  have key : heightStep^[t] h X ≤ heightStep^[t] h (X + 2) := by
    rw [iterate_heightStep, iterate_heightStep]
    refine add_le_add_left (le_inf' _ _ fun k hk => ?_) _
    rw [mem_range_succ_iff] at hk
    have low : ∀ (j : ℕ) (y : ℤ), j ≤ t → h (X - t + 2 * j) ≤ y →
        (range (t + 1)).inf' nonempty_range_add_one (fun k : ℕ => h (X - t + 2 * k)) ≤ y :=
      fun j y hj hy => (inf'_le _ (mem_range_succ_iff.2 hj)).trans hy
    rcases hk.lt_or_eq with hk' | rfl
    · refine low (k + 1) _ hk' (le_of_eq (congrArg h ?_))
      push_cast
      ring
    have hL0 : L ≠ 0 := NeZero.ne L
    have hper := hh.add_length (X + 2 - k + 2 * k - L)
    rw [sub_add_cancel] at hper
    rcases Nat.even_or_odd' L with ⟨m, hm | hm⟩
    · refine low (k + 1 - m) _ (by omega) ?_
      have e : X - k + 2 * ((k + 1 - m : ℕ) : ℤ) = X + 2 - k + 2 * k - L := by omega
      rw [e, hper]
      omega
    · refine low (k - m) _ (by omega) ?_
      have e : X - k + 2 * ((k - m : ℕ) : ℤ) = X + 2 - k + 2 * k - L - 1 := by omega
      have hs := hh (X + 2 - k + 2 * k - L - 1)
      rw [sub_add_cancel] at hs
      rw [e, hper]
      split_ifs at hs <;> omega
  have h1 := hh.iterate t X
  have h2 := hh.iterate t (X + 1)
  rw [add_assoc, one_add_one_eq_two] at h2
  rw [hx] at h1
  push_cast at h2
  rw [← Bool.not_eq_true]
  intro hx'
  simp only [hx', ite_true] at h1 h2
  omega

/-- The configuration seen in a mirror, with cars and empty sites exchanged. -/
def dual (η : ZMod L → Bool) : ZMod L → Bool := fun x => !(η (-x))

theorem dual_dual (η : ZMod L → Bool) : dual (dual η) = η := by
  funext x
  simp [dual]

/-- **Particle-hole symmetry**: the holes obey the same rule in the opposite direction. -/
theorem step_dual (η : ZMod L → Bool) : step (dual η) = dual (step η) := by
  funext x
  by_cases ha : η (-x) = true <;> simp [step, dual, ha, add_comm, sub_eq_add_neg]

theorem iterate_step_dual (η : ZMod L → Bool) (t : ℕ) :
    step^[t] (dual η) = dual (step^[t] η) :=
  (Function.Semiconj.iterate_right (f := dual) (ga := step) (gb := step)
    (fun η => (step_dual η).symm) t η).symm

theorem particleNumber_dual [NeZero L] (η : ZMod L → Bool) :
    particleNumber (dual η) = L - particleNumber η := by
  have h1 : particleNumber (dual η) = #{x | ¬ η x = true} := by
    refine card_equiv (Equiv.neg (ZMod L)) fun x => ?_
    simp [dual]
  have h2 := card_filter_add_card_filter_not (s := univ) (fun x => η x = true)
  rw [card_univ, ZMod.card] at h2
  unfold particleNumber at h1 ⊢
  omega

theorem card_movers_dual [NeZero L] (η : ZMod L → Bool) :
    #(movers (dual η)) = #(movers η) := by
  refine card_equiv ((Equiv.neg (ZMod L)).trans (Equiv.subRight 1)) fun x => ?_
  simp only [mem_movers, dual, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply,
    sub_add_cancel, neg_add, ← sub_eq_add_neg]
  cases η (-x) <;> cases η (-x - 1) <;> simp

/-- At least half filling: after `t` steps with `L ≤ 2t + 2` no two empty sites are
neighbours. -/
theorem iterate_step_apply_sub_one [NeZero L] (hN : L ≤ 2 * particleNumber η) {t : ℕ}
    (ht : L ≤ 2 * t + 2) {x : ZMod L} (hx : step^[t] η x = false) :
    step^[t] η (x - 1) = true := by
  have h := iterate_step_apply_add_one (η := dual η) (t := t) (x := -x)
    (by rw [particleNumber_dual]; omega) ht (by rw [iterate_step_dual]; simp [dual, hx])
  rw [iterate_step_dual] at h
  simpa [dual, sub_eq_add_neg, add_comm] using h

/-- **The flow of the automaton**: after `t` steps with `L ≤ 2t + 2` exactly `min N (L - N)` cars
move in every step, whatever the initial configuration. -/
theorem card_movers_iterate [NeZero L] (η : ZMod L → Bool) {t : ℕ} (ht : L ≤ 2 * t + 2) :
    #(movers (step^[t] η)) = min (particleNumber η) (L - particleNumber η) := by
  have free : ∀ η : ZMod L → Bool, 2 * particleNumber η ≤ L →
      #(movers (step^[t] η)) = particleNumber η := fun η hN => by
    rw [← particleNumber_iterate_step η t, particleNumber]
    congr 1
    ext x
    rw [mem_movers, mem_filter_univ]
    exact and_iff_left_of_imp (iterate_step_apply_add_one hN ht)
  have hle : particleNumber η ≤ L :=
    (card_le_univ _).trans_eq (ZMod.card L)
  rcases le_total (2 * particleNumber η) L with hN | hN
  · rw [free η hN, min_eq_left (by omega)]
  · rw [← card_movers_dual, ← iterate_step_dual,
      free (dual η) (by rw [particleNumber_dual]; omega), particleNumber_dual,
      min_eq_right (by omega)]

private theorem step_eq_of_free (hη : ∀ x, η x = true → η (x + 1) = false) :
    step η = fun x => η (x - 1) := by
  funext x
  unfold step
  split_ifs with hx
  · rw [hη x hx, eq_comm, ← Bool.not_eq_true]
    intro h1
    have := hη _ h1
    rw [sub_add_cancel, hx] at this
    exact Bool.true_eq_false_eq_False this
  · rfl

private theorem step_eq_of_jam (hη : ∀ x, η x = false → η (x - 1) = true) :
    step η = fun x => η (x + 1) := by
  funext x
  unfold step
  split_ifs with hx
  · rfl
  · rw [Bool.not_eq_true] at hx
    rw [hη x hx, eq_comm, ← Bool.not_eq_false]
    intro h1
    have := hη _ h1
    rw [add_sub_cancel_right, hx] at this
    exact Bool.false_ne_true this

/-- **Free flow**: at most half filling, after the transient the whole pattern moves forward by one
site per step. -/
theorem iterate_step_free [NeZero L] (hN : 2 * particleNumber η ≤ L) {t : ℕ}
    (ht : L ≤ 2 * t + 2) (s : ℕ) (x : ZMod L) :
    step^[t + s] η x = step^[t] η (x - s) := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    have hfree : ∀ y, step^[t + s] η y = true → step^[t + s] η (y + 1) = false := fun y =>
      iterate_step_apply_add_one hN (by omega)
    rw [← add_assoc, Function.iterate_succ_apply', step_eq_of_free hfree]
    dsimp only
    rw [ih, Nat.cast_add, Nat.cast_one, sub_sub, add_comm (1 : ZMod L)]

/-- **Jams move backwards**: at least half filling, after the transient the whole pattern moves
backwards by one site per step. -/
theorem iterate_step_jam [NeZero L] (hN : L ≤ 2 * particleNumber η) {t : ℕ}
    (ht : L ≤ 2 * t + 2) (s : ℕ) (x : ZMod L) :
    step^[t + s] η x = step^[t] η (x + s) := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    have hjam : ∀ y, step^[t + s] η y = false → step^[t + s] η (y - 1) = true := fun y =>
      iterate_step_apply_sub_one hN (by omega)
    rw [← add_assoc, Function.iterate_succ_apply', step_eq_of_jam hjam]
    dsimp only
    rw [ih, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ZMod L)]

/-- Two cars in a queue on a ring of four sites: only one of them moves at once, after one step
both move. -/
example : let η : ZMod 4 → Bool := fun x => x = 0 ∨ x = 1
    #(movers η) = 1 ∧ #(movers (step η)) = 2 := by decide

end PhysicsMath.StatisticalMechanics.Traffic
