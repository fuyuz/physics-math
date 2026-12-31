module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A linear recurrence with complex roots has no positive solution

If `x (n+2) = t x (n+1) - d x n` with `t² < 4 d`, the characteristic roots are not real, and no
solution has only positive terms. Pure mathematics; no physical assumption is used.

## Main results
- `not_forall_pos_of_recurrence`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- A solution of `x (n+2) = t x (n+1) - d x n` with `t² < 4 d` is not always positive. -/
theorem not_forall_pos_of_recurrence {t d : ℝ} (h : t ^ 2 < 4 * d) {x : ℕ → ℝ}
    (hx : ∀ n, x (n + 2) = t * x (n + 1) - d * x n) : ¬∀ n, 0 < x n := by
  intro pos
  have hd : 0 < d := by nlinarith [sq_nonneg t]
  set q : ℕ → ℝ := fun n => x (n + 1) / x n with hq
  have qpos : ∀ n, 0 < q n := fun n => div_pos (pos _) (pos _)
  have step : ∀ n, q (n + 1) = t - d / q n := fun n => by
    simp only [hq]
    have h0 := (pos n).ne'
    have h1 := (pos (n + 1)).ne'
    rw [hx]
    field_simp
  have ht : 0 < t := by
    have h1 := qpos 1
    rw [step 0] at h1
    exact (div_pos hd (qpos 0)).trans (sub_pos.1 h1)
  set c := d - t ^ 2 / 4 with hc
  have hc0 : 0 < c := by linarith
  have drop : ∀ n, c / q n ≤ q n - q (n + 1) := fun n => by
    have e : q n - q (n + 1) = (c + (q n - t / 2) ^ 2) / q n := by
      rw [step]
      have := (qpos n).ne'
      rw [hc]
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (qpos n).le
  have anti : Antitone q := antitone_nat_of_succ_le fun n => by
    have := (div_pos hc0 (qpos n)).le.trans (drop n)
    linarith
  have bound : ∀ n : ℕ, q n ≤ q 0 - n * (c / q 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : c / q 0 ≤ c / q n :=
        div_le_div_of_nonneg_left hc0.le (qpos n) (anti (Nat.zero_le n))
      have h2 := drop n
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (q 0 / (c / q 0))
  rw [div_lt_iff₀ (div_pos hc0 (qpos 0))] at hn
  have := bound n
  have := qpos n
  linarith

end PhysicsMath.Mathematics
