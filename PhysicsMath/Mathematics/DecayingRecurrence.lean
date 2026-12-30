module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Decaying solutions of a recurrence with a unimodular coefficient

For `x (n + 2) = p x (n + 1) + q x n` the determinant `D n = x (n+1)² - x (n+2) x n` of two
consecutive solutions is multiplied by `-q` in each step. If `‖q‖ = 1` its norm does not change,
so for a solution that tends to zero it vanishes.

## Main results
- `sq_eq_mul_of_recurrence_of_tendsto_zero`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Filter
open scoped Topology

variable {K : Type*} [NormedField K]

/-- A solution of `x (n+2) = p x (n+1) + q x n` with `‖q‖ = 1` that tends to zero satisfies
`x 1 ^ 2 = x 2 * x 0`. -/
theorem sq_eq_mul_of_recurrence_of_tendsto_zero {p q : K} (hq : ‖q‖ = 1) {x : ℕ → K}
    (h : ∀ n, x (n + 2) = p * x (n + 1) + q * x n) (h0 : Tendsto x atTop (𝓝 0)) :
    x 1 ^ 2 = x 2 * x 0 := by
  set D : ℕ → K := fun n => x (n + 1) ^ 2 - x (n + 2) * x n with hD
  have step : ∀ n, D (n + 1) = -q * D n := fun n => by
    simp only [hD]
    rw [show n + 1 + 2 = n + 1 + 2 from rfl, h (n + 1), h n]
    ring
  have norm : ∀ n, ‖D n‖ = ‖D 0‖ := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [step, norm_mul, norm_neg, hq, one_mul, ih]
  have lim : Tendsto D atTop (𝓝 0) := by
    have h1 := h0.comp (tendsto_add_atTop_nat 1)
    have h2 := h0.comp (tendsto_add_atTop_nat 2)
    simpa using (h1.pow 2).sub (h2.mul h0)
  have : ‖D 0‖ = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n => (norm n).symm) (by simpa using lim.norm)
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

end PhysicsMath.Mathematics
