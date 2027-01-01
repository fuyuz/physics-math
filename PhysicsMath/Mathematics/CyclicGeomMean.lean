module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PhysicsMath.Mathematics.CyclicSums

/-!
# The geometric mean on a cycle

The geometric mean of `N` positive numbers on the sites or bonds of a cycle, as the exponential of
the mean of their logarithms. Pure mathematics; no physical assumption is used.

## Main definitions
- `cyclicGeomMean f`

## Main results
- `cyclicGeomMean_mul`, `cyclicGeomMean_div`, `cyclicGeomMean_const`, `cyclicGeomMean_succ`
- `cyclicGeomMean_le_mean`: the inequality of the arithmetic and the geometric mean
- `add_cyclicGeomMean_le`: **the geometric mean is superadditive** (Mahler's inequality)
- `sub_cyclicGeomMean`: the difference of two means in terms of `∑ log (f i / g i)`
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.Mathematics

variable {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}

/-- The geometric mean of `N` positive numbers on the sites or bonds of a cycle. -/
noncomputable def cyclicGeomMean (f : ZMod N → ℝ) : ℝ := exp ((∑ i, log (f i)) / N)

theorem cyclicGeomMean_pos (f : ZMod N → ℝ) : 0 < cyclicGeomMean f := exp_pos _

theorem cyclicGeomMean_mul (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    cyclicGeomMean (fun i => f i * g i) = cyclicGeomMean f * cyclicGeomMean g := by
  rw [cyclicGeomMean, sum_congr rfl fun i _ => log_mul (hf i).ne' (hg i).ne', sum_add_distrib,
    add_div, exp_add, cyclicGeomMean, cyclicGeomMean]

theorem cyclicGeomMean_div (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    cyclicGeomMean (fun i => f i / g i) = cyclicGeomMean f / cyclicGeomMean g := by
  rw [cyclicGeomMean, sum_congr rfl fun i _ => log_div (hf i).ne' (hg i).ne', sum_sub_distrib,
    sub_div, exp_sub, cyclicGeomMean, cyclicGeomMean]

theorem cyclicGeomMean_const {c : ℝ} (hc : 0 < c) : cyclicGeomMean (fun _ : ZMod N => c) = c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [cyclicGeomMean, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_div_cancel_left₀ _ hN,
    exp_log hc]

/-- A shift by one site does not change the mean. -/
theorem cyclicGeomMean_succ (f : ZMod N → ℝ) :
    cyclicGeomMean (fun i => f (i + 1)) = cyclicGeomMean f := by
  rw [cyclicGeomMean, sum_cyclic_succ fun i => log (f i), cyclicGeomMean]

theorem cyclicGeomMean_mono (hf : ∀ i, 0 < f i) (h : ∀ i, f i ≤ g i) :
    cyclicGeomMean f ≤ cyclicGeomMean g :=
  exp_le_exp.2 (div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => log_le_log (hf i) (h i)) (Nat.cast_nonneg N))

/-- **The geometric mean is at most the arithmetic mean.** -/
theorem cyclicGeomMean_le_mean (hf : ∀ i, 0 < f i) : cyclicGeomMean f ≤ (∑ i, f i) / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hg := cyclicGeomMean_pos f
  have h1 : ∀ i, log (f i) - log (cyclicGeomMean f) ≤ f i / cyclicGeomMean f - 1 := fun i => by
    rw [← log_div (hf i).ne' hg.ne']
    exact log_le_sub_one_of_pos (div_pos (hf i) hg)
  have h2 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
  have h3 : N * log (cyclicGeomMean f) = ∑ i, log (f i) := by
    rw [cyclicGeomMean, log_exp]
    field_simp
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    nsmul_eq_mul, h3, sub_self, mul_one, ← sum_div, sub_nonneg, le_div_iff₀ hg] at h2
  rwa [le_div_iff₀ hN, mul_comm]

/-- **The geometric mean is superadditive.** -/
theorem add_cyclicGeomMean_le (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    cyclicGeomMean f + cyclicGeomMean g ≤ cyclicGeomMean fun i => f i + g i := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hs : ∀ i, 0 < f i + g i := fun i => add_pos (hf i) (hg i)
  have h1 := add_le_add (cyclicGeomMean_le_mean fun i => div_pos (hf i) (hs i))
    (cyclicGeomMean_le_mean fun i => div_pos (hg i) (hs i))
  rw [cyclicGeomMean_div hf hs, cyclicGeomMean_div hg hs, ← add_div, ← add_div, ← sum_add_distrib,
    sum_congr rfl fun i _ => (add_div (f i) (g i) _).symm.trans (div_self (hs i).ne'), sum_const,
    card_univ, ZMod.card, nsmul_eq_mul, mul_one, div_self hN.ne',
    div_le_one (cyclicGeomMean_pos _)] at h1
  exact h1

/-- Adding the constant `c > 0` increases the geometric mean by at least `c`. -/
theorem cyclicGeomMean_add_const_le {c : ℝ} (hg : ∀ i, 0 < g i) (hc : 0 < c)
    (h : ∀ i, f i = g i + c) : cyclicGeomMean g + c ≤ cyclicGeomMean f := by
  have h1 := add_cyclicGeomMean_le hg fun _ => hc
  rwa [cyclicGeomMean_const hc, ← funext h] at h1

/-- The difference of two geometric means `x`, `y`: `x - y = (x + y) tanh (A / 2N)` with
`A = ∑ log (f i / g i)`. -/
theorem sub_cyclicGeomMean (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    cyclicGeomMean f - cyclicGeomMean g = (cyclicGeomMean f + cyclicGeomMean g)
      * tanh ((∑ i, log (f i / g i)) / (2 * N)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  set a := (∑ i, log (f i)) / N with ha
  set b := (∑ i, log (g i)) / N with hb
  have h1 : (∑ i, log (f i / g i)) / (2 * N) = (a - b) / 2 := by
    rw [sum_congr rfl fun i _ => log_div (hf i).ne' (hg i).ne', sum_sub_distrib, ha, hb]
    field_simp
  have e1 : exp a = exp ((a + b) / 2) * exp ((a - b) / 2) := by
    rw [← exp_add]
    congr 1
    ring
  have e2 : exp b = exp ((a + b) / 2) * exp (-((a - b) / 2)) := by
    rw [← exp_add]
    congr 1
    ring
  have h2 := exp_pos ((a - b) / 2)
  have h3 := exp_pos (-((a - b) / 2))
  rw [h1, cyclicGeomMean, cyclicGeomMean, ← ha, ← hb, tanh_eq, e1, e2]
  field_simp

end PhysicsMath.Mathematics
