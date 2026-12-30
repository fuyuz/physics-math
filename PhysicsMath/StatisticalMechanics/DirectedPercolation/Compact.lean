module

public import Mathlib.Data.Nat.Choose.Central
public import PhysicsMath.Mathematics.CentralBinomialLimit
public import PhysicsMath.Mathematics.LazyWalkSurvival
public import PhysicsMath.StatisticalMechanics.DirectedPercolation.Model

/-!
# Compact directed percolation, exactly solved

For `p₂ = 1` a site with two active parents is always active. Started from an interval the active
set stays an interval: only its two ends move. Its length performs a random walk, which goes up by
one with probability `p²`, stays with probability `2p(1-p)` and goes down by one with probability
`(1-p)²`, and stops at `0`. So everything about survival is a problem of gambler's ruin.

The probability of survival from one site is `0` for `p ≤ 1/2` and `1 - ((1-p)/p)²` for
`p > 1/2`: a continuous transition with the critical exponent `β = 1`. At `p = 1/2` the
probability to survive until the time `n` is `binom (2n+1) n / 4ⁿ`, which decays like `2/√(πn)`:
the exponent `δ = 1/2`.

## Physical assumptions
The chain of `Model.lean` with `p₂ = 1`.

## Main definitions
- `widthStep p g w`: the mean of `g` after one step of the length from `w`

## Main results
- `dkStep_interval`: from an interval the chain goes to intervals, with the lengths `widthStep`
- `survival_singleton_of_le_half`, `survival_singleton_of_half_lt`: **the survival probability**
- `tendsto_survival_div`: `θ(p) / (p - 1/2) → 8`
- `survivalUpTo_half`, `tendsto_sqrt_mul_survivalUpTo_half`: the decay at the critical point

## Not covered
The distribution of the size of a cluster and the hyperscaling relation.

## References
- E. Domany, W. Kinzel, *Equivalence of Cellular Automata to Ising Models and Directed
  Percolation*, Phys. Rev. Lett. **53**, 311 (1984)
- J. W. Essam, *Directed compact percolation: cluster size and hyperscaling*, J. Phys. A **22**,
  4927 (1989)
-/

@[expose] public section

open Finset Filter
open scoped Topology Nat
open PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.DirectedPercolation

variable {p : ℝ}

/-- The mean of `g` after one step of the length of the active interval, from the length `w`. -/
def widthStep (p : ℝ) (g : ℕ → ℝ) (w : ℕ) : ℝ :=
  if w = 0 then g 0
  else p ^ 2 * g (w + 1) + 2 * p * (1 - p) * g w + (1 - p) ^ 2 * g (w - 1)

/-- One step from an interval of `w + 1` sites: the inner sites stay active, and each of the two
possible ends is active with probability `p`. -/
private theorem dkStep_interval_succ (p : ℝ) (f : Finset ℤ → ℝ) (a : ℤ) (w : ℕ) :
    dkStep p 1 f (Ico a (a + (w + 1)))
      = p ^ 2 * f (Ico a (a + (w + 2))) + p * (1 - p) * f (Ico a (a + (w + 1)))
        + p * (1 - p) * f (Ico (a + 1) (a + (w + 2)))
        + (1 - p) ^ 2 * f (Ico (a + 1) (a + (w + 1))) :=
  by
  set A := Ico a (a + (w + 1)) with hA
  set M := Ico (a + 1) (a + (w + 1)) with hM
  set e : ℤ := a + (w + 1) with he
  have hae : a ≠ e := by omega
  have haM : a ∉ M := by simp [hM]
  have heM : e ∉ M := by simp [hM, he]
  have hC : candidates A = insert a (insert e M) := by
    ext y
    simp only [mem_candidates, hA, hM, mem_insert, mem_Ico]
    omega
  have haeM : a ∉ insert e M := by simp [hae, haM]
  have inner : ∀ y ∈ M, activation p 1 A y = 1 := fun y hy => by
    rw [hM, mem_Ico] at hy
    rw [activation, ite_eq_left]
    simp only [hA, mem_Ico]
    omega
  have left : activation p 1 A a = p := by
    have h1 : a ∈ A := by simp only [hA, mem_Ico]; omega
    have h2 : a - 1 ∉ A := by simp only [hA, mem_Ico]; omega
    simp [activation, h1, h2]
  have right : activation p 1 A e = p := by
    have h1 : e ∉ A := by simp [hA, he]
    have h2 : e - 1 ∈ A := by simp only [hA, mem_Ico]; omega
    simp [activation, h1, h2]
  -- the inner sites are active for certain
  have certain : ∀ (D : Finset ℤ), (∀ y ∈ D, activation p 1 A y = 1) →
      ∀ g : Finset ℤ → ℝ, bernoulliMean D (activation p 1 A) g = g D := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert y D hy ih =>
      intro h g
      simp only [bernoulliMean_insert hy, h y (mem_insert_self y D),
        ih (fun z hz => h z (mem_insert_of_mem hz))]
      ring
  have i1 : insert a (insert e M) = Ico a (a + (w + 2)) := by
    ext y
    simp only [hM, mem_insert, mem_Ico]
    omega
  have i2 : insert a M = A := by
    ext y
    simp only [hM, hA, mem_insert, mem_Ico]
    omega
  have i3 : insert e M = Ico (a + 1) (a + (w + 2)) := by
    ext y
    simp only [hM, mem_insert, mem_Ico]
    omega
  rw [dkStep, hC, bernoulliMean_insert haeM, bernoulliMean_insert heM, bernoulliMean_insert heM,
    certain M inner, certain M inner, certain M inner, certain M inner, left, right, i1, i2, i3]
  ring

/-- **The active set stays an interval**, and its length performs the walk `widthStep`. -/
theorem dkStep_interval (p : ℝ) (g : ℕ → ℝ) (a : ℤ) (w : ℕ) :
    dkStep p 1 (fun B => g B.card) (Ico a (a + w)) = widthStep p g w := by
  cases w with
  | zero => simp [widthStep]
  | succ w =>
    push_cast
    rw [dkStep_interval_succ, widthStep, ite_eq_right w.succ_ne_zero]
    have c : ∀ (b : ℤ) (n : ℕ), (Ico b (b + n)).card = n := fun b n => by simp
    have c1 : (Ico a (a + (w + 2))).card = w + 2 := by exact_mod_cast c a (w + 2)
    have c2 : (Ico a (a + (w + 1))).card = w + 1 := by exact_mod_cast c a (w + 1)
    have c3 : (Ico (a + 1) (a + (w + 2))).card = w + 1 := by
      rw [Int.card_Ico]
      omega
    have c4 : (Ico (a + 1) (a + (w + 1))).card = w := by
      rw [Int.card_Ico]
      omega
    rw [c1, c2, c3, c4, Nat.add_sub_cancel]
    ring

/-- Every step from an interval goes to one of at most four intervals, so that `dkStep` of two
functions that agree on intervals is the same there. -/
private theorem dkStep_interval_congr (p : ℝ) {f f' : Finset ℤ → ℝ}
    (h : ∀ (a : ℤ) (w : ℕ), f (Ico a (a + w)) = f' (Ico a (a + w))) (a : ℤ) (w : ℕ) :
    dkStep p 1 f (Ico a (a + w)) = dkStep p 1 f' (Ico a (a + w)) := by
  cases w with
  | zero => simpa using h a 0
  | succ w =>
    push_cast
    have h1 : f (Ico a (a + (w + 2))) = f' (Ico a (a + (w + 2))) := by exact_mod_cast h a (w + 2)
    have h2 : f (Ico a (a + (w + 1))) = f' (Ico a (a + (w + 1))) := by exact_mod_cast h a (w + 1)
    have h3 : f (Ico (a + 1) (a + (w + 2))) = f' (Ico (a + 1) (a + (w + 2))) := by
      have := h (a + 1) (w + 1)
      rwa [show (a + 1 + ((w + 1 : ℕ) : ℤ)) = a + (w + 2) by push_cast; ring] at this
    have h4 : f (Ico (a + 1) (a + (w + 1))) = f' (Ico (a + 1) (a + (w + 1))) := by
      have := h (a + 1) w
      rwa [show (a + 1 + (w : ℤ)) = a + (w + 1) by ring] at this
    rw [dkStep_interval_succ, dkStep_interval_succ, h1, h2, h3, h4]

/-- Survival from an interval is survival of the walk of its length. -/
theorem survivalUpTo_interval (p : ℝ) (n : ℕ) (a : ℤ) (w : ℕ) :
    survivalUpTo p 1 n (Ico a (a + w)) = (widthStep p)^[n] (fun m => if m = 0 then 0 else 1) w := by
  induction n generalizing a w with
  | zero =>
    have : (Ico a (a + w)).Nonempty ↔ w ≠ 0 := by
      rw [nonempty_Ico]
      omega
    simp only [survivalUpTo_zero, alive, this, ne_eq, ite_not, Function.iterate_zero, id_eq]
  | succ n ih =>
    rw [survivalUpTo_succ, Function.iterate_succ_apply', ← dkStep_interval p _ a w]
    refine dkStep_interval_congr p (fun b m => ?_) a w
    rw [ih, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

private theorem survivalUpTo_singleton (p : ℝ) (n : ℕ) (x : ℤ) :
    survivalUpTo p 1 n {x} = (widthStep p)^[n] (fun m => if m = 0 then 0 else 1) 1 := by
  rw [← survivalUpTo_interval p n x 1, Nat.cast_one]
  congr 1
  ext y
  simp only [mem_singleton, mem_Ico]
  omega

/-- The survival probability of an interval of the length `w`. -/
private noncomputable def widthSurvival (p : ℝ) (w : ℕ) : ℝ := survival p 1 (Ico 0 (0 + w))

private theorem widthSurvival_mem (h0 : 0 ≤ p) (h1 : p ≤ 1) (w : ℕ) :
    widthSurvival p w ∈ Set.Icc 0 1 := by
  have h := fun n => survivalUpTo_mem_Icc h0 h1 zero_le_one le_rfl n (Ico 0 (0 + (w : ℤ)))
  have t := tendsto_survivalUpTo h0 h1 zero_le_one le_rfl (Ico 0 (0 + (w : ℤ)))
  exact ⟨ge_of_tendsto' t fun n => (h n).1, le_of_tendsto' t fun n => (h n).2⟩

private theorem widthSurvival_zero : widthSurvival p 0 = 0 := by
  simp [widthSurvival, survival]

private theorem widthSurvival_one (p : ℝ) (x : ℤ) : survival p 1 {x} = widthSurvival p 1 := by
  unfold widthSurvival survival
  congr 1
  funext n
  rw [survivalUpTo_singleton, survivalUpTo_interval]

/-- The survival probability is harmonic for the walk. -/
private theorem widthSurvival_harmonic (h0 : 0 ≤ p) (h1 : p ≤ 1) (w : ℕ) :
    widthSurvival p (w + 1) = p ^ 2 * widthSurvival p (w + 2)
      + 2 * p * (1 - p) * widthSurvival p (w + 1) + (1 - p) ^ 2 * widthSurvival p w := by
  have t : ∀ v : ℕ, Tendsto (fun n => (widthStep p)^[n] (fun m => if m = 0 then 0 else 1) v) atTop
      (𝓝 (widthSurvival p v)) := fun v => by
    refine (tendsto_survivalUpTo h0 h1 zero_le_one le_rfl (Ico 0 (0 + (v : ℤ)))).congr fun n => ?_
    exact survivalUpTo_interval p n 0 v
  refine tendsto_nhds_unique ((t (w + 1)).comp (tendsto_add_atTop_nat 1)) ?_
  refine ((((t (w + 2)).const_mul (p ^ 2)).add ((t (w + 1)).const_mul (2 * p * (1 - p)))).add
    ((t w).const_mul ((1 - p) ^ 2))).congr fun n => ?_
  rw [Function.comp_apply, Function.iterate_succ_apply', widthStep, ite_eq_right w.succ_ne_zero,
    Nat.add_sub_cancel]

/-- The increments of the survival probability form a geometric sequence. -/
private theorem widthSurvival_increment (h0 : 0 ≤ p) (h1 : p ≤ 1) (w : ℕ) :
    p ^ 2 * (widthSurvival p (w + 2) - widthSurvival p (w + 1))
      = (1 - p) ^ 2 * (widthSurvival p (w + 1) - widthSurvival p w) := by
  linear_combination -(widthSurvival_harmonic h0 h1 w)

/-- **Compact directed percolation dies out for `p ≤ 1/2`**, also at `p = 1/2`. -/
theorem survival_singleton_of_le_half (h0 : 0 ≤ p) (h : p ≤ 1 / 2) (x : ℤ) :
    survival p 1 {x} = 0 := by
  have h1 : p ≤ 1 := h.trans (by norm_num)
  rw [widthSurvival_one]
  set s := widthSurvival p with hs
  have hs0 : s 0 = 0 := widthSurvival_zero
  have hmono : ∀ w, s w ≤ s (w + 1) := fun w =>
    survival_mono h0 h1 le_rfl le_rfl h1 le_rfl
      (Ico_subset_Ico_right (by push_cast; omega))
  -- the increments do not decrease
  have incr : ∀ w, s 1 ≤ s (w + 1) - s w := by
    intro w
    induction w with
    | zero => rw [hs0, sub_zero]
    | succ w ih =>
      refine ih.trans ?_
      have e := widthSurvival_increment h0 h1 w
      rw [← hs] at e
      rcases h0.eq_or_lt with rfl | hp
      · have : s (w + 1) - s w = 0 := by linear_combination -e
        rw [this]
        exact sub_nonneg.2 (hmono (w + 1))
      refine le_of_mul_le_mul_left ?_ (pow_pos hp 2)
      rw [e]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (by linarith) 2)
        (sub_nonneg.2 (hmono w))
  -- so the survival probability grows at least linearly, but it is at most one
  have lin : ∀ w : ℕ, w * s 1 ≤ s w := by
    intro w
    induction w with
    | zero => simp [hs0]
    | succ w ih =>
      push_cast
      linarith [incr w]
  refine le_antisymm ?_ (widthSurvival_mem h0 h1 1).1
  by_contra hc
  rw [not_le] at hc
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / s 1)
  rw [div_lt_iff₀ hc] at hn
  exact absurd ((lin n).trans (widthSurvival_mem h0 h1 n).2) (not_le.2 hn)

/-- **The survival probability for `p > 1/2`** is `1 - ((1-p)/p)²`. -/
theorem survival_singleton_of_half_lt (h : 1 / 2 < p) (h1 : p ≤ 1) (x : ℤ) :
    survival p 1 {x} = 1 - ((1 - p) / p) ^ 2 := by
  have hp : 0 < p := lt_trans (by norm_num) h
  have h0 := hp.le
  rw [widthSurvival_one]
  set r := ((1 - p) / p) ^ 2 with hr
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := by
    rw [hr, sq_lt_one_iff₀ (div_nonneg (sub_nonneg.2 h1) h0), div_lt_one hp]
    linarith
  have hpr : p ^ 2 * r = (1 - p) ^ 2 := by
    rw [hr, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')]
  set s := widthSurvival p with hs
  have hs0 : s 0 = 0 := widthSurvival_zero
  have incr : ∀ w, s (w + 1) - s w = r ^ w * s 1 := by
    intro w
    induction w with
    | zero => rw [hs0, pow_zero, one_mul, sub_zero]
    | succ w ih =>
      have e := widthSurvival_increment h0 h1 w
      rw [← hs, ← hpr, mul_assoc] at e
      rw [mul_left_cancel₀ (pow_ne_zero 2 hp.ne') e, ih, pow_succ]
      ring
  have sum : ∀ w, s w * (1 - r) = s 1 * (1 - r ^ w) := by
    intro w
    induction w with
    | zero => simp [hs0]
    | succ w ih =>
      rw [show s (w + 1) = s w + r ^ w * s 1 by linear_combination incr w, add_mul, ih, pow_succ]
      ring
  -- upper bound: the survival probability is at most one for all lengths
  have upper : s 1 ≤ 1 - r := by
    have t : Tendsto (fun w => s 1 * (1 - r ^ w)) atTop (𝓝 (s 1 * (1 - 0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_sub 1).const_mul (s 1)
    rw [sub_zero, mul_one] at t
    refine le_of_tendsto' t fun w => ?_
    rw [← sum w]
    exact mul_le_of_le_one_left (sub_nonneg.2 hr1.le) (widthSurvival_mem h0 h1 w).2
  -- lower bound: `1 - r ^ w` is harmonic and at most the indicator of being alive
  have lower : ∀ (n w : ℕ), 1 - r ^ w ≤ (widthStep p)^[n] (fun m => if m = 0 then 0 else 1) w := by
    intro n
    induction n with
    | zero =>
      intro w
      cases w with
      | zero => simp
      | succ w => simpa using pow_nonneg hr0 (w + 1)
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply', widthStep]
      cases w with
      | zero => simpa using ih 0
      | succ w =>
        rw [ite_eq_right w.succ_ne_zero, Nat.add_sub_cancel]
        have harm : 1 - r ^ (w + 1) = p ^ 2 * (1 - r ^ (w + 2))
            + 2 * p * (1 - p) * (1 - r ^ (w + 1)) + (1 - p) ^ 2 * (1 - r ^ w) := by
          linear_combination (r ^ (w + 1) - r ^ w) * hpr
        rw [harm]
        have h2 : 0 ≤ 2 * p * (1 - p) :=
          mul_nonneg (mul_nonneg zero_le_two h0) (sub_nonneg.2 h1)
        gcongr
        exacts [ih _, ih _, ih _]
  refine le_antisymm upper ?_
  have t := tendsto_survivalUpTo h0 h1 zero_le_one le_rfl (Ico 0 (0 + ((1 : ℕ) : ℤ)))
  refine ge_of_tendsto' t fun n => ?_
  rw [survivalUpTo_interval]
  simpa using lower n 1

/-- **The critical exponent `β = 1`**: just above `1/2` the survival probability grows like
`8 (p - 1/2)`. -/
theorem tendsto_survival_div (x : ℤ) :
    Tendsto (fun p => survival p 1 {x} / (p - 1 / 2)) (𝓝[>] (1 / 2)) (𝓝 8) := by
  have hc : ContinuousAt (fun p : ℝ => 2 / p ^ 2) (1 / 2) :=
    continuousAt_const.div (continuousAt_id.pow 2) (by norm_num)
  have t : Tendsto (fun p : ℝ => 2 / p ^ 2) (𝓝[>] (1 / 2)) (𝓝 8) := by
    have h := hc.tendsto
    norm_num at h ⊢
    exact h.mono_left nhdsWithin_le_nhds
  refine t.congr' ?_
  have hmem : Set.Ioc (1 / 2 : ℝ) 1 ∈ 𝓝[>] (1 / 2 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
  filter_upwards [hmem] with p hp
  have h0 : p ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hp.1).ne'
  have h1 : p - 1 / 2 ≠ 0 := sub_ne_zero.2 hp.1.ne'
  rw [survival_singleton_of_half_lt hp.1 hp.2, eq_div_iff h1]
  field_simp
  ring

/-- **At the critical point** the probability to survive until the time `n` is
`binom (2n+1) n / 4ⁿ`. -/
theorem survivalUpTo_half (n : ℕ) (x : ℤ) :
    survivalUpTo (1 / 2) 1 n {x} = ((2 * n + 1).choose n : ℝ) / 4 ^ n := by
  have h : widthStep (1 / 2) = lazyStep := by
    funext g w
    unfold widthStep lazyStep
    split_ifs
    · rfl
    · ring
  have hc : (n + 1).centralBinom = 2 * (2 * n + 1).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.mul_succ, Nat.choose_succ_succ',
      Nat.choose_symm_half]
    ring
  rw [survivalUpTo_singleton, h, iterate_lazyStep_survival_one, hc, pow_succ]
  push_cast
  ring

/-- **The exponent `δ = 1/2`**: the probability to survive until the time `n` at `p = 1/2` decays
like `2 / √(π n)`. -/
theorem tendsto_sqrt_mul_survivalUpTo_half (x : ℤ) :
    Tendsto (fun n : ℕ => √(Real.pi * n) * survivalUpTo (1 / 2) 1 n {x}) atTop (𝓝 2) := by
  have t := tendsto_sqrt_mul_centralBinom_div_four_pow.comp (tendsto_add_atTop_nat 1)
  have r : Tendsto (fun n : ℕ => √((n : ℝ) / (n + 1))) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).sqrt
  have h := (r.mul t).const_mul (1 / 2 * 4 / 4 * 4 : ℝ)
  have e : (1 / 2 * 4 / 4 * 4 : ℝ) * (1 * 1) = 2 := by norm_num
  rw [e] at h
  refine h.congr fun n => ?_
  have hc : (n + 1).centralBinom = 2 * (2 * n + 1).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.mul_succ, Nat.choose_succ_succ',
      Nat.choose_symm_half]
    ring
  have hs : √((n : ℝ) / (n + 1)) * √(Real.pi * ((n + 1 : ℕ) : ℝ)) = √(Real.pi * n) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  rw [survivalUpTo_half, Function.comp_apply, hc, ← hs, pow_succ]
  push_cast
  ring

end PhysicsMath.StatisticalMechanics.DirectedPercolation
