module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Measurement

/-!
# Szilard's engine: `log 2 / β` of work from one bit

A particle is in the left or the right half of a box, both of energy `0`. An error-free measurement
tells which. The other half is then raised to the energy `u`, which costs nothing because it is
empty, and lowered again to `0` in `n` steps, the particle relaxing to equilibrium after each. The
energies at the end are those at the start. With `u = √n` and `n → ∞` the mean work done on the
particle tends to `-log 2 / β`: all the information `I = log 2` is turned into work, as much as the
second law with feedback allows.

## Physical assumptions
Those of `FluctuationTheorems`: the Markov property, a canonical initial distribution and jumps
that leave the canonical distribution invariant. Here each jump relaxes completely.

## Main results
- `expect_work_szilard`: the work of the protocol with `n` steps
- `tendsto_expect_work_szilard`: **the work tends to `-log 2 / β`**
- `expect_information_szilard`: the measurement gains `log 2`

## References
- L. Szilard, *Über die Entropieverminderung in einem thermodynamischen System bei Eingriffen
  intelligenter Wesen*, Z. Physik **53**, 840 (1929)
- J. M. R. Parrondo, J. M. Horowitz, T. Sagawa, *Thermodynamics of information*, Nature Physics
  **11**, 131 (2015)
-/

@[expose] public section

open Real Filter

namespace PhysicsMath.StatisticalMechanics.InformationThermodynamics

open Canonical FluctuationTheorems

/-- The probability `e^{-βu} / (1 + e^{-βu})` of the upper of two levels with the distance `u`. -/
private noncomputable def upper (β u : ℝ) : ℝ := exp (-β * u) / (1 + exp (-β * u))

/-- `log (1 + e^{-βu})`, `-β` times the free energy of the two levels. -/
private noncomputable def logZ (β u : ℝ) : ℝ := log (1 + exp (-β * u))

/-- The free energy is convex: the tangent inequality. -/
private theorem upper_mul_le (β a b : ℝ) : upper β a * (β * (a - b)) ≤ logZ β b - logZ β a := by
  have ha : (0 : ℝ) < 1 + exp (-β * a) := by positivity
  have hb : (0 : ℝ) < 1 + exp (-β * b) := by positivity
  have ht0 : 0 ≤ upper β a := div_nonneg (exp_pos _).le ha.le
  have ht1 : 0 ≤ 1 - upper β a := by
    rw [upper, sub_nonneg, div_le_one ha]
    linarith
  have h := convexOn_exp.2 (Set.mem_univ (β * (a - b))) (Set.mem_univ (0 : ℝ)) ht0 ht1
    (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  have he : exp (-β * a) * exp (β * (a - b)) = exp (-β * b) := by
    rw [← exp_add]
    congr 1
    ring
  have hr : upper β a * exp (β * (a - b)) + (1 - upper β a)
      = (1 + exp (-β * b)) / (1 + exp (-β * a)) := by
    have hne := ha.ne'
    rw [upper, ← he]
    field_simp
    ring
  rw [hr] at h
  have := log_le_log (exp_pos _) h
  rwa [log_exp, log_div hb.ne' ha.ne'] at this

/-- The error-free measurement of the half in which the particle is. -/
def szilardMeasurement (x m : Fin 2) : ℝ := if x = m then 1 else 0

/-- The energies of the protocol with `n + 1` steps for the outcome `m`: both halves have the energy
`0` at the start; after the measurement the half without the particle has the energy `u`, lowered in
`n` equal steps back to `0`. -/
noncomputable def szilardEnergy (u : ℝ) (n : ℕ) (m : Fin 2) (j : Fin (n + 2)) (x : Fin 2) : ℝ :=
  if j = 0 ∨ x = m then 0 else u * ((n + 1 - j.val) / n)

/-- After each change of the energies the particle relaxes completely. -/
noncomputable def szilardJumps (β u : ℝ) (n : ℕ) (m : Fin 2) (k : Fin (n + 1)) (_ y : Fin 2) : ℝ :=
  canonical (szilardEnergy u n m k.succ) β y

/-- The protocol is a cycle: it ends with the energies with which it started. -/
theorem szilardEnergy_last (u : ℝ) (n : ℕ) (m : Fin 2) :
    szilardEnergy u n m (Fin.last (n + 1)) = szilardEnergy u n m 0 := by
  funext x
  simp [szilardEnergy, Fin.val_last]

/-- The jumps are transition matrices. -/
theorem isTransitionMatrix_szilardJumps (β u : ℝ) (n : ℕ) (m : Fin 2) (k : Fin (n + 1)) :
    IsTransitionMatrix (szilardJumps β u n m k) :=
  ⟨fun _ _ => (canonical_pos _ _ _).le, fun _ => sum_canonical _ _⟩

/-- The jumps leave the canonical distribution of the current energies invariant. -/
theorem isStationary_szilardJumps (β u : ℝ) (n : ℕ) (m : Fin 2) (k : Fin (n + 1)) :
    IsStationary (szilardEnergy u n m k.succ) β (szilardJumps β u n m k) := fun y => by
  simp only [szilardJumps, ← Finset.sum_mul, sum_canonical, one_mul]

private theorem canonical_zero (β : ℝ) (x : Fin 2) : canonical (fun _ : Fin 2 => (0 : ℝ)) β x
    = 1 / 2 := by
  simp [canonical, partitionFunction]

private theorem szilardEnergy_zero (u : ℝ) (n : ℕ) (m : Fin 2) :
    szilardEnergy u n m 0 = fun _ => 0 := by
  funext x
  simp [szilardEnergy]

/-- The level of the empty half during the step `j + 1`. -/
private noncomputable def level (u : ℝ) (n j : ℕ) : ℝ := u * ((n - j) / n)

private theorem szilardEnergy_succ (u : ℝ) (n : ℕ) (m : Fin 2) (j : Fin (n + 1)) (x : Fin 2) :
    szilardEnergy u n m j.succ x = if x = m then 0 else level u n j.val := by
  simp only [szilardEnergy, Fin.succ_ne_zero, false_or, level, Fin.val_succ]
  push_cast
  ring_nf

private theorem canonical_other (β u : ℝ) (n : ℕ) (m x : Fin 2) (j : Fin (n + 1)) (hx : x ≠ m) :
    canonical (szilardEnergy u n m j.succ) β x = upper β (level u n j.val) := by
  have hZ : partitionFunction (szilardEnergy u n m j.succ) β
      = 1 + exp (-β * level u n j.val) := by
    rw [partitionFunction, Fin.sum_univ_two]
    simp only [szilardEnergy_succ]
    fin_cases m <;> simp [add_comm]
  rw [canonical, hZ, szilardEnergy_succ, ite_eq_right hx, upper]

private theorem sum_two_other (m : Fin 2) (f : Fin 2 → ℝ) (c : ℝ) (hm : f m = 0)
    (ho : ∀ x, x ≠ m → f x = c) : ∑ x, f x = c := by
  rw [Finset.sum_eq_single_of_mem (s := Finset.univ) (f := f)
    (if m = 0 then 1 else 0) (Finset.mem_univ _)]
  · exact ho _ (by fin_cases m <;> simp)
  · intro x _ hx
    have : x = m := by
      fin_cases m <;> fin_cases x <;> simp_all
    rw [this, hm]

/-- The mean work for one outcome. -/
private theorem work_outcome (β u : ℝ) (n : ℕ) (m : Fin 2) :
    ∑ x : Fin (n + 2) → Fin 2,
        feedbackProb (canonical (fun _ => 0) β) szilardMeasurement (szilardJumps β u n) (m, x)
          * work (szilardEnergy u n m) x
      = 1 / 2 * ∑ j : Fin n,
          upper β (level u n j.val) * (level u n (j.val + 1) - level u n j.val) := by
  set q : Fin 2 → ℝ := fun x => canonical (fun _ => 0) β x * szilardMeasurement x m with hq
  set M := szilardJumps β u n m with hM
  have hstoch : ∀ k, IsTransitionMatrix (M k) := fun k => isTransitionMatrix_szilardJumps _ _ _ _ _
  have hstep : ∀ k : Fin (n + 1),
      ∑ x, pathProb q M x * (szilardEnergy u n m k.succ (x k.castSucc)
          - szilardEnergy u n m k.castSucc (x k.castSucc))
        = ∑ a, evolve q M k.castSucc a
          * (szilardEnergy u n m k.succ a - szilardEnergy u n m k.castSucc a) := fun k => by
    rw [sum_pathProb_mul_step hstoch q k fun a _ =>
      szilardEnergy u n m k.succ a - szilardEnergy u n m k.castSucc a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, (hstoch k).sum_row, mul_one]
  have hsum : ∑ a, q a = 1 / 2 := by
    simp only [hq, canonical_zero, szilardMeasurement, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have htot : ∀ k : Fin (n + 1), ∑ a, evolve q M k.castSucc a = 1 / 2 := by
    intro k
    suffices ∀ i, ∑ a, evolve q M i a = 1 / 2 from this _
    intro i
    induction i using Fin.induction with
    | zero => exact hsum
    | succ j ih => rw [evolve_succ, sum_push (hstoch j), ih]
  have hrelax : ∀ (j : Fin n) (a : Fin 2), evolve q M j.succ.castSucc a
      = 1 / 2 * canonical (szilardEnergy u n m j.castSucc.succ) β a := fun j a => by
    rw [← Fin.succ_castSucc, evolve_succ, push]
    simp only [hM, szilardJumps]
    rw [← Finset.sum_mul, ← hM, htot]
  have h0 : ∑ a, evolve q M (Fin.castSucc 0) a
      * (szilardEnergy u n m (Fin.succ 0) a - szilardEnergy u n m (Fin.castSucc 0) a) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Fin.castSucc_zero, evolve_zero, szilardEnergy_succ, szilardEnergy_zero]
    by_cases ha : a = m
    · simp [ha]
    · simp [hq, szilardMeasurement, ha]
  have hj : ∀ j : Fin n, ∑ a, evolve q M j.succ.castSucc a
        * (szilardEnergy u n m j.succ.succ a - szilardEnergy u n m j.succ.castSucc a)
      = 1 / 2 * (upper β (level u n j.val) * (level u n (j.val + 1) - level u n j.val)) :=
    fun j => by
      refine sum_two_other m _ _ ?_ fun a ha => ?_
      · rw [← Fin.succ_castSucc, szilardEnergy_succ, szilardEnergy_succ, ite_eq_left rfl,
          ite_eq_left rfl, sub_self, mul_zero]
      · rw [hrelax, canonical_other β u n m a j.castSucc ha, ← Fin.succ_castSucc,
          szilardEnergy_succ, szilardEnergy_succ, ite_eq_right ha, ite_eq_right ha,
          Fin.val_succ, Fin.val_castSucc]
        ring
  have hw : ∀ x : Fin (n + 2) → Fin 2,
      feedbackProb (canonical (fun _ => 0) β) szilardMeasurement (szilardJumps β u n) (m, x)
          * work (szilardEnergy u n m) x
        = ∑ k : Fin (n + 1), pathProb q M x * (szilardEnergy u n m k.succ (x k.castSucc)
          - szilardEnergy u n m k.castSucc (x k.castSucc)) := fun x => by
    rw [work, Finset.mul_sum]
    rfl
  simp only [hw]
  rw [Finset.sum_comm]
  simp only [hstep]
  rw [Fin.sum_univ_succ, h0, zero_add]
  simp only [hj, ← Finset.mul_sum]

/-- **The work of Szilard's engine** with `n + 1` steps. -/
theorem expect_work_szilard (β u : ℝ) (n : ℕ) :
    expect (feedbackProb (canonical (fun _ => 0) β) szilardMeasurement (szilardJumps β u n))
        (fun s => work (szilardEnergy u n s.1) s.2)
      = ∑ j : Fin n, exp (-β * (u * ((n - j.val) / n))) / (1 + exp (-β * (u * ((n - j.val) / n))))
          * -(u / n) := by
  have hd : ∀ j : Fin n, level u n (j.val + 1) - level u n j.val = -(u / n) := fun j => by
    simp only [level]
    push_cast
    ring
  rw [expect, Fintype.sum_prod_type]
  simp only [work_outcome, Fin.sum_univ_two, hd]
  rw [← two_mul, ← mul_assoc, mul_one_div_cancel (two_ne_zero' ℝ), one_mul]
  rfl

/-- The work differs from the free energy of the isothermal expansion by at most `u / n`. -/
private theorem work_bounds {β u : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) {n : ℕ} (hn : 0 < n) :
    let W := ∑ j : Fin n, upper β (level u n j.val) * -(u / n)
    (logZ β u - log 2) / β ≤ W ∧ W ≤ (logZ β u - log 2) / β + u / n := by
  intro W
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hΔ : ∀ j : ℕ, level u n j - level u n (j + 1) = u / n := fun j => by
    simp only [level]
    push_cast
    ring
  have h0 : level u n 0 = u := by
    rw [level, Nat.cast_zero, sub_zero, div_self hn', mul_one]
  have hlast : level u n n = 0 := by rw [level, sub_self, zero_div, mul_zero]
  have htel : ∑ j : Fin n, (logZ β (level u n (j.val + 1)) - logZ β (level u n j.val))
      = log 2 - logZ β u := by
    rw [Fin.sum_univ_eq_sum_range fun j => logZ β (level u n (j + 1)) - logZ β (level u n j),
      Finset.sum_range_sub fun j => logZ β (level u n j), h0, hlast]
    simp only [logZ, mul_zero, exp_zero]
    norm_num
  have hlow : ∑ j : Fin n, upper β (level u n j.val) * (β * (u / n)) ≤ log 2 - logZ β u := by
    rw [← htel]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← hΔ j.val]
    exact upper_mul_le β _ _
  have hhigh : log 2 - logZ β u
      ≤ ∑ j : Fin n, upper β (level u n (j.val + 1)) * (β * (u / n)) := by
    rw [← htel]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := upper_mul_le β (level u n (j.val + 1)) (level u n j.val)
    have e : level u n (j.val + 1) - level u n j.val = -(u / n) := by
      rw [← hΔ j.val]
      ring
    rw [e, mul_neg, mul_neg] at h
    linarith
  have hshift : ∑ j : Fin n, upper β (level u n (j.val + 1))
      = (∑ j : Fin n, upper β (level u n j.val)) + (upper β 0 - upper β u) := by
    have h : ∑ j : Fin n, (upper β (level u n (j.val + 1)) - upper β (level u n j.val))
        = upper β 0 - upper β u := by
      rw [Fin.sum_univ_eq_sum_range fun j =>
          upper β (level u n (j + 1)) - upper β (level u n j),
        Finset.sum_range_sub fun j => upper β (level u n j), h0, hlast]
    rw [Finset.sum_sub_distrib] at h
    linarith
  have hW : W = -(∑ j : Fin n, upper β (level u n j.val)) * (u / n) := by
    simp only [W, ← Finset.sum_mul]
    ring
  rw [← Finset.sum_mul] at hlow hhigh
  rw [hshift] at hhigh
  have h1 : upper β 0 - upper β u ≤ 1 := by
    have h2 : upper β 0 ≤ 1 := by
      rw [upper, div_le_one (by positivity)]
      linarith
    have h3 : 0 ≤ upper β u := div_nonneg (exp_pos _).le (by positivity)
    linarith
  have h4 : (upper β 0 - upper β u) * (β * (u / n)) ≤ 1 * (β * (u / n)) :=
    mul_le_mul_of_nonneg_right h1 (mul_nonneg hβ.le (div_nonneg hu (Nat.cast_nonneg _)))
  rw [add_mul] at hhigh
  constructor
  · rw [div_le_iff₀ hβ, hW]
    linarith
  · rw [div_add' _ _ _ hβ.ne', le_div_iff₀ hβ, hW]
    linarith

/-- **Szilard's engine**: with the level `u = √n` and `n → ∞` the mean work done on the particle
tends to `-log 2 / β`, that is, the work `log 2 / β` is extracted from one bit. -/
theorem tendsto_expect_work_szilard {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => expect
        (feedbackProb (canonical (fun _ => 0) β) szilardMeasurement (szilardJumps β (√n) n))
        (fun s => work (szilardEnergy (√n) n s.1) s.2))
      atTop (nhds (-log 2 / β)) := by
  have hsqrt : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => (logZ β (√n) - log 2) / β) atTop (nhds (-log 2 / β)) := by
    have h1 : Tendsto (fun n : ℕ => exp (-β * √(n : ℝ))) atTop (nhds 0) :=
      tendsto_exp_atBot.comp (hsqrt.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ))
    have h2 := (((h1.const_add 1).log (by norm_num)).sub_const (log 2)).div_const β
    rwa [add_zero, log_one, zero_sub] at h2
  have herr : Tendsto (fun n : ℕ => √(n : ℝ) / n) atTop (nhds 0) := by
    refine (tendsto_inv_atTop_zero.comp hsqrt).congr fun n => ?_
    rw [Function.comp_apply, sqrt_div_self]
  have hupper := hlog.add herr
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [expect_work_szilard]
    exact (work_bounds hβ (sqrt_nonneg _) hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [expect_work_szilard]
    exact (work_bounds hβ (sqrt_nonneg _) hn).2

/-- The measurement gains the information `log 2`. -/
theorem expect_information_szilard (β u : ℝ) (n : ℕ) :
    expect (feedbackProb (canonical (fun _ => 0) β) szilardMeasurement (szilardJumps β u n))
        (fun s => information (canonical (fun _ => 0) β) szilardMeasurement (s.2 0) s.1)
      = log 2 := by
  rw [expect_information_eq (fun m k => isTransitionMatrix_szilardJumps β u n m k)]
  have h : ∀ m : Fin 2, outcomeProb (canonical (fun _ => 0) β) szilardMeasurement m = 1 / 2 :=
    fun m => by
      simp only [outcomeProb, canonical_zero, szilardMeasurement, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [information, h, canonical_zero, szilardMeasurement, Fin.sum_univ_two]
  norm_num
  ring

end PhysicsMath.StatisticalMechanics.InformationThermodynamics
