module

public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Jarzynski

/-!
# Feedback control: Maxwell's demon and the Sagawa–Ueda equality

At the start the microstate is measured. The outcome `m : μ` occurs with probability `c x m` if the
microstate is `x`. The protocol `E m` and the jump matrices `M m` depend on the outcome. The initial
energy function `E₀` does not. A sample is a pair of an outcome and a trajectory.

## Physical assumptions
- Markov property, `StartsInEquilibrium` and `IsStationary` in every step of every protocol.
- The measurement does not disturb the microstate, and the later jumps do not depend on the outcome
  except through the protocol. Both are part of the definition of `feedbackProb`.

## Main definitions
- `outcomeProb`: the probability `p m` of an outcome
- `information`: the pointwise mutual information `I = log (c x m / p m)`

## Main results
- `sagawa_ueda`: `⟨exp (-β (W - ΔF) - I)⟩ = 1` if all error probabilities are positive
- `sagawa_ueda_le`: `≤ 1` in general. Without the positivity assumption equality can fail, as for an
  error-free measurement (`Examples/TwoState.lean`)
- `expect_work_ge_of_feedback`: `⟨W⟩ ≥ ⟨ΔF⟩ - ⟨I⟩ / β`
- `expect_information_nonneg`: the mutual information `⟨I⟩` is nonnegative

## References
- T. Sagawa, M. Ueda, *Generalized Jarzynski equality under nonequilibrium feedback control*,
  Phys. Rev. Lett. **104**, 090602 (2010)
- Y. Murashita, K. Funo, M. Ueda, *Nonequilibrium equalities in absolutely irreversible processes*,
  Phys. Rev. E **90**, 042110 (2014)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems

open Canonical

variable {ι μ : Type*} [Fintype ι] [Fintype μ] {N : ℕ}

/-- The probability `p m = ∑ p x c x m` of the measurement outcome `m`. -/
def outcomeProb (p : ι → ℝ) (c : ι → μ → ℝ) (m : μ) : ℝ :=
  ∑ x, p x * c x m

/-- The pointwise mutual information `I = log (c x m / p m)` between the microstate `x` and the
outcome `m`. -/
noncomputable def information (p : ι → ℝ) (c : ι → μ → ℝ) (x : ι) (m : μ) : ℝ :=
  log (c x m / outcomeProb p c m)

/-- The probability of the outcome `s.1` together with the trajectory `s.2`: the initial microstate
is drawn from `p`, it is measured, and the system then follows the protocol of the outcome. -/
def feedbackProb (p : ι → ℝ) (c : ι → μ → ℝ) (M : μ → Fin N → ι → ι → ℝ)
    (s : μ × (Fin (N + 1) → ι)) : ℝ :=
  pathProb (fun x => p x * c x s.1) (M s.1) s.2

variable {p : ι → ℝ} {c : ι → μ → ℝ} {M : μ → Fin N → ι → ι → ℝ}

/-- The joint probabilities form a probability distribution. `c` is a transition matrix from
microstates to outcomes: nonnegative and normalized. -/
theorem isDistribution_feedbackProb (hp : IsDistribution p) (hc : ∀ x m, 0 ≤ c x m)
    (hc₁ : ∀ x, ∑ m, c x m = 1) (hM : ∀ m k, IsTransitionMatrix (M m k)) :
    IsDistribution (feedbackProb p c M) := by
  refine ⟨fun s => pathProb_nonneg (fun x => mul_nonneg (hp.nonneg x) (hc x s.1))
    (fun k => (hM s.1 k).nonneg) s.2, ?_⟩
  simp only [Fintype.sum_prod_type, feedbackProb, sum_pathProb (hM _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hc₁, mul_one, hp.sum_eq_one]

variable [Nonempty ι] {E₀ : ι → ℝ} {E : μ → Fin (N + 1) → ι → ℝ} {β : ℝ}

omit [Fintype μ] in
/-- The exponential average for one outcome, restricted to the microstates that can produce it. -/
private theorem sum_outcome (hβ : β ≠ 0) (h₀ : StartsInEquilibrium E₀ β p)
    (hE : ∀ m, E m 0 = E₀) (hc : ∀ x m, 0 ≤ c x m)
    (hstoch : ∀ m k, IsTransitionMatrix (M m k))
    (hM : ∀ m k, IsStationary (E m k.succ) β (M m k)) (m : μ) :
    ∑ x, feedbackProb p c M (m, x)
        * exp (-(β * (work (E m) x - freeEnergyDiff (E m) β)) - information p c (x 0) m)
      ≤ outcomeProb p c m ∧
    ((∀ x, 0 < c x m) → ∑ x, feedbackProb p c M (m, x)
        * exp (-(β * (work (E m) x - freeEnergyDiff (E m) β)) - information p c (x 0) m)
      = outcomeProb p c m) := by
  have hp : ∀ x, 0 < p x := fun x => by rw [h₀]; exact canonical_pos _ _ _
  have hpm : 0 ≤ outcomeProb p c m :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hp x).le (hc x m)
  -- The same average without measurement is one, by Jarzynski's equality.
  have hj : ∑ x, pathProb p (M m) x
      * exp (-(β * (work (E m) x - freeEnergyDiff (E m) β))) = 1 :=
    expect_exp_neg_dissipation hβ (show StartsInEquilibrium (E m 0) β p by rw [hE]; exact h₀)
      (hM m)
  have hrhs : outcomeProb p c m = ∑ x, outcomeProb p c m
      * (pathProb p (M m) x * exp (-(β * (work (E m) x - freeEnergyDiff (E m) β)))) := by
    rw [← Finset.mul_sum, hj, mul_one]
  have hterm : ∀ x : Fin (N + 1) → ι, 0 < c (x 0) m → feedbackProb p c M (m, x)
        * exp (-(β * (work (E m) x - freeEnergyDiff (E m) β)) - information p c (x 0) m)
      = outcomeProb p c m
        * (pathProb p (M m) x * exp (-(β * (work (E m) x - freeEnergyDiff (E m) β)))) := by
    intro x hx
    have hpos : 0 < outcomeProb p c m :=
      Finset.sum_pos' (fun a _ => mul_nonneg (hp a).le (hc a m))
        ⟨x 0, Finset.mem_univ _, mul_pos (hp _) hx⟩
    rw [exp_sub, information, exp_log (div_pos hx hpos), feedbackProb, pathProb, pathProb]
    field_simp
  refine ⟨?_, fun hpos => ?_⟩
  · refine le_of_le_of_eq (Finset.sum_le_sum fun x _ => ?_) hrhs.symm
    rcases (hc (x 0) m).eq_or_lt with hx | hx
    · have : feedbackProb p c M (m, x) = 0 := by simp [feedbackProb, pathProb, ← hx]
      rw [this, zero_mul]
      exact mul_nonneg hpm (mul_nonneg
        (pathProb_nonneg (fun a => (hp a).le) (fun k => (hstoch m k).nonneg) x) (exp_pos _).le)
    · exact (hterm x hx).le
  · exact (Finset.sum_congr rfl fun x _ => hterm x (hpos _)).trans hrhs.symm

omit [Nonempty ι] in
private theorem sum_outcomeProb (hp : ∑ x, p x = 1) (hc₁ : ∀ x, ∑ m, c x m = 1) :
    ∑ m, outcomeProb p c m = 1 := by
  simp only [outcomeProb]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hc₁, mul_one, hp]

/-- **Sagawa–Ueda equality**: `⟨exp (-β (W - ΔF) - I)⟩ = 1`, if every outcome is possible in every
microstate. -/
theorem sagawa_ueda (hβ : β ≠ 0) (h₀ : StartsInEquilibrium E₀ β p) (hE : ∀ m, E m 0 = E₀)
    (hc : ∀ x m, 0 < c x m) (hc₁ : ∀ x, ∑ m, c x m = 1)
    (hstoch : ∀ m k, IsTransitionMatrix (M m k))
    (hM : ∀ m k, IsStationary (E m k.succ) β (M m k)) :
    expect (feedbackProb p c M) (fun s =>
      exp (-(β * (work (E s.1) s.2 - freeEnergyDiff (E s.1) β)) - information p c (s.2 0) s.1))
      = 1 := by
  rw [expect, Fintype.sum_prod_type,
    ← sum_outcomeProb (p := p) (c := c) (by rw [h₀, sum_canonical]) hc₁]
  exact Finset.sum_congr rfl fun m _ =>
    (sum_outcome hβ h₀ hE (fun x m => (hc x m).le) hstoch hM m).2 fun x => hc x m

/-- In general `⟨exp (-β (W - ΔF) - I)⟩ ≤ 1`. -/
theorem sagawa_ueda_le (hβ : β ≠ 0) (h₀ : StartsInEquilibrium E₀ β p) (hE : ∀ m, E m 0 = E₀)
    (hc : ∀ x m, 0 ≤ c x m) (hc₁ : ∀ x, ∑ m, c x m = 1)
    (hstoch : ∀ m k, IsTransitionMatrix (M m k))
    (hM : ∀ m k, IsStationary (E m k.succ) β (M m k)) :
    expect (feedbackProb p c M) (fun s =>
      exp (-(β * (work (E s.1) s.2 - freeEnergyDiff (E s.1) β)) - information p c (s.2 0) s.1))
      ≤ 1 := by
  rw [expect, Fintype.sum_prod_type,
    ← sum_outcomeProb (p := p) (c := c) (by rw [h₀, sum_canonical]) hc₁]
  exact Finset.sum_le_sum fun m _ => (sum_outcome hβ h₀ hE hc hstoch hM m).1

/-- **Second law with feedback**: `⟨W⟩ ≥ ⟨ΔF⟩ - ⟨I⟩ / β`. Information allows extracting work beyond
the free energy difference, but no more than `⟨I⟩ / β`. -/
theorem expect_work_ge_of_feedback (hβ : 0 < β) (h₀ : StartsInEquilibrium E₀ β p)
    (hE : ∀ m, E m 0 = E₀) (hc : ∀ x m, 0 ≤ c x m) (hc₁ : ∀ x, ∑ m, c x m = 1)
    (hstoch : ∀ m k, IsTransitionMatrix (M m k))
    (hM : ∀ m k, IsStationary (E m k.succ) β (M m k)) :
    expect (feedbackProb p c M) (fun s => freeEnergyDiff (E s.1) β)
        - expect (feedbackProb p c M) (fun s => information p c (s.2 0) s.1) / β
      ≤ expect (feedbackProb p c M) (fun s => work (E s.1) s.2) := by
  have hp : IsDistribution p := h₀ ▸ isDistribution_canonical _ _
  have hP := isDistribution_feedbackProb hp hc hc₁ hstoch
  have h := expect_nonneg_of_expect_exp_neg_le_one hP
    (Y := fun s => β * (work (E s.1) s.2 - freeEnergyDiff (E s.1) β) + information p c (s.2 0) s.1)
    (by simpa only [neg_add'] using sagawa_ueda_le hβ.ne' h₀ hE hc hc₁ hstoch hM)
  have hsplit : ∀ s, feedbackProb p c M s
        * (β * (work (E s.1) s.2 - freeEnergyDiff (E s.1) β) + information p c (s.2 0) s.1)
      = β * (feedbackProb p c M s * work (E s.1) s.2)
        - β * (feedbackProb p c M s * freeEnergyDiff (E s.1) β)
        + feedbackProb p c M s * information p c (s.2 0) s.1 := fun s => by ring
  simp only [expect, hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  simp only [expect]
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hβ]
  linarith

omit [Nonempty ι] in
/-- `⟨I⟩` is the mutual information `∑ p x c x m log (c x m / p m)` of microstate and outcome. -/
theorem expect_information_eq (hstoch : ∀ m k, IsTransitionMatrix (M m k)) (p : ι → ℝ)
    (c : ι → μ → ℝ) :
    expect (feedbackProb p c M) (fun s => information p c (s.2 0) s.1)
      = ∑ m, ∑ x, p x * c x m * information p c x m := by
  rw [expect, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : ∀ x, feedbackProb p c M (m, x) * information p c (x 0) m
      = pathProb (fun a => p a * c a m * information p c a m) (M m) x := fun x => by
    simp only [feedbackProb, pathProb]; ring
  simp only [h]
  exact sum_pathProb (hstoch m) _

omit [Nonempty ι] in
/-- The mutual information between microstate and outcome is nonnegative. -/
theorem expect_information_nonneg (hp : IsDistribution p) (hc : ∀ x m, 0 ≤ c x m)
    (hc₁ : ∀ x, ∑ m, c x m = 1) (hstoch : ∀ m k, IsTransitionMatrix (M m k)) :
    0 ≤ expect (feedbackProb p c M) (fun s => information p c (s.2 0) s.1) := by
  have hP := isDistribution_feedbackProb hp hc hc₁ hstoch
  refine expect_nonneg_of_expect_exp_neg_le_one hP ?_
  have hpm : ∀ m, 0 ≤ outcomeProb p c m := fun m =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hp.nonneg x) (hc x m)
  rw [expect, Fintype.sum_prod_type, ← sum_outcomeProb hp.sum_eq_one hc₁]
  refine Finset.sum_le_sum fun m _ => ?_
  have hrhs : outcomeProb p c m = ∑ x, pathProb (fun a => p a * outcomeProb p c m) (M m) x := by
    rw [sum_pathProb (hstoch m), ← Finset.sum_mul, hp.sum_eq_one, one_mul]
  rw [hrhs]
  refine Finset.sum_le_sum fun x _ => ?_
  have hnonneg : 0 ≤ pathProb (fun a => p a * outcomeProb p c m) (M m) x :=
    pathProb_nonneg (fun a => mul_nonneg (hp.nonneg a) (hpm m)) (fun k => (hstoch m k).nonneg) x
  rcases eq_or_ne (p (x 0) * c (x 0) m) 0 with h | h
  · have : feedbackProb p c M (m, x) = 0 := by simp only [feedbackProb, pathProb, h, zero_mul]
    rwa [this, zero_mul]
  have hcx : 0 < c (x 0) m := (hc _ _).lt_of_ne' (right_ne_zero_of_mul h)
  have hpos : 0 < outcomeProb p c m :=
    Finset.sum_pos' (fun a _ => mul_nonneg (hp.nonneg a) (hc a m))
      ⟨x 0, Finset.mem_univ _, ((mul_nonneg (hp.nonneg _) hcx.le).lt_of_ne' h)⟩
  refine le_of_eq ?_
  rw [exp_neg, information, exp_log (div_pos hcx hpos), feedbackProb, pathProb, pathProb]
  field_simp

end PhysicsMath.StatisticalMechanics.FluctuationTheorems
