module

public import PhysicsMath.StatisticalMechanics.ActiveMatter.CycleCurrent
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary

/-!
# Parrondo's paradox: two fair games that win together

A player gains or loses `1` in every step. In the game A the chance to win is `1/2`. In the game B
it is `1/10` when the capital is divisible by `3` and `3/4` otherwise. Both games are fair, but a
player who chooses A or B at random in every step, each with the chance `1/2`, wins on average.
Lowering all chances by `ε = 1/200` makes both games losing, and the mixture still wins. It is a
discrete-time version of the flashing ratchet.

The capital modulo `3` is a Markov chain on a ring of three states. Its mean gain per step in the
stationary state is three times the current across a bond, so it has the sign of
`∏ p - ∏ (1 - p)`.

## Physical assumptions
None: a statement about Markov chains. The games are the model.

## Main definitions
- `gameRates`: the ring with the chances `p` to win
- `meanGain`: the mean gain per step, `∑ i, π i (2 p i - 1)`
- `gameB`, `mixedGame`

## Main results
- `meanGain_pos_iff`: the sign of the mean gain
- `meanGain_games`: the games A and B are fair, the mixture gains `18/709` per step
- `meanGain_games_lowered`: with `ε = 1/200` both lose and the mixture gains `223/14200`

## References
- G. P. Harmer, D. Abbott, *Losing strategies can win by Parrondo's paradox*, Nature **402**, 864
  (1999)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open StochasticThermodynamics Canonical

variable {p π : ZMod 3 → ℝ}

/-- The rates of the chain of the capital modulo `3`: up with the chance `p i` and down with
`1 - p i`. The rates of leaving a state add up to `1`, so that one unit of time is one step of the
game (`stepMatrix` with the clock rate `1`), and a stationary distribution of the master equation
is one of the discrete chain. -/
def gameRates (p : ZMod 3 → ℝ) : ZMod 3 → ZMod 3 → ℝ := cycleRates p fun i => 1 - p i

/-- The mean gain per step when the capital modulo `3` has the distribution `π`. -/
def meanGain (p π : ZMod 3 → ℝ) : ℝ := ∑ i, π i * (2 * p i - 1)

private theorem sum_three (f : ZMod 3 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f

private theorem prod_three (f : ZMod 3 → ℝ) : ∏ i, f i = f 0 * f 1 * f 2 := Fin.prod_univ_three f

private theorem forall_three {q : ZMod 3 → Prop} (h0 : q 0) (h1 : q 1) (h2 : q 2) : ∀ i, q i :=
  fun i => by
    fin_cases i
    exacts [h0, h1, h2]

/-- A stationary distribution of the chain satisfies `π j = π (j-1) p (j-1) + π (j+1) (1 -
p (j+1))`. -/
theorem stationary_gameRates_iff :
    IsStationaryDistribution (gameRates p) π
      ↔ ∀ j, π j = π (j - 1) * p (j - 1) + π (j + 1) * (1 - p (j + 1)) := by
  refine forall_congr' fun j => ?_
  rw [gameRates, masterRHS_cycleRates, cycleCurrent, cycleCurrent, sub_add_cancel]
  constructor <;> intro h <;> linear_combination -h

/-- In a stationary state the mean gain per step is three times the current across a bond. -/
theorem meanGain_eq_current (h : IsStationaryDistribution (gameRates p) π) (i : ZMod 3) :
    meanGain p π = 3 * cycleCurrent p (fun j => 1 - p j) π i := by
  have hc := fun j => cycleCurrent_eq_of_stationary h j i
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have e1 : (0 : ZMod 3) + 1 = 1 := by decide
  have e2 : (1 : ZMod 3) + 1 = 2 := by decide
  have e3 : (2 : ZMod 3) + 1 = 0 := by decide
  rw [cycleCurrent, e1] at h0
  rw [cycleCurrent, e2] at h1
  rw [cycleCurrent, e3] at h2
  rw [meanGain, sum_three]
  linear_combination h0 + h1 + h2

/-- **The player wins on average exactly if `∏ p > ∏ (1 - p)`.** -/
theorem meanGain_pos_iff (hp : ∀ i, p i ∈ Set.Ioo 0 1) (hπ : IsDistribution π)
    (h : IsStationaryDistribution (gameRates p) π) :
    0 < meanGain p π ↔ ∏ i, (1 - p i) < ∏ i, p i := by
  rw [meanGain_eq_current h 0, mul_pos_iff_of_pos_left three_pos]
  exact cycleCurrent_pos_iff (fun i => (hp i).1) (fun i => sub_pos.2 (hp i).2) hπ h 0

/-- The chances of the game B: `b` when the capital is divisible by `3` and `g` otherwise. -/
def gameB (b g : ℝ) : ZMod 3 → ℝ := fun i => if i = 0 then b else g

/-- Choosing between the games with the chance `1/2` in every step gives the mean of the chances to
win. -/
noncomputable def mixedGame (p q : ZMod 3 → ℝ) : ZMod 3 → ℝ := fun i => (p i + q i) / 2

private theorem stationary_values {q0 q1 : ℝ}
    (hπ : IsDistribution π) (h : IsStationaryDistribution (gameRates (gameB q0 q1)) π) :
    π 0 = π 2 * q1 + π 1 * (1 - q1) ∧ π 1 = π 0 * q0 + π 2 * (1 - q1)
      ∧ π 0 + π 1 + π 2 = 1 := by
  rw [stationary_gameRates_iff] at h
  have h0 := h 0
  have h1 := h 1
  have e1 : (0 : ZMod 3) - 1 = 2 := by decide
  have e2 : (0 : ZMod 3) + 1 = 1 := by decide
  have e3 : (1 : ZMod 3) - 1 = 0 := by decide
  have e4 : (1 : ZMod 3) + 1 = 2 := by decide
  have n1 : (1 : ZMod 3) ≠ 0 := by decide
  have n2 : (2 : ZMod 3) ≠ 0 := by decide
  rw [e1, e2] at h0
  rw [e3, e4] at h1
  simp only [gameB, ite_eq_right n1, ite_eq_right n2, ite_true] at h0 h1
  exact ⟨h0, h1, by rw [← sum_three]; exact hπ.sum_eq_one⟩

private theorem meanGain_gameB (b g : ℝ) (π : ZMod 3 → ℝ) :
    meanGain (gameB b g) π = π 0 * (2 * b - 1) + (π 1 + π 2) * (2 * g - 1) := by
  have n1 : (1 : ZMod 3) ≠ 0 := by decide
  have n2 : (2 : ZMod 3) ≠ 0 := by decide
  rw [meanGain, sum_three]
  simp only [gameB, ite_eq_right n1, ite_eq_right n2, ite_true]
  ring

private theorem gameB_self (a : ℝ) : gameB a a = fun _ => a := funext fun _ => ite_self a

private theorem mixedGame_const (a b g : ℝ) :
    mixedGame (fun _ => a) (gameB b g) = gameB ((a + b) / 2) ((a + g) / 2) :=
  funext fun i => by
    unfold mixedGame gameB
    split_ifs <;> rfl

/-- **Parrondo's paradox.** The game A (`1/2`) is fair for every distribution of
the capital, the game B (`1/10`, `3/4`) is fair in its stationary state, and in the stationary
state of the random mixture of the two the player gains `18/709 ≈ 0.0254` per step. -/
theorem meanGain_games {πA πB πM : ZMod 3 → ℝ} (hB : IsDistribution πB)
    (hM : IsDistribution πM)
    (sB : IsStationaryDistribution (gameRates (gameB (1 / 10) (3 / 4))) πB)
    (sM : IsStationaryDistribution
      (gameRates (mixedGame (fun _ => 1 / 2) (gameB (1 / 10) (3 / 4)))) πM) :
    meanGain (fun _ => 1 / 2) πA = 0 ∧ meanGain (gameB (1 / 10) (3 / 4)) πB = 0
      ∧ meanGain (mixedGame (fun _ => 1 / 2) (gameB (1 / 10) (3 / 4))) πM = 18 / 709 := by
  refine ⟨by simp [meanGain], ?_, ?_⟩
  · obtain ⟨h0, h1, hs⟩ := stationary_values hB sB
    have v0 : πB 0 = 5 / 13 := by linarith
    have v12 : πB 1 + πB 2 = 8 / 13 := by linarith
    rw [meanGain_gameB, v0, v12]
    norm_num
  · rw [mixedGame_const] at sM ⊢
    obtain ⟨h0, h1, hs⟩ := stationary_values hM sM
    have v0 : πM 0 = 245 / 709 := by linarith
    have v12 : πM 1 + πM 2 = 464 / 709 := by linarith
    rw [meanGain_gameB, v0, v12]
    norm_num

/-- **The paradox with losing games**: with all chances lowered by `1/200` the games A and B lose,
and their mixture gains `223/14200` per step. -/
theorem meanGain_games_lowered {πA πB πM : ZMod 3 → ℝ} (hA : IsDistribution πA)
    (hB : IsDistribution πB) (hM : IsDistribution πM)
    (sB : IsStationaryDistribution (gameRates (gameB (1 / 10 - 1 / 200) (3 / 4 - 1 / 200))) πB)
    (sM : IsStationaryDistribution (gameRates
      (mixedGame (fun _ => 1 / 2 - 1 / 200) (gameB (1 / 10 - 1 / 200) (3 / 4 - 1 / 200)))) πM) :
    meanGain (fun _ => 1 / 2 - 1 / 200) πA = -(1 / 100)
      ∧ meanGain (gameB (1 / 10 - 1 / 200) (3 / 4 - 1 / 200)) πB < 0
      ∧ meanGain (mixedGame (fun _ => 1 / 2 - 1 / 200)
          (gameB (1 / 10 - 1 / 200) (3 / 4 - 1 / 200))) πM = 223 / 14200 := by
  refine ⟨?_, ?_, ?_⟩
  · have := hA.sum_eq_one
    rw [sum_three] at this
    rw [meanGain, sum_three]
    linear_combination (-(1 / 100) : ℝ) * this
  · obtain ⟨h0, h1, hs⟩ := stationary_values hB sB
    have v0 : πB 0 = 32401 / 84463 := by linarith
    have v12 : πB 1 + πB 2 = 52062 / 84463 := by linarith
    rw [meanGain_gameB, v0, v12]
    norm_num
  · rw [mixedGame_const] at sM ⊢
    obtain ⟨h0, h1, hs⟩ := stationary_values hM sM
    have v0 : πM 0 = 49 / 142 := by linarith
    have v12 : πM 1 + πM 2 = 93 / 142 := by linarith
    rw [meanGain_gameB, v0, v12]
    norm_num

/-- The stationary distributions in `meanGain_games` exist. -/
theorem exists_stationary_gameRates (hp : ∀ i, p i ∈ Set.Ioo 0 1) :
    ∃ π, IsDistribution π ∧ IsStationaryDistribution (gameRates p) π := by
  have hr : IsRateMatrix (gameRates p) :=
    isRateMatrix_cycleRates (fun i => (hp i).1.le) fun i => (sub_pos.2 (hp i).2).le
  exact ⟨_, isDistribution_stationaryDistribution hr,
    isStationaryDistribution_stationaryDistribution hr⟩

end PhysicsMath.StatisticalMechanics.ActiveMatter
