module

public import Mathlib.Data.ZMod.Basic
public import PhysicsMath.Mathematics.CyclicSums
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.EntropyProduction
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary

/-!
# A single cycle of states

`N ≥ 3` states are arranged in a ring. The system jumps from `i` to `i + 1` with the rate `a i` and
back with the rate `b i`; all rates are positive and otherwise arbitrary. This is the simplest
model of a biochemical clock. In the stationary state the same current `J` flows over every bond,
and the entropy production is `J` times the affinity `A = log (∏ a / ∏ b)`.

## Physical assumptions
The system is a Markov jump process, described by the master equation of `Postulates.lean`. The
rates are an input; no further assumption is made.

## Main definitions
- `SingleCycle N`, `SingleCycle.rates`, `SingleCycle.affinity`
- `SingleCycle.stationary`, `SingleCycle.current`, `SingleCycle.entropyRate`

## Main results
- `SingleCycle.masterRHS_rates`: the master equation is the balance of two bond currents
- `SingleCycle.stationary_mul_sub`: **the stationary current is the same on every bond**
- `SingleCycle.entropyRate_eq`: **`σ = J A`**
- `SingleCycle.current_pos_iff`: the current flows in the direction of the affinity

## References
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Rev. Mod. Phys. **48**, 571 (1976)
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations

open Canonical Mathematics

/-- A ring of `N ≥ 3` states with positive rates `a i` for `i → i + 1` and `b i` for
`i + 1 → i`. -/
structure SingleCycle (N : ℕ) where
  /-- The rate of the jump `i → i + 1`. -/
  a : ZMod N → ℝ
  /-- The rate of the jump `i + 1 → i`. -/
  b : ZMod N → ℝ
  /-- There are at least three states, so that the two neighbours of a state are different. -/
  three_le : 3 ≤ N
  /-- Every forward jump is possible. -/
  a_pos : ∀ i, 0 < a i
  /-- Every backward jump is possible. -/
  b_pos : ∀ i, 0 < b i

namespace SingleCycle

variable {N : ℕ} (S : SingleCycle N)

/-- The matrix of the rates: `a i` from `i` to `i + 1`, `b j` from `j + 1` to `j`. -/
def rates (i j : ZMod N) : ℝ := if j = i + 1 then S.a i else if i = j + 1 then S.b j else 0

include S in
/-- The two neighbours of a state are different. -/
theorem sub_one_ne_add_one (i : ZMod N) : i - 1 ≠ i + 1 := fun h => by
  have h2 : ((2 : ℕ) : ZMod N) = 0 := by
    push_cast
    linear_combination -h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  have := S.three_le
  omega

include S in
/-- A neighbour of a state is another state. -/
theorem ne_add_one (i : ZMod N) : i ≠ i + 1 := fun h => by
  have h1 : ((1 : ℕ) : ZMod N) = 0 := by
    push_cast
    linear_combination -h
  have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff _ _).1 h1)
  have := S.three_le
  omega

theorem rates_add_one (i : ZMod N) : S.rates i (i + 1) = S.a i := ite_eq_left rfl

theorem rates_add_one_left (i : ZMod N) : S.rates (i + 1) i = S.b i := by
  rw [rates, ite_eq_right fun h => S.sub_one_ne_add_one (i + 1) ?_, ite_eq_left rfl]
  rw [add_sub_cancel_right, ← h]

theorem rates_eq_zero {i j : ZMod N} (h1 : j ≠ i + 1) (h2 : i ≠ j + 1) : S.rates i j = 0 := by
  rw [rates, ite_eq_right h1, ite_eq_right h2]

theorem isRateMatrix : IsRateMatrix S.rates := fun i j _ => by
  unfold rates
  split_ifs
  exacts [(S.a_pos i).le, (S.b_pos j).le, le_rfl]

theorem isReversible : IsReversible S.rates := fun i j _ => by
  by_cases h1 : j = i + 1
  · rw [h1, S.rates_add_one, S.rates_add_one_left]
    exact iff_of_true (S.a_pos i) (S.b_pos i)
  by_cases h2 : i = j + 1
  · rw [h2, S.rates_add_one, S.rates_add_one_left]
    exact iff_of_true (S.b_pos j) (S.a_pos j)
  rw [S.rates_eq_zero h1 h2, S.rates_eq_zero h2 h1]

theorem isIrreducible [NeZero N] : IsIrreducible S.rates := fun i =>
  forall_of_cyclic_step Relation.ReflTransGen.refl fun j hj =>
    hj.tail ⟨S.ne_add_one j, by rw [S.rates_add_one]; exact S.a_pos j⟩

include S in
/-- A sum over states that vanishes except at the two neighbours of `i`. -/
theorem sum_neighbours [NeZero N] {g : ZMod N → ℝ} (i : ZMod N)
    (h : ∀ j, j ≠ i - 1 → j ≠ i + 1 → g j = 0) : ∑ j, g j = g (i - 1) + g (i + 1) :=
  Fintype.sum_eq_add _ _ (S.sub_one_ne_add_one i) fun j hj => h j hj.1 hj.2

theorem flux_add_one (p : ZMod N → ℝ) (i : ZMod N) : flux S.rates p i (i + 1) = p i * S.a i := by
  rw [flux, ite_eq_right (S.ne_add_one i), S.rates_add_one]

theorem flux_add_one_left (p : ZMod N → ℝ) (i : ZMod N) :
    flux S.rates p (i + 1) i = p (i + 1) * S.b i := by
  rw [flux, ite_eq_right (S.ne_add_one i).symm, S.rates_add_one_left]

theorem flux_eq_zero (p : ZMod N → ℝ) {i j : ZMod N} (h1 : j ≠ i - 1) (h2 : j ≠ i + 1) :
    flux S.rates p i j = 0 ∧ flux S.rates p j i = 0 := by
  have h3 : i ≠ j + 1 := fun h => h1 (by rw [h, add_sub_cancel_right])
  simp only [flux, S.rates_eq_zero h2 h3, S.rates_eq_zero h3 h2, mul_zero, ite_self, and_self]

variable [NeZero N]

/-- **The master equation of the ring**: the probability of a state changes by the difference of
the currents over its two bonds. -/
theorem masterRHS_rates (p : ZMod N → ℝ) (i : ZMod N) :
    masterRHS S.rates p i
      = (p (i - 1) * S.a (i - 1) - p i * S.b (i - 1)) - (p i * S.a i - p (i + 1) * S.b i) := by
  have h1 := S.flux_add_one p (i - 1)
  have h2 := S.flux_add_one_left p (i - 1)
  rw [sub_add_cancel] at h1 h2
  rw [masterRHS, S.sum_neighbours i fun j hj hj' => by
      rw [(S.flux_eq_zero p hj hj').1, (S.flux_eq_zero p hj hj').2, sub_zero],
    h1, h2, S.flux_add_one, S.flux_add_one_left]
  ring

/-- The thermodynamic force along the ring, `A = ∑ log (a i / b i)`. -/
noncomputable def affinity : ℝ := ∑ i, log (S.a i / S.b i)

/-- `A = log (∏ a / ∏ b)`. -/
theorem affinity_eq_log : S.affinity = log ((∏ i, S.a i) / ∏ i, S.b i) := by
  rw [affinity, ← prod_div_distrib, log_prod fun i _ => (div_pos (S.a_pos i) (S.b_pos i)).ne']

/-- The stationary distribution of the ring. -/
noncomputable def stationary : ZMod N → ℝ := stationaryDistribution S.rates

theorem isDistribution_stationary : IsDistribution S.stationary :=
  isDistribution_stationaryDistribution S.isRateMatrix

theorem isStationaryDistribution_stationary : IsStationaryDistribution S.rates S.stationary :=
  isStationaryDistribution_stationaryDistribution S.isRateMatrix

theorem stationary_pos (i : ZMod N) : 0 < S.stationary i :=
  pos_of_stationary S.isRateMatrix S.isIrreducible S.isDistribution_stationary
    S.isStationaryDistribution_stationary i

/-- The **stationary current** of the ring, the net number of jumps `0 → 1` per time. It is the
same on every bond (`stationary_mul_sub`). -/
noncomputable def current : ℝ := S.stationary 0 * S.a 0 - S.stationary 1 * S.b 0

/-- **The stationary current is the same on every bond.** -/
theorem stationary_mul_sub (i : ZMod N) :
    S.stationary i * S.a i - S.stationary (i + 1) * S.b i = S.current := by
  revert i
  refine forall_of_cyclic_step (i₀ := 0) (by rw [zero_add, current]) fun i ih => ?_
  have h := S.isStationaryDistribution_stationary (i + 1)
  rw [S.masterRHS_rates, add_sub_cancel_right] at h
  linarith

/-- The entropy production rate of the ring in its stationary state. -/
noncomputable def entropyRate : ℝ := entropyProductionRate S.rates S.stationary

/-- **The entropy production is the current times the affinity**, `σ = J A`. -/
theorem entropyRate_eq : S.entropyRate = S.current * S.affinity := by
  set p := S.stationary with hp
  set t : ZMod N → ZMod N → ℝ := fun i j =>
    StochasticThermodynamics.current S.rates p i j
      * log (flux S.rates p i j / flux S.rates p j i) with ht
  have hsymm : ∀ i j, t i j = t j i := fun i j => by
    simp only [ht]
    rw [current_swap, ← inv_div, log_inv]
    ring
  have hrow : ∀ i, ∑ j, t i j = t (i - 1) (i - 1 + 1) + t i (i + 1) := fun i => by
    rw [S.sum_neighbours i fun j hj hj' => ?_, hsymm i (i - 1), sub_add_cancel]
    simp only [ht, (S.flux_eq_zero p hj hj').1, zero_div, log_zero, mul_zero]
  have hbond : ∀ i, t i (i + 1)
      = S.current * (log (S.a i / S.b i) + (log (p i) - log (p (i + 1)))) := fun i => by
    have h1 := S.stationary_pos i
    have h2 := S.stationary_pos (i + 1)
    simp only [ht, StochasticThermodynamics.current, S.flux_add_one, S.flux_add_one_left]
    rw [hp, S.stationary_mul_sub, mul_div_mul_comm,
      log_mul (div_pos h1 h2).ne' (div_pos (S.a_pos i) (S.b_pos i)).ne', log_div h1.ne' h2.ne']
    ring
  have hsum : ∑ i, ∑ j, t i j = 2 * ∑ i, t i (i + 1) := by
    rw [sum_congr rfl fun i _ => hrow i, sum_add_distrib,
      ← sum_cyclic_succ fun i => t (i - 1) (i - 1 + 1)]
    simp only [add_sub_cancel_right]
    ring
  rw [entropyRate, entropyProductionRate, hsum, sum_congr rfl fun i _ => hbond i, ← mul_sum,
    sum_add_distrib, sum_sub_distrib, sum_cyclic_succ fun i => log (p i), sub_self, add_zero,
    affinity]
  ring

/-- `A = ∑ log (π i a i / (π (i+1) b i))`: the forward and backward fluxes have the same
affinity as the rates. -/
theorem affinity_eq_sum_log_flux :
    S.affinity = ∑ i, log (S.stationary i * S.a i / (S.stationary (i + 1) * S.b i)) := by
  have h : ∀ i, log (S.stationary i * S.a i / (S.stationary (i + 1) * S.b i))
      = log (S.a i / S.b i) + (log (S.stationary i) - log (S.stationary (i + 1))) := fun i => by
    have h1 := S.stationary_pos i
    have h2 := S.stationary_pos (i + 1)
    rw [mul_div_mul_comm, log_mul (div_pos h1 h2).ne' (div_pos (S.a_pos i) (S.b_pos i)).ne',
      log_div h1.ne' h2.ne']
    ring
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_sub_distrib,
    sum_cyclic_succ fun i => log (S.stationary i), sub_self, add_zero, affinity]

/-- **The current flows in the direction of the affinity.** -/
theorem current_pos_iff : 0 < S.current ↔ 0 < S.affinity := by
  have hF : ∀ i, 0 < S.stationary i * S.a i := fun i => mul_pos (S.stationary_pos i) (S.a_pos i)
  have hG : ∀ i, 0 < S.stationary (i + 1) * S.b i := fun i =>
    mul_pos (S.stationary_pos _) (S.b_pos i)
  rw [S.affinity_eq_sum_log_flux]
  constructor
  · refine fun h => sum_pos (fun i _ => log_pos ?_) univ_nonempty
    rw [one_lt_div (hG i)]
    linarith [S.stationary_mul_sub i]
  · refine fun h => lt_of_not_ge fun h' => h.not_ge (sum_nonpos fun i _ => log_nonpos ?_ ?_)
    · exact (div_pos (hF i) (hG i)).le
    · rw [div_le_one (hG i)]
      linarith [S.stationary_mul_sub i]

end SingleCycle

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations
