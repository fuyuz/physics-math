module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Real.Sqrt

/-!
# The energy of a small island

A metallic island is joined by the capacitances `C i` to electrodes that are held at the electric
potentials `V i`. With `n` additional electrons its charge is `-e n` (`e > 0` is the elementary
charge). The charge on the island side of the capacitor `i` is `C i (φ - V i)`, where `φ` is the
potential of the island, so `∑ C i (φ - V i) = -e n`. The sources hold the potentials: to bring the
charge `-C i (φ - V i)` to the electrode side of the capacitor `i` the source does the work
`-V i C i (φ - V i)`. The energy that is minimized is the energy of the capacitors minus this work.

It is `E_C (n - n_g)²` up to a term that does not depend on `n`, with `E_C = e²/2C`,
`C = ∑ C i` and the **gate charge** `n_g = ∑ C i V i / e`: a positive potential of a gate attracts
electrons.

## Physical assumptions
- The island and the electrodes are conductors, described by the capacitances between them (inputs
  that describe the circuit). Each conductor has one potential.
- The sources are ideal: they hold their potentials whatever charge flows.
- There is no charge near the island other than that of its electrons and on the capacitors.

## Main results
- `sum_charge_islandPotential`, `eq_islandPotential`: the potential of the island
- `circuitEnergy_islandPotential`: the energy is `E_C (n - n_g)² - ∑ C i V i²/2`
- `forall_chargingEnergy_le_iff`: `n` has the lowest energy exactly if `|n - n_g| ≤ 1/2`, so the
  number of electrons is the integer nearest to `n_g`, a staircase (`chargingEnergy_round_le`)
- `exists_two_minimizers_iff`: two numbers have the lowest energy exactly for half-integer `n_g`
- `chargingEnergy_addition`: the energy needed to add an electron grows by `2 E_C` with each

## References
- D. V. Averin, K. K. Likharev, *Coulomb blockade of single-electron tunneling, and coherent
  oscillations in small tunnel junctions*, J. Low Temp. Phys. **62**, 345 (1986), doi
  10.1007/BF00683469
- T. A. Fulton, G. J. Dolan, *Observation of single-electron charging effects in small tunnel
  junctions*, Phys. Rev. Lett. **59**, 109 (1987), doi 10.1103/PhysRevLett.59.109
-/

@[expose] public section

open Finset

namespace PhysicsMath.CondensedMatter.CoulombBlockade

variable {κ : Type*} [Fintype κ] {C V : κ → ℝ} {e φ EC ng : ℝ} {n m : ℤ}

/-! ### The circuit -/

/-- The potential of the island with `n` additional electrons of charge `-e`. -/
noncomputable def islandPotential (C V : κ → ℝ) (e : ℝ) (n : ℤ) : ℝ :=
  ((∑ i, C i * V i) - e * n) / ∑ i, C i

/-- The energy of the capacitors, `∑ C i (φ - V i)²/2`, minus the work of the sources,
`∑ V i (-C i (φ - V i))`, at the potential `φ` of the island. -/
noncomputable def circuitEnergy (C V : κ → ℝ) (φ : ℝ) : ℝ :=
  (∑ i, C i * (φ - V i) ^ 2 / 2) - ∑ i, V i * -(C i * (φ - V i))

private theorem sum_charge (C V : κ → ℝ) (φ : ℝ) :
    ∑ i, C i * (φ - V i) = (∑ i, C i) * φ - ∑ i, C i * V i := by
  simp only [mul_sub, sum_sub_distrib, sum_mul]

/-- The charges on the capacitors add up to the charge `-e n` of the island. -/
theorem sum_charge_islandPotential (hC : ∑ i, C i ≠ 0) (V : κ → ℝ) (e : ℝ) (n : ℤ) :
    ∑ i, C i * (islandPotential C V e n - V i) = -(e * n) := by
  rw [sum_charge, islandPotential, mul_div_cancel₀ _ hC]
  ring

/-- The charge of the island determines its potential. -/
theorem eq_islandPotential (hC : ∑ i, C i ≠ 0) (h : ∑ i, C i * (φ - V i) = -(e * n)) :
    φ = islandPotential C V e n := by
  rw [sum_charge] at h
  rw [islandPotential, eq_div_iff hC]
  linear_combination h

private theorem circuitEnergy_eq (C V : κ → ℝ) (φ : ℝ) :
    circuitEnergy C V φ = (∑ i, C i) * φ ^ 2 / 2 - ∑ i, C i * V i ^ 2 / 2 := by
  rw [circuitEnergy, sum_mul, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **The energy of the island**: `E_C (n - n_g)²` with `E_C = e²/2C` and
`n_g = ∑ C i V i / e`, up to a term that does not depend on `n`. -/
theorem circuitEnergy_islandPotential (hC : ∑ i, C i ≠ 0) (he : e ≠ 0) (V : κ → ℝ) (n : ℤ) :
    circuitEnergy C V (islandPotential C V e n)
      = e ^ 2 / (2 * ∑ i, C i) * (n - (∑ i, C i * V i) / e) ^ 2 - ∑ i, C i * V i ^ 2 / 2 := by
  rw [circuitEnergy_eq, islandPotential]
  congr 1
  field_simp
  ring

/-! ### The number of electrons -/

/-- The part `E_C (n - n_g)²` of the energy of the island that depends on the number `n`. -/
def chargingEnergy (EC ng : ℝ) (n : ℤ) : ℝ := EC * (n - ng) ^ 2

/-- The energy needed to add one more electron: `E(n + 1) - E(n) = E_C (2 (n - n_g) + 1)`. -/
theorem chargingEnergy_add_one_sub (EC ng : ℝ) (n : ℤ) :
    chargingEnergy EC ng (n + 1) - chargingEnergy EC ng n = EC * (2 * (n - ng) + 1) := by
  simp only [chargingEnergy, Int.cast_add, Int.cast_one]
  ring

/-- **The addition energy grows by `2 E_C` with each electron.** -/
theorem chargingEnergy_addition (EC ng : ℝ) (n : ℤ) :
    (chargingEnergy EC ng (n + 1 + 1) - chargingEnergy EC ng (n + 1))
      - (chargingEnergy EC ng (n + 1) - chargingEnergy EC ng n) = 2 * EC := by
  simp only [chargingEnergy_add_one_sub, Int.cast_add, Int.cast_one]
  ring

/-- **The number of electrons of lowest energy**: `n` minimizes the energy exactly if it differs
from `n_g` by at most `1/2`. -/
theorem forall_chargingEnergy_le_iff (hEC : 0 < EC) :
    (∀ m, chargingEnergy EC ng n ≤ chargingEnergy EC ng m) ↔ |n - ng| ≤ 1 / 2 := by
  simp only [chargingEnergy, mul_le_mul_iff_right₀ hEC, sq_le_sq]
  refine ⟨fun h => (h (round ng)).trans ?_, fun h m => ?_⟩
  · rw [abs_sub_comm]
    exact abs_sub_round ng
  rcases eq_or_ne m n with rfl | hm
  · exact le_rfl
  have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hm)
  have h2 := abs_sub_le (m : ℝ) ng n
  rw [abs_sub_comm ng] at h2
  linarith

/-- **The staircase**: the integer nearest to `n_g` has the lowest energy. -/
theorem chargingEnergy_round_le (hEC : 0 ≤ EC) (ng : ℝ) (m : ℤ) :
    chargingEnergy EC ng (round ng) ≤ chargingEnergy EC ng m := by
  refine mul_le_mul_of_nonneg_left (sq_le_sq.2 ?_) hEC
  rw [abs_sub_comm, abs_sub_comm (m : ℝ)]
  exact round_le ng m

/-- **Two numbers of electrons have the lowest energy** exactly if `n_g` is a half-integer. -/
theorem exists_two_minimizers_iff (hEC : 0 < EC) :
    (∃ n m : ℤ, n ≠ m ∧ (∀ k, chargingEnergy EC ng n ≤ chargingEnergy EC ng k) ∧
      ∀ k, chargingEnergy EC ng m ≤ chargingEnergy EC ng k) ↔ ∃ k : ℤ, ng = k + 1 / 2 := by
  simp only [forall_chargingEnergy_le_iff hEC]
  constructor
  · rintro ⟨n, m, hnm, hn, hm⟩
    wlog h : n < m generalizing n m
    · exact this m n hnm.symm hm hn (lt_of_le_of_ne (not_lt.1 h) hnm.symm)
    have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    rw [abs_le] at hn hm
    exact ⟨n, by linarith [hn.1, hm.2]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, k + 1, by omega, ?_, ?_⟩
    · rw [sub_add_cancel_left, abs_neg, abs_of_pos one_half_pos]
    · rw [Int.cast_add, Int.cast_one, add_sub_add_left_eq_sub, abs_of_nonneg (by norm_num)]
      norm_num

end PhysicsMath.CondensedMatter.CoulombBlockade
