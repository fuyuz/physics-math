module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Uncertainty.Poisson

/-!
# Currents on a ring of states: the criterion of Kolmogorov, and a flashing ratchet

A molecular motor goes through `N` states that form a cycle: from the state `i` to `i + 1` with the
rate `kp i` and to `i - 1` with the rate `km i`. In the stationary state the net current is the same
across every bond of the ring, and it has the sign of `log (∏ kp / ∏ km)`. So it vanishes exactly
when the products of the rates in the two senses agree (Kolmogorov), as they do for rates in
detailed balance with some Boltzmann weights.

Two such equilibria can together make a motor: for rates that are each in detailed balance, but
with different weights, the sum of the rates gives in general a current (a flashing ratchet).

## Physical assumptions
The motor is a Markov jump process with the master equation of the library
(`StochasticThermodynamics/Postulates.lean`); its rates are inputs. Rates that are switched on in
turn, faster than the motor moves, act as their sum (here: the sum of the rates, without the factor
`1/2`, which only changes the unit of time).

## Main definitions
- `cycleRates`, `cycleCurrent`
- `IsRingDetailedBalance`: detailed balance with the weights `w`

## Main results
- `current_cycleRates`: it is the current of stochastic thermodynamics
- `cycleCurrent_eq_of_stationary`: the current is the same across every bond
- `cycleCurrent_pos_iff`, `cycleCurrent_eq_zero_iff`, `cycleCurrent_neg_iff`: its sign
- `IsRingDetailedBalance.cycleCurrent_eq_zero`: no current in equilibrium
- `exists_flashing_ratchet`: two equilibria with a current when combined

## References
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Rev. Mod. Phys. **48**, 571 (1976)
-/

@[expose] public section

open Real Finset

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open StochasticThermodynamics Canonical

variable {N : ℕ} [NeZero N] {kp km p w : ZMod N → ℝ}

/-- The rates of a ring of `N` states: `kp i` from `i` to `i + 1` and `km i` from `i` to
`i - 1`. -/
def cycleRates (kp km : ZMod N → ℝ) (i j : ZMod N) : ℝ :=
  (if j = i + 1 then kp i else 0) + (if j = i - 1 then km i else 0)

/-- The net current across the bond from `i` to `i + 1`. -/
def cycleCurrent (kp km p : ZMod N → ℝ) (i : ZMod N) : ℝ := p i * kp i - p (i + 1) * km (i + 1)

omit [NeZero N] in
/-- On a ring of at least three states `2 ≠ 0`: the two neighbours of a state differ. -/
theorem two_ne_zero_zmod (hN : 3 ≤ N) : (2 : ZMod N) ≠ 0 := fun h => by
  rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd two_pos h) (by omega)

omit [NeZero N] in
theorem one_ne_zero_zmod (hN : 3 ≤ N) : (1 : ZMod N) ≠ 0 := fun h =>
  two_ne_zero_zmod hN (by rw [← one_add_one_eq_two, h, add_zero])

omit [NeZero N] in
/-- On a ring of at least three states each neighbour is reached by one channel. -/
theorem cycleRates_neighbours (hN : 3 ≤ N) (kp km : ZMod N → ℝ) (i : ZMod N) :
    cycleRates kp km i (i + 1) = kp i ∧ cycleRates kp km i (i - 1) = km i := by
  have h2 := two_ne_zero_zmod hN
  have h₁ : i + 1 ≠ i - 1 := fun h => h2 (by linear_combination h)
  simp [cycleRates, h₁, h₁.symm]

omit [NeZero N] in
/-- On a ring of at least three states this is the net probability current `current` of
stochastic thermodynamics. (On a ring of two states that current collects both bonds.) -/
theorem current_cycleRates (hN : 3 ≤ N) (kp km p : ZMod N → ℝ) (i : ZMod N) :
    current (cycleRates kp km) p i (i + 1) = cycleCurrent kp km p i := by
  have hne : i ≠ i + 1 := fun h => one_ne_zero_zmod hN (by linear_combination -h)
  have hb := (cycleRates_neighbours hN kp km (i + 1)).2
  rw [add_sub_cancel_right] at hb
  rw [current, flux, flux, ite_eq_right hne, ite_eq_right hne.symm,
    (cycleRates_neighbours hN kp km i).1, hb, cycleCurrent]

/-- The master equation of the ring is the balance of the currents of the two bonds of a state. -/
theorem masterRHS_cycleRates (kp km p : ZMod N → ℝ) (i : ZMod N) :
    masterRHS (cycleRates kp km) p i
      = cycleCurrent kp km p (i - 1) - cycleCurrent kp km p i := by
  have h : masterRHS (cycleRates kp km) p i
      = ∑ j, (p j * cycleRates kp km j i - p i * cycleRates kp km i j) := by
    refine sum_congr rfl fun j _ => ?_
    unfold flux
    rcases eq_or_ne j i with rfl | hji
    · simp
    rw [ite_eq_right hji, ite_eq_right hji.symm]
  have h1 : ∀ j, (i = j + 1) = (j = i - 1) := fun j => propext ⟨fun h => by rw [h]; ring,
    fun h => by rw [h]; ring⟩
  have h2 : ∀ j, (i = j - 1) = (j = i + 1) := fun j => propext ⟨fun h => by rw [h]; ring,
    fun h => by rw [h]; ring⟩
  rw [h, sum_sub_distrib]
  simp only [cycleRates, mul_add, mul_ite, mul_zero, sum_add_distrib, h1, h2, sum_ite_eq',
    mem_univ, ite_true, cycleCurrent, sub_add_cancel]
  ring

omit [NeZero N] in
/-- The rates of the ring are nonnegative. -/
theorem isRateMatrix_cycleRates (hkp : ∀ i, 0 ≤ kp i) (hkm : ∀ i, 0 ≤ km i) :
    IsRateMatrix (cycleRates kp km) := fun i j _ => by
  refine add_nonneg ?_ ?_ <;> split_ifs
  exacts [hkp i, le_rfl, hkm i, le_rfl]

/-- A ring whose forward rates are positive is irreducible. -/
theorem isIrreducible_cycleRates (hkp : ∀ i, 0 < kp i) (hkm : ∀ i, 0 ≤ km i) :
    IsIrreducible (cycleRates kp km) := by
  intro i j
  have h : ∀ n : ℕ, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < cycleRates kp km a b)
      i (i + n) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      set a := i + (n : ZMod N)
      by_cases ha : a = a + 1
      · rwa [← ha]
      refine ih.tail ⟨ha, ?_⟩
      rw [cycleRates, ite_eq_left rfl]
      refine add_pos_of_pos_of_nonneg (hkp a) ?_
      split_ifs
      exacts [hkm a, le_rfl]
  have := h (j - i).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- **In a stationary state the current is the same across every bond.** -/
theorem cycleCurrent_eq_of_stationary
    (h : IsStationaryDistribution (cycleRates kp km) p) (i j : ZMod N) :
    cycleCurrent kp km p i = cycleCurrent kp km p j := by
  have hstep : ∀ a, cycleCurrent kp km p (a + 1) = cycleCurrent kp km p a := fun a => by
    have := h (a + 1)
    rw [masterRHS_cycleRates, add_sub_cancel_right, sub_eq_zero] at this
    exact this.symm
  have hn : ∀ n : ℕ, cycleCurrent kp km p (n : ZMod N) = cycleCurrent kp km p 0 := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  have h0 : ∀ a, cycleCurrent kp km p a = cycleCurrent kp km p 0 := fun a => by
    rw [← ZMod.natCast_zmod_val a, hn]
  rw [h0 i, h0 j]

/-- A stationary distribution of a ring with positive rates is positive. -/
theorem pos_of_stationary_cycle (hkp : ∀ i, 0 < kp i) (hkm : ∀ i, 0 < km i)
    (hd : IsDistribution p) (h : IsStationaryDistribution (cycleRates kp km) p) (i : ZMod N) :
    0 < p i :=
  pos_of_stationary (isRateMatrix_cycleRates (fun i => (hkp i).le) fun i => (hkm i).le)
    (isIrreducible_cycleRates hkp fun i => (hkm i).le) hd h i

private theorem prod_shift (f : ZMod N → ℝ) : ∏ i, f (i + 1) = ∏ i, f i :=
  Equiv.prod_comp (Equiv.addRight (1 : ZMod N)) f

/-- The current is positive exactly when the product of the forward rates is larger. -/
theorem cycleCurrent_pos_iff (hkp : ∀ i, 0 < kp i) (hkm : ∀ i, 0 < km i)
    (hd : IsDistribution p) (h : IsStationaryDistribution (cycleRates kp km) p) (i : ZMod N) :
    0 < cycleCurrent kp km p i ↔ ∏ j, km j < ∏ j, kp j := by
  have hp := pos_of_stationary_cycle hkp hkm hd h
  have hP : 0 < ∏ j, p j := prod_pos fun j _ => hp j
  -- the products of the two fluxes across all bonds
  have hf : ∏ j, p j * kp j = (∏ j, p j) * ∏ j, kp j := prod_mul_distrib
  have hb : ∏ j, p (j + 1) * km (j + 1) = (∏ j, p j) * ∏ j, km j := by
    rw [prod_shift fun j => p j * km j, prod_mul_distrib]
  have hlt : ∀ a b : ZMod N → ℝ, (∀ j, 0 < a j) → (∀ j, a j < b j) → ∏ j, a j < ∏ j, b j :=
    fun a b ha hab => prod_lt_prod_of_nonempty₀ (fun j _ => ha j) (fun j _ => hab j) univ_nonempty
  have hbpos : ∀ j, 0 < p (j + 1) * km (j + 1) := fun j => mul_pos (hp _) (hkm _)
  have hfpos : ∀ j, 0 < p j * kp j := fun j => mul_pos (hp _) (hkp _)
  constructor
  · intro hJ
    have := hlt _ (fun j => p j * kp j) hbpos fun j => by
      rw [cycleCurrent_eq_of_stationary h i j] at hJ
      exact sub_pos.1 hJ
    rw [hf, hb] at this
    exact lt_of_mul_lt_mul_left this hP.le
  · intro hprod
    by_contra hJ
    have hle : ∏ j, p j * kp j ≤ ∏ j, p (j + 1) * km (j + 1) := by
      refine prod_le_prod₀ (fun j _ => (hfpos j).le) fun j _ => ?_
      rw [cycleCurrent_eq_of_stationary h i j, not_lt] at hJ
      exact sub_nonpos.1 hJ
    rw [hf, hb] at hle
    exact hprod.not_ge (le_of_mul_le_mul_left hle hP)

/-- **Kolmogorov's criterion**: the current vanishes exactly when the products of the rates in the
two senses agree. -/
theorem cycleCurrent_eq_zero_iff (hkp : ∀ i, 0 < kp i) (hkm : ∀ i, 0 < km i)
    (hd : IsDistribution p) (h : IsStationaryDistribution (cycleRates kp km) p) (i : ZMod N) :
    cycleCurrent kp km p i = 0 ↔ ∏ j, kp j = ∏ j, km j := by
  have hp := pos_of_stationary_cycle hkp hkm hd h
  have hP : (∏ j, p j) ≠ 0 := (prod_pos fun j _ => hp j).ne'
  constructor
  · intro hJ
    have : ∏ j, p j * kp j = ∏ j, p (j + 1) * km (j + 1) := by
      refine prod_congr rfl fun j _ => ?_
      rw [cycleCurrent_eq_of_stationary h i j] at hJ
      exact sub_eq_zero.1 hJ
    rw [prod_shift fun j => p j * km j, prod_mul_distrib, prod_mul_distrib] at this
    exact mul_left_cancel₀ hP this
  · intro hprod
    rcases lt_trichotomy (cycleCurrent kp km p i) 0 with hJ | hJ | hJ
    · have hlt : ∏ j, p j * kp j < ∏ j, p (j + 1) * km (j + 1) := by
        refine prod_lt_prod_of_nonempty₀ (fun j _ => mul_pos (hp _) (hkp _)) (fun j _ => ?_)
          univ_nonempty
        rw [cycleCurrent_eq_of_stationary h i j] at hJ
        exact sub_neg.1 hJ
      rw [prod_shift fun j => p j * km j, prod_mul_distrib, prod_mul_distrib, hprod] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact hJ
    · exact absurd ((cycleCurrent_pos_iff hkp hkm hd h i).1 hJ) hprod.not_gt

/-- The current is negative exactly when the product of the backward rates is larger. -/
theorem cycleCurrent_neg_iff (hkp : ∀ i, 0 < kp i) (hkm : ∀ i, 0 < km i)
    (hd : IsDistribution p) (h : IsStationaryDistribution (cycleRates kp km) p) (i : ZMod N) :
    cycleCurrent kp km p i < 0 ↔ ∏ j, kp j < ∏ j, km j := by
  have hpos := cycleCurrent_pos_iff hkp hkm hd h i
  have hzero := cycleCurrent_eq_zero_iff hkp hkm hd h i
  constructor
  · intro hJ
    rcases lt_trichotomy (∏ j, kp j) (∏ j, km j) with h' | h' | h'
    · exact h'
    · exact absurd (hzero.2 h') hJ.ne
    · exact absurd (hpos.2 h') hJ.not_gt
  · intro hprod
    rcases lt_trichotomy (cycleCurrent kp km p i) 0 with hJ | hJ | hJ
    · exact hJ
    · exact absurd (hzero.1 hJ) hprod.ne
    · exact absurd (hpos.1 hJ) hprod.not_gt

/-- The current has the sign of the affinity `log (∏ kp / ∏ km)` of the cycle. -/
theorem cycleCurrent_pos_iff_log (hkp : ∀ i, 0 < kp i) (hkm : ∀ i, 0 < km i)
    (hd : IsDistribution p) (h : IsStationaryDistribution (cycleRates kp km) p) (i : ZMod N) :
    0 < cycleCurrent kp km p i ↔ 0 < log ((∏ j, kp j) / ∏ j, km j) := by
  have h1 : 0 < ∏ j, km j := prod_pos fun j _ => hkm j
  have h2 : 0 < ∏ j, kp j := prod_pos fun j _ => hkp j
  rw [cycleCurrent_pos_iff hkp hkm hd h, log_pos_iff (div_pos h2 h1).le, one_lt_div h1]

/-! ### Equilibrium and the flashing ratchet -/

/-- **Detailed balance** on the ring with the weights `w`, for example the Boltzmann weights
`e^{-U/T}` of a potential `U`. -/
def IsRingDetailedBalance (w kp km : ZMod N → ℝ) : Prop :=
  ∀ i, w i * kp i = w (i + 1) * km (i + 1)

/-- Detailed balance with positive weights makes the two products of rates equal. -/
theorem IsRingDetailedBalance.prod_eq (hw : ∀ i, 0 < w i) (h : IsRingDetailedBalance w kp km) :
    ∏ j, kp j = ∏ j, km j := by
  have : ∏ j, w j * kp j = ∏ j, w (j + 1) * km (j + 1) := prod_congr rfl fun j _ => h j
  rw [prod_shift fun j => w j * km j, prod_mul_distrib, prod_mul_distrib] at this
  exact mul_left_cancel₀ (prod_pos fun j _ => hw j).ne' this

/-- **No current in equilibrium.** -/
theorem IsRingDetailedBalance.cycleCurrent_eq_zero (hw : ∀ i, 0 < w i)
    (hdb : IsRingDetailedBalance w kp km) (hkp : ∀ i, 0 < kp i) (hkm : ∀ i, 0 < km i)
    (hd : IsDistribution p) (h : IsStationaryDistribution (cycleRates kp km) p) (i : ZMod N) :
    cycleCurrent kp km p i = 0 :=
  (cycleCurrent_eq_zero_iff hkp hkm hd h i).2 (hdb.prod_eq hw)

/-- **Two equilibria make a motor** (flashing ratchet). Rates of three states that are in detailed
balance with a flat potential, and rates that are in detailed balance with the weights
`(1, 2, 4)`: their sum drives a current in the forward sense. -/
theorem exists_flashing_ratchet :
    ∃ w kp₁ km₁ kp₂ km₂ : ZMod 3 → ℝ, (∀ i, 0 < w i) ∧ (∀ i, 0 < kp₁ i ∧ 0 < km₁ i)
      ∧ (∀ i, 0 < kp₂ i ∧ 0 < km₂ i) ∧ IsRingDetailedBalance (fun _ => 1) kp₁ km₁
      ∧ IsRingDetailedBalance w kp₂ km₂
      ∧ ∀ p, IsDistribution p
        → IsStationaryDistribution (cycleRates (kp₁ + kp₂) (km₁ + km₂)) p
        → ∀ i, 0 < cycleCurrent (kp₁ + kp₂) (km₁ + km₂) p i := by
  set w : ZMod 3 → ℝ := ![1, 2, 4] with hw
  set kp₂ : ZMod 3 → ℝ := ![4, 2, 1 / 4] with hkp
  set km₂ : ZMod 3 → ℝ := ![1, 2, 1] with hkm
  have h3 : ∀ q : ZMod 3 → Prop, q 0 → q 1 → q 2 → ∀ i, q i := fun q h0 h1 h2 i => by
    fin_cases i
    exacts [h0, h1, h2]
  have hkp0 : ∀ i, 0 < kp₂ i := h3 _ (by norm_num [hkp]) (by norm_num [hkp])
    (by norm_num [hkp])
  have hkm0 : ∀ i, 0 < km₂ i := h3 _ (by norm_num [hkm]) (by norm_num [hkm])
    (by norm_num [hkm])
  have hpr : ∀ f : ZMod 3 → ℝ, ∏ j, f j = f 0 * f 1 * f 2 := fun f => Fin.prod_univ_three f
  refine ⟨w, fun _ => 1, fun _ => 1, kp₂, km₂, h3 _ (by norm_num [hw]) (by norm_num [hw])
    (by norm_num [hw]), fun _ => ⟨one_pos, one_pos⟩, fun i => ⟨hkp0 i, hkm0 i⟩,
    fun _ => rfl, ?_, fun p hd h i => ?_⟩
  · intro i
    fin_cases i
    · change w 0 * kp₂ 0 = w 1 * km₂ 1
      norm_num [hw, hkp, hkm]
    · change w 1 * kp₂ 1 = w 2 * km₂ 2
      norm_num [hw, hkp, hkm]
    · change w 2 * kp₂ 2 = w 0 * km₂ 0
      norm_num [hw, hkp, hkm]
  · refine (cycleCurrent_pos_iff (fun j => add_pos one_pos (hkp0 j))
      (fun j => add_pos one_pos (hkm0 j)) hd h i).2 ?_
    rw [hpr, hpr]
    norm_num [hkp, hkm, Matrix.cons_val_two]

end PhysicsMath.StatisticalMechanics.ActiveMatter
