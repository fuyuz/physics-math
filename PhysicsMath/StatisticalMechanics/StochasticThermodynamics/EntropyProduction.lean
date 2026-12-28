module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PhysicsMath.Mathematics.LogMeanInequality
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# The entropy production rate of a jump process

With the currents `J i j = p i r i j - p j r j i` and the activities
`a i j = p i r i j + p j r j i` the **entropy production rate** is
`σ = ½ ∑ i j, J i j log (p i r i j / (p j r j i))`, the sum over unordered pairs of microstates.
It is nonnegative, and more precisely `σ ≥ ∑ i j, (J i j)² / a i j`. Under local detailed balance it
is the rate of change of the entropy of the system plus `β` times the heat given to the bath.

## Physical assumptions
Those of `Postulates`: Markovian dynamics, reversibility of the jumps and, for the heat, local
detailed balance.

## Main definitions
- `current`, `activity`, `entropyProductionRate`, `heatRate`

## Main results
- `masterRHS_eq_sum_current`: `p' i = ∑ j, J j i`
- `sum_current_sq_div_activity_le`: `∑ i j, J² / a ≤ σ`
- `entropyProductionRate_nonneg`: **the second law** `σ ≥ 0`
- `hasDerivWithinAt_entropy`: **`dS/dt = σ - β q`**, where `q` is the heat given to the bath per
  unit time

## References
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Rev. Mod. Phys. **48**, 571 (1976)
- N. Shiraishi, K. Funo, K. Saito, *Speed limit for classical stochastic processes*,
  Phys. Rev. Lett. **121**, 070601 (2018)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r : ι → ι → ℝ} {p : ι → ℝ}

/-- The net probability current from `i` to `j`. -/
def current (r : ι → ι → ℝ) (p : ι → ℝ) (i j : ι) : ℝ := flux r p i j - flux r p j i

/-- The activity of the pair `i`, `j`: how often the system jumps between them, in either
direction. -/
def activity (r : ι → ι → ℝ) (p : ι → ℝ) (i j : ι) : ℝ := flux r p i j + flux r p j i

/-- The **entropy production rate**, the sum over unordered pairs written as half the sum over
ordered pairs. It has its meaning for a positive distribution and reversible rates. -/
noncomputable def entropyProductionRate (r : ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, current r p i j * log (flux r p i j / flux r p j i)) / 2

omit [Fintype ι] in
/-- The current is antisymmetric. -/
theorem current_swap (r : ι → ι → ℝ) (p : ι → ℝ) (i j : ι) :
    current r p j i = -current r p i j := by
  rw [current, current, neg_sub]

omit [Fintype ι] in
/-- The activity is symmetric. -/
theorem activity_swap (r : ι → ι → ℝ) (p : ι → ℝ) (i j : ι) :
    activity r p j i = activity r p i j := add_comm _ _

/-- **The continuity equation**: `p' i = ∑ j, J j i`. -/
theorem masterRHS_eq_sum_current (r : ι → ι → ℝ) (p : ι → ℝ) (i : ι) :
    masterRHS r p i = ∑ j, current r p j i := rfl

omit [Fintype ι] in
/-- The flux of a positive distribution is nonnegative. -/
theorem flux_nonneg (hr : IsRateMatrix r) (hp : ∀ i, 0 ≤ p i) (i j : ι) : 0 ≤ flux r p i j := by
  unfold flux
  split_ifs with h
  exacts [le_rfl, mul_nonneg (hp i) (hr i j h)]

omit [Fintype ι] in
/-- With reversible rates and a positive distribution, a flux vanishes only together with the
reverse flux. -/
theorem flux_pos_iff (hrev : IsReversible r) (hp : ∀ i, 0 < p i) (i j : ι) :
    0 < flux r p i j ↔ 0 < flux r p j i := by
  unfold flux
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_pos_iff_of_pos_left (hp i),
      mul_pos_iff_of_pos_left (hp j), hrev i j h]

omit [Fintype ι] in
private theorem flux_cases (hr : IsRateMatrix r) (hrev : IsReversible r) (hp : ∀ i, 0 < p i)
    (i j : ι) :
    (flux r p i j = 0 ∧ flux r p j i = 0) ∨ (0 < flux r p i j ∧ 0 < flux r p j i) := by
  have hnn := flux_nonneg hr fun i => (hp i).le
  rcases (hnn i j).eq_or_lt with h | h
  · refine Or.inl ⟨h.symm, ?_⟩
    refine le_antisymm (not_lt.mp fun h' => ?_) (hnn j i)
    exact ((flux_pos_iff hrev hp j i).mp h').ne h
  · exact Or.inr ⟨h, (flux_pos_iff hrev hp i j).mp h⟩

omit [Fintype ι] in
/-- One pair: `2 J² / a ≤ J log (flux / reverse flux)`. -/
theorem two_mul_current_sq_div_activity_le (hr : IsRateMatrix r) (hrev : IsReversible r)
    (hp : ∀ i, 0 < p i) (i j : ι) :
    2 * current r p i j ^ 2 / activity r p i j
      ≤ current r p i j * log (flux r p i j / flux r p j i) := by
  unfold current activity
  rcases flux_cases hr hrev hp i j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · exact two_mul_sq_sub_div_add_le h1 h2

/-- **The key inequality** `∑ i j, J² / a ≤ σ`, that is, `σ ≥ 2 ∑_{i<j} J² / a`. -/
theorem sum_current_sq_div_activity_le (hr : IsRateMatrix r) (hrev : IsReversible r)
    (hp : ∀ i, 0 < p i) :
    ∑ i, ∑ j, current r p i j ^ 2 / activity r p i j ≤ entropyProductionRate r p := by
  have h : ∑ i, ∑ j, 2 * current r p i j ^ 2 / activity r p i j
      ≤ ∑ i, ∑ j, current r p i j * log (flux r p i j / flux r p j i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      two_mul_current_sq_div_activity_le hr hrev hp i j
  simp only [mul_div_assoc, ← Finset.mul_sum] at h
  rw [entropyProductionRate]
  linarith

/-- **Second law**: the entropy production rate is nonnegative. -/
theorem entropyProductionRate_nonneg (hr : IsRateMatrix r) (hrev : IsReversible r)
    (hp : ∀ i, 0 < p i) : 0 ≤ entropyProductionRate r p := by
  refine le_trans (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    (sum_current_sq_div_activity_le hr hrev hp)
  exact div_nonneg (sq_nonneg _)
    (add_nonneg (flux_nonneg hr (fun i => (hp i).le) _ _)
      (flux_nonneg hr (fun i => (hp i).le) _ _))

/-! ### Heat -/

/-- The heat given to the bath per unit time: each jump `i → j` releases the energy
`E i - E j + w i j`. -/
noncomputable def heatRate (E : ι → ℝ) (w r : ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, current r p i j * (E i - E j + w i j)) / 2

/-- The currents weighted with differences of a function measure how its mean changes. -/
theorem sum_current_mul_sub (r : ι → ι → ℝ) (p f : ι → ℝ) :
    ∑ i, ∑ j, current r p i j * (f i - f j) = -2 * ∑ i, masterRHS r p i * f i := by
  have h1 : ∑ i, ∑ j, current r p i j * f j = ∑ i, masterRHS r p i * f i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [masterRHS_eq_sum_current, Finset.sum_mul]
  have h2 : ∑ i, ∑ j, current r p i j * f i = -∑ i, masterRHS r p i * f i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [masterRHS_eq_sum_current, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [current_swap r p j i]
    ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2]
  ring

/-- Under local detailed balance, `σ = -∑ i, p' i log (p i) + β q`. -/
theorem entropyProductionRate_eq {β : ℝ} {E : ι → ℝ} {w : ι → ι → ℝ} (hr : IsRateMatrix r)
    (hrev : IsReversible r) (hdb : IsLocalDetailedBalance β E w r) (hp : ∀ i, 0 < p i) :
    entropyProductionRate r p
      = -∑ i, masterRHS r p i * log (p i) + β * heatRate E w r p := by
  have h : ∀ i j, current r p i j * log (flux r p i j / flux r p j i)
      = current r p i j * (log (p i) - log (p j))
        + β * (current r p i j * (E i - E j + w i j)) := by
    intro i j
    rcases flux_cases hr hrev hp i j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : current r p i j = 0 := by rw [current, h1, h2, sub_self]
      simp [this]
    have hij : i ≠ j := fun h => by
      rw [flux, ite_eq_left h] at h1
      exact lt_irrefl _ h1
    have e1 : flux r p i j = p i * r i j := ite_eq_right hij
    have e2 : flux r p j i = p j * r j i := ite_eq_right hij.symm
    have hr1 : 0 < r i j := (mul_pos_iff_of_pos_left (hp i)).mp (e1 ▸ h1)
    have hr2 : 0 < r j i := (hrev i j hij).mp hr1
    have hlog : log (flux r p i j / flux r p j i)
        = log (p i) - log (p j) + β * (E i - E j + w i j) := by
      rw [← hdb i j hij hr1, e1, e2, log_div (mul_pos (hp i) hr1).ne' (mul_pos (hp j) hr2).ne',
        log_mul (hp i).ne' hr1.ne', log_mul (hp j).ne' hr2.ne', log_div hr1.ne' hr2.ne']
      ring
    rw [hlog]
    ring
  simp only [entropyProductionRate, heatRate, h, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_current_mul_sub]
  ring

/-- **The entropy balance** `dS/dt = σ - β q`: the entropy of the system changes by what is produced
minus what is given to the bath with the heat `q`. -/
theorem hasDerivWithinAt_entropy {β : ℝ} {E : ι → ℝ} {w : ι → ι → ℝ} {r : ℝ → ι → ι → ℝ}
    {p : ℝ → ι → ℝ} {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (h : SolvesMasterEquation r p s)
    (hr : IsRateMatrix (r t)) (hrev : IsReversible (r t))
    (hdb : IsLocalDetailedBalance β E w (r t)) (hp : ∀ i, 0 < p t i) :
    HasDerivWithinAt (fun u => entropy (p u))
      (entropyProductionRate (r t) (p t) - β * heatRate E w (r t) (p t)) s t := by
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_negMulLog (hp i).ne').comp_hasDerivWithinAt t (h t ht i)
  have e : ∑ i, (-log (p t i) - 1) * masterRHS (r t) (p t) i
      = entropyProductionRate (r t) (p t) - β * heatRate E w (r t) (p t) := by
    rw [entropyProductionRate_eq hr hrev hdb hp]
    have : ∀ i, (-log (p t i) - 1) * masterRHS (r t) (p t) i
        = -(masterRHS (r t) (p t) i * log (p t i)) - masterRHS (r t) (p t) i := fun i => by ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_masterRHS]
    ring
  rw [e] at hd
  exact hd

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
