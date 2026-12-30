module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.EntropyProduction

/-!
# The trade-off between power and efficiency

An engine is a jump process whose jumps are caused by a hot and a cold bath, with the rates
`r_h` and `r_c`; the total rates are `r_h + r_c`. In a jump `i → j` caused by the bath `ν` the
heat `q_ν i j` is taken from that bath, and the rates satisfy local detailed balance,
`log (r_ν i j / r_ν j i) = -β_ν q_ν i j`. Work may be done in a jump, so `q_ν i j` need not be a
difference of energies.

In a stationary state the engine takes the heats `J_h` and `J_c` per time and delivers the power
`P = J_h + J_c`. The second law gives Carnot's bound. A finer inequality for every pair of
microstates gives `J_h² ≤ Θ σ`, with the entropy production `σ` and
`Θ = ½ ∑_{pairs} q_h² (p i r_h i j + p j r_h j i)`, and from it the **trade-off** of Shiraishi,
Saito and Tasaki:

`P ≤ β_c Θ η (η_C - η)`.

An engine with the efficiency of Carnot has no power, unless `Θ` diverges.

## Physical assumptions
Markov jump processes with local detailed balance for each bath (see
`StochasticThermodynamics.Postulates`); the rates and heats describe the engine.

Satisfiability: see `TradeoffExample`, an engine with positive power.

Not covered: continuous state spaces, momentum, engines in quantum coherence; see `TradeoffCycle`
for engines that run in cycles.

## Main definitions
- `IsBath β q r`
- `bathHeat q r p`, `tradeoffCoefficient q r p`

## Main results
- `entropyProduction_eq_heats`: `σ = -β_h J_h - β_c J_c`
- `second_law_heats`, `efficiency_le_carnot_of_jumps`
- `power_eq_work`: `P` is the work done per time
- `sq_bathHeat_le`: `J² ≤ Θ σ`
- `power_le_tradeoff`, `power_nonpos_of_carnot`

## References
- N. Shiraishi, K. Saito, H. Tasaki, *Universal Trade-Off Relation between Power and Efficiency
  for Heat Engines*, Phys. Rev. Lett. **117**, 190601 (2016)
-/

@[expose] public section

open Real Finset

namespace PhysicsMath.StatisticalMechanics.FiniteTimeEngines

open StochasticThermodynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A **bath** of inverse temperature `β` with the rates `r` of the jumps that it causes: in the
jump `i → j` the heat `q i j` is taken from it, and the rates satisfy local detailed balance. -/
structure IsBath (β : ℝ) (q r : ι → ι → ℝ) : Prop where
  /-- The rates are nonnegative. -/
  rates : IsRateMatrix r
  /-- A jump is possible exactly if the reverse jump is. -/
  reversible : IsReversible r
  /-- The reverse jump gives the heat back. -/
  antisymm : ∀ i j, q j i = -q i j
  /-- Local detailed balance. -/
  detailedBalance : ∀ i j, i ≠ j → 0 < r i j → log (r i j / r j i) = -(β * q i j)

/-- The **heat taken from a bath** per time. -/
noncomputable def bathHeat (q r : ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, current r p i j * q i j) / 2

/-- The coefficient `Θ = ½ ∑_{pairs} q² (p i r i j + p j r j i)` of the trade-off: how strongly the
jumps of a bath carry heat back and forth. -/
noncomputable def tradeoffCoefficient (q r : ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, q i j ^ 2 * activity r p i j) / 4

variable {r rh rc q qh qc : ι → ι → ℝ} {p : ι → ℝ} {β βh βc : ℝ}

/-- The heat taken from a bath is the sum over all jumps of the heat of the jump times how often
it happens: the heat of the reverse jump is the opposite one. -/
theorem IsBath.bathHeat_eq_sum_flux (h : IsBath β q r) (p : ι → ℝ) :
    bathHeat q r p = ∑ i, ∑ j, flux r p i j * q i j := by
  have swap : ∑ i, ∑ j, flux r p j i * q i j = -∑ i, ∑ j, flux r p i j * q i j := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [h.antisymm, mul_neg]
  simp only [bathHeat, current, sub_mul, sum_sub_distrib, swap]
  ring

omit [Fintype ι] in
theorem activity_nonneg (hr : IsRateMatrix r) (hp : ∀ i, 0 ≤ p i) (i j : ι) :
    0 ≤ activity r p i j := add_nonneg (flux_nonneg hr hp i j) (flux_nonneg hr hp j i)

theorem tradeoffCoefficient_nonneg (hr : IsRateMatrix r) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ tradeoffCoefficient q r p :=
  div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (activity_nonneg hr hp i j)) zero_le_four

/-- The entropy production of the jumps of one bath: the change of the entropy of the system that
they cause, minus `β` times the heat taken from the bath. -/
theorem entropyProductionRate_bath (h : IsBath β q r) (hp : ∀ i, 0 < p i) :
    entropyProductionRate r p
      = -∑ i, masterRHS r p i * log (p i) - β * bathHeat q r p := by
  have db : IsLocalDetailedBalance β (fun _ => 0) (fun i j => -q i j) r := fun i j hij hr => by
    rw [h.detailedBalance i j hij hr, sub_self, zero_add, mul_neg]
  rw [entropyProductionRate_eq h.rates h.reversible db hp, sub_eq_add_neg]
  congr 1
  simp only [heatRate, bathHeat, sub_self, zero_add, mul_neg, sum_neg_distrib]
  ring

omit [Fintype ι] in
private theorem flux_add (r r' : ι → ι → ℝ) (p : ι → ℝ) (i j : ι) :
    flux (r + r') p i j = flux r p i j + flux r' p i j := by
  unfold flux
  split_ifs
  · rw [add_zero]
  · rw [Pi.add_apply, Pi.add_apply, mul_add]

/-- The master equation of two baths is the sum of the two. -/
theorem masterRHS_add (r r' : ι → ι → ℝ) (p : ι → ℝ) (i : ι) :
    masterRHS (r + r') p i = masterRHS r p i + masterRHS r' p i := by
  simp only [masterRHS, flux_add, sum_sub_distrib, sum_add_distrib]
  ring

/-- **The entropy production of an engine in a stationary state** is minus the entropy that the
baths lose: `σ = -β_h J_h - β_c J_c`. -/
theorem entropyProduction_eq_heats (hh : IsBath βh qh rh) (hc : IsBath βc qc rc)
    (hp : ∀ i, 0 < p i) (hs : IsStationaryDistribution (rh + rc) p) :
    entropyProductionRate rh p + entropyProductionRate rc p
      = -(βh * bathHeat qh rh p) - βc * bathHeat qc rc p := by
  have h : ∑ i, masterRHS rh p i * log (p i) + ∑ i, masterRHS rc p i * log (p i) = 0 := by
    rw [← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [← add_mul, ← masterRHS_add, hs i, zero_mul]
  rw [entropyProductionRate_bath hh hp, entropyProductionRate_bath hc hp]
  linear_combination -h

/-- **The second law**: `-β_h J_h - β_c J_c ≥ 0`. -/
theorem second_law_heats (hh : IsBath βh qh rh) (hc : IsBath βc qc rc) (hp : ∀ i, 0 < p i)
    (hs : IsStationaryDistribution (rh + rc) p) :
    0 ≤ -(βh * bathHeat qh rh p) - βc * bathHeat qc rc p := by
  rw [← entropyProduction_eq_heats hh hc hp hs]
  exact add_nonneg (entropyProductionRate_nonneg hh.rates hh.reversible hp)
    (entropyProductionRate_nonneg hc.rates hc.reversible hp)

/-- **Carnot's bound**: the efficiency `η = (J_h + J_c)/J_h` is at most `1 - β_h/β_c`. -/
theorem efficiency_le_carnot_of_jumps (hh : IsBath βh qh rh) (hc : IsBath βc qc rc)
    (hp : ∀ i, 0 < p i) (hs : IsStationaryDistribution (rh + rc) p) (hβ : 0 < βc)
    (hJ : 0 < bathHeat qh rh p) :
    (bathHeat qh rh p + bathHeat qc rc p) / bathHeat qh rh p ≤ 1 - βh / βc := by
  have h := second_law_heats hh hc hp hs
  rw [div_le_iff₀ hJ, one_sub_div hβ.ne', div_mul_eq_mul_div, le_div_iff₀ hβ]
  linear_combination h

/-- **The first law**: if the heat of a jump is the energy that the system gains plus the work `w`
that is done, then in a stationary state `J_h + J_c` is the work done per time. -/
theorem power_eq_work {E : ι → ℝ} {wh wc : ι → ι → ℝ}
    (hh : ∀ i j, qh i j = E j - E i + wh i j) (hc : ∀ i j, qc i j = E j - E i + wc i j)
    (hs : IsStationaryDistribution (rh + rc) p) :
    bathHeat qh rh p + bathHeat qc rc p = bathHeat wh rh p + bathHeat wc rc p := by
  have split : ∀ {q w r : ι → ι → ℝ}, (∀ i j, q i j = E j - E i + w i j) →
      bathHeat q r p = bathHeat w r p + ∑ i, masterRHS r p i * E i := by
    intro q w r h
    have e : ∀ i j, current r p i j * q i j
        = current r p i j * w i j - current r p i j * (E i - E j) := fun i j => by
      rw [h]
      ring
    simp only [bathHeat, e, sum_sub_distrib, sum_current_mul_sub]
    ring
  have h : ∑ i, masterRHS rh p i * E i + ∑ i, masterRHS rc p i * E i = 0 := by
    rw [← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [← add_mul, ← masterRHS_add, hs i, zero_mul]
  rw [split hh, split hc]
  linear_combination h

/-- **The heat current is bounded by the entropy production**: `J² ≤ Θ σ`. -/
theorem sq_bathHeat_le (hr : IsRateMatrix r) (hrev : IsReversible r) (hp : ∀ i, 0 < p i)
    (q : ι → ι → ℝ) :
    bathHeat q r p ^ 2 ≤ tradeoffCoefficient q r p * entropyProductionRate r p := by
  set f : ι × ι → ℝ := fun x => q x.1 x.2 ^ 2 * activity r p x.1 x.2 / 2 with hf
  set g : ι × ι → ℝ := fun x => current r p x.1 x.2
    * log (flux r p x.1 x.2 / flux r p x.2 x.1) with hg
  have pair : ∀ x : ι × ι, 2 * current r p x.1 x.2 ^ 2 / activity r p x.1 x.2 ≤ g x := fun x =>
    two_mul_current_sq_div_activity_le hr hrev hp x.1 x.2
  have a0 : ∀ i j, 0 ≤ activity r p i j := activity_nonneg hr fun i => (hp i).le
  have g0 : ∀ x : ι × ι, 0 ≤ g x := fun x =>
    (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (a0 _ _)).trans (pair x)
  have f0 : ∀ x : ι × ι, 0 ≤ f x := fun x =>
    div_nonneg (mul_nonneg (sq_nonneg _) (a0 _ _)) zero_le_two
  have le : ∀ x : ι × ι, (current r p x.1 x.2 * q x.1 x.2) ^ 2 ≤ f x * g x := by
    intro x
    rcases (a0 x.1 x.2).eq_or_lt with h | h
    · have h1 := flux_nonneg hr (fun i => (hp i).le) x.1 x.2
      have h2 := flux_nonneg hr (fun i => (hp i).le) x.2 x.1
      unfold activity at h
      have c0 : current r p x.1 x.2 = 0 := by
        unfold current
        linarith
      rw [c0, zero_mul, zero_pow two_ne_zero]
      exact mul_nonneg (f0 x) (g0 x)
    · have e : (current r p x.1 x.2 * q x.1 x.2) ^ 2
          = f x * (2 * current r p x.1 x.2 ^ 2 / activity r p x.1 x.2) := by
        rw [hf]
        have := h.ne'
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (pair x) (f0 x)
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ => f0 x) (fun x _ => g0 x)
    (fun x _ => le x)
  have ef : ∑ x, f x = 2 * tradeoffCoefficient q r p := by
    rw [Fintype.sum_prod_type, tradeoffCoefficient]
    simp only [hf, ← sum_div]
    ring
  have eg : ∑ x, g x = 2 * entropyProductionRate r p := by
    rw [Fintype.sum_prod_type, entropyProductionRate]
    simp only [hg]
    ring
  have eJ : ∑ x : ι × ι, current r p x.1 x.2 * q x.1 x.2 = 2 * bathHeat q r p := by
    rw [Fintype.sum_prod_type, bathHeat]
    ring
  rw [ef, eg, eJ] at cs
  linear_combination cs / 4

/-- **The trade-off between power and efficiency**: an engine with the efficiency
`η = P/J_h ≥ 0` has at most the power `β_c Θ η (η_C - η)`, with `η_C = 1 - β_h/β_c` and the
coefficient `Θ` of the hot bath. -/
theorem power_le_tradeoff (hh : IsBath βh qh rh) (hc : IsBath βc qc rc) (hp : ∀ i, 0 < p i)
    (hs : IsStationaryDistribution (rh + rc) p) (hβ : 0 < βc) (hJ : 0 < bathHeat qh rh p)
    (hP : 0 ≤ bathHeat qh rh p + bathHeat qc rc p) :
    bathHeat qh rh p + bathHeat qc rc p
      ≤ βc * tradeoffCoefficient qh rh p
        * ((bathHeat qh rh p + bathHeat qc rc p) / bathHeat qh rh p)
        * (1 - βh / βc - (bathHeat qh rh p + bathHeat qc rc p) / bathHeat qh rh p) := by
  set Jh := bathHeat qh rh p with hJh
  set Jc := bathHeat qc rc p with hJc
  set Θ := tradeoffCoefficient qh rh p with hΘ
  set η := (Jh + Jc) / Jh with hη
  have Θ0 : 0 ≤ Θ := tradeoffCoefficient_nonneg hh.rates fun i => (hp i).le
  have σ : entropyProductionRate rh p + entropyProductionRate rc p
      = βc * Jh * (1 - βh / βc - η) := by
    rw [entropyProduction_eq_heats hh hc hp hs, ← hJh, ← hJc, hη]
    have h1 := hβ.ne'
    have h2 := hJ.ne'
    field_simp
    ring
  have h1 : Jh ^ 2 ≤ Θ * (βc * Jh * (1 - βh / βc - η)) := by
    rw [← σ]
    refine (sq_bathHeat_le hh.rates hh.reversible hp qh).trans
      (mul_le_mul_of_nonneg_left ?_ Θ0)
    exact le_add_of_nonneg_right (entropyProductionRate_nonneg hc.rates hc.reversible hp)
  have h2 : Jh ≤ βc * Θ * (1 - βh / βc - η) := by
    refine le_of_mul_le_mul_right ?_ hJ
    linear_combination h1
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hP hJ.le)
  rw [← hη, show η * Jh = Jh + Jc from div_mul_cancel₀ _ hJ.ne'] at h3
  linear_combination h3

/-- **An engine with the efficiency of Carnot has no power.** -/
theorem power_nonpos_of_carnot (hh : IsBath βh qh rh) (hc : IsBath βc qc rc)
    (hp : ∀ i, 0 < p i) (hs : IsStationaryDistribution (rh + rc) p) (hβ : 0 < βc)
    (hJ : 0 < bathHeat qh rh p)
    (hη : (bathHeat qh rh p + bathHeat qc rc p) / bathHeat qh rh p = 1 - βh / βc) :
    bathHeat qh rh p + bathHeat qc rc p ≤ 0 := by
  rcases le_total (bathHeat qh rh p + bathHeat qc rc p) 0 with h | h
  · exact h
  refine (power_le_tradeoff hh hc hp hs hβ hJ h).trans_eq ?_
  rw [hη, sub_self, mul_zero]

end PhysicsMath.StatisticalMechanics.FiniteTimeEngines
