module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Count
public import PhysicsMath.StatisticalMechanics.Canonical.Gibbs
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Basic
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Postulates

/-!
# The canonical density has the largest entropy

Gibbs' inequality for densities with respect to a reference measure, for systems with any set of
microstates that has a canonical state at inverse temperature `β` (`IsGibbsIntegrable`). The
reference measure must not vanish.

## Main results
- `stateEntropy_gibbsDensity`: `S = β U + log Z`
- `isEquilibrium_gibbsDensity`: the canonical density is an equilibrium state
- `IsEquilibrium.ae_eq_gibbsDensity`: it is the only one at its mean energy
- `stateEntropy_le_grandCanonical`: with two quantities `E` and `N`, the density for `E - μ N` has
  the largest entropy among all states with the same mean energy and mean particle number
- `isEquilibrium_count_iff`: for finitely many microstates this principle is the one of the
  canonical ensemble

## References
- E. T. Jaynes, *Information Theory and Statistical Mechanics*, Phys. Rev. **106**, 620 (1957)
-/

@[expose] public section

open Real MeasureTheory

namespace PhysicsMath.StatisticalMechanics.GrandCanonical

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {H σ : Ω → ℝ} {β U : ℝ} [NeZero m]

/-- The partition function is positive. -/
theorem statePartitionFunction_pos (h : IsGibbsIntegrable m H β) :
    0 < statePartitionFunction m H β :=
  integral_exp_pos h.integrable_weight

/-- The canonical density is positive. -/
theorem gibbsDensity_pos (h : IsGibbsIntegrable m H β) (x : Ω) : 0 < gibbsDensity m H β x :=
  div_pos (exp_pos _) (statePartitionFunction_pos h)

/-- `log ρ = -β H - log Z`. -/
theorem log_gibbsDensity (h : IsGibbsIntegrable m H β) (x : Ω) :
    log (gibbsDensity m H β x) = -β * H x - log (statePartitionFunction m H β) := by
  rw [gibbsDensity, log_div (exp_ne_zero _) (statePartitionFunction_pos h).ne', log_exp]

private theorem mul_log_gibbsDensity (h : IsGibbsIntegrable m H β) (s : Ω → ℝ) (x : Ω) :
    -(s x * log (gibbsDensity m H β x))
      = β * (s x * H x) + log (statePartitionFunction m H β) * s x := by
  rw [log_gibbsDensity h]; ring

/-- `-∫ σ log ρ = β ⟨H⟩_σ + log Z` for the canonical density `ρ` and any state `σ`. -/
private theorem integral_neg_mul_log (h : IsGibbsIntegrable m H β) (hσ : IsState m H σ) :
    Integrable (fun x => -(σ x * log (gibbsDensity m H β x))) m ∧
      ∫ x, -(σ x * log (gibbsDensity m H β x)) ∂m
        = β * expectation m σ H + log (statePartitionFunction m H β) := by
  simp only [mul_log_gibbsDensity h]
  have h1 := hσ.integrable_energy.const_mul β
  have h2 := hσ.integrable.const_mul (log (statePartitionFunction m H β))
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, hσ.integral_eq_one, mul_one,
    expectation]

/-- **The canonical density is a state.** -/
theorem isState_gibbsDensity (h : IsGibbsIntegrable m H β) : IsState m H (gibbsDensity m H β) := by
  have h1 : Integrable (gibbsDensity m H β) m := h.integrable_weight.div_const _
  have h2 : Integrable (fun x => gibbsDensity m H β x * H x) m := by
    refine (h.integrable_energy.div_const (statePartitionFunction m H β)).congr
      (ae_of_all _ fun x => ?_)
    simp only [gibbsDensity]; ring
  refine ⟨fun x => (gibbsDensity_pos h x).le, h1, ?_, h2, ?_⟩
  · simp only [gibbsDensity]
    rw [integral_div]
    exact div_self (statePartitionFunction_pos h).ne'
  · refine ((h2.const_mul β).add (h1.const_mul (log (statePartitionFunction m H β)))).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, negMulLog, neg_mul, mul_log_gibbsDensity h]

/-- **The entropy of the canonical density** is `S = β U + log Z`. -/
theorem stateEntropy_gibbsDensity (h : IsGibbsIntegrable m H β) :
    stateEntropy m (gibbsDensity m H β)
      = β * expectation m (gibbsDensity m H β) H + log (statePartitionFunction m H β) := by
  rw [← (integral_neg_mul_log h (isState_gibbsDensity h)).2]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [negMulLog, neg_mul])

private theorem negMulLog_le_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    negMulLog a ≤ -(a * log b) + (b - a) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hb.le
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rw [log_div hb.ne' ha.ne', mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne'] at h
  rw [negMulLog, neg_mul]
  linarith

private theorem eq_of_negMulLog_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hab : negMulLog a = -(a * log b) + (b - a)) : a = b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp at hab; linarith
  by_contra hne
  have hne' : b / a ≠ 1 := fun h => hne ((div_eq_one_iff_eq ha.ne').mp h).symm
  have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hb ha) hne') ha
  rw [log_div hb.ne' ha.ne', mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne'] at h
  rw [negMulLog, neg_mul] at hab
  linarith

/-- The difference of the two sides of Gibbs' inequality, and its integral. -/
private theorem integral_gap (h : IsGibbsIntegrable m H β) (hσ : IsState m H σ)
    (hU : expectation m σ H = expectation m (gibbsDensity m H β) H) :
    Integrable (fun x => -(σ x * log (gibbsDensity m H β x))
        + (gibbsDensity m H β x - σ x) - negMulLog (σ x)) m ∧
      ∫ x, (-(σ x * log (gibbsDensity m H β x))
          + (gibbsDensity m H β x - σ x) - negMulLog (σ x)) ∂m
        = stateEntropy m (gibbsDensity m H β) - stateEntropy m σ := by
  have hp := isState_gibbsDensity h
  obtain ⟨h1, h2⟩ := integral_neg_mul_log h hσ
  have h3 := hp.integrable.sub hσ.integrable
  have h4 := h1.add h3
  refine ⟨h4.sub hσ.integrable_entropy, ?_⟩
  have h5 := integral_sub h4 hσ.integrable_entropy
  have h6 := integral_add h1 h3
  have h7 := integral_sub hp.integrable hσ.integrable
  simp only [Pi.add_apply, Pi.sub_apply] at h5 h6 h7
  rw [h5, h6, h7, h2, hp.integral_eq_one, hσ.integral_eq_one, hU, stateEntropy_gibbsDensity h,
    stateEntropy]
  ring

/-- **Gibbs' inequality**: a state with the mean energy of the canonical density has at most its
entropy. -/
theorem stateEntropy_le_gibbsDensity (h : IsGibbsIntegrable m H β) (hσ : IsState m H σ)
    (hU : expectation m σ H = expectation m (gibbsDensity m H β) H) :
    stateEntropy m σ ≤ stateEntropy m (gibbsDensity m H β) := by
  rw [← sub_nonneg, ← (integral_gap h hσ hU).2]
  exact integral_nonneg fun x =>
    sub_nonneg.mpr (negMulLog_le_sub (hσ.nonneg x) (gibbsDensity_pos h x))

/-- A state with the mean energy and at least the entropy of the canonical density equals it almost
everywhere. -/
theorem ae_eq_gibbsDensity_of_entropy_le (h : IsGibbsIntegrable m H β) (hσ : IsState m H σ)
    (hU : expectation m σ H = expectation m (gibbsDensity m H β) H)
    (hS : stateEntropy m (gibbsDensity m H β) ≤ stateEntropy m σ) :
    σ =ᵐ[m] gibbsDensity m H β := by
  obtain ⟨hint, hval⟩ := integral_gap h hσ hU
  rw [le_antisymm (stateEntropy_le_gibbsDensity h hσ hU) hS, sub_self,
    integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr
      (negMulLog_le_sub (hσ.nonneg x) (gibbsDensity_pos h x))) hint] at hval
  filter_upwards [hval] with x hx
  exact eq_of_negMulLog_eq (hσ.nonneg x) (gibbsDensity_pos h x) (sub_eq_zero.mp hx).symm

/-- **The canonical density is an equilibrium state** at its own mean energy. -/
theorem isEquilibrium_gibbsDensity (h : IsGibbsIntegrable m H β) :
    IsEquilibrium m H (expectation m (gibbsDensity m H β) H) (gibbsDensity m H β) :=
  ⟨isState_gibbsDensity h, rfl, fun _ hσ hU => stateEntropy_le_gibbsDensity h hσ hU⟩

/-- An equilibrium state whose mean energy is that of a canonical density equals that density. -/
theorem IsEquilibrium.ae_eq_gibbsDensity (he : IsEquilibrium m H U σ)
    (h : IsGibbsIntegrable m H β) (hU : expectation m (gibbsDensity m H β) H = U) :
    σ =ᵐ[m] gibbsDensity m H β :=
  ae_eq_gibbsDensity_of_entropy_le h he.isState (he.meanEnergy_eq.trans hU.symm)
    (he.entropy_le _ (isState_gibbsDensity h) hU)

/-- **The grand canonical density has the largest entropy** among all states with the same mean
energy `⟨E⟩` and the same mean particle number `⟨N⟩`. It is the canonical density of `E - μ N`. -/
theorem stateEntropy_le_grandCanonical {E N : Ω → ℝ} {μ : ℝ}
    (h : IsGibbsIntegrable m (grandEnergy E N μ) β) (hσ0 : ∀ x, 0 ≤ σ x)
    (hσi : Integrable σ m) (hσ1 : ∫ x, σ x ∂m = 1)
    (hσE : Integrable (fun x => σ x * E x) m) (hσN : Integrable (fun x => σ x * N x) m)
    (hσS : Integrable (fun x => negMulLog (σ x)) m)
    (hpE : Integrable (fun x => gibbsDensity m (grandEnergy E N μ) β x * E x) m)
    (hpN : Integrable (fun x => gibbsDensity m (grandEnergy E N μ) β x * N x) m)
    (hE : expectation m σ E = expectation m (gibbsDensity m (grandEnergy E N μ) β) E)
    (hN : expectation m σ N = expectation m (gibbsDensity m (grandEnergy E N μ) β) N) :
    stateEntropy m σ ≤ stateEntropy m (gibbsDensity m (grandEnergy E N μ) β) := by
  have key : ∀ q : Ω → ℝ, Integrable (fun x => q x * E x) m → Integrable (fun x => q x * N x) m →
      Integrable (fun x => q x * grandEnergy E N μ x) m ∧
        expectation m q (grandEnergy E N μ) = expectation m q E - μ * expectation m q N := by
    intro q h1 h2
    have h3 : (fun x => q x * grandEnergy E N μ x)
        = fun x => q x * E x - μ * (q x * N x) := by
      funext x; rw [grandEnergy]; ring
    rw [expectation, expectation, expectation, h3, integral_sub h1 (h2.const_mul μ),
      integral_const_mul]
    exact ⟨h1.sub (h2.const_mul μ), rfl⟩
  refine stateEntropy_le_gibbsDensity h ⟨hσ0, hσi, hσ1, (key σ hσE hσN).1, hσS⟩ ?_
  rw [(key σ hσE hσN).2, (key _ hpE hpN).2, hE, hN]

section Finite

open Canonical

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {E p : ι → ℝ}

private theorem integral_count_eq_sum (f : ι → ℝ) : ∫ i, f i ∂Measure.count = ∑ i, f i := by
  rw [integral_fintype .of_finite]
  simp [Measure.real]

/-- On finitely many microstates, a state for the counting measure is a probability
distribution. -/
theorem isState_count_iff : IsState Measure.count E p ↔ IsDistribution p := by
  constructor
  · intro h
    exact ⟨h.nonneg, (integral_count_eq_sum p).symm.trans h.integral_eq_one⟩
  · intro h
    exact ⟨h.nonneg, .of_finite, (integral_count_eq_sum p).trans h.sum_eq_one, .of_finite,
      .of_finite⟩

/-- **Consistency with the canonical ensemble**: on finitely many microstates, with the counting
measure, the principle of maximum entropy for densities is `Canonical.IsEquilibrium`. -/
theorem isEquilibrium_count_iff :
    IsEquilibrium Measure.count E U p ↔ Canonical.IsEquilibrium E U p := by
  have hU : ∀ q : ι → ℝ, expectation Measure.count q E = meanEnergy E q := fun q =>
    integral_count_eq_sum _
  have hS : ∀ q : ι → ℝ, stateEntropy Measure.count q = entropy q := fun q =>
    integral_count_eq_sum _
  constructor
  · intro h
    refine ⟨isState_count_iff.mp h.isState, (hU p).symm.trans h.meanEnergy_eq,
      fun q hq hqU => ?_⟩
    rw [← hS, ← hS]
    exact h.entropy_le q (isState_count_iff.mpr hq) ((hU q).trans hqU)
  · intro h
    refine ⟨isState_count_iff.mpr h.isDistribution, (hU p).trans h.meanEnergy_eq,
      fun q hq hqU => ?_⟩
    rw [hS, hS]
    exact h.entropy_le q (isState_count_iff.mp hq) ((hU q).symm.trans hqU)

end Finite

end PhysicsMath.StatisticalMechanics.GrandCanonical
