module

public import PhysicsMath.StatisticalMechanics.Canonical.Thermodynamics
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.ExponentialAverage
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Postulates

/-!
# Jarzynski's equality and the second law

The system starts in equilibrium and is driven by the protocol `E`, arbitrarily fast. The final
distribution is in general far from equilibrium. Nevertheless the exponential average of the work
depends only on the free energies of the initial and final energy functions.

## Physical assumptions
- Markov property, `StartsInEquilibrium` and `IsStationary` in every step. Detailed balance is not
  needed, and `jarzynski` does not even use that the jump probabilities are nonnegative.

## Main definitions
- `freeEnergyDiff`: `ΔF`, the difference of the equilibrium free energies of `E N` and `E 0`

## Main results
- `hummer_szabo`: `⟨g (x N) exp (-β W)⟩ = exp (-β ΔF) ⟨g⟩_eq`, the equilibrium average at the end
- `jarzynski`: `⟨exp (-β W)⟩ = exp (-β ΔF)`
- `freeEnergyDiff_le_expect_work`: the second law `⟨W⟩ ≥ ΔF`
- `expect_work_eq_freeEnergyDiff_iff`: equality exactly if `W = ΔF` on every possible trajectory
- `prob_work_le`: `P (W ≤ ΔF - ζ) ≤ exp (-β ζ)`

## References
- C. Jarzynski, *Nonequilibrium equality for free energy differences*, Phys. Rev. Lett. **78**, 2690
  (1997)
- G. Hummer, A. Szabo, *Free energy reconstruction from nonequilibrium single-molecule pulling
  experiments*, PNAS **98**, 3658 (2001)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems

open Canonical

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- Detailed balance implies stationarity. -/
theorem IsDetailedBalance.isStationary {E : ι → ℝ} {β : ℝ} {M : ι → ι → ℝ}
    (h : IsDetailedBalance E β M) (hM : IsTransitionMatrix M) : IsStationary E β M := fun y => by
  simp only [h _ y, ← Finset.mul_sum, hM.sum_row, mul_one]

/-- The difference `ΔF` of the equilibrium free energies at the end and at the start of the
protocol. -/
noncomputable def freeEnergyDiff (E : Fin (N + 1) → ι → ℝ) (β : ℝ) : ℝ :=
  freeEnergy (E (Fin.last N)) β⁻¹ - freeEnergy (E 0) β⁻¹

variable [Nonempty ι]

/-- `exp (-β (F' - F)) = Z' / Z`. -/
theorem exp_neg_mul_freeEnergy_sub (E E' : ι → ℝ) (β : ℝ) :
    exp (-β * (freeEnergy E' β⁻¹ - freeEnergy E β⁻¹))
      = partitionFunction E' β / partitionFunction E β := by
  rcases eq_or_ne β 0 with rfl | hβ
  · have h : partitionFunction E' 0 = partitionFunction E 0 := by simp [partitionFunction]
    rw [h, div_self (partitionFunction_pos _ _).ne', neg_zero, zero_mul, exp_zero]
  have h : -β * (freeEnergy E' β⁻¹ - freeEnergy E β⁻¹)
      = log (partitionFunction E' β) - log (partitionFunction E β) := by
    rw [freeEnergy, freeEnergy, inv_inv]
    field_simp
    ring
  rw [h, exp_sub, exp_log (partitionFunction_pos _ _), exp_log (partitionFunction_pos _ _)]

/-- `exp (-β ΔF) = Z N / Z 0`. -/
theorem exp_neg_mul_freeEnergyDiff (E : Fin (N + 1) → ι → ℝ) (β : ℝ) :
    exp (-β * freeEnergyDiff E β)
      = partitionFunction (E (Fin.last N)) β / partitionFunction (E 0) β :=
  exp_neg_mul_freeEnergy_sub _ _ _

variable {E : Fin (N + 1) → ι → ℝ} {β : ℝ} {M : Fin N → ι → ι → ℝ} {p : ι → ℝ}

/-- The **Hummer–Szabo identity**: weighting the trajectories with `exp (-β W)` turns the
nonequilibrium distribution of the last microstate into the equilibrium one. -/
theorem hummer_szabo (h₀ : StartsInEquilibrium (E 0) β p)
    (hM : ∀ k, IsStationary (E k.succ) β (M k)) (g : ι → ℝ) :
    expect (pathProb p M) (fun x => g (x (Fin.last N)) * exp (-β * work E x))
      = exp (-β * freeEnergyDiff E β) * expect (canonical (E (Fin.last N)) β) g := by
  -- The weights `exp (-β ΔE)` of the work are absorbed into the jump matrices.
  set K : Fin N → ι → ι → ℝ :=
    fun k a b => exp (-β * (E k.succ a - E k.castSucc a)) * M k a b with hK
  have hweight : ∀ x, pathProb p M x * exp (-β * work E x) = pathProb p K x := fun x => by
    simp only [pathProb, hK, work, Finset.mul_sum, exp_sum, Finset.prod_mul_distrib]
    ring
  have hevolve : ∀ k y, evolve p K k y
      = partitionFunction (E k) β / partitionFunction (E 0) β * canonical (E k) β y := by
    intro k
    induction k using Fin.induction with
    | zero =>
      intro y
      rw [evolve_zero, h₀, div_self (partitionFunction_pos _ _).ne', one_mul]
    | succ j ih =>
      intro y
      rw [evolve_succ, ← hM j y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hexp : exp (-β * E j.castSucc a) * exp (-β * (E j.succ a - E j.castSucc a))
          = exp (-β * E j.succ a) := by
        rw [← exp_add]; congr 1; ring
      have h₁ := (partitionFunction_pos (E 0) β).ne'
      have h₂ := (partitionFunction_pos (E j.castSucc) β).ne'
      have h₃ := (partitionFunction_pos (E j.succ) β).ne'
      rw [ih a]
      simp only [hK, canonical]
      field_simp
      simp only [neg_mul] at hexp ⊢
      linear_combination M j a y * hexp
  have h : expect (pathProb p M) (fun x => g (x (Fin.last N)) * exp (-β * work E x))
      = ∑ x, pathProb p K x * g (x (Fin.last N)) :=
    Finset.sum_congr rfl fun x _ => by rw [← hweight]; ring
  rw [h, sum_pathProb_mul_last, exp_neg_mul_freeEnergyDiff E β, expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [hevolve]; ring

/-- **Jarzynski's equality**: `⟨exp (-β W)⟩ = exp (-β ΔF)`. -/
theorem jarzynski (h₀ : StartsInEquilibrium (E 0) β p)
    (hM : ∀ k, IsStationary (E k.succ) β (M k)) :
    expect (pathProb p M) (fun x => exp (-β * work E x)) = exp (-β * freeEnergyDiff E β) := by
  have h := hummer_szabo h₀ hM fun _ => 1
  have h₁ : expect (canonical (E (Fin.last N)) β) (fun _ => 1) = 1 := by
    simp only [expect, mul_one, sum_canonical]
  simpa only [one_mul, h₁, mul_one] using h

/-- Jarzynski's equality for the dissipated work: `⟨exp (-β (W - ΔF))⟩ = 1`. -/
theorem expect_exp_neg_dissipation (h₀ : StartsInEquilibrium (E 0) β p)
    (hM : ∀ k, IsStationary (E k.succ) β (M k)) :
    expect (pathProb p M) (fun x => exp (-(β * (work E x - freeEnergyDiff E β)))) = 1 := by
  have h : ∀ x, pathProb p M x * exp (-(β * (work E x - freeEnergyDiff E β)))
      = pathProb p M x * exp (-β * work E x) * exp (β * freeEnergyDiff E β) := fun x => by
    rw [mul_assoc, ← exp_add]; congr 2; ring
  have hj := jarzynski h₀ hM
  rw [expect] at hj ⊢
  simp only [h, ← Finset.sum_mul, hj, ← exp_add]
  rw [neg_mul, neg_add_cancel, exp_zero]

omit [Nonempty ι] in
private theorem expect_dissipation {P : (Fin (N + 1) → ι) → ℝ} (hP : IsDistribution P) (c : ℝ) :
    expect P (fun x => β * (work E x - c)) = β * (expect P (work E) - c) := by
  have h : ∀ x, P x * (β * (work E x - c)) = β * (P x * work E x) - β * c * P x := fun x => by ring
  simp only [expect, h, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.sum_eq_one]
  ring

private theorem isDistribution_driven (h₀ : StartsInEquilibrium (E 0) β p)
    (hstoch : ∀ k, IsTransitionMatrix (M k)) : IsDistribution (pathProb p M) :=
  isDistribution_pathProb (h₀ ▸ isDistribution_canonical _ _) hstoch

/-- **Second law**: the mean work is at least the difference of the free energies. -/
theorem freeEnergyDiff_le_expect_work (hβ : 0 < β) (h₀ : StartsInEquilibrium (E 0) β p)
    (hstoch : ∀ k, IsTransitionMatrix (M k)) (hM : ∀ k, IsStationary (E k.succ) β (M k)) :
    freeEnergyDiff E β ≤ expect (pathProb p M) (work E) := by
  have hP := isDistribution_driven h₀ hstoch
  have h := expect_nonneg_of_expect_exp_neg_le_one hP
    (expect_exp_neg_dissipation h₀ hM).le
  rw [expect_dissipation hP] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hβ)

/-- The mean work equals `ΔF` exactly if the work equals `ΔF` on every trajectory of nonzero
probability, that is, if it does not fluctuate. -/
theorem expect_work_eq_freeEnergyDiff_iff (hβ : β ≠ 0) (h₀ : StartsInEquilibrium (E 0) β p)
    (hstoch : ∀ k, IsTransitionMatrix (M k)) (hM : ∀ k, IsStationary (E k.succ) β (M k)) :
    expect (pathProb p M) (work E) = freeEnergyDiff E β
      ↔ ∀ x, pathProb p M x ≠ 0 → work E x = freeEnergyDiff E β := by
  have hP := isDistribution_driven h₀ hstoch
  have h := expect_eq_zero_iff hP (expect_exp_neg_dissipation h₀ hM).le
  simpa only [expect_dissipation hP, mul_eq_zero, hβ, false_or, sub_eq_zero] using h

/-- Violations of the second law are exponentially rare: `P (W ≤ ΔF - ζ) ≤ exp (-β ζ)`. -/
theorem prob_work_le (hβ : 0 ≤ β) (h₀ : StartsInEquilibrium (E 0) β p)
    (hstoch : ∀ k, IsTransitionMatrix (M k)) (hM : ∀ k, IsStationary (E k.succ) β (M k)) (ζ : ℝ) :
    prob (pathProb p M) (fun x => work E x ≤ freeEnergyDiff E β - ζ) ≤ exp (-β * ζ) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · have hP := isDistribution_driven h₀ hstoch
    rw [neg_zero, zero_mul, exp_zero, ← hP.sum_eq_one, prob]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun x _ _ => hP.nonneg x
  have h := prob_le_exp_neg (isDistribution_driven h₀ hstoch)
    (expect_exp_neg_dissipation h₀ hM).le (β * ζ)
  have hiff : ∀ x, β * (work E x - freeEnergyDiff E β) ≤ -(β * ζ)
      ↔ work E x ≤ freeEnergyDiff E β - ζ := fun x => by
    rw [← mul_neg, mul_le_mul_iff_right₀ hβ]
    constructor <;> intro <;> linarith
  rw [neg_mul]
  simpa only [prob, hiff] using h

end PhysicsMath.StatisticalMechanics.FluctuationTheorems
