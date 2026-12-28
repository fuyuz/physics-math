module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.SpeedLimit
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Uncertainty

/-!
# A driven ring of three states

A particle jumps around three sites, forwards with the rate `a` and backwards with the rate `b`. All
sites have the same energy; a force does the work `log (a / b) / β` in every forward jump. The
uniform distribution is stationary, and for `a ≠ b` there is a current. The example satisfies all
assumptions of `Postulates`, and it shows that the hypotheses of the uncertainty relation can be met
with a nonzero current.

## Main results
- `isLocalDetailedBalance_ringRates`, `isStationaryDistribution_ringUniform`
- `meanCurrent_ring`: `c = a - b`
- `entropyProductionRate_ring`: `σ = (a - b) log (a / b)`
- `currentVariance_ring`: `V = a + b`
- `uncertainty_relation_ring`: `2 (a - b)² ≤ (a + b) (a - b) log (a / b)`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical

variable (a b : ℝ)

/-- The rates of the ring: `a` from `i` to `i + 1` and `b` from `i` to `i - 1`. -/
def ringRates (i j : Fin 3) : ℝ := if j = i + 1 then a else if i = j + 1 then b else 0

/-- The uniform distribution. -/
noncomputable def ringUniform : Fin 3 → ℝ := fun _ => 1 / 3

/-- The counter of the net number of forward jumps. -/
def ringIncrement (i j : Fin 3) : ℝ := if j = i + 1 then 1 else if i = j + 1 then -1 else 0

/-- The counter is antisymmetric. -/
theorem ringIncrement_swap (i j : Fin 3) : ringIncrement j i = -ringIncrement i j := by
  fin_cases i <;> fin_cases j <;> simp [ringIncrement]

/-- The uniform distribution is a probability distribution. -/
theorem isDistribution_ringUniform : IsDistribution ringUniform :=
  ⟨fun _ => by norm_num [ringUniform], by simp [ringUniform]⟩

variable {a b}

/-- The rates are nonnegative. -/
theorem isRateMatrix_ringRates (ha : 0 < a) (hb : 0 < b) : IsRateMatrix (ringRates a b) :=
  fun i j _ => by
    unfold ringRates
    split_ifs
    exacts [ha.le, hb.le, le_rfl]

/-- Every jump can be reversed. -/
theorem isReversible_ringRates (ha : 0 < a) (hb : 0 < b) : IsReversible (ringRates a b) :=
  fun i j _ => by fin_cases i <;> fin_cases j <;> simp [ringRates, ha, hb]

/-- Every site can be reached from every other one. -/
theorem isIrreducible_ringRates (ha : 0 < a) : IsIrreducible (ringRates a b) := by
  have step : ∀ i : Fin 3, i ≠ i + 1 ∧ 0 < ringRates a b i (i + 1) := fun i =>
    ⟨by fin_cases i <;> decide, by simpa [ringRates] using ha⟩
  have one : ∀ i : Fin 3, Relation.ReflTransGen
      (fun x y => x ≠ y ∧ 0 < ringRates a b x y) i (i + 1) := fun i =>
    Relation.ReflTransGen.single (step i)
  intro i j
  have h : j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases h with rfl | rfl | rfl
  exacts [Relation.ReflTransGen.refl, one i, (one i).trans (one (i + 1))]

/-- **Local detailed balance** with equal energies and the work `log (a / b) / β` per forward
jump. -/
theorem isLocalDetailedBalance_ringRates {β : ℝ} (hβ : β ≠ 0) :
    IsLocalDetailedBalance β (fun _ => 0)
      (fun i j => ringIncrement i j * (Real.log (a / b) / β)) (ringRates a b) := by
  intro i j hij _
  have hinv : Real.log (b / a) = -Real.log (a / b) := by rw [← Real.log_inv, inv_div]
  fin_cases i <;> fin_cases j <;> simp [ringRates, ringIncrement] at hij ⊢ <;>
    first
      | (field_simp; done)
      | (rw [hinv]; field_simp)

variable (a b)

/-- The uniform distribution is stationary. -/
theorem isStationaryDistribution_ringUniform :
    IsStationaryDistribution (ringRates a b) ringUniform := fun i => by
  fin_cases i <;> simp [masterRHS, flux, ringRates, ringUniform, Fin.sum_univ_three] <;> ring

/-- It is a time-independent solution of the master equation. -/
theorem solvesMasterEquation_ringUniform (s : Set ℝ) :
    SolvesMasterEquation (fun _ => ringRates a b) (fun _ => ringUniform) s := fun t _ i => by
  rw [isStationaryDistribution_ringUniform a b i]
  exact (hasDerivAt_const t (ringUniform i)).hasDerivWithinAt

/-- The mean current is `a - b`. -/
theorem meanCurrent_ring :
    meanCurrent (ringRates a b) ringUniform ringIncrement = a - b := by
  rw [meanCurrent_eq ringIncrement_swap]
  simp [flux, ringRates, ringUniform, ringIncrement, Fin.sum_univ_three]
  ring

/-- The entropy production rate is `(a - b) log (a / b)`: current times force. -/
theorem entropyProductionRate_ring :
    entropyProductionRate (ringRates a b) ringUniform = (a - b) * Real.log (a / b) := by
  have h1 : Real.log (1 / 3 * a / (1 / 3 * b)) = Real.log (a / b) := by
    rw [mul_div_mul_left _ _ (by norm_num : (1 / 3 : ℝ) ≠ 0)]
  have h2 : Real.log (1 / 3 * b / (1 / 3 * a)) = -Real.log (a / b) := by
    rw [mul_div_mul_left _ _ (by norm_num : (1 / 3 : ℝ) ≠ 0), ← Real.log_inv, inv_div]
  have h : ∀ i j : Fin 3, current (ringRates a b) ringUniform i j
        * Real.log (flux (ringRates a b) ringUniform i j
          / flux (ringRates a b) ringUniform j i)
      = if i = j then 0 else (a - b) / 3 * Real.log (a / b) := by
    have e1 : (1 / 3 * a - 1 / 3 * b) = (a - b) / 3 := by ring
    have e2 : (1 / 3 * b - 1 / 3 * a) = -((a - b) / 3) := by ring
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [current, flux, ringRates, ringUniform, -one_div, -mul_eq_zero, h1, h2, e1, e2]
  simp only [entropyProductionRate, h, Fin.sum_univ_three]
  simp
  ring

/-- `f = 0` solves the Poisson equation: from every site the mean increment is the same. -/
theorem isPoissonSolution_ring :
    IsPoissonSolution (ringRates a b) ringIncrement ringUniform 0 := fun i => by
  rw [meanCurrent_ring]
  fin_cases i <;> simp [ringRates, ringIncrement, Fin.sum_univ_three] <;> ring

/-- The variance rate is `a + b`. -/
theorem currentVariance_ring :
    currentVariance (ringRates a b) ringUniform ringIncrement 0 = a + b := by
  simp [currentVariance, flux, ringRates, ringUniform, ringIncrement, Fin.sum_univ_three]
  ring

/-- The variance of the counter of the jump process grows like `(a + b) t`, and the uncertainty
relation reads `2 (a - b)² ≤ (a + b) (a - b) log (a / b)`. -/
theorem uncertainty_relation_ring (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t => accumulatedVariance
        (currentMoment (ringRates a b) ringIncrement ringUniform 1)
        (currentMoment (ringRates a b) ringIncrement ringUniform 2) t / t) atTop (𝓝 (a + b)) ∧
      2 * (a - b) ^ 2 ≤ (a + b) * ((a - b) * Real.log (a / b)) := by
  have hpos : ∀ i, 0 < ringUniform i := fun _ => by norm_num [ringUniform]
  refine ⟨?_, ?_⟩
  · rw [← currentVariance_ring]
    exact tendsto_variance_div (isRateMatrix_ringRates ha hb) (isIrreducible_ringRates ha)
      isDistribution_ringUniform (isStationaryDistribution_ringUniform a b) ringIncrement_swap
      (isPoissonSolution_ring a b)
      (isCurrentMoments_currentMoment (isStationaryDistribution_ringUniform a b) _)
  · have h := two_mul_sq_le_currentVariance_mul (isRateMatrix_ringRates ha hb)
      (isReversible_ringRates ha hb) hpos (isStationaryDistribution_ringUniform a b)
      ringIncrement_swap 0
    rwa [meanCurrent_ring, currentVariance_ring, entropyProductionRate_ring a b] at h

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
