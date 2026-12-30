module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary

/-!
# Jump processes given by moves

A jump process is often described by **moves**: in the configuration `η` the move `m` happens with
the rate `c m η` and changes the configuration to `f m η`. This file translates such a description
into the rate matrix of `StochasticThermodynamics` and gives the master equation in the form used
for particle systems: the mean of an observable `g` changes by the mean of
`(L g) η = ∑ m, c m η (g (f m η) - g η)`.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`. A description by moves is the input that fixes a
system; it is not a further assumption.

## Main definitions
- `moveRates f c`, `generatorOn f c g`, `meanOf p g`, `occupation η i`

## Main results
- `sum_masterRHS_mul`: `∑ η, p' η g η = ⟨L g⟩`
- `isStationary_iff`: a distribution is stationary if and only if `⟨L g⟩ = 0` for every `g`
- `isStationary_of_balance`: the criterion for involutive moves
- `flux_eq_flux_of_move`: detailed balance from the balance of every move
- `hasDerivWithinAt_meanOf`: `d⟨g⟩/dt = ⟨L g⟩`
-/

@[expose] public section

open Finset
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

variable {S μ : Type*} [Fintype S] [DecidableEq S] [Fintype μ]
variable {f : μ → S → S} {c : μ → S → ℝ} {p g : S → ℝ}

/-- The occupation number of the site `i` as a real number. -/
def occupation {σ : Type*} (η : σ → Bool) (i : σ) : ℝ := if η i then 1 else 0

/-- The rate matrix of the moves: `r η η' = ∑ c m η` over the moves with `f m η = η'`. -/
def moveRates (f : μ → S → S) (c : μ → S → ℝ) (η η' : S) : ℝ :=
  ∑ m, if f m η = η' then c m η else 0

/-- The generator on observables, `(L g) η = ∑ m, c m η (g (f m η) - g η)`. -/
def generatorOn (f : μ → S → S) (c : μ → S → ℝ) (g : S → ℝ) (η : S) : ℝ :=
  ∑ m, c m η * (g (f m η) - g η)

/-- The mean of the observable `g` in the distribution `p`. This is
`FluctuationTheorems.expect p g`, under the name used for particle systems. -/
def meanOf (p g : S → ℝ) : ℝ := ∑ η, p η * g η

omit [Fintype S] in
theorem isRateMatrix_moveRates (hc : ∀ m η, 0 ≤ c m η) : IsRateMatrix (moveRates f c) :=
  fun η η' _ => sum_nonneg fun m _ => by
    split_ifs
    exacts [hc m η, le_rfl]

omit [Fintype S] [DecidableEq S] in
/-- **A symmetry of the moves is a symmetry of the rates**: if `e` permutes the configurations and
`m` the moves such that targets and rates are preserved. -/
theorem moveRates_equiv [DecidableEq S] (e : S ≃ S) (m : μ ≃ μ)
    (hf : ∀ k η, f (m k) (e η) = e (f k η)) (hc : ∀ k η, c (m k) (e η) = c k η) (η η' : S) :
    moveRates f c (e η) (e η') = moveRates f c η η' := by
  unfold moveRates
  rw [← Equiv.sum_comp m]
  refine sum_congr rfl fun k _ => ?_
  simp only [hf, hc, e.injective.eq_iff]

/-- The generator on observables of the rate matrix of the moves is `generatorOn`. -/
theorem sum_moveRates_mul_sub (f : μ → S → S) (c : μ → S → ℝ) (g : S → ℝ) (η : S) :
    ∑ η', moveRates f c η η' * (g η' - g η) = generatorOn f c g η := by
  simp only [moveRates, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => by rw [sum_ite_eq univ (f m η), ite_eq_left (mem_univ _)]

/-- **The master equation tested with an observable**: `∑ η, p' η g η = ⟨L g⟩`. -/
theorem sum_masterRHS_mul (f : μ → S → S) (c : μ → S → ℝ) (p g : S → ℝ) :
    ∑ η, masterRHS (moveRates f c) p η * g η = meanOf p (generatorOn f c g) := by
  have h2 : ∀ η η', flux (moveRates f c) p η η' * (g η' - g η)
      = p η * (moveRates f c η η' * (g η' - g η)) := fun η η' => by
    rw [flux]
    split_ifs with h
    · rw [h, sub_self, zero_mul, mul_zero, mul_zero]
    · rw [mul_assoc]
  rw [sum_masterRHS_mul_eq, meanOf]
  exact sum_congr rfl fun η _ => by
    simp only [h2, ← mul_sum, sum_moveRates_mul_sub]

/-- **A distribution is stationary if and only if `⟨L g⟩ = 0` for every observable.** -/
theorem isStationary_iff :
    IsStationaryDistribution (moveRates f c) p ↔ ∀ g, meanOf p (generatorOn f c g) = 0 := by
  constructor
  · intro h g
    rw [← sum_masterRHS_mul]
    exact sum_eq_zero fun η _ => by rw [h η, zero_mul]
  · intro h η
    have h1 := h fun η' => if η' = η then 1 else 0
    rw [← sum_masterRHS_mul] at h1
    simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using h1

omit [DecidableEq S] in
/-- For involutive moves `⟨L g⟩` is the sum of `g` times the net gain of every configuration. -/
theorem meanOf_generatorOn_of_involutive (hf : ∀ m, Function.Involutive (f m)) (p g : S → ℝ) :
    meanOf p (generatorOn f c g)
      = ∑ η, (∑ m, (p (f m η) * c m (f m η) - p η * c m η)) * g η := by
  have hre : ∀ m, ∑ η, p η * c m η * g (f m η) = ∑ η, p (f m η) * c m (f m η) * g η := by
    intro m
    rw [← Equiv.sum_comp (hf m).toPerm]
    exact sum_congr rfl fun η _ => by
      simp only [Function.Involutive.coe_toPerm, hf m η]
  have hl : meanOf p (generatorOn f c g)
      = ∑ m, ∑ η, (p η * c m η * g (f m η) - p η * c m η * g η) := by
    simp only [meanOf, generatorOn, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun η _ => by ring
  rw [hl]
  simp only [sum_sub_distrib, hre, sum_mul, sub_mul]
  congr 1 <;> exact sum_comm

/-- For involutive moves a distribution is stationary if every configuration gains as much as it
loses. -/
theorem isStationary_of_balance (hf : ∀ m, Function.Involutive (f m))
    (h : ∀ η, ∑ m, (p (f m η) * c m (f m η) - p η * c m η) = 0) :
    IsStationaryDistribution (moveRates f c) p :=
  isStationary_iff.2 fun g => by
    rw [meanOf_generatorOn_of_involutive hf]
    exact sum_eq_zero fun η _ => by rw [h η, zero_mul]

omit [Fintype S] in
/-- **Detailed balance** follows if every move is balanced by the same move from its target. -/
theorem flux_eq_flux_of_move (hf : ∀ m, Function.Involutive (f m))
    (h : ∀ m η, p η * c m η = p (f m η) * c m (f m η)) (η η' : S) :
    flux (moveRates f c) p η η' = flux (moveRates f c) p η' η := by
  rcases eq_or_ne η η' with rfl | hne
  · rfl
  rw [flux, flux, ite_eq_right hne, ite_eq_right hne.symm, moveRates, moveRates, mul_sum,
    mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have hiff : f m η = η' ↔ f m η' = η :=
    ⟨fun h1 => h1 ▸ hf m η, fun h1 => h1 ▸ hf m η'⟩
  by_cases h1 : f m η = η'
  · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1), h m η, h1]
  · rw [ite_eq_right h1, ite_eq_right (mt hiff.2 h1), mul_zero, mul_zero]

/-- Detailed balance implies stationarity. -/
theorem isStationary_of_flux_eq {r : S → S → ℝ} (h : ∀ η η', flux r p η η' = flux r p η' η) :
    IsStationaryDistribution r p :=
  fun η => sum_eq_zero fun η' _ => sub_eq_zero.2 (h η' η)

/-- **The mean of an observable changes by the mean of `L g`.** -/
theorem hasDerivWithinAt_meanOf {q : ℝ → S → ℝ} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (h : SolvesMasterEquation (fun _ => moveRates f c) q s) (g : S → ℝ) :
    HasDerivWithinAt (fun u => meanOf (q u) g) (meanOf (q t) (generatorOn f c g)) s t := by
  rw [← sum_masterRHS_mul]
  exact HasDerivWithinAt.fun_sum fun η _ => (h t ht η).mul_const (g η)

omit [Fintype S] in
/-- If every configuration is reached by moves with positive rates, the rates are irreducible. -/
theorem isIrreducible_of_moves (hc : ∀ m η, 0 ≤ c m η)
    (h : ∀ η η', Relation.ReflTransGen (fun a b => ∃ m, f m a = b ∧ 0 < c m a) η η') :
    IsIrreducible (moveRates f c) := by
  intro η η'
  induction h η η' with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨m, hm, hpos⟩ := hab
    rcases eq_or_ne a b with rfl | hne
    · exact ih
    refine ih.tail ⟨hne, lt_of_lt_of_le hpos ?_⟩
    refine le_of_eq_of_le (ite_eq_left hm).symm (single_le_sum
      (f := fun m => if f m a = b then c m a else 0) (fun k _ => ?_) (mem_univ m))
    split_ifs
    exacts [hc k a, le_rfl]

end PhysicsMath.StatisticalMechanics.ExclusionProcesses
