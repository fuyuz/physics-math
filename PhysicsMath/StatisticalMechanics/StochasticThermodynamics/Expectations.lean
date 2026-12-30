module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Expectation values under the master equation

For a jump process with rates that do not depend on time, the expectation value `E g = ∑ᵢ p t i g i`
of a function of the microstate changes at the mean of the sum over all jumps of rate times
increment. If that sum is at most `-c g`, then `E g` decays at least like `e^{-ct}`. If the
increments of functions of `φ i` are those of another jump process, the distribution of `φ` solves
the master equation of that process.

## Physical assumptions
The system is a Markov jump process with rates that do not depend on time
(`Postulates.lean`); only the master equation is used.

## Main results
- `hasDerivWithinAt_expectation`: the rate of change of an expectation value
- `nonneg_of_solves_Ici`, `isDistribution_of_solves_Ici`: probabilities stay probabilities
- `expectation_le_exp`, `tendsto_expectation_zero`: decay of an expectation value
- `solvesMasterEquation_map`: lumping of states

Not covered: rates that depend on time, infinitely many states.
-/

@[expose] public section

open Finset Filter Topology Set

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {p : ℝ → ι → ℝ} {g : ι → ℝ}
  {s : Set ℝ} {t c : ℝ}

/-- **The rate of change of an expectation value**: the mean of the sum over all jumps of rate
times increment. -/
theorem hasDerivWithinAt_expectation (h : SolvesMasterEquation (fun _ => r) p s) (ht : t ∈ s)
    (g : ι → ℝ) :
    HasDerivWithinAt (fun u => ∑ i, p u i * g i) (∑ i, p t i * ∑ j, r i j * (g j - g i)) s t := by
  refine (HasDerivWithinAt.fun_sum fun i _ => (h t ht i).mul_const (g i)).congr_deriv ?_
  rw [sum_masterRHS_mul_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold flux
  split_ifs with hij
  · simp [hij]
  · rw [mul_assoc]

/-- Nonnegative probabilities stay nonnegative for all later times. -/
theorem nonneg_of_solves_Ici (hr : IsRateMatrix r)
    (h : SolvesMasterEquation (fun _ => r) p (Ici 0)) (h0 : ∀ i, 0 ≤ p 0 i) (ht : 0 ≤ t) (i : ι) :
    0 ≤ p t i :=
  nonneg_of_solves (r := fun _ => r) (τ := t) (fun _ _ => continuousOn_const)
    (fun _ _ => hr) (fun u hu i => (h u hu.1 i).mono Icc_subset_Ici_self) h0 t ⟨ht, le_rfl⟩ i

/-- A distribution that starts a solution stays one for all later times. -/
theorem isDistribution_of_solves_Ici (hr : IsRateMatrix r)
    (h : SolvesMasterEquation (fun _ => r) p (Ici 0)) (h0 : IsDistribution (p 0)) (ht : 0 ≤ t) :
    IsDistribution (p t) :=
  isDistribution_of_solves (r := fun _ => r) (τ := t) (fun _ _ => continuousOn_const)
    (fun _ _ => hr) (fun u hu i => (h u hu.1 i).mono Icc_subset_Ici_self) h0 t ⟨ht, le_rfl⟩

/-- **Decay of an expectation value**: if the mean increment of `g` per time is at most `-c g`,
then `E g` decays at least like `e^{-ct}`. -/
theorem expectation_le_exp (hr : IsRateMatrix r)
    (h : SolvesMasterEquation (fun _ => r) p (Ici 0)) (h0 : ∀ i, 0 ≤ p 0 i)
    (hg : ∀ i, ∑ j, r i j * (g j - g i) ≤ -c * g i) (ht : 0 ≤ t) :
    ∑ i, p t i * g i ≤ Real.exp (-c * t) * ∑ i, p 0 i * g i := by
  set f : ℝ → ℝ := fun u => Real.exp (c * u) * ∑ i, p u i * g i with hf
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt f
      (Real.exp (c * u) * c * ∑ i, p u i * g i
        + Real.exp (c * u) * ∑ i, p u i * ∑ j, r i j * (g j - g i)) (Ici 0) u := fun u hu => by
    have he : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * u) * c) u := by
      simpa using ((hasDerivAt_id u).const_mul c).exp
    exact he.hasDerivWithinAt.mul (hasDerivWithinAt_expectation h hu g)
  have hanti : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset) fun u hu => ?_
    have hnn := nonneg_of_solves_Ici hr h h0 (interior_subset hu : u ∈ Ici (0 : ℝ))
    rw [mul_assoc, ← mul_add, mul_sum, ← sum_add_distrib]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sum_nonpos fun i _ => ?_)
    linear_combination mul_le_mul_of_nonneg_left (hg i) (hnn i)
  have := hanti self_mem_Ici ht ht
  simp only [hf, mul_zero, Real.exp_zero, one_mul] at this
  rw [neg_mul, Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
  exact this

/-- The expectation value of a nonnegative function that decreases at a rate proportional to
itself tends to zero. -/
theorem tendsto_expectation_zero (hr : IsRateMatrix r)
    (h : SolvesMasterEquation (fun _ => r) p (Ici 0)) (h0 : ∀ i, 0 ≤ p 0 i) (hc : 0 < c)
    (hg0 : ∀ i, 0 ≤ g i) (hg : ∀ i, ∑ j, r i j * (g j - g i) ≤ -c * g i) :
    Tendsto (fun t => ∑ i, p t i * g i) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have := he.mul_const (∑ i, p 0 i * g i)
  rw [zero_mul] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact sum_nonneg fun i _ => mul_nonneg (nonneg_of_solves_Ici hr h h0 ht i) (hg0 i)
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact expectation_le_exp hr h h0 hg ht

/-- **Lumping**: if the increments of functions of `φ i` are those of a jump process with the rates
`s`, then the distribution of `φ` solves the master equation with the rates `s`. -/
theorem solvesMasterEquation_map {κ : Type*} [Fintype κ] [DecidableEq κ] (φ : ι → κ)
    {q : κ → κ → ℝ}
    (hL : ∀ i (g : κ → ℝ), ∑ j, r i j * (g (φ j) - g (φ i)) = ∑ l, q (φ i) l * (g l - g (φ i)))
    (h : SolvesMasterEquation (fun _ => r) p s) :
    SolvesMasterEquation (fun _ => q) (fun t k => ∑ i with φ i = k, p t i) s := by
  intro t ht k
  set g : κ → ℝ := fun l => if l = k then 1 else 0 with hg
  have hsum : ∀ w : ι → ℝ, ∑ i with φ i = k, w i = ∑ i, w i * g (φ i) := fun w => by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by simp [hg]
  have hd := hasDerivWithinAt_expectation h ht fun i => g (φ i)
  simp only [hsum]
  refine hd.congr_deriv ?_
  have key : ∀ w : κ → ℝ, masterRHS q w k = ∑ a, w a * ∑ b, q a b * (g b - g a) := fun w => by
    have h1 : masterRHS q w k = ∑ a, masterRHS q w a * g a := by
      simp [hg]
    rw [h1, sum_masterRHS_mul_eq]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    unfold flux
    split_ifs with hab
    · simp [hab]
    · rw [mul_assoc]
  rw [key]
  simp only [hL]
  rw [← sum_fiberwise_of_maps_to (g := φ) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
