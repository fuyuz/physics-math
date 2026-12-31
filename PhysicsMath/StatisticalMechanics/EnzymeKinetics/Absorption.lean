module

public import PhysicsMath.StatisticalMechanics.EscapeRates.FirstPassage

/-!
# The probability to end in an absorbing state

A jump process with finitely many states, some of which it never leaves. If every state is connected
with these absorbing states, and `h` is **harmonic** elsewhere, `∑ j, r i j (h j - h i) = 0`, then
the mean of `h(X_t)` is conserved and the probability to be in a transient state tends to zero.
So if `h` is `1` at one absorbing state and `0` at the others, `h` of the initial state is the
probability to end there.

## Physical assumptions
The master equation of a Markov jump process (`StochasticThermodynamics/Postulates.lean`).

## Main results
- `tendsto_probability_absorbed`: `P(X_t = T) → ∑ i, p 0 i h i`
- `eq_of_harmonic`: a harmonic function is determined by its values at the absorbing states
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.EnzymeKinetics

open StochasticThermodynamics EscapeRates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {A : Finset ι} {h g : ι → ℝ}

omit [Fintype ι] in
theorem absorbingRates_eq_self (habs : ∀ i ∈ A, ∀ j, r i j = 0) : absorbingRates A r = r := by
  funext i j
  unfold absorbingRates
  split_ifs with hi
  exacts [(habs i hi j).symm, rfl]

/-- **A harmonic function is determined by its values at the absorbing states**, if they can be
reached from every state. -/
theorem eq_of_harmonic (hr : IsRateMatrix r) (habs : ∀ i ∈ A, ∀ j, r i j = 0) (hc : CanReach r A)
    (hh : ∀ i ∉ A, ∑ j, r i j * (h j - h i) = 0) (hg : ∀ i ∉ A, ∑ j, r i j * (g j - g i) = 0)
    (hb : ∀ a ∈ A, h a = g a) : h = g := by
  have hr' : IsRateMatrix (absorbingRates A r) := by rwa [absorbingRates_eq_self habs]
  obtain ⟨τ, hτ, huniq⟩ := existsUnique_solvesBackwardEquation hr' hc
  have h' : SolvesBackwardEquation r A (fun i => τ i + (h i - g i)) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [hτ.boundary i hi, hb i hi, sub_self, add_zero]
    have e : ∀ j, r i j * (τ j + (h j - g j) - (τ i + (h i - g i)))
        = r i j * (τ j - τ i) + (r i j * (h j - h i) - r i j * (g j - g i)) := fun j => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, hτ.equation i hi, hh i hi,
      hg i hi, sub_self, add_zero]
  funext i
  have := congrFun (huniq _ h') i
  linarith

/-- **The probability to end in the absorbing state `T`** is the mean, over the initial
distribution, of the harmonic function that is `1` at `T` and `0` at the other absorbing states. -/
theorem tendsto_probability_absorbed (hr : IsRateMatrix r) (habs : ∀ i ∈ A, ∀ j, r i j = 0)
    (hc : CanReach r A) (hh : ∀ i ∉ A, ∑ j, r i j * (h j - h i) = 0) {T : ι} (hT : T ∈ A)
    (hT1 : h T = 1) (hA0 : ∀ a ∈ A, a ≠ T → h a = 0) {p : ℝ → ι → ℝ}
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0)) (hp0 : ∀ i, 0 ≤ p 0 i) :
    Tendsto (fun t => p t T) atTop (𝓝 (∑ i, p 0 i * h i)) := by
  have hr' : IsRateMatrix (absorbingRates A r) := by rwa [absorbingRates_eq_self habs]
  -- the mean of `h` is conserved
  have hcons : ∀ t, 0 ≤ t → ∑ i, p t i * h i = ∑ i, p 0 i * h i := by
    intro t ht
    have hzero : ∀ u i, p u i * ∑ j, r i j * (h j - h i) = 0 := fun u i => by
      by_cases hi : i ∈ A
      · simp [habs i hi]
      · rw [hh i hi, mul_zero]
    have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u => ∑ i, p u i * h i) 0 (Ici 0) u :=
      fun u hu => (hasDerivWithinAt_expectation hp hu h).congr_deriv
        (Finset.sum_eq_zero fun i _ => hzero u i)
    exact constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun u hu => (hd u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun u hu => (hd u hu.1).mono (Ici_subset_Ici.2 hu.1)) t ⟨ht, le_rfl⟩
  -- the transient states empty
  obtain ⟨τ, hτ, -⟩ := existsUnique_solvesBackwardEquation hr' hc
  obtain ⟨C, κ, hκ, hdecay⟩ := exists_survivalProbability_le_exp hτ hr'
  have hp' : SolvesMasterEquation (fun _ => absorbingRates A r) p (Ici 0) := by
    rwa [absorbingRates_eq_self habs]
  have htrans : ∀ i ∉ A, Tendsto (fun t => p t i) atTop (𝓝 0) := by
    intro i hi
    have he : Tendsto (fun t : ℝ => C * survivalProbability A p 0 * Real.exp (-κ * t)) atTop
        (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hκ))).const_mul
          (C * survivalProbability A p 0)
      rwa [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact nonneg_of_solves_Ici hr hp hp0 ht i
    · filter_upwards [eventually_ge_atTop 0] with t ht
      refine le_trans ?_ (hdecay p hp' hp0 t ht)
      exact Finset.single_le_sum (f := p t) (fun j _ => nonneg_of_solves_Ici hr hp hp0 ht j)
        (Finset.mem_compl.2 hi)
  have hrest : Tendsto (fun t => ∑ i ∈ Aᶜ, p t i * h i) atTop (𝓝 0) := by
    have := tendsto_finsetSum Aᶜ fun i hi =>
      (htrans i (Finset.mem_compl.1 hi)).mul_const (h i)
    simpa using this
  have := hrest.const_sub (∑ i, p 0 i * h i)
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hA : ∑ i ∈ A, p t i * h i = p t T := by
    rw [Finset.sum_eq_single_of_mem T hT fun a ha hne => by rw [hA0 a ha hne, mul_zero], hT1,
      mul_one]
  rw [← hcons t ht, ← Finset.sum_add_sum_compl A, hA, add_sub_cancel_right]

end PhysicsMath.StatisticalMechanics.EnzymeKinetics
