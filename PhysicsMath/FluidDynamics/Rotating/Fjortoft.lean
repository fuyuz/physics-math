module

public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Fjørtoft's theorem: large scales grow in two dimensions

A flow in two dimensions keeps both its energy `E = Σ E(k)` and its enstrophy `Z = Σ k² E(k)`
(`Conservation2D.lean` proves this for the integrals of smooth periodic flows). For a
distribution of the energy over wave numbers `k` this has consequences:

* only the part `Z/K²` of the energy can be at wave numbers `≥ K`;
* if energy leaves one wave number and no other loses any, both larger and smaller wave numbers
  receive some;
* among three wave numbers `k₀ < k₁ < k₂`, `ΔE₀/ΔE₂ = (k₂² − k₁²)/(k₁² − k₀²)`.

So energy cannot cascade to small scales alone.

## Physical assumptions
The statements are about a finite or summable distribution of energy over wave numbers with the
enstrophy `Σ k² E(k)`. That the energy and the enstrophy of a flow are such sums over its Fourier
modes (Parseval) is an input; it is **not proved here**.

## Main results
- `energy_above_le`
- `exists_gain_above_and_below`
- `three_mode_transfer`

## Not covered
The direction of the transfer in time, and the spectra of turbulence.

## References
- R. Fjørtoft, *On the Changes in the Spectral Distribution of Kinetic Energy for
  Twodimensional, Nondivergent Flow*, Tellus **5**, 225 (1953)
-/

@[expose] public section

open Set

namespace PhysicsMath.FluidDynamics.Rotating

variable {ι : Type*} {k E : ι → ℝ}

/-- **The energy at small scales is bounded by the enstrophy**: the energy at wave numbers `≥ K`
is at most `Z/K²`. -/
theorem energy_above_le (hE : ∀ i, 0 ≤ E i) (hZ : Summable fun i => k i ^ 2 * E i) {K : ℝ}
    (hK : 0 < K) :
    ∑' i, {i | K ≤ k i}.indicator E i ≤ (∑' i, k i ^ 2 * E i) / K ^ 2 := by
  have le : ∀ i, {i | K ≤ k i}.indicator E i ≤ k i ^ 2 * E i / K ^ 2 := by
    intro i
    rw [indicator_apply]
    split
    next h =>
      rw [le_div_iff₀ (pow_pos hK 2), mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK.le h 2) (hE i)
    next => exact div_nonneg (mul_nonneg (sq_nonneg _) (hE i)) (sq_nonneg _)
  have s : Summable ({i | K ≤ k i}.indicator E) :=
    .of_nonneg_of_le (fun i => indicator_nonneg (fun j _ => hE j) i) le (hZ.div_const _)
  rw [← tsum_div_const]
  exact s.tsum_le_tsum le (hZ.div_const _)

/-- **Energy that leaves one wave number goes both ways**: if the changes `ΔE` keep the energy and
the enstrophy, are negative at the wave number `k i₁` and nonnegative at all others, then some
larger and some smaller wave number receive energy. -/
theorem exists_gain_above_and_below {ΔE : ι → ℝ} {i₁ : ι} (hk : ∀ i, 0 < k i)
    (hne : ∀ i ≠ i₁, k i ≠ k i₁) (hE : HasSum ΔE 0)
    (hZ : HasSum (fun i => k i ^ 2 * ΔE i) 0) (h1 : ΔE i₁ < 0) (h : ∀ i ≠ i₁, 0 ≤ ΔE i) :
    (∃ i, k i < k i₁ ∧ 0 < ΔE i) ∧ ∃ i, k i₁ < k i ∧ 0 < ΔE i := by
  have sum : HasSum (fun i => (k i ^ 2 - k i₁ ^ 2) * ΔE i) 0 := by
    have d := hZ.sub (hE.mul_left (k i₁ ^ 2))
    rw [mul_zero, sub_zero] at d
    simpa only [sub_mul] using d
  have sq_ne : ∀ i ≠ i₁, k i ^ 2 - k i₁ ^ 2 ≠ 0 := fun i hi e =>
    hne i hi ((pow_left_inj₀ (hk i).le (hk i₁).le two_ne_zero).1 (sub_eq_zero.1 e))
  -- all the terms cannot have the same sign
  have both : ∀ σ : ℝ, σ ≠ 0 → ¬ ∀ i, 0 ≤ σ * ((k i ^ 2 - k i₁ ^ 2) * ΔE i) := by
    intro σ hσ hpos
    have z := (hasSum_zero_iff_of_nonneg hpos).1 (by simpa using sum.mul_left σ)
    have others : ∀ i ≠ i₁, ΔE i = 0 := fun i hi => by
      have e := congrFun z i
      exact (mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hσ)).resolve_left (sq_ne i hi)
    exact h1.ne ((hasSum_single i₁ others).unique hE)
  have sq_lt : ∀ {a b : ι}, k a < k b → k a ^ 2 - k b ^ 2 < 0 := fun hab =>
    sub_neg.2 (pow_lt_pow_left₀ hab (hk _).le two_ne_zero)
  constructor
  · by_contra hc
    push Not at hc
    refine both 1 one_ne_zero fun i => ?_
    rw [one_mul]
    by_cases hi : i = i₁
    · simp [hi]
    rcases lt_or_gt_of_ne (hne i hi) with hlt | hgt
    · rw [le_antisymm (hc i hlt) (h i hi), mul_zero]
    · exact mul_nonneg (sub_pos.2 (pow_lt_pow_left₀ hgt (hk _).le two_ne_zero)).le (h i hi)
  · by_contra hc
    push Not at hc
    refine both (-1) (neg_ne_zero.2 one_ne_zero) fun i => ?_
    rw [neg_one_mul, neg_nonneg]
    by_cases hi : i = i₁
    · simp [hi]
    rcases lt_or_gt_of_ne (hne i hi) with hlt | hgt
    · exact mul_nonpos_of_nonpos_of_nonneg (sq_lt hlt).le (h i hi)
    · rw [le_antisymm (hc i hgt) (h i hi), mul_zero]

/-- **Three wave numbers**: if the changes of the energy at `k₀, k₁, k₂` keep the energy and the
enstrophy, then `ΔE₀ (k₁² − k₀²) = ΔE₂ (k₂² − k₁²)`. -/
theorem three_mode_transfer {k₀ k₁ k₂ ΔE₀ ΔE₁ ΔE₂ : ℝ} (hE : ΔE₀ + ΔE₁ + ΔE₂ = 0)
    (hZ : k₀ ^ 2 * ΔE₀ + k₁ ^ 2 * ΔE₁ + k₂ ^ 2 * ΔE₂ = 0) :
    ΔE₀ * (k₁ ^ 2 - k₀ ^ 2) = ΔE₂ * (k₂ ^ 2 - k₁ ^ 2) := by
  linear_combination k₁ ^ 2 * hE - hZ

end PhysicsMath.FluidDynamics.Rotating
