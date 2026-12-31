module

public import PhysicsMath.StatisticalMechanics.EnzymeKinetics.MichaelisMenten

/-!
# The randomness of one enzyme

The number of molecules of product that one enzyme (`MichaelisMenten.lean`, without rebinding of
the product) has made by the time `t` has the mean `v t`. Its variance grows like `r v t` with
the **randomness** `r = 1 - 2 a k/(a + b + k)²`. For a Poisson process `r = 1`, and `r ≥ 1/2`: the
value of two irreversible steps of equal rate, reached exactly for `b = 0` and `a = k`.

## Physical assumptions
Those of `MichaelisMenten.lean`; the enzyme is in its stationary state.

## Main definitions
- `randomness a b k = 1 - 2 a k/(a + b + k)²`

## Main results
- `tendsto_variance_product`: **`Var(J_t)/t → r v`**
- `one_half_le_randomness`, `randomness_eq_one_half_iff`, `randomness_lt_one`

Not covered: enzymes with more states, rebinding of the product.

## References
- M. J. Schnitzer, S. M. Block, *Statistical Kinetics of Processive Enzymes*, Cold Spring Harb.
  Symp. Quant. Biol. **60**, 793 (1995), doi 10.1101/sqb.1995.060.01.085
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.EnzymeKinetics

open StochasticThermodynamics

variable {a b k : ℝ}

/-- **The randomness parameter** `r = 1 - 2 a k/(a + b + k)²` of one enzyme. -/
noncomputable def randomness (a b k : ℝ) : ℝ := 1 - 2 * a * k / (a + b + k) ^ 2

/-- A solution of the Poisson equation of the counter of product: it depends only on whether a
molecule is bound. -/
private theorem isPoissonSolution_product (ha : a ≠ 0) (hT : a + b + k ≠ 0) :
    IsPoissonSolution (enzymeRates a b k 0) productCount (enzymeDistribution a b k 0)
      (fun x => if x.1 then k / (a + b + k) else 0) := by
  have hc := meanCurrent_productCount (a := a) (b := b) (k := k) (q := 0) (by rwa [add_zero])
  rintro ⟨e, σ⟩
  rw [hc]
  cases e <;> cases σ <;>
    simp [enzymeRates, productCount, productRate, Fintype.sum_prod_type] <;>
    field_simp <;> ring

private theorem currentVariance_product (hT : a + b + k ≠ 0) :
    currentVariance (enzymeRates a b k 0) (enzymeDistribution a b k 0) productCount
        (fun x => if x.1 then k / (a + b + k) else 0)
      = randomness a b k * productRate a b k 0 := by
  simp [currentVariance, flux, enzymeRates, enzymeDistribution, productCount, productRate,
    randomness, Fintype.sum_prod_type]
  field_simp
  ring

/-- **The variance of the number of products** of one enzyme in its stationary state grows like
`r v t`. -/
theorem tendsto_variance_product (ha : 0 < a) (hb : 0 ≤ b) (hk : 0 ≤ k) :
    Tendsto (fun t => accumulatedVariance
        (currentMoment (enzymeRates a b k 0) productCount (enzymeDistribution a b k 0) 1)
        (currentMoment (enzymeRates a b k 0) productCount (enzymeDistribution a b k 0) 2) t / t)
      atTop (𝓝 (randomness a b k * productRate a b k 0)) := by
  have hT : 0 < a + b + k := by linarith
  have hT' : 0 < a + b + k + 0 := by rwa [add_zero]
  have hs := isStationaryDistribution_enzymeDistribution a b k 0
  rw [← currentVariance_product hT.ne']
  exact tendsto_variance_div (isRateMatrix_enzymeRates ha.le hb hk le_rfl)
    (isDistribution_enzymeDistribution ha.le hb hk le_rfl hT') hs productCount_antisymm
    (isPoissonSolution_product ha.ne' hT.ne') (isCurrentMoments_currentMoment hs _)

/-- `r - 1/2 = ((a - k)² + b (b + 2 a + 2 k))/(2 (a + b + k)²)`. -/
private theorem randomness_sub_one_half (hT : a + b + k ≠ 0) :
    randomness a b k - 1 / 2
      = ((a - k) ^ 2 + b * (b + 2 * a + 2 * k)) / (2 * (a + b + k) ^ 2) := by
  unfold randomness
  field_simp
  ring

/-- **One enzyme is never more regular than two irreversible steps of equal rate**: `r ≥ 1/2`. -/
theorem one_half_le_randomness (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hT : a + b + k ≠ 0) :
    1 / 2 ≤ randomness a b k := by
  rw [← sub_nonneg, randomness_sub_one_half hT]
  exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hb (by positivity))) (by positivity)

/-- The bound is reached exactly if the substrate is never released unused and binding is as fast
as the reaction. -/
theorem randomness_eq_one_half_iff (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hT : a + b + k ≠ 0) :
    randomness a b k = 1 / 2 ↔ b = 0 ∧ a = k := by
  have h1 : 0 ≤ b * (b + 2 * a + 2 * k) := mul_nonneg hb (by positivity)
  rw [← sub_eq_zero, randomness_sub_one_half hT, div_eq_zero_iff,
    or_iff_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hT)),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) h1, sq_eq_zero_iff, sub_eq_zero, mul_eq_zero]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h', h⟩
    · exact ⟨by linarith, h⟩
  · rintro ⟨h, h'⟩
    exact ⟨h', Or.inl h⟩

/-- With substrate and reaction the enzyme is more regular than a Poisson process. -/
theorem randomness_lt_one (ha : 0 < a) (hk : 0 < k) (hT : a + b + k ≠ 0) :
    randomness a b k < 1 :=
  sub_lt_self _ (div_pos (by positivity) (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hT).symm))

end PhysicsMath.StatisticalMechanics.EnzymeKinetics
