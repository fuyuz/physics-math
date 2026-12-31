module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Uncertainty

/-!
# One enzyme: the rate of Michaelis and Menten

A single enzyme is free or has a molecule bound. It binds a molecule of the substrate at the rate
`a`, releases it unchanged at the rate `b`, turns it into product and becomes free at the rate `k`,
and binds a molecule of the product at the rate `q`, the reverse of the last step. With the
concentrations of substrate and product held fixed, `a = k₁ s` and `q = k₋₂ p`.

The two ways from the bound to the free enzyme (release and reaction) join the same two states. To
count the molecules of product, the microstate keeps the parity of the number of reaction steps:
`(bound, parity)`. The reaction step flips the parity, the other steps keep it. The counter
`productCount` adds `1` for a reaction step and `-1` for its reverse.

## Physical assumptions
The enzyme is a Markov jump process (`StochasticThermodynamics/Postulates.lean`). The rates are
inputs that describe the system: the concentrations of substrate and product are constants, the
enzyme has no other state, and the rate of binding is proportional to the concentration.

## Main definitions
- `enzymeRates a b k q`, `productCount`: the jump process and its counter
- `productRate a b k q = (a k - b q)/(a + b + k + q)`
- `michaelisConstant k₁ km k₂ = (km + k₂)/k₁`

## Main results
- `sum_currentMoment_productCount`: in the stationary state `E[J_t] = v t`
- `michaelis_menten`: without product `v = k₂ s/(K_M + s)`
- `one_div_michaelis_menten`: the straight line `1/v = 1/k₂ + (K_M/k₂)/s`
- `productRate_reversible`: the rate with rebinding of the product
- `productRate_eq_zero_iff`: **Haldane's relation**: no net product exactly at
  `p/s = k₁ k₂/(k₋₁ k₋₂)`
- `productRate_pos_iff_affinity`, `productRate_neg_iff_affinity`: the sign of the rate is that of
  the affinity

Not covered: several enzymes that interact, a substrate that is used up (see
`MassAction.lean`), an intermediate state with the product bound.

## References
- K. A. Johnson, R. S. Goody, *The Original Michaelis Constant: Translation of the 1913
  Michaelis–Menten Paper*, Biochemistry **50**, 8264 (2011), doi 10.1021/bi201284u
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.EnzymeKinetics

open StochasticThermodynamics Canonical

/-- **The rates of one enzyme.** A microstate is `(bound, parity)`. Binding of substrate `a`,
release `b`, reaction to product `k` (flips the parity), rebinding of product `q` (flips it). -/
def enzymeRates (a b k q : ℝ) (x y : Bool × Bool) : ℝ :=
  if x.1 = y.1 then 0 else
    if x.1 then (if x.2 = y.2 then b else k) else (if x.2 = y.2 then a else q)

/-- The counter of molecules of product: `+1` for a reaction step, `-1` for its reverse. -/
def productCount (x y : Bool × Bool) : ℝ :=
  if x.1 = y.1 ∨ x.2 = y.2 then 0 else if x.1 then 1 else -1

/-- The stationary distribution of one enzyme. -/
noncomputable def enzymeDistribution (a b k q : ℝ) (x : Bool × Bool) : ℝ :=
  if x.1 then (a + q) / (2 * (a + b + k + q)) else (b + k) / (2 * (a + b + k + q))

/-- **The mean rate of product** `(a k - b q)/(a + b + k + q)`. -/
noncomputable def productRate (a b k q : ℝ) : ℝ := (a * k - b * q) / (a + b + k + q)

/-- **The Michaelis constant** `K_M = (k₋₁ + k₂)/k₁`. -/
noncomputable def michaelisConstant (k₁ km k₂ : ℝ) : ℝ := (km + k₂) / k₁

variable {a b k q k₁ km k₂ kq s p : ℝ}

theorem isRateMatrix_enzymeRates (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hq : 0 ≤ q) :
    IsRateMatrix (enzymeRates a b k q) := by
  intro x y _
  unfold enzymeRates
  split_ifs <;> first | exact le_rfl | assumption

/-- With binding of substrate and reaction every microstate is reached from every other one. -/
theorem isIrreducible_enzymeRates (ha : 0 < a) (hk : 0 < k) :
    IsIrreducible (enzymeRates a b k q) := by
  set R : Bool × Bool → Bool × Bool → Prop :=
    fun x y => x ≠ y ∧ 0 < enzymeRates a b k q x y with hR
  have bind : ∀ σ, R (false, σ) (true, σ) := fun σ => ⟨by simp, by simpa [enzymeRates] using ha⟩
  have react : ∀ σ, R (true, σ) (false, !σ) := fun σ =>
    ⟨by simp, by cases σ <;> simpa [enzymeRates] using hk⟩
  have next : ∀ σ, Relation.ReflTransGen R (false, σ) (false, !σ) := fun σ =>
    (Relation.ReflTransGen.single (bind σ)).tail (react σ)
  have free : ∀ σ τ, Relation.ReflTransGen R (false, σ) (false, τ) := by
    intro σ τ
    rcases (show τ = σ ∨ τ = !σ by cases σ <;> cases τ <;> simp) with h | h
    · rw [h]
    · rw [h]
      exact next σ
  rintro ⟨e, σ⟩ ⟨f, τ⟩
  have h1 : Relation.ReflTransGen R (e, σ) (false, false) := by
    cases e
    · exact free σ false
    · exact (Relation.ReflTransGen.single (react σ)).trans (free _ _)
  refine h1.trans ?_
  cases f
  · exact free false τ
  · exact (free false τ).tail (bind τ)

theorem isDistribution_enzymeDistribution (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (hT : 0 < a + b + k + q) : IsDistribution (enzymeDistribution a b k q) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold enzymeDistribution
    split_ifs <;> positivity
  · have h := hT.ne'
    simp only [enzymeDistribution, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
      Bool.false_eq_true, ite_false]
    field_simp
    ring

theorem isStationaryDistribution_enzymeDistribution (a b k q : ℝ) :
    IsStationaryDistribution (enzymeRates a b k q) (enzymeDistribution a b k q) := by
  rintro ⟨e, σ⟩
  cases e <;> cases σ <;>
  · simp [masterRHS, flux, enzymeRates, enzymeDistribution, Fintype.sum_prod_type]
    ring

theorem productCount_antisymm (x y : Bool × Bool) : productCount y x = -productCount x y := by
  revert x y
  rintro ⟨e, σ⟩ ⟨f, τ⟩
  cases e <;> cases σ <;> cases f <;> cases τ <;> simp [productCount]

theorem meanCurrent_productCount (hT : a + b + k + q ≠ 0) :
    meanCurrent (enzymeRates a b k q) (enzymeDistribution a b k q) productCount
      = productRate a b k q := by
  rw [meanCurrent_eq productCount_antisymm]
  simp [flux, enzymeRates, enzymeDistribution, productCount, productRate, Fintype.sum_prod_type]
  field_simp
  ring

/-- **The mean number of molecules of product** that one enzyme in its stationary state has made
after the time `t` is `v t`. -/
theorem sum_currentMoment_productCount (hT : a + b + k + q ≠ 0) (t : ℝ) :
    ∑ x, currentMoment (enzymeRates a b k q) productCount (enzymeDistribution a b k q) 1 t x
      = productRate a b k q * t := by
  rw [sum_currentMoment_one (isStationaryDistribution_enzymeDistribution a b k q)
    productCount_antisymm, meanCurrent_productCount hT]

/-! ### Michaelis and Menten -/

/-- Without product, `a = k₁ s` gives `v = k₂ s/(K_M + s)`. -/
theorem productRate_michaelis_menten (hk₁ : k₁ ≠ 0) :
    productRate (k₁ * s) km k₂ 0 = k₂ * s / (michaelisConstant k₁ km k₂ + s) := by
  have h : michaelisConstant k₁ km k₂ + s = (k₁ * s + km + k₂ + 0) / k₁ := by
    unfold michaelisConstant
    field_simp
    ring
  rw [productRate, h, mul_zero, sub_zero, div_div_eq_mul_div]
  ring

/-- **The law of Michaelis and Menten for one enzyme**: in the stationary state the mean number of
molecules of product after the time `t` is `k₂ s t/(K_M + s)`. -/
theorem michaelis_menten (hk₁ : 0 < k₁) (hkm : 0 ≤ km) (hk₂ : 0 < k₂) (hs : 0 ≤ s) (t : ℝ) :
    ∑ x, currentMoment (enzymeRates (k₁ * s) km k₂ 0) productCount
        (enzymeDistribution (k₁ * s) km k₂ 0) 1 t x
      = k₂ * s / (michaelisConstant k₁ km k₂ + s) * t := by
  have hT : 0 < k₁ * s + km + k₂ + 0 := by
    have := mul_nonneg hk₁.le hs
    linarith
  rw [sum_currentMoment_productCount hT.ne', productRate_michaelis_menten hk₁.ne']

/-- **The double reciprocal plot** is a straight line: `1/v = 1/k₂ + (K_M/k₂)/s`. -/
theorem one_div_michaelis_menten (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hs : s ≠ 0) :
    1 / productRate (k₁ * s) km k₂ 0
      = 1 / k₂ + michaelisConstant k₁ km k₂ / k₂ / s := by
  rw [productRate_michaelis_menten hk₁, one_div_div]
  field_simp
  ring

/-! ### Rebinding of the product -/

theorem productRate_reversible (k₁ km k₂ kq s p : ℝ) :
    productRate (k₁ * s) km k₂ (kq * p)
      = (k₁ * k₂ * s - km * kq * p) / (k₁ * s + km + k₂ + kq * p) := by
  unfold productRate
  ring

/-- **Haldane's relation**: there is no net product exactly if `p/s = k₁ k₂/(k₋₁ k₋₂)`, the
equilibrium of substrate and product. -/
theorem productRate_eq_zero_iff (hkm : km ≠ 0) (hkq : kq ≠ 0) (hs : s ≠ 0)
    (hT : k₁ * s + km + k₂ + kq * p ≠ 0) :
    productRate (k₁ * s) km k₂ (kq * p) = 0 ↔ p / s = k₁ * k₂ / (km * kq) := by
  rw [productRate_reversible, div_eq_zero_iff, or_iff_left hT, sub_eq_zero,
    div_eq_div_iff hs (mul_ne_zero hkm hkq)]
  constructor <;> intro h <;> linear_combination -h

/-- The rate of product is positive exactly if the affinity `log (k₁ s k₂/(k₋₁ k₋₂ p))` of one
turn of the enzyme is positive. -/
theorem productRate_pos_iff_affinity (hk₁ : 0 < k₁) (hkm : 0 < km) (hk₂ : 0 < k₂) (hkq : 0 < kq)
    (hs : 0 < s) (hp : 0 < p) :
    0 < productRate (k₁ * s) km k₂ (kq * p)
      ↔ 0 < Real.log (k₁ * s * k₂ / (km * (kq * p))) := by
  have hT : 0 < k₁ * s + km + k₂ + kq * p := by positivity
  rw [Real.log_pos_iff (by positivity), one_lt_div (by positivity), productRate,
    div_pos_iff_of_pos_right hT, sub_pos]

/-- The rate of product is negative exactly if the affinity is negative. -/
theorem productRate_neg_iff_affinity (hk₁ : 0 < k₁) (hkm : 0 < km) (hk₂ : 0 < k₂) (hkq : 0 < kq)
    (hs : 0 < s) (hp : 0 < p) :
    productRate (k₁ * s) km k₂ (kq * p) < 0
      ↔ Real.log (k₁ * s * k₂ / (km * (kq * p))) < 0 := by
  have hT : 0 < k₁ * s + km + k₂ + kq * p := by positivity
  rw [Real.log_neg_iff (by positivity), div_lt_one (by positivity), productRate,
    div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd hT h.not_gt
    · exact sub_neg.1 h
  · exact fun h => Or.inr ⟨sub_neg.2 h, hT⟩

end PhysicsMath.StatisticalMechanics.EnzymeKinetics
