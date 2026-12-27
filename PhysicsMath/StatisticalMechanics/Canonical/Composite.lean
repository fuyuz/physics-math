module

public import PhysicsMath.StatisticalMechanics.Canonical.MaximumEntropy
public import PhysicsMath.StatisticalMechanics.Canonical.Temperature

/-!
# Two independent systems

Two systems with microstates `ι`, `κ` and energies `E`, `E'` form a system with microstates
`ι × κ` and energies `E i + E' j`: the interaction energy is neglected.

## Main results
- `canonical_jointEnergy`: the canonical distribution is the product of the two canonical
  distributions with the same `β`
- `maxEntropy_add_le`: joining two systems does not decrease the largest total entropy
- `maxEntropy_jointEnergy`: at equal `β`, energies and entropies add
- `entropy_add_le_iff_beta_eq`: two systems that exchange energy have the largest total entropy if
  and only if their values of `β` agree

The last result needs both energies to be non-constant. A system with constant energy cannot take
up energy, and every `β` describes it.

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §9
-/

@[expose] public section

open Real Set

namespace PhysicsMath.StatisticalMechanics.Canonical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {E p : ι → ℝ} {E' q : κ → ℝ}

/-- The energies `E i + E' j` of two systems without interaction energy. -/
def jointEnergy (E : ι → ℝ) (E' : κ → ℝ) (x : ι × κ) : ℝ :=
  E x.1 + E' x.2

/-- The distribution of two independent systems. -/
def productDistribution (p : ι → ℝ) (q : κ → ℝ) (x : ι × κ) : ℝ :=
  p x.1 * q x.2

/-- The product of two probability distributions is a probability distribution. -/
theorem isDistribution_productDistribution (hp : IsDistribution p) (hq : IsDistribution q) :
    IsDistribution (productDistribution p q) :=
  ⟨fun x => mul_nonneg (hp.nonneg _) (hq.nonneg _), by
    simp only [productDistribution, Fintype.sum_prod_type, ← Finset.mul_sum, hq.sum_eq_one,
      mul_one, hp.sum_eq_one]⟩

/-- The mean energies of independent systems add. -/
theorem meanEnergy_productDistribution (hp : IsDistribution p) (hq : IsDistribution q) :
    meanEnergy (jointEnergy E E') (productDistribution p q)
      = meanEnergy E p + meanEnergy E' q := by
  have h : ∀ i j, p i * q j * (E i + E' j) = p i * E i * q j + p i * (q j * E' j) :=
    fun i j => by ring
  simp only [meanEnergy, productDistribution, jointEnergy, Fintype.sum_prod_type, h,
    Finset.sum_add_distrib, ← Finset.mul_sum, hq.sum_eq_one, mul_one, ← Finset.sum_mul,
    hp.sum_eq_one, one_mul]

/-- The entropies of independent systems add. -/
theorem entropy_productDistribution (hp : IsDistribution p) (hq : IsDistribution q) :
    entropy (productDistribution p q) = entropy p + entropy q := by
  simp only [entropy, productDistribution, Fintype.sum_prod_type, negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq.sum_eq_one, one_mul,
    hp.sum_eq_one]

/-- The partition functions multiply. -/
theorem partitionFunction_jointEnergy (E : ι → ℝ) (E' : κ → ℝ) (β : ℝ) :
    partitionFunction (jointEnergy E E') β = partitionFunction E β * partitionFunction E' β := by
  simp only [partitionFunction, jointEnergy, Fintype.sum_prod_type, mul_add, exp_add,
    Finset.sum_mul_sum]

/-- **The canonical distribution of two independent systems** is the product of their canonical
distributions with the same `β`. -/
theorem canonical_jointEnergy (E : ι → ℝ) (E' : κ → ℝ) (β : ℝ) :
    canonical (jointEnergy E E') β = productDistribution (canonical E β) (canonical E' β) := by
  funext x
  rw [productDistribution, canonical, canonical, canonical, partitionFunction_jointEnergy,
    jointEnergy, mul_add, exp_add, div_mul_div_comm]

/-- **Second law** for maximum entropy: the largest entropy of the joint system is at least the sum
of the largest entropies of the parts. Correlations between the parts are allowed in the joint
system. -/
theorem maxEntropy_add_le {U V : ℝ} (hU : U ∈ energyRange E) (hV : V ∈ energyRange E') :
    maxEntropy E U + maxEntropy E' V ≤ maxEntropy (jointEnergy E E') (U + V) := by
  obtain ⟨p, hp⟩ := exists_isEquilibrium_of_mem_energyRange hU
  obtain ⟨q, hq⟩ := exists_isEquilibrium_of_mem_energyRange hV
  have hd := isDistribution_productDistribution hp.isDistribution hq.isDistribution
  have hm : meanEnergy (jointEnergy E E') (productDistribution p q) = U + V := by
    rw [meanEnergy_productDistribution hp.isDistribution hq.isDistribution, hp.meanEnergy_eq,
      hq.meanEnergy_eq]
  obtain ⟨r, hr⟩ := exists_isEquilibrium_of_mem_energyRange (E := jointEnergy E E') ⟨_, hd, hm⟩
  rw [hp.maxEntropy_eq, hq.maxEntropy_eq, hr.maxEntropy_eq,
    ← entropy_productDistribution hp.isDistribution hq.isDistribution]
  exact hr.entropy_le _ hd hm

variable [Nonempty ι] [Nonempty κ]

/-- The mean energies of two systems at the same `β` add. -/
theorem meanEnergy_canonical_jointEnergy (E : ι → ℝ) (E' : κ → ℝ) (β : ℝ) :
    meanEnergy (jointEnergy E E') (canonical (jointEnergy E E') β)
      = meanEnergy E (canonical E β) + meanEnergy E' (canonical E' β) := by
  rw [canonical_jointEnergy, meanEnergy_productDistribution (isDistribution_canonical E β)
    (isDistribution_canonical E' β)]

/-- The entropies of two systems at the same `β` add. -/
theorem entropy_canonical_jointEnergy (E : ι → ℝ) (E' : κ → ℝ) (β : ℝ) :
    entropy (canonical (jointEnergy E E') β)
      = entropy (canonical E β) + entropy (canonical E' β) := by
  rw [canonical_jointEnergy, entropy_productDistribution (isDistribution_canonical E β)
    (isDistribution_canonical E' β)]

/-- If two systems have the same `β`, the largest entropy of the joint system is the sum of the
largest entropies of the parts. -/
theorem maxEntropy_jointEnergy (E : ι → ℝ) (E' : κ → ℝ) (β : ℝ) :
    maxEntropy (jointEnergy E E')
        (meanEnergy E (canonical E β) + meanEnergy E' (canonical E' β))
      = maxEntropy E (meanEnergy E (canonical E β))
        + maxEntropy E' (meanEnergy E' (canonical E' β)) := by
  rw [← meanEnergy_canonical_jointEnergy, maxEntropy_canonical, maxEntropy_canonical,
    maxEntropy_canonical, entropy_canonical_jointEnergy]

/-- Two systems with the same `β` have the largest total entropy among all distributions of the two
with the same total energy. -/
theorem entropy_add_le_of_beta_eq (β : ℝ) (hp : IsDistribution p) (hq : IsDistribution q)
    (h : meanEnergy E p + meanEnergy E' q
      = meanEnergy E (canonical E β) + meanEnergy E' (canonical E' β)) :
    entropy p + entropy q ≤ entropy (canonical E β) + entropy (canonical E' β) := by
  rw [← entropy_productDistribution hp hq, ← entropy_canonical_jointEnergy]
  refine entropy_le_entropy_canonical (isDistribution_productDistribution hp hq) ?_
  rw [meanEnergy_productDistribution hp hq, h, meanEnergy_canonical_jointEnergy]

omit [Fintype ι] [Nonempty ι] [Nonempty κ] in
private theorem sum_productDistribution_right (p : ι → ℝ) (hq : IsDistribution q) (i : ι) :
    ∑ j, productDistribution p q (i, j) = p i := by
  simp only [productDistribution, ← Finset.mul_sum, hq.sum_eq_one, mul_one]

omit [Fintype κ] [Nonempty ι] [Nonempty κ] in
private theorem sum_productDistribution_left (hp : IsDistribution p) (q : κ → ℝ) (j : κ) :
    ∑ i, productDistribution p q (i, j) = q j := by
  simp only [productDistribution, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- **Thermal equilibrium of finite systems**: two systems in the canonical states `β₁` and `β₂`
that may exchange energy have the largest total entropy if and only if `β₁ = β₂`. -/
theorem entropy_add_le_iff_beta_eq (hE : ∃ i j, E i ≠ E j) (hE' : ∃ i j, E' i ≠ E' j)
    (β₁ β₂ : ℝ) :
    (∀ p q, IsDistribution p → IsDistribution q →
      meanEnergy E p + meanEnergy E' q
        = meanEnergy E (canonical E β₁) + meanEnergy E' (canonical E' β₂) →
      entropy p + entropy q ≤ entropy (canonical E β₁) + entropy (canonical E' β₂))
      ↔ β₁ = β₂ := by
  constructor
  swap
  · rintro rfl p q hp hq h
    exact entropy_add_le_of_beta_eq β₁ hp hq h
  intro h
  -- There is a common `β` with the same total energy, by the intermediate value theorem.
  obtain ⟨β, hβ⟩ : ∃ β, meanEnergy E (canonical E β) + meanEnergy E' (canonical E' β)
      = meanEnergy E (canonical E β₁) + meanEnergy E' (canonical E' β₂) := by
    have hA := (strictAnti_meanEnergy_canonical hE).antitone
    have hA' := (strictAnti_meanEnergy_canonical hE').antitone
    have hcont := (continuous_meanEnergy_canonical E).add (continuous_meanEnergy_canonical E')
    refine intermediate_value_univ (max β₁ β₂) (min β₁ β₂) hcont ⟨?_, ?_⟩
    · exact add_le_add (hA (le_max_left _ _)) (hA' (le_max_right _ _))
    · exact add_le_add (hA (min_le_left _ _)) (hA' (min_le_right _ _))
  -- The product of the two states then attains the largest entropy of the joint system.
  have hd := isDistribution_productDistribution (isDistribution_canonical E β₁)
    (isDistribution_canonical E' β₂)
  have hm : meanEnergy (jointEnergy E E')
        (productDistribution (canonical E β₁) (canonical E' β₂))
      = meanEnergy (jointEnergy E E') (canonical (jointEnergy E E') β) := by
    rw [meanEnergy_productDistribution (isDistribution_canonical E β₁)
      (isDistribution_canonical E' β₂), meanEnergy_canonical_jointEnergy, hβ]
  have hS : entropy (productDistribution (canonical E β₁) (canonical E' β₂))
      = entropy (canonical (jointEnergy E E') β) := by
    refine le_antisymm (entropy_le_entropy_canonical hd hm) ?_
    rw [entropy_productDistribution (isDistribution_canonical E β₁)
      (isDistribution_canonical E' β₂), entropy_canonical_jointEnergy]
    exact h _ _ (isDistribution_canonical E β) (isDistribution_canonical E' β) hβ
  have heq := (entropy_eq_entropy_canonical_iff hd hm).mp hS
  rw [canonical_jointEnergy] at heq
  -- Its marginals are therefore the canonical distributions at `β`.
  have h₁ : canonical E β₁ = canonical E β := funext fun i => by
    have := congrArg (fun r => ∑ j, r (i, j)) heq
    simpa only [sum_productDistribution_right _ (isDistribution_canonical E' _)] using this
  have h₂ : canonical E' β₂ = canonical E' β := funext fun j => by
    have := congrArg (fun r => ∑ i, r (i, j)) heq
    simpa only [sum_productDistribution_left (isDistribution_canonical E _)] using this
  have e₁ : β₁ = β := (strictAnti_meanEnergy_canonical hE).injective
    (congrArg (meanEnergy E) h₁)
  have e₂ : β₂ = β := (strictAnti_meanEnergy_canonical hE').injective
    (congrArg (meanEnergy E') h₂)
  rw [e₁, e₂]

end PhysicsMath.StatisticalMechanics.Canonical
