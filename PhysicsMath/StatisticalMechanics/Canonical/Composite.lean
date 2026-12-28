module

public import PhysicsMath.StatisticalMechanics.Canonical.MaximumEntropy
public import PhysicsMath.StatisticalMechanics.Canonical.Temperature

/-!
# Two independent systems

Two systems with microstates `ι`, `κ` and energies `E`, `E'` form a system with microstates
`ι × κ` and energies `E i + E' j`: the interaction energy is neglected.

## Main results
- `marginalFst`, `marginalSnd`: the distributions of the parts of a joint distribution, and
  `meanEnergy_jointEnergy`: the mean energy is the sum of the mean energies in them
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

/-- The distribution of the first system, from the joint distribution `p`. -/
def marginalFst (p : ι × κ → ℝ) (i : ι) : ℝ := ∑ j, p (i, j)

/-- The distribution of the second system, from the joint distribution `p`. -/
def marginalSnd (p : ι × κ → ℝ) (j : κ) : ℝ := ∑ i, p (i, j)

/-- The marginal of the first system is a probability distribution. -/
theorem isDistribution_marginalFst {P : ι × κ → ℝ} (hP : IsDistribution P) :
    IsDistribution (marginalFst P) :=
  ⟨fun _ => Finset.sum_nonneg fun _ _ => hP.nonneg _,
    (Fintype.sum_prod_type P).symm.trans hP.sum_eq_one⟩

/-- The marginal of the second system is a probability distribution. -/
theorem isDistribution_marginalSnd {P : ι × κ → ℝ} (hP : IsDistribution P) :
    IsDistribution (marginalSnd P) :=
  ⟨fun _ => Finset.sum_nonneg fun _ _ => hP.nonneg _,
    (Fintype.sum_prod_type_right P).symm.trans hP.sum_eq_one⟩

/-- A pair can only occur if both of its members can: a nonnegative joint distribution is
supported on the product of its marginals. -/
theorem eq_zero_of_productDistribution_marginal_eq_zero {P : ι × κ → ℝ} (hP : ∀ k, 0 ≤ P k)
    (k : ι × κ) (h : productDistribution (marginalFst P) (marginalSnd P) k = 0) : P k = 0 := by
  obtain ⟨i, j⟩ := k
  rcases mul_eq_zero.mp h with h | h
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hP _).mp h j (Finset.mem_univ _)
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hP _).mp h i (Finset.mem_univ _)

omit [Fintype ι] in
/-- The first marginal of a product is its first factor. -/
theorem marginalFst_productDistribution (p : ι → ℝ) (hq : ∑ j, q j = 1) :
    marginalFst (productDistribution p q) = p := funext fun i => by
  simp only [marginalFst, productDistribution, ← Finset.mul_sum, hq, mul_one]

omit [Fintype κ] in
/-- The second marginal of a product is its second factor. -/
theorem marginalSnd_productDistribution (hp : ∑ i, p i = 1) (q : κ → ℝ) :
    marginalSnd (productDistribution p q) = q := funext fun j => by
  simp only [marginalSnd, productDistribution, ← Finset.sum_mul, hp, one_mul]

/-- The mean energy of two systems without interaction is the sum of the mean energies in the
marginal distributions, also if the two are correlated. -/
theorem meanEnergy_jointEnergy (E : ι → ℝ) (E' : κ → ℝ) (p : ι × κ → ℝ) :
    meanEnergy (jointEnergy E E') p
      = meanEnergy E (marginalFst p) + meanEnergy E' (marginalSnd p) := by
  simp only [meanEnergy, jointEnergy, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => by rw [marginalFst, Finset.sum_mul]
  · rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun j _ => by rw [marginalSnd, Finset.sum_mul]

/-- The mean energies of independent systems add. -/
theorem meanEnergy_productDistribution (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) :
    meanEnergy (jointEnergy E E') (productDistribution p q)
      = meanEnergy E p + meanEnergy E' q := by
  rw [meanEnergy_jointEnergy, marginalFst_productDistribution p hq,
    marginalSnd_productDistribution hp q]

/-- The entropies of independent systems add. -/
theorem entropy_productDistribution (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) :
    entropy (productDistribution p q) = entropy p + entropy q := by
  simp only [entropy, productDistribution, Fintype.sum_prod_type, negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq, one_mul, hp]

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
    rw [meanEnergy_productDistribution hp.isDistribution.sum_eq_one
      hq.isDistribution.sum_eq_one, hp.meanEnergy_eq, hq.meanEnergy_eq]
  obtain ⟨r, hr⟩ := exists_isEquilibrium_of_mem_energyRange (E := jointEnergy E E') ⟨_, hd, hm⟩
  rw [hp.maxEntropy_eq, hq.maxEntropy_eq, hr.maxEntropy_eq,
    ← entropy_productDistribution hp.isDistribution.sum_eq_one hq.isDistribution.sum_eq_one]
  exact hr.entropy_le _ hd hm

variable [Nonempty ι] [Nonempty κ]

/-- The mean energies of two systems at the same `β` add. -/
theorem meanEnergy_canonical_jointEnergy (E : ι → ℝ) (E' : κ → ℝ) (β : ℝ) :
    meanEnergy (jointEnergy E E') (canonical (jointEnergy E E') β)
      = meanEnergy E (canonical E β) + meanEnergy E' (canonical E' β) := by
  rw [canonical_jointEnergy,
    meanEnergy_productDistribution (sum_canonical E β) (sum_canonical E' β)]

/-- The entropies of two systems at the same `β` add. -/
theorem entropy_canonical_jointEnergy (E : ι → ℝ) (E' : κ → ℝ) (β : ℝ) :
    entropy (canonical (jointEnergy E E') β)
      = entropy (canonical E β) + entropy (canonical E' β) := by
  rw [canonical_jointEnergy,
    entropy_productDistribution (sum_canonical E β) (sum_canonical E' β)]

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
  rw [← entropy_productDistribution hp.sum_eq_one hq.sum_eq_one, ← entropy_canonical_jointEnergy]
  refine entropy_le_entropy_canonical (isDistribution_productDistribution hp hq) ?_
  rw [meanEnergy_productDistribution hp.sum_eq_one hq.sum_eq_one, h,
    meanEnergy_canonical_jointEnergy]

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
    rw [meanEnergy_productDistribution (sum_canonical E β₁) (sum_canonical E' β₂),
      meanEnergy_canonical_jointEnergy, hβ]
  have hS : entropy (productDistribution (canonical E β₁) (canonical E' β₂))
      = entropy (canonical (jointEnergy E E') β) := by
    refine le_antisymm (entropy_le_entropy_canonical hd hm) ?_
    rw [entropy_productDistribution (sum_canonical E β₁) (sum_canonical E' β₂),
      entropy_canonical_jointEnergy]
    exact h _ _ (isDistribution_canonical E β) (isDistribution_canonical E' β) hβ
  have heq := (entropy_eq_entropy_canonical_iff hd hm).mp hS
  rw [canonical_jointEnergy] at heq
  -- Its marginals are therefore the canonical distributions at `β`.
  have h₁ : canonical E β₁ = canonical E β := by
    have := congrArg marginalFst heq
    rwa [marginalFst_productDistribution _ (sum_canonical E' _),
      marginalFst_productDistribution _ (sum_canonical E' _)] at this
  have h₂ : canonical E' β₂ = canonical E' β := by
    have := congrArg marginalSnd heq
    rwa [marginalSnd_productDistribution (sum_canonical E _),
      marginalSnd_productDistribution (sum_canonical E _)] at this
  have e₁ : β₁ = β := (strictAnti_meanEnergy_canonical hE).injective
    (congrArg (meanEnergy E) h₁)
  have e₂ : β₂ = β := (strictAnti_meanEnergy_canonical hE').injective
    (congrArg (meanEnergy E') h₂)
  rw [e₁, e₂]

end PhysicsMath.StatisticalMechanics.Canonical
