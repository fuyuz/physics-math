module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.StatisticalMechanics.Canonical.Gibbs

/-!
# The largest entropy as a function of the mean energy

This file treats all mean energies that a finite system can have, including the extreme ones, at
which the equilibrium state is not canonical.

## Main definitions
- `energyRange E`: the mean energies of all probability distributions
- `maxEntropy E U`: the largest entropy at mean energy `U`

## Main results
- `exists_isEquilibrium_of_mem_energyRange`: the largest entropy is attained
- `concaveOn_maxEntropy`: it is a concave function of `U`

## References
- E. T. Jaynes, *Information Theory and Statistical Mechanics*, Phys. Rev. **106**, 620 (1957)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.StatisticalMechanics.Canonical

variable {ι : Type*} [Fintype ι] {E p : ι → ℝ} {U : ℝ}

/-- The mean energies that probability distributions on the microstates can have. -/
def energyRange (E : ι → ℝ) : Set ℝ :=
  meanEnergy E '' {p | IsDistribution p}

/-- The largest entropy of a probability distribution with mean energy `U`. It is meaningful for
`U` in `energyRange E` only. -/
noncomputable def maxEntropy (E : ι → ℝ) (U : ℝ) : ℝ :=
  sSup (entropy '' {p | IsDistribution p ∧ meanEnergy E p = U})

/-- The entropy of an equilibrium state is the largest entropy at its mean energy. -/
theorem IsEquilibrium.maxEntropy_eq (h : IsEquilibrium E U p) : maxEntropy E U = entropy p :=
  IsGreatest.csSup_eq ⟨⟨p, ⟨h.isDistribution, h.meanEnergy_eq⟩, rfl⟩,
    fun _ ⟨q, hq, hS⟩ => hS ▸ h.entropy_le q hq.1 hq.2⟩

private theorem isCompact_distributions (E : ι → ℝ) (U : ℝ) :
    IsCompact {p : ι → ℝ | IsDistribution p ∧ meanEnergy E p = U} := by
  have hcube : IsCompact (univ.pi fun _ : ι => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hset : {p : ι → ℝ | IsDistribution p ∧ meanEnergy E p = U}
      = (univ.pi fun _ : ι => Icc (0 : ℝ) 1)
        ∩ ((⋂ i, {p | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} ∩ {p | meanEnergy E p = U}) := by
    ext p
    constructor
    · rintro ⟨hp, hU⟩
      refine ⟨fun i _ => ⟨hp.nonneg i, ?_⟩, ⟨mem_iInter.mpr hp.nonneg, hp.sum_eq_one⟩, hU⟩
      exact hp.sum_eq_one ▸
        Finset.single_le_sum (fun j _ => hp.nonneg j) (Finset.mem_univ i)
    · rintro ⟨_, ⟨h₀, h₁⟩, hU⟩
      exact ⟨⟨mem_iInter.mp h₀, h₁⟩, hU⟩
  rw [hset]
  refine hcube.inter_right (IsClosed.inter (IsClosed.inter ?_ ?_) ?_)
  · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by unfold meanEnergy; fun_prop) continuous_const

/-- At every mean energy that the system can have there is an equilibrium state. -/
theorem exists_isEquilibrium_of_mem_energyRange (hU : U ∈ energyRange E) :
    ∃ p, IsEquilibrium E U p := by
  obtain ⟨q, hq, hqU⟩ := hU
  have hcont : Continuous (entropy (ι := ι)) := by
    unfold entropy; fun_prop
  obtain ⟨p, hp, hmax⟩ := (isCompact_distributions E U).exists_isMaxOn ⟨q, hq, hqU⟩
    hcont.continuousOn
  exact ⟨p, hp.1, hp.2, fun r hr hrU => hmax ⟨hr, hrU⟩⟩

private theorem isDistribution_mix {q : ι → ℝ} (hp : IsDistribution p) (hq : IsDistribution q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : IsDistribution (a • p + b • q) := by
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.nonneg i)) (mul_nonneg hb (hq.nonneg i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.sum_eq_one, hq.sum_eq_one, mul_one, hab]

private theorem meanEnergy_mix (E p q : ι → ℝ) (a b : ℝ) :
    meanEnergy E (a • p + b • q) = a * meanEnergy E p + b * meanEnergy E q := by
  simp only [meanEnergy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The entropy is a concave function of the distribution. -/
theorem entropy_mix_le {q : ι → ℝ} (hp : IsDistribution p) (hq : IsDistribution q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * entropy p + b * entropy q ≤ entropy (a • p + b • q) := by
  simp only [entropy, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    concaveOn_negMulLog.2 (hp.nonneg i) (hq.nonneg i) ha hb hab

/-- The mean energies of a system form an interval. -/
theorem convex_energyRange (E : ι → ℝ) : Convex ℝ (energyRange E) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  exact ⟨_, isDistribution_mix hp hq ha hb hab, meanEnergy_mix E p q a b⟩

/-- **The largest entropy is a concave function of the mean energy.** -/
theorem concaveOn_maxEntropy (E : ι → ℝ) : ConcaveOn ℝ (energyRange E) (maxEntropy E) := by
  refine ⟨convex_energyRange E, fun U hU V hV a b ha hb hab => ?_⟩
  obtain ⟨p, hp⟩ := exists_isEquilibrium_of_mem_energyRange hU
  obtain ⟨q, hq⟩ := exists_isEquilibrium_of_mem_energyRange hV
  have hm := isDistribution_mix hp.isDistribution hq.isDistribution ha hb hab
  have hmU : meanEnergy E (a • p + b • q) = a • U + b • V := by
    rw [meanEnergy_mix, hp.meanEnergy_eq, hq.meanEnergy_eq, smul_eq_mul, smul_eq_mul]
  obtain ⟨r, hr⟩ := exists_isEquilibrium_of_mem_energyRange (E := E) ⟨_, hm, hmU⟩
  rw [hp.maxEntropy_eq, hq.maxEntropy_eq, hr.maxEntropy_eq, smul_eq_mul, smul_eq_mul]
  exact (entropy_mix_le hp.isDistribution hq.isDistribution ha hb hab).trans
    (hr.entropy_le _ hm hmU)

/-- The largest entropy at the mean energy of a canonical distribution is its entropy. -/
theorem maxEntropy_canonical [Nonempty ι] (E : ι → ℝ) (β : ℝ) :
    maxEntropy E (meanEnergy E (canonical E β)) = entropy (canonical E β) :=
  (isEquilibrium_canonical E β).maxEntropy_eq

end PhysicsMath.StatisticalMechanics.Canonical
