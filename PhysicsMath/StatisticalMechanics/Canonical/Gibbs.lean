module

public import PhysicsMath.StatisticalMechanics.Canonical.Distribution
public import PhysicsMath.StatisticalMechanics.Canonical.Postulates

/-!
# Gibbs' inequality and the maximum entropy property of the canonical distribution

## Main results
- `entropy_le_neg_sum_mul_log`: Gibbs' inequality `-∑ p log p ≤ -∑ p log q`
- `entropy_eq_neg_sum_mul_log_iff`: equality holds only for `p = q`
- `isEquilibrium_canonical`: the canonical distribution is an equilibrium state at its own mean
  energy
- `IsEquilibrium.eq_canonical`: it is the only one

These results hold for every real `β`.

## References
- E. T. Jaynes, *Information Theory and Statistical Mechanics*, Phys. Rev. **106**, 620 (1957)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.Canonical

variable {ι : Type*} [Fintype ι]

/-- The termwise form of Gibbs' inequality. -/
private theorem negMulLog_le_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    negMulLog a ≤ -(a * log b) + (b - a) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hb.le
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rw [log_div hb.ne' ha.ne', mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne'] at h
  rw [negMulLog, neg_mul]
  linarith

/-- The termwise Gibbs inequality is strict unless the two numbers are equal. -/
private theorem negMulLog_lt_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) :
    negMulLog a < -(a * log b) + (b - a) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hb
  have hne : b / a ≠ 1 := fun h => hab ((div_eq_one_iff_eq ha.ne').mp h).symm
  have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hb ha) hne) ha
  rw [log_div hb.ne' ha.ne', mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne'] at h
  rw [negMulLog, neg_mul]
  linarith

private theorem sum_neg_mul_log_add_sub {p q : ι → ℝ} (hp : IsDistribution p)
    (hq : IsDistribution q) :
    ∑ i, (-(p i * log (q i)) + (q i - p i)) = -∑ i, p i * log (q i) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hp.sum_eq_one, hq.sum_eq_one,
    sub_self, add_zero]

/-- **Gibbs' inequality**: `-∑ pᵢ log pᵢ ≤ -∑ pᵢ log qᵢ` for probability distributions `p` and
`q`. All `qᵢ` must be positive: in Lean `log 0 = 0`, whereas the right side is infinite in
mathematics if `qᵢ = 0 < pᵢ`. -/
theorem entropy_le_neg_sum_mul_log {p q : ι → ℝ} (hp : IsDistribution p)
    (hq : IsDistribution q) (hq_pos : ∀ i, 0 < q i) :
    entropy p ≤ -∑ i, p i * log (q i) := by
  rw [← sum_neg_mul_log_add_sub hp hq]
  exact Finset.sum_le_sum fun i _ => negMulLog_le_sub (hp.nonneg i) (hq_pos i)

/-- Equality holds in Gibbs' inequality if and only if the two distributions are equal. -/
theorem entropy_eq_neg_sum_mul_log_iff {p q : ι → ℝ} (hp : IsDistribution p)
    (hq : IsDistribution q) (hq_pos : ∀ i, 0 < q i) :
    entropy p = -∑ i, p i * log (q i) ↔ p = q := by
  constructor
  · intro h
    rw [← sum_neg_mul_log_add_sub hp hq, entropy,
      Finset.sum_eq_sum_iff_of_le fun i _ => negMulLog_le_sub (hp.nonneg i) (hq_pos i)] at h
    funext i
    by_contra hne
    exact (negMulLog_lt_sub (hp.nonneg i) (hq_pos i) hne).ne (h i (Finset.mem_univ i))
  · rintro rfl
    rw [entropy, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [negMulLog, neg_mul]

variable [Nonempty ι] {E p : ι → ℝ} {U β : ℝ}

/-- A distribution with the same mean energy as the canonical one has at most its entropy. -/
theorem entropy_le_entropy_canonical (hp : IsDistribution p)
    (hU : meanEnergy E p = meanEnergy E (canonical E β)) :
    entropy p ≤ entropy (canonical E β) := by
  have h := entropy_le_neg_sum_mul_log hp (isDistribution_canonical E β) (canonical_pos E β)
  rwa [neg_sum_mul_log_canonical E β hp, hU, ← entropy_canonical] at h

/-- Among distributions with the same mean energy, only the canonical one attains its entropy. -/
theorem entropy_eq_entropy_canonical_iff (hp : IsDistribution p)
    (hU : meanEnergy E p = meanEnergy E (canonical E β)) :
    entropy p = entropy (canonical E β) ↔ p = canonical E β := by
  rw [← entropy_eq_neg_sum_mul_log_iff hp (isDistribution_canonical E β) (canonical_pos E β),
    neg_sum_mul_log_canonical E β hp, hU, ← entropy_canonical]

/-- The canonical distribution is an equilibrium state at its own mean energy. In particular, the
postulate is satisfiable. -/
theorem isEquilibrium_canonical (E : ι → ℝ) (β : ℝ) :
    IsEquilibrium E (meanEnergy E (canonical E β)) (canonical E β) :=
  ⟨isDistribution_canonical E β, rfl, fun _ hq hU => entropy_le_entropy_canonical hq hU⟩

/-- An equilibrium state whose mean energy is that of a canonical distribution equals that
distribution. -/
theorem IsEquilibrium.eq_canonical (h : IsEquilibrium E U p)
    (hβ : meanEnergy E (canonical E β) = U) : p = canonical E β := by
  have hU : meanEnergy E p = meanEnergy E (canonical E β) := h.meanEnergy_eq.trans hβ.symm
  refine (entropy_eq_entropy_canonical_iff h.isDistribution hU).mp ?_
  exact le_antisymm (entropy_le_entropy_canonical h.isDistribution hU)
    (h.entropy_le _ (isDistribution_canonical E β) hβ)

end PhysicsMath.StatisticalMechanics.Canonical
