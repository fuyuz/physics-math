module

public import PhysicsMath.Mathematics.NegMulLog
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

open Real PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.Canonical

variable {ι : Type*} [Fintype ι]

private theorem sum_neg_mul_log_add_sub {p q : ι → ℝ} (hp : IsDistribution p)
    (hq : IsDistribution q) :
    ∑ i, (-(p i * log (q i)) + (q i - p i)) = -∑ i, p i * log (q i) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    hp.sum_eq_one, hq.sum_eq_one, sub_self, add_zero]

/-- **Gibbs' inequality**: `-∑ pᵢ log pᵢ ≤ -∑ pᵢ log qᵢ` for probability distributions `p` and
`q`. The support of `p` must lie in that of `q`: in Lean `log 0 = 0`, whereas the right side is
infinite in mathematics if `qᵢ = 0 < pᵢ`. -/
theorem entropy_le_neg_sum_mul_log {p q : ι → ℝ} (hp : IsDistribution p)
    (hq : IsDistribution q) (hpq : ∀ i, q i = 0 → p i = 0) :
    entropy p ≤ -∑ i, p i * log (q i) := by
  rw [← sum_neg_mul_log_add_sub hp hq]
  exact Finset.sum_le_sum fun i _ => negMulLog_le_sub (hp.nonneg i) (hq.nonneg i) (hpq i)

/-- Equality holds in Gibbs' inequality if and only if the two distributions are equal. -/
theorem entropy_eq_neg_sum_mul_log_iff {p q : ι → ℝ} (hp : IsDistribution p)
    (hq : IsDistribution q) (hpq : ∀ i, q i = 0 → p i = 0) :
    entropy p = -∑ i, p i * log (q i) ↔ p = q := by
  constructor
  · intro h
    rw [← sum_neg_mul_log_add_sub hp hq, entropy,
      Finset.sum_eq_sum_iff_of_le fun i _ =>
        negMulLog_le_sub (hp.nonneg i) (hq.nonneg i) (hpq i)] at h
    funext i
    by_contra hne
    exact (negMulLog_lt_sub (hp.nonneg i) (hq.nonneg i) (hpq i) hne).ne
      (h i (Finset.mem_univ i))
  · rintro rfl
    rw [entropy, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [negMulLog, neg_mul]

variable [Nonempty ι] {E p : ι → ℝ} {U β : ℝ}

/-- A distribution with the same mean energy as the canonical one has at most its entropy. -/
theorem entropy_le_entropy_canonical (hp : IsDistribution p)
    (hU : meanEnergy E p = meanEnergy E (canonical E β)) :
    entropy p ≤ entropy (canonical E β) := by
  have h := entropy_le_neg_sum_mul_log hp (isDistribution_canonical E β)
    fun i h0 => absurd h0 (canonical_pos E β i).ne'
  rwa [neg_sum_mul_log_canonical E β hp.sum_eq_one, hU, ← entropy_canonical] at h

/-- Among distributions with the same mean energy, only the canonical one attains its entropy. -/
theorem entropy_eq_entropy_canonical_iff (hp : IsDistribution p)
    (hU : meanEnergy E p = meanEnergy E (canonical E β)) :
    entropy p = entropy (canonical E β) ↔ p = canonical E β := by
  rw [← entropy_eq_neg_sum_mul_log_iff hp (isDistribution_canonical E β)
    fun i h0 => absurd h0 (canonical_pos E β i).ne',
    neg_sum_mul_log_canonical E β hp.sum_eq_one, hU, ← entropy_canonical]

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

omit [Nonempty ι] in
/-- Gibbs' inequality with positive weights whose sum is at most one. -/
theorem entropy_le_neg_sum_mul_log_of_sum_le {p w : ι → ℝ} (hp : IsDistribution p)
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i ≤ 1) : entropy p ≤ -∑ i, p i * Real.log (w i) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hp.sum_eq_one
  set W := ∑ i, w i with hW
  have hW0 : 0 < W := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hq : IsDistribution fun i => w i / W :=
    ⟨fun i => (div_pos (hw i) hW0).le, by rw [← Finset.sum_div, ← hW, div_self hW0.ne']⟩
  refine (entropy_le_neg_sum_mul_log hp hq fun i h => absurd h (div_pos (hw i) hW0).ne').trans ?_
  have h : ∀ i, p i * Real.log (w i / W) = p i * Real.log (w i) - p i * Real.log W := fun i => by
    rw [Real.log_div (hw i).ne' hW0.ne', mul_sub]
  simp only [h, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
  have := Real.log_nonpos hW0.le hw1
  linarith

end PhysicsMath.StatisticalMechanics.Canonical
