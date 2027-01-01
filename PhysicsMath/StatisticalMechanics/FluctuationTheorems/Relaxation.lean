module

public import PhysicsMath.StatisticalMechanics.Canonical.Thermodynamics
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Postulates
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.RelativeEntropy

/-!
# Relaxation towards equilibrium and Landauer's principle

The free energy `⟨E⟩ - S/β` is defined for every distribution, not only in equilibrium. At fixed
energy function it never increases in a Markov step for which equilibrium is stationary. Summing
over the steps of a protocol gives a lower bound on the heat released into the bath when the entropy
of the system is reduced: Landauer's principle.

## Physical assumptions
- Markov property and `IsStationary`. Neither detailed balance nor an initial equilibrium is needed.

## Main definitions
- `nonequilibriumFreeEnergy`: `⟨E⟩ - S/β` of an arbitrary distribution

## Main results
- `nonequilibriumFreeEnergy_eq`: it is the equilibrium free energy plus `D (p ‖ p_eq) / β`
- `freeEnergy_le_nonequilibriumFreeEnergy`: it is smallest in equilibrium
- `nonequilibriumFreeEnergy_push_le`: it never increases at fixed energy
- `mul_expect_heat_le`: `β ⟨Q⟩ ≤ S (final) - S (initial)`
- `landauer_bit`: erasing a uniform bit releases at least `(log 2 - S (final)) / β` of heat
- `evolve_pos`: with finite energies no distribution with a zero entry is reached exactly from a
  positive one, so complete erasure is only approached

## References
- R. Landauer, *Irreversibility and heat generation in the computing process*, IBM J. Res. Dev.
  **5**, 183 (1961)
- M. Esposito, C. Van den Broeck, *Second law and Landauer principle far from equilibrium*,
  EPL **95**, 40004 (2011)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems

open Canonical

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- The free energy `⟨E⟩ - S/β` of the distribution `p`, which need not be an equilibrium. -/
noncomputable def nonequilibriumFreeEnergy (E : ι → ℝ) (β : ℝ) (p : ι → ℝ) : ℝ :=
  meanEnergy E p - entropy p / β

variable [Nonempty ι]

/-- `D (p ‖ p_eq) = β ⟨E⟩_p - S(p) + log Z`. -/
theorem relEntropy_canonical (E : ι → ℝ) (β : ℝ) {p : ι → ℝ} (hp : IsDistribution p) :
    relEntropy p (canonical E β)
      = β * meanEnergy E p - entropy p + log (partitionFunction E β) := by
  have h : ∀ i, p i * log (p i / canonical E β i)
      = -negMulLog (p i) - p i * log (canonical E β i) := fun i => by
    rcases eq_or_ne (p i) 0 with hi | hi
    · simp [hi]
    rw [log_div hi (canonical_pos E β i).ne', negMulLog]
    ring
  have h' := neg_sum_mul_log_canonical E β hp.sum_eq_one
  simp only [relEntropy, h, Finset.sum_sub_distrib, Finset.sum_neg_distrib, entropy]
  linarith

/-- The nonequilibrium free energy exceeds the equilibrium one by `D (p ‖ p_eq) / β`. -/
theorem nonequilibriumFreeEnergy_eq (E : ι → ℝ) {β : ℝ} (hβ : β ≠ 0) {p : ι → ℝ}
    (hp : IsDistribution p) :
    nonequilibriumFreeEnergy E β p
      = freeEnergy E β⁻¹ + relEntropy p (canonical E β) / β := by
  rw [nonequilibriumFreeEnergy, freeEnergy, inv_inv, relEntropy_canonical E β hp]
  field_simp
  ring

/-- The free energy of any distribution is at least the equilibrium free energy. -/
theorem freeEnergy_le_nonequilibriumFreeEnergy (E : ι → ℝ) {β : ℝ} (hβ : 0 < β) {p : ι → ℝ}
    (hp : IsDistribution p) : freeEnergy E β⁻¹ ≤ nonequilibriumFreeEnergy E β p := by
  rw [nonequilibriumFreeEnergy_eq E hβ.ne' hp]
  exact le_add_of_nonneg_right (div_nonneg (relEntropy_nonneg hp (isDistribution_canonical E β)
    fun i h => absurd h (canonical_pos E β i).ne') hβ.le)

/-- One step changes `β ⟨E⟩ - S` by a nonpositive amount. This form holds for every real `β`. -/
theorem mul_meanEnergy_sub_entropy_push_le {E : ι → ℝ} {β : ℝ} {M : ι → ι → ℝ}
    (hM : IsTransitionMatrix M) (hstat : IsStationary E β M) {p : ι → ℝ} (hp : IsDistribution p) :
    β * meanEnergy E (push p M) - entropy (push p M) ≤ β * meanEnergy E p - entropy p := by
  have h := relEntropy_push_le hp.nonneg
    (fun i => (canonical_pos E β i).le) (fun i h => absurd h (canonical_pos E β i).ne') hM
    (funext hstat)
  rw [relEntropy_canonical E β (hM.isDistribution_push hp), relEntropy_canonical E β hp] at h
  linarith

/-- At a fixed energy function the free energy of the actual distribution never increases. -/
theorem nonequilibriumFreeEnergy_push_le {E : ι → ℝ} {β : ℝ} (hβ : 0 < β) {M : ι → ι → ℝ}
    (hM : IsTransitionMatrix M) (hstat : IsStationary E β M) {p : ι → ℝ} (hp : IsDistribution p) :
    nonequilibriumFreeEnergy E β (push p M) ≤ nonequilibriumFreeEnergy E β p := by
  have h := mul_meanEnergy_sub_entropy_push_le hM hstat hp
  have key : ∀ q, nonequilibriumFreeEnergy E β q = (β * meanEnergy E q - entropy q) / β :=
    fun q => by rw [nonequilibriumFreeEnergy, sub_div, mul_div_cancel_left₀ _ hβ.ne']
  rw [key, key]
  exact div_le_div_of_nonneg_right h hβ.le

variable {E : Fin (N + 1) → ι → ℝ} {β : ℝ} {M : Fin N → ι → ι → ℝ} {p : ι → ℝ}

omit [Nonempty ι] in
/-- The mean heat is the sum of the changes of the mean energy in the jumps. -/
theorem expect_heat_eq (hstoch : ∀ k, IsTransitionMatrix (M k)) (p : ι → ℝ) :
    expect (pathProb p M) (heat E)
      = ∑ k : Fin N, (meanEnergy (E k.succ) (evolve p M k.succ)
          - meanEnergy (E k.succ) (evolve p M k.castSucc)) := by
  simp only [expect, heat, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_pathProb_mul_step hstoch p k fun a b => E k.succ b - E k.succ a]
  simp only [mul_sub, Finset.sum_sub_distrib, meanEnergy, evolve_succ, push, Finset.sum_mul]
  congr 1
  · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, (hstoch k).sum_row, mul_one]

/-- **Clausius inequality**: `β ⟨Q⟩ ≤ S (final) - S (initial)`, for any initial distribution. -/
theorem mul_expect_heat_le (hstoch : ∀ k, IsTransitionMatrix (M k))
    (hM : ∀ k, IsStationary (E k.succ) β (M k)) (hp : IsDistribution p) :
    β * expect (pathProb p M) (heat E) ≤ entropy (evolve p M (Fin.last N)) - entropy p := by
  have h := sum_succ_sub_castSucc fun k => entropy (evolve p M k)
  rw [evolve_zero] at h
  rw [← h, expect_heat_eq hstoch, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := mul_meanEnergy_sub_entropy_push_le (hstoch k) (hM k)
    (isDistribution_evolve hp hstoch k.castSucc)
  rw [← evolve_succ] at hk
  linarith

/-- **Landauer's principle** for a bit: if the initial distribution is uniform, the heat released
into the bath is at least `(log 2 - S (final)) / β`. For a final state that is nearly certain,
`S (final)` is nearly zero. -/
theorem landauer_bit {E : Fin (N + 1) → Fin 2 → ℝ} {M : Fin N → Fin 2 → Fin 2 → ℝ}
    {p : Fin 2 → ℝ} (hβ : 0 < β) (hstoch : ∀ k, IsTransitionMatrix (M k))
    (hM : ∀ k, IsStationary (E k.succ) β (M k)) (hp : ∀ i, p i = 1 / 2) :
    (log 2 - entropy (evolve p M (Fin.last N))) / β ≤ -expect (pathProb p M) (heat E) := by
  have hdist : IsDistribution p :=
    ⟨fun i => by rw [hp]; norm_num, by simp [hp]⟩
  have hS : entropy p = log 2 := by
    rw [entropy, Fin.sum_univ_two, hp, hp, negMulLog, one_div, log_inv]
    ring
  have h := mul_expect_heat_le hstoch hM hdist
  rw [hS] at h
  rw [div_le_iff₀ hβ]
  linarith

/-- Landauer's principle for the work: if the two states of the bit have the same energy `c` at the
start and at the end, the mean work needed is at least `(log 2 - S (final)) / β`. -/
theorem landauer_bit_work {E : Fin (N + 1) → Fin 2 → ℝ} {M : Fin N → Fin 2 → Fin 2 → ℝ}
    {p : Fin 2 → ℝ} (hβ : 0 < β) (hstoch : ∀ k, IsTransitionMatrix (M k))
    (hM : ∀ k, IsStationary (E k.succ) β (M k)) (hp : ∀ i, p i = 1 / 2) {c : ℝ}
    (hE₀ : ∀ i, E 0 i = c) (hE₁ : ∀ i, E (Fin.last N) i = c) :
    (log 2 - entropy (evolve p M (Fin.last N))) / β ≤ expect (pathProb p M) (work E) := by
  have hsum : ∑ x, pathProb p M x = 1 := by
    rw [sum_pathProb hstoch]; simp [hp]
  have hfirst : expect (pathProb p M) (work E) = -expect (pathProb p M) (heat E) := by
    rw [eq_neg_iff_add_eq_zero]
    simp only [expect, ← Finset.sum_add_distrib, ← mul_add, work_add_heat, hE₀, hE₁, sub_self,
      mul_zero, Finset.sum_const_zero]
  rw [hfirst]
  exact landauer_bit hβ hstoch hM hp

/-- If equilibrium is stationary, a positive distribution stays positive. Hence a distribution with
a zero entry, such as a perfectly erased bit, is never reached exactly. -/
theorem evolve_pos (hstoch : ∀ k, IsTransitionMatrix (M k))
    (hM : ∀ k, IsStationary (E k.succ) β (M k)) (hp : ∀ i, 0 < p i) (k : Fin (N + 1)) (i : ι) :
    0 < evolve p M k i := by
  induction k using Fin.induction generalizing i with
  | zero => exact hp i
  | succ j ih =>
    -- Some microstate jumps to `i`, because the canonical probability of `i` is positive.
    obtain ⟨a, _, ha⟩ : ∃ a ∈ Finset.univ, canonical (E j.succ) β a * M j a i ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero
        ((hM j i).trans_ne (canonical_pos (E j.succ) β i).ne')
    have hMa : 0 < M j a i := ((hstoch j).nonneg a i).lt_of_ne' (right_ne_zero_of_mul ha)
    rw [evolve_succ]
    exact Finset.sum_pos' (fun b _ => mul_nonneg (ih b).le ((hstoch j).nonneg b i))
      ⟨a, Finset.mem_univ a, mul_pos (ih a) hMa⟩

end PhysicsMath.StatisticalMechanics.FluctuationTheorems
