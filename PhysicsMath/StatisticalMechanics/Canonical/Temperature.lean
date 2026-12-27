module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.StatisticalMechanics.Canonical.Fluctuation
public import PhysicsMath.StatisticalMechanics.Canonical.Gibbs

/-!
# The inverse temperature of an equilibrium state

The parameter `β` of an equilibrium state is determined by its mean energy `U`.

## Main results
- `exists_meanEnergy_canonical_eq`: every `U` strictly between the minimal and the maximal energy is
  the mean energy of some canonical distribution
- `IsEquilibrium.exists_eq_canonical`: hence every equilibrium state at such a `U` is canonical
- `strictAnti_meanEnergy_canonical`: if the energy is not constant, `U` decreases strictly with `β`
- `existsUnique_meanEnergy_canonical_eq`: then `β` is unique
- `beta_pos_iff`: `β > 0` exactly if `U` is below the mean energy at `β = 0`

## Sign of `β`
`β` can have either sign. `β > 0`, that is a positive temperature `T = 1/β`, holds only if `U` is
smaller than the unweighted average of the energies (the mean energy at `β = 0`). At that average
`β = 0` and no finite `T` exists. Above it, `β` is negative: the state still maximizes the entropy,
but `1/β` is not an ordinary temperature.

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §28, §73
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.Canonical

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E p : ι → ℝ} {U : ℝ}

/-- The mean energy of the canonical distribution depends continuously on `β`. -/
theorem continuous_meanEnergy_canonical (E : ι → ℝ) :
    Continuous fun β => meanEnergy E (canonical E β) :=
  continuous_iff_continuousAt.mpr fun β =>
    (hasStrictDerivAt_meanEnergy_canonical E β).hasDerivAt.continuousAt

/-- `U β - U` has the sign of `∑ (Eᵢ - U) exp (-β (Eᵢ - U))`. -/
private theorem meanEnergy_canonical_sub (E : ι → ℝ) (U β : ℝ) :
    meanEnergy E (canonical E β) - U
      = (∑ i, (E i - U) * exp (-β * (E i - U))) * (exp (-β * U) / partitionFunction E β) := by
  have hterm : ∀ i, (E i - U) * exp (-β * (E i - U)) * exp (-β * U)
      = exp (-β * E i) * E i - U * exp (-β * E i) := fun i => by
    have : exp (-β * (E i - U)) * exp (-β * U) = exp (-β * E i) := by
      rw [← exp_add]; ring_nf
    rw [mul_assoc, this]; ring
  rw [← mul_div_assoc, Finset.sum_mul]
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← partitionFunction, sub_div, mul_div_cancel_right₀ _ (partitionFunction_pos E β).ne',
    meanEnergy_canonical]

omit [Nonempty ι] in
/-- If some energy lies below `U`, the sum `∑ (Eᵢ - U) exp (-β (Eᵢ - U))` is negative for a large
enough `β`. -/
private theorem exists_sum_neg (h : ∃ i, E i < U) :
    ∃ β, ∑ i, (E i - U) * exp (-β * (E i - U)) < 0 := by
  classical
  obtain ⟨k, hk⟩ := h
  set a := U - E k with ha
  have ha_pos : 0 < a := sub_pos.mpr hk
  set C := ∑ i, |E i - U| with hC
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set β := C / a ^ 2 with hβ
  have hβ_nonneg : 0 ≤ β := div_nonneg hC_nonneg (sq_nonneg _)
  refine ⟨β, ?_⟩
  -- Every other term is at most `|Eᵢ - U|`.
  have hbound : ∀ i, (E i - U) * exp (-β * (E i - U)) ≤ |E i - U| := fun i => by
    rcases le_total (E i - U) 0 with hi | hi
    · exact (mul_nonpos_of_nonpos_of_nonneg hi (exp_pos _).le).trans (abs_nonneg _)
    · have hexp : exp (-β * (E i - U)) ≤ 1 :=
        exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hβ_nonneg hi))
      exact (mul_le_of_le_one_right hi hexp).trans (le_abs_self _)
  have hrest : ∑ i ∈ Finset.univ.erase k, (E i - U) * exp (-β * (E i - U)) ≤ C :=
    (Finset.sum_le_sum fun i _ => hbound i).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _)
  -- The term of the microstate `k` outweighs them.
  have hlarge : C < a * exp (β * a) := by
    have h₁ : a * (β * a + 1) = C + a := by
      rw [hβ]; field_simp
    have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (β * a)) ha_pos.le
    linarith
  have hk_term : (E k - U) * exp (-β * (E k - U)) = -(a * exp (β * a)) := by
    have h₁ : E k - U = -a := by rw [ha]; ring
    rw [h₁, neg_mul_neg, neg_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk_term]
  linarith

private theorem exists_meanEnergy_canonical_lt (h : ∃ i, E i < U) :
    ∃ β, meanEnergy E (canonical E β) < U := by
  obtain ⟨β, hβ⟩ := exists_sum_neg h
  refine ⟨β, sub_neg.mp ?_⟩
  rw [meanEnergy_canonical_sub]
  exact mul_neg_of_neg_of_pos hβ (div_pos (exp_pos _) (partitionFunction_pos E β))

private theorem exists_lt_meanEnergy_canonical (h : ∃ i, U < E i) :
    ∃ β, U < meanEnergy E (canonical E β) := by
  -- Apply the previous bound to the energies `-E` and reverse the sign of `β`.
  obtain ⟨β, hβ⟩ := exists_sum_neg (E := fun i => -E i) (U := -U)
    (h.imp fun _ hi => neg_lt_neg hi)
  refine ⟨-β, sub_pos.mp ?_⟩
  rw [meanEnergy_canonical_sub]
  refine mul_pos ?_ (div_pos (exp_pos _) (partitionFunction_pos E _))
  have hflip : ∑ i, (-E i - -U) * exp (-β * (-E i - -U))
      = -∑ i, (E i - U) * exp (- -β * (E i - U)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₁ : -β * (-E i - -U) = - -β * (E i - U) := by ring
    rw [h₁]; ring
  rw [hflip] at hβ
  exact neg_lt_zero.mp hβ

/-- Every `U` strictly between the minimal and the maximal energy is the mean energy of a canonical
distribution. -/
theorem exists_meanEnergy_canonical_eq (hmin : ∃ i, E i < U) (hmax : ∃ i, U < E i) :
    ∃ β, meanEnergy E (canonical E β) = U := by
  obtain ⟨a, ha⟩ := exists_meanEnergy_canonical_lt hmin
  obtain ⟨b, hb⟩ := exists_lt_meanEnergy_canonical hmax
  exact intermediate_value_univ a b (continuous_meanEnergy_canonical E) ⟨ha.le, hb.le⟩

/-- Every equilibrium state whose mean energy lies strictly between the minimal and the maximal
energy is a canonical distribution. -/
theorem IsEquilibrium.exists_eq_canonical (h : IsEquilibrium E U p) (hmin : ∃ i, E i < U)
    (hmax : ∃ i, U < E i) : ∃ β, p = canonical E β :=
  let ⟨β, hβ⟩ := exists_meanEnergy_canonical_eq hmin hmax
  ⟨β, h.eq_canonical hβ⟩

/-- At every mean energy strictly between the minimal and the maximal energy there is an
equilibrium state. -/
theorem exists_isEquilibrium (hmin : ∃ i, E i < U) (hmax : ∃ i, U < E i) :
    ∃ p, IsEquilibrium E U p := by
  obtain ⟨β, rfl⟩ := exists_meanEnergy_canonical_eq hmin hmax
  exact ⟨_, isEquilibrium_canonical E β⟩

/-- If the energy is not constant, its variance in the canonical distribution is positive. -/
theorem energyVariance_canonical_pos (hE : ∃ i j, E i ≠ E j) (β : ℝ) :
    0 < energyVariance E (canonical E β) := by
  obtain ⟨i, j, hij⟩ := hE
  obtain ⟨k, hk⟩ : ∃ k, E k ≠ meanEnergy E (canonical E β) := by
    by_contra h
    push Not at h
    exact hij ((h i).trans (h j).symm)
  refine Finset.sum_pos' (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · exact mul_nonneg (canonical_pos E β i).le (sq_nonneg _)
  · exact mul_pos (canonical_pos E β k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))

/-- If the energy is not constant, the mean energy decreases strictly with `β`. -/
theorem strictAnti_meanEnergy_canonical (hE : ∃ i j, E i ≠ E j) :
    StrictAnti fun β => meanEnergy E (canonical E β) :=
  strictAnti_of_deriv_neg fun β => by
    rw [(hasStrictDerivAt_meanEnergy_canonical E β).hasDerivAt.deriv]
    exact neg_neg_of_pos (energyVariance_canonical_pos hE β)

/-- If the energy is not constant, the `β` of a mean energy strictly between the minimal and the
maximal energy is unique. -/
theorem existsUnique_meanEnergy_canonical_eq (hmin : ∃ i, E i < U) (hmax : ∃ i, U < E i) :
    ∃! β, meanEnergy E (canonical E β) = U := by
  obtain ⟨i, hi⟩ := hmin
  obtain ⟨j, hj⟩ := hmax
  have hE : ∃ i j, E i ≠ E j := ⟨i, j, (hi.trans hj).ne⟩
  obtain ⟨β, hβ⟩ := exists_meanEnergy_canonical_eq ⟨i, hi⟩ ⟨j, hj⟩
  exact ⟨β, hβ, fun γ hγ => (strictAnti_meanEnergy_canonical hE).injective (hγ.trans hβ.symm)⟩

/-- The temperature is positive exactly if the mean energy is below its value at `β = 0`. -/
theorem beta_pos_iff (hE : ∃ i j, E i ≠ E j) (β : ℝ) :
    0 < β ↔ meanEnergy E (canonical E β) < meanEnergy E (canonical E 0) :=
  (strictAnti_meanEnergy_canonical hE).lt_iff_gt.symm

omit [Nonempty ι] in
/-- At `β = 0` all microstates are equally probable. -/
theorem canonical_zero (E : ι → ℝ) (i : ι) : canonical E 0 i = (Fintype.card ι : ℝ)⁻¹ := by
  simp [canonical, partitionFunction]

end PhysicsMath.StatisticalMechanics.Canonical
