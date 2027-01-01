module

public import PhysicsMath.Mathematics.PeriodicLinearEquation

/-!
# The positive periodic solution of `v' = s - K v`

For a continuous function `K` with the period `ℓ` and a constant `s` that has the same sign as the
integral of `K` over a period, the equation `v' = s - K v` has a positive solution with the period
`ℓ`. Pure analysis; no physical assumption is used.

## Main results
- `exists_pos_periodic_solution`
-/

@[expose] public section

open Function Real

namespace PhysicsMath.Mathematics

/-- **The positive periodic solution** of `v' = s - K v` exists if `s ∫₀^ℓ K > 0`. -/
theorem exists_pos_periodic_solution {K : ℝ → ℝ} {ℓ s : ℝ} (hK : Continuous K)
    (hper : Periodic K ℓ) (hℓ : 0 < ℓ) (hs : 0 < s * ∫ x in 0..ℓ, K x) :
    ∃ v : ℝ → ℝ, Periodic v ℓ ∧ (∀ x, 0 < v x) ∧ ∀ x, HasDerivAt v (s - K x * v x) x := by
  obtain ⟨Q, J, hQ, h0, hd⟩ := exists_periodic_solution hK hper hℓ 1
  have hpos := periodic_solution_pos hK hd hQ hℓ (h0 ▸ one_pos)
  have hJ := periodic_current_eq hK hd hQ
  rw [h0, one_mul] at hJ
  have hI := periodicWeight_pos hK hℓ
  have hsJ : 0 < s / -J := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine div_pos h1 (neg_pos.2 (neg_of_mul_neg_left (a := J) ?_ hI.le))
      rw [hJ]
      exact sub_neg.2 (one_lt_exp_iff.2 h2)
    · refine div_pos_of_neg_of_neg h1 (neg_lt_zero.2 (pos_of_mul_pos_left ?_ hI.le))
      rw [hJ]
      exact sub_pos.2 (exp_lt_one_iff.2 h2)
  have hJ0 : J ≠ 0 := fun h => by simp [h] at hsJ
  refine ⟨fun x => s / -J * Q x, fun x => by simp only [hQ x], fun x => mul_pos hsJ (hpos x),
    fun x => ((hd x).const_mul _).congr_deriv ?_⟩
  field_simp
  ring

end PhysicsMath.Mathematics
