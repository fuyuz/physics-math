module

public import PhysicsMath.StatisticalMechanics.IdealGases.Bosons
public import PhysicsMath.StatisticalMechanics.IdealGases.Fermions

/-!
# The classical limit of the two quantum statistics

Let `x = exp (-β (ε k - μ))`. When `x` is small, both the Fermi–Dirac and the Bose–Einstein
occupation approach the Maxwell–Boltzmann value `x`, with an error of second order in `x`.

## Main results
- `boltzmann_sub_fermiOccupation`: `x - n_F = x²/(1 + x)`, for all real `β` and `μ`
- `abs_fermiOccupation_sub_le`: `|n_F - x| ≤ x²`
- `boseOccupation_sub_boltzmann`: `n_B - x = x²/(1 - x)`, for `β > 0` and `μ < ε k`
- `abs_boseOccupation_sub_le`: `|n_B - x| ≤ 2 x²` if `x ≤ 1/2`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §56
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.IdealGases

variable {κ : Type*} {ε : κ → ℝ} {β μ : ℝ}

/-- The Fermi occupation lies below the classical value by `x²/(1 + x)`. -/
theorem boltzmann_sub_fermiOccupation (ε : κ → ℝ) (β μ : ℝ) (k : κ) :
    exp (-β * (ε k - μ)) - fermiOccupation ε β μ k
      = exp (-β * (ε k - μ)) ^ 2 / (1 + exp (-β * (ε k - μ))) := by
  have := exp_pos (-β * (ε k - μ))
  rw [fermiOccupation_eq_div]
  field_simp
  ring

/-- `|n_F - x| ≤ x²`. -/
theorem abs_fermiOccupation_sub_le (ε : κ → ℝ) (β μ : ℝ) (k : κ) :
    |fermiOccupation ε β μ k - exp (-β * (ε k - μ))| ≤ exp (-β * (ε k - μ)) ^ 2 := by
  have hx := exp_pos (-β * (ε k - μ))
  rw [abs_sub_comm, boltzmann_sub_fermiOccupation, abs_of_nonneg (by positivity)]
  exact div_le_self (sq_nonneg _) (by linarith)

/-- The Bose occupation lies above the classical value by `x²/(1 - x)`. -/
theorem boseOccupation_sub_boltzmann [Fintype κ] (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : κ) :
    boseOccupation ε β μ k - exp (-β * (ε k - μ))
      = exp (-β * (ε k - μ)) ^ 2 / (1 - exp (-β * (ε k - μ))) := by
  have h : exp (-β * (ε k - μ)) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) (sub_pos.mpr (hμ k)))
  have hne := (sub_pos.mpr h).ne'
  rw [boseOccupation_eq_div hβ hμ]
  generalize exp (-β * (ε k - μ)) = x at hne ⊢
  field_simp
  ring

/-- `|n_B - x| ≤ 2 x²` if `x ≤ 1/2`. -/
theorem abs_boseOccupation_sub_le [Fintype κ] (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : κ)
    (hx : exp (-β * (ε k - μ)) ≤ 1 / 2) :
    |boseOccupation ε β μ k - exp (-β * (ε k - μ))| ≤ 2 * exp (-β * (ε k - μ)) ^ 2 := by
  have h : 0 < 1 - exp (-β * (ε k - μ)) := by linarith
  rw [boseOccupation_sub_boltzmann hβ hμ, abs_of_nonneg (div_nonneg (sq_nonneg _) h.le),
    div_le_iff₀ h]
  nlinarith [sq_nonneg (exp (-β * (ε k - μ)))]

end PhysicsMath.StatisticalMechanics.IdealGases
