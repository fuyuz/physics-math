module

public import PhysicsMath.CondensedMatter.QuantumSpins.SpinLadders
public import PhysicsMath.Mathematics.SectorMinimum

/-!
# Positivity of rotation invariant operators can be checked in the sector `S^z = 0`

A Hermitian operator that commutes with the total spin is nonnegative if it is nonnegative on the
states with `S^z = 0`, provided that the total `S^z` takes integer values. Every multiplet of the
total spin contains a state with `S^z = 0`, which is reached with the ladder operators
(`SpinLadders.lean`).

## Physical assumptions
None beyond the postulates of quantum mechanics.

## Main results
- `posSemidef_of_quadForm_sector_zero_nonneg`

## References
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 2
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n K : ℕ}

/-- A Hermitian operator that commutes with the total spin and is nonnegative on the states with
`S^z = 0` is nonnegative, if the total `S^z` takes integer values (`|Λ| n = 2 K`). The states with
`S^z = 0` are those supported on the configurations with `∑ σ x = K`. -/
theorem posSemidef_of_quadForm_sector_zero_nonneg (hK : Fintype.card Λ * n = 2 * K)
    {M : SpinOp Λ n} (hM : M.IsHermitian) (hcomm : ∀ a, Commute (totalSpin n univ a) M)
    (h : ∀ v : Config (fun _ : Λ => Fin (n + 1)) → ℂ,
      IsSupported (fun σ => ∑ x, (σ x : ℕ) = K) v → 0 ≤ quadForm M v) : M.PosSemidef := by
  refine posSemidef_of_forall_eigenvalue_nonneg hM fun μ v hv hμ => ?_
  -- take the part of `v` in one sector
  obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.1 hv
  set u : Config (fun _ : Λ => Fin (n + 1)) → ℂ :=
    fun σ => if sectorSum σ = sectorSum σ₀ then v σ else 0 with hu
  have hMu : M *ᵥ u = (μ : ℂ) • u :=
    mulVec_ite_eq_smul_of_iff (r := fun σ => sectorSum σ = sectorSum σ₀)
      (fun σ τ hστ => by rw [sectorSum_eq_of_commute (hcomm 2) hστ]) hμ
  have hu0 : u ≠ 0 := fun h0 => hσ₀ (by simpa [hu] using congrFun h0 σ₀)
  -- and move it to `S^z = 0`
  have hK' : (Fintype.card Λ : ℝ) * (n / 2) = K := by
    have : (Fintype.card Λ : ℝ) * n = 2 * K := by exact_mod_cast hK
    linear_combination (1 / 2 : ℝ) * this
  obtain ⟨e, d, he, hed⟩ : ∃ (e : ℝ) (d : ℕ), e ^ 2 = 1 ∧ (K : ℝ) - sectorSum σ₀ = e * d := by
    rcases le_total (sectorSum σ₀) K with h | h
    · exact ⟨1, K - sectorSum σ₀, one_pow 2, by rw [one_mul, Nat.cast_sub h]⟩
    · exact ⟨-1, sectorSum σ₀ - K, by norm_num, by rw [neg_one_mul, Nat.cast_sub h, neg_sub]⟩
  have hZu : totalSpin n univ 2 *ᵥ u = ((e * d : ℝ) : ℂ) • u := by
    funext σ
    rw [totalSpin_two_mulVec_apply hK', Pi.smul_apply, smul_eq_mul, ← hed]
    by_cases hσ : sectorSum σ = sectorSum σ₀
    · rw [hσ]
    · simp only [hu, ite_eq_right hσ, mul_zero]
  obtain ⟨w, hw, hMw, hZw, -⟩ := exists_ladder_to_zero hcomm he d hu0 hMu hZu
  have h0 := h w fun σ hσ => (totalSpin_two_mulVec_eq_zero_iff hK' w).1 hZw σ hσ
  rw [quadForm_of_mulVec_eq hMw] at h0
  exact nonneg_of_mul_nonneg_left h0 (sqNorm_pos hw)

end PhysicsMath.CondensedMatter.QuantumSpins
