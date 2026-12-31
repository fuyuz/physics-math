module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Bounds of sums over a Hilbert basis

The inequality of Cauchy and Schwarz for the expansion of `⟨v, w⟩` in a Hilbert basis, with the
absolute values inside the sum. Pure mathematics; no physical assumption is used.

## Main results
- `tsum_enorm_inner_mul_inner_le`: `∑ |⟨v, bᵢ⟩ ⟨bᵢ, w⟩| ≤ ‖v‖ ‖w‖`
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

/-- The expansion of `⟨v, w⟩` in a Hilbert basis converges absolutely, with `‖v‖ ‖w‖` as a bound
of the sum of the absolute values. -/
theorem tsum_enorm_inner_mul_inner_le {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (b : HilbertBasis ι 𝕜 E) (v w : E) :
    ∑' i, ‖⟪v, b i⟫_𝕜 * ⟪b i, w⟫_𝕜‖ₑ ≤ ENNReal.ofReal (‖v‖ * ‖w‖) := by
  refine CompleteLattice.summable.tsum_le_of_sum_le fun s => ?_
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  have bessel : ∀ u : E, √(∑ i ∈ s, ‖⟪b i, u⟫_𝕜‖ ^ 2) ≤ ‖u‖ := fun u =>
    (Real.sqrt_le_left (norm_nonneg u)).2 (b.orthonormal.sum_inner_products_le u)
  have h : ∑ i ∈ s, ‖⟪v, b i⟫_𝕜 * ⟪b i, w⟫_𝕜‖
      = ∑ i ∈ s, ‖⟪b i, v⟫_𝕜‖ * ‖⟪b i, w⟫_𝕜‖ :=
    Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_inner_symm v]
  rw [h]
  exact (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans
    (mul_le_mul (bessel v) (bessel w) (Real.sqrt_nonneg _) (norm_nonneg v))

end PhysicsMath.Mathematics
