module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Differentiability from inner products

A vector-valued function is differentiable if the inner products of its difference quotients
converge. Pure mathematics; no physical assumption is used.

## Main results
- `exists_hasDerivAt_of_tendsto_inner`
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology ComplexConjugate Uniformity

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- If `⟪x s - x 0, x t - x 0⟫ / (conj s * t)` converges as `s, t → 0`, then the function `x`
of a complex variable is differentiable at `0`. -/
theorem exists_hasDerivAt_of_tendsto_inner {x : ℂ → E} {L : ℂ}
    (h : Tendsto (fun p : ℂ × ℂ => ⟪x p.1 - x 0, x p.2 - x 0⟫_ℂ / (conj p.1 * p.2))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 L)) : ∃ v, HasDerivAt x v 0 := by
  set q : ℂ → E := fun s => s⁻¹ • (x s - x 0) with hq
  have hG : Tendsto (fun p : ℂ × ℂ => ⟪q p.1, q p.2⟫_ℂ) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 L) := by
    refine h.congr fun p => ?_
    simp only [hq, inner_smul_left, inner_smul_right, map_inv₀, div_eq_mul_inv, mul_inv]
    ring
  have hd : ∀ i j : ℂ × ℂ → ℂ, Tendsto i (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝[≠] 0) →
      Tendsto j (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝[≠] 0) →
      Tendsto (fun p => ⟪q (i p), q (j p)⟫_ℂ) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 L) :=
    fun i j hi hj => hG.comp (hi.prodMk hj)
  have hn : Tendsto (fun p : ℂ × ℂ => ‖q p.1 - q p.2‖ ^ 2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 0) := by
    have h4 := (Complex.continuous_re.tendsto _).comp
      (((hd _ _ tendsto_fst tendsto_fst).sub (hd _ _ tendsto_fst tendsto_snd)).sub
        ((hd _ _ tendsto_snd tendsto_fst).sub (hd _ _ tendsto_snd tendsto_snd)))
    rw [sub_self, Complex.zero_re] at h4
    refine h4.congr fun p => ?_
    rw [Function.comp_apply, @norm_sq_eq_re_inner ℂ, inner_sub_sub_self, RCLike.re_to_complex]
    congr 1
    ring
  have hc : Cauchy (map q (𝓝[≠] (0 : ℂ))) := by
    rw [cauchy_map_iff]
    refine ⟨inferInstance, tendsto_uniformity_iff_dist_tendsto_zero.2 ?_⟩
    have := hn.sqrt
    rw [Real.sqrt_zero] at this
    exact this.congr fun p => by rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  obtain ⟨v, hv⟩ := CompleteSpace.complete hc
  refine ⟨v, hasDerivAt_iff_tendsto_slope_zero.2 ?_⟩
  simp only [zero_add]
  exact hv

end PhysicsMath.Mathematics
