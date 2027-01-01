module

public import PhysicsMath.Mathematics.CompactParametricDeriv
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Conserved currents have constant charges

A current `J^μ` on `ℝ × ℝᵈ` with `∂_μ J^μ = 0` whose components vanish outside of a compact set of
space has a charge `∫ J⁰ dᵈy` that does not depend on the time `x 0`. Pure analysis; no physical
assumption is used.

## Main results
- `integral_eq_of_sum_partialDeriv_eq_zero`
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ}

private theorem contDiff_finCons {n : ℕ∞ω} :
    ContDiff ℝ n fun p : ℝ × (Fin d → ℝ) => (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) := by
  refine contDiff_pi.2 fun μ => Fin.cases ?_ (fun i => ?_) μ
  · exact contDiff_fst
  · exact (contDiff_pi.1 contDiff_id i).comp contDiff_snd

/-- **The charge of a conserved current is constant in time**, if the current vanishes outside of a
compact set of space. -/
theorem integral_eq_of_sum_partialDeriv_eq_zero {J : Fin (d + 1) → (Fin (d + 1) → ℝ) → ℝ}
    (hJ : ∀ μ, ContDiff ℝ 1 (J μ)) (hdiv : ∀ x, ∑ μ, partialDeriv μ (J μ) x = 0)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hvan : ∀ t, ∀ y ∉ K, ∀ μ, J μ (Fin.cons t y) = 0)
    (t t' : ℝ) : ∫ y, J 0 (Fin.cons t y) = ∫ y, J 0 (Fin.cons t' y) := by
  have hcd : ∀ μ, ContDiff ℝ 1 fun p : ℝ × (Fin d → ℝ) => J μ (Fin.cons p.1 p.2) :=
    fun μ => (hJ μ).comp contDiff_finCons
  have hsl : ∀ t μ, ContDiff ℝ 1 fun y : Fin d → ℝ => J μ (Fin.cons t y) :=
    fun t μ => (hcd μ).comp (contDiff_prodMk_right t)
  have hsupp : ∀ t μ, HasCompactSupport fun y : Fin d → ℝ => J μ (Fin.cons t y) :=
    fun t μ => HasCompactSupport.intro hK fun y hy => hvan t y hy μ
  have hderiv : ∀ t, HasDerivAt (fun s => ∫ y : Fin d → ℝ, J 0 (Fin.cons s y)) 0 t := by
    intro t
    have h := hasDerivAt_integral_prod (μ := volume) (hcd 0) hK (t := t) one_pos
      fun s _ y hy => hvan s y hy 0
    refine h.congr_deriv ?_
    -- the derivative of the density is minus a divergence in space
    have e : ∀ y : Fin d → ℝ,
        fderiv ℝ (fun p : ℝ × (Fin d → ℝ) => J 0 (Fin.cons p.1 p.2)) (t, y) (1, 0)
          = -∑ k : Fin d, partialDeriv k (fun w => J k.succ (Fin.cons t w)) y := by
      intro y
      have hd : ∀ μ, DifferentiableAt ℝ (J μ) (Fin.cons t y) := fun μ =>
        (hJ μ).differentiable one_ne_zero _
      have h1 : HasDerivAt (fun s : ℝ => J 0 (Fin.cons s y))
          (fderiv ℝ (fun p : ℝ × (Fin d → ℝ) => J 0 (Fin.cons p.1 p.2)) (t, y) (1, 0)) t :=
        (((hcd 0).differentiable one_ne_zero (t, y)).hasFDerivAt).comp_hasDerivAt
          (f := fun s : ℝ => (s, y)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
      have h2 := hdiv (Fin.cons t y)
      rw [Fin.sum_univ_succ] at h2
      rw [h1.unique (hasDerivAt_comp_cons_zero (hd 0)), eq_neg_iff_add_eq_zero]
      simp only [partialDeriv_comp_cons (hd _)]
      exact h2
    have hi : ∀ k : Fin d, Integrable fun y : Fin d → ℝ =>
        partialDeriv k (fun w => J k.succ (Fin.cons t w)) y := fun k =>
      (continuous_partialDeriv (hsl t _)).integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv (hsupp t _))
    simp only [e]
    rw [integral_neg, integral_finsetSum _ fun k _ => hi k,
      Finset.sum_eq_zero fun k _ => integral_partialDeriv_eq_zero (hsl t _) (hsupp t _) k,
      neg_zero]
  exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t t'

end PhysicsMath.Mathematics
