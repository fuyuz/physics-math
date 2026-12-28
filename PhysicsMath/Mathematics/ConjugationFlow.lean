module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.ODE.Gronwall

/-!
# A linear flow with a skew-adjoint generator stays unitary

If `V' = G V` with a continuous skew-adjoint `G` and `V 0 = 1`, then `V V⋆ = 1`: the operator
`V V⋆ - 1` solves `X' = G X - X G` with `X 0 = 0`, and Gronwall's inequality gives `X = 0`.
In infinite dimension this does not follow from `V⋆ V = 1`. Pure mathematics; no physical
assumption is used.

## Main results
- `mul_star_self_eq_one_of_hasDerivAt`
- `norm_le_one_of_star_mul_self`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A]
  [StarModule ℝ A]

private theorem mul_star_self_eq_one_of_nonneg {G V : ℝ → A} (hG : Continuous G)
    (hskew : ∀ t, star (G t) = -G t) (hV : ∀ t, HasDerivAt V (G t * V t) t) (h0 : V 0 = 1)
    {t : ℝ} (ht : 0 ≤ t) : V t * star (V t) = 1 := by
  set X : ℝ → A := fun s => V s * star (V s) - 1 with hX
  have hd : ∀ s, HasDerivAt X (G s * X s - X s * G s) s := fun s => by
    refine (((hV s).mul (hV s).star).sub_const 1).congr_deriv ?_
    rw [star_mul, hskew, hX]
    noncomm_ring
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (0 : ℝ) t))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := X)
    (f' := fun s => G s * X s - X s * G s) (δ := 0) (K := 2 * M) (ε := 0) (a := 0) (b := t)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (by simp [hX, h0])
    (fun s hs => by
      have hs' := hM s (Ico_subset_Icc_self hs)
      calc ‖G s * X s - X s * G s‖ ≤ ‖G s‖ * ‖X s‖ + ‖X s‖ * ‖G s‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ 2 * M * ‖X s‖ + 0 := by
            have := mul_le_mul_of_nonneg_right hs' (norm_nonneg (X s))
            linarith)
    t (right_mem_Icc.mpr ht)
  rw [gronwallBound_ε0_δ0] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- **A linear flow with a skew-adjoint generator stays unitary**: `V V⋆ = 1` at all times. -/
theorem mul_star_self_eq_one_of_hasDerivAt {G V : ℝ → A} (hG : Continuous G)
    (hskew : ∀ t, star (G t) = -G t) (hV : ∀ t, HasDerivAt V (G t * V t) t) (h0 : V 0 = 1)
    (t : ℝ) : V t * star (V t) = 1 := by
  rcases le_total 0 t with ht | ht
  · exact mul_star_self_eq_one_of_nonneg hG hskew hV h0 ht
  · -- reverse the direction of time
    have h := mul_star_self_eq_one_of_nonneg (G := fun s => -G (-s)) (V := fun s => V (-s))
      (hG.comp continuous_neg).neg (fun s => by rw [star_neg, hskew])
      (fun s => ((hV (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by
        rw [neg_one_smul, neg_mul])) (by simpa using h0) (neg_nonneg.2 ht)
    simpa using h

/-- An operator with `V† V = 1` does not increase norms. -/
theorem norm_le_one_of_star_mul_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {V : H →L[ℂ] H} (hV : star V * V = 1) : ‖V‖ ≤ 1 := by
  have h : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, hV]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg V]

end PhysicsMath.Mathematics
