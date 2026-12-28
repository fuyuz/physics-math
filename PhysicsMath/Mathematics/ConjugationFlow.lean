module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Conjugation by the flow of a skew-adjoint generator

If `V' = G V` with a continuous skew-adjoint `G` and `V 0 = 1`, then `V V⋆ = 1`: the operator
`V V⋆ - 1` solves `X' = G X - X G` with `X 0 = 0`, and Gronwall's inequality gives `X = 0`.
In infinite dimension this does not follow from `V⋆ V = 1`. Pure mathematics; no physical
assumption is used.

## Main results
- `mul_star_self_eq_one_of_hasDerivAt`
- `norm_le_one_of_star_mul_self`
- `norm_conj_sub_le_of_commutator_eq`: the estimate behind the adiabatic theorem
  (T. Kato, J. Phys. Soc. Jpn. **5**, 435 (1950))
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

/-- **T. Kato's commutator trick**: let `iε V' = K V` with a self-adjoint `K`, `V 0 = 1` and
`V⋆ V = 1` on `[0, 1]`, and let `P` commute with `K`. If `[K, Y] = P'` has a solution `Y` with
`‖Y‖ ≤ M` and `‖Y'‖ ≤ M'`, then `V⋆ P(s) V` stays within `(2 M + M') ε` of `P 0`. -/
theorem norm_conj_sub_le_of_commutator_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K V P Y P' Y' : ℝ → H →L[ℂ] H} {ε M M' s : ℝ}
    (hK : ∀ u, IsSelfAdjoint (K u)) (hε : 0 < ε) (h0 : V 0 = 1)
    (hV : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt V (((-(Complex.I / ε)) • K u) * V u) u)
    (hunit : ∀ u ∈ Icc (0 : ℝ) 1, star (V u) * V u = 1)
    (hP : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt P (P' u) u)
    (hY : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt Y (Y' u) u)
    (hKP : ∀ u ∈ Icc (0 : ℝ) 1, K u * P u - P u * K u = 0)
    (hKY : ∀ u ∈ Icc (0 : ℝ) 1, K u * Y u - Y u * K u = P' u)
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, ‖Y u‖ ≤ M) (hM' : ∀ u ∈ Icc (0 : ℝ) 1, ‖Y' u‖ ≤ M')
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖star (V s) * P s * V s - P 0‖ ≤ (2 * M + M') * ε := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0 h00)
  set c : ℂ := Complex.I * ε with hc
  have hcn : ‖c‖ = ε := by
    rw [hc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hcc : c * -(Complex.I / ε) = 1 := by
    have : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    rw [hc]
    field_simp
    rw [Complex.I_sq, neg_neg]
  -- the derivative of `V⋆ A V`
  have hconj : ∀ (A : ℝ → H →L[ℂ] H) (A' : H →L[ℂ] H), ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt A A' u →
      HasDerivAt (fun u => star (V u) * A u * V u)
        (star (V u) * (A' - (-(Complex.I / ε)) • (K u * A u - A u * K u)) * V u) u := by
    intro A A' u hu hA
    have hstar : star ((-(Complex.I / ε)) • K u) = -((-(Complex.I / ε)) • K u) := by
      rw [star_smul, (hK u).star_eq, star_neg, Complex.star_def, map_div₀,
        Complex.conj_I, Complex.conj_ofReal, neg_div, neg_neg, neg_smul, neg_neg]
    refine (((hV u hu).star.mul hA).mul (hV u hu)).congr_deriv ?_
    rw [star_mul, hstar, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    simp only [Pi.mul_apply]
    noncomm_ring
  set Z : ℝ → H →L[ℂ] H := fun u => star (V u) * P u * V u with hZ
  set W : ℝ → H →L[ℂ] H := fun u => star (V u) * Y u * V u with hW
  have hsand : ∀ (A : H →L[ℂ] H), ∀ u ∈ Icc (0 : ℝ) 1, ‖star (V u) * A * V u‖ ≤ ‖A‖ := by
    intro A u hu
    have h1 := norm_le_one_of_star_mul_self (hunit u hu)
    calc ‖star (V u) * A * V u‖ ≤ ‖star (V u)‖ * ‖A‖ * ‖V u‖ := norm_mul₃_le
      _ ≤ 1 * ‖A‖ * 1 := by
          rw [norm_star]
          gcongr
      _ = ‖A‖ := by ring
  have hF : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => Z u + c • W u)
      (c • (star (V u) * Y' u * V u)) (Icc 0 1) u := by
    intro u hu
    have hZd := hconj P (P' u) u hu (hP u hu)
    have hWd := hconj Y (Y' u) u hu (hY u hu)
    rw [hKP u hu, smul_zero, sub_zero] at hZd
    rw [hKY u hu] at hWd
    refine (hZd.add (hWd.const_smul c)).hasDerivWithinAt.congr_deriv ?_
    rw [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, hcc, one_smul]
    abel
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hF (C := ε * M')
    (fun u hu => by
      have hu' := Ico_subset_Icc_self hu
      rw [norm_smul, hcn]
      exact mul_le_mul_of_nonneg_left ((hsand _ u hu').trans (hM' u hu')) hε.le) s hs
  have hZ0 : Z 0 = P 0 := by simp [hZ, h0]
  have hsplit : star (V s) * P s * V s - P 0
      = ((Z s + c • W s) - (Z 0 + c • W 0)) - c • (W s - W 0) := by
    rw [hZ0, smul_sub]
    simp only [hZ]
    abel
  have hWn : ‖W s - W 0‖ ≤ 2 * M := by
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add ((hsand _ s hs).trans (hM s hs)) ((hsand _ 0 h00).trans (hM 0 h00))
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, hcn]
  have h1 : ε * M' * (s - 0) ≤ ε * M' := by
    rw [sub_zero]
    exact mul_le_of_le_one_right (mul_nonneg hε.le hM'0) hs.2
  have h2 := mul_le_mul_of_nonneg_left hWn hε.le
  linarith

end PhysicsMath.Mathematics
