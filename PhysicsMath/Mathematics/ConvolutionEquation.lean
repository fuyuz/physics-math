module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Integral equations of convolution type

For a Lipschitz function `G` the equation `u t = a + ∫₀ᵗ G (u s, u (t - s)) ds` has exactly one
continuous solution on `[0, ∞)`. The proof is a fixed point argument in the norm
`sup e^{-λt} ‖u t‖`. Pure analysis; no physical assumption is used.

## Main results
- `exists_eq_add_integral_convolution`
- `eqOn_of_eq_add_integral_convolution`
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped Topology NNReal BoundedContinuousFunction

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {G : E × E → E} {K : ℝ≥0} {a : E}

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem norm_le_of_lipschitz (hG : LipschitzWith K G) (x y : E) :
    ‖G (x, y)‖ ≤ ‖G 0‖ + K * (‖x‖ + ‖y‖) := by
  have h := hG.norm_sub_le (x, y) 0
  rw [sub_zero] at h
  have h' : ‖(x, y)‖ ≤ ‖x‖ + ‖y‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h1 := norm_le_norm_add_norm_sub' (G (x, y)) (G 0)
  exact h1.trans (by gcongr; exact h.trans (by gcongr))

private theorem integral_exp_add_exp {l t : ℝ} (hl : l ≠ 0) :
    ∫ s in 0..t, (Real.exp (l * s) + Real.exp (l * (t - s)))
      = 2 * (Real.exp (l * t) - 1) / l := by
  have h1 : ∫ s in 0..t, Real.exp (l * s) = (Real.exp (l * t) - 1) / l := by
    rw [integral_comp_mul_left (fun s => Real.exp s) hl, mul_zero, integral_exp, Real.exp_zero,
      smul_eq_mul, inv_mul_eq_div]
  have h2 : ∫ s in 0..t, Real.exp (l * (t - s)) = (Real.exp (l * t) - 1) / l := by
    rw [integral_comp_sub_left (fun s => Real.exp (l * s)) t, sub_self, sub_zero, h1]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), h1, h2]
  ring

omit [CompleteSpace E] in
/-- Two solutions of the equation agree for all `t ≥ 0`. -/
theorem eqOn_of_eq_add_integral_convolution (hG : LipschitzWith K G) {u v : ℝ → E}
    (hu : Continuous u) (hv : Continuous v)
    (hue : ∀ t, 0 ≤ t → u t = a + ∫ s in 0..t, G (u s, u (t - s)))
    (hve : ∀ t, 0 ≤ t → v t = a + ∫ s in 0..t, G (v s, v (t - s))) : EqOn u v (Ici 0) := by
  intro T hT
  set l : ℝ := 4 * K + 1 with hl
  have hl0 : 0 < l := by positivity
  set w : ℝ → ℝ := fun t => Real.exp (-(l * t)) * ‖u t - v t‖ with hw
  have hwc : Continuous w := by fun_prop
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc 0 T)
    (nonempty_Icc.2 hT) hwc.continuousOn
  have hM0 : 0 ≤ w t := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hbound : ∀ s ∈ Icc 0 T, ‖u s - v s‖ ≤ w t * Real.exp (l * s) := fun s hs => by
    have h : w s ≤ w t := hmax hs
    have he : Real.exp (-(l * s)) * Real.exp (l * s) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc ‖u s - v s‖ = w s * Real.exp (l * s) := by
          simp only [hw]
          rw [mul_right_comm, he, one_mul]
      _ ≤ w t * Real.exp (l * s) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  have hdiff : ‖u t - v t‖ ≤ K * w t * (2 * (Real.exp (l * t) - 1) / l) := by
    rw [hue t ht.1, hve t ht.1, add_sub_add_left_eq_sub,
      ← integral_sub (Continuous.intervalIntegrable (by have := hG.continuous; fun_prop) _ _)
        (Continuous.intervalIntegrable (by have := hG.continuous; fun_prop) _ _),
      ← integral_exp_add_exp hl0.ne',
            ← intervalIntegral.integral_const_mul]
    refine norm_integral_le_of_norm_le ht.1 (Filter.Eventually.of_forall fun s hs => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h1 := hbound s ⟨hs.1.le, hs.2.trans ht.2⟩
    have h2 := hbound (t - s) ⟨sub_nonneg.2 hs.2, by linarith [hs.1, ht.2]⟩
    refine (hG.norm_sub_le _ _).trans ?_
    rw [mul_assoc, mul_add (w t)]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) K.2
    · exact h1.trans (le_add_of_nonneg_right (mul_nonneg hM0 (Real.exp_pos _).le))
    · exact h2.trans (le_add_of_nonneg_left (mul_nonneg hM0 (Real.exp_pos _).le))
  have hhalf : w t ≤ w t / 2 := by
    have he : Real.exp (-(l * t)) * Real.exp (l * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (-(l * t))).le
    have h2 : Real.exp (-(l * t)) * (K * w t * (2 * (Real.exp (l * t) - 1) / l))
        = w t * (2 * K / l * (1 - Real.exp (-(l * t)))) := by
      linear_combination (2 * (K : ℝ) * w t / l) * he
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_eq_mul_inv (w t)]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    have h3 : 2 * (K : ℝ) / l ≤ 2⁻¹ := by
      rw [div_le_iff₀ hl0, hl]
      linarith
    refine (mul_le_of_le_one_right (by positivity) ?_).trans h3
    linarith [Real.exp_pos (-(l * t))]
  have hzero : w t = 0 := by linarith
  have h := hbound T ⟨hT, le_rfl⟩
  rw [hzero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-- **The equation `u t = a + ∫₀ᵗ G (u s, u (t - s)) ds` with a Lipschitz `G` has a continuous
solution**, for all times. -/
theorem exists_eq_add_integral_convolution (hG : LipschitzWith K G) (a : E) :
    ∃ u : ℝ → E, Continuous u
      ∧ ∀ t, 0 ≤ t → u t = a + ∫ s in 0..t, G (u s, u (t - s)) := by
  set l : ℝ := 4 * K + 1 with hl
  have hl0 : 0 < l := by positivity
  have hGc := hG.continuous
  have he : ∀ t : ℝ, Real.exp (-(l * t)) * Real.exp (l * t) = 1 := fun t => by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- the unknown is `ψ t = e^{-λt} u t`
  set u : (ℝ →ᵇ E) → ℝ → E := fun ψ s => Real.exp (l * s) • ψ s with hu
  have huc : ∀ ψ, Continuous (u ψ) := fun ψ => by fun_prop
  set I : (ℝ →ᵇ E) → ℝ → E := fun ψ t => a + ∫ s in 0..t, G (u ψ s, u ψ (t - s)) with hI
  have hIc : ∀ ψ, Continuous (I ψ) := fun ψ => by
    refine continuous_const.add (continuous_parametric_intervalIntegral_of_continuous
      (f := fun t s => G (u ψ s, u ψ (t - s))) ?_ continuous_id)
    have := huc ψ
    fun_prop
  set f : (ℝ →ᵇ E) → ℝ → E := fun ψ τ => Real.exp (-(l * max τ 0)) • I ψ (max τ 0) with hf
  have hfc : ∀ ψ, Continuous (f ψ) := fun ψ => by
    have := hIc ψ
    fun_prop
  have hunorm : ∀ (ψ : ℝ →ᵇ E) s, ‖u ψ s‖ ≤ ‖ψ‖ * Real.exp (l * s) := fun ψ s => by
    rw [hu, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm s) (Real.exp_pos _).le
  have hfb : ∀ ψ τ, ‖f ψ τ‖ ≤ ‖a‖ + ‖G 0‖ / l + 2 * K * ‖ψ‖ / l := by
    intro ψ τ
    set t := max τ 0 with ht
    have ht0 : 0 ≤ t := le_max_right _ _
    have hint : ‖∫ s in 0..t, G (u ψ s, u ψ (t - s))‖
        ≤ ‖G 0‖ * t + K * ‖ψ‖ * (2 * (Real.exp (l * t) - 1) / l) := by
      have h : ∫ s in 0..t, (‖G 0‖ + K * ‖ψ‖ * (Real.exp (l * s) + Real.exp (l * (t - s))))
          = ‖G 0‖ * t + K * ‖ψ‖ * (2 * (Real.exp (l * t) - 1) / l) := by
        rw [integral_add intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, integral_exp_add_exp hl0.ne', sub_zero,
            smul_eq_mul, mul_comm t]
      rw [← h]
      refine norm_integral_le_of_norm_le ht0 (Filter.Eventually.of_forall fun s _ => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      refine (norm_le_of_lipschitz hG _ _).trans ?_
      rw [mul_assoc, mul_add ‖ψ‖]
      gcongr
      exacts [hunorm ψ s, hunorm ψ (t - s)]
    have h1 : ‖I ψ t‖ ≤ ‖a‖ + (‖G 0‖ * t + K * ‖ψ‖ * (2 * (Real.exp (l * t) - 1) / l)) :=
      (norm_add_le _ _).trans (by gcongr)
    have h2 : Real.exp (-(l * t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h3 : Real.exp (-(l * t)) * t ≤ 1 / l := by
      rw [le_div_iff₀ hl0]
      have h := Real.add_one_le_exp (l * t)
      have := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(l * t))).le
      rw [he] at this
      nlinarith [Real.exp_pos (-(l * t))]
    rw [hf, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← ht]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    have h4 : Real.exp (-(l * t)) * (‖a‖ + (‖G 0‖ * t + K * ‖ψ‖ * (2 * (Real.exp (l * t) - 1) / l)))
        = Real.exp (-(l * t)) * ‖a‖ + ‖G 0‖ * (Real.exp (-(l * t)) * t)
          + 2 * K * ‖ψ‖ / l * (1 - Real.exp (-(l * t))) := by
      linear_combination (2 * (K : ℝ) * ‖ψ‖ / l) * he t
    rw [h4, div_eq_mul_one_div ‖G 0‖]
    gcongr
    · exact mul_le_of_le_one_left (norm_nonneg _) h2
    · exact mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-(l * t))])
  set Φ : (ℝ →ᵇ E) → (ℝ →ᵇ E) := fun ψ =>
    BoundedContinuousFunction.ofNormedAddCommGroup (f ψ) (hfc ψ) _ (hfb ψ) with hΦ
  have hcontr : ContractingWith 2⁻¹ Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ψ χ => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro τ
    set t := max τ 0 with ht
    have ht0 : 0 ≤ t := le_max_right _ _
    set d := dist ψ χ with hd
    have hdiff : ‖I ψ t - I χ t‖ ≤ K * d * (2 * (Real.exp (l * t) - 1) / l) := by
      have hc : ∀ φ, Continuous fun s => G (u φ s, u φ (t - s)) := fun φ => by
        have := huc φ
        fun_prop
      simp only [hI]
      rw [add_sub_add_left_eq_sub, ← integral_sub ((hc ψ).intervalIntegrable _ _)
          ((hc χ).intervalIntegrable _ _), ← integral_exp_add_exp hl0.ne',
        ← intervalIntegral.integral_const_mul]
      refine norm_integral_le_of_norm_le ht0 (Filter.Eventually.of_forall fun s _ => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have h : ∀ r, ‖u ψ r - u χ r‖ ≤ d * Real.exp (l * r) := fun r => by
        simp only [hu]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm,
          ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (ψ.dist_coe_le_dist r) (Real.exp_pos _).le
      refine (hG.norm_sub_le _ _).trans ?_
      rw [mul_assoc, mul_add d]
      refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) K.2
      · exact (h s).trans (le_add_of_nonneg_right (mul_nonneg dist_nonneg (Real.exp_pos _).le))
      · exact (h _).trans (le_add_of_nonneg_left (mul_nonneg dist_nonneg (Real.exp_pos _).le))
    have h1 : dist (Φ ψ τ) (Φ χ τ) = Real.exp (-(l * t)) * ‖I ψ t - I χ t‖ := by
      rw [dist_eq_norm]
      change ‖f ψ τ - f χ τ‖ = _
      rw [hf]
      simp only [← ht]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h1]
    refine (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le).trans ?_
    have h2 : Real.exp (-(l * t)) * (K * d * (2 * (Real.exp (l * t) - 1) / l))
        = 2 * K / l * (1 - Real.exp (-(l * t))) * d := by
      linear_combination (2 * (K : ℝ) * d / l) * he t
    have h3 : 2 * (K : ℝ) / l ≤ 2⁻¹ := by
      rw [div_le_iff₀ hl0, hl]
      linarith
    rw [h2, NNReal.coe_inv, NNReal.coe_ofNat]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    exact (mul_le_of_le_one_right (by positivity)
      (by linarith [Real.exp_pos (-(l * t))])).trans h3
  set ψ := ContractingWith.fixedPoint Φ hcontr with hψ
  have hfix : Φ ψ = ψ := hcontr.fixedPoint_isFixedPt
  refine ⟨u ψ, huc ψ, fun t ht => ?_⟩
  have h : f ψ t = ψ t := congrArg (fun χ : ℝ →ᵇ E => χ t) hfix
  simp only [hf, max_eq_left ht] at h
  have h' := congrArg (Real.exp (l * t) • ·) h
  simp only [smul_smul] at h'
  rw [mul_comm, he, one_smul] at h'
  exact h'.symm

end PhysicsMath.Mathematics
