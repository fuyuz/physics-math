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
/-- **The convolution is a contraction in the norm weighted with `e^{-λt}`**, `λ = 4K + 1`: if `u`
and `v` differ by at most `d e^{λs}` up to the time `t`, their integrals differ by at most
`e^{λt} d / 2`. -/
private theorem exp_neg_mul_norm_integral_sub_le (hG : LipschitzWith K G) {u v : ℝ → E}
    (hu : Continuous u) (hv : Continuous v) {t d : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ‖u s - v s‖ ≤ d * Real.exp ((4 * K + 1) * s)) :
    Real.exp (-((4 * K + 1) * t))
        * ‖(∫ s in 0..t, G (u s, u (t - s))) - ∫ s in 0..t, G (v s, v (t - s))‖ ≤ d / 2 := by
  set l : ℝ := 4 * K + 1 with hl
  have hl0 : 0 < l := by positivity
  have hGc := hG.continuous
  have hd : 0 ≤ d :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0 ⟨le_rfl, ht⟩)) (Real.exp_pos _)
  have hdiff : ‖(∫ s in 0..t, G (u s, u (t - s))) - ∫ s in 0..t, G (v s, v (t - s))‖
      ≤ K * d * (2 * (Real.exp (l * t) - 1) / l) := by
    rw [← integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ← integral_exp_add_exp hl0.ne',
      ← intervalIntegral.integral_const_mul]
    refine norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall fun s hs => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h1 := h s ⟨hs.1.le, hs.2⟩
    have h2 := h (t - s) ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩
    refine (hG.norm_sub_le _ _).trans ?_
    rw [mul_assoc, mul_add d]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) K.2
    · exact h1.trans (le_add_of_nonneg_right (mul_nonneg hd (Real.exp_pos _).le))
    · exact h2.trans (le_add_of_nonneg_left (mul_nonneg hd (Real.exp_pos _).le))
  have he : Real.exp (-(l * t)) * Real.exp (l * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have e : Real.exp (-(l * t)) * (K * d * (2 * (Real.exp (l * t) - 1) / l))
      = 2 * K / l * (1 - Real.exp (-(l * t))) * d := by
    linear_combination (2 * (K : ℝ) * d / l) * he
  have h3 : 2 * (K : ℝ) / l ≤ 2⁻¹ := by
    rw [div_le_iff₀ hl0, hl]
    linarith
  refine (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le).trans ?_
  rw [e, div_eq_inv_mul d]
  refine mul_le_mul_of_nonneg_right ?_ hd
  exact (mul_le_of_le_one_right (by positivity)
    (by linarith [Real.exp_pos (-(l * t))])).trans h3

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
  have hhalf : w t ≤ w t / 2 := by
    have h := exp_neg_mul_norm_integral_sub_le hG hu hv ht.1 (d := w t)
      fun s hs => hbound s ⟨hs.1, hs.2.trans ht.2⟩
    rwa [← add_sub_add_left_eq_sub _ _ a, ← hue t ht.1, ← hve t ht.1] at h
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
  -- the values are bounded by the value at `ψ = 0` and the contraction estimate
  have hfb : ∀ ψ τ, ‖f ψ τ‖ ≤ ‖a‖ + ‖G 0‖ / l + ‖ψ‖ / 2 := by
    intro ψ τ
    set t := max τ 0 with ht
    have ht0 : 0 ≤ t := le_max_right _ _
    have h1 : Real.exp (-(l * t)) * ‖(∫ s in 0..t, G (u ψ s, u ψ (t - s))) - t • G 0‖
        ≤ ‖ψ‖ / 2 := by
      simpa [Prod.mk_zero_zero] using
        exp_neg_mul_norm_integral_sub_le hG (huc ψ) (continuous_const (y := (0 : E))) ht0
          (d := ‖ψ‖) fun s _ => by simpa using hunorm ψ s
    have h2 : Real.exp (-(l * t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h3 : Real.exp (-(l * t)) * t ≤ 1 / l := by
      rw [le_div_iff₀ hl0]
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (l * t))
        (Real.exp_pos (-(l * t))).le
      rw [he] at h
      nlinarith [Real.exp_pos (-(l * t))]
    have h4 : Real.exp (-(l * t)) * ‖a + t • G 0‖ ≤ ‖a‖ + ‖G 0‖ / l := by
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ht0, mul_add, ← mul_assoc,
        div_eq_mul_one_div ‖G 0‖, mul_comm ‖G 0‖ (1 / l)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h2)
        (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have e : I ψ t = (a + t • G 0) + ((∫ s in 0..t, G (u ψ s, u ψ (t - s))) - t • G 0) := by
      simp only [hI]
      abel
    rw [hf, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← ht, e]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add h4 h1
  set Φ : (ℝ →ᵇ E) → (ℝ →ᵇ E) := fun ψ =>
    BoundedContinuousFunction.ofNormedAddCommGroup (f ψ) (hfc ψ) _ (hfb ψ) with hΦ
  have hcontr : ContractingWith 2⁻¹ Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ψ χ => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro τ
    set t := max τ 0 with ht
    have ht0 : 0 ≤ t := le_max_right _ _
    set d := dist ψ χ with hd
    have h : ∀ r ∈ Icc 0 t, ‖u ψ r - u χ r‖ ≤ d * Real.exp (l * r) := fun r _ => by
      simp only [hu]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm,
        ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (ψ.dist_coe_le_dist r) (Real.exp_pos _).le
    have h1 : dist (Φ ψ τ) (Φ χ τ) = Real.exp (-(l * t)) * ‖I ψ t - I χ t‖ := by
      rw [dist_eq_norm]
      change ‖f ψ τ - f χ τ‖ = _
      rw [hf]
      simp only [← ht]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h1, NNReal.coe_inv, NNReal.coe_ofNat, inv_mul_eq_div]
    simp only [hI, add_sub_add_left_eq_sub]
    exact exp_neg_mul_norm_integral_sub_le hG (huc ψ) (huc χ) ht0 h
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
