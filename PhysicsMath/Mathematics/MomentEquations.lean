module

public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.MomentDetermination

/-!
# Evolution equations for measures on `[0, 1]`

An equation `d/dt ∑_a ∫ F_a dq_a(t) = ∑_a ∫ (L F)_a dq_a(t)` for all `C¹` test functions `F_a`
follows from the same equation for polynomials, if `L F` changes little when `F` changes little
together with its derivative. For polynomials it is a statement about the moments, which in the
cases of interest solve a linear equation `M' = A M`, with the solution `M(t) = e^{tA} M(0)`. Pure
analysis; nothing is assumed about nature.

## Main results
- `hasDerivAt_exp_smul_apply`, `eq_exp_smul_of_hasDerivWithinAt`: linear equations on `[0, ∞)`
- `exists_lipschitzWith_eqOn`: a `C¹` function on `[0, 1]` agrees there with a Lipschitz function
- `hasDerivWithinAt_sum_integral_of_polynomial`: **from polynomials to all `C¹` functions**
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter Polynomial NormedSpace
open scoped Topology NNReal

/-! ### Linear equations -/

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `d/dt e^{tA} v = A e^{tA} v`. -/
theorem hasDerivAt_exp_smul_apply (A : E →L[ℝ] E) (v : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • A) v) (A (exp (t • A) v)) t := by
  have h := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)
  exact h

/-- On `[0, ∞)` every solution of `f' = A f` is `e^{tA} f(0)`. -/
theorem eq_exp_smul_of_hasDerivWithinAt (A : E →L[ℝ] E) {f : ℝ → E}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (A (f t)) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    f t = exp (t • A) (f 0) := by
  have h0 : exp ((0 : ℝ) • A) (f 0) = f 0 := by
    let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    rw [zero_smul, exp_zero, one_apply_eq_self]
  refine ODE_solution_unique (v := fun _ => A) (K := ‖A‖₊) (a := 0) (b := t)
    (g := fun u : ℝ => exp (u • A) (f 0)) (fun _ => A.lipschitzWith)
    (fun s hs => (hf s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hf s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s _ => (hasDerivAt_exp_smul_apply A _ s).continuousAt.continuousWithinAt)
    (fun s _ => (hasDerivAt_exp_smul_apply A _ s).hasDerivWithinAt) h0.symm
    (right_mem_Icc.2 ht)

end Linear

/-! ### From polynomials to `C¹` functions -/

/-- A function that is `C¹` on `[0, 1]` agrees there with a Lipschitz function. -/
theorem exists_lipschitzWith_eqOn {φ : ℝ → ℝ} (h : ContDiffOn ℝ 1 φ (Icc 0 1)) :
    ∃ (Φ : ℝ → ℝ) (K : ℝ≥0), LipschitzWith K Φ ∧ EqOn Φ φ (Icc 0 1) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  obtain ⟨Φ, hΦ, he⟩ := hK.extend_real
  exact ⟨Φ, K, hΦ, he.symm⟩

/-- A polynomial is `C¹`. -/
theorem contDiffOn_polynomial_eval (p : ℝ[X]) (s : Set ℝ) :
    ContDiffOn ℝ 1 (fun t => p.eval t) s := by
  simp only [eval_eq_sum_range]
  exact (ContDiff.sum fun m _ => contDiff_const.mul (contDiff_id.pow m)).contDiffOn

/-- A polynomial with the value of `φ` at `0` whose difference from `φ` is `δ`-Lipschitz on
`[0, 1]`. -/
theorem exists_polynomial_lipschitzOnWith_sub {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 1))
    {δ : ℝ≥0} (hδ : 0 < δ) : ∃ p : ℝ[X], p.eval 0 = φ 0 ∧
      LipschitzOnWith δ (fun x => φ x - p.eval x) (Icc 0 1) := by
  have hc : ContinuousOn (derivWithin φ (Icc 0 1)) (Icc 0 1) :=
    hφ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hc δ hδ
  set p : ℝ[X] := C (φ 0) + ∑ m ∈ Finset.range (q.natDegree + 1),
    C (q.coeff m / ((m : ℝ) + 1)) * X ^ (m + 1) with hp
  have h1 : p.derivative = q := by
    conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
    rw [hp, derivative_add, derivative_C, zero_add, derivative_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      div_mul_cancel₀ _ this]
  refine ⟨p, by simp [hp, eval_finsetSum], ?_⟩
  refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun x => derivWithin φ (Icc 0 1) x - p.derivative.eval x) (fun x hx => ?_)
    fun x hx => ?_
  · exact ((hφ.differentiableOn one_ne_zero x hx).hasDerivWithinAt).sub
      (p.hasDerivAt x).hasDerivWithinAt
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, h1, abs_sub_comm]
    exact (hq x hx).le

/-- A `δ`-Lipschitz function on `[0, 1]` that vanishes at `0` is at most `δ` there. -/
theorem abs_le_of_lipschitzOnWith_unit {D : ℝ → ℝ} {δ : ℝ≥0}
    (h : LipschitzOnWith δ D (Icc 0 1)) (h0 : D 0 = 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |D x| ≤ δ := by
  have := h.dist_le_mul x hx 0 (left_mem_Icc.2 zero_le_one)
  rw [Real.dist_eq, Real.dist_eq, h0, sub_zero, sub_zero, abs_of_nonneg hx.1] at this
  exact this.trans (mul_le_of_le_one_right δ.2 hx.2)

/-- **From polynomials to all `C¹` functions**: measures on `[0, 1]` of bounded mass with
continuous moments that obey `d/dt ∑ ∫ P_a dq_a = ∑ ∫ (L P)_a dq_a` for polynomials `P_a` obey
this for all `C¹` functions, if `L F` is continuous and depends Lipschitz continuously on `F` in
the sense of `hstab`. -/
theorem hasDerivWithinAt_sum_integral_of_polynomial {σ : Type*} [Fintype σ]
    {q : ℝ → σ → Measure ℝ} [∀ t a, IsFiniteMeasure (q t a)]
    {L : (σ → ℝ → ℝ) → σ → ℝ → ℝ} {N C : ℝ} (hq : ∀ t a, ∀ᵐ x ∂q t a, x ∈ Icc (0 : ℝ) 1)
    (hN : ∀ t a, (q t a).real univ ≤ N)
    (hm : ∀ (a : σ) (m : ℕ), Continuous fun t => ∫ x, x ^ m ∂q t a)
    (hL : ∀ F : σ → ℝ → ℝ, (∀ a, ContDiffOn ℝ 1 (F a) (Icc 0 1)) → ∀ a,
      ContinuousOn (L F a) (Icc 0 1))
    (hstab : ∀ F G : σ → ℝ → ℝ, (∀ a, ContDiffOn ℝ 1 (F a) (Icc 0 1)) →
      (∀ a, ContDiffOn ℝ 1 (G a) (Icc 0 1)) → ∀ δ : ℝ≥0,
      (∀ a, LipschitzOnWith δ (fun x => F a x - G a x) (Icc 0 1)) → (∀ a, F a 0 = G a 0) →
      ∀ a, ∀ x ∈ Icc (0 : ℝ) 1, |L F a x - L G a x| ≤ C * δ)
    (hpoly : ∀ P : σ → ℝ[X], ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun t => ∑ a, ∫ x, (P a).eval x ∂q t a)
      (∑ a, ∫ x, L (fun a x => (P a).eval x) a x ∂q t a) (Ici 0) t)
    {F : σ → ℝ → ℝ} (hF : ∀ a, ContDiffOn ℝ 1 (F a) (Icc 0 1)) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt (fun t => ∑ a, ∫ x, F a x ∂q t a) (∑ a, ∫ x, L F a x ∂q τ a) (Ici 0) τ := by
  -- integrals of continuous functions are continuous in time
  have hcont : ∀ (f : σ → ℝ → ℝ), (∀ a, ContinuousOn (f a) (Icc 0 1)) →
      Continuous fun t => ∑ a, ∫ x, f a x ∂q t a := by
    intro f hf
    refine continuous_finsetSum _ fun a _ => continuous_iff_continuousAt.2 fun t => ?_
    exact tendsto_integral_of_tendsto_moments (C := N) (Eventually.of_forall fun s => hq s a)
      (hq t a) (Eventually.of_forall fun s => hN s a) (fun m => (hm a m).tendsto t) (hf a)
  have hΨ := hcont _ (hL F hF)
  have hsum : ∀ (f g : σ → ℝ → ℝ), (∀ a, ContinuousOn (f a) (Icc 0 1)) →
      (∀ a, ContinuousOn (g a) (Icc 0 1)) → ∀ c : ℝ, 0 ≤ c →
      (∀ a, ∀ x ∈ Icc (0 : ℝ) 1, |f a x - g a x| ≤ c) → ∀ t,
      |(∑ a, ∫ x, f a x ∂q t a) - ∑ a, ∫ x, g a x ∂q t a| ≤ Fintype.card σ * (c * N) := by
    intro f g hf hg c hc h t
    rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ =>
      (abs_integral_sub_integral_le (hq t a) (hf a) (hg a) (h a)).trans
        (mul_le_mul_of_nonneg_left (hN t a) hc)
  -- the integrated equation
  have key : ∀ t ∈ Ici (0 : ℝ), ∑ a, ∫ x, F a x ∂q t a
      = (∑ a, ∫ x, F a x ∂q 0 a) + ∫ s in (0 : ℝ)..t, ∑ a, ∫ x, L F a x ∂q s a := by
    intro t (ht : 0 ≤ t)
    set D : ℝ := (∑ a, ∫ x, F a x ∂q t a) - ((∑ a, ∫ x, F a x ∂q 0 a)
      + ∫ s in (0 : ℝ)..t, ∑ a, ∫ x, L F a x ∂q s a) with hD
    set M : ℝ := Fintype.card σ * |N| * (2 + |C| * t) with hM
    have hM0 : 0 ≤ M := by positivity
    have hbound : ∀ δ : ℝ≥0, 0 < δ → |D| ≤ δ * M := by
      intro δ hδ
      choose P hP0 hPL using fun a => exists_polynomial_lipschitzOnWith_sub (hF a) hδ
      set G : σ → ℝ → ℝ := fun a x => (P a).eval x with hG
      have hGc : ∀ a, ContDiffOn ℝ 1 (G a) (Icc 0 1) := fun a => contDiffOn_polynomial_eval _ _
      have h1 : ∀ a, ∀ x ∈ Icc (0 : ℝ) 1, |F a x - G a x| ≤ δ := fun a x hx =>
        abs_le_of_lipschitzOnWith_unit (hPL a) (by rw [hP0, sub_self]) hx
      have h2 : ∀ a, ∀ x ∈ Icc (0 : ℝ) 1, |L F a x - L G a x| ≤ |C| * δ := fun a x hx =>
        (hstab F G hF hGc δ hPL (fun a => (hP0 a).symm) a x hx).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) δ.2)
      have hN' : ∀ c : ℝ, 0 ≤ c → Fintype.card σ * (c * N) ≤ Fintype.card σ * (c * |N|) :=
        fun c hc => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_abs_self N) hc) (Nat.cast_nonneg _)
      have e1 := fun s => (hsum F G (fun a => (hF a).continuousOn) (fun a => (hGc a).continuousOn)
        δ δ.2 h1 s).trans (hN' _ δ.2)
      have e2 := fun s => (hsum _ _ (hL F hF) (hL G hGc) _ (mul_nonneg (abs_nonneg C) δ.2) h2
        s).trans (hN' _ (mul_nonneg (abs_nonneg C) δ.2))
      have hΨG := hcont _ (hL G hGc)
      have hFTC : ∫ s in (0 : ℝ)..t, ∑ a, ∫ x, L G a x ∂q s a
          = (∑ a, ∫ x, G a x ∂q t a) - ∑ a, ∫ x, G a x ∂q 0 a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
          (hcont _ fun a => (hGc a).continuousOn).continuousOn
          (fun s hs => (hpoly P s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
          (hΨG.intervalIntegrable _ _)
      have e3 : |(∫ s in (0 : ℝ)..t, ∑ a, ∫ x, L F a x ∂q s a)
          - ∫ s in (0 : ℝ)..t, ∑ a, ∫ x, L G a x ∂q s a|
          ≤ Fintype.card σ * (|C| * δ * |N|) * t := by
        rw [← intervalIntegral.integral_sub (hΨ.intervalIntegrable _ _)
          (hΨG.intervalIntegrable _ _), ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := Fintype.card σ * (|C| * δ * |N|)) fun s _ => ?_).trans_eq ?_
        · rw [Real.norm_eq_abs]
          exact e2 s
        · rw [sub_zero, abs_of_nonneg ht]
      rw [hFTC] at e3
      have a := abs_le.1 (e1 t)
      have b := abs_le.1 (e1 0)
      have d := abs_le.1 e3
      rw [abs_le, hD, hM]
      constructor <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2]
    have hD0 : |D| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hδ : 0 < ε / (M + 1) := div_pos hε (by positivity)
      have h := hbound ⟨_, hδ.le⟩ hδ
      rw [zero_add]
      refine h.trans ?_
      change ε / (M + 1) * M ≤ ε
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
    have := abs_nonpos_iff.1 hD0
    rwa [hD, sub_eq_zero] at this
  have hprim : HasDerivAt (fun t => (∑ a, ∫ x, F a x ∂q 0 a)
      + ∫ s in (0 : ℝ)..t, ∑ a, ∫ x, L F a x ∂q s a) (∑ a, ∫ x, L F a x ∂q τ a) τ :=
    (intervalIntegral.integral_hasDerivAt_right (hΨ.intervalIntegrable _ _)
      (hΨ.stronglyMeasurableAtFilter _ _) hΨ.continuousAt).const_add _
  exact hprim.hasDerivWithinAt.congr_of_mem key hτ

end PhysicsMath.Mathematics
