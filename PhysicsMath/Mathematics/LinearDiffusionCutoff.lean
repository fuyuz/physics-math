module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stationary measures of linear diffusions with jumps: test functions of quadratic growth

The operator `𝓛f(x) = Df(x)(Ax) + ∑ₐ dₐ D²f(x)(vₐ, vₐ) + ∑ₖ λₖ (f(Rₖx) - f(x))` has a linear
drift, a constant diffusion and jumps by linear maps. If `∫ 𝓛φ dμ = 0` for every `φ` that is `C²`
with compact support, and `μ` has a finite second moment, then `∫ 𝓛f dμ = 0` also for `C²`
functions `f` of quadratic growth, such as products of two coordinates. Pure analysis; no physical
assumption is used.

## Main definitions
- `linearDiffusionGenerator`

## Main results
- `integral_linearDiffusionGenerator_eq_zero`
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The operator `Df(x)(Ax) + ∑ₐ dₐ D²f(x)(vₐ, vₐ) + ∑ₖ λₖ (f(Rₖx) - f(x))`. -/
noncomputable def linearDiffusionGenerator (A : E →L[ℝ] E) (v : ι → E) (d : ι → ℝ)
    (R : κ → E →L[ℝ] E) (rate : κ → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (A x) + ∑ a, d a * fderiv ℝ (fderiv ℝ f) x (v a) (v a)
    + ∑ k, rate k * (f (R k x) - f x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Smooth cut-offs**: functions with compact support that are `1` on a ball of radius `r ≥ 1`
and whose `k`-th derivatives decay like `(1 + |x|)^{-k}`, with a constant independent of `r`. -/
private theorem exists_cutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∃ χ : E → ℝ,
    ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ (∀ x, ‖x‖ ≤ r → χ x = 1) ∧ (∀ x, |χ x| ≤ 1)
      ∧ (∀ x, (1 + ‖x‖) * ‖fderiv ℝ χ x‖ ≤ C)
      ∧ ∀ x, (1 + ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ C := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ 2 χ := χ.contDiff
  have hχ' : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right le_rfl
  obtain ⟨M1, hM1⟩ := (hχ'.continuous).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  obtain ⟨M2, hM2⟩ := (hχ'.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((χ.hasCompactSupport.fderiv ℝ).fderiv ℝ)
  have hM10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
  have hM20 : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0)
  refine ⟨3 * M1 + 9 * M2, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hri : ‖r⁻¹‖ = r⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 hr0.le)
  have hD1 : fderiv ℝ (fun x => χ (r⁻¹ • x)) = fun x => r⁻¹ • fderiv ℝ χ (r⁻¹ • x) :=
    funext fun x => fderiv_comp_smul _
  have hD2 : ∀ x, fderiv ℝ (fderiv ℝ fun x => χ (r⁻¹ • x)) x
      = r⁻¹ • r⁻¹ • fderiv ℝ (fderiv ℝ χ) (r⁻¹ • x) := fun x => by
    have hd : Differentiable ℝ fun x : E => fderiv ℝ χ (r⁻¹ • x) :=
      (hχ'.differentiable one_ne_zero).comp (differentiable_id.const_smul r⁻¹)
    rw [hD1, fderiv_fun_const_smul (hd x), fderiv_comp_smul]
  -- outside the ball of radius `2r` the derivatives vanish
  have hout : ∀ x : E, ¬‖x‖ ≤ 2 * r → r⁻¹ • x ∉ tsupport χ := fun x hx hm => by
    rw [χ.tsupport_eq, mem_closedBall_zero_iff, norm_smul, hri, inv_mul_le_iff₀ hr0,
      mul_comm] at hm
    exact hx hm
  refine ⟨fun x => χ (r⁻¹ • x), hχ.comp (contDiff_const_smul _),
    χ.hasCompactSupport.comp_smul (inv_ne_zero hr0.ne'), fun x hx => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_⟩
  · refine χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, hri]
    exact (inv_mul_le_iff₀ hr0).2 (hx.trans_eq (mul_one _).symm)
  · exact (abs_of_nonneg χ.nonneg).trans_le χ.le_one
  · simp only [hD1]
    by_cases hx : ‖x‖ ≤ 2 * r
    · rw [norm_smul, hri]
      refine (mul_le_mul (show 1 + ‖x‖ ≤ 3 * r by linarith)
        (mul_le_mul_of_nonneg_left (hM1 _) (inv_nonneg.2 hr0.le)) (by positivity)
        (by positivity)).trans ?_
      rw [mul_assoc, mul_inv_cancel_left₀ hr0.ne']
      linarith
    · rw [fderiv_of_notMem_tsupport ℝ (hout x hx), smul_zero, norm_zero, mul_zero]
      positivity
  · rw [hD2]
    by_cases hx : ‖x‖ ≤ 2 * r
    · have hsm : ∀ T : E →L[ℝ] E →L[ℝ] ℝ, ‖r⁻¹ • T‖ ≤ r⁻¹ * ‖T‖ := fun T =>
        (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq (by rw [hri])
      have hT : ‖r⁻¹ • r⁻¹ • fderiv ℝ (fderiv ℝ χ) (r⁻¹ • x)‖ ≤ r⁻¹ * (r⁻¹ * M2) :=
        (hsm _).trans (mul_le_mul_of_nonneg_left ((hsm _).trans
          (mul_le_mul_of_nonneg_left (hM2 _) (inv_nonneg.2 hr0.le))) (inv_nonneg.2 hr0.le))
      refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (show 1 + ‖x‖ ≤ 3 * r by linarith) 2)
        hT (ContinuousLinearMap.opNorm_nonneg _) (by positivity)).trans ?_
      have e : (3 * r) ^ 2 * (r⁻¹ * (r⁻¹ * M2)) = 9 * M2 := by
        field_simp
        ring
      rw [e]
      linarith
    · rw [fderiv_of_notMem_tsupport ℝ fun hm => hout x hx (tsupport_fderiv_subset ℝ hm),
        smul_zero, smul_zero, ContinuousLinearMap.opNorm_zero, mul_zero]
      positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The functions `|f| ≤ c (1 + |x|²)`, `|Df| ≤ c (1 + |x|)`, `|D²f| ≤ c` stay of this kind under
the multiplication by a cut-off. -/
private theorem quadratic_growth_mul_cutoff {f χ : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hχ : ContDiff ℝ 2 χ) {c C : ℝ} (hC : 0 ≤ C) (h0 : ∀ x, |f x| ≤ c * (1 + ‖x‖ ^ 2))
    (h1 : ∀ x, ‖fderiv ℝ f x‖ ≤ c * (1 + ‖x‖)) (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ c)
    (k0 : ∀ x, |χ x| ≤ 1) (k1 : ∀ x, (1 + ‖x‖) * ‖fderiv ℝ χ x‖ ≤ C)
    (k2 : ∀ x, (1 + ‖x‖) ^ 2 * ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ C) (x : E) :
    |f x * χ x| ≤ c * (3 * C + 1) * (1 + ‖x‖ ^ 2)
      ∧ ‖fderiv ℝ (fun y => f y * χ y) x‖ ≤ c * (3 * C + 1) * (1 + ‖x‖)
      ∧ ‖fderiv ℝ (fderiv ℝ fun y => f y * χ y) x‖ ≤ c * (3 * C + 1) := by
  have hc : 0 ≤ c := (abs_nonneg _).trans ((h0 0).trans_eq (by simp))
  have hr := norm_nonneg x
  have hq : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith
  -- the derivative of the cut-off times the function
  have a1 : |f x| * ‖fderiv ℝ χ x‖ ≤ c * C * (1 + ‖x‖) := by
    refine (mul_le_mul_of_nonneg_right ((h0 x).trans (mul_le_mul_of_nonneg_left hq hc))
      (norm_nonneg _)).trans ?_
    calc c * (1 + ‖x‖) ^ 2 * ‖fderiv ℝ χ x‖
        = c * (1 + ‖x‖) * ((1 + ‖x‖) * ‖fderiv ℝ χ x‖) := by ring
      _ ≤ c * (1 + ‖x‖) * C := mul_le_mul_of_nonneg_left (k1 x) (by positivity)
      _ = _ := by ring
  have a2 : |f x| * ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ c * C := by
    refine (mul_le_mul_of_nonneg_right ((h0 x).trans (mul_le_mul_of_nonneg_left hq hc))
      (ContinuousLinearMap.opNorm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (k2 x) hc
  have a3 : ‖fderiv ℝ f x‖ * ‖fderiv ℝ χ x‖ ≤ c * C := by
    refine (mul_le_mul_of_nonneg_right (h1 x) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (k1 x) hc
  have hcC : 0 ≤ c * C := mul_nonneg hc hC
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    refine (mul_le_mul (h0 x) (k0 x) (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc (by linarith)) (by positivity)
  · rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_mul_le hf hχ x (n := 1) one_le_two).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.reduceSub,
      norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs]
    have a4 := mul_le_mul (h1 x) (k0 x) (abs_nonneg _) (by positivity)
    have : 0 ≤ c * C * (1 + ‖x‖) := mul_nonneg hcC (by positivity)
    linarith
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    refine (norm_iteratedFDeriv_mul_le hf hχ x (n := 2) le_rfl).trans ?_
    have e : ∀ g : E → ℝ, ‖iteratedFDeriv ℝ 2 g x‖ = ‖fderiv ℝ (fderiv ℝ g) x‖ := fun g => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul, Nat.sub_zero,
      Nat.reduceSub, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, e,
      Real.norm_eq_abs]
    have a4 := mul_le_mul (h2 x) (k0 x) (abs_nonneg _) hc
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The operator applied to a function of quadratic growth is of quadratic growth. -/
private theorem abs_linearDiffusionGenerator_le (A : E →L[ℝ] E) (v : ι → E) (d : ι → ℝ)
    (R : κ → E →L[ℝ] E) (rate : κ → ℝ) {f : E → ℝ} {c : ℝ} (h0 : ∀ x, |f x| ≤ c * (1 + ‖x‖ ^ 2))
    (h1 : ∀ x, ‖fderiv ℝ f x‖ ≤ c * (1 + ‖x‖)) (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ c) (x : E) :
    |linearDiffusionGenerator A v d R rate f x|
      ≤ c * (2 * ‖A‖ + ∑ a, |d a| * ‖v a‖ ^ 2 + ∑ k, |rate k| * (2 + ‖R k‖ ^ 2))
        * (1 + ‖x‖ ^ 2) := by
  have hc : 0 ≤ c := (abs_nonneg _).trans ((h0 0).trans_eq (by simp))
  have hx := norm_nonneg x
  have hdrift : |fderiv ℝ f x (A x)| ≤ c * (2 * ‖A‖) * (1 + ‖x‖ ^ 2) := by
    refine ((fderiv ℝ f x).le_opNorm _).trans ?_
    refine (mul_le_mul (h1 x) (A.le_opNorm x) (norm_nonneg _) (by positivity)).trans ?_
    have : (1 + ‖x‖) * ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith
    calc c * (1 + ‖x‖) * (‖A‖ * ‖x‖) = c * ‖A‖ * ((1 + ‖x‖) * ‖x‖) := by ring
      _ ≤ c * ‖A‖ * (2 * (1 + ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hsecond : ∀ a, |d a * fderiv ℝ (fderiv ℝ f) x (v a) (v a)|
      ≤ c * (|d a| * ‖v a‖ ^ 2) * (1 + ‖x‖ ^ 2) := fun a => by
    rw [abs_mul, sq]
    have e : |fderiv ℝ (fderiv ℝ f) x (v a) (v a)| ≤ c * ‖v a‖ * ‖v a‖ := by
      refine ((fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ _ _).trans ?_
      gcongr
      exact h2 x
    refine (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans ?_
    have : 0 ≤ c * (|d a| * (‖v a‖ * ‖v a‖)) * ‖x‖ ^ 2 := by positivity
    linarith
  have hjump : ∀ k, |rate k * (f (R k x) - f x)|
      ≤ c * (|rate k| * (2 + ‖R k‖ ^ 2)) * (1 + ‖x‖ ^ 2) := fun k => by
    rw [abs_mul]
    have hR : ‖R k x‖ ^ 2 ≤ ‖R k‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((R k).le_opNorm x) 2
    have e : |f (R k x) - f x| ≤ c * (2 + ‖R k‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
      refine (abs_sub _ _).trans ((add_le_add (h0 _) (h0 _)).trans ?_)
      have u1 := mul_le_mul_of_nonneg_left hR hc
      have u2 : 0 ≤ c * (‖R k‖ ^ 2 + ‖x‖ ^ 2) := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans_eq ?_
    ring
  rw [linearDiffusionGenerator, mul_add c, mul_add c, add_mul, add_mul, Finset.mul_sum,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hdrift
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hsecond a))))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hjump k)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_linearDiffusionGenerator (A : E →L[ℝ] E) (v : ι → E) (d : ι → ℝ)
    (R : κ → E →L[ℝ] E) (rate : κ → ℝ) {g : E → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (linearDiffusionGenerator A v d R rate g) := by
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right le_rfl
  have c1 := hg'.continuous
  have c2 := hg'.continuous_fderiv one_ne_zero
  have c0 := hg.continuous
  unfold linearDiffusionGenerator
  fun_prop

/-- **Test functions of quadratic growth**: a measure with finite second moment that satisfies
`∫ 𝓛φ dμ = 0` for all `C²` functions with compact support satisfies it for all `C²` functions with
`|f| ≤ c (1 + |x|²)`, `|Df| ≤ c (1 + |x|)` and bounded second derivative. -/
theorem integral_linearDiffusionGenerator_eq_zero {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : Integrable (fun x => ‖x‖ ^ 2) μ) (A : E →L[ℝ] E) (v : ι → E) (d : ι → ℝ)
    (R : κ → E →L[ℝ] E) (rate : κ → ℝ)
    (h : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x, linearDiffusionGenerator A v d R rate φ x ∂μ = 0)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {c : ℝ} (h0 : ∀ x, |f x| ≤ c * (1 + ‖x‖ ^ 2))
    (h1 : ∀ x, ‖fderiv ℝ f x‖ ≤ c * (1 + ‖x‖)) (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ c) :
    ∫ x, linearDiffusionGenerator A v d R rate f x ∂μ = 0 := by
  obtain ⟨C, hC, hcut⟩ := exists_cutoff (E := E)
  choose χ hχ hχc hχ1 k0 k1 k2 using fun n : ℕ =>
    hcut (n + 1) (le_add_of_nonneg_left n.cast_nonneg)
  -- the truncated functions
  set φ : ℕ → E → ℝ := fun n x => f x * χ n x with hφ
  have hφd : ∀ n, ContDiff ℝ 2 (φ n) := fun n => hf.mul (hχ n)
  have hbound : ∀ n x, ‖linearDiffusionGenerator A v d R rate (φ n) x‖
      ≤ c * (3 * C + 1) * (2 * ‖A‖ + ∑ a, |d a| * ‖v a‖ ^ 2
        + ∑ k, |rate k| * (2 + ‖R k‖ ^ 2)) * (1 + ‖x‖ ^ 2) := fun n x => by
    have H := quadratic_growth_mul_cutoff hf (hχ n) hC h0 h1 h2 (k0 n) (k1 n) (k2 n)
    exact abs_linearDiffusionGenerator_le A v d R rate (fun y => (H y).1) (fun y => (H y).2.1)
      (fun y => (H y).2.2) x
  -- the limit
  have hev : ∀ x : E, ∀ᶠ n in atTop, φ n =ᶠ[𝓝 x] f ∧ ∀ k, φ n (R k x) = f (R k x) := by
    intro x
    have hone : ∀ (n : ℕ) (y : E), ‖y‖ ≤ n + 1 → φ n y = f y := fun n y hy => by
      simp [hφ, hχ1 n y hy]
    have hk : ∀ᶠ n : ℕ in atTop, ∀ k, ‖R k x‖ ≤ n := eventually_all.2 fun k =>
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [hk, tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn hx
    refine ⟨?_, fun k => hone n _ ((hn k).trans (le_add_of_nonneg_right zero_le_one))⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖x‖ < (n : ℝ) + 1 by linarith)] with y hy
    exact hone n y (le_of_lt hy)
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n => linearDiffusionGenerator A v d R rate (φ n))
    (f := linearDiffusionGenerator A v d R rate f) _
    (fun n => (continuous_linearDiffusionGenerator A v d R rate (hφd n)).aestronglyMeasurable)
    (((integrable_const 1).add hμ).const_mul _) (fun n => .of_forall (hbound n))
    (.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x] with n ⟨hn, hk⟩
      have e1 : fderiv ℝ (φ n) x = fderiv ℝ f x := hn.fderiv_eq
      have e2 : fderiv ℝ (fderiv ℝ (φ n)) x = fderiv ℝ (fderiv ℝ f) x := hn.fderiv.fderiv_eq
      simp only [linearDiffusionGenerator, e1, e2, hk, hn.eq_of_nhds])
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun n => (h _ (hφd n) ((hχc n).mul_left)).symm)

end PhysicsMath.Mathematics
