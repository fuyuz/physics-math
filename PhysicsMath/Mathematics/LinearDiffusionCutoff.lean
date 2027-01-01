module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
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
  have hc : 0 ≤ c := (abs_nonneg _).trans ((h0 0).trans_eq (by simp))
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ 2 χ := χ.contDiff
  have hχ' : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right le_rfl
  obtain ⟨M1, hM1⟩ := (hχ'.continuous).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  obtain ⟨M2, hM2⟩ := (hχ'.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((χ.hasCompactSupport.fderiv ℝ).fderiv ℝ)
  have hM10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
  have hM20 : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0)
  set l : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with hl
  have hl0 : ∀ n, 0 < l n := fun n => by positivity
  have hl1 : ∀ n, l n ≤ 1 := fun n => inv_le_one_of_one_le₀ (le_add_of_nonneg_left n.cast_nonneg)
  set χn : ℕ → E → ℝ := fun n x => χ (l n • x) with hχn
  have hχnd : ∀ n, ContDiff ℝ 2 (χn n) := fun n => hχ.comp (contDiff_const_smul _)
  have hD1 : ∀ n x, fderiv ℝ (χn n) x = l n • fderiv ℝ χ (l n • x) := by
    intro n x
    have := ((hχ.differentiable two_ne_zero (l n • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (l n))).fderiv
    rw [show χn n = χ ∘ HSMul.hSMul (l n) from rfl, this]
    ext y
    simp
  have hD2 : ∀ n x, fderiv ℝ (fderiv ℝ (χn n)) x
      = l n • l n • fderiv ℝ (fderiv ℝ χ) (l n • x) := by
    intro n x
    have h3 : fderiv ℝ (χn n) = fun y => l n • fderiv ℝ χ (l n • y) := funext (hD1 n)
    have := (((hχ'.differentiable one_ne_zero (l n • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (l n))).const_smul (l n)).fderiv
    rw [h3, show (fun y => l n • fderiv ℝ χ (l n • y))
      = l n • (fderiv ℝ χ ∘ HSMul.hSMul (l n)) from rfl, this]
    ext y z
    simp
  -- bounds on the cut-offs
  have hb0 : ∀ n x, |χn n x| ≤ 1 := fun n x => by
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  have hb1 : ∀ n x, ‖fderiv ℝ (χn n) x‖ ≤ M1 := by
    intro n x
    rw [hD1, norm_smul, Real.norm_of_nonneg (hl0 n).le]
    exact (mul_le_mul (hl1 n) (hM1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hb1' : ∀ n x, ‖fderiv ℝ (χn n) x‖ * ‖x‖ ≤ 2 * M1 := by
    intro n x
    rcases le_or_gt ‖l n • x‖ 2 with hx | hx
    · rw [norm_smul, Real.norm_of_nonneg (hl0 n).le] at hx
      rw [hD1, norm_smul, Real.norm_of_nonneg (hl0 n).le, mul_right_comm]
      exact mul_le_mul hx (hM1 _) (norm_nonneg _) zero_le_two
    · have h3 : fderiv ℝ χ (l n • x) = 0 := by
        refine fderiv_of_notMem_tsupport ℝ fun hm => ?_
        rw [χ.tsupport_eq, mem_closedBall_zero_iff] at hm
        exact absurd hm (not_le.2 hx)
      rw [hD1, h3, smul_zero, norm_zero, zero_mul]
      positivity
  have hb2 : ∀ n x, ‖fderiv ℝ (fderiv ℝ (χn n)) x‖ ≤ M2 := by
    intro n x
    have hll : l n * l n ≤ 1 := by nlinarith [hl0 n, hl1 n]
    refine ContinuousLinearMap.opNorm_le_bound _ hM20 fun y => ?_
    rw [hD2]
    simp only [smul_apply, smul_smul]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hl0 n).le (hl0 n).le)]
    refine (mul_le_mul hll ((fderiv ℝ (fderiv ℝ χ) _).le_of_opNorm_le (hM2 _) y)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  -- the truncated functions
  set φ : ℕ → E → ℝ := fun n x => f x * χn n x with hφ
  have hφd : ∀ n, ContDiff ℝ 2 (φ n) := fun n => hf.mul (hχnd n)
  have hφc : ∀ n, HasCompactSupport (φ n) := fun n =>
    (χ.hasCompactSupport.comp_smul (hl0 n).ne').mul_left
  have hfd : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right le_rfl
  have hE1 : ∀ n x, fderiv ℝ (φ n) x = f x • fderiv ℝ (χn n) x + χn n x • fderiv ℝ f x :=
    fun n x => fderiv_mul (hfd x) ((hχnd n).differentiable two_ne_zero x)
  have hE2 : ∀ n x (y z : E), fderiv ℝ (fderiv ℝ (φ n)) x y z
      = f x * fderiv ℝ (fderiv ℝ (χn n)) x y z + fderiv ℝ f x y * fderiv ℝ (χn n) x z
        + (χn n x * fderiv ℝ (fderiv ℝ f) x y z
          + fderiv ℝ (χn n) x y * fderiv ℝ f x z) := by
    intro n x y z
    have hg' : ContDiff ℝ 1 (fderiv ℝ (χn n)) := (hχnd n).fderiv_right le_rfl
    have h3 := ((hfd x).hasFDerivAt.smul (hg'.differentiable one_ne_zero x).hasFDerivAt).add
      (((hχnd n).differentiable two_ne_zero x).hasFDerivAt.smul
        (hf'.differentiable one_ne_zero x).hasFDerivAt)
    have h4 : fderiv ℝ (φ n)
        = f • fderiv ℝ (χn n) + χn n • fderiv ℝ f := funext (hE1 n)
    rw [h4, h3.fderiv]
    simp
  -- the dominating function
  set K : ℝ := c * (2 * M1 + 1) * ‖A‖ * 2
      + ∑ a, |d a| * (c * (M2 + 2 * M1 + 1) * ‖v a‖ ^ 2 * 2)
      + ∑ k, |rate k| * (c * (2 + ‖R k‖ ^ 2)) with hK
  have hbound : ∀ n x, ‖linearDiffusionGenerator A v d R rate (φ n) x‖
      ≤ K * (1 + ‖x‖ ^ 2) := by
    intro n x
    have hx := norm_nonneg x
    have hx1 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    have hdrift : |fderiv ℝ (φ n) x (A x)| ≤ c * (2 * M1 + 1) * ‖A‖ * 2 * (1 + ‖x‖ ^ 2) := by
      have hA : ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
      have e1 : |fderiv ℝ (χn n) x (A x)| ≤ 2 * M1 * ‖A‖ := by
        refine ((fderiv ℝ (χn n) x).le_opNorm _).trans ?_
        refine (mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans ?_
        rw [mul_left_comm, mul_comm (2 * M1)]
        exact mul_le_mul_of_nonneg_left (hb1' n x) (norm_nonneg _)
      have e2 : |fderiv ℝ f x (A x)| ≤ c * ‖A‖ * 2 * (1 + ‖x‖ ^ 2) := by
        refine ((fderiv ℝ f x).le_opNorm _).trans ?_
        refine (mul_le_mul (h1 x) hA (norm_nonneg _) (by positivity)).trans ?_
        have : (1 + ‖x‖) * ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith
        calc c * (1 + ‖x‖) * (‖A‖ * ‖x‖) = c * ‖A‖ * ((1 + ‖x‖) * ‖x‖) := by ring
          _ ≤ c * ‖A‖ * (2 * (1 + ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      rw [hE1]
      simp only [add_apply, smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      refine (add_le_add (mul_le_mul (h0 x) e1 (abs_nonneg _) (by positivity))
        (mul_le_mul (hb0 n x) e2 (abs_nonneg _) zero_le_one)).trans ?_
      have : 0 ≤ c * ‖A‖ * (1 + ‖x‖ ^ 2) * (2 * M1) := by positivity
      nlinarith
    have hsecond : ∀ a, |fderiv ℝ (fderiv ℝ (φ n)) x (v a) (v a)|
        ≤ c * (M2 + 2 * M1 + 1) * ‖v a‖ ^ 2 * 2 * (1 + ‖x‖ ^ 2) := by
      intro a
      have hv := norm_nonneg (v a)
      have e1 : |fderiv ℝ (fderiv ℝ (χn n)) x (v a) (v a)| ≤ M2 * ‖v a‖ * ‖v a‖ := by
        refine (((fderiv ℝ (fderiv ℝ (χn n)) x).le_opNorm₂ _ _)).trans ?_
        gcongr
        exact hb2 n x
      have e2 : |fderiv ℝ f x (v a)| ≤ c * (1 + ‖x‖) * ‖v a‖ :=
        ((fderiv ℝ f x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h1 x) hv)
      have e3 : |fderiv ℝ (χn n) x (v a)| ≤ M1 * ‖v a‖ :=
        ((fderiv ℝ (χn n) x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb1 n x) hv)
      have e4 : |fderiv ℝ (fderiv ℝ f) x (v a) (v a)| ≤ c * ‖v a‖ * ‖v a‖ := by
        refine ((fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ _ _).trans ?_
        gcongr
        exact h2 x
      rw [hE2]
      have t1 : |f x * fderiv ℝ (fderiv ℝ (χn n)) x (v a) (v a)|
          ≤ c * (1 + ‖x‖ ^ 2) * (M2 * ‖v a‖ * ‖v a‖) := by
        rw [abs_mul]
        exact mul_le_mul (h0 x) e1 (abs_nonneg _) (by positivity)
      have t2 : |fderiv ℝ f x (v a) * fderiv ℝ (χn n) x (v a)|
          ≤ c * (1 + ‖x‖) * ‖v a‖ * (M1 * ‖v a‖) := by
        rw [abs_mul]
        exact mul_le_mul e2 e3 (abs_nonneg _) (by positivity)
      have t3 : |χn n x * fderiv ℝ (fderiv ℝ f) x (v a) (v a)| ≤ 1 * (c * ‖v a‖ * ‖v a‖) := by
        rw [abs_mul]
        exact mul_le_mul (hb0 n x) e4 (abs_nonneg _) zero_le_one
      have t4 : |fderiv ℝ (χn n) x (v a) * fderiv ℝ f x (v a)|
          ≤ c * (1 + ‖x‖) * ‖v a‖ * (M1 * ‖v a‖) := by
        rwa [mul_comm]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
        ((abs_add_le _ _).trans (add_le_add t3 t4))).trans ?_)
      have hq : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg ‖x‖]
      have hq1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have u1 : c * ‖v a‖ ^ 2 * M1 * (1 + ‖x‖) ≤ c * ‖v a‖ ^ 2 * M1 * (2 * (1 + ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      have u2 : c * ‖v a‖ ^ 2 * 1 ≤ c * ‖v a‖ ^ 2 * (1 + ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hq1 (by positivity)
      have u3 : 0 ≤ c * ‖v a‖ ^ 2 * (1 + ‖x‖ ^ 2) * (M2 + 1) := by positivity
      nlinarith [u1, u2, u3]
    have hjump : ∀ k, |φ n (R k x) - φ n x| ≤ c * (2 + ‖R k‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
      intro k
      have hφb : ∀ y, |φ n y| ≤ c * (1 + ‖y‖ ^ 2) := fun y => by
        rw [hφ, abs_mul]
        exact (mul_le_mul (h0 y) (hb0 n y) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hR : ‖R k x‖ ^ 2 ≤ ‖R k‖ ^ 2 * ‖x‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((R k).le_opNorm x) 2
      refine (abs_sub _ _).trans ((add_le_add (hφb _) (hφb _)).trans ?_)
      have u1 := mul_le_mul_of_nonneg_left hR hc
      have u2 : 0 ≤ c * (‖R k‖ ^ 2 + ‖x‖ ^ 2) := by positivity
      nlinarith
    rw [linearDiffusionGenerator, Real.norm_eq_abs, hK, add_mul, add_mul, Finset.sum_mul,
      Finset.sum_mul]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hdrift
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_))))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)))
    · rw [abs_mul, mul_assoc |d a|]
      exact mul_le_mul_of_nonneg_left (hsecond a) (abs_nonneg _)
    · rw [abs_mul, mul_assoc |rate k|]
      exact mul_le_mul_of_nonneg_left (hjump k) (abs_nonneg _)
  -- the limit
  have hev : ∀ x : E, ∀ᶠ n in atTop, φ n =ᶠ[𝓝 x] f ∧ ∀ k, φ n (R k x) = f (R k x) := by
    intro x
    have hone : ∀ (n : ℕ) (y : E), ‖y‖ ≤ n + 1 → φ n y = f y := by
      intro n y hy
      have : χn n y = 1 := by
        refine χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
        rw [norm_smul, Real.norm_of_nonneg (hl0 n).le, hl]
        exact (inv_mul_le_iff₀ (by positivity)).2 (hy.trans_eq (mul_one _).symm)
      rw [hφ]
      simp [this]
    have hk : ∀ᶠ n : ℕ in atTop, ∀ k, ‖R k x‖ ≤ n := eventually_all.2 fun k =>
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [hk, tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn hx
    refine ⟨?_, fun k => hone n _ ((hn k).trans (le_add_of_nonneg_right zero_le_one))⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖x‖ < (n : ℝ) + 1 by linarith)] with y hy
    exact hone n y (le_of_lt hy)
  have hcont : ∀ g : E → ℝ, ContDiff ℝ 2 g →
      Continuous (linearDiffusionGenerator A v d R rate g) := by
    intro g hg
    have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right le_rfl
    have c1 := hg'.continuous
    have c2 := hg'.continuous_fderiv one_ne_zero
    have c0 := hg.continuous
    unfold linearDiffusionGenerator
    fun_prop
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n => linearDiffusionGenerator A v d R rate (φ n))
    (f := linearDiffusionGenerator A v d R rate f) (fun x => K * (1 + ‖x‖ ^ 2))
    (fun n => (hcont _ (hφd n)).aestronglyMeasurable)
    (((integrable_const 1).add hμ).const_mul K) (fun n => .of_forall (hbound n))
    (.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x] with n ⟨hn, hk⟩
      have e1 : fderiv ℝ (φ n) x = fderiv ℝ f x := hn.fderiv_eq
      have e2 : fderiv ℝ (fderiv ℝ (φ n)) x = fderiv ℝ (fderiv ℝ f) x := hn.fderiv.fderiv_eq
      simp only [linearDiffusionGenerator, e1, e2, hk, hn.eq_of_nhds])
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun n => (h _ (hφd n) (hφc n)).symm)

end PhysicsMath.Mathematics
