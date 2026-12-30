module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.OperatorExponential

/-!
# The exponential of the commutator

For an element `a` of a Banach algebra, `adOp a` is the operator `b ↦ a b - b a`. Pure analysis;
no physical assumption is used.

## Main results
- `exp_intertwine`: a continuous real-linear map that intertwines `M` and `N` intertwines `exp M` and
  `exp N`
- `exp_adOp_apply`: `exp (adOp a) b = exp a * b * exp (-a)`
- `hasSum_exp_sub_self`, `hasSum_integral_exp_smul_sub_self`: the series of `exp M x - x` and of
  `∫₀¹ exp (s M) x ds - x`
- `hasDerivAt_exp_comp`: the derivative of `exp (X t)`,
  `(∫₀¹ exp (s ad_X) X' ds) exp X`
-/

@[expose] public section

open NormedSpace intervalIntegral
open scoped Nat

namespace PhysicsMath.Mathematics

section Series

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The exponential series of an operator, applied to a vector. -/
theorem hasSum_exp_apply (M : E →L[ℂ] E) (x : E) :
    HasSum (fun n : ℕ => (n ! : ℂ)⁻¹ • (M ^ n) x) (exp M x) :=
  (exp_series_hasSum_exp' (𝕂 := ℂ) M).mapL (ContinuousLinearMap.apply ℂ E x)

/-- A continuous real-linear map that intertwines two operators intertwines their exponentials. -/
theorem exp_intertwine (f : E →L[ℝ] F) (M : E →L[ℂ] E) (N : F →L[ℂ] F)
    (h : ∀ x, f (M x) = N (f x)) (x : E) : f (exp M x) = exp N (f x) := by
  have hpow : ∀ n : ℕ, f ((M ^ n) x) = (N ^ n) (f x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, h, ih, pow_succ', mul_apply_eq_comp]
  refine ((hasSum_exp_apply M x).mapL f).unique ((hasSum_exp_apply N (f x)).congr_fun fun n => ?_)
  have hn : (n ! : ℂ)⁻¹ = (((n ! : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hn, Complex.coe_smul, Complex.coe_smul, map_smul, hpow]

/-- The series of `exp M x - x`. -/
theorem hasSum_exp_sub_self (M : E →L[ℂ] E) (x : E) :
    HasSum (fun n : ℕ => ((n + 1)! : ℂ)⁻¹ • (M ^ (n + 1)) x) (exp M x - x) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_exp_apply M x)
  simpa using h

/-- The series of `∫₀¹ exp (s M) x ds`. -/
theorem hasSum_integral_exp_smul (M : E →L[ℂ] E) (x : E) :
    HasSum (fun n : ℕ => ((n + 1)! : ℂ)⁻¹ • (M ^ n) x)
      (∫ s in (0 : ℝ)..1, exp (s • M) x) := by
  have hsm : ∀ (s : ℝ) (n : ℕ),
      (n ! : ℂ)⁻¹ • ((s • M) ^ n) x = s ^ n • ((n ! : ℂ)⁻¹ • (M ^ n) x) := by
    intro s n
    rw [smul_pow, _root_.smul_apply, smul_comm]
  have h : HasSum (fun n : ℕ => ∫ s in (0 : ℝ)..1, s ^ n • ((n ! : ℂ)⁻¹ • (M ^ n) x))
      (∫ s in (0 : ℝ)..1, exp (s • M) x) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n _ => ‖M‖ ^ n / n ! * ‖x‖) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · exact ((continuous_pow n).smul continuous_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun s hs => ?_
      rw [Set.uIoc_of_le zero_le_one] at hs
      have h1 : ‖(M ^ n) x‖ ≤ ‖M‖ ^ n * ‖x‖ := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
          exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
      rw [norm_smul, norm_smul, norm_pow, Real.norm_of_nonneg hs.1.le, norm_inv,
        Complex.norm_natCast, div_eq_inv_mul, mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs.1.le hs.2)).trans
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    · exact Filter.Eventually.of_forall fun _ _ =>
        (Real.summable_pow_div_factorial ‖M‖).mul_right _
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun s _ =>
        (hasSum_exp_apply (s • M) x).congr_fun fun n => (hsm s n).symm
  refine h.congr_fun fun n => ?_
  rw [intervalIntegral.integral_smul_const, integral_pow, one_pow, zero_pow n.succ_ne_zero,
    sub_zero, ← Complex.coe_smul, smul_smul, Nat.factorial_succ]
  congr 1
  push_cast
  rw [mul_inv, one_div]

/-- The series of `∫₀¹ exp (s M) x ds - x`. -/
theorem hasSum_integral_exp_smul_sub_self (M : E →L[ℂ] E) (x : E) :
    HasSum (fun n : ℕ => ((n + 2)! : ℂ)⁻¹ • (M ^ (n + 1)) x)
      ((∫ s in (0 : ℝ)..1, exp (s • M) x) - x) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_integral_exp_smul M x)
  simpa using h

end Series

section Adjoint

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The commutator with `a`, `b ↦ a b - b a`, as a linear map in both arguments. -/
noncomputable def adOp : 𝔸 →L[ℂ] 𝔸 →L[ℂ] 𝔸 :=
  ContinuousLinearMap.mul ℂ 𝔸 - (ContinuousLinearMap.mul ℂ 𝔸).flip

@[simp] theorem adOp_apply (a b : 𝔸) : adOp a b = a * b - b * a := rfl

variable [CompleteSpace 𝔸]

/-- **The exponential of the commutator** is the conjugation by the exponential. -/
theorem exp_adOp_apply (a b : 𝔸) : exp (adOp a) b = exp a * b * exp (-a) := by
  let +nondep : NormedAlgebra ℚ (𝔸 →L[ℂ] 𝔸) := .restrictScalars ℚ ℂ (𝔸 →L[ℂ] 𝔸)
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  set L : 𝔸 →L[ℂ] 𝔸 := ContinuousLinearMap.mul ℂ 𝔸 a with hL
  set R : 𝔸 →L[ℂ] 𝔸 := (ContinuousLinearMap.mul ℂ 𝔸).flip a with hR
  have hLR : Commute L (-R) := by
    have h : L * R = R * L := ContinuousLinearMap.ext fun x => (mul_assoc a x a).symm
    exact Commute.neg_right h
  have hLe : ∀ c : 𝔸, exp L c = exp a * c := fun c => by
    have hpow : ∀ n : ℕ, (L ^ n) c = a ^ n * c := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_assoc]; rfl
    refine (hasSum_exp_apply L c).unique
      (((exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_right c).congr_fun fun n => ?_)
    rw [hpow, smul_mul_assoc]
  have hRe : ∀ c : 𝔸, exp (-R) c = c * exp (-a) := fun c => by
    have hpow : ∀ n : ℕ, ((-R) ^ n) c = c * (-a) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : ∀ d, (-R) d = d * -a := fun d => by simp [hR]
        rw [pow_succ', mul_apply_eq_comp, ih, h1, pow_succ, mul_assoc]
    refine (hasSum_exp_apply (-R) c).unique
      (((exp_series_hasSum_exp' (𝕂 := ℂ) (-a)).mul_left c).congr_fun fun n => ?_)
    rw [hpow, mul_smul_comm]
  have h : adOp a = L + -R := by rw [← sub_eq_add_neg]; rfl
  rw [h, exp_add_of_commute hLR, mul_apply_eq_comp, hRe, hLe, mul_assoc]

/-- **The derivative of the exponential along a path**:
`d/dt exp (X t) = (∫₀¹ exp (s ad_{X t}) X' ds) exp (X t)`. -/
theorem hasDerivAt_exp_comp {X : ℝ → 𝔸} {X' : 𝔸} {t : ℝ} (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s => exp (X s))
      ((∫ s in (0 : ℝ)..1, exp (s • adOp (X t)) X') * exp (X t)) t := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  have hd : DifferentiableAt ℝ (exp : 𝔸 → 𝔸) (X t) :=
    (analyticAt_exp_of_mem_ball (𝕂 := ℝ) (X t)
      (by rw [expSeries_radius_eq_top]; exact Metric.mem_eball.2 (edist_lt_top _ _))
      ).differentiableAt
  have hline : HasDerivAt (fun ε : ℝ => X t + ε • X') X' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X').const_add (X t)
  have h0 : X t = (fun ε : ℝ => X t + ε • X') 0 := by simp
  have h1 := (h0 ▸ hd.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
  have h2 := h1.unique (hasDerivAt_exp_add_smul (X t) X')
  refine (hd.hasFDerivAt.comp_hasDerivAt t hX).congr_deriv ?_
  have hc : Continuous fun s : ℝ => exp (s • adOp (X t)) X' := by
    let +nondep : NormedAlgebra ℚ (𝔸 →L[ℂ] 𝔸) := .restrictScalars ℚ ℂ (𝔸 →L[ℂ] 𝔸)
    have := NormedSpace.exp_continuous (𝔸 := 𝔸 →L[ℂ] 𝔸)
    fun_prop
  simp only [zero_smul, add_zero] at h2
  rw [h2]
  refine Eq.trans ?_ (((ContinuousLinearMap.mul ℝ 𝔸).flip (exp (X t))).intervalIntegral_comp_comm
    (hc.intervalIntegrable _ _))
  refine integral_congr fun s _ => ?_
  have h3 : s • adOp (X t) = adOp (s • X t) := by
    refine ContinuousLinearMap.ext fun b => ?_
    simp [smul_sub]
  have h4 : exp ((1 - s) • X t) = exp (-(s • X t)) * exp (X t) := by
    rw [← exp_add_of_commute ((Commute.refl (X t)).smul_left s).neg_left, sub_smul, one_smul,
      sub_eq_neg_add]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  rw [h3, exp_adOp_apply, h4]
  simp only [mul_assoc]

end Adjoint

end PhysicsMath.Mathematics
