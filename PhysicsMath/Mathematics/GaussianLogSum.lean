module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.GaussianIntegrationByParts

/-!
# The mean logarithm of a sum of Gaussian exponentials

A finite set of states `σ` with weights `w σ > 0` and centred Gaussian variables
`X σ = ∑ j, c σ j g j`, made from independent standard Gaussian variables `g j`. This file studies
`E log ∑ w σ exp (X σ)`: it is finite, and its derivative with respect to a parameter of the
coefficients follows from integration by parts. The comparison of two families is in
`GaussianInterpolation.lean`. Pure probability theory; no physical assumption is used.

## Main definitions
- `expSum w c g`: `∑ w σ exp (∑ j, c σ j g j)`
- `expWeight w c g`: the normalized terms of this sum
- `gaussianCov c`: the covariances
- `gaussianLogSum w c`: `E log (expSum w c g)`

## Main results
- `integrable_log_expSum`: the logarithm is integrable
- `hasDerivAt_gaussianLogSum_mean`, `hasDerivAt_gaussianLogSum`: the derivative with respect to a
  parameter of the coefficients, before and after integration by parts
- `integral_exp_sum_mul_stdGaussianPi`: the exponential moments
- `gaussianLogSum_le_log`: `E log ≤ log E`
- `convexOn_gaussianLogSum_mul`: convexity in a common factor of the coefficients

## References
- F. Guerra, F. L. Toninelli, *The thermodynamic limit in mean field spin glass models*, Commun.
  Math. Phys. **230**, 71 (2002)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset

namespace PhysicsMath.Mathematics

variable {S J K L : Type*} [Fintype S] [Fintype J] [Fintype K] [Fintype L]

/-- The sum `∑ w σ exp (∑ j, c σ j g j)`. -/
noncomputable def expSum (w : S → ℝ) (c : S → J → ℝ) (g : J → ℝ) : ℝ :=
  ∑ σ, w σ * exp (∑ j, c σ j * g j)

/-- The normalized terms of `expSum`. -/
noncomputable def expWeight (w : S → ℝ) (c : S → J → ℝ) (g : J → ℝ) (σ : S) : ℝ :=
  w σ * exp (∑ j, c σ j * g j) / expSum w c g

/-- The covariances `E[X σ X τ]` of the variables `X σ = ∑ j, c σ j g j`. -/
def gaussianCov (c : S → J → ℝ) (σ τ : S) : ℝ := ∑ j, c σ j * c τ j

/-- `E log ∑ w σ exp (X σ)`. -/
noncomputable def gaussianLogSum (w : S → ℝ) (c : S → J → ℝ) : ℝ :=
  ∫ g, log (expSum w c g) ∂stdGaussianPi J

variable {w : S → ℝ} {c : S → J → ℝ}

@[fun_prop]
theorem measurable_expSum : Measurable (expSum w c) := by
  unfold expSum
  fun_prop

@[fun_prop]
theorem measurable_expWeight (σ : S) : Measurable (fun g => expWeight w c g σ) := by
  unfold expWeight
  fun_prop

/-- One coefficient is at most the sum of the absolute values of all of them. -/
theorem abs_apply_le_sum_abs (c : S → J → ℝ) (σ : S) (j : J) : |c σ j| ≤ ∑ σ, ∑ j, |c σ j| :=
  (single_le_sum (f := fun j => |c σ j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun σ => ∑ j, |c σ j|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ σ))

/-! ### Exponential moments -/

omit [Fintype S] in
theorem integrable_exp_sum_mul_stdGaussianPi (a : J → ℝ) :
    Integrable (fun g : J → ℝ => exp (∑ j, a j * g j)) (stdGaussianPi J) := by
  simp only [exp_sum]
  exact Integrable.fintype_prod (f := fun j x => exp (a j * x))
    fun j => integrable_exp_mul_gaussianReal (a j)

omit [Fintype S] in
/-- `E exp (∑ a j g j) = exp (∑ a j² / 2)`. -/
theorem integral_exp_sum_mul_stdGaussianPi (a : J → ℝ) :
    ∫ g, exp (∑ j, a j * g j) ∂stdGaussianPi J = exp ((∑ j, a j ^ 2) / 2) := by
  simp only [exp_sum]
  rw [integral_fintype_prod_eq_prod (fun j x => exp (a j * x)), sum_div, exp_sum]
  refine prod_congr rfl fun j _ => ?_
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (a j)
  simp only [mgf, id_eq, NNReal.coe_one, one_mul, zero_mul, zero_add] at h
  exact h

section Nonempty

variable [Nonempty S] (hw : ∀ σ, 0 < w σ)
include hw

theorem expSum_pos (g : J → ℝ) : 0 < expSum w c g :=
  sum_pos (fun σ _ => mul_pos (hw σ) (exp_pos _)) univ_nonempty

theorem expWeight_pos (g : J → ℝ) (σ : S) : 0 < expWeight w c g σ :=
  div_pos (mul_pos (hw σ) (exp_pos _)) (expSum_pos hw g)

theorem sum_expWeight (g : J → ℝ) : ∑ σ, expWeight w c g σ = 1 := by
  unfold expWeight
  rw [← sum_div]
  exact div_self (expSum_pos hw g).ne'

/-- An average with the weights `expWeight` is bounded by a bound for the values. -/
theorem abs_sum_expWeight_mul_le {f : S → ℝ} {B : ℝ} (hf : ∀ σ, |f σ| ≤ B) (g : J → ℝ) :
    |∑ σ, expWeight w c g σ * f σ| ≤ B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ, |expWeight w c g σ * f σ|
      ≤ ∑ σ, expWeight w c g σ * B := sum_le_sum fun σ _ => by
        rw [abs_mul, abs_of_pos (expWeight_pos hw g σ)]
        exact mul_le_mul_of_nonneg_left (hf σ) (expWeight_pos hw g σ).le
    _ = B := by rw [← sum_mul, sum_expWeight hw, one_mul]

theorem hasExponentialGrowth_expWeight (σ : S) :
    HasExponentialGrowth (fun g => expWeight w c g σ) := by
  refine .of_le_add_mul_sum zero_le_one le_rfl fun g => ?_
  rw [zero_mul, add_zero, abs_of_pos (expWeight_pos hw g σ)]
  exact (single_le_sum (f := expWeight w c g) (fun τ _ => (expWeight_pos hw g τ).le)
    (mem_univ σ)).trans_eq (sum_expWeight hw g)

theorem integrable_expWeight (σ : S) :
    Integrable (fun g => expWeight w c g σ) (stdGaussianPi J) :=
  (hasExponentialGrowth_expWeight hw σ).integrable (measurable_expWeight σ).aestronglyMeasurable

/-- `|log ∑ w σ exp (X σ)|` grows at most linearly in the variables. -/
theorem abs_log_expSum_le {M : ℝ} (hM : ∀ σ j, |c σ j| ≤ M) (g : J → ℝ) :
    |log (expSum w c g)| ≤ |log (∑ σ, w σ)| + M * ∑ j, |g j| := by
  have hW : 0 < ∑ σ, w σ := sum_pos (fun σ _ => hw σ) univ_nonempty
  have hb : ∀ σ, |∑ j, c σ j * g j| ≤ M * ∑ j, |g j| := fun σ => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hM σ j) (abs_nonneg _)
  have hup : expSum w c g ≤ (∑ σ, w σ) * exp (M * ∑ j, |g j|) := by
    rw [sum_mul]
    exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (le_of_abs_le (hb σ))) (hw σ).le
  have hlo : (∑ σ, w σ) * exp (-(M * ∑ j, |g j|)) ≤ expSum w c g := by
    rw [sum_mul]
    exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (neg_le_of_abs_le (hb σ))) (hw σ).le
  have h1 := log_le_log (expSum_pos hw g) hup
  have h2 := log_le_log (mul_pos hW (exp_pos _)) hlo
  rw [log_mul hW.ne' (exp_ne_zero _), log_exp] at h1 h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (log (∑ σ, w σ))]
  · linarith [le_abs_self (log (∑ σ, w σ))]

/-- The logarithm of the sum is integrable, so that `gaussianLogSum` is its mean. -/
theorem integrable_log_expSum :
    Integrable (fun g => log (expSum w c g)) (stdGaussianPi J) := by
  have h0 : 0 ≤ ∑ σ, ∑ j, |c σ j| :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  refine (HasExponentialGrowth.of_le_add_mul_sum (abs_nonneg _) h0
    (abs_log_expSum_le hw (abs_apply_le_sum_abs c))).integrable ?_
  exact measurable_expSum.log.aestronglyMeasurable

/-- The derivative of a weight with respect to one of the Gaussian variables. -/
theorem hasDerivAt_expWeight_update [DecidableEq J] (g : J → ℝ) (j : J) (σ : S) :
    HasDerivAt (fun x => expWeight w c (Function.update g j x) σ)
      (expWeight w c g σ * (c σ j - ∑ τ, expWeight w c g τ * c τ j)) (g j) := by
  have hX : ∀ τ, HasDerivAt (fun x => ∑ i, c τ i * Function.update g j x i) (c τ j) (g j) := by
    intro τ
    have h := HasDerivAt.fun_sum (u := univ) fun i (_ : i ∈ univ) =>
      (hasDerivAt_pi.1 (hasDerivAt_update g j (g j)) i).const_mul (c τ i)
    refine h.congr_deriv ?_
    rw [sum_eq_single j (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same, mul_one]
  have hterm : ∀ τ, HasDerivAt (fun x => w τ * exp (∑ i, c τ i * Function.update g j x i))
      (w τ * exp (∑ i, c τ i * g i) * c τ j) (g j) := fun τ => by
    have h := ((hX τ).exp).const_mul (w τ)
    simp only [Function.update_eq_self] at h
    exact h.congr_deriv (by ring)
  have hZ : HasDerivAt (fun x => expSum w c (Function.update g j x))
      (∑ τ, w τ * exp (∑ i, c τ i * g i) * c τ j) (g j) :=
    HasDerivAt.fun_sum fun τ _ => hterm τ
  have h := (hterm σ).div hZ (expSum_pos hw _).ne'
  simp only [Function.update_eq_self] at h
  refine h.congr_deriv ?_
  have hm : ∑ τ, expWeight w c g τ * c τ j
      = (∑ τ, w τ * exp (∑ i, c τ i * g i) * c τ j) / expSum w c g := by
    rw [sum_div]
    exact sum_congr rfl fun τ _ => by rw [expWeight]; ring
  rw [hm, expWeight]
  have := (expSum_pos (c := c) hw g).ne'
  field_simp

/-- Integration by parts for the weights: `E[g j P σ] = E[P σ (c σ j - ∑ P τ c τ j)]`. -/
theorem integral_eval_mul_expWeight (j : J) (σ : S) :
    ∫ g, g j * expWeight w c g σ ∂stdGaussianPi J
      = ∫ g, expWeight w c g σ * (c σ j - ∑ τ, expWeight w c g τ * c τ j)
          ∂stdGaussianPi J := by
  classical
  refine integral_eval_mul_stdGaussianPi j (measurable_expWeight σ) (by fun_prop)
    (hasExponentialGrowth_expWeight hw σ) ?_ fun g => hasDerivAt_expWeight_update hw g j σ
  refine (hasExponentialGrowth_expWeight hw σ).mul ((HasExponentialGrowth.const (c σ j)).add ?_)
  have h : HasExponentialGrowth (fun g => ∑ τ, expWeight w c g τ * c τ j) :=
    .sum _ fun τ _ => (hasExponentialGrowth_expWeight hw τ).mul (.const _)
  exact .of_abs_le (fun g => (abs_neg _).le) h

/-- The derivative of `E log ∑ w σ exp (X σ)` with respect to a parameter of the coefficients,
when they have a bounded derivative, is the mean of `∑ P σ X' σ`. -/
theorem hasDerivAt_gaussianLogSum_mean {c c' : ℝ → S → J → ℝ} {M : ℝ}
    (hc : ∀ θ σ j, HasDerivAt (fun θ => c θ σ j) (c' θ σ j) θ)
    (hM : ∀ θ σ j, |c' θ σ j| ≤ M) (θ : ℝ) :
    HasDerivAt (fun θ => gaussianLogSum w (c θ))
      (∫ g, ∑ σ, expWeight w (c θ) g σ * (∑ j, c' θ σ j * g j) ∂stdGaussianPi J) θ := by
  set F' : ℝ → (J → ℝ) → ℝ := fun θ g =>
    ∑ σ, expWeight w (c θ) g σ * ∑ j, c' θ σ j * g j with hF'
  have hdiff : ∀ g θ, HasDerivAt (fun θ => log (expSum w (c θ) g)) (F' θ g) θ := by
    intro g θ
    have h : HasDerivAt (fun θ => expSum w (c θ) g)
        (∑ σ, w σ * (exp (∑ j, c θ σ j * g j) * ∑ j, c' θ σ j * g j)) θ :=
      HasDerivAt.fun_sum fun σ _ =>
        ((HasDerivAt.fun_sum fun j _ => (hc θ σ j).mul_const (g j)).exp).const_mul (w σ)
    refine (h.log (expSum_pos hw g).ne').congr_deriv ?_
    rw [hF', sum_div]
    exact sum_congr rfl fun σ _ => by rw [expWeight]; ring
  have hbound : ∀ g θ, ‖F' θ g‖ ≤ |M| * ∑ j, |g j| := by
    intro g θ
    refine abs_sum_expWeight_mul_le hw (fun σ => ?_) g
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hM θ σ j).trans (le_abs_self M)) (abs_nonneg _)
  have hbi : Integrable (fun g : J → ℝ => |M| * ∑ j, |g j|) (stdGaussianPi J) := by
    refine (HasExponentialGrowth.of_le_add_mul_sum le_rfl (abs_nonneg M) fun g => ?_).integrable
      (Continuous.aestronglyMeasurable (by fun_prop))
    rw [zero_add, abs_of_nonneg
      (mul_nonneg (abs_nonneg M) (sum_nonneg fun _ _ => abs_nonneg _))]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussianPi J)
    (F := fun θ g => log (expSum w (c θ) g)) (F' := F') (x₀ := θ) (s := Set.univ)
    (bound := fun g => |M| * ∑ j, |g j|) Filter.univ_mem
    (.of_forall fun _ => measurable_expSum.log.aestronglyMeasurable)
    (integrable_log_expSum hw) (Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun g θ _ => hbound g θ) hbi
    (.of_forall fun g θ _ => hdiff g θ)).2

/-- **The derivative of `E log ∑ w σ exp (X σ)`** when the coefficients depend on a parameter
with a bounded derivative: `E[∑ P σ K σ σ - ∑ P σ P τ K σ τ]` with `K σ τ = E[X' σ X τ]`. -/
theorem hasDerivAt_gaussianLogSum {c c' : ℝ → S → J → ℝ} {M : ℝ}
    (hc : ∀ θ σ j, HasDerivAt (fun θ => c θ σ j) (c' θ σ j) θ)
    (hM : ∀ θ σ j, |c' θ σ j| ≤ M) (θ : ℝ) :
    HasDerivAt (fun θ => gaussianLogSum w (c θ))
      (∫ g, (∑ σ, expWeight w (c θ) g σ * (∑ j, c' θ σ j * c θ σ j)
          - ∑ σ, ∑ τ, expWeight w (c θ) g σ * expWeight w (c θ) g τ
              * (∑ j, c' θ σ j * c θ τ j)) ∂stdGaussianPi J) θ := by
  refine (hasDerivAt_gaussianLogSum_mean hw hc hM θ).congr_deriv ?_
  have hgP : ∀ σ j, Integrable (fun g => c' θ σ j * (g j * expWeight w (c θ) g σ))
      (stdGaussianPi J) := fun σ j =>
    (((HasExponentialGrowth.eval j).mul (hasExponentialGrowth_expWeight hw σ)).integrable
      ((measurable_pi_apply j).mul (measurable_expWeight σ)).aestronglyMeasurable).const_mul _
  have hP : ∀ σ j, Integrable (fun g => c' θ σ j * (expWeight w (c θ) g σ *
      (c θ σ j - ∑ τ, expWeight w (c θ) g τ * c θ τ j))) (stdGaussianPi J) := by
    intro σ j
    have h : HasExponentialGrowth (fun g => ∑ τ, expWeight w (c θ) g τ * c θ τ j) :=
      .sum _ fun τ _ => (hasExponentialGrowth_expWeight hw τ).mul (.const _)
    have h' : HasExponentialGrowth (fun g => c θ σ j - ∑ τ, expWeight w (c θ) g τ * c θ τ j) :=
      (HasExponentialGrowth.const (c θ σ j)).add (.of_abs_le (fun g => (abs_neg _).le) h)
    exact (((hasExponentialGrowth_expWeight hw σ).mul h').integrable
      (Measurable.aestronglyMeasurable (by fun_prop))).const_mul _
  calc ∫ g, ∑ σ, expWeight w (c θ) g σ * (∑ j, c' θ σ j * g j) ∂stdGaussianPi J
      = ∫ g, ∑ σ, ∑ j, c' θ σ j * (g j * expWeight w (c θ) g σ) ∂stdGaussianPi J := by
        refine integral_congr_ae (.of_forall fun g => sum_congr rfl fun σ _ => ?_)
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ σ, ∑ j, ∫ g, c' θ σ j * (expWeight w (c θ) g σ *
          (c θ σ j - ∑ τ, expWeight w (c θ) g τ * c θ τ j)) ∂stdGaussianPi J := by
        rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun j _ => hgP σ j]
        refine sum_congr rfl fun σ _ => ?_
        rw [integral_finsetSum _ fun j _ => hgP σ j]
        refine sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_const_mul, integral_eval_mul_expWeight hw]
    _ = ∫ g, ∑ σ, ∑ j, c' θ σ j * (expWeight w (c θ) g σ *
          (c θ σ j - ∑ τ, expWeight w (c θ) g τ * c θ τ j)) ∂stdGaussianPi J := by
        rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun j _ => hP σ j]
        exact sum_congr rfl fun σ _ => (integral_finsetSum _ fun j _ => hP σ j).symm
    _ = _ := by
        refine integral_congr_ae (.of_forall fun g => ?_)
        dsimp only
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun σ _ => ?_
        have : ∑ τ, expWeight w (c θ) g σ * expWeight w (c θ) g τ * ∑ j, c' θ σ j * c θ τ j
            = ∑ j, c' θ σ j * (expWeight w (c θ) g σ
                * ∑ τ, expWeight w (c θ) g τ * c θ τ j) := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun τ _ => by ring
        rw [this, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring

/-- `E log ≤ log E`: `E log ∑ w σ exp (X σ) ≤ log ∑ w σ exp (C σ σ / 2)`. -/
theorem gaussianLogSum_le_log :
    gaussianLogSum w c ≤ log (∑ σ, w σ * exp (gaussianCov c σ σ / 2)) := by
  have hexp : ∀ σ, ∫ g, exp (∑ j, c σ j * g j) ∂stdGaussianPi J
      = exp (gaussianCov c σ σ / 2) := fun σ => by
    rw [integral_exp_sum_mul_stdGaussianPi]
    simp only [gaussianCov, sq]
  have hint : ∀ σ, Integrable (fun g : J → ℝ => w σ * exp (∑ j, c σ j * g j))
      (stdGaussianPi J) := fun σ => (integrable_exp_sum_mul_stdGaussianPi (c σ)).const_mul _
  set m := ∑ σ, w σ * exp (gaussianCov c σ σ / 2) with hm
  have hm0 : 0 < m := sum_pos (fun σ _ => mul_pos (hw σ) (exp_pos _)) univ_nonempty
  have hZint : Integrable (expSum w c) (stdGaussianPi J) :=
    integrable_finsetSum _ fun σ _ => hint σ
  have hZ : ∫ g, expSum w c g ∂stdGaussianPi J = m := by
    unfold expSum
    rw [integral_finsetSum _ fun σ _ => hint σ]
    exact sum_congr rfl fun σ _ => by rw [integral_const_mul, hexp]
  have hle : ∀ g, log (expSum w c g) ≤ (expSum w c g / m - 1) + log m := by
    intro g
    have h := log_le_sub_one_of_pos (div_pos (expSum_pos (c := c) hw g) hm0)
    rw [log_div (expSum_pos hw g).ne' hm0.ne'] at h
    linarith
  have h1 : Integrable (fun g => expSum w c g / m - 1) (stdGaussianPi J) :=
    (hZint.div_const m).sub (integrable_const 1)
  refine (integral_mono (g := fun g => (expSum w c g / m - 1) + log m)
    (integrable_log_expSum hw) (h1.add (integrable_const _)) hle).trans_eq ?_
  rw [integral_add h1 (integrable_const _), integral_sub (hZint.div_const m) (integrable_const 1),
    integral_div, hZ, div_self hm0.ne']
  simp

/-- `log ∑ w σ exp (β x σ)` is convex in `β`. -/
theorem convexOn_log_expSum_mul (g : J → ℝ) :
    ConvexOn ℝ Set.univ (fun β => log (expSum w (fun σ j => β * c σ j) g)) := by
  set x : S → ℝ := fun σ => ∑ j, c σ j * g j with hx
  set Z : ℝ → ℝ := fun β => ∑ σ, w σ * exp (β * x σ) with hZ
  have hZe : (fun β => log (expSum w (fun σ j => β * c σ j) g)) = fun β => log (Z β) := by
    funext β
    simp only [hZ, hx, expSum, mul_sum, mul_assoc]
  have hZ0 : ∀ β, 0 < Z β := fun β =>
    sum_pos (fun σ _ => mul_pos (hw σ) (exp_pos _)) univ_nonempty
  rw [hZe]
  refine ⟨convex_univ, fun β _ γ _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set m := a * log (Z β) + b * log (Z γ) with hm
  have key : Z (a * β + b * γ) / exp m ≤ 1 := by
    have h1 : ∀ σ, w σ * exp ((a * β + b * γ) * x σ) / exp m
        ≤ a * (w σ * exp (β * x σ) / Z β) + b * (w σ * exp (γ * x σ) / Z γ) := by
      intro σ
      have hp : ∀ δ, 0 < w σ * exp (δ * x σ) / Z δ := fun δ =>
        div_pos (mul_pos (hw σ) (exp_pos _)) (hZ0 δ)
      refine le_of_eq_of_le ?_ (geom_mean_le_arith_mean2_weighted ha hb (hp β).le (hp γ).le hab)
      rw [rpow_def_of_pos (hp β), rpow_def_of_pos (hp γ), ← exp_add]
      conv_lhs => rw [← exp_log (hw σ)]
      rw [← exp_add, ← exp_sub]
      congr 1
      rw [log_div (mul_pos (hw σ) (exp_pos _)).ne' (hZ0 β).ne',
        log_div (mul_pos (hw σ) (exp_pos _)).ne' (hZ0 γ).ne',
        log_mul (hw σ).ne' (exp_ne_zero _), log_mul (hw σ).ne' (exp_ne_zero _), log_exp, log_exp,
        hm]
      linear_combination (-log (w σ)) * hab
    have hs : ∀ δ, ∑ σ, w σ * exp (δ * x σ) / Z δ = 1 := fun δ => by
      rw [← sum_div]
      exact div_self (hZ0 δ).ne'
    have hsum : Z (a * β + b * γ) / exp m
        = ∑ σ, w σ * exp ((a * β + b * γ) * x σ) / exp m := by
      rw [← sum_div]
    rw [hsum]
    refine (sum_le_sum fun σ _ => h1 σ).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs, hs, mul_one, mul_one, hab]
  rw [div_le_one (exp_pos _)] at key
  exact (log_le_log (hZ0 _) key).trans_eq (log_exp m)

/-- `E log ∑ w σ exp (β X σ)` is convex in `β`. -/
theorem convexOn_gaussianLogSum_mul :
    ConvexOn ℝ Set.univ (fun β => gaussianLogSum w (fun σ j => β * c σ j)) := by
  refine ⟨convex_univ, fun β _ γ _ a b ha hb hab => ?_⟩
  simp only [gaussianLogSum, smul_eq_mul]
  have hi : ∀ β, Integrable (fun g => log (expSum w (fun σ j => β * c σ j) g))
      (stdGaussianPi J) := fun β => integrable_log_expSum hw
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi β).const_mul a) ((hi γ).const_mul b)]
  exact integral_mono (hi _) (((hi β).const_mul a).add ((hi γ).const_mul b)) fun g =>
    (convexOn_log_expSum_mul hw g).2 (Set.mem_univ β) (Set.mem_univ γ) ha hb hab

end Nonempty

end PhysicsMath.Mathematics
