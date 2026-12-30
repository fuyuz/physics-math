module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.GaussianIntegrationByParts

/-!
# Gaussian interpolation for the logarithm of a sum of exponentials

A finite set of states `σ` with weights `w σ > 0` and centred Gaussian variables
`X σ = ∑ j, c σ j g j`, made from independent standard Gaussian variables `g j`. The quantity
`E log ∑ w σ exp (X σ)` depends on the coefficients only through the covariances
`C σ τ = E[X σ X τ]`, and interpolation between two families of variables compares its values
through the difference of the covariances (Slepian, Kahane, Guerra and Toninelli). Pure
probability theory; no physical assumption is used.

## Main definitions
- `expSum w c g`: `∑ w σ exp (∑ j, c σ j g j)`
- `expWeight w c g`: the normalized terms of this sum
- `gaussianCov c`: the covariances
- `gaussianLogSum w c`: `E log (expSum w c g)`

## Main results
- `hasDerivAt_gaussianLogSum`: the derivative with respect to a parameter of the coefficients
- `hasDerivAt_gaussianLogSum_interp`: `φ' = sin θ cos θ E[∑ P σ (C - D) σσ - ∑ P σ P τ (C - D) στ]`
- `gaussianLogSum_sub_le`, `le_gaussianLogSum_sub`: the comparison of two families
- `gaussianLogSum_congr`: only the covariances matter
- `gaussianLogSum_le_log`: `E log ≤ log E`
- `convexOn_gaussianLogSum_mul`: convexity in a common factor of the coefficients

## References
- J.-P. Kahane, *Une inégalité du type de Slepian et Gordon sur les processus gaussiens*, Israel
  J. Math. **55**, 109 (1986)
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

theorem hasExpGrowth_expWeight (σ : S) : HasExpGrowth (fun g => expWeight w c g σ) := by
  refine .of_le_add_mul_sum zero_le_one le_rfl fun g => ?_
  rw [zero_mul, add_zero, abs_of_pos (expWeight_pos hw g σ)]
  exact (single_le_sum (f := expWeight w c g) (fun τ _ => (expWeight_pos hw g τ).le)
    (mem_univ σ)).trans_eq (sum_expWeight hw g)

theorem integrable_expWeight (σ : S) :
    Integrable (fun g => expWeight w c g σ) (stdGaussianPi J) :=
  (hasExpGrowth_expWeight hw σ).integrable (measurable_expWeight σ).aestronglyMeasurable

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
  have hM : ∀ σ j, |c σ j| ≤ ∑ σ, ∑ j, |c σ j| := fun σ j =>
    (single_le_sum (f := fun j => |c σ j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun σ => ∑ j, |c σ j|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ σ))
  have h0 : 0 ≤ ∑ σ, ∑ j, |c σ j| :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  refine (HasExpGrowth.of_le_add_mul_sum (abs_nonneg _) h0
    (abs_log_expSum_le hw hM)).integrable ?_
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
    (hasExpGrowth_expWeight hw σ) ?_ fun g => hasDerivAt_expWeight_update hw g j σ
  refine (hasExpGrowth_expWeight hw σ).mul ((HasExpGrowth.const (c σ j)).add ?_)
  have h : HasExpGrowth (fun g => ∑ τ, expWeight w c g τ * c τ j) :=
    .sum _ fun τ _ => (hasExpGrowth_expWeight hw τ).mul (.const _)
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
    refine (HasExpGrowth.of_le_add_mul_sum le_rfl (abs_nonneg M) fun g => ?_).integrable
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
    (((HasExpGrowth.eval j).mul (hasExpGrowth_expWeight hw σ)).integrable
      ((measurable_pi_apply j).mul (measurable_expWeight σ)).aestronglyMeasurable).const_mul _
  have hP : ∀ σ j, Integrable (fun g => c' θ σ j * (expWeight w (c θ) g σ *
      (c θ σ j - ∑ τ, expWeight w (c θ) g τ * c θ τ j))) (stdGaussianPi J) := by
    intro σ j
    have h : HasExpGrowth (fun g => ∑ τ, expWeight w (c θ) g τ * c θ τ j) :=
      .sum _ fun τ _ => (hasExpGrowth_expWeight hw τ).mul (.const _)
    have h' : HasExpGrowth (fun g => c θ σ j - ∑ τ, expWeight w (c θ) g τ * c θ τ j) :=
      (HasExpGrowth.const (c θ σ j)).add (.of_abs_le (fun g => (abs_neg _).le) h)
    exact (((hasExpGrowth_expWeight hw σ).mul h').integrable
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
      = exp (gaussianCov c σ σ / 2) := by
    intro σ
    simp only [exp_sum]
    rw [integral_fintype_prod_eq_prod (fun j x => exp (c σ j * x)), gaussianCov, sum_div,
      exp_sum]
    refine prod_congr rfl fun j _ => ?_
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (c σ j)
    simp only [mgf, id_eq, NNReal.coe_one, one_mul, zero_mul, zero_add] at h
    rw [h, sq]
  have hint : ∀ σ, Integrable (fun g : J → ℝ => w σ * exp (∑ j, c σ j * g j))
      (stdGaussianPi J) := by
    intro σ
    refine Integrable.const_mul ?_ _
    simp only [exp_sum]
    exact Integrable.fintype_prod (f := fun j x => exp (c σ j * x))
      fun j => integrable_exp_mul_gaussianReal (c σ j)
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

/-! ### Columns of coefficients -/

/-- A function of the first block of variables has the same mean on the larger space. -/
theorem integral_comp_inl_stdGaussianPi (F : (K → ℝ) → ℝ) :
    ∫ g, F (fun k => g (.inl k)) ∂stdGaussianPi (K ⊕ L) = ∫ g, F g ∂stdGaussianPi K := by
  have h := measurePreserving_sumPiEquivProdPi (X := fun _ : K ⊕ L => ℝ)
    (fun _ => gaussianReal 0 1)
  have := h.integral_comp (MeasurableEquiv.measurableEmbedding _)
    (fun p : (K → ℝ) × (L → ℝ) => F p.1)
  rw [integral_fun_fst] at this
  simp only [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply, probReal_univ,
    one_smul] at this
  exact this

/-- A function of the second block of variables has the same mean on the larger space. -/
theorem integral_comp_inr_stdGaussianPi (F : (L → ℝ) → ℝ) :
    ∫ g, F (fun l => g (.inr l)) ∂stdGaussianPi (K ⊕ L) = ∫ g, F g ∂stdGaussianPi L := by
  have h := measurePreserving_sumPiEquivProdPi (X := fun _ : K ⊕ L => ℝ)
    (fun _ => gaussianReal 0 1)
  have := h.integral_comp (MeasurableEquiv.measurableEmbedding _)
    (fun p : (K → ℝ) × (L → ℝ) => F p.2)
  rw [integral_fun_snd] at this
  simp only [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply, probReal_univ,
    one_smul] at this
  exact this

theorem gaussianLogSum_sumElim_zero_right (w : S → ℝ) (a : S → K → ℝ) :
    gaussianLogSum w (fun σ => Sum.elim (a σ) (0 : L → ℝ)) = gaussianLogSum w a := by
  unfold gaussianLogSum
  rw [← integral_comp_inl_stdGaussianPi (L := L) (fun g => log (expSum w a g))]
  simp [expSum, Fintype.sum_sum_type]

theorem gaussianLogSum_sumElim_zero_left (w : S → ℝ) (b : S → L → ℝ) :
    gaussianLogSum w (fun σ => Sum.elim (0 : K → ℝ) (b σ)) = gaussianLogSum w b := by
  unfold gaussianLogSum
  rw [← integral_comp_inr_stdGaussianPi (K := K) (fun g => log (expSum w b g))]
  simp [expSum, Fintype.sum_sum_type]

/-- A Gaussian variable that multiplies all terms of the sum by the same factor does not change
the mean of the logarithm. -/
theorem gaussianLogSum_sumElim_const [Nonempty S] (hw : ∀ σ, 0 < w σ) (a : S → K → ℝ)
    (r : ℝ) :
    gaussianLogSum w (fun σ => Sum.elim (a σ) (fun _ : Unit => r)) = gaussianLogSum w a := by
  have hlog : ∀ g : K ⊕ Unit → ℝ,
      log (expSum w (fun σ => Sum.elim (a σ) (fun _ => r)) g)
        = r * g (.inr ()) + log (expSum w a (fun k => g (.inl k))) := by
    intro g
    have : expSum w (fun σ => Sum.elim (a σ) (fun _ => r)) g
        = exp (r * g (.inr ())) * expSum w a (fun k => g (.inl k)) := by
      rw [expSum, expSum, mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, univ_unique,
        PUnit.default_eq_unit, sum_singleton, exp_add]
      ring
    rw [this, log_mul (exp_ne_zero _) (expSum_pos hw _).ne', log_exp]
  have h1 : Integrable (fun g : K ⊕ Unit → ℝ => r * g (.inr ())) (stdGaussianPi (K ⊕ Unit)) :=
    ((HasExpGrowth.eval _).integrable (measurable_pi_apply _).aestronglyMeasurable).const_mul r
  have h2 : Integrable (fun g : K ⊕ Unit → ℝ => log (expSum w a (fun k => g (.inl k))))
      (stdGaussianPi (K ⊕ Unit)) := by
    refine ((integrable_log_expSum (c := fun σ => Sum.elim (a σ) (fun _ => r)) hw).sub h1).congr
      (.of_forall fun g => ?_)
    simp [Pi.sub_apply, hlog]
  have h0 : ∫ g : K ⊕ Unit → ℝ, g (.inr ()) ∂stdGaussianPi (K ⊕ Unit) = 0 := by
    rw [integral_comp_inr_stdGaussianPi (K := K) (fun g : Unit → ℝ => g ()),
      integral_comp_eval (μ := fun _ : Unit => gaussianReal 0 1) (i := ()) (f := fun x => x)
        aestronglyMeasurable_id, integral_id_gaussianReal]
  unfold gaussianLogSum
  simp only [hlog]
  rw [integral_add h1 h2, integral_const_mul, h0, mul_zero, zero_add,
    integral_comp_inl_stdGaussianPi (L := Unit) (fun g => log (expSum w a g))]

/-! ### Interpolation between two families -/

/-- The coefficients of `sin θ X + cos θ Y`, with independent variables in `X` and `Y`. -/
noncomputable def interpCoeff (a : S → K → ℝ) (b : S → L → ℝ) (θ : ℝ) (σ : S) : K ⊕ L → ℝ :=
  Sum.elim (fun k => sin θ * a σ k) (fun l => cos θ * b σ l)

/-- **Interpolation**: with `φ θ = E log ∑ w σ exp (sin θ X σ + cos θ Y σ)` and the covariances
`C`, `D` of `X` and `Y`,
`φ' θ = sin θ cos θ E[∑ P σ (C - D) σσ - ∑ P σ P τ (C - D) στ]`. -/
theorem hasDerivAt_gaussianLogSum_interp [Nonempty S] (hw : ∀ σ, 0 < w σ) (a : S → K → ℝ)
    (b : S → L → ℝ) (θ : ℝ) :
    HasDerivAt (fun θ => gaussianLogSum w (interpCoeff a b θ))
      (sin θ * cos θ *
        ∫ g, (∑ σ, expWeight w (interpCoeff a b θ) g σ * (gaussianCov a σ σ - gaussianCov b σ σ)
          - ∑ σ, ∑ τ, expWeight w (interpCoeff a b θ) g σ * expWeight w (interpCoeff a b θ) g τ
              * (gaussianCov a σ τ - gaussianCov b σ τ)) ∂stdGaussianPi (K ⊕ L)) θ := by
  set M := (∑ σ, ∑ k, |a σ k|) + ∑ σ, ∑ l, |b σ l| with hM
  have ha : ∀ σ k, |a σ k| ≤ M := fun σ k =>
    ((single_le_sum (f := fun k => |a σ k|) (fun _ _ => abs_nonneg _) (mem_univ k)).trans
      (single_le_sum (f := fun σ => ∑ k, |a σ k|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ σ))).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _))
  have hb : ∀ σ l, |b σ l| ≤ M := fun σ l =>
    ((single_le_sum (f := fun l => |b σ l|) (fun _ _ => abs_nonneg _) (mem_univ l)).trans
      (single_le_sum (f := fun σ => ∑ l, |b σ l|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ σ))).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _))
  have h := hasDerivAt_gaussianLogSum (w := w) hw (c := interpCoeff a b)
    (c' := fun θ σ => Sum.elim (fun k => cos θ * a σ k) (fun l => -sin θ * b σ l))
    (M := M) (fun θ σ j => ?_) (fun θ σ j => ?_) θ
  · refine h.congr_deriv ?_
    have hK : ∀ σ τ, ∑ j, Sum.elim (fun k => cos θ * a σ k) (fun l => -sin θ * b σ l) j
          * interpCoeff a b θ τ j
        = sin θ * cos θ * (gaussianCov a σ τ - gaussianCov b σ τ) := by
      intro σ τ
      simp only [Fintype.sum_sum_type, interpCoeff, Sum.elim_inl, Sum.elim_inr, gaussianCov]
      rw [mul_sub, mul_sum, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
      exact congrArg₂ (· + ·) (sum_congr rfl fun k _ => by ring)
        (sum_congr rfl fun l _ => by ring)
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [hK]
    rw [mul_sub, mul_sum, mul_sum]
    refine congrArg₂ (· - ·) (sum_congr rfl fun σ _ => by ring)
      (sum_congr rfl fun σ _ => ?_)
    rw [mul_sum]
    exact sum_congr rfl fun τ _ => by ring
  · rcases j with k | l
    · exact (hasDerivAt_sin θ).mul_const _
    · exact (hasDerivAt_cos θ).mul_const _
  · rcases j with k | l
    · simp only [Sum.elim_inl, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)).trans (ha σ k)
    · simp only [Sum.elim_inr, abs_mul, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)).trans (hb σ l)

/-- **Comparison of two families**: if the covariances differ by `d` on the diagonal and by at
least `e` everywhere, then `E log` differs by at most `(d - e) / 2`. -/
theorem gaussianLogSum_sub_le [Nonempty S] (hw : ∀ σ, 0 < w σ) {a : S → K → ℝ}
    {b : S → L → ℝ} {d e : ℝ} (hd : ∀ σ, gaussianCov a σ σ - gaussianCov b σ σ = d)
    (he : ∀ σ τ, e ≤ gaussianCov a σ τ - gaussianCov b σ τ) :
    gaussianLogSum w a - gaussianLogSum w b ≤ (d - e) / 2 := by
  set f : ℝ → ℝ := fun θ =>
    gaussianLogSum w (interpCoeff a b θ) - (d - e) / 2 * sin θ ^ 2 with hf
  have hder : ∀ θ, θ ∈ Set.Icc 0 (π / 2) → ∃ f', HasDerivAt f f' θ ∧ f' ≤ 0 := by
    intro θ hθ
    have h1 := hasDerivAt_gaussianLogSum_interp hw a b θ
    have h2 := ((hasDerivAt_sin θ).pow 2).const_mul ((d - e) / 2)
    refine ⟨_, h1.sub h2, ?_⟩
    have hsc : 0 ≤ sin θ * cos θ :=
      mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos]))
        (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)
    have hint : ∫ g, (∑ σ, expWeight w (interpCoeff a b θ) g σ
          * (gaussianCov a σ σ - gaussianCov b σ σ)
        - ∑ σ, ∑ τ, expWeight w (interpCoeff a b θ) g σ * expWeight w (interpCoeff a b θ) g τ
              * (gaussianCov a σ τ - gaussianCov b σ τ)) ∂stdGaussianPi (K ⊕ L) ≤ d - e := by
      have hle : ∀ g, (∑ σ, expWeight w (interpCoeff a b θ) g σ
            * (gaussianCov a σ σ - gaussianCov b σ σ)
          - ∑ σ, ∑ τ, expWeight w (interpCoeff a b θ) g σ * expWeight w (interpCoeff a b θ) g τ
                * (gaussianCov a σ τ - gaussianCov b σ τ)) ≤ d - e := by
        intro g
        set P := expWeight w (interpCoeff a b θ) g with hP
        have h1 : ∑ σ, P σ * (gaussianCov a σ σ - gaussianCov b σ σ) = d := by
          simp only [hd]
          rw [← sum_mul, hP, sum_expWeight hw, one_mul]
        have h2 : e ≤ ∑ σ, ∑ τ, P σ * P τ * (gaussianCov a σ τ - gaussianCov b σ τ) := by
          have : ∑ σ, ∑ τ, P σ * P τ * e = e := by
            simp only [← sum_mul, ← mul_sum, hP, sum_expWeight hw, one_mul]
          refine this.symm.le.trans (sum_le_sum fun σ _ => sum_le_sum fun τ _ => ?_)
          exact mul_le_mul_of_nonneg_left (he σ τ)
            (mul_nonneg (expWeight_pos hw g σ).le (expWeight_pos hw g τ).le)
        rw [h1]
        linarith
      by_cases hi : Integrable (fun g => (∑ σ, expWeight w (interpCoeff a b θ) g σ
            * (gaussianCov a σ σ - gaussianCov b σ σ)
          - ∑ σ, ∑ τ, expWeight w (interpCoeff a b θ) g σ * expWeight w (interpCoeff a b θ) g τ
                * (gaussianCov a σ τ - gaussianCov b σ τ))) (stdGaussianPi (K ⊕ L))
      · exact (integral_mono hi (integrable_const _) hle).trans_eq (by simp)
      · rw [integral_undef hi]
        have S0 : Nonempty S := inferInstance
        obtain ⟨σ⟩ := S0
        have := he σ σ
        rw [hd] at this
        linarith
    have := mul_le_mul_of_nonneg_left hint hsc
    push_cast
    rw [pow_one]
    nlinarith [this]
  have hanti : AntitoneOn f (Set.Icc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun θ hθ => ?_) (fun θ hθ => ?_)
      (fun θ hθ => ?_)
    · obtain ⟨f', h, _⟩ := hder θ hθ
      exact h.continuousAt.continuousWithinAt
    · obtain ⟨f', h, _⟩ := hder θ (interior_subset hθ)
      exact h.differentiableAt.differentiableWithinAt
    · obtain ⟨f', h, h0⟩ := hder θ (interior_subset hθ)
      rwa [h.deriv]
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have h := hanti (Set.left_mem_Icc.2 hpi) (Set.right_mem_Icc.2 hpi) hpi
  have h0 : interpCoeff a b 0 = fun σ => Sum.elim (0 : K → ℝ) (b σ) := by
    funext σ j
    rcases j with k | l <;> simp [interpCoeff]
  have h1 : interpCoeff a b (π / 2) = fun σ => Sum.elim (a σ) (0 : L → ℝ) := by
    funext σ j
    rcases j with k | l <;> simp [interpCoeff]
  simp only [hf, h0, h1, gaussianLogSum_sumElim_zero_left, gaussianLogSum_sumElim_zero_right,
    sin_zero, sin_pi_div_two] at h
  linarith

/-- If the covariances differ by `d` on the diagonal and by at most `e` everywhere, then `E log`
differs by at least `(d - e) / 2`. -/
theorem le_gaussianLogSum_sub [Nonempty S] (hw : ∀ σ, 0 < w σ) {a : S → K → ℝ}
    {b : S → L → ℝ} {d e : ℝ} (hd : ∀ σ, gaussianCov a σ σ - gaussianCov b σ σ = d)
    (he : ∀ σ τ, gaussianCov a σ τ - gaussianCov b σ τ ≤ e) :
    (d - e) / 2 ≤ gaussianLogSum w a - gaussianLogSum w b := by
  have h := gaussianLogSum_sub_le (w := w) hw (a := b) (b := a) (d := -d) (e := -e)
    (fun σ => by rw [← hd σ, neg_sub]) (fun σ τ => by linarith [he σ τ])
  linarith

/-- **Only the covariances matter**: two families with the same covariances give the same value.
-/
theorem gaussianLogSum_congr [Nonempty S] (hw : ∀ σ, 0 < w σ) {a : S → K → ℝ}
    {b : S → L → ℝ} (h : ∀ σ τ, gaussianCov a σ τ = gaussianCov b σ τ) :
    gaussianLogSum w a = gaussianLogSum w b := by
  have h0 : ∀ σ τ, gaussianCov a σ τ - gaussianCov b σ τ = 0 := fun σ τ => by rw [h, sub_self]
  have h1 := gaussianLogSum_sub_le (w := w) hw (d := 0) (e := 0) (fun σ => h0 σ σ)
    (fun σ τ => (h0 σ τ).ge)
  have h2 := le_gaussianLogSum_sub (w := w) hw (d := 0) (e := 0) (fun σ => h0 σ σ)
    (fun σ τ => (h0 σ τ).le)
  linarith

end PhysicsMath.Mathematics
