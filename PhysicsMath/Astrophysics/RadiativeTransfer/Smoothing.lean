module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Astrophysics.RadiativeTransfer.LambdaOperator

/-!
# The smoothing of `Λ`, and Rybicki's quadratic integral

In a plane atmosphere with a bounded source function `S` the mean intensity `J = ΛS` is Hölder
continuous of exponent `1/2` up to the surface. If `S` is itself Hölder continuous, `J` has the
derivative `J' = ½∫₀¹ (I(τ, μ) - I(τ, -μ))/μ dμ` for `τ > 0`, and the quadratic expression
`G = ∫₀¹ I(τ, μ) I(τ, -μ) dμ` satisfies `G' = 2 S J'` and `G(0) = 0` (Rybicki).

## Physical assumptions
- The equation of transfer `μ ∂I/∂τ = I - S` with an isotropic source function and no light from
  outside is an input that describes the system.

## Main definitions
- `IsHolderHalf S C`: `|S x - S y| ≤ C √|x - y|` for `x, y ≥ 0`
- `lambdaDeriv S τ = ½∫₀¹ (I(τ, μ) - I(τ, -μ))/μ dμ`, `rybicki S τ`, the function `G`

## Main results
- `abs_lambdaOp_sub_le`: `|ΛS(x) - ΛS(y)| ≤ 4 M √|x - y|`
- `hasDerivAt_lambdaOp`, `hasDerivAt_rybicki`, `rybicki_zero`, `continuousOn_rybicki`

## References
- G. B. Rybicki, *Integrals of the transfer equation. I. Quadratic integrals for monochromatic,
  isotropic scattering*, Astrophys. J. 213, 165 (1977)
-/

@[expose] public section

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology Interval

namespace PhysicsMath.Astrophysics.RadiativeTransfer

/-- `S` is Hölder continuous of exponent `1/2` on `τ ≥ 0` with the constant `C`. -/
def IsHolderHalf (S : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → |S x - S y| ≤ C * √|x - y|

/-- `½∫₀¹ (I(τ, μ) - I(τ, -μ))/μ dμ`, the derivative of the mean intensity. -/
noncomputable def lambdaDeriv (S : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (∫ μ in (0 : ℝ)..1, (outward S τ μ - inward S τ μ) / μ) / 2

/-- **Rybicki's quadratic expression** `G(τ) = ∫₀¹ I(τ, μ) I(τ, -μ) dμ`. -/
noncomputable def rybicki (S : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ μ in (0 : ℝ)..1, outward S τ μ * inward S τ μ

variable {S : ℝ → ℝ} {M C τ μ x y : ℝ}

theorem IsHolderHalf.nonneg (h : IsHolderHalf S C) : 0 ≤ C := by
  have := (abs_nonneg _).trans (h 1 0 zero_le_one le_rfl)
  simpa using this

theorem abs_outward_le_of_bounded (h : SourceGrowth S M 0) (hτ : 0 ≤ τ) (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    |outward S τ μ| ≤ M := by
  simpa using abs_outward_le h hτ (Ioc_subset_Icc_self hμ)

theorem abs_inward_le_of_bounded (h : SourceGrowth S M 0) (hτ : 0 ≤ τ) (hμ : 0 < μ) :
    |inward S τ μ| ≤ M := by
  simpa using abs_inward_le' h hτ hμ

/-- The derivative of `I(τ, μ) + I(τ, -μ)` is `(I(τ, μ) - I(τ, -μ))/μ`. -/
theorem hasDerivAt_outward_add_inward (h : SourceGrowth S M 0) (hμ : 0 < μ) (τ : ℝ) :
    HasDerivAt (fun τ => outward S τ μ + inward S τ μ)
      ((outward S τ μ - inward S τ μ) / μ) τ :=
  ((hasDerivAt_outward h hμ τ).add (hasDerivAt_inward h.continuous hμ τ)).congr_deriv (by ring)

private theorem abs_pair_sub_le (h : SourceGrowth S M 0) (hμ : μ ∈ Ioc (0 : ℝ) 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    |(outward S x μ + inward S x μ) - (outward S y μ + inward S y μ)|
      ≤ 4 * M * √(|x - y| / μ) := by
  have hM : 0 ≤ M := h.a_nonneg
  have h1 : |(outward S x μ + inward S x μ) - (outward S y μ + inward S y μ)|
      ≤ 2 * M / μ * |x - y| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ici (0 : ℝ))
      (f := fun τ => outward S τ μ + inward S τ μ)
      (f' := fun τ => (outward S τ μ - inward S τ μ) / μ) (C := 2 * M / μ)
      (fun t _ => (hasDerivAt_outward_add_inward h hμ.1 t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hμ.1]
        refine div_le_div_of_nonneg_right ?_ hμ.1.le
        have h1 := abs_outward_le_of_bounded h ht hμ
        have h2 := abs_inward_le_of_bounded h ht hμ.1
        linarith [abs_sub (outward S t μ) (inward S t μ)])
      (convex_Ici 0) hy hx
    simpa only [Real.norm_eq_abs] using this
  have h2 : |(outward S x μ + inward S x μ) - (outward S y μ + inward S y μ)| ≤ 4 * M := by
    have a1 := abs_outward_le_of_bounded h hx hμ
    have a2 := abs_inward_le_of_bounded h hx hμ.1
    have a3 := abs_outward_le_of_bounded h hy hμ
    have a4 := abs_inward_le_of_bounded h hy hμ.1
    linarith [abs_sub (outward S x μ + inward S x μ) (outward S y μ + inward S y μ),
      abs_add_le (outward S x μ) (inward S x μ), abs_add_le (outward S y μ) (inward S y μ)]
  set d := |x - y| / μ with hd
  have hd0 : 0 ≤ d := div_nonneg (abs_nonneg _) hμ.1.le
  have h3 : 2 * M / μ * |x - y| = 2 * M * d := by rw [hd]; ring
  rw [h3] at h1
  rcases le_total d 1 with hd1 | hd1
  · have hsq : d ≤ √d := by
      refine le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_of_le_one_left hd0 hd1
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM)
    linarith [mul_nonneg hM hd0]
  · have hsq : 1 ≤ √d := by
      rw [le_sqrt zero_le_one hd0, one_pow]
      exact hd1
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM)
    linarith

theorem intervalIntegrable_rpow_neg_half :
    IntervalIntegrable (fun μ : ℝ => μ ^ (-(1 / 2) : ℝ)) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

/-- **`Λ` smooths**: `|ΛS(x) - ΛS(y)| ≤ 4 M √|x - y|` for `|S| ≤ M`, up to the surface. -/
theorem abs_lambdaOp_sub_le (h : SourceGrowth S M 0) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |lambdaOp S x - lambdaOp S y| ≤ 4 * M * √|x - y| := by
  have ix := (intervalIntegrable_outward h hx).add (intervalIntegrable_inward h hx)
  have iy := (intervalIntegrable_outward h hy).add (intervalIntegrable_inward h hy)
  have hb : ‖∫ μ in (0 : ℝ)..1, ((outward S x μ + inward S x μ)
      - (outward S y μ + inward S y μ))‖
      ≤ ∫ μ in (0 : ℝ)..1, 4 * M * √|x - y| * μ ^ (-(1 / 2) : ℝ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ fun μ hμ => ?_)
      (intervalIntegrable_rpow_neg_half.const_mul _)
    refine (abs_pair_sub_le h hμ hx hy).trans_eq ?_
    rw [sqrt_div (abs_nonneg _), rpow_neg hμ.1.le, ← sqrt_eq_rpow]
    ring
  have e : ∫ μ in (0 : ℝ)..1, μ ^ (-(1 / 2) : ℝ) = 2 := by
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  rw [intervalIntegral.integral_const_mul, e, intervalIntegral.integral_sub ix iy,
    Real.norm_eq_abs] at hb
  rw [lambdaOp, lambdaOp, ← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
  linarith

theorem isHolderHalf_lambdaOp (h : SourceGrowth S M 0) : IsHolderHalf (lambdaOp S) (4 * M) :=
  fun _ _ hx hy => abs_lambdaOp_sub_le h hx hy

theorem IsHolderHalf.continuousOn (h : IsHolderHalf S C) : ContinuousOn S (Ici 0) := by
  intro x hx
  have h0 : Tendsto (fun y => C * √|y - x|) (𝓝[Ici 0] x) (𝓝 0) := by
    have hc : Continuous fun y => C * √|y - x| := by fun_prop
    have := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
    simpa using this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
    fun _ => norm_nonneg _) (eventually_mem_nhdsWithin.mono fun y hy => ?_) h0)
  rw [Real.norm_eq_abs]
  exact h y x hy hx

/-! ### The derivative of the mean intensity -/

theorem abs_outward_sub_le (h : SourceGrowth S M 0) (hC : IsHolderHalf S C) (hτ : 0 ≤ τ)
    (hμ : μ ∈ Ioc (0 : ℝ) 1) : |outward S τ μ - S τ| ≤ C * √μ := by
  have hi := integrableOn_outward h hτ (Ioc_subset_Icc_self hμ)
  have e : outward S τ μ - S τ = ∫ s in Ioi 0, (S (τ + μ * s) - S τ) * exp (-s) := by
    simp only [sub_mul]
    rw [integral_sub hi ((integrableOn_exp_neg_Ioi 0).const_mul _), integral_const_mul,
      integral_exp_neg_Ioi_zero, mul_one, outward]
  have hb := integral_majorant (C * √μ / 2) (C * √μ / 2)
  rw [add_halves] at hb
  rw [e, ← Real.norm_eq_abs, ← hb]
  refine norm_integral_le_of_norm_le (integrableOn_majorant _ _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) => ?_)
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have hμs : 0 ≤ μ * s := mul_nonneg hμ.1.le hs.le
  have h1 := hC _ _ (add_nonneg hτ hμs) hτ
  rw [add_sub_cancel_left, abs_of_nonneg hμs, sqrt_mul hμ.1.le] at h1
  have h2 : √s ≤ (1 + s) / 2 := by
    nlinarith [sq_nonneg (√s - 1), sq_sqrt hs.le]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.nonneg (sqrt_nonneg μ))
  linarith

theorem abs_inward_sub_le (h : SourceGrowth S M 0) (hC : IsHolderHalf S C) (hτ : 0 ≤ τ)
    (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    |inward S τ μ - S τ| ≤ C * √μ + M * exp (-(τ / μ)) := by
  have hX : 0 ≤ τ / μ := div_nonneg hτ hμ.1.le
  have i1 : IntervalIntegrable (fun s => S (τ - μ * s) * exp (-s)) volume 0 (τ / μ) :=
    ((h.continuous.comp (by fun_prop)).mul (by fun_prop :
      Continuous fun s : ℝ => exp (-s))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => S τ * exp (-s)) volume 0 (τ / μ) :=
    (by fun_prop : Continuous fun s : ℝ => S τ * exp (-s)).intervalIntegrable _ _
  have e : inward S τ μ - S τ = (∫ s in (0 : ℝ)..τ / μ, (S (τ - μ * s) - S τ) * exp (-s))
      - S τ * exp (-(τ / μ)) := by
    have e1 := inward_const (S τ) τ μ
    rw [inward] at e1
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub i1 i2, e1, inward]
    ring
  have h1 : |∫ s in (0 : ℝ)..τ / μ, (S (τ - μ * s) - S τ) * exp (-s)| ≤ C * √μ := by
    have hb := integral_majorant (C * √μ / 2) (C * √μ / 2)
    rw [add_halves] at hb
    have hcm : 0 ≤ C * √μ / 2 := div_nonneg (mul_nonneg hC.nonneg (sqrt_nonneg μ)) zero_le_two
    rw [← hb, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun s => (C * √μ / 2 + C * √μ / 2 * s) * exp (-s)) hX (ae_of_all _ fun s hs => ?_)
      ((by fun_prop : Continuous fun s : ℝ => (C * √μ / 2 + C * √μ / 2 * s)
        * exp (-s)).intervalIntegrable _ _)).trans ?_
    · have hμs : 0 ≤ μ * s := mul_nonneg hμ.1.le hs.1.le
      have hτμ : 0 ≤ τ - μ * s := by
        have := (le_div_iff₀ hμ.1).1 hs.2
        linarith
      rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      have h1 := hC _ _ hτμ hτ
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hμs, sqrt_mul hμ.1.le] at h1
      have h2 : √s ≤ (1 + s) / 2 := by
        nlinarith [sq_nonneg (√s - 1), sq_sqrt hs.1.le]
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.nonneg (sqrt_nonneg μ))
      linarith
    · rw [intervalIntegral.integral_of_le hX]
      refine setIntegral_mono_set (integrableOn_majorant _ _)
        ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) => ?_)
        (ae_of_all _ fun _ hx => Ioc_subset_Ioi_self hx)
      exact mul_nonneg (add_nonneg hcm (mul_nonneg hcm hs.le)) (exp_pos _).le
  have h2 : |S τ * exp (-(τ / μ))| ≤ M * exp (-(τ / μ)) := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    simpa using h.bound τ hτ
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- The majorant of `(I(τ, μ) - I(τ, -μ))/μ` away from the surface. -/
theorem abs_outward_sub_inward_div_le (h : SourceGrowth S M 0) (hC : IsHolderHalf S C) {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    |(outward S τ μ - inward S τ μ) / μ| ≤ 2 * C * μ ^ (-(1 / 2) : ℝ) + M / τ₀ := by
  have hτ0 : 0 ≤ τ := hτ₀.le.trans hτ
  have h1 := abs_outward_sub_le h hC hτ0 hμ
  have h2 := abs_inward_sub_le h hC hτ0 hμ
  have h3 : |outward S τ μ - inward S τ μ| ≤ 2 * C * √μ + M * exp (-(τ / μ)) := by
    have := abs_sub_le (outward S τ μ) (S τ) (inward S τ μ)
    rw [abs_sub_comm (S τ)] at this
    linarith
  have h4 : exp (-(τ / μ)) / μ ≤ 1 / τ₀ := by
    have h5 : τ / μ * exp (-(τ / μ)) ≤ 1 :=
      (mul_exp_neg_le_exp_neg_one _).trans (exp_le_one_iff.2 (by norm_num))
    have h6 : τ₀ / μ * exp (-(τ / μ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτ hμ.1.le) (exp_pos _).le).trans h5
    rw [le_div_iff₀ hτ₀]
    refine le_of_eq_of_le ?_ h6
    ring
  have h7 : √μ / μ = μ ^ (-(1 / 2) : ℝ) := by
    rw [sqrt_div_self, rpow_neg hμ.1.le, ← sqrt_eq_rpow]
  rw [abs_div, abs_of_pos hμ.1]
  refine (div_le_div_of_nonneg_right h3 hμ.1.le).trans ?_
  have h8 := mul_le_mul_of_nonneg_left h4 h.a_nonneg
  calc (2 * C * √μ + M * exp (-(τ / μ))) / μ
      = 2 * C * (√μ / μ) + M * (exp (-(τ / μ)) / μ) := by ring
    _ ≤ 2 * C * μ ^ (-(1 / 2) : ℝ) + M / τ₀ := by
        rw [h7, ← mul_one_div M τ₀]
        linarith

private theorem aestronglyMeasurable_deriv (h : SourceGrowth S M 0) (hτ : 0 ≤ τ) :
    AEStronglyMeasurable (fun μ => (outward S τ μ - inward S τ μ) / μ)
      (volume.restrict (Ι 0 1)) := by
  rw [uIoc_of_le zero_le_one]
  exact ((((continuousOn_outward h hτ).mono Ioc_subset_Icc_self).sub
    (continuousOn_inward h.continuous τ)).div continuousOn_id fun μ hμ => hμ.1.ne')
    |>.aestronglyMeasurable measurableSet_Ioc

theorem intervalIntegrable_outward_sub_inward_div (h : SourceGrowth S M 0) (hC : IsHolderHalf S C)
    (hτ : 0 < τ) :
    IntervalIntegrable (fun μ => (outward S τ μ - inward S τ μ) / μ) volume 0 1 := by
  refine ((intervalIntegrable_rpow_neg_half.const_mul (2 * C)).add
    (intervalIntegrable_const (c := M / τ))).mono_fun' (aestronglyMeasurable_deriv h hτ.le) ?_
  rw [uIoc_of_le zero_le_one]
  refine (ae_restrict_mem measurableSet_Ioc).mono fun μ hμ => ?_
  exact abs_outward_sub_inward_div_le h hC hτ le_rfl hμ

/-- **The derivative of the mean intensity**, `J' = ½∫₀¹ (I(τ, μ) - I(τ, -μ))/μ dμ`. -/
theorem hasDerivAt_lambdaOp (h : SourceGrowth S M 0) (hC : IsHolderHalf S C) (hτ : 0 < τ) :
    HasDerivAt (lambdaOp S) (lambdaDeriv S τ) τ := by
  have h2 : 0 < τ / 2 := half_pos hτ
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := τ) (s := Ioi (τ / 2))
    (F := fun t μ => outward S t μ + inward S t μ)
    (F' := fun t μ => (outward S t μ - inward S t μ) / μ)
    (bound := fun μ => 2 * C * μ ^ (-(1 / 2) : ℝ) + M / (τ / 2)) (Ioi_mem_nhds (half_lt_self hτ))
    ((eventually_gt_nhds hτ).mono fun t ht => by
      exact ((intervalIntegrable_outward h ht.le).add
        (intervalIntegrable_inward h ht.le)).aestronglyMeasurable_restrict_uIoc)
    ((intervalIntegrable_outward h hτ.le).add (intervalIntegrable_inward h hτ.le))
    (aestronglyMeasurable_deriv h hτ.le)
    (ae_of_all _ fun μ hμ t ht => by
      rw [uIoc_of_le zero_le_one] at hμ
      exact abs_outward_sub_inward_div_le h hC h2 (le_of_lt ht) hμ)
    ((intervalIntegrable_rpow_neg_half.const_mul (2 * C)).add intervalIntegrable_const)
    (ae_of_all _ fun μ hμ t _ => by
      rw [uIoc_of_le zero_le_one] at hμ
      exact hasDerivAt_outward_add_inward h hμ.1 t)
  exact key.2.div_const 2

/-! ### Rybicki's quadratic integral -/

@[simp]
theorem rybicki_zero (S : ℝ → ℝ) : rybicki S 0 = 0 := by simp [rybicki]

private theorem norm_product_le (h : SourceGrowth S M 0) (hτ : 0 ≤ τ) (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    ‖outward S τ μ * inward S τ μ‖ ≤ M * M := by
  rw [norm_mul]
  exact mul_le_mul (abs_outward_le_of_bounded h hτ hμ) (abs_inward_le_of_bounded h hτ hμ.1)
    (norm_nonneg _) h.a_nonneg

private theorem aestronglyMeasurable_product (h : SourceGrowth S M 0) (hτ : 0 ≤ τ) :
    AEStronglyMeasurable (fun μ => outward S τ μ * inward S τ μ) (volume.restrict (Ι 0 1)) := by
  rw [uIoc_of_le zero_le_one]
  exact (((continuousOn_outward h hτ).mono Ioc_subset_Icc_self).mul
    (continuousOn_inward h.continuous τ)).aestronglyMeasurable measurableSet_Ioc

theorem continuousOn_rybicki (h : SourceGrowth S M 0) : ContinuousOn (rybicki S) (Ici 0) := by
  intro x _
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => M * M)
    (eventually_mem_nhdsWithin.mono fun t ht => aestronglyMeasurable_product h ht)
    (eventually_mem_nhdsWithin.mono fun t ht => ae_of_all _ fun μ hμ => ?_)
    intervalIntegrable_const (ae_of_all _ fun μ hμ => ?_)
  · rw [uIoc_of_le zero_le_one] at hμ
    exact norm_product_le h ht hμ
  · rw [uIoc_of_le zero_le_one] at hμ
    exact ((hasDerivAt_outward h hμ.1 x).continuousAt.mul
      (hasDerivAt_inward h.continuous hμ.1 x).continuousAt).continuousWithinAt

/-- **Rybicki's integral**: `G' = 2 S J'`. -/
theorem hasDerivAt_rybicki (h : SourceGrowth S M 0) (hC : IsHolderHalf S C) (hτ : 0 < τ) :
    HasDerivAt (rybicki S) (2 * S τ * lambdaDeriv S τ) τ := by
  have h2 : 0 < τ / 2 := half_pos hτ
  have hbound : IntervalIntegrable
      (fun μ : ℝ => M * (2 * C * μ ^ (-(1 / 2) : ℝ) + M / (τ / 2))) volume 0 1 :=
    ((intervalIntegrable_rpow_neg_half.const_mul (2 * C)).add intervalIntegrable_const).const_mul M
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := τ) (s := Ioi (τ / 2))
    (F := fun t μ => outward S t μ * inward S t μ)
    (F' := fun t μ => S t * ((outward S t μ - inward S t μ) / μ))
    (bound := fun μ => M * (2 * C * μ ^ (-(1 / 2) : ℝ) + M / (τ / 2)))
    (Ioi_mem_nhds (half_lt_self hτ))
    ((eventually_gt_nhds hτ).mono fun t ht => aestronglyMeasurable_product h ht.le)
    ((intervalIntegrable_const (c := M * M)).mono_fun' (aestronglyMeasurable_product h hτ.le) (by
      rw [uIoc_of_le zero_le_one]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun μ hμ => norm_product_le h hτ.le hμ))
    ((aestronglyMeasurable_deriv h hτ.le).const_mul _)
    (ae_of_all _ fun μ hμ t (ht : τ / 2 < t) => by
      rw [uIoc_of_le zero_le_one] at hμ
      have ht0 : 0 ≤ t := h2.le.trans ht.le
      rw [norm_mul]
      exact mul_le_mul (by simpa using h.bound t ht0)
        (abs_outward_sub_inward_div_le h hC h2 ht.le hμ) (norm_nonneg _) h.a_nonneg)
    hbound
    (ae_of_all _ fun μ hμ t _ => by
      rw [uIoc_of_le zero_le_one] at hμ
      refine ((hasDerivAt_outward h hμ.1 t).mul
        (hasDerivAt_inward h.continuous hμ.1 t)).congr_deriv ?_
      ring)
  refine key.2.congr_deriv ?_
  rw [intervalIntegral.integral_const_mul, lambdaDeriv]
  ring

end PhysicsMath.Astrophysics.RadiativeTransfer
