module

public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PhysicsMath.Mathematics.GaussianDecay
public import PhysicsMath.StatisticalMechanics.KineticTheory.Collision

/-!
# The Maxwell distribution and its moments

`M(v) = n (2πθ)^{-3/2} exp (-|v - u|²/(2θ))`

with the number density `n`, the mean velocity `u` and the variance `θ = T/m` of each velocity
component, where `T` is the temperature (the Boltzmann constant is `1`) and `m` the mass of a
particle. Definitions and integrals only; no physical assumption is used.

## Main definitions
- `maxwellian n u θ`

## Main results
- `maxwellian_eq_prod_gaussianPDFReal`: it is the product of three normal densities
- `integral_prod_pow_mul_maxwellian`: all moments about `u`
- `integral_maxwellian`, ..., `integral_sub_mul_sub_mul_sq_sq_maxwellian`:
  the moments up to the sixth order
- `hasGaussianDecay_maxwellian`: with `C¹` fields `n`, `u`, `θ > 0` it has Gaussian decay

## References
- J. C. Maxwell, *Illustrations of the dynamical theory of gases*, Phil. Mag. **19** (1860) 19
-/

@[expose] public section

open MeasureTheory Real Function Filter ProbabilityTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.KineticTheory

/-- The **Maxwell distribution** of particles with number density `n`, mean velocity `u` and
variance `θ = T/m` of each velocity component. -/
noncomputable def maxwellian (n : ℝ) (u : Velocity) (θ : ℝ) (v : Velocity) : ℝ :=
  n / √(2 * π * θ) ^ 3 * exp (-radiusSq (v - u) / (2 * θ))

variable {n θ : ℝ} {u v : Velocity}

theorem maxwellian_pos (hn : 0 < n) (hθ : 0 < θ) (u v : Velocity) : 0 < maxwellian n u θ v := by
  have : 0 < √(2 * π * θ) := sqrt_pos.2 (by positivity)
  exact mul_pos (div_pos hn (pow_pos this 3)) (exp_pos _)

theorem continuous_maxwellian (n : ℝ) (u : Velocity) (θ : ℝ) :
    Continuous (maxwellian n u θ) := by
  unfold maxwellian radiusSq
  fun_prop

/-- The Maxwell distribution is the number density times the product of the normal distributions
of the three velocity components. -/
theorem maxwellian_eq_prod_gaussianPDFReal (hθ : 0 < θ) (n : ℝ) (u v : Velocity) :
    maxwellian n u θ v = n * ∏ i, gaussianPDFReal (u i) θ.toNNReal (v i) := by
  have h : -radiusSq (v - u) / (2 * θ) = ∑ i, -(v i - u i) ^ 2 / (2 * θ) := by
    rw [radiusSq, ← Finset.sum_neg_distrib, Finset.sum_div]
    rfl
  simp only [maxwellian, gaussianPDFReal, Real.coe_toNNReal θ hθ.le, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_sum]
  rw [h, inv_pow, div_eq_mul_inv, mul_assoc]

/-! ### Moments of one component -/

/-- The `k`-th moment of the normal distribution with mean `0` and variance `θ`. -/
noncomputable def gaussianMoment (θ : ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ k * gaussianPDFReal 0 θ.toNNReal x

private theorem integrable_pow_mul_exp (hθ : 0 < θ) (k : ℕ) :
    Integrable fun x : ℝ => x ^ k * exp (-x ^ 2 / (2 * θ)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / (2 * θ)) (by positivity) (s := k)
    (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [rpow_natCast]
  congr 2
  ring

private theorem hasDerivAt_exp_sq (θ x : ℝ) :
    HasDerivAt (fun x : ℝ => exp (-x ^ 2 / (2 * θ))) (-(x / θ) * exp (-x ^ 2 / (2 * θ))) x := by
  have h := (((hasDerivAt_pow 2 x).fun_neg.div_const (2 * θ)).exp)
  refine h.congr_deriv ?_
  push_cast
  ring

private theorem gaussianMoment_eq (hθ : 0 < θ) (k : ℕ) :
    gaussianMoment θ k
      = (√(2 * π * θ))⁻¹ * ∫ x : ℝ, x ^ k * exp (-x ^ 2 / (2 * θ)) := by
  rw [gaussianMoment, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [gaussianPDFReal, Real.coe_toNNReal θ hθ.le, sub_zero]
  ring

theorem gaussianMoment_zero (hθ : 0 < θ) : gaussianMoment θ 0 = 1 := by
  simpa [gaussianMoment] using
    integral_gaussianPDFReal_eq_one 0 (v := θ.toNNReal) (by simpa using hθ)

theorem gaussianMoment_one (hθ : 0 < θ) : gaussianMoment θ 1 = 0 := by
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x : ℝ => exp (-x ^ 2 / (2 * θ)))
    (f' := fun x : ℝ => -θ⁻¹ * (x ^ 1 * exp (-x ^ 2 / (2 * θ))))
    (fun x => (hasDerivAt_exp_sq θ x).congr_deriv (by ring))
    ((integrable_pow_mul_exp hθ 1).const_mul _)
    (by simpa using integrable_pow_mul_exp hθ 0)
  rw [integral_const_mul, mul_eq_zero] at h
  rw [gaussianMoment_eq hθ, h.resolve_left (by simp [hθ.ne']), mul_zero]

/-- The recursion `μ_{k+2} = (k+1) θ μ_k`. -/
theorem gaussianMoment_add_two (hθ : 0 < θ) (k : ℕ) :
    gaussianMoment θ (k + 2) = (k + 1) * θ * gaussianMoment θ k := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x ^ (k + 1)) (u' := fun x => (k + 1) * x ^ k)
    (v := fun x : ℝ => exp (-x ^ 2 / (2 * θ)))
    (v' := fun x => -(x / θ) * exp (-x ^ 2 / (2 * θ)))
    (fun x _ => (hasDerivAt_pow (k + 1) x).congr_deriv (by push_cast; ring_nf))
    (fun x _ => hasDerivAt_exp_sq θ x)
    (((integrable_pow_mul_exp hθ (k + 2)).const_mul (-θ⁻¹)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    (((integrable_pow_mul_exp hθ k).const_mul (k + 1)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring))
    ((integrable_pow_mul_exp hθ (k + 1)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]))
  have h1 : (fun x : ℝ => x ^ (k + 1) * (-(x / θ) * exp (-x ^ 2 / (2 * θ))))
      = fun x => -θ⁻¹ * (x ^ (k + 2) * exp (-x ^ 2 / (2 * θ))) := by
    funext x; ring
  have h2 : (fun x : ℝ => (k + 1) * x ^ k * exp (-x ^ 2 / (2 * θ)))
      = fun x => (k + 1) * (x ^ k * exp (-x ^ 2 / (2 * θ))) := by
    funext x; ring
  rw [h1, h2, integral_const_mul, integral_const_mul, neg_mul, neg_inj,
    inv_mul_eq_iff_eq_mul₀ hθ.ne'] at h
  rw [gaussianMoment_eq hθ, gaussianMoment_eq hθ, h]
  ring

theorem gaussianMoment_two (hθ : 0 < θ) : gaussianMoment θ 2 = θ := by
  rw [gaussianMoment_add_two hθ 0, gaussianMoment_zero hθ]; simp

theorem gaussianMoment_three (hθ : 0 < θ) : gaussianMoment θ 3 = 0 := by
  rw [gaussianMoment_add_two hθ 1, gaussianMoment_one hθ, mul_zero]

theorem gaussianMoment_four (hθ : 0 < θ) : gaussianMoment θ 4 = 3 * θ ^ 2 := by
  rw [gaussianMoment_add_two hθ 2, gaussianMoment_two hθ]; push_cast; ring

theorem gaussianMoment_five (hθ : 0 < θ) : gaussianMoment θ 5 = 0 := by
  rw [gaussianMoment_add_two hθ 3, gaussianMoment_three hθ, mul_zero]

theorem gaussianMoment_six (hθ : 0 < θ) : gaussianMoment θ 6 = 15 * θ ^ 3 := by
  rw [gaussianMoment_add_two hθ 4, gaussianMoment_four hθ]; push_cast; ring

/-! ### Polynomial growth of the moments -/

theorem isPolyBounded_sub_apply (u : Velocity) (i : Fin 3) :
    IsPolyBounded fun v : Velocity => v i - u i :=
  (isPolyBounded_apply i).sub (isPolyBounded_const _)

theorem isPolyBounded_radiusSq_sub (u : Velocity) :
    IsPolyBounded fun v : Velocity => radiusSq (v - u) := by
  have h : (fun v : Velocity => radiusSq (v - u))
      = fun v => (v 0 - u 0) * (v 0 - u 0) + (v 1 - u 1) * (v 1 - u 1)
        + (v 2 - u 2) * (v 2 - u 2) := by
    funext v
    simp only [radiusSq, Fin.sum_univ_three, Pi.sub_apply, sq]
  rw [h]
  have := fun i => (isPolyBounded_sub_apply u i).mul (isPolyBounded_sub_apply u i)
  exact ((this 0).add (this 1)).add (this 2)

theorem isGaussianBounded_maxwellian (hθ : 0 < θ) (n : ℝ) (u : Velocity) :
    IsGaussianBounded (maxwellian n u θ) := by
  refine ⟨|n / √(2 * π * θ) ^ 3| * exp (radiusSq u / (2 * θ)), 1 / (4 * θ), by positivity,
    fun v => ?_⟩
  have h : radiusSq v / 2 - radiusSq u ≤ radiusSq (v - u) := by
    simp only [radiusSq, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg (v i - 2 * u i)]
  rw [maxwellian, abs_mul, abs_of_pos (exp_pos _), mul_assoc |n / _|, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (abs_nonneg _)
  have h2 := div_le_div_of_nonneg_right h (show 0 ≤ 2 * θ by positivity)
  rw [neg_div]
  have h3 : (radiusSq v / 2 - radiusSq u) / (2 * θ)
      = 1 / (4 * θ) * radiusSq v - radiusSq u / (2 * θ) := by
    field_simp
    ring
  linarith

/-- A polynomially bounded continuous function has a finite mean in the Maxwell distribution. -/
theorem integrable_mul_maxwellian (hθ : 0 < θ) (n : ℝ) (u : Velocity) {φ : Velocity → ℝ}
    (hφ : IsPolyBounded φ) (hφc : Continuous φ) :
    Integrable fun v => φ v * maxwellian n u θ v := by
  simpa only [mul_comm] using
    (isGaussianBounded_maxwellian hθ n u).integrable_mul (continuous_maxwellian n u θ) hφ hφc

/-! ### Moments about the mean velocity -/

/-- **All moments about the mean velocity** factorize into moments of the components. -/
theorem integral_prod_pow_mul_maxwellian (hθ : 0 < θ) (n : ℝ) (u : Velocity) (e : Fin 3 → ℕ) :
    ∫ v, (∏ i, (v i - u i) ^ e i) * maxwellian n u θ v = n * ∏ i, gaussianMoment θ (e i) := by
  rw [← integral_add_right_eq_self _ u]
  have h : (fun c : Velocity => (∏ i, ((c + u) i - u i) ^ e i) * maxwellian n u θ (c + u))
      = fun c => n * ∏ i, c i ^ e i * gaussianPDFReal 0 θ.toNNReal (c i) := by
    funext c
    rw [maxwellian_eq_prod_gaussianPDFReal hθ, Finset.prod_mul_distrib]
    simp only [Pi.add_apply, add_sub_cancel_right, gaussianPDFReal_add, sub_self]
    ring
  rw [h, integral_const_mul]
  exact congrArg (n * ·) (integral_fintype_prod_volume_eq_prod
    (fun i x => x ^ e i * gaussianPDFReal 0 θ.toNNReal x))

private theorem prod_pow_single (c : Fin 3 → ℝ) (i : Fin 3) (k : ℕ) :
    ∏ a, c a ^ (Pi.single i k : Fin 3 → ℕ) a = c i ^ k := by
  rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]

theorem integral_maxwellian (hθ : 0 < θ) (n : ℝ) (u : Velocity) :
    ∫ v, maxwellian n u θ v = n := by
  have h := integral_prod_pow_mul_maxwellian hθ n u 0
  simpa [gaussianMoment_zero hθ] using h

theorem integral_sub_maxwellian (hθ : 0 < θ) (n : ℝ) (u : Velocity) (i : Fin 3) :
    ∫ v, (v i - u i) * maxwellian n u θ v = 0 := by
  have h := integral_prod_pow_mul_maxwellian hθ n u (Pi.single i 1)
  simp only [prod_pow_single (fun a => _ - u a), pow_one] at h
  rw [h]
  fin_cases i <;> simp [Fin.prod_univ_three, gaussianMoment_one hθ]

/-- The second moments: `∫ c_i c_j M = n θ δ_ij`. -/
theorem integral_sub_mul_sub_maxwellian (hθ : 0 < θ) (n : ℝ) (u : Velocity) (i j : Fin 3) :
    ∫ v, (v i - u i) * (v j - u j) * maxwellian n u θ v = if i = j then n * θ else 0 := by
  have h := integral_prod_pow_mul_maxwellian hθ n u (Pi.single i 1 + Pi.single j 1)
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib,
    prod_pow_single (fun a => _ - u a), pow_one] at h
  rw [h]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.prod_univ_three, gaussianMoment_zero hθ, gaussianMoment_one hθ,
      gaussianMoment_two hθ]

/-- The third moments vanish. -/
theorem integral_sub_cubed_maxwellian (hθ : 0 < θ) (n : ℝ) (u : Velocity) (i j k : Fin 3) :
    ∫ v, (v i - u i) * (v j - u j) * (v k - u k) * maxwellian n u θ v = 0 := by
  have h := integral_prod_pow_mul_maxwellian hθ n u
    (Pi.single i 1 + Pi.single j 1 + Pi.single k 1)
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib,
    prod_pow_single (fun a => _ - u a), pow_one] at h
  rw [h]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.prod_univ_three, gaussianMoment_one hθ, gaussianMoment_three hθ]

/-- The fourth moments: `∫ c_i c_j c_k c_l M = n θ² (δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk)`. -/
theorem integral_sub_fourth_maxwellian (hθ : 0 < θ) (n : ℝ) (u : Velocity) (i j k l : Fin 3) :
    ∫ v, (v i - u i) * (v j - u j) * (v k - u k) * (v l - u l) * maxwellian n u θ v
      = n * θ ^ 2 * ((if i = j then 1 else 0) * (if k = l then 1 else 0)
        + (if i = k then 1 else 0) * (if j = l then 1 else 0)
        + (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  have h := integral_prod_pow_mul_maxwellian hθ n u
    (Pi.single i 1 + Pi.single j 1 + Pi.single k 1 + Pi.single l 1)
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib,
    prod_pow_single (fun a => _ - u a), pow_one] at h
  rw [h]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Fin.prod_univ_three, gaussianMoment_zero hθ, gaussianMoment_one hθ,
      gaussianMoment_two hθ, gaussianMoment_three hθ, gaussianMoment_four hθ] <;>
    ring_nf <;> exact Or.inl trivial

private theorem integrable_sub_prod (hθ : 0 < θ) (n : ℝ) (u : Velocity) (e : Fin 3 → ℕ) :
    Integrable fun v => (∏ i, (v i - u i) ^ e i) * maxwellian n u θ v := by
  refine integrable_mul_maxwellian hθ n u ?_ (by fun_prop)
  have hpow : ∀ (i : Fin 3) (k : ℕ), IsPolyBounded fun v : Velocity => (v i - u i) ^ k := by
    intro i k
    induction k with
    | zero => simpa using isPolyBounded_const (d := 3) 1
    | succ k ih => simpa only [pow_succ] using ih.mul (isPolyBounded_sub_apply u i)
  simp only [Fin.prod_univ_three]
  exact ((hpow 0 _).mul (hpow 1 _)).mul (hpow 2 _)

/-- `∫ c_i c_j |c|⁴ M = 35 n θ³ δ_ij`. -/
theorem integral_sub_mul_sub_mul_sq_sq_maxwellian (hθ : 0 < θ) (n : ℝ) (u : Velocity)
    (i j : Fin 3) :
    ∫ v, (v i - u i) * (v j - u j) * radiusSq (v - u) ^ 2 * maxwellian n u θ v
      = if i = j then 35 * n * θ ^ 3 else 0 := by
  have h : (fun v => (v i - u i) * (v j - u j) * radiusSq (v - u) ^ 2 * maxwellian n u θ v)
      = fun v => ∑ a, ∑ b, (∏ c, (v c - u c)
          ^ (Pi.single i 1 + Pi.single j 1 + Pi.single a 2 + Pi.single b 2 : Fin 3 → ℕ) c)
          * maxwellian n u θ v := by
    funext v
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib,
      prod_pow_single (fun a => v a - u a), pow_one]
    simp only [radiusSq, Fin.sum_univ_three, Pi.sub_apply]
    ring
  rw [h, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_sub_prod hθ n u _]
  simp only [integral_finsetSum _ fun b _ => integrable_sub_prod hθ n u _,
    integral_prod_pow_mul_maxwellian hθ]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Fin.prod_univ_three, gaussianMoment_zero hθ, gaussianMoment_one hθ,
      gaussianMoment_two hθ, gaussianMoment_three hθ, gaussianMoment_four hθ,
      gaussianMoment_five hθ, gaussianMoment_six hθ] <;> ring_nf

/-- The mean of a function that is odd about the mean velocity vanishes. -/
theorem integral_mul_maxwellian_of_odd (n : ℝ) (u : Velocity) (θ : ℝ) {h : Velocity → ℝ}
    (hh : ∀ c, h (-c + u) = -h (c + u)) : ∫ v, h v * maxwellian n u θ v = 0 := by
  have heven : ∀ c : Velocity, maxwellian n u θ (-c + u) = maxwellian n u θ (c + u) := by
    intro c
    have e : radiusSq (-c) = radiusSq c := by simp [radiusSq]
    simp only [maxwellian, add_sub_cancel_right, e]
  have key : ∫ c, h (c + u) * maxwellian n u θ (c + u)
      = -∫ c, h (c + u) * maxwellian n u θ (c + u) := by
    conv_lhs => rw [← integral_neg_eq_self]
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun c => by simp only [hh, heven, neg_mul])
  rw [← integral_add_right_eq_self _ u]
  linarith

/-! ### Dependence on the fields -/

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_comp_fst_le (g : E →L[ℝ] ℝ) :
    ‖g.comp (ContinuousLinearMap.fst ℝ E Velocity)‖ ≤ ‖g‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E Velocity))

/-- The norm of the derivative of one component `v_i - u_i(y)`. -/
private theorem norm_component_le (g : E →L[ℝ] ℝ) (i : Fin 3) :
    ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ E Velocity)
      - g.comp (ContinuousLinearMap.fst ℝ E Velocity)‖ ≤ 1 + ‖g‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_comp_fst_le g))
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [one_mul]
  exact (norm_le_pi_norm p.2 i).trans (norm_snd_le p)

private theorem abs_le_sq_add_one (t : ℝ) : |t| ≤ t ^ 2 + 1 := by
  nlinarith only [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]

/-- The constant in the bound of the derivative. -/
private def derivConst (M : ℝ) : ℝ :=
  M + M * (M * (3 * (2 * ((2 + 6 * M ^ 2 + 1) * (1 + M)))) + (2 + 6 * M ^ 2) * M) + M

private theorem derivConst_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ derivConst M := by
  unfold derivConst; positivity

/-- The derivative of `A(y) exp(-b(y) |v - u(y)|²)` at a point where all the quantities that depend
on `y` are bounded by `M`. -/
private theorem norm_fderiv_gauss_le {A b : E → ℝ} {u : E → Velocity} {y : E} {v : Velocity}
    {M : ℝ} (hA : DifferentiableAt ℝ A y) (hb : DifferentiableAt ℝ b y)
    (hu : ∀ i, DifferentiableAt ℝ (fun z => u z i) y) (hb0 : 0 ≤ b y)
    (hAM : |A y| ≤ M) (hbM : b y ≤ M) (hdAM : ‖fderiv ℝ A y‖ ≤ M) (hdbM : ‖fderiv ℝ b y‖ ≤ M)
    (huM : ∀ i, |u y i| ≤ M) (hduM : ∀ i, ‖fderiv ℝ (fun z => u z i) y‖ ≤ M) :
    ‖fderiv ℝ (fun p : E × Velocity => A p.1 * exp (-(b p.1 * ∑ i, (p.2 i - u p.1 i) ^ 2))) (y, v)‖
      ≤ derivConst M * ((1 + radiusSq v) * exp (-(b y * ∑ i, (v i - u y i) ^ 2))) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hAM
  have hr := radiusSq_nonneg v
  have hfst : ∀ g : E → ℝ, DifferentiableAt ℝ g y → HasFDerivAt (fun p : E × Velocity => g p.1)
      ((fderiv ℝ g y).comp (ContinuousLinearMap.fst ℝ E Velocity)) (y, v) := fun g hg => by
    have h1 : HasFDerivAt g (fderiv ℝ g y) (y, v).1 := hg.hasFDerivAt
    exact h1.comp (y, v) hasFDerivAt_fst
  set L : Fin 3 → E × Velocity →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ E Velocity)
      - (fderiv ℝ (fun z => u z i) y).comp (ContinuousLinearMap.fst ℝ E Velocity) with hL
  have hc : ∀ i, HasFDerivAt (fun p : E × Velocity => p.2 i - u p.1 i) (L i) (y, v) := fun i =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ E Velocity)).hasFDerivAt).sub (hfst _ (hu i))
  have hSd : HasFDerivAt (fun p : E × Velocity => ∑ i, (p.2 i - u p.1 i) ^ 2)
      (∑ i, (2 * (v i - u y i)) • L i) (y, v) := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h := (hc i).pow 2
    simpa [Pi.pow_def] using h
  have hG := (hfst A hA).mul (((hfst b hb).mul hSd).neg.exp)
  have hGeq : fderiv ℝ
      (fun p : E × Velocity => A p.1 * exp (-(b p.1 * ∑ i, (p.2 i - u p.1 i) ^ 2))) (y, v) = _ :=
    hG.fderiv
  rw [hGeq]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, (v i - u y i) ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have husq : ∑ i, u y i ^ 2 ≤ 3 * M ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ => M ^ 2) fun i _ => ?_).trans_eq (by simp)
    exact sq_le_sq' (abs_le.1 (huM i)).1 (abs_le.1 (huM i)).2
  have hSup : S ≤ 2 * radiusSq v + 6 * M ^ 2 := by
    have h : S ≤ 2 * radiusSq v + 2 * ∑ i, u y i ^ 2 := by
      simp only [radiusSq, Finset.mul_sum, ← Finset.sum_add_distrib, hS]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith only [sq_nonneg (v i + u y i)]
    linarith only [h, husq]
  have hS1 : S ≤ (2 + 6 * M ^ 2) * (1 + radiusSq v) := by
    nlinarith only [hSup, hr, sq_nonneg M, mul_nonneg hr (sq_nonneg M)]
  have hS2 : S + 1 ≤ (2 + 6 * M ^ 2 + 1) * (1 + radiusSq v) := by
    nlinarith only [hS1, hr]
  have hcS : ∀ i, |v i - u y i| ≤ S + 1 := fun i => by
    have h : (v i - u y i) ^ 2 ≤ S :=
      hS ▸ Finset.single_le_sum (fun j _ => sq_nonneg (v j - u y j)) (Finset.mem_univ i)
    exact (abs_le_sq_add_one _).trans (add_le_add_left h 1)
  have hdSn : ‖∑ i, (2 * (v i - u y i)) • L i‖
      ≤ 3 * (2 * ((2 + 6 * M ^ 2 + 1) * (1 + radiusSq v) * (1 + M))) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum
      (g := fun _ => 2 * ((2 + 6 * M ^ 2 + 1) * (1 + radiusSq v) * (1 + M)))
      fun i _ => ?_).trans_eq (by simp)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hLn : ‖L i‖ ≤ 1 + M := (norm_component_le _ i).trans (add_le_add_right (hduM i) 1)
    exact mul_le_mul ((hcS i).trans hS2) hLn (norm_nonneg _)
      (mul_nonneg (by positivity) (add_nonneg zero_le_one hr))
  change ‖A y • (exp (-(b y * ∑ i, (v i - u y i) ^ 2))
        • -(b y • (∑ i, (2 * (v i - u y i)) • L i)
          + (∑ i, (v i - u y i) ^ 2) • (fderiv ℝ b y).comp (ContinuousLinearMap.fst ℝ E Velocity)))
      + exp (-(b y * ∑ i, (v i - u y i) ^ 2))
        • (fderiv ℝ A y).comp (ContinuousLinearMap.fst ℝ E Velocity)‖ ≤ _
  rw [← hS]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (exp_pos _)]
  obtain ⟨X, hX⟩ : ∃ X, X = exp (-(b y * S)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ (exp_pos _).le
  rw [← hX]
  have hinner : ‖b y • (∑ i, (2 * (v i - u y i)) • L i)
        + S • (fderiv ℝ b y).comp (ContinuousLinearMap.fst ℝ E Velocity)‖
      ≤ (M * (3 * (2 * ((2 + 6 * M ^ 2 + 1) * (1 + M)))) + (2 + 6 * M ^ 2) * M)
        * (1 + radiusSq v) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb0,
      abs_of_nonneg hS0]
    have t1 := mul_le_mul hbM hdSn (norm_nonneg _) hM0
    have t2 := mul_le_mul hS1 ((norm_comp_fst_le (fderiv ℝ b y)).trans hdbM) (norm_nonneg _)
      (mul_nonneg (by positivity) (add_nonneg zero_le_one hr))
    refine (add_le_add t1 t2).trans_eq (by ring)
  have t3 := mul_le_mul hAM (mul_le_mul_of_nonneg_left hinner hX0)
    (mul_nonneg hX0 (norm_nonneg _)) hM0
  have t4 := mul_le_mul_of_nonneg_left
    ((norm_comp_fst_le (fderiv ℝ A y)).trans hdAM) hX0
  refine (add_le_add t3 t4).trans ?_
  have h8 : X * M ≤ M * ((1 + radiusSq v) * X) := by
    nlinarith only [mul_nonneg (mul_nonneg hX0 hM0) hr]
  have h9 : 0 ≤ M * ((1 + radiusSq v) * X) :=
    mul_nonneg hM0 (mul_nonneg (add_nonneg zero_le_one hr) hX0)
  unfold derivConst
  linear_combination h8 + h9

/-- **Local Maxwell distributions have Gaussian decay**: if the density, the velocity and the
variance are continuously differentiable fields with `θ > 0`. -/
theorem hasGaussianDecay_maxwellian {n θ : E → ℝ} {u : E → Velocity} (hn : ContDiff ℝ 1 n)
    (hu : ContDiff ℝ 1 u) (hθ : ContDiff ℝ 1 θ) (hθ0 : ∀ y, 0 < θ y) :
    HasGaussianDecay fun y v => maxwellian (n y) (u y) (θ y) v := by
  obtain ⟨A, hAdef⟩ : ∃ A : E → ℝ, A = fun y => n y / √(2 * π * θ y) ^ 3 := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : E → ℝ, b = fun y => (2 * θ y)⁻¹ := ⟨_, rfl⟩
  have hA : ContDiff ℝ 1 A := by
    rw [hAdef]
    refine hn.div ((ContDiff.sqrt (contDiff_const.mul hθ) fun y => ?_).pow 3) fun y => ?_
    · have := hθ0 y; positivity
    · have h2 := hθ0 y
      exact pow_ne_zero _ (sqrt_pos.2 (by positivity)).ne'
  have hb : ContDiff ℝ 1 b := by
    rw [hbdef]
    exact (contDiff_const.mul hθ).inv fun y => mul_ne_zero two_ne_zero (hθ0 y).ne'
  have hb0 : ∀ y, 0 < b y := fun y => by
    rw [hbdef]
    exact inv_pos.2 (mul_pos two_pos (hθ0 y))
  have hui : ∀ i, ContDiff ℝ 1 fun y => u y i := fun i => contDiff_pi.1 hu i
  have hform : uncurry (fun y v => maxwellian (n y) (u y) (θ y) v)
      = fun p : E × Velocity => A p.1 * exp (-(b p.1 * ∑ i, (p.2 i - u p.1 i) ^ 2)) := by
    funext p
    simp only [uncurry, maxwellian, radiusSq, Pi.sub_apply, hAdef, hbdef]
    congr 2
    ring
  have hsnd : ∀ i : Fin 3, ContDiff ℝ 1 fun p : E × Velocity => p.2 i := fun i =>
    contDiff_pi.1 contDiff_snd i
  have hC : ContDiff ℝ 1 (uncurry fun y v => maxwellian (n y) (u y) (θ y) v) := by
    rw [hform]
    exact (hA.comp contDiff_fst).mul (((hb.comp contDiff_fst).mul
      (ContDiff.sum fun i _ => ((hsnd i).sub ((hui i).comp contDiff_fst)).pow 2)).neg.exp)
  refine ⟨hC, fun y₀ => ?_⟩
  -- one bound for all the quantities that depend on `y`
  obtain ⟨F, hF⟩ : ∃ F : E → ℝ, F = fun y => |A y| + b y + ‖fderiv ℝ A y‖ + ‖fderiv ℝ b y‖
      + ∑ i, (|u y i| + ‖fderiv ℝ (fun z => u z i) y‖) := ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [hF]
    exact ((((hA.continuous.abs.add hb.continuous).add
      (hA.continuous_fderiv one_ne_zero).norm).add (hb.continuous_fderiv one_ne_zero).norm).add
      (continuous_finsetSum _ fun i _ => (hui i).continuous.abs.add
        ((hui i).continuous_fderiv one_ne_zero).norm))
  obtain ⟨M, hM⟩ : ∃ M, M = F y₀ + 1 := ⟨_, rfl⟩
  have hsum0 : ∀ y, 0 ≤ ∑ i, (|u y i| + ‖fderiv ℝ (fun z => u z i) y‖) := fun y =>
    Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (norm_nonneg _)
  have hF0 : ∀ y, 0 ≤ F y := fun y => by
    rw [hF]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (hb0 y).le)
      (norm_nonneg _)) (norm_nonneg _)) (hsum0 y)
  have hM0 : 0 ≤ M := hM ▸ add_nonneg (hF0 y₀) zero_le_one
  obtain ⟨β, hβ⟩ : ∃ β, β = b y₀ / 2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := hβ ▸ half_pos (hb0 y₀)
  have hlow : ∀ᶠ y in 𝓝 y₀, β ≤ b y :=
    (hb.continuous.tendsto y₀).eventually_const_le (hβ ▸ half_lt_self (hb0 y₀))
  have hbound : ∀ᶠ y in 𝓝 y₀, F y ≤ M :=
    (hFc.tendsto y₀).eventually_le_const (hM ▸ lt_add_one _)
  obtain ⟨D, _, hD⟩ := one_add_pow_mul_exp_neg_le 1 (show 0 < β / 2 by positivity)
  have hK0 := derivConst_nonneg hM0
  refine ⟨(derivConst M + M) * exp (β * (3 * M ^ 2)) * D, β / 2 / 2, by positivity, ?_⟩
  filter_upwards [hbound, hlow] with y hy hyb v
  have h1 := hsum0 y
  have h2 := (hb0 y).le
  have h3 := abs_nonneg (A y)
  have h4 := norm_nonneg (fderiv ℝ A y)
  have h5 := norm_nonneg (fderiv ℝ b y)
  have hyF : |A y| + b y + ‖fderiv ℝ A y‖ + ‖fderiv ℝ b y‖
      + ∑ i, (|u y i| + ‖fderiv ℝ (fun z => u z i) y‖) ≤ M := by
    rw [hF] at hy
    exact hy
  have hu1 : ∀ i, |u y i| + ‖fderiv ℝ (fun z => u z i) y‖
      ≤ ∑ i, (|u y i| + ‖fderiv ℝ (fun z => u z i) y‖) := fun i =>
    Finset.single_le_sum
      (f := fun j => |u y j| + ‖fderiv ℝ (fun z => u z j) y‖)
      (fun j _ => add_nonneg (abs_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
  have hAM : |A y| ≤ M := by linarith only [hyF, h1, h2, h4, h5]
  have huM : ∀ i, |u y i| ≤ M := fun i => by
    linarith only [hyF, hu1 i, h2, h3, h4, h5, norm_nonneg (fderiv ℝ (fun z => u z i) y)]
  have hder := norm_fderiv_gauss_le (A := A) (b := b) (u := u) (y := y) (v := v) (M := M)
    (hA.differentiable one_ne_zero y) (hb.differentiable one_ne_zero y)
    (fun i => (hui i).differentiable one_ne_zero y) h2 hAM
    (by linarith only [hyF, h1, h3, h4, h5]) (by linarith only [hyF, h1, h2, h3, h5])
    (by linarith only [hyF, h1, h2, h3, h4]) huM
    (fun i => by linarith only [hyF, hu1 i, h2, h3, h4, h5, abs_nonneg (u y i)])
  have hr := radiusSq_nonneg v
  have hSlow : radiusSq v / 2 - 3 * M ^ 2 ≤ ∑ i, (v i - u y i) ^ 2 := by
    have h : radiusSq v / 2 - ∑ i, u y i ^ 2 ≤ ∑ i, (v i - u y i) ^ 2 := by
      simp only [radiusSq, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith only [sq_nonneg (v i - 2 * u y i)]
    have husq : ∑ i, u y i ^ 2 ≤ 3 * M ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ => M ^ 2) fun i _ => ?_).trans_eq (by simp)
      exact sq_le_sq' (abs_le.1 (huM i)).1 (abs_le.1 (huM i)).2
    linarith only [h, husq]
  have hE : exp (-(b y * ∑ i, (v i - u y i) ^ 2))
      ≤ exp (β * (3 * M ^ 2)) * exp (-(β / 2) * radiusSq v) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have h6 : β * ∑ i, (v i - u y i) ^ 2 ≤ b y * ∑ i, (v i - u y i) ^ 2 :=
      mul_le_mul_of_nonneg_right hyb (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h7 := mul_le_mul_of_nonneg_left hSlow hβ0.le
    linear_combination h6 + h7
  have hPD : (1 + radiusSq v) * exp (-(b y * ∑ i, (v i - u y i) ^ 2))
      ≤ exp (β * (3 * M ^ 2)) * D * exp (-(β / 2 / 2) * radiusSq v) := by
    refine (mul_le_mul_of_nonneg_left hE (one_add_radiusSq_pos v).le).trans ?_
    have h := mul_le_mul_of_nonneg_left (hD _ hr) (exp_pos (β * (3 * M ^ 2))).le
    rw [pow_one] at h
    exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))
  have hfinal : ∀ c : ℝ, 0 ≤ c → c ≤ derivConst M + M →
      c * ((1 + radiusSq v) * exp (-(b y * ∑ i, (v i - u y i) ^ 2)))
        ≤ (derivConst M + M) * exp (β * (3 * M ^ 2)) * D * exp (-(β / 2 / 2) * radiusSq v) := by
    intro c _ hc
    refine (mul_le_mul hc hPD (mul_nonneg (one_add_radiusSq_pos v).le (exp_pos _).le)
      (add_nonneg hK0 hM0)).trans_eq (by ring)
  have hval : |maxwellian (n y) (u y) (θ y) v|
      ≤ M * ((1 + radiusSq v) * exp (-(b y * ∑ i, (v i - u y i) ^ 2))) := by
    have h : maxwellian (n y) (u y) (θ y) v
        = A y * exp (-(b y * ∑ i, (v i - u y i) ^ 2)) := congrFun hform (y, v)
    rw [h, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul hAM (le_mul_of_one_le_left (exp_pos _).le (one_le_one_add_radiusSq v))
      (exp_pos _).le hM0
  refine ⟨hval.trans (hfinal M hM0 (le_add_of_nonneg_left hK0)), ?_⟩
  rw [hform]
  exact hder.trans (hfinal _ hK0 (le_add_of_nonneg_right hM0))

end Fields

end PhysicsMath.StatisticalMechanics.KineticTheory
