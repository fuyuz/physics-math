module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relativistic strings: the action of Nambu and Goto

A string is a worldsheet `X = (t, x(t, σ))` in flat spacetime, with `c = 1`. The action is
`-μ ∫ √((Ẋ·X')² - Ẋ² X'²) dt dσ`, with `Ẋ·Ẋ` in the signature `(+,-,-,-)`. In the gauge
`ẋ·x' = 0`, `ẋ² + x'² = 1` the momenta of the action are `μ ẋ` and `-μ x'`, so the Euler–Lagrange
expression is `μ (ẍ - x'')`: the string moves according to the wave equation. Its energy per unit of
`σ` is `μ`. The general solution is `x = (a(σ - t) + b(σ + t))/2` with `|a'| = |b'| = 1`, and the
two conditions of the gauge hold at all times if they hold at one time.

The space in which the string moves is any complete real inner product space.

The action for any parameters of the surface and any metric, and the strings of string theory,
are in `ClassicalFieldTheory/RelativisticStrings/`.

## Physical assumptions
The action of Nambu and Goto is an input that describes the system: a string whose thickness is
neglected, with the tension equal to the energy per length (see `Vortices/Stress.lean`). Gravity
and the interaction of parts of the string with each other are neglected.

## Main definitions
- `ngLagrangian μ v w`: the Lagrangian as a function of `ẋ` and `x'`
- `eulerLagrange μ x`
- `IsStringMotion x`: the wave equation and the gauge conditions
- `leftRight a b`: the motion `(a(σ - t) + b(σ + t))/2`

## Main results
- `hasFDerivAt_ngLagrangian_velocity`, `hasFDerivAt_ngLagrangian_slope`: the momenta
- `eulerLagrange_eq`: the Euler–Lagrange expression is `μ (ẍ - x'')`
- `energy_density_eq`: the energy per unit of `σ` is `μ`
- `isStringMotion_iff`: the general solution
- `IsStringMotion.of_initial`: the gauge conditions are preserved

## Not covered
The variational principle with variations of compact support (only the Euler–Lagrange expression is
computed), points where `x' = 0`, where the Lagrangian is not differentiable, and the existence of
the gauge for a given worldsheet.

## References
- P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic
  string*, Nucl. Phys. B **56**, 109 (1973), doi 10.1016/0550-3213(73)90223-X
-/

@[expose] public section

open Real InnerProductSpace
open scoped ContDiff

namespace PhysicsMath.Relativity.CosmicStrings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : ℝ} {v w : E} {x : ℝ → ℝ → E}

/-- Minkowski's product `a⁰ b⁰ - a·b` of two vectors of spacetime. -/
noncomputable def minkowskiInner (a b : ℝ × E) : ℝ := a.1 * b.1 - ⟪a.2, b.2⟫_ℝ

/-- The **Lagrangian of Nambu and Goto** `-μ √((Ẋ·X')² - Ẋ² X'²)` for `Ẋ = (1, v)` and
`X' = (0, w)`. -/
noncomputable def ngLagrangian (μ : ℝ) (v w : E) : ℝ :=
  -μ * √(minkowskiInner (1, v) (0, w) ^ 2
    - minkowskiInner (1, v) (1, v) * minkowskiInner (0, w) (0, w))

theorem ngLagrangian_eq (μ : ℝ) (v w : E) :
    ngLagrangian μ v w = -μ * √(⟪v, w⟫_ℝ ^ 2 + (1 - ‖v‖ ^ 2) * ‖w‖ ^ 2) := by
  simp only [ngLagrangian, minkowskiInner, real_inner_self_eq_norm_sq]
  ring_nf

/-- The velocity `ẋ`. -/
noncomputable def velocity (x : ℝ → ℝ → E) (t σ : ℝ) : E := deriv (fun s => x s σ) t

/-- The tangent `x'`. -/
noncomputable def slope (x : ℝ → ℝ → E) (t σ : ℝ) : E := deriv (x t) σ

/-- **The momentum conjugate to `ẋ`** is `μ ẋ` in the gauge. -/
theorem hasFDerivAt_ngLagrangian_velocity (h0 : ⟪v, w⟫_ℝ = 0) (h1 : ‖v‖ ^ 2 + ‖w‖ ^ 2 = 1)
    (hw : w ≠ 0) :
    HasFDerivAt (fun v => ngLagrangian μ v w) (μ • innerSL ℝ v) v := by
  have hw0 : 0 < ‖w‖ ^ 2 := by positivity
  have e1 : 1 - ‖v‖ ^ 2 = ‖w‖ ^ 2 := by linarith
  have hf : ⟪v, w⟫_ℝ ^ 2 + (1 - ‖v‖ ^ 2) * ‖w‖ ^ 2 = (‖w‖ ^ 2) ^ 2 := by
    rw [h0, e1]
    ring
  have hi : HasFDerivAt (fun v : E => ⟪v, w⟫_ℝ) (innerSL ℝ w) v := by
    have e : (fun v : E => ⟪v, w⟫_ℝ) = innerSL ℝ w := funext fun v => real_inner_comm _ _
    rw [e]
    exact (innerSL ℝ w).hasFDerivAt
  have hd := (hi.pow 2).add (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_sub 1).mul_const
    (‖w‖ ^ 2))
  have h := (hd.sqrt (by
    change ⟪v, w⟫_ℝ ^ 2 + (1 - ‖v‖ ^ 2) * ‖w‖ ^ 2 ≠ 0
    rw [hf]
    positivity)).const_mul (-μ)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => ngLagrangian_eq μ u w)
  refine ContinuousLinearMap.ext fun u => ?_
  have hs : √(⟪v, w⟫_ℝ ^ 2 + (1 - ‖v‖ ^ 2) * ‖w‖ ^ 2) = ‖w‖ ^ 2 := by
    rw [hf, sqrt_sq hw0.le]
  simp only [Pi.add_apply, _root_.smul_apply, _root_.add_apply, _root_.neg_apply,
    innerSL_apply_apply, smul_eq_mul, h0]
  have := (norm_pos_iff.2 hw).ne'
  simp
  left
  rw [e1, sqrt_sq (norm_nonneg w)]
  field_simp

/-- **The momentum conjugate to `x'`** is `-μ x'` in the gauge. -/
theorem hasFDerivAt_ngLagrangian_slope (h0 : ⟪v, w⟫_ℝ = 0) (h1 : ‖v‖ ^ 2 + ‖w‖ ^ 2 = 1)
    (hw : w ≠ 0) :
    HasFDerivAt (fun w => ngLagrangian μ v w) (-μ • innerSL ℝ w) w := by
  have hw0 : 0 < ‖w‖ ^ 2 := by positivity
  have e1 : 1 - ‖v‖ ^ 2 = ‖w‖ ^ 2 := by linarith
  have hf : ⟪v, w⟫_ℝ ^ 2 + (1 - ‖v‖ ^ 2) * ‖w‖ ^ 2 = (‖w‖ ^ 2) ^ 2 := by
    rw [h0, e1]
    ring
  have hd := (((innerSL ℝ v).hasFDerivAt (x := w)).pow 2).add
    ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (1 - ‖v‖ ^ 2))
  have h := (hd.sqrt (by
    change ⟪v, w⟫_ℝ ^ 2 + (1 - ‖v‖ ^ 2) * ‖w‖ ^ 2 ≠ 0
    rw [hf]
    positivity)).const_mul (-μ)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => ngLagrangian_eq μ v u)
  refine ContinuousLinearMap.ext fun u => ?_
  have hs : √(⟪v, w⟫_ℝ ^ 2 + (1 - ‖v‖ ^ 2) * ‖w‖ ^ 2) = ‖w‖ ^ 2 := by
    rw [hf, sqrt_sq hw0.le]
  simp only [Pi.add_apply, innerSL_apply_apply, _root_.smul_apply, _root_.add_apply,
    smul_eq_mul, h0, e1]
  have := (norm_pos_iff.2 hw).ne'
  simp
  field_simp
  exact Or.inl trivial

/-- **The energy** `ẋ·∂L/∂ẋ - L` per unit of `σ` is `μ`: the total energy is `μ ∫ dσ`. -/
theorem energy_density_eq (h0 : ⟪v, w⟫_ℝ = 0) (h1 : ‖v‖ ^ 2 + ‖w‖ ^ 2 = 1) (hw : w ≠ 0) :
    fderiv ℝ (fun v => ngLagrangian μ v w) v v - ngLagrangian μ v w = μ := by
  have e1 : 1 - ‖v‖ ^ 2 = ‖w‖ ^ 2 := by linarith
  have hs : √(⟪v, w⟫_ℝ ^ 2 + (1 - ‖v‖ ^ 2) * ‖w‖ ^ 2) = ‖w‖ ^ 2 := by
    rw [h0, e1, zero_pow two_ne_zero, zero_add, ← sq, sqrt_sq (sq_nonneg _)]
  rw [(hasFDerivAt_ngLagrangian_velocity h0 h1 hw).fderiv, ngLagrangian_eq, hs,
    _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  linear_combination μ * h1

/-- The **Euler–Lagrange expression** `∂_t (∂L/∂ẋ) + ∂_σ (∂L/∂x')` of a worldsheet, as a linear
form on the space. -/
noncomputable def eulerLagrange (μ : ℝ) (x : ℝ → ℝ → E) (t σ : ℝ) : E →L[ℝ] ℝ :=
  deriv (fun s => fderiv ℝ (fun v => ngLagrangian μ v (slope x s σ)) (velocity x s σ)) t
    + deriv (fun τ => fderiv ℝ (fun w => ngLagrangian μ (velocity x t τ) w) (slope x t τ)) σ

/-! ### The wave equation -/

private theorem hasDerivAt_fst {x : ℝ → ℝ → E} (h : Differentiable ℝ (Function.uncurry x))
    (t σ : ℝ) :
      HasDerivAt (fun s => x s σ) (fderiv ℝ (Function.uncurry x) (t, σ) (1, 0)) t := by
  have h2 : HasDerivAt (fun s => (s, σ)) ((1, 0) : ℝ × ℝ) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t σ)
  exact (h (t, σ)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, σ)) t h2

private theorem hasDerivAt_snd {x : ℝ → ℝ → E} (h : Differentiable ℝ (Function.uncurry x))
    (t σ : ℝ) :
    HasDerivAt (x t) (fderiv ℝ (Function.uncurry x) (t, σ) (0, 1)) σ := by
  have h2 : HasDerivAt (fun τ => (t, τ)) ((0, 1) : ℝ × ℝ) σ :=
    (hasDerivAt_const σ t).prodMk (hasDerivAt_id σ)
  exact (h (t, σ)).hasFDerivAt.comp_hasDerivAt (f := fun τ => (t, τ)) σ h2

/-- The velocity as a partial derivative of the worldsheet. -/
theorem velocity_eq_fderiv (h : ContDiff ℝ 2 (Function.uncurry x)) (t σ : ℝ) :
    velocity x t σ = fderiv ℝ (Function.uncurry x) (t, σ) (1, 0) :=
  (hasDerivAt_fst (h.differentiable two_ne_zero) t σ).deriv

/-- The tangent as a partial derivative of the worldsheet. -/
theorem slope_eq_fderiv (h : ContDiff ℝ 2 (Function.uncurry x)) (t σ : ℝ) :
    slope x t σ = fderiv ℝ (Function.uncurry x) (t, σ) (0, 1) :=
  (hasDerivAt_snd (h.differentiable two_ne_zero) t σ).deriv

/-- The derivative of a first derivative of `x` along a curve. -/
private theorem hasDerivAt_fderiv_along (h : ContDiff ℝ 2 (Function.uncurry x)) {γ : ℝ → ℝ × ℝ}
    {γ' : ℝ × ℝ} {s : ℝ} (hγ : HasDerivAt γ γ' s) (e : ℝ × ℝ) :
    HasDerivAt (fun s => fderiv ℝ (Function.uncurry x) (γ s) e)
      (fderiv ℝ (fderiv ℝ (Function.uncurry x)) (γ s) γ' e) s := by
  have hd : Differentiable ℝ (fderiv ℝ (Function.uncurry x)) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  exact (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp_hasDerivAt s
    ((hd (γ s)).hasFDerivAt.comp_hasDerivAt s hγ)

private theorem hasDerivAt_velocity (h : ContDiff ℝ 2 (Function.uncurry x)) (t σ : ℝ) :
    HasDerivAt (fun s => velocity x s σ)
      (fderiv ℝ (fderiv ℝ (Function.uncurry x)) (t, σ) (1, 0) (1, 0)) t := by
  simp only [velocity_eq_fderiv h]
  have h2 : HasDerivAt (fun s => (s, σ)) ((1, 0) : ℝ × ℝ) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t σ)
  exact hasDerivAt_fderiv_along h h2 _

private theorem hasDerivAt_slope (h : ContDiff ℝ 2 (Function.uncurry x)) (t σ : ℝ) :
    HasDerivAt (slope x t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry x)) (t, σ) (0, 1) (0, 1)) σ := by
  have e : slope x t = fun σ => fderiv ℝ (Function.uncurry x) (t, σ) (0, 1) :=
    funext (slope_eq_fderiv h t)
  rw [e]
  have h2 : HasDerivAt (fun τ => (t, τ)) ((0, 1) : ℝ × ℝ) σ :=
    (hasDerivAt_const σ t).prodMk (hasDerivAt_id σ)
  exact hasDerivAt_fderiv_along h h2 _

/-- **In the gauge the Euler–Lagrange expression is `μ (ẍ - x'')`.** -/
theorem eulerLagrange_eq (hx : ContDiff ℝ 2 (Function.uncurry x))
    (h0 : ∀ t σ, ⟪velocity x t σ, slope x t σ⟫_ℝ = 0)
    (h1 : ∀ t σ, ‖velocity x t σ‖ ^ 2 + ‖slope x t σ‖ ^ 2 = 1) (hw : ∀ t σ, slope x t σ ≠ 0)
    (t σ : ℝ) :
    eulerLagrange μ x t σ
      = μ • innerSL ℝ (deriv (fun s => velocity x s σ) t - deriv (slope x t) σ) := by
  have e1 : (fun s => fderiv ℝ (fun v => ngLagrangian μ v (slope x s σ)) (velocity x s σ))
      = fun s => μ • innerSL ℝ (velocity x s σ) := funext fun s =>
    (hasFDerivAt_ngLagrangian_velocity (h0 s σ) (h1 s σ) (hw s σ)).fderiv
  have e2 : (fun τ => fderiv ℝ (fun w => ngLagrangian μ (velocity x t τ) w) (slope x t τ))
      = fun τ => -μ • innerSL ℝ (slope x t τ) := funext fun τ =>
    (hasFDerivAt_ngLagrangian_slope (h0 t τ) (h1 t τ) (hw t τ)).fderiv
  have d1 := ((innerSL ℝ (E := E)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_velocity hx t σ).differentiableAt.hasDerivAt).const_smul μ
  have d2 := ((innerSL ℝ (E := E)).hasFDerivAt.comp_hasDerivAt σ
    (hasDerivAt_slope hx t σ).differentiableAt.hasDerivAt).const_smul (-μ)
  have d1' : deriv (fun s => μ • innerSL ℝ (velocity x s σ)) t
      = μ • innerSL ℝ (deriv (fun s => velocity x s σ) t) := d1.deriv
  have d2' : deriv (fun τ => -μ • innerSL ℝ (slope x t τ)) σ
      = -μ • innerSL ℝ (deriv (slope x t) σ) := d2.deriv
  rw [eulerLagrange, e1, e2, d1', d2', map_sub, smul_sub, neg_smul, sub_eq_add_neg]

/-- A **motion of a string** in the gauge: the wave equation and the two conditions
`ẋ·x' = 0`, `ẋ² + x'² = 1`. -/
structure IsStringMotion (x : ℝ → ℝ → E) : Prop where
  contDiff : ContDiff ℝ 2 (Function.uncurry x)
  wave : ∀ t σ, deriv (fun s => velocity x s σ) t = deriv (slope x t) σ
  orthogonal : ∀ t σ, ⟪velocity x t σ, slope x t σ⟫_ℝ = 0
  normalized : ∀ t σ, ‖velocity x t σ‖ ^ 2 + ‖slope x t σ‖ ^ 2 = 1

/-- The motion `(a(σ - t) + b(σ + t))/2`. -/
noncomputable def leftRight (a b : ℝ → E) (t σ : ℝ) : E := (2 : ℝ)⁻¹ • (a (σ - t) + b (σ + t))

section LeftRight

variable {a b : ℝ → E}

theorem contDiff_leftRight (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 2 (Function.uncurry (leftRight a b)) :=
  ((ha.comp (contDiff_snd.sub contDiff_fst)).add
    (hb.comp (contDiff_snd.add contDiff_fst))).const_smul (2 : ℝ)⁻¹

theorem velocity_leftRight (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (t σ : ℝ) :
    velocity (leftRight a b) t σ = (2 : ℝ)⁻¹ • (deriv b (σ + t) - deriv a (σ - t)) := by
  have h1 := (ha (σ - t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_sub σ)
  have h2 := (hb (σ + t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_add σ)
  refine (((h1.add h2).const_smul (2 : ℝ)⁻¹).congr_deriv ?_).deriv
  rw [neg_one_smul, one_smul, neg_add_eq_sub]

theorem slope_leftRight (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (t σ : ℝ) :
    slope (leftRight a b) t σ = (2 : ℝ)⁻¹ • (deriv a (σ - t) + deriv b (σ + t)) := by
  have h1 := (ha (σ - t)).hasDerivAt.scomp σ ((hasDerivAt_id σ).sub_const t)
  have h2 := (hb (σ + t)).hasDerivAt.scomp σ ((hasDerivAt_id σ).add_const t)
  refine (((h1.add h2).const_smul (2 : ℝ)⁻¹).congr_deriv ?_).deriv
  rw [one_smul, one_smul]

/-- `‖ẋ‖² + ‖x'‖² = (‖a'‖² + ‖b'‖²)/2` and `4 ẋ·x' = ‖b'‖² - ‖a'‖²`. -/
private theorem gauge_leftRight (p q : E) :
    ⟪(2 : ℝ)⁻¹ • (q - p), (2 : ℝ)⁻¹ • (p + q)⟫_ℝ = (‖q‖ ^ 2 - ‖p‖ ^ 2) / 4 ∧
      ‖(2 : ℝ)⁻¹ • (q - p)‖ ^ 2 + ‖(2 : ℝ)⁻¹ • (p + q)‖ ^ 2 = (‖p‖ ^ 2 + ‖q‖ ^ 2) / 2 := by
  constructor
  · rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm p q]
    ring
  · rw [norm_smul, norm_smul, mul_pow, mul_pow, norm_sub_sq_real, norm_add_sq_real,
      real_inner_comm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    ring

/-- **`(a(σ - t) + b(σ + t))/2` with `|a'| = |b'| = 1` is a motion of a string.** -/
theorem isStringMotion_leftRight (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (ha1 : ∀ u, ‖deriv a u‖ = 1) (hb1 : ∀ u, ‖deriv b u‖ = 1) :
    IsStringMotion (leftRight a b) := by
  have had := ha.differentiable two_ne_zero
  have hbd := hb.differentiable two_ne_zero
  have ha' := ha.differentiable_deriv_two
  have hb' := hb.differentiable_deriv_two
  refine ⟨contDiff_leftRight ha hb, fun t σ => ?_, fun t σ => ?_, fun t σ => ?_⟩
  · have e1 : (fun s => velocity (leftRight a b) s σ)
        = fun s => (2 : ℝ)⁻¹ • (deriv b (σ + s) - deriv a (σ - s)) :=
      funext fun s => velocity_leftRight had hbd s σ
    have e2 : slope (leftRight a b) t = fun τ => (2 : ℝ)⁻¹ • (deriv a (τ - t) + deriv b (τ + t)) :=
      funext fun τ => slope_leftRight had hbd t τ
    have h1 := (((hb' (σ + t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_add σ)).sub
      ((ha' (σ - t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_sub σ))).const_smul (2 : ℝ)⁻¹
    have h2 := (((ha' (σ - t)).hasDerivAt.scomp σ ((hasDerivAt_id σ).sub_const t)).add
      ((hb' (σ + t)).hasDerivAt.scomp σ ((hasDerivAt_id σ).add_const t))).const_smul (2 : ℝ)⁻¹
    rw [e1, e2]
    refine h1.deriv.trans (Eq.trans ?_ h2.deriv.symm)
    simp only [one_smul, neg_one_smul, sub_neg_eq_add, add_comm]
  · rw [velocity_leftRight had hbd, slope_leftRight had hbd, (gauge_leftRight _ _).1, ha1, hb1,
      sub_self, zero_div]
  · rw [velocity_leftRight had hbd, slope_leftRight had hbd, (gauge_leftRight _ _).2, ha1, hb1]
    norm_num

end LeftRight

/-- For a solution of the wave equation the derivatives along the two characteristic directions
`(1, c)`, `c = ±1`, are transported along the characteristics. -/
private theorem fderiv_characteristic (hx : ContDiff ℝ 2 (Function.uncurry x))
    (hw : ∀ t σ, deriv (fun s => velocity x s σ) t = deriv (slope x t) σ) {c : ℝ} (hc : c ^ 2 = 1)
    (t σ : ℝ) :
    fderiv ℝ (Function.uncurry x) (t, σ) (1, c)
      = fderiv ℝ (Function.uncurry x) (0, σ + c * t) (1, c) := by
  set f := Function.uncurry x with hf
  set D2 := fderiv ℝ (fderiv ℝ f) with hD2
  have hsymm : ∀ p (u v : ℝ × ℝ), D2 p u v = D2 p v u := fun p u v =>
    hx.contDiffAt.isSymmSndFDerivAt (by simp) u v
  have hww : ∀ p : ℝ × ℝ, D2 p (1, 0) (1, 0) = D2 p (0, 1) (0, 1) := fun p => by
    have h := hw p.1 p.2
    rw [(hasDerivAt_velocity hx _ _).deriv, (hasDerivAt_slope hx _ _).deriv] at h
    exact h
  have hd : ∀ s : ℝ, HasDerivAt (fun s => fderiv ℝ f (s, σ + c * t - c * s) (1, c)) 0 s := by
    intro s
    have hl : HasDerivAt (fun s : ℝ => σ + c * t - c * s) (-c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).const_sub (σ + c * t)
    have hγ : HasDerivAt (fun s : ℝ => ((s, σ + c * t - c * s) : ℝ × ℝ)) (1, -c) s :=
      (hasDerivAt_id s).prodMk hl
    refine (hasDerivAt_fderiv_along hx hγ (1, c)).congr_deriv ?_
    have e1 : ((1, c) : ℝ × ℝ) = (1, 0) + c • (0, 1) := by ext <;> simp
    have e2 : ((1, -c) : ℝ × ℝ) = (1, 0) - c • (0, 1) := by ext <;> simp
    have hcc : c * c = 1 := by rw [← sq, hc]
    rw [← hf, ← hD2, e1, e2]
    simp only [map_add, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply]
    rw [hww, hsymm _ (0, 1) (1, 0), smul_sub, smul_smul, hcc, one_smul]
    abel
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa using h

/-- **The solution of the wave equation** with the data at `t = 0`: a solution is
`(a(σ - t) + b(σ + t))/2` with `a' = x' - ẋ` and `b' = x' + ẋ` at `t = 0`. -/
private theorem exists_leftRight [CompleteSpace E] (hx : ContDiff ℝ 2 (Function.uncurry x))
    (hw : ∀ t σ, deriv (fun s => velocity x s σ) t = deriv (slope x t) σ) :
    ∃ a b : ℝ → E, ContDiff ℝ 2 a ∧ ContDiff ℝ 2 b ∧ x = leftRight a b ∧
      (∀ σ, deriv a σ = slope x 0 σ - velocity x 0 σ) ∧
      ∀ σ, deriv b σ = slope x 0 σ + velocity x 0 σ := by
  set f := Function.uncurry x with hf
  have hdf := hx.differentiable two_ne_zero
  have hv0 : ContDiff ℝ 1 fun σ => velocity x 0 σ := by
    simp only [velocity_eq_fderiv hx]
    exact (ContinuousLinearMap.apply ℝ E (1, 0)).contDiff.comp
      ((hx.fderiv_right (m := 1) (by norm_num)).comp (contDiff_const.prodMk contDiff_id))
  have hx0 : ContDiff ℝ 2 (x 0) := hx.comp (contDiff_const.prodMk contDiff_id)
  set V : ℝ → E := fun σ => ∫ s in (0)..σ, velocity x 0 s with hV
  have hVd : ∀ σ, HasDerivAt V (velocity x 0 σ) σ := fun σ =>
    (hv0.continuous.integral_hasStrictDerivAt 0 σ).hasDerivAt
  have hV2 : ContDiff ℝ 2 V := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    have e : deriv V = fun σ => velocity x 0 σ := funext fun σ => (hVd σ).deriv
    exact ⟨fun σ => (hVd σ).differentiableAt, by simp, e ▸ hv0⟩
  set a : ℝ → E := fun σ => x 0 σ - V σ with ha
  set b : ℝ → E := fun σ => x 0 σ + V σ with hb
  have hx0d : ∀ σ, HasDerivAt (x 0) (slope x 0 σ) σ := fun σ =>
    (hx0.differentiable two_ne_zero σ).hasDerivAt
  have had : ∀ σ, HasDerivAt a (slope x 0 σ - velocity x 0 σ) σ := fun σ => (hx0d σ).sub (hVd σ)
  have hbd : ∀ σ, HasDerivAt b (slope x 0 σ + velocity x 0 σ) σ := fun σ => (hx0d σ).add (hVd σ)
  refine ⟨a, b, hx0.sub hV2, hx0.add hV2, ?_, fun σ => (had σ).deriv, fun σ => (hbd σ).deriv⟩
  funext t σ
  have hd : ∀ t, HasDerivAt (fun t => x t σ - leftRight a b t σ) 0 t := by
    intro t
    have h1 := hasDerivAt_fst hdf t σ
    have h2 := (((had (σ - t)).scomp t ((hasDerivAt_id t).const_sub σ)).add
      ((hbd (σ + t)).scomp t ((hasDerivAt_id t).const_add σ))).const_smul (2 : ℝ)⁻¹
    refine (h1.sub h2).congr_deriv ?_
    have p := fderiv_characteristic hx hw (one_pow 2) t σ
    have m := fderiv_characteristic hx hw neg_one_sq t σ
    rw [one_mul] at p
    rw [neg_one_mul, ← sub_eq_add_neg] at m
    have e1 : ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) := by ext <;> simp
    have e2 : ((1, -1) : ℝ × ℝ) = (1, 0) - (0, 1) := by ext <;> simp
    rw [e1, map_add, map_add, ← velocity_eq_fderiv hx, ← slope_eq_fderiv hx,
      ← velocity_eq_fderiv hx, ← slope_eq_fderiv hx] at p
    rw [e2, map_sub, map_sub, ← velocity_eq_fderiv hx, ← slope_eq_fderiv hx,
      ← velocity_eq_fderiv hx, ← slope_eq_fderiv hx] at m
    rw [← hf, ← velocity_eq_fderiv hx, neg_one_smul, one_smul, sub_eq_zero]
    have e3 : -(slope x 0 (σ - t) - velocity x 0 (σ - t))
        + (slope x 0 (σ + t) + velocity x 0 (σ + t)) = (2 : ℝ) • velocity x t σ := by
      rw [neg_sub, add_comm (slope x 0 (σ + t)), ← p, ← m, two_smul]
      abel
    rw [e3, inv_smul_smul₀ two_ne_zero]
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  have h0 : x 0 σ - leftRight a b 0 σ = 0 := by
    rw [sub_eq_zero]
    simp only [leftRight, sub_zero, add_zero, ha, hb]
    rw [sub_add_add_cancel, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
  rw [h0, sub_eq_zero] at h
  exact h

/-- **The gauge conditions are preserved**: a solution of the wave equation that satisfies them at
`t = 0` satisfies them at all times. -/
theorem IsStringMotion.of_initial [CompleteSpace E] (hx : ContDiff ℝ 2 (Function.uncurry x))
    (hw : ∀ t σ, deriv (fun s => velocity x s σ) t = deriv (slope x t) σ)
    (h0 : ∀ σ, ⟪velocity x 0 σ, slope x 0 σ⟫_ℝ = 0)
    (h1 : ∀ σ, ‖velocity x 0 σ‖ ^ 2 + ‖slope x 0 σ‖ ^ 2 = 1) : IsStringMotion x := by
  obtain ⟨a, b, ha, hb, he, had, hbd⟩ := exists_leftRight hx hw
  have key : ∀ σ, ‖slope x 0 σ - velocity x 0 σ‖ = 1 ∧ ‖slope x 0 σ + velocity x 0 σ‖ = 1 := by
    intro σ
    have h := h0 σ
    rw [real_inner_comm] at h
    constructor <;> refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    · rw [norm_sub_sq_real, h]
      linear_combination h1 σ
    · rw [norm_add_sq_real, h]
      linear_combination h1 σ
  rw [he]
  exact isStringMotion_leftRight ha hb (fun u => by rw [had]; exact (key u).1)
    fun u => by rw [hbd]; exact (key u).2

/-- **The general motion of a string** is `(a(σ - t) + b(σ + t))/2` with `|a'| = |b'| = 1`. -/
theorem isStringMotion_iff [CompleteSpace E] :
    IsStringMotion x ↔ ∃ a b : ℝ → E, ContDiff ℝ 2 a ∧ ContDiff ℝ 2 b ∧ (∀ u, ‖deriv a u‖ = 1) ∧
      (∀ u, ‖deriv b u‖ = 1) ∧ x = leftRight a b := by
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, he, had, hbd⟩ := exists_leftRight h.contDiff h.wave
    have key : ∀ σ, ‖slope x 0 σ - velocity x 0 σ‖ = 1 ∧ ‖slope x 0 σ + velocity x 0 σ‖ = 1 := by
      intro σ
      have h0 := h.orthogonal 0 σ
      rw [real_inner_comm] at h0
      constructor <;> refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      · rw [norm_sub_sq_real, h0]
        linear_combination h.normalized 0 σ
      · rw [norm_add_sq_real, h0]
        linear_combination h.normalized 0 σ
    exact ⟨a, b, ha, hb, fun u => by rw [had]; exact (key u).1,
      fun u => by rw [hbd]; exact (key u).2, he⟩
  · rintro ⟨a, b, ha, hb, ha1, hb1, rfl⟩
    exact isStringMotion_leftRight ha hb ha1 hb1

end PhysicsMath.Relativity.CosmicStrings
