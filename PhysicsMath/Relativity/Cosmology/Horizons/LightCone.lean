module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.PrimitiveAlongCurve
public import PhysicsMath.Relativity.Cosmology.FLRW

/-!
# The light cone of a Friedmann–Lemaître–Robertson–Walker spacetime

Along every causal curve towards the future the comoving distance changes by at most the conformal
time `∫ dx⁰/a`: radially `|∫ dr/√(1 - k r²)| ≤ ∫ dx⁰/a`, and for a flat universe the Euclidean
comoving distance `‖Δx‖ ≤ ∫ dx⁰/a`. Hence two events at the time `t` that are farther apart than
twice the conformal time since `t_e` cannot both have been reached from one event at `t_e`.

The curve may have any parameter. A causal curve towards the future has `g(v, v) ≥ 0` and
`v⁰ ≥ 0`.

## Physical assumptions
- Signals move on causal curves: matter and light do not move faster than light.

## Inputs
The symmetric form of the metric (`flrwMetric`). No field equation is used.

## Main definitions
- `IsFutureCausalOn`
- `comovingPosition`: Cartesian comoving coordinates, for `k = 0`

## Main results
- `abs_radial_distance_le`, `radial_null_distance_eq`
- `norm_comovingPosition_sub_le`
- `norm_sub_le_two_mul_of_common_event`: the horizon problem

## Not covered
Curves through the origin or the axis, where the coordinates are singular.

## References
- R. M. Wald, *General Relativity*, §5.3
- A. H. Guth, *Inflationary universe: A possible solution to the horizon and flatness problems*,
  Phys. Rev. D 23, 347 (1981)
-/

@[expose] public section

open scoped Matrix
open Set Real MeasureTheory PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.Cosmology

variable {a : ScaleFactor} {k : ℝ} {x v : ℝ → Fin 4 → ℝ} {l₁ l₂ : ℝ}

/-- The curve `x` with velocity `v` is **causal and future directed** on `s`: it stays in the
chart, `g(v, v) ≥ 0` and `v⁰ ≥ 0`. -/
def IsFutureCausalOn (a : ScaleFactor) (k : ℝ) (x v : ℝ → Fin 4 → ℝ) (s : Set ℝ) : Prop :=
  ∀ l ∈ s, x l ∈ flrwDomain a k ∧ HasDerivAt x (v l) l ∧
    0 ≤ v l ⬝ᵥ ((flrwMetric a k).toFun (x l) *ᵥ v l) ∧ 0 ≤ v l 0

/-- The causal condition in components: the spatial speed is at most `v⁰`. -/
theorem IsFutureCausalOn.speed_le {s : Set ℝ} (h : IsFutureCausalOn a k x v s) {l : ℝ}
    (hl : l ∈ s) :
    a.toFun (x l 0) ^ 2 * (v l 1 ^ 2 / (1 - k * x l 1 ^ 2) + x l 1 ^ 2 * v l 2 ^ 2
      + x l 1 ^ 2 * sin (x l 2) ^ 2 * v l 3 ^ 2) ≤ v l 0 ^ 2 := by
  have h2 := (h l hl).2.2.1
  have hg : (flrwMetric a k).toFun (x l)
      = Matrix.diagonal fun i => flrwDiagonal a k i (x l) := rfl
  rw [hg] at h2
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, flrwDiagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
  rw [div_eq_mul_inv]
  linear_combination h2

private theorem continuousOn_coord (h : IsFutureCausalOn a k x v (Icc l₁ l₂)) (i : Fin 4) :
    ContinuousOn (fun l => x l i) (Icc l₁ l₂) := fun l hl =>
  (hasDerivAt_pi.1 (h l hl).2.1 i).continuousAt.continuousWithinAt

private theorem continuousOn_inv_scale (a : ScaleFactor) :
    ContinuousOn (fun t => (a.toFun t)⁻¹) a.times :=
  a.smooth.continuousOn.inv₀ fun _ ht => a.ne_zero ht

/-- The conformal time along the curve, `d/dl ∫^{x⁰(l)} dx⁰/a = v⁰/a`. -/
private theorem hasDerivAt_conformalTime (h : IsFutureCausalOn a k x v (Icc l₁ l₂)) (hl₁ : l₁ ≤ l₂)
    {l : ℝ} (hl : l ∈ Icc l₁ l₂) :
    HasDerivAt (fun l => ∫ t in x l₁ 0..x l 0, (a.toFun t)⁻¹) ((a.toFun (x l 0))⁻¹ * v l 0) l :=
  hasDerivAt_integral_along (u := fun l => x l 0) a.isOpen_times (continuousOn_inv_scale a)
    (continuousOn_coord h 0) (fun m hm => (h m hm).1.1) (left_mem_Icc.2 hl₁) hl
    (hasDerivAt_pi.1 (h l hl).2.1 0)

/-- **The light cone, radially**: along a causal curve the comoving radial distance changes by at
most the conformal time, `|∫ dr/√(1 - k r²)| ≤ ∫ dx⁰/a`. -/
theorem abs_radial_distance_le (h : IsFutureCausalOn a k x v (Icc l₁ l₂)) (hl : l₁ ≤ l₂) :
    |∫ r in x l₁ 1..x l₂ 1, (√(1 - k * r ^ 2))⁻¹| ≤ ∫ t in x l₁ 0..x l₂ 0, (a.toFun t)⁻¹ := by
  set U : Set ℝ := {r | 0 < 1 - k * r ^ 2} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hf : ContinuousOn (fun r => (√(1 - k * r ^ 2))⁻¹) U :=
    (Continuous.continuousOn (by fun_prop)).inv₀ fun r hr => (sqrt_pos.2 hr).ne'
  set T : ℝ → ℝ := fun l => ∫ t in x l₁ 0..x l 0, (a.toFun t)⁻¹ with hT
  set R : ℝ → ℝ := fun l => ∫ r in x l₁ 1..x l 1, (√(1 - k * r ^ 2))⁻¹ with hR
  have hTd : ∀ l ∈ Icc l₁ l₂, HasDerivAt T ((a.toFun (x l 0))⁻¹ * v l 0) l :=
    fun l hl' => hasDerivAt_conformalTime h hl hl'
  have hRd : ∀ l ∈ Icc l₁ l₂, HasDerivAt R ((√(1 - k * x l 1 ^ 2))⁻¹ * v l 1) l := fun l hl' =>
    hasDerivAt_integral_along (u := fun l => x l 1) hUo hf (continuousOn_coord h 1)
      (fun m hm => (h m hm).1.2.2.1) (left_mem_Icc.2 hl) hl' (hasDerivAt_pi.1 (h l hl').2.1 1)
  -- the pointwise inequality
  have hle : ∀ l ∈ Icc l₁ l₂,
      |(√(1 - k * x l 1 ^ 2))⁻¹ * v l 1| ≤ (a.toFun (x l 0))⁻¹ * v l 0 := fun l hl' => by
    have hw : 0 < 1 - k * x l 1 ^ 2 := (h l hl').1.2.2.1
    have ha := a.pos _ (h l hl').1.1
    have hv := (h l hl').2.2.2
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (inv_nonneg.2 ha.le) hv)
    rw [mul_pow, mul_pow, inv_pow, inv_pow, sq_sqrt hw.le, ← div_eq_inv_mul, ← div_eq_inv_mul,
      le_div_iff₀ (pow_pos ha 2)]
    refine le_trans ?_ (h.speed_le hl')
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have mono : ∀ c : ℝ, |c| ≤ 1 → MonotoneOn (fun l => T l - c * R l) (Icc l₁ l₂) := fun c hc => by
    have hd : ∀ l ∈ Icc l₁ l₂, HasDerivAt (fun l => T l - c * R l)
        ((a.toFun (x l 0))⁻¹ * v l 0 - c * ((√(1 - k * x l 1 ^ 2))⁻¹ * v l 1)) l :=
      fun l hl' => (hTd l hl').fun_sub ((hRd l hl').const_mul c)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun l hl' => (hd l hl').continuousAt.continuousWithinAt)
      (fun l hl' => (hd l (interior_subset hl')).hasDerivWithinAt) fun l hl' => ?_
    refine sub_nonneg.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hle l (interior_subset hl'))
  have hT0 : T l₁ = 0 := intervalIntegral.integral_same
  have hR0 : R l₁ = 0 := intervalIntegral.integral_same
  have h1 := mono 1 (by simp) (left_mem_Icc.2 hl) (right_mem_Icc.2 hl) hl
  have h2 := mono (-1) (by simp) (left_mem_Icc.2 hl) (right_mem_Icc.2 hl) hl
  simp only [hT0, hR0] at h1 h2
  change |R l₂| ≤ T l₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Radial light saturates the bound**: along a radial null curve towards the future, outward
(`c = 1`) or inward (`c = -1`), the comoving radial distance equals the conformal time. -/
theorem radial_null_distance_eq (h : IsFutureCausalOn a k x v (Icc l₁ l₂)) (hl : l₁ ≤ l₂) {c : ℝ}
    (hc : c ^ 2 = 1) (hdir : ∀ l ∈ Icc l₁ l₂, 0 ≤ c * v l 1)
    (hrad : ∀ l ∈ Icc l₁ l₂, v l 2 = 0 ∧ v l 3 = 0)
    (hnull : ∀ l ∈ Icc l₁ l₂, v l ⬝ᵥ ((flrwMetric a k).toFun (x l) *ᵥ v l) = 0) :
    c * ∫ r in x l₁ 1..x l₂ 1, (√(1 - k * r ^ 2))⁻¹ = ∫ t in x l₁ 0..x l₂ 0, (a.toFun t)⁻¹ := by
  set U : Set ℝ := {r | 0 < 1 - k * r ^ 2} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hf : ContinuousOn (fun r => (√(1 - k * r ^ 2))⁻¹) U :=
    (Continuous.continuousOn (by fun_prop)).inv₀ fun r hr => (sqrt_pos.2 hr).ne'
  set G : ℝ → ℝ := fun l => (∫ t in x l₁ 0..x l 0, (a.toFun t)⁻¹)
    - c * ∫ r in x l₁ 1..x l 1, (√(1 - k * r ^ 2))⁻¹ with hG
  have hGd : ∀ l ∈ Icc l₁ l₂, HasDerivAt G 0 l := fun l hl' => by
    have hR := hasDerivAt_integral_along (u := fun l => x l 1) hUo hf (continuousOn_coord h 1)
      (fun m hm => (h m hm).1.2.2.1) (left_mem_Icc.2 hl) hl' (hasDerivAt_pi.1 (h l hl').2.1 1)
    refine ((hasDerivAt_conformalTime h hl hl').fun_sub (hR.const_mul c)).congr_deriv ?_
    have hw : 0 < 1 - k * x l 1 ^ 2 := (h l hl').1.2.2.1
    have ha := a.pos _ (h l hl').1.1
    have h2 := hnull l hl'
    have hg : (flrwMetric a k).toFun (x l)
        = Matrix.diagonal fun i => flrwDiagonal a k i (x l) := rfl
    rw [hg] at h2
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, flrwDiagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, (hrad l hl').1,
      (hrad l hl').2, mul_zero, add_zero] at h2
    have hsq : ((√(1 - k * x l 1 ^ 2))⁻¹ * (c * v l 1)) ^ 2
        = ((a.toFun (x l 0))⁻¹ * v l 0) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, sq_sqrt hw.le, hc, one_mul]
      have := hw.ne'
      have := ha.ne'
      field_simp
      field_simp at h2
      linear_combination -h2
    have h3 := (sq_eq_sq₀ (mul_nonneg (inv_nonneg.2 (sqrt_nonneg _)) (hdir l hl'))
      (mul_nonneg (inv_nonneg.2 ha.le) (h l hl').2.2.2)).1 hsq
    rw [← h3]
    ring
  have h0 : G l₁ = 0 := by
    simp only [hG, intervalIntegral.integral_same, mul_zero, sub_zero]
  have hconst := constant_of_has_deriv_right_zero
    (fun l hl' => (hGd l hl').continuousAt.continuousWithinAt)
    (fun l hl' => (hGd l (Ico_subset_Icc_self hl')).hasDerivWithinAt) l₂ (right_mem_Icc.2 hl)
  rw [h0] at hconst
  simp only [hG] at hconst
  linarith

/-! ### The flat universe in Cartesian coordinates -/

/-- The comoving position `r (sin θ cos φ, sin θ sin φ, cos θ)` of an event of a flat universe. -/
noncomputable def comovingPosition (y : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[y 1 * sin (y 2) * cos (y 3), y 1 * sin (y 2) * sin (y 3), y 1 * cos (y 2)]

private theorem exists_hasDerivAt_comovingPosition {l : ℝ} {w : Fin 4 → ℝ}
    (h : HasDerivAt x w l) :
    ∃ X' : EuclideanSpace ℝ (Fin 3), HasDerivAt (fun l => comovingPosition (x l)) X' l ∧
      ‖X'‖ ^ 2 = w 1 ^ 2 + x l 1 ^ 2 * w 2 ^ 2 + x l 1 ^ 2 * sin (x l 2) ^ 2 * w 3 ^ 2 := by
  have h1 := hasDerivAt_pi.1 h 1
  have h2 := hasDerivAt_pi.1 h 2
  have h3 := hasDerivAt_pi.1 h 3
  set D : Fin 3 → ℝ :=
    ![(w 1 * sin (x l 2) + x l 1 * (cos (x l 2) * w 2)) * cos (x l 3)
        + x l 1 * sin (x l 2) * (-sin (x l 3) * w 3),
      (w 1 * sin (x l 2) + x l 1 * (cos (x l 2) * w 2)) * sin (x l 3)
        + x l 1 * sin (x l 2) * (cos (x l 3) * w 3),
      w 1 * cos (x l 2) + x l 1 * (-sin (x l 2) * w 2)] with hD
  have hpi : HasDerivAt (fun l => ![x l 1 * sin (x l 2) * cos (x l 3),
      x l 1 * sin (x l 2) * sin (x l 3), x l 1 * cos (x l 2)]) D l := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact (h1.fun_mul h2.sin).fun_mul h3.cos
    · exact (h1.fun_mul h2.sin).fun_mul h3.sin
    · exact h1.fun_mul h2.cos
  refine ⟨WithLp.toLp 2 D,
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt l hpi,
    ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [hD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    ((w 1 * sin (x l 2) + x l 1 * (cos (x l 2) * w 2)) ^ 2
        + (x l 1 * sin (x l 2) * w 3) ^ 2) * sin_sq_add_cos_sq (x l 3)
      + (w 1 ^ 2 + x l 1 ^ 2 * w 2 ^ 2) * sin_sq_add_cos_sq (x l 2)

/-- **The light cone of a flat universe**: along a causal curve the Euclidean comoving distance is
at most the conformal time, `‖Δx‖ ≤ ∫ dx⁰/a`. -/
theorem norm_comovingPosition_sub_le (h : IsFutureCausalOn a 0 x v (Icc l₁ l₂)) (hl : l₁ ≤ l₂) :
    ‖comovingPosition (x l₂) - comovingPosition (x l₁)‖
      ≤ ∫ t in x l₁ 0..x l₂ 0, (a.toFun t)⁻¹ := by
  choose! X' hX' hn using fun l (hl' : l ∈ Icc l₁ l₂) =>
    exists_hasDerivAt_comovingPosition (h l hl').2.1
  have hTd := fun l (hl' : l ∈ Icc l₁ l₂) => hasDerivAt_conformalTime h hl hl'
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun l => comovingPosition (x l) - comovingPosition (x l₁)) (f' := X')
    (B := fun l => ∫ t in x l₁ 0..x l 0, (a.toFun t)⁻¹)
    (B' := fun l => (a.toFun (x l 0))⁻¹ * v l 0)
    (fun l hl' => ((hX' l hl').sub_const _).continuousAt.continuousWithinAt)
    (fun l hl' => ((hX' l (Ico_subset_Icc_self hl')).sub_const _).hasDerivWithinAt)
    (by rw [sub_self, norm_zero, intervalIntegral.integral_same])
    (fun l hl' => (hTd l hl').continuousAt.continuousWithinAt)
    (fun l hl' => (hTd l (Ico_subset_Icc_self hl')).hasDerivWithinAt)
    (fun l hl' => ?_) (right_mem_Icc.2 hl)
  have hl'' := Ico_subset_Icc_self hl'
  have ha := a.pos _ (h l hl'').1.1
  refine le_of_sq_le_sq ?_ (mul_nonneg (inv_nonneg.2 ha.le) (h l hl'').2.2.2)
  rw [hn l hl'', mul_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos ha 2), mul_comm]
  have h2 := h.speed_le hl''
  rwa [zero_mul, sub_zero, div_one] at h2

/-- **The horizon problem**: if two causal curves of a flat universe start at one event at the time
`t_e` and arrive at the time `t`, their comoving distance then is at most `2 ∫_{t_e}^t dx⁰/a`. -/
theorem norm_sub_le_two_mul_of_common_event {y w : ℝ → Fin 4 → ℝ} {m₁ m₂ te t : ℝ}
    (hx : IsFutureCausalOn a 0 x v (Icc l₁ l₂)) (hy : IsFutureCausalOn a 0 y w (Icc m₁ m₂))
    (hl : l₁ ≤ l₂) (hm : m₁ ≤ m₂) (hstart : x l₁ = y m₁) (hte : x l₁ 0 = te)
    (hxt : x l₂ 0 = t) (hyt : y m₂ 0 = t) :
    ‖comovingPosition (x l₂) - comovingPosition (y m₂)‖ ≤ 2 * ∫ s in te..t, (a.toFun s)⁻¹ := by
  have h1 := norm_comovingPosition_sub_le hx hl
  have h2 := norm_comovingPosition_sub_le hy hm
  rw [← hstart, hte, hyt, norm_sub_rev] at h2
  rw [hte, hxt] at h1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (comovingPosition (x l₁)) _).trans ?_
  rw [two_mul]
  exact add_le_add h1 h2

end PhysicsMath.Relativity.Cosmology
