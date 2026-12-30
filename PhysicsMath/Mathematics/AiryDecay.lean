module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PhysicsMath.Mathematics.AiryAsymptotics
public import PhysicsMath.Mathematics.SecondOrderLinear

/-!
# The function of Airy on the real line: decay, sign, uniqueness

`airy` is the real part of the function of Airy on the real line, where it is real. It solves
`y'' = x y`, decays faster than every exponential, is positive and decreasing on `[0, ∞)`, and
every solution that tends to zero is a multiple of it. No physical assumption is used.

## Main definitions
- `airy`, `airy'`

## Main results
- `isSecondOrderSolution_airy`
- `tendsto_airy_mul_exp_atTop`, `tendsto_airy'_mul_exp_atTop`: the decay
- `tendsto_airy_atTop_scaled`, `tendsto_airy'_atTop_scaled`: the leading behaviour
- `airy_pos`, `airy'_neg`: the signs on `[0, ∞)`
- `eq_zero_of_decaying`: a decaying solution of `u'' = q u`, `q ≥ 0`, that vanishes at one point
- `eq_airy_of_tendsto_zero`: **the decaying solutions are multiples of `Ai`**

## References
- H. Jeffreys, *On Certain Approximate Solutions of Linear Differential Equations of the Second
  Order*, Proc. Lond. Math. Soc. **s2-23**, 428 (1925)
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real InnerProductSpace

namespace PhysicsMath.Mathematics

/-- The function of Airy on the real line. -/
noncomputable def airy (x : ℝ) : ℝ := (airyAi x).re

/-- Its derivative. -/
noncomputable def airy' (x : ℝ) : ℝ := (airyAiDeriv x).re

theorem airyAi_ofReal (x : ℝ) : airyAi x = airy x :=
  Complex.ext rfl (by rw [airyAi_ofReal_im, ofReal_im])

theorem airyAiDeriv_ofReal (x : ℝ) : airyAiDeriv x = airy' x :=
  Complex.ext rfl (by rw [airyAiDeriv_ofReal_im, ofReal_im])

theorem hasDerivAt_airy (x : ℝ) : HasDerivAt airy (airy' x) x :=
  (hasDerivAt_airyAi x).real_of_complex

theorem hasDerivAt_airy' (x : ℝ) : HasDerivAt airy' (x * airy x) x := by
  refine (hasDerivAt_airyAiDeriv x).real_of_complex.congr_deriv ?_
  rw [airyAi_ofReal, re_ofReal_mul, ofReal_re]

theorem continuous_airy : Continuous airy :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_airy x).continuousAt

theorem continuous_airy' : Continuous airy' :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_airy' x).continuousAt

/-- `Ai'' = x Ai`. -/
theorem isSecondOrderSolution_airy : IsSecondOrderSolution (fun x => x) airy airy' :=
  ⟨hasDerivAt_airy, continuous_airy', ∅, countable_empty, fun x _ => by
    simpa only [smul_eq_mul] using hasDerivAt_airy' x⟩

/-- `x^{1/4} e^{(2/3) x^{3/2}} Ai x → 1/(2√π)`. -/
theorem tendsto_airy_atTop_scaled :
    Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ) * Real.exp (2 / 3 * x ^ (3 / 2 : ℝ)) * airy x)
      atTop (𝓝 (1 / (2 * √π))) := by
  have h := tendsto_airyAi_ray (φ := 0) (neg_lt_zero.2 Real.pi_pos) Real.pi_pos
  have h' : Tendsto (fun x : ℝ => ((x ^ (1 / 4 : ℝ) * Real.exp (2 / 3 * x ^ (3 / 2 : ℝ))
      * airy x : ℝ) : ℂ)) atTop (𝓝 ((1 / (2 * √π) : ℝ) : ℂ)) := by
    have e : ((1 / (2 * √π) : ℝ) : ℂ)
        = exp (-(((0 : ℝ) : ℂ) / 4) * I) / (2 * √π) := by
      rw [ofReal_zero, zero_div, neg_zero, zero_mul, exp_zero]
      push_cast
      rfl
    rw [e]
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    have e32 : (x : ℂ) ^ (3 / 2 : ℂ) = ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [ofReal_cpow hx]
      norm_num
    rw [ofReal_zero, zero_mul, exp_zero, mul_one, e32, airyAi_ofReal]
    push_cast
    ring_nf
  have := (continuous_re.tendsto _).comp h'
  simpa only [Function.comp_def, ofReal_re] using this

/-- `x^{-1/4} e^{(2/3) x^{3/2}} Ai' x → -1/(2√π)`. -/
theorem tendsto_airy'_atTop_scaled :
    Tendsto (fun x : ℝ => (x ^ (1 / 4 : ℝ))⁻¹ * Real.exp (2 / 3 * x ^ (3 / 2 : ℝ)) * airy' x)
      atTop (𝓝 (-(1 / (2 * √π)))) := by
  have h := (tendsto_airyAiDeriv_saddle (c := 1) (by simp)).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))
  have e : -1 * ((2 * π : ℂ)⁻¹ * (π / 1) ^ (1 / 2 : ℂ)) = ((-(1 / (2 * √π)) : ℝ) : ℂ) := by
    have hs : (π : ℂ) ^ (1 / 2 : ℂ) = (√π : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
      norm_num
    have h2 : (√π : ℂ) ^ 2 = π := by
      rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    have h0 : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [div_one, hs]
    push_cast
    field_simp
    linear_combination -h2
  rw [e] at h
  have h' := (continuous_re.tendsto _).comp h
  rw [ofReal_re] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  set q : ℝ := x ^ (1 / 4 : ℝ) with hq
  have hq4 : q ^ 4 = x := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hq6 : q ^ 6 = x ^ (3 / 2 : ℝ) := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have e2 : (q : ℂ)⁻¹ * exp (2 / 3 * (q : ℂ) ^ 6 * 1 ^ 3) * airyAiDeriv ((q : ℂ) ^ 4 * 1 ^ 2)
      = ((q⁻¹ * Real.exp (2 / 3 * q ^ 6) * airy' (q ^ 4) : ℝ) : ℂ) := by
    rw [one_pow, one_pow, mul_one, mul_one, ← ofReal_pow q 4, airyAiDeriv_ofReal]
    push_cast
    rfl
  simp only [Function.comp_def, ← hq]
  rw [e2, ofReal_re, hq4, hq6]

private theorem tendsto_mul_exp_sub_rpow (k : ℝ) :
    Tendsto (fun x : ℝ => x * Real.exp (k * x - 2 / 3 * x ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact mul_nonneg hx (Real.exp_nonneg _)
  filter_upwards [eventually_ge_atTop 0,
    (tendsto_rpow_atTop one_half_pos).eventually_ge_atTop (3 / 2 * (k + 1))] with x hx hk
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hx
  have e : x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hx zero_le_one
      one_half_pos.le, Real.rpow_one]
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hk hx]

/-- A function whose product with `g e^{(2/3) x^{3/2}}`, `0 < g⁻¹ ≤ x`, converges decays faster
than every exponential. -/
private theorem tendsto_mul_exp_of_scaled {f g : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun x => g x * Real.exp (2 / 3 * x ^ (3 / 2 : ℝ)) * f x) atTop (𝓝 L))
    (hg : ∀ x, 1 ≤ x → 0 < g x ∧ (g x)⁻¹ ≤ x) (k : ℝ) :
    Tendsto (fun x => Real.exp (k * x) * f x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x => (g x)⁻¹ * Real.exp (k * x - 2 / 3 * x ^ (3 / 2 : ℝ)))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_mul_exp_sub_rpow k)
    · filter_upwards [eventually_ge_atTop 1] with x hx
      exact mul_nonneg (inv_nonneg.2 (hg x hx).1.le) (Real.exp_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with x hx
      exact mul_le_mul_of_nonneg_right (hg x hx).2 (Real.exp_nonneg _)
  have := h.mul h0
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hne := (hg x hx).1.ne'
  rw [Real.exp_sub]
  field_simp

private theorem one_le_quarter {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ x ^ (1 / 4 : ℝ) ∧ x ^ (1 / 4 : ℝ) ≤ x := by
  refine ⟨Real.one_le_rpow hx (by norm_num), ?_⟩
  calc x ^ (1 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = x := Real.rpow_one x

/-- **`Ai` decays faster than every exponential.** -/
theorem tendsto_airy_mul_exp_atTop (k : ℝ) :
    Tendsto (fun x => Real.exp (k * x) * airy x) atTop (𝓝 0) :=
  tendsto_mul_exp_of_scaled tendsto_airy_atTop_scaled (fun _ hx =>
    ⟨Real.rpow_pos_of_pos (one_pos.trans_le hx) _,
      (inv_le_one_of_one_le₀ (one_le_quarter hx).1).trans hx⟩) k

theorem tendsto_airy'_mul_exp_atTop (k : ℝ) :
    Tendsto (fun x => Real.exp (k * x) * airy' x) atTop (𝓝 0) :=
  tendsto_mul_exp_of_scaled (g := fun x => (x ^ (1 / 4 : ℝ))⁻¹) tendsto_airy'_atTop_scaled
    (fun x hx => ⟨inv_pos.2 (Real.rpow_pos_of_pos (one_pos.trans_le hx) _), by
      rw [inv_inv]
      exact (one_le_quarter hx).2⟩) k

theorem tendsto_airy_atTop : Tendsto airy atTop (𝓝 0) := by
  simpa using tendsto_airy_mul_exp_atTop 0

theorem tendsto_airy'_atTop : Tendsto airy' atTop (𝓝 0) := by
  simpa using tendsto_airy'_mul_exp_atTop 0

theorem eventually_airy_pos : ∀ᶠ x in atTop, 0 < airy x := by
  have h := tendsto_airy_atTop_scaled.eventually_const_lt
    (show (0 : ℝ) < 1 / (2 * √π) by
      have := Real.sqrt_pos.2 Real.pi_pos
      positivity)
  filter_upwards [h, eventually_gt_atTop 0] with x hx h0
  exact pos_of_mul_pos_right hx
    (mul_nonneg (Real.rpow_nonneg h0.le _) (Real.exp_nonneg _))

private theorem airy_mul_airy'_neg {x : ℝ} (hx : 0 ≤ x) : airy x * airy' x < 0 := by
  have d : ∀ t, HasDerivAt (fun t => airy t * airy' t)
      (airy' t * airy' t + airy t * (t * airy t)) t := fun t =>
    (hasDerivAt_airy t).mul (hasDerivAt_airy' t)
  have nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ airy t * (t * airy t) := fun t ht => by
    have := mul_nonneg ht (mul_self_nonneg (airy t))
    linarith [show airy t * (t * airy t) = t * (airy t * airy t) by ring]
  have mono : MonotoneOn (fun t => airy t * airy' t) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_airy.mul continuous_airy').continuousOn
      (fun t _ => (d t).hasDerivWithinAt) fun t ht => by
        rw [interior_Ici] at ht
        exact add_nonneg (mul_self_nonneg _) (nn t ht.le)
  have lim : Tendsto (fun t => airy t * airy' t) atTop (𝓝 0) := by
    simpa using tendsto_airy_atTop.mul tendsto_airy'_atTop
  have le0 : ∀ t, 0 ≤ t → airy t * airy' t ≤ 0 := fun t ht =>
    ge_of_tendsto lim (by
      filter_upwards [eventually_ge_atTop t] with u hu
      exact mono ht (ht.trans hu) hu)
  refine lt_of_le_of_ne (le0 x hx) fun h0 => ?_
  obtain ⟨t, hpos, ht⟩ := (eventually_airy_pos.and (eventually_gt_atTop x)).exists
  have zero : ∀ u, x ≤ u → airy u * airy' u = 0 := fun u hu =>
    le_antisymm (le0 u (hx.trans hu)) (h0.symm.le.trans (mono hx (hx.trans hu) hu))
  have ev : (fun u => airy u * airy' u) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact zero u (le_of_lt hu)
  have der := (d t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ev)
  have h1 : 0 < airy t * (t * airy t) :=
    mul_pos hpos (mul_pos (hx.trans_lt ht) hpos)
  linarith [mul_self_nonneg (airy' t)]

/-- **`Ai > 0` on `[0, ∞)`.** -/
theorem airy_pos {x : ℝ} (hx : 0 ≤ x) : 0 < airy x := by
  obtain ⟨t, hpos, ht⟩ := (eventually_airy_pos.and (eventually_ge_atTop x)).exists
  by_contra h
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc ht continuous_airy.continuousOn
    ⟨not_lt.1 h, hpos.le⟩
  have := airy_mul_airy'_neg (hx.trans hu.1)
  rw [hu0, zero_mul] at this
  exact lt_irrefl _ this

/-- **`Ai' < 0` on `[0, ∞)`.** -/
theorem airy'_neg {x : ℝ} (hx : 0 ≤ x) : airy' x < 0 :=
  neg_of_mul_neg_right (airy_mul_airy'_neg hx) (airy_pos hx).le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A solution of `u'' = q u` with `q ≥ 0` on `[a, ∞)` that vanishes at `a` and tends to zero
vanishes: `‖u‖²` is convex. -/
theorem eq_zero_of_decaying {q : ℝ → ℝ} {u v : ℝ → E} {a : ℝ}
    (hu : ∀ x, a ≤ x → HasDerivAt u (v x) x) (hv : ∀ x, a ≤ x → HasDerivAt v (q x • u x) x)
    (hq : ∀ x, a ≤ x → 0 ≤ q x) (h0 : u a = 0) (hlim : Tendsto u atTop (𝓝 0)) :
    ∀ x, a ≤ x → u x = 0 := by
  set f := fun x => ‖u x‖ ^ 2 with hf
  have df : ∀ x, a ≤ x → HasDerivAt f (2 * ⟪u x, v x⟫_ℝ) x := fun x hx => (hu x hx).norm_sq
  have ddf : ∀ x, a ≤ x → HasDerivAt (fun x => 2 * ⟪u x, v x⟫_ℝ)
      (2 * (⟪u x, q x • u x⟫_ℝ + ⟪v x, v x⟫_ℝ)) x := fun x hx =>
    ((hu x hx).inner ℝ (hv x hx)).const_mul 2
  have mono : MonotoneOn (fun x => 2 * ⟪u x, v x⟫_ℝ) (Ici a) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
      (fun x hx => (ddf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (ddf x (interior_subset hx)).hasDerivWithinAt) fun x hx => by
        rw [real_inner_smul_right]
        exact mul_nonneg zero_le_two (add_nonneg
          (mul_nonneg (hq x (interior_subset hx)) real_inner_self_nonneg)
          real_inner_self_nonneg)
  have conv : ConvexOn ℝ (Ici a) f := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici a)
      (fun x hx => (df x hx).continuousAt.continuousWithinAt)
      (fun x hx => (df x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    refine (mono.mono interior_subset).congr fun x hx => ?_
    exact ((df x (interior_subset hx)).deriv).symm
  have fa : f a = 0 := by simp [hf, h0]
  intro x hx
  have lim : Tendsto f atTop (𝓝 0) := by
    simpa [hf] using hlim.norm.pow 2
  have le : f x ≤ 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_gt_atTop x] with X hX
    have haX : a < X := hx.trans_lt hX
    have hd : 0 < X - a := sub_pos.2 haX
    set t := (x - a) / (X - a) with ht
    have t0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hx) hd.le
    have t1 : t ≤ 1 := (div_le_one hd).2 (sub_le_sub_right hX.le a)
    have e : (1 - t) • a + t • X = x := by
      have h : t * (X - a) = x - a := div_mul_cancel₀ _ hd.ne'
      rw [smul_eq_mul, smul_eq_mul]
      linear_combination h
    have h := conv.2 self_mem_Ici haX.le (sub_nonneg.2 t1) t0 (sub_add_cancel 1 t)
    rw [e, fa, smul_zero, zero_add, smul_eq_mul] at h
    exact h.trans (mul_le_of_le_one_left (sq_nonneg _) t1)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm le (sq_nonneg _)))

/-- **Every solution of `y'' = x y` that tends to zero is a multiple of `Ai`.** -/
theorem eq_airy_of_tendsto_zero [CompleteSpace E] {y z : ℝ → E}
    (h : IsSecondOrderSolution (fun x => x) y z) (hlim : Tendsto y atTop (𝓝 0)) :
    (y = fun x => airy x • (airy 0)⁻¹ • y 0) ∧ z = fun x => airy' x • (airy 0)⁻¹ • y 0 := by
  set c := (airy 0)⁻¹ • y 0 with hc
  have h0 := (airy_pos le_rfl).ne'
  have hA : IsSecondOrderSolution (fun x => x) (fun x => airy x • c) fun x => airy' x • c :=
    isSecondOrderSolution_airy.map ((ContinuousLinearMap.id ℝ ℝ).smulRight c)
  have dz : ∀ x, HasDerivAt z (x • y x) x := fun x => h.hasDerivAt_deriv continuous_id x
  have dA : ∀ x, HasDerivAt (fun x => airy' x • c) (x • airy x • c) x := fun x =>
    hA.hasDerivAt_deriv continuous_id x
  have e0 : y 0 - airy 0 • c = 0 := by
    rw [hc, smul_smul, mul_inv_cancel₀ h0, one_smul, sub_self]
  have zero : ∀ x, 0 ≤ x → y x - airy x • c = 0 :=
    eq_zero_of_decaying (q := fun x => x) (u := fun x => y x - airy x • c)
      (v := fun x => z x - airy' x • c) (fun x _ => (h.hasDerivAt x).sub (hA.hasDerivAt x))
      (fun x _ => by
        rw [smul_sub]
        exact (dz x).sub (dA x))
      (fun _ hx => hx) e0 (by simpa using hlim.sub (tendsto_airy_atTop.smul_const c))
  have v0 : z 1 = airy' 1 • c := by
    have ev : (fun x => y x - airy x • c) =ᶠ[𝓝 1] fun _ => (0 : E) := by
      filter_upwards [Ioi_mem_nhds one_pos] with x hx
      exact zero x (le_of_lt hx)
    have := ((h.hasDerivAt 1).sub (hA.hasDerivAt 1)).unique
      ((hasDerivAt_const (1 : ℝ) (0 : E)).congr_of_eventuallyEq ev)
    exact sub_eq_zero.1 this
  exact h.ext hA (isRegularCoefficient_of_continuous continuous_id) (x₀ := 1)
    (sub_eq_zero.1 (zero 1 zero_le_one)) v0

end PhysicsMath.Mathematics
