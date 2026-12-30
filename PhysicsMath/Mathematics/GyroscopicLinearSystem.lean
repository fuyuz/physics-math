module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A linear system with a gyroscopic term

The system `x'' - 2y' = a x + b y`, `y'' + 2x' = b x + c y` has the characteristic polynomial
`λ⁴ + (4 - a - c) λ² + (ac - b²)`.

## Main definitions
- `IsGyroscopicMotion`

## Main results
- `IsGyroscopicMotion.bounded`: if `λ²` has two different negative values, every solution is
  bounded
- `exists_unbounded_of_root`: a root with positive real part gives an unbounded solution
- `exists_unbounded_of_double_root`: so does a double root `λ = iω ≠ 0`
-/

@[expose] public section

open Real Filter Topology

namespace PhysicsMath.Mathematics

/-- A solution of `x'' - 2y' = a x + b y`, `y'' + 2x' = b x + c y` with velocity `(u, v)`. -/
structure IsGyroscopicMotion (a b c : ℝ) (x y u v : ℝ → ℝ) : Prop where
  /-- `u` is the derivative of `x`. -/
  hasDerivAt_x : ∀ t, HasDerivAt x (u t) t
  /-- `v` is the derivative of `y`. -/
  hasDerivAt_y : ∀ t, HasDerivAt y (v t) t
  /-- The first equation. -/
  hasDerivAt_u : ∀ t, HasDerivAt u (2 * v t + a * x t + b * y t) t
  /-- The second equation. -/
  hasDerivAt_v : ∀ t, HasDerivAt v (-(2 * u t) + b * x t + c * y t) t

/-- The solution which rests at zero. -/
theorem isGyroscopicMotion_zero (a b c : ℝ) : IsGyroscopicMotion a b c 0 0 0 0 := by
  constructor <;> intro t <;> simp

/-- A solution of `z'' + k z = 0` with `k > 0` is bounded. -/
private theorem bounded_oscillation {k : ℝ} (hk : 0 < k) {z w : ℝ → ℝ}
    (hz : ∀ t, HasDerivAt z (w t) t) (hw : ∀ t, HasDerivAt w (-(k * z t)) t) :
    ∃ M, ∀ t, |z t| ≤ M := by
  have h : ∀ t, HasDerivAt (fun s => w s ^ 2 + k * z s ^ 2) 0 t := fun t => by
    refine (((hw t).pow 2).add (((hz t).pow 2).const_mul k)).congr_deriv ?_
    push_cast
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv)
  refine ⟨√((w 0 ^ 2 + k * z 0 ^ 2) / k), fun t => abs_le_sqrt ?_⟩
  rw [le_div_iff₀ hk, ← hc t 0, mul_comm]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- A function which solves `(D² + k₁)(D² + k₂) z = 0` with different `k₁, k₂ > 0` is bounded. -/
private theorem bounded_of_fourth_order {k₁ k₂ : ℝ} (h1 : 0 < k₁) (h2 : 0 < k₂) (hne : k₁ ≠ k₂)
    {z₀ z₁ z₂ z₃ : ℝ → ℝ} (d0 : ∀ t, HasDerivAt z₀ (z₁ t) t) (d1 : ∀ t, HasDerivAt z₁ (z₂ t) t)
    (d2 : ∀ t, HasDerivAt z₂ (z₃ t) t)
    (d3 : ∀ t, HasDerivAt z₃ (-((k₁ + k₂) * z₂ t) - k₁ * k₂ * z₀ t) t) :
    ∃ M, ∀ t, |z₀ t| ≤ M := by
  have key : ∀ k l : ℝ, 0 < l → k + l = k₁ + k₂ → k * l = k₁ * k₂ →
      ∃ M, ∀ t, |z₂ t + k * z₀ t| ≤ M := fun k l hl hs hp => by
    refine bounded_oscillation hl (w := fun t => z₃ t + k * z₁ t)
      (fun t => (d2 t).add ((d0 t).const_mul k)) fun t => ?_
    refine ((d3 t).add ((d1 t).const_mul k)).congr_deriv ?_
    rw [← hs, ← hp]
    ring
  obtain ⟨M, hM⟩ := key k₁ k₂ h2 rfl rfl
  obtain ⟨N, hN⟩ := key k₂ k₁ h1 (add_comm _ _) (mul_comm _ _)
  have hd : 0 < |k₁ - k₂| := abs_pos.2 (sub_ne_zero.2 hne)
  refine ⟨(M + N) / |k₁ - k₂|, fun t => ?_⟩
  rw [le_div_iff₀ hd, ← abs_mul,
    show z₀ t * (k₁ - k₂) = (z₂ t + k₁ * z₀ t) - (z₂ t + k₂ * z₀ t) by ring]
  exact (abs_sub _ _).trans (add_le_add (hM t) (hN t))

/-- **Stability**: if the characteristic polynomial is `(λ² + k₁)(λ² + k₂)` with different
positive `k₁, k₂`, then every solution is bounded. -/
theorem IsGyroscopicMotion.bounded {a b c k₁ k₂ : ℝ} {x y u v : ℝ → ℝ}
    (h : IsGyroscopicMotion a b c x y u v) (h1 : 0 < k₁) (h2 : 0 < k₂) (hne : k₁ ≠ k₂)
    (hs : k₁ + k₂ = 4 - a - c) (hp : k₁ * k₂ = a * c - b ^ 2) :
    ∃ M, ∀ t, |x t| ≤ M ∧ |y t| ≤ M := by
  obtain ⟨hx, hy, hu, hv⟩ := h
  have hX : ∃ M, ∀ t, |x t| ≤ M := by
    refine bounded_of_fourth_order h1 h2 hne hx hu
      (z₃ := fun t => (a - 4) * u t + b * v t + 2 * b * x t + 2 * c * y t)
      (fun t => ?_) fun t => ?_
    · refine ((((hv t).const_mul 2).add ((hx t).const_mul a)).add
        ((hy t).const_mul b)).congr_deriv ?_
      ring
    · refine (((((hu t).const_mul (a - 4)).add ((hv t).const_mul b)).add
        ((hx t).const_mul (2 * b))).add ((hy t).const_mul (2 * c))).congr_deriv ?_
      rw [hs, hp]
      ring
  have hY : ∃ M, ∀ t, |y t| ≤ M := by
    refine bounded_of_fourth_order h1 h2 hne hy hv
      (z₃ := fun t => (c - 4) * v t + b * u t - 2 * b * y t - 2 * a * x t)
      (fun t => ?_) fun t => ?_
    · refine ((((hu t).const_mul 2).neg.add ((hx t).const_mul b)).add
        ((hy t).const_mul c)).congr_deriv ?_
      ring
    · refine (((((hv t).const_mul (c - 4)).add ((hu t).const_mul b)).sub
        ((hy t).const_mul (2 * b))).sub ((hx t).const_mul (2 * a))).congr_deriv ?_
      rw [hs, hp]
      ring
  obtain ⟨M, hM⟩ := hX
  obtain ⟨N, hN⟩ := hY
  exact ⟨max M N, fun t => ⟨(hM t).trans (le_max_left _ _), (hN t).trans (le_max_right _ _)⟩⟩

/-! ### Unbounded solutions -/

private theorem hasDerivAt_affine_exp (P Q l : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (P + s * Q) * Complex.exp (l * s))
      ((Q + l * P + t * (l * Q)) * Complex.exp (l * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h2 := (h1.const_mul l).cexp
  refine (((h1.mul_const Q).const_add P).mul h2).congr_deriv ?_
  ring

/-- Real or imaginary part of a complex solution `(P + tQ) e^{λt}`. -/
private theorem isGyroscopicMotion_part (L : ℂ →L[ℝ] ℝ) {a b c : ℝ} {l P Q R S : ℂ}
    (hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z)
    (e1 : (l ^ 2 - a) * Q = (2 * l + b) * S)
    (e2 : (l ^ 2 - c) * S = (b - 2 * l) * Q)
    (e3 : (l ^ 2 - a) * P + 2 * l * Q = (2 * l + b) * R + 2 * S)
    (e4 : (l ^ 2 - c) * R + 2 * l * S = (b - 2 * l) * P - 2 * Q) :
    IsGyroscopicMotion a b c
      (fun t => L ((P + t * Q) * Complex.exp (l * t)))
      (fun t => L ((R + t * S) * Complex.exp (l * t)))
      (fun t => L ((Q + l * P + t * (l * Q)) * Complex.exp (l * t)))
      (fun t => L ((S + l * R + t * (l * S)) * Complex.exp (l * t))) := by
  have d : ∀ (P Q : ℂ) (t : ℝ), HasDerivAt (fun s : ℝ => L ((P + s * Q) * Complex.exp (l * s)))
      (L ((Q + l * P + t * (l * Q)) * Complex.exp (l * t))) t := fun P Q t =>
    L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_affine_exp P Q l t)
  refine ⟨d P Q, d R S, fun t => ?_, fun t => ?_⟩
  · refine (d (Q + l * P) (l * Q) t).congr_deriv ?_
    simp only [← hL, ← map_add]
    congr 1
    push_cast
    linear_combination (Complex.exp (l * t)) * e3 + (t * Complex.exp (l * t)) * e1
  · refine (d (S + l * R) (l * S) t).congr_deriv ?_
    rw [show -(2 * L ((Q + l * P + t * (l * Q)) * Complex.exp (l * t)))
      = L (((-2 : ℝ) : ℂ) * ((Q + l * P + t * (l * Q)) * Complex.exp (l * t))) by
        rw [hL, neg_mul], ← hL b, ← hL c, ← map_add, ← map_add]
    congr 1
    push_cast
    linear_combination (Complex.exp (l * t)) * e4 + (t * Complex.exp (l * t)) * e2

/-- If `(P + tQ) e^{λt}` is not bounded for `t ≥ 0`, its real or imaginary part gives an unbounded
solution. -/
private theorem exists_unbounded {a b c : ℝ} {l P Q R S : ℂ}
    (e1 : (l ^ 2 - a) * Q = (2 * l + b) * S)
    (e2 : (l ^ 2 - c) * S = (b - 2 * l) * Q)
    (e3 : (l ^ 2 - a) * P + 2 * l * Q = (2 * l + b) * R + 2 * S)
    (e4 : (l ^ 2 - c) * R + 2 * l * S = (b - 2 * l) * P - 2 * Q)
    (hu : Tendsto (fun t : ℝ => ‖(P + t * Q) * Complex.exp (l * t)‖) atTop atTop) :
    ∃ x y u v, IsGyroscopicMotion a b c x y u v ∧ ¬∃ M, ∀ t, 0 ≤ t → |x t| ≤ M := by
  have h1 := isGyroscopicMotion_part Complex.reCLM (fun r z => by simp) e1 e2 e3 e4
  have h2 := isGyroscopicMotion_part Complex.imCLM (fun r z => by simp) e1 e2 e3 e4
  by_contra h
  push Not at h
  obtain ⟨M, hM⟩ := h _ _ _ _ h1
  obtain ⟨N, hN⟩ := h _ _ _ _ h2
  obtain ⟨t, ht, ht0⟩ := ((hu.eventually_gt_atTop (M + N)).and (eventually_ge_atTop 0)).exists
  refine ht.not_ge ((Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_))
  · simpa only [Complex.reCLM_apply] using hM t ht0
  · simpa only [Complex.imCLM_apply] using hN t ht0

/-- **Instability**: a root of the characteristic polynomial with positive real part gives an
unbounded solution. -/
theorem exists_unbounded_of_root {a b c : ℝ} {l : ℂ}
    (hl : l ^ 4 + (4 - a - c) * l ^ 2 + (a * c - b ^ 2) = 0) (hre : 0 < l.re)
    (h0 : 2 * l + b ≠ 0) :
    ∃ x y u v, IsGyroscopicMotion a b c x y u v ∧ ¬∃ M, ∀ t, 0 ≤ t → |x t| ≤ M := by
  refine exists_unbounded (l := l) (P := 2 * l + b) (Q := 0) (R := l ^ 2 - a) (S := 0)
    (by ring) (by ring) (by ring) ?_ ?_
  · linear_combination hl
  · have e : ∀ t : ℝ, ‖(2 * l + b + t * 0) * Complex.exp (l * t)‖
        = ‖2 * l + b‖ * Real.exp (l.re * t) := fun t => by
      rw [mul_zero, add_zero, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
    simp only [e]
    exact (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hre)).const_mul_atTop
      (norm_pos_iff.2 h0)

/-- **Instability at a double root** `λ = iω`: the amplitude grows like `t`. -/
theorem exists_unbounded_of_double_root {a b c ω : ℝ} (hω : ω ≠ 0)
    (hl : (Complex.I * ω) ^ 4 + (4 - a - c) * (Complex.I * ω) ^ 2 + (a * c - b ^ 2) = 0)
    (hd : 4 * (Complex.I * ω) ^ 3 + 2 * (4 - a - c) * (Complex.I * ω) = 0) :
    ∃ x y u v, IsGyroscopicMotion a b c x y u v ∧ ¬∃ M, ∀ t, 0 ≤ t → |x t| ≤ M := by
  set l := Complex.I * (ω : ℂ) with hlω
  refine exists_unbounded (l := l) (P := 2) (Q := 2 * l + b) (R := 2 * l) (S := l ^ 2 - a)
    (by ring) ?_ (by ring) ?_ ?_
  · linear_combination hl
  · linear_combination hd
  · have h0 : 0 < ‖2 * l + b‖ := norm_pos_iff.2 fun h => hω <| by
      simpa [hlω] using congrArg Complex.im h
    have e : ∀ t : ℝ, ‖Complex.exp (l * t)‖ = 1 := fun t => by
      rw [Complex.norm_exp, hlω]
      simp
    refine tendsto_atTop_mono' atTop (f₁ := fun t => ‖2 * l + b‖ * t + -2) ?_
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop h0))
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [norm_mul, e, mul_one]
    have h := norm_sub_le (2 + t * (2 * l + b)) 2
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, norm_of_nonneg ht, RCLike.norm_ofNat,
      mul_comm] at h
    linarith

end PhysicsMath.Mathematics
