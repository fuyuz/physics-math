module

public import PhysicsMath.Mathematics.ConstantCoefficient

/-!
# Dependence of the solutions of `u'' = q u` on the coefficient

Gronwall estimates for real solutions of `u'' = q u` on an interval, and the real forms of the
solutions for a constant coefficient. Pure analysis; no physical assumption is used.

## Main results
- `isSecondOrderSolution_real_cos`, `isSecondOrderSolution_real_cosh`,
  `isSecondOrderSolution_real_affine`: the real solutions for a constant `q`
- `norm_sub_le_gronwallBound_of_shift`: two solutions of `u'' = (W - e) u` with the same initial
  values differ by at most a multiple of `|e₁ - e₂|`
- `continuousOn_secondOrder_shift`: they depend jointly continuously on `e` and `x`
- `norm_le_mul_exp_of_end`: a bound from the values at the right end
-/

@[expose] public section

open Set Real

namespace PhysicsMath.Mathematics

/-- `y cos κ(x-c) + z sin κ(x-c)/κ` solves `u'' = -κ² u`. -/
theorem isSecondOrderSolution_real_cos (c y z : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    IsSecondOrderSolution (fun _ => -κ ^ 2)
      (fun x => y * cos (κ * (x - c)) + z * (sin (κ * (x - c)) / κ))
      fun x => y * -(κ * sin (κ * (x - c))) + z * cos (κ * (x - c)) := by
  simpa only [Complex.reCLM_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    using (isSecondOrderSolution_cos c (y : ℂ) (z : ℂ) hκ).map Complex.reCLM

/-- `y cosh κ(x-c) + z sinh κ(x-c)/κ` solves `u'' = κ² u`. -/
theorem isSecondOrderSolution_real_cosh (c y z : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    IsSecondOrderSolution (fun _ => κ ^ 2)
      (fun x => y * cosh (κ * (x - c)) + z * (sinh (κ * (x - c)) / κ))
      fun x => y * (κ * sinh (κ * (x - c))) + z * cosh (κ * (x - c)) := by
  simpa only [Complex.reCLM_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    using (isSecondOrderSolution_cosh c (y : ℂ) (z : ℂ) hκ).map Complex.reCLM

/-- `y + z (x - c)` solves `u'' = 0`. -/
theorem isSecondOrderSolution_real_affine (c y z : ℝ) :
    IsSecondOrderSolution (fun _ => (0 : ℝ)) (fun x => y + z * (x - c)) fun _ => z := by
  simpa only [Complex.reCLM_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    using (isSecondOrderSolution_affine c (y : ℂ) (z : ℂ)).map Complex.reCLM

variable {W u₁ v₁ u₂ v₂ : ℝ → ℝ} {e₁ e₂ R M B : ℝ}

/-- **Gronwall estimate**: two solutions of `u'' = (W - e) u` for two values of `e` with the same
initial values. Here `|W - e₁| ≤ M` and `|u₂| ≤ B` on `[0, R]`. -/
theorem norm_sub_le_gronwallBound_of_shift
    (h₁ : IsSecondOrderSolution (fun x => W x - e₁) u₁ v₁)
    (h₂ : IsSecondOrderSolution (fun x => W x - e₂) u₂ v₂) (hW : Continuous W)
    (h0 : u₁ 0 = u₂ 0) (h1 : v₁ 0 = v₂ 0) (hM : ∀ x ∈ Icc 0 R, |W x - e₁| ≤ M)
    (hB : ∀ x ∈ Icc 0 R, |u₂ x| ≤ B) :
    ∀ x ∈ Icc 0 R,
      ‖(u₁ x - u₂ x, v₁ x - v₂ x)‖ ≤ gronwallBound 0 (max 1 M) (|e₁ - e₂| * B) x := by
  intro x hx
  have d : ∀ t, HasDerivAt (fun t => (u₁ t - u₂ t, v₁ t - v₂ t))
      (v₁ t - v₂ t, (W t - e₁) * u₁ t - (W t - e₂) * u₂ t) t := fun t =>
    ((h₁.hasDerivAt t).sub (h₂.hasDerivAt t)).prodMk
      ((h₁.hasDerivAt_deriv (hW.sub continuous_const) t).sub
        (h₂.hasDerivAt_deriv (hW.sub continuous_const) t))
  have := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := max 1 M)
    (ε := |e₁ - e₂| * B) (a := 0) (b := R)
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).hasDerivWithinAt)
    (by simp [h0, h1]) (fun t ht => ?_) x hx
  · simpa using this
  have ht' := Ico_subset_Icc_self ht
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB t ht')
  have hK : (0 : ℝ) ≤ max 1 M := zero_le_one.trans (le_max_left _ _)
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Real.norm_eq_abs]
  refine max_le ?_ ?_
  · calc |v₁ t - v₂ t| ≤ max |u₁ t - u₂ t| |v₁ t - v₂ t| := le_max_right _ _
      _ ≤ max 1 M * max |u₁ t - u₂ t| |v₁ t - v₂ t| :=
        le_mul_of_one_le_left (le_max_of_le_left (abs_nonneg _)) (le_max_left _ _)
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hB0)
  · have e : (W t - e₁) * u₁ t - (W t - e₂) * u₂ t
        = (W t - e₁) * (u₁ t - u₂ t) + (e₂ - e₁) * u₂ t := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul ((hM t ht').trans (le_max_right _ _)) (le_max_left _ _) (abs_nonneg _) hK
    · rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hB t ht') (abs_nonneg _)

variable {U V : ℝ → ℝ → ℝ}

/-- The solutions of `u'' = (W - e) u` with fixed initial values are Lipschitz continuous in `e`
on bounded intervals. -/
theorem exists_norm_sub_le_of_shift (hW : Continuous W)
    (h : ∀ e, IsSecondOrderSolution (fun x => W x - e) (U e) (V e)) {y z : ℝ}
    (h0 : ∀ e, U e 0 = y) (h1 : ∀ e, V e 0 = z) (e₀ R : ℝ) :
    ∃ C, ∀ e, |e - e₀| ≤ 1 → ∀ x ∈ Icc 0 R,
      ‖(U e x - U e₀ x, V e x - V e₀ x)‖ ≤ C * |e - e₀| := by
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) R)
    hW.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) R)
    (h e₀).continuous.continuousOn
  set K := max 1 (N + |e₀| + 1) with hK
  have hK0 : K ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hKpos : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨|B| / K * (exp (K * R) - 1), fun e he x hx => ?_⟩
  have hR : 0 ≤ R := hx.1.trans hx.2
  have hbound : ∀ t ∈ Icc 0 R, |W t - e| ≤ N + |e₀| + 1 := fun t ht => by
    have h1 : |W t| ≤ N := hN t ht
    have h2 := abs_sub_abs_le_abs_sub e e₀
    have h3 := abs_sub (W t) e
    linarith
  refine (norm_sub_le_gronwallBound_of_shift (h e) (h e₀) hW (by rw [h0, h0]) (by rw [h1, h1])
    hbound (fun t ht => (hB t ht).trans (le_abs_self B)) x hx).trans ?_
  rw [gronwallBound_of_K_ne_0 hK0]
  simp only [zero_mul, zero_add]
  have hx' : exp (K * x) - 1 ≤ exp (K * R) - 1 :=
    sub_le_sub_right (exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.2 hKpos.le)) 1
  calc |e - e₀| * |B| / K * (exp (K * x) - 1)
      ≤ |e - e₀| * |B| / K * (exp (K * R) - 1) :=
        mul_le_mul_of_nonneg_left hx' (by positivity)
    _ = |B| / K * (exp (K * R) - 1) * |e - e₀| := by ring

/-- **Joint continuity** of the solutions with fixed initial values in the parameter and the
point. -/
theorem continuousOn_secondOrder_shift (hW : Continuous W)
    (h : ∀ e, IsSecondOrderSolution (fun x => W x - e) (U e) (V e)) {y z : ℝ}
    (h0 : ∀ e, U e 0 = y) (h1 : ∀ e, V e 0 = z) {R : ℝ} :
    ContinuousOn (fun p : ℝ × ℝ => (U p.1 p.2, V p.1 p.2)) (univ ×ˢ Icc 0 R) := by
  rintro ⟨e₀, x₀⟩ ⟨-, hx₀⟩
  obtain ⟨C, hC⟩ := exists_norm_sub_le_of_shift hW h h0 h1 e₀ R
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 R
  have hc : Filter.Tendsto (fun p : ℝ × ℝ => (U e₀ p.2, V e₀ p.2))
      (nhdsWithin (e₀, x₀) S) (nhds (U e₀ x₀, V e₀ x₀)) :=
    (((h e₀).continuous.comp continuous_snd).prodMk
      ((h e₀).continuous_deriv.comp continuous_snd)).continuousWithinAt (x := (e₀, x₀))
  have hd : Filter.Tendsto (fun p : ℝ × ℝ => (U p.1 p.2 - U e₀ p.2, V p.1 p.2 - V e₀ p.2))
      (nhdsWithin (e₀, x₀) S) (nhds 0) := by
    have hfst : Filter.Tendsto (fun p : ℝ × ℝ => p.1) (nhdsWithin (e₀, x₀) S) (nhds e₀) :=
      continuous_fst.continuousWithinAt (x := (e₀, x₀))
    refine squeeze_zero_norm' (a := fun p => C * |p.1 - e₀|) ?_ ?_
    · filter_upwards [hfst.eventually (Metric.closedBall_mem_nhds e₀ one_pos),
        self_mem_nhdsWithin] with p hp hpS
      exact hC p.1 (by simpa [Real.dist_eq] using hp) p.2 hpS.2
    · simpa using ((hfst.sub_const e₀).abs.const_mul C)
  have := hd.add hc
  rw [zero_add] at this
  refine this.congr fun p => ?_
  simp

/-- A solution of `u'' = q u` with `|q| ≤ M` on `[0, a]` is controlled by its values at `a`. -/
theorem norm_le_mul_exp_of_end {q u v : ℝ → ℝ} (h : IsSecondOrderSolution q u v)
    (hq : Continuous q) {a M : ℝ} (hM : ∀ x ∈ Icc 0 a, |q x| ≤ M) :
    ∀ x ∈ Icc 0 a, ‖(u x, v x)‖ ≤ ‖(u a, v a)‖ * exp (max 1 M * (a - x)) := by
  intro x hx
  have d : ∀ t, HasDerivAt (fun t => (u (a - t), v (a - t)))
      (-v (a - t), -(q (a - t) * u (a - t))) t := fun t =>
    ((h.hasDerivAt (a - t)).comp_const_sub a t).prodMk
      ((h.hasDerivAt_deriv hq (a - t)).comp_const_sub a t)
  have := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖(u a, v a)‖) (K := max 1 M)
    (ε := 0) (a := 0) (b := a) (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).hasDerivWithinAt) (by simp) (fun t ht => ?_) (a - x)
    ⟨sub_nonneg.2 hx.2, sub_le_self a hx.1⟩
  · simpa [gronwallBound_ε0] using this
  have ht' : a - t ∈ Icc 0 a := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hK : (0 : ℝ) ≤ max 1 M := zero_le_one.trans (le_max_left _ _)
  rw [add_zero, Prod.norm_def, Prod.norm_def]
  simp only [Real.norm_eq_abs, abs_neg]
  refine max_le ?_ ?_
  · exact (le_max_right _ _).trans
      (le_mul_of_one_le_left (le_max_of_le_left (abs_nonneg _)) (le_max_left _ _))
  · rw [abs_mul]
    exact mul_le_mul ((hM _ ht').trans (le_max_right _ _)) (le_max_left _ _) (abs_nonneg _) hK

end PhysicsMath.Mathematics
