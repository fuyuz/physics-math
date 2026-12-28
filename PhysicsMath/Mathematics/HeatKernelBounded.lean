module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.HeatKernel

/-!
# The diffusion equation with bounded initial data

`HeatKernel.lean` treats integrable initial data. Here the initial data `f` are bounded (and
measurable), for instance a positive constant plus a perturbation. The moments
`Mₙ(t, x) = ∫ (x - y)ⁿ p(t, x - y) f(y) dy` of the heat kernel are closed under differentiation:
`∂ₓMₙ = n Mₙ₋₁ - Mₙ₊₁/(2Dt)` and `∂ₜMₙ = Mₙ₊₂/(4Dt²) - Mₙ/(2t)`. So `u = M₀` is smooth for
`t > 0` and solves `∂ₜu = D ∂ₓ²u`.

## Main definitions
- `heatMoment`: `Mₙ(t, x)`; `heatMoment D f 0 = heatSolution D f`

## Main results
- `hasDerivAt_heatMoment_space`, `hasDerivAt_heatMoment_time`
- `contDiffAt_heatSolution`: `u` is smooth for `t > 0`
- `deriv_heatSolution_time_eq`: `∂ₜu = D ∂ₓ²u`
- `heatSolution_pos`: `u > 0` for `f > 0`

## References
- L. C. Evans, *Partial Differential Equations*, §2.3
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {D C t x : ℝ} {f : ℝ → ℝ} {n : ℕ}

/-- The moment `Mₙ(t, x) = ∫ (x - y)ⁿ p(t, x - y) f(y) dy` of the heat kernel. -/
noncomputable def heatMoment (D : ℝ) (f : ℝ → ℝ) (n : ℕ) (t x : ℝ) : ℝ :=
  ∫ y, (x - y) ^ n * heatKernel D t (x - y) * f y

theorem heatMoment_zero (D : ℝ) (f : ℝ → ℝ) : heatMoment D f 0 = heatSolution D f := by
  funext t x
  simp only [heatMoment, heatSolution, pow_zero, one_mul]

/-- `|z|ⁿ exp (-c z²)` is bounded. -/
private theorem abs_pow_mul_exp_le {c : ℝ} (hc : 0 < c) (n : ℕ) (z : ℝ) :
    |z| ^ n * exp (-c * z ^ 2) ≤ n.factorial * exp (1 / (4 * c)) := by
  have h1 : |z| ^ n ≤ n.factorial * exp |z| := by
    have h := pow_div_factorial_le_exp _ (abs_nonneg z) n
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have h2 : |z| + -c * z ^ 2 ≤ 1 / (4 * c) := by
    rw [le_div_iff₀ (by positivity), ← sq_abs z]
    nlinarith [sq_nonneg (2 * c * |z| - 1)]
  refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add]
  gcongr

/-- A bound on the integrand of the moments, uniform for `s` near `t` and `x` near `x₀`, that is
integrable in `y`. -/
private theorem exists_integrable_bound (hD : 0 < D) (ht : 0 < t) (x₀ : ℝ) (n : ℕ) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ s ∈ Icc (t / 2) (2 * t), ∀ x ∈ Metric.closedBall x₀ 1,
      ∀ y, |(x - y) ^ n * heatKernel D s (x - y)| ≤ B y := by
  set c : ℝ := 1 / (16 * D * t) with hc
  have hc0 : 0 < c := by positivity
  set K : ℝ := n.factorial * exp (1 / (4 * c)) * exp c / √(4 * π * D * (t / 2))
  refine ⟨fun y => K * exp (-(c / 2) * (x₀ - y) ^ 2),
    ((integrable_exp_neg_mul_sq (half_pos hc0)).comp_sub_left x₀).const_mul K,
    fun s hs x hx y => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  set z := x - y with hz
  have hzw : |z - (x₀ - y)| ≤ 1 := by
    have : z - (x₀ - y) = x - x₀ := by rw [hz]; ring
    rwa [this, ← Real.dist_eq]
  have hsq : (x₀ - y) ^ 2 / 2 - 1 ≤ z ^ 2 := by
    have h1 : (z - (x₀ - y)) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hzw
    nlinarith [sq_nonneg (2 * z - (x₀ - y))]
  have hexp : exp (-z ^ 2 / (4 * D * s))
      ≤ exp (-c * z ^ 2) * (exp c * exp (-(c / 2) * (x₀ - y) ^ 2)) := by
    rw [← exp_add, ← exp_add, exp_le_exp]
    have h1 : 2 * c * z ^ 2 ≤ z ^ 2 / (4 * D * s) := by
      rw [show 2 * c * z ^ 2 = z ^ 2 / (8 * D * t) by rw [hc]; field_simp; ring]
      refine div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) ?_
      have := mul_le_mul_of_nonneg_left hs.2 (by positivity : (0 : ℝ) ≤ 4 * D)
      linarith
    have h2 := mul_le_mul_of_nonneg_left hsq hc0.le
    rw [neg_div]
    linarith
  have hroot : √(4 * π * D * (t / 2)) ≤ √(4 * π * D * s) := by
    gcongr
    exact hs.1
  have hpos : 0 ≤ heatKernel D s z := by unfold heatKernel; positivity
  rw [abs_mul, abs_pow, abs_of_nonneg hpos, heatKernel]
  calc |z| ^ n * (exp (-z ^ 2 / (4 * D * s)) / √(4 * π * D * s))
      ≤ |z| ^ n * ((exp (-c * z ^ 2) * (exp c * exp (-(c / 2) * (x₀ - y) ^ 2)))
          / √(4 * π * D * (t / 2))) := by
        gcongr
    _ = (|z| ^ n * exp (-c * z ^ 2)) * (exp c * exp (-(c / 2) * (x₀ - y) ^ 2))
          / √(4 * π * D * (t / 2)) := by ring
    _ ≤ (n.factorial * exp (1 / (4 * c))) * (exp c * exp (-(c / 2) * (x₀ - y) ^ 2))
          / √(4 * π * D * (t / 2)) := by
        gcongr ?_ * _ / _
        exact abs_pow_mul_exp_le hc0 n z
    _ = K * exp (-(c / 2) * (x₀ - y) ^ 2) := by simp only [K]; ring

private theorem measurable_integrand (D s x : ℝ) (n : ℕ) :
    Measurable fun y => (x - y) ^ n * heatKernel D s (x - y) := by
  unfold heatKernel
  fun_prop

private theorem aestronglyMeasurable_integrand (hf : AEStronglyMeasurable f) (D s x : ℝ) (n : ℕ) :
    AEStronglyMeasurable fun y => (x - y) ^ n * heatKernel D s (x - y) * f y :=
  (measurable_integrand D s x n).aestronglyMeasurable.mul hf

private theorem norm_integrand_le {a b : ℝ} (y : ℝ) (ha : |a| ≤ b) (hC : ∀ y, |f y| ≤ C) :
    ‖a * f y‖ ≤ b * C := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul ha (hC y) (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem integrable_heatMoment (hD : 0 < D) (ht : 0 < t) (hf : AEStronglyMeasurable f)
    (hC : ∀ y, |f y| ≤ C) (n : ℕ) (x : ℝ) :
    Integrable fun y => (x - y) ^ n * heatKernel D t (x - y) * f y := by
  obtain ⟨B, hB, hle⟩ := exists_integrable_bound hD ht x n
  exact Integrable.mono' (hB.mul_const C) (aestronglyMeasurable_integrand hf D t x n)
    (ae_of_all _ fun y => norm_integrand_le y
      (hle t ⟨by linarith, by linarith⟩ x (Metric.mem_closedBall_self zero_le_one) y) hC)

theorem hasDerivAt_heatMoment_space (hD : 0 < D) (ht : 0 < t) (hf : AEStronglyMeasurable f)
    (hC : ∀ y, |f y| ≤ C) (n : ℕ) (x : ℝ) :
    HasDerivAt (heatMoment D f n t)
      (n * heatMoment D f (n - 1) t x - heatMoment D f (n + 1) t x / (2 * D * t)) x := by
  obtain ⟨B₁, hB₁, hle₁⟩ := exists_integrable_bound hD ht x (n - 1)
  obtain ⟨B₂, hB₂, hle₂⟩ := exists_integrable_bound hD ht x (n + 1)
  have hmem : t ∈ Icc (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
  have hD' := hD.ne'
  have ht' := ht.ne'
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y => (x - y) ^ n * heatKernel D t (x - y) * f y)
    (F' := fun x y => n * ((x - y) ^ (n - 1) * heatKernel D t (x - y) * f y)
      - (x - y) ^ (n + 1) * heatKernel D t (x - y) * f y / (2 * D * t))
    (bound := fun y => n * (B₁ y * C) + B₂ y * C / (2 * D * t))
    (Metric.closedBall_mem_nhds x one_pos)
    (Eventually.of_forall fun z => aestronglyMeasurable_integrand hf D t z n)
    (integrable_heatMoment hD ht hf hC n x)
    (((aestronglyMeasurable_integrand hf D t x (n - 1)).const_mul _).sub
      ((aestronglyMeasurable_integrand hf D t x (n + 1)).mul_const _))
    (ae_of_all _ fun y z hz => ?_)
    (((hB₁.mul_const C).const_mul _).add ((hB₂.mul_const C).div_const _))
    (ae_of_all _ fun y z _ => ?_)).2
  · rw [integral_sub ((integrable_heatMoment hD ht hf hC _ x).const_mul _)
      ((integrable_heatMoment hD ht hf hC _ x).div_const _), integral_const_mul,
      integral_div] at h
    exact h
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_integrand_le y (hle₁ t hmem z hz y) hC)
        (Nat.cast_nonneg n)
    · rw [norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * D * t)]
      exact div_le_div_of_nonneg_right (norm_integrand_le y (hle₂ t hmem z hz y) hC)
        (by positivity)
  · have h1 := ((hasDerivAt_pow n (z - y)).comp_sub_const z y).fun_mul
      ((hasDerivAt_heatKernel_space hD' ht' (z - y)).comp_sub_const z y)
    refine (h1.mul_const (f y)).congr_deriv ?_
    rw [heatKernelDeriv, pow_succ]
    ring

private theorem hasDerivAt_heatKernel_time' (hD : 0 < D) (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s => heatKernel D s z)
      (z ^ 2 * heatKernel D t z / (4 * D * t ^ 2) - heatKernel D t z / (2 * t)) t := by
  refine (hasDerivAt_heatKernel_time hD ht z).congr_deriv ?_
  have hD' := hD.ne'
  have ht' := ht.ne'
  rw [heatKernelDeriv₂]
  field_simp

theorem hasDerivAt_heatMoment_time (hD : 0 < D) (ht : 0 < t) (hf : AEStronglyMeasurable f)
    (hC : ∀ y, |f y| ≤ C) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun s => heatMoment D f n s x)
      (heatMoment D f (n + 2) t x / (4 * D * t ^ 2) - heatMoment D f n t x / (2 * t)) t := by
  obtain ⟨B₁, hB₁, hle₁⟩ := exists_integrable_bound hD ht x (n + 2)
  obtain ⟨B₂, hB₂, hle₂⟩ := exists_integrable_bound hD ht x n
  have hx : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => (x - y) ^ n * heatKernel D s (x - y) * f y)
    (F' := fun s y => (x - y) ^ (n + 2) * heatKernel D s (x - y) * f y / (4 * D * s ^ 2)
      - (x - y) ^ n * heatKernel D s (x - y) * f y / (2 * s))
    (bound := fun y => B₁ y * C / (4 * D * (t / 2) ^ 2) + B₂ y * C / (2 * (t / 2)))
    (Icc_mem_nhds (by linarith : t / 2 < t) (by linarith : t < 2 * t))
    (Eventually.of_forall fun s => aestronglyMeasurable_integrand hf D s x n)
    (integrable_heatMoment hD ht hf hC n x)
    (((aestronglyMeasurable_integrand hf D t x (n + 2)).mul_const _).sub
      ((aestronglyMeasurable_integrand hf D t x n).mul_const _))
    (ae_of_all _ fun y s hs => ?_)
    (((hB₁.mul_const C).div_const _).add ((hB₂.mul_const C).div_const _))
    (ae_of_all _ fun y s hs => ?_)).2
  · rw [integral_sub ((integrable_heatMoment hD ht hf hC _ x).div_const _)
      ((integrable_heatMoment hD ht hf hC _ x).div_const _), integral_div,
      integral_div] at h
    exact h
  · have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    have h1 := norm_integrand_le y (hle₁ s hs x hx y) hC
    have h2 := norm_integrand_le y (hle₂ s hs x hx y) hC
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * D * s ^ 2)]
      refine div_le_div₀ ((norm_nonneg _).trans h1) h1 (by positivity) ?_
      have := hs.1
      gcongr
    · rw [norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s)]
      refine div_le_div₀ ((norm_nonneg _).trans h2) h2 (by positivity) ?_
      have := hs.1
      gcongr
  · have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    refine (((hasDerivAt_heatKernel_time' hD hs0 (x - y)).const_mul
      ((x - y) ^ n)).mul_const (f y)).congr_deriv ?_
    rw [pow_add]
    ring

theorem continuousAt_heatMoment (hD : 0 < D) (ht : 0 < t) (hf : AEStronglyMeasurable f)
    (hC : ∀ y, |f y| ≤ C) (n : ℕ) (x : ℝ) :
    ContinuousAt ↿(heatMoment D f n) (t, x) := by
  obtain ⟨B, hB, hle⟩ := exists_integrable_bound hD ht x n
  refine continuousAt_of_dominated
    (F := fun (p : ℝ × ℝ) y => (p.2 - y) ^ n * heatKernel D p.1 (p.2 - y) * f y)
    (bound := fun y => B y * C)
    (Eventually.of_forall fun p => aestronglyMeasurable_integrand hf D p.1 p.2 n)
    ?_ (hB.mul_const C) (ae_of_all _ fun y => ?_)
  · have h : Icc (t / 2) (2 * t) ×ˢ Metric.closedBall x 1 ∈ 𝓝 (t, x) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
        (Metric.closedBall_mem_nhds x one_pos)
    filter_upwards [h] with p hp
    exact ae_of_all _ fun y => norm_integrand_le y (hle p.1 hp.1 p.2 hp.2 y) hC
  · have h0 : √(4 * π * D * t) ≠ 0 := sqrt_ne_zero'.2 (by positivity)
    have h1 : (4 : ℝ) * D * t ≠ 0 := by positivity
    unfold heatKernel
    fun_prop (disch := assumption)

/-- The moments are smooth for `t > 0`. -/
theorem contDiffAt_heatMoment (hD : 0 < D) (ht : 0 < t) (hf : AEStronglyMeasurable f)
    (hC : ∀ y, |f y| ≤ C) (k n : ℕ) (x : ℝ) :
    ContDiffAt ℝ k ↿(heatMoment D f n) (t, x) := by
  suffices h : ∀ n : ℕ, ContDiffOn ℝ k ↿(heatMoment D f n) (Ioi 0 ×ˢ univ) from
    (h n).contDiffAt (prod_mem_nhds (Ioi_mem_nhds ht) univ_mem)
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  induction k with
  | zero =>
    intro n
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp => (continuousAt_heatMoment hD hp.1 hf hC n p.2).continuousWithinAt
  | succ k ih =>
    intro n
    set L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    set f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun s y =>
      (heatMoment D f (n + 2) s y / (4 * D * s ^ 2) - heatMoment D f n s y / (2 * s)) • L
    set f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun s y =>
      (n * heatMoment D f (n - 1) s y - heatMoment D f (n + 1) s y / (2 * D * s)) • L
    have hfst : ContDiffOn ℝ k (fun p : ℝ × ℝ => p.1) (Ioi 0 ×ˢ univ) := contDiffOn_fst
    have hD' := hD.ne'
    have hf₁ : ContDiffOn ℝ k ↿f₁ (Ioi 0 ×ˢ univ) := by
      refine ContDiffOn.smul (ContDiffOn.sub ?_ ?_) contDiffOn_const
      · refine (ih (n + 2)).div (contDiffOn_const.mul (hfst.pow 2)) fun p hp => ?_
        have : 0 < p.1 := hp.1
        positivity
      · refine (ih n).div (contDiffOn_const.mul hfst) fun p hp => ?_
        have : 0 < p.1 := hp.1
        positivity
    have hf₂ : ContDiffOn ℝ k ↿f₂ (Ioi 0 ×ˢ univ) := by
      refine ContDiffOn.smul (ContDiffOn.sub (contDiffOn_const.mul (ih (n - 1))) ?_)
        contDiffOn_const
      refine (ih (n + 1)).div (contDiffOn_const.mul hfst) fun p hp => ?_
      have : 0 < p.1 := hp.1
      positivity
    have hd : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        HasFDerivAt ↿(heatMoment D f n) ((↿f₁ p).coprod (↿f₂ p)) p := by
      intro p hp
      have hnhds := hopen.mem_nhds hp
      refine (hasStrictFDerivAt_uncurry_coprod (f := heatMoment D f n) (f₁ := f₁) (f₂ := f₂)
        ?_ ?_ ?_ ?_).hasFDerivAt
      · filter_upwards [hnhds] with q hq
        refine (hasDerivAt_heatMoment_time hD hq.1 hf hC n q.2).hasFDerivAt.congr_fderiv ?_
        exact ContinuousLinearMap.ext_ring (by simp [f₁, L, Function.HasUncurry.uncurry])
      · filter_upwards [hnhds] with q hq
        refine (hasDerivAt_heatMoment_space hD hq.1 hf hC n q.2).hasFDerivAt.congr_fderiv ?_
        exact ContinuousLinearMap.ext_ring (by simp [f₂, L, Function.HasUncurry.uncurry])
      · exact hf₁.continuousOn.continuousAt hnhds
      · exact hf₂.continuousOn.continuousAt hnhds
    rw [Nat.cast_add_one, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
    refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by exact_mod_cast WithTop.natCast_ne_top k), ?_⟩
    have hco : ContDiffOn ℝ k (fun p => (↿f₁ p).coprod (↿f₂ p)) (Ioi 0 ×ˢ univ) := by
      simp only [← ContinuousLinearMap.comp_fst_add_comp_snd]
      exact (hf₁.clm_comp contDiffOn_const).add (hf₂.clm_comp contDiffOn_const)
    exact hco.congr fun p hp => (hd p hp).fderiv

/-- **The solution with bounded initial data is smooth** for `t > 0`. -/
theorem contDiffAt_heatSolution (hD : 0 < D) (ht : 0 < t) (hf : AEStronglyMeasurable f)
    (hC : ∀ y, |f y| ≤ C) (k : ℕ) (x : ℝ) : ContDiffAt ℝ k ↿(heatSolution D f) (t, x) := by
  rw [← heatMoment_zero]
  exact contDiffAt_heatMoment hD ht hf hC k 0 x

/-- **The solution with bounded initial data solves the diffusion equation** `∂ₜu = D ∂ₓ²u`. -/
theorem deriv_heatSolution_time_eq (hD : 0 < D) (ht : 0 < t) (hf : AEStronglyMeasurable f)
    (hC : ∀ y, |f y| ≤ C) (x : ℝ) :
    deriv (fun s => heatSolution D f s x) t = D * deriv (deriv (heatSolution D f t)) x := by
  have h1 : deriv (heatMoment D f 0 t) = fun y => -(heatMoment D f 1 t y / (2 * D * t)) := by
    funext y
    rw [(hasDerivAt_heatMoment_space hD ht hf hC 0 y).deriv]
    simp
  have h2 := ((hasDerivAt_heatMoment_space hD ht hf hC 1 x).div_const (2 * D * t)).fun_neg
  rw [← heatMoment_zero, h1, h2.deriv, (hasDerivAt_heatMoment_time hD ht hf hC 0 x).deriv]
  have hD' := hD.ne'
  have ht' := ht.ne'
  simp only [Nat.cast_one, one_mul, Nat.sub_self]
  field_simp
  ring

/-- **The solution stays positive.** -/
theorem heatSolution_pos (hD : 0 < D) (ht : 0 < t) (hf : AEStronglyMeasurable f)
    (hC : ∀ y, |f y| ≤ C) (hpos : ∀ y, 0 < f y) (x : ℝ) : 0 < heatSolution D f t x := by
  have hk : ∀ z, 0 < heatKernel D t z := fun z => by unfold heatKernel; positivity
  have hint : Integrable fun y => heatKernel D t (x - y) * f y := by
    simpa using integrable_heatMoment hD ht hf hC 0 x
  rw [heatSolution, integral_pos_iff_support_of_nonneg
    (fun y => (mul_pos (hk _) (hpos y)).le) hint]
  have : Function.support (fun y => heatKernel D t (x - y) * f y) = univ :=
    eq_univ_of_forall fun y => (mul_pos (hk _) (hpos y)).ne'
  rw [this]
  exact isOpen_univ.measure_pos volume univ_nonempty

end PhysicsMath.Mathematics
