module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.Mathematics.HurwitzZeros
public import PhysicsMath.Mathematics.ZerosLeNegOne

/-!
# Entire functions with zeros on `(-∞, -1]`

The locally uniform limits `W` of real polynomials whose zeros are all real and at most `-1`, with
`W(1) ≠ 0`. By Hurwitz's theorem they have no zero outside `(-∞, -1]`. The exponentials `e^{Jt}`
with `J ≥ 0` belong to this class, and it is closed under products. Pure mathematics; no physical
assumption is used.

## Main definitions
- `LimitZerosLeNegOne W`: the class

## Main results
- `LimitZerosLeNegOne.differentiable`, `LimitZerosLeNegOne.ne_zero`: `W` is entire and has no zero
  outside `(-∞, -1]`
- `LimitZerosLeNegOne.im_eq_zero`, `LimitZerosLeNegOne.re_pos`: it is positive on `(-1, ∞)`
- `LimitZerosLeNegOne.exp`, `LimitZerosLeNegOne.mul`
-/

@[expose] public section

open Polynomial Filter Metric Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `W` is a locally uniform limit, on the complex plane, of real polynomials whose zeros are all
real and at most `-1`, and it does not vanish at `1`. -/
structure LimitZerosLeNegOne (W : ℂ → ℂ) : Prop where
  /-- The approximating polynomials. -/
  exists_tendsto : ∃ p : ℕ → ℝ[X], (∀ j, ZerosLeNegOne (p j)) ∧
    TendstoLocallyUniformly (fun j z => aeval z (p j)) W atTop
  /-- The limit is not the zero function. -/
  apply_one_ne_zero : W 1 ≠ 0

/-- Locally uniform convergence on the complex plane is uniform convergence on all discs. -/
theorem tendstoLocallyUniformly_iff_closedBall {ι G : Type*} [UniformSpace G] {φ : Filter ι}
    {F : ι → ℂ → G} {f : ℂ → G} : TendstoLocallyUniformly F f φ
      ↔ ∀ R : ℝ, TendstoUniformlyOn F f φ (closedBall 0 R) := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  refine ⟨fun h R => h _ (isCompact_closedBall 0 R), fun h K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  exact (h R).mono hR

private theorem tendsto_apply {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (h : TendstoLocallyUniformly F f atTop)
    (z : ℂ) : Tendsto (fun j => F j z) atTop (𝓝 (f z)) :=
  (tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ z)

/-- The complex plane without the half-line `(-∞, -1]`. -/
def slitNegOne : Set ℂ := {t | ¬(t.im = 0 ∧ t.re ≤ -1)}

theorem isOpen_slitNegOne : IsOpen slitNegOne := by
  have h : IsClosed {t : ℂ | t.im = 0 ∧ t.re ≤ -1} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le Complex.continuous_re continuous_const)
  exact h.isOpen_compl

theorem ofReal_mem_slitNegOne {t : ℝ} (ht : -1 < t) : (t : ℂ) ∈ slitNegOne := fun h =>
  ht.not_ge (by simpa using h.2)

/-- The values of real polynomials at real points are real. -/
theorem aeval_ofReal (p : ℝ[X]) (t : ℝ) : aeval (t : ℂ) p = ((p.eval t : ℝ) : ℂ) := by
  rw [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]

namespace LimitZerosLeNegOne

variable {W W' : ℂ → ℂ}

theorem differentiable (hW : LimitZerosLeNegOne W) : Differentiable ℂ W := by
  obtain ⟨p, -, hlim⟩ := hW.exists_tendsto
  rw [← differentiableOn_univ]
  exact (tendstoLocallyUniformlyOn_univ.2 hlim).differentiableOn
    (.of_forall fun j => (Polynomial.differentiable_aeval (p j)).differentiableOn) isOpen_univ

/-- **There is no zero outside `(-∞, -1]`** (Hurwitz). -/
theorem ne_zero (hW : LimitZerosLeNegOne W) {t : ℂ} (ht : ¬(t.im = 0 ∧ t.re ≤ -1)) :
    W t ≠ 0 := by
  obtain ⟨p, hp, hlim⟩ := hW.exists_tendsto
  intro h0
  have hne : ¬∀ᶠ z in 𝓝 t, W z = 0 := fun h => by
    have h1 := (hW.differentiable.differentiableOn.analyticOnNhd
      isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ t) h
    exact hW.apply_one_ne_zero (h1 (mem_univ 1))
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 isOpen_slitNegOne t ht
  obtain ⟨j, z, hz, hzt⟩ := (eventually_exists_zero_of_tendstoLocallyUniformlyOn isOpen_univ
    (mem_univ t) (fun j => (Polynomial.differentiable_aeval (p j)).differentiableOn)
    (tendstoLocallyUniformlyOn_univ.2 hlim) h0 hne (half_pos hr)).exists
  refine (hp j).aeval_ne_zero (hrU ?_) hz
  rw [mem_ball, dist_eq_norm]
  linarith

/-- The function is real on the real axis. -/
theorem im_eq_zero (hW : LimitZerosLeNegOne W) (t : ℝ) : (W t).im = 0 := by
  obtain ⟨p, -, hlim⟩ := hW.exists_tendsto
  have h := (Complex.continuous_im.tendsto _).comp (tendsto_apply hlim (t : ℂ))
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun j => ?_)
  rw [Function.comp_apply, aeval_ofReal, Complex.ofReal_im]

theorem ofReal_re (hW : LimitZerosLeNegOne W) (t : ℝ) : ((W t).re : ℂ) = W t :=
  Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, hW.im_eq_zero])

/-- The function is non-negative on `[-1, ∞)`. -/
theorem re_nonneg (hW : LimitZerosLeNegOne W) {t : ℝ} (ht : -1 ≤ t) : 0 ≤ (W t).re := by
  have key : ∀ t : ℝ, -1 < t → 0 ≤ (W t).re := fun t ht => by
    obtain ⟨p, hp, hlim⟩ := hW.exists_tendsto
    refine ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (tendsto_apply hlim (t : ℂ)))
      fun j => ?_
    rw [Function.comp_apply, aeval_ofReal, Complex.ofReal_re]
    exact ((hp j).eval_pos ht).le
  have hc : Continuous fun t : ℝ => (W t).re :=
    Complex.continuous_re.comp (hW.differentiable.continuous.comp Complex.continuous_ofReal)
  have h1 : Ici (-1 : ℝ) ⊆ {t | 0 ≤ (W t).re} := by
    rw [← closure_Ioi]
    exact (isClosed_le continuous_const hc).closure_subset_iff.2 key
  exact h1 ht

/-- The function is positive on `(-1, ∞)`. -/
theorem re_pos (hW : LimitZerosLeNegOne W) {t : ℝ} (ht : -1 < t) : 0 < (W t).re := by
  refine (hW.re_nonneg ht.le).lt_of_ne' fun h => hW.ne_zero (ofReal_mem_slitNegOne ht) ?_
  rw [← hW.ofReal_re, h, Complex.ofReal_zero]

/-- The polynomials with real zeros at most `-1` belong to the class. -/
theorem of_polynomial {f : ℝ[X]} (hf : ZerosLeNegOne f) :
    LimitZerosLeNegOne fun z => aeval z f where
  exists_tendsto := ⟨fun _ => f, fun _ => hf, fun _ hu _ =>
    ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hu⟩⟩
  apply_one_ne_zero := hf.aeval_ne_zero (by simp)

/-- The class is closed under products. -/
theorem mul (hW : LimitZerosLeNegOne W) (hW' : LimitZerosLeNegOne W') :
    LimitZerosLeNegOne fun t => W t * W' t := by
  obtain ⟨p, hp, hlim⟩ := hW.exists_tendsto
  obtain ⟨q, hq, hlim'⟩ := hW'.exists_tendsto
  refine ⟨⟨fun j => p j * q j, fun j => (hp j).mul (hq j), ?_⟩,
    mul_ne_zero hW.apply_one_ne_zero hW'.apply_one_ne_zero⟩
  simp only [map_mul]
  exact hlim.fun_mul₀ hlim' hW.differentiable.continuous hW'.differentiable.continuous

end LimitZerosLeNegOne

/-- `(1 + w/n)ⁿ` converges to `exp w` uniformly for bounded `w`. -/
theorem norm_one_add_div_pow_sub_exp_le {w : ℂ} {R : ℝ} {n : ℕ} (hw : ‖w‖ ≤ R) (hR : R ≤ n)
    (hn : 0 < n) : ‖(1 + w / n) ^ n - Complex.exp w‖ ≤ R ^ 2 * Real.exp R / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hR0 : 0 ≤ R := (norm_nonneg w).trans hw
  have h1 : ‖w / n‖ = ‖w‖ / n := by rw [norm_div, Complex.norm_natCast]
  have h2 : ‖w / n‖ ≤ 1 := by rw [h1, div_le_one hn']; exact hw.trans hR
  have h3 : ‖1 + w / n - Complex.exp (w / n)‖ ≤ (R / n) ^ 2 := by
    rw [← norm_neg, show -(1 + w / n - Complex.exp (w / n)) = Complex.exp (w / n) - 1 - w / n by
      ring]
    refine (Complex.norm_exp_sub_one_sub_id_le h2).trans ?_
    rw [h1]
    gcongr
  have h4 : ‖1 + w / n‖ ≤ Real.exp (R / n) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, h1, add_comm]
    exact (by gcongr : ‖w‖ / n + 1 ≤ R / n + 1).trans (Real.add_one_le_exp _)
  have h5 : ‖Complex.exp (w / n)‖ ≤ Real.exp (R / n) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [h1]
    gcongr
  have h6 : Complex.exp w = Complex.exp (w / n) ^ n := by
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]
  rw [h6, ← geom_sum₂_mul, norm_mul]
  have h7 : ‖∑ i ∈ Finset.range n, (1 + w / n) ^ i * Complex.exp (w / n) ^ (n - 1 - i)‖
      ≤ n * Real.exp R := by
    refine (norm_sum_le_of_le _ (f := fun i => (1 + w / n) ^ i * Complex.exp (w / n) ^ (n - 1 - i))
      (n := fun _ => Real.exp R) fun i hi => ?_).trans_eq (by simp)
    rw [norm_mul, norm_pow, norm_pow]
    have hi' : i + (n - 1 - i) ≤ n := by have := Finset.mem_range.1 hi; omega
    calc ‖1 + w / n‖ ^ i * ‖Complex.exp (w / n)‖ ^ (n - 1 - i)
        ≤ Real.exp (R / n) ^ i * Real.exp (R / n) ^ (n - 1 - i) := by gcongr
      _ = Real.exp (R / n) ^ (i + (n - 1 - i)) := (pow_add _ _ _).symm
      _ ≤ Real.exp (R / n) ^ n :=
        pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hi'
      _ = Real.exp R := by rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hn'.ne']
  refine (mul_le_mul h7 h3 (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

/-- **The exponential functions** `e^{Jt}` with `J ≥ 0` belong to the class. -/
theorem LimitZerosLeNegOne.exp {J : ℝ} (hJ : 0 ≤ J) :
    LimitZerosLeNegOne fun t => Complex.exp (J * t) := by
  refine ⟨⟨fun j => C (Real.exp (-J)) * (1 + C (J / (j + 1 : ℕ)) * (1 + X)) ^ (j + 1),
    fun j => ?_, ?_⟩, Complex.exp_ne_zero _⟩
  · refine (ZerosLeNegOne.const (Real.exp_pos _)).mul (ZerosLeNegOne.pow ?_ _)
    rcases hJ.eq_or_lt with rfl | hJ
    · simpa using ZerosLeNegOne.one
    · have hn : (0 : ℝ) < (j + 1 : ℕ) := Nat.cast_pos.2 j.succ_pos
      have h := (ZerosLeNegOne.X_add_C (a := 1 + (j + 1 : ℕ) / J)
        (le_add_of_nonneg_right (by positivity))).smul (div_pos hJ hn)
      convert h using 1
      rw [smul_eq_C_mul, mul_add, mul_add, ← C_mul, mul_one, mul_add, mul_one,
        show J / (j + 1 : ℕ) * ((j + 1 : ℕ) / J) = 1 by field_simp, C_add, C_1]
      ring
  · rw [tendstoLocallyUniformly_iff_closedBall]
    intro R
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set S := J * (1 + |R|) with hS
    have hS0 : 0 ≤ S := by positivity
    have h1 : Tendsto (fun j : ℕ => Real.exp (-J) * (S ^ 2 * Real.exp S / (j + 1 : ℕ))) atTop
        (𝓝 0) := by
      have h := ((tendsto_const_div_atTop_nhds_zero_nat (S ^ 2 * Real.exp S)).comp
        (tendsto_add_atTop_nat 1)).const_mul (Real.exp (-J))
      simpa [Function.comp_def] using h
    filter_upwards [h1.eventually_lt_const hε,
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop S]
      with j hj hj2 z hz
    rw [mem_closedBall_zero_iff] at hz
    refine lt_of_le_of_lt ?_ hj
    have h2 : ‖(J : ℂ) * (1 + z)‖ ≤ S := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hJ, hS]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hJ
      rw [norm_one]
      linarith [le_abs_self R]
    have h3 := norm_one_add_div_pow_sub_exp_le h2 hj2 j.succ_pos
    have h4 : Complex.exp (J * z) = (Real.exp (-J) : ℂ) * Complex.exp (J * (1 + z)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h5 : aeval z (C (Real.exp (-J)) * (1 + C (J / (j + 1 : ℕ)) * (1 + X)) ^ (j + 1))
        = (Real.exp (-J) : ℂ) * (1 + (J : ℂ) * (1 + z) / (j + 1 : ℕ)) ^ (j + 1) := by
      simp only [map_mul, map_pow, map_add, map_one, aeval_C, aeval_X, Complex.coe_algebraMap]
      push_cast
      ring
    rw [h4, h5, dist_comm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

end PhysicsMath.Mathematics
