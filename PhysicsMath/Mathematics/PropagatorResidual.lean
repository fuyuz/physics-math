module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# An approximate eigenvector evolves almost like an eigenvector for a while

`‖exp(tB) ψ - e^{tz} ψ‖ ≤ t e^{t(‖B‖+‖z‖)} ‖B ψ - z ψ‖`. So a vector with a small residual grows
like an eigenvector for a long time. Pure mathematics; no physical assumption is used.

## Main results
- `norm_exp_smul_apply_sub_le`
- `le_norm_exp_smul_apply`: half of the growth of an eigenvector while the error is small
- `exists_eventually_mul_exp_mul_pow_le`: a residual of order `n ρⁿ`, `ρ < 1`, stays negligible for
  times of order `n`
-/

@[expose] public section

open NormedSpace Set

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem norm_exp_smul_le (B : E →L[ℂ] E) {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (s • B)‖ ≤ Real.exp (s * ‖B‖) := by
  have h1 := norm_expSeries_summable' (𝕂 := ℝ) (s • B)
  have h2 : HasSum (fun k : ℕ => (s * ‖B‖) ^ k / k.factorial) (Real.exp (s * ‖B‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact expSeries_div_hasSum_exp (s * ‖B‖)
  rw [exp_eq_tsum ℝ]
  refine (norm_tsum_le_tsum_norm h1).trans (hasSum_le (fun k => ?_) h1.hasSum h2)
  rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · refine (norm_pow_le' _ hk).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg hs]

/-- **Duhamel's estimate for an approximate eigenvector.** -/
theorem norm_exp_smul_apply_sub_le (B : E →L[ℂ] E) (z : ℂ) (ψ : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • B) ψ - Complex.exp (t * z) • ψ‖
      ≤ t * Real.exp (t * (‖B‖ + ‖z‖)) * ‖B ψ - z • ψ‖ := by
  set f : ℝ → E := fun s => exp ((t - s) • B) (Complex.exp (s * z) • ψ) with hf
  have hd : ∀ s : ℝ, HasDerivAt f
      (-(exp ((t - s) • B) (Complex.exp (s * z) • (B ψ - z • ψ)))) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => exp ((t - s) • B)) (-(exp ((t - s) • B) * B)) s := by
      have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) B (t - s)).scomp s
        ((hasDerivAt_id s).const_sub t)
      rwa [neg_one_smul] at h
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (s * z) • ψ)
        ((Complex.exp (s * z) * z) • ψ) s := by
      have h : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z s := by
        simpa using (hasDerivAt_id s).ofReal_comp.mul_const z
      exact h.cexp.smul_const ψ
    have h3 := ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      h1).clm_apply h2
    refine h3.congr_deriv ?_
    change -(exp ((t - s) • B) (B (Complex.exp (s * z) • ψ)))
      + exp ((t - s) • B) ((Complex.exp (s * z) * z) • ψ) = _
    rw [← smul_smul, smul_sub, map_sub, map_smul B, neg_sub, add_comm, ← sub_eq_add_neg]
  have hbound : ∀ s ∈ Ico (0 : ℝ) t,
      ‖-(exp ((t - s) • B) (Complex.exp (s * z) • (B ψ - z • ψ)))‖
        ≤ Real.exp (t * (‖B‖ + ‖z‖)) * ‖B ψ - z • ψ‖ := fun s hs => by
    rw [norm_neg]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_smul, Complex.norm_exp, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (norm_exp_smul_le B (sub_nonneg.mpr hs.2.le))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, mul_add, Complex.re_ofReal_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right (by linarith [hs.1]) (norm_nonneg _)) ?_
    exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hs.1).trans
      (mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg _))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hd s).hasDerivWithinAt)
    hbound t (right_mem_Icc.mpr ht)
  have h0 : exp ((0 : ℝ) • B) = 1 := by
    let : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [zero_smul, exp_zero]
  simp only [hf, sub_self, h0, sub_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    one_apply_eq_self] at h
  rw [norm_sub_rev]
  exact h.trans_eq (by ring)

/-- **An approximate eigenvector grows like an eigenvector** as long as the error of Duhamel's
estimate is at most half of `e^{t Re z}`. -/
theorem le_norm_exp_smul_apply (B : E →L[ℂ] E) (z : ℂ) (ψ : E) {t δ : ℝ} (ht : 0 ≤ t)
    (hres : ‖B ψ - z • ψ‖ ≤ δ * ‖ψ‖)
    (hsmall : t * Real.exp (t * (‖B‖ + ‖z‖)) * δ ≤ Real.exp (t * z.re) / 2) :
    Real.exp (t * z.re) / 2 * ‖ψ‖ ≤ ‖exp (t • B) ψ‖ := by
  have hclose : ‖exp (t • B) ψ - Complex.exp (t * z) • ψ‖
      ≤ Real.exp (t * z.re) / 2 * ‖ψ‖ := by
    refine (norm_exp_smul_apply_sub_le B z ψ ht).trans
      ((mul_le_mul_of_nonneg_left hres (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have h1 : ‖Complex.exp (t * z) • ψ‖ = Real.exp (t * z.re) * ‖ψ‖ := by
    rw [norm_smul, Complex.norm_exp, Complex.re_ofReal_mul]
  have h2 := norm_sub_norm_le (Complex.exp (t * z) • ψ) (exp (t • B) ψ)
  rw [norm_sub_rev, h1] at h2
  linarith

/-- A residual of order `M (n + 1) ρⁿ` with `ρ < 1` stays negligible, also after the growth
`t e^{tK}`, for all times of order `n`. -/
theorem exists_eventually_mul_exp_mul_pow_le {K M ρ ε : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℝ, 0 ≤ t → t ≤ c * n →
      t * Real.exp (t * K) * (M * (n + 1) * ρ ^ n) ≤ ε := by
  set q : ℝ := (ρ + 1) / 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by linarith
  have hρq : ρ < q := by linarith
  -- a time per site `c` with `e^{cK} ρ < q`
  have hcont : Continuous fun c : ℝ => Real.exp (c * K) * ρ := by fun_prop
  have hnhds : ∀ᶠ c in nhds (0 : ℝ), Real.exp (c * K) * ρ < q :=
    hcont.continuousAt.eventually_lt_const (by simpa using hρq)
  obtain ⟨c, hcq, hc0 : 0 < c⟩ := ((hnhds.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hlim : Filter.Tendsto (fun n : ℕ => c * M * ((n : ℝ) ^ 2 * q ^ n + n * q ^ n))
      Filter.atTop (nhds (c * M * (0 + 0))) :=
    ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0 hq1).add
      (tendsto_self_mul_const_pow_of_lt_one hq0 hq1)).const_mul _
  rw [add_zero, mul_zero] at hlim
  refine ⟨c, hc0, (hlim.eventually_le_const hε).mono fun n hn t ht htc => ?_⟩
  have hexp : Real.exp (t * K) * ρ ^ n ≤ q ^ n := by
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right htc hK))
      (pow_nonneg hρ0 n)).trans ?_
    rw [show c * n * K = n * (c * K) by ring, Real.exp_natCast_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hcq.le n
  calc t * Real.exp (t * K) * (M * (n + 1) * ρ ^ n)
      = t * (M * (n + 1)) * (Real.exp (t * K) * ρ ^ n) := by ring
    _ ≤ c * n * (M * (n + 1)) * q ^ n := by gcongr
    _ = c * M * ((n : ℝ) ^ 2 * q ^ n + n * q ^ n) := by ring
    _ ≤ ε := hn

end PhysicsMath.Mathematics
