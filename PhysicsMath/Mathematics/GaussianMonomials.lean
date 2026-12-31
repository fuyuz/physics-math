module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Orthonormality of the monomials with a Gaussian weight

The functions `z ↦ zⁿ e^{-|z|²/2}/√(π n!)` are orthonormal in `L²(ℂ)`. A series with square
summable coefficients in an orthonormal system of functions, which converges pointwise, has the
sum of the squares of the coefficients as the integral of its square. Pure mathematics.

## Main results
- `integral_conj_gaussianMonomial_mul`: orthonormality
- `integral_norm_sq_of_hasSum_orthonormal`: Parseval's identity for the pointwise sum
- `integral_conj_mul_of_hasSum_orthonormal`: the coefficients of the pointwise sum
-/

@[expose] public section

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace PhysicsMath.Mathematics

/-- A series with square summable coefficients in an orthonormal system of functions converges in
`L²(μ)`; if it also converges pointwise, the two limits agree almost everywhere. -/
private theorem exists_hasSum_toLp_of_hasSum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : ℕ → X → ℂ} (he : ∀ n, MemLp (e n) 2 μ)
    (horth : ∀ m n, ∫ x, conj (e m x) * e n x ∂μ = if m = n then 1 else 0)
    {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖ ^ 2) {g : X → ℂ}
    (hg : ∀ x, HasSum (fun n => c n * e n x) (g x)) :
    ∃ S : Lp ℂ 2 μ, S =ᵐ[μ] g ∧ ‖S‖ ^ 2 = ∑' n, ‖c n‖ ^ 2 ∧
      ∀ n, ⟪(he n).toLp (e n), S⟫_ℂ = c n := by
  set v : ℕ → Lp ℂ 2 μ := fun n => (he n).toLp (e n) with hv
  have hinner : ∀ m n, ⟪v m, v n⟫_ℂ = if m = n then 1 else 0 := by
    intro m n
    rw [← horth m n, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(he m).coeFn_toLp, (he n).coeFn_toLp] with x hx hy
    rw [hv, hx, hy, RCLike.inner_apply, mul_comm]
  have hon : Orthonormal ℂ v := orthonormal_iff_ite.mpr hinner
  have hmem : Memℓp c 2 := by
    refine memℓp_gen (hc.congr fun n => ?_)
    rw [ENNReal.toReal_ofNat, Real.rpow_two]
  set C : lp (fun _ : ℕ => ℂ) 2 := ⟨c, hmem⟩ with hC
  set S : Lp ℂ 2 μ := hon.orthogonalFamily.linearIsometry C with hS
  have hsum : HasSum (fun n => c n • v n) S :=
    hon.orthogonalFamily.hasSum_linearIsometry C
  have hmeas := tendstoInMeasure_of_tendsto_Lp hsum.tendsto_sum_nat
  obtain ⟨φ, hφ, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hpartial : ∀ᵐ x ∂μ, ∀ N : ℕ, (∑ n ∈ Finset.range N, c n • v n : Lp ℂ 2 μ) x
      = ∑ n ∈ Finset.range N, c n * e n x := by
    rw [ae_all_iff]
    intro N
    have hterm : ∀ᵐ x ∂μ, ∀ n, (c n • v n : Lp ℂ 2 μ) x = c n * e n x := by
      rw [ae_all_iff]
      intro n
      filter_upwards [Lp.coeFn_smul (c n) (v n), (he n).coeFn_toLp] with x h1 h2
      rw [h1, Pi.smul_apply, hv, h2, smul_eq_mul]
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) fun n => c n • v n, hterm]
      with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun n _ => h2 n
  refine ⟨S, ?_, ?_, fun n => ?_⟩
  · filter_upwards [hae, hpartial] with x hx hp
    refine tendsto_nhds_unique hx ?_
    simp only [hp]
    exact (hg x).tendsto_sum_nat.comp hφ.tendsto_atTop
  · have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) C
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [hS, LinearIsometry.norm_map]
    exact h
  · refine (hsum.mapL (innerSL ℂ (v n))).unique
      ((hasSum_ite_eq n (c n)).congr_fun fun m => ?_)
    rw [innerSL_apply_apply, inner_smul_right, hinner n m]
    rcases eq_or_ne m n with h | h
    · rw [ite_eq_left h, ite_eq_left h.symm, mul_one, h]
    · rw [ite_eq_right h, ite_eq_right h.symm, mul_zero]

/-- **Parseval's identity for a pointwise sum**: if the `e n` are orthonormal in `L²(μ)`, the
coefficients are square summable and `g x = ∑ cₙ eₙ x` for every `x`, then
`∫ |g|² = ∑ |cₙ|²`. -/
theorem integral_norm_sq_of_hasSum_orthonormal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : ℕ → X → ℂ} (he : ∀ n, MemLp (e n) 2 μ)
    (horth : ∀ m n, ∫ x, conj (e m x) * e n x ∂μ = if m = n then 1 else 0)
    {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖ ^ 2) {g : X → ℂ}
    (hg : ∀ x, HasSum (fun n => c n * e n x) (g x)) :
    ∫ x, ‖g x‖ ^ 2 ∂μ = ∑' n, ‖c n‖ ^ 2 := by
  obtain ⟨S, hSg, hnorm, -⟩ := exists_hasSum_toLp_of_hasSum he horth hc hg
  have hint : ((‖S‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖g x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K,
      L2.inner_def, Complex.coe_algebraMap, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hSg] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    simp only [Complex.coe_algebraMap]
  rw [← hnorm]
  exact (Complex.ofReal_injective hint).symm

/-- **The coefficients of a pointwise sum**: if the `e n` are orthonormal in `L²(μ)`, the
coefficients are square summable and `g x = ∑ cₙ eₙ x` for every `x`, then `∫ ēₙ g = cₙ`. -/
theorem integral_conj_mul_of_hasSum_orthonormal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : ℕ → X → ℂ} (he : ∀ n, MemLp (e n) 2 μ)
    (horth : ∀ m n, ∫ x, conj (e m x) * e n x ∂μ = if m = n then 1 else 0)
    {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖ ^ 2) {g : X → ℂ}
    (hg : ∀ x, HasSum (fun n => c n * e n x) (g x)) (n : ℕ) :
    ∫ x, conj (e n x) * g x ∂μ = c n := by
  obtain ⟨S, hSg, -, hcoeff⟩ := exists_hasSum_toLp_of_hasSum he horth hc hg
  rw [← hcoeff n, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hSg, (he n).coeFn_toLp] with x hz hn
  rw [hz, hn, RCLike.inner_apply, mul_comm]

/-- The function `zⁿ e^{-|z|²/2}/√(π n!)`. -/
noncomputable def gaussianMonomial (n : ℕ) (z : ℂ) : ℂ :=
  z ^ n * (Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) / (Real.sqrt (Real.pi * n.factorial) : ℝ)

/-- The monomials with their Gaussian weight are continuous. -/
theorem continuous_gaussianMonomial (n : ℕ) : Continuous (gaussianMonomial n) := by
  unfold gaussianMonomial
  fun_prop

private theorem norm_sq_gaussianMonomial (n : ℕ) (z : ℂ) :
    ‖gaussianMonomial n z‖ ^ 2
      = (‖z‖ ^ (2 * n : ℝ) * Real.exp (-‖z‖ ^ (2 : ℝ))) / (Real.pi * n.factorial) := by
  have h : Real.exp (-(‖z‖ ^ 2 / 2)) ^ 2 = Real.exp (-‖z‖ ^ 2) := by
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  have hp : ‖z‖ ^ (2 * n : ℝ) = (‖z‖ ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [gaussianMonomial, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    mul_pow, h, Real.sq_sqrt (by positivity), hp, Real.rpow_two]

private theorem integral_norm_sq_gaussianMonomial (n : ℕ) :
    ∫ z, ‖gaussianMonomial n z‖ ^ 2 = 1 := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2 * n) one_le_two
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hG : Real.Gamma ((2 * n + 2) / 2) = n.factorial := by
    rw [← Real.Gamma_nat_eq_factorial]
    congr 1
    ring
  simp only [norm_sq_gaussianMonomial]
  rw [integral_div, h, hG]
  have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

/-- The monomials with their Gaussian weight are square integrable. -/
theorem memLp_gaussianMonomial (n : ℕ) : MemLp (gaussianMonomial n) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm
    (continuous_gaussianMonomial n).aestronglyMeasurable]
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_norm_sq_gaussianMonomial]
  exact one_ne_zero

/-- **The monomials with a Gaussian weight are orthonormal** in `L²(ℂ)`. -/
theorem integral_conj_gaussianMonomial_mul (m n : ℕ) :
    ∫ z, conj (gaussianMonomial m z) * gaussianMonomial n z = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h
    have hpt : ∀ z, conj (gaussianMonomial m z) * gaussianMonomial m z
        = ((‖gaussianMonomial m z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [hpt]
    rw [integral_complex_ofReal, integral_norm_sq_gaussianMonomial, Complex.ofReal_one]
  · set d : ℤ := (n : ℤ) - m with hd
    have hd0 : (d : ℝ) ≠ 0 := by
      rw [Int.cast_ne_zero, hd, sub_ne_zero]
      exact_mod_cast Ne.symm h
    set ω : Circle := Circle.exp (Real.pi / d) with hω
    have hω0 : (ω : ℂ) ≠ 0 := Circle.coe_ne_zero ω
    have hpow : conj (ω : ℂ) ^ m * (ω : ℂ) ^ n = -1 := by
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_pow, inv_mul_eq_div,
        ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hω0, ← hd, hω, Circle.coe_exp,
        ← Complex.exp_intCast_mul, ← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      field_simp
    have hrot : ∀ z, conj (gaussianMonomial m ((ω : ℂ) * z)) * gaussianMonomial n ((ω : ℂ) * z)
        = -(conj (gaussianMonomial m z) * gaussianMonomial n z) := by
      intro z
      have hz : ‖(ω : ℂ) * z‖ = ‖z‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
      rw [← neg_one_mul, ← hpow]
      simp only [gaussianMonomial, hz, mul_pow, map_div₀, map_mul, map_pow, Complex.conj_ofReal]
      ring
    have hinv := (rotation ω).measurePreserving.integral_comp
      (rotation ω).toHomeomorph.measurableEmbedding
      fun z => conj (gaussianMonomial m z) * gaussianMonomial n z
    simp only [rotation_apply, hrot, integral_neg] at hinv
    exact CharZero.neg_eq_self_iff.mp hinv

end PhysicsMath.Mathematics
