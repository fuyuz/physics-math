module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.QuantumMechanics.Entropy.Composite

/-!
# Monotonicity and joint convexity of the relative entropy

Discarding a part of a system cannot increase the relative entropy (**monotonicity** under partial
trace), and the relative entropy is jointly convex in its two arguments.

Both follow from a variational formula. With the eigenvalues `λᵢ`, `μⱼ` and eigenvectors `eᵢ`,
`fⱼ` of `ρ` and `σ`,

`D(ρ‖σ) = ∫₀^∞ (Q_t(ρ, σ) - 1/(1+t)) dt`, `Q_t = ∑ i j, |⟪eᵢ, fⱼ⟫|² λᵢ² / (μⱼ + t λᵢ)`,

and `Q_t` is the maximum over all operators `X` of
`2 Re Tr (ρ X) - Re Tr (σ X X†) - t Re Tr (ρ X† X)`, which is linear in `(ρ, σ)`. An operator `X`
on a part of the system is also an operator `X ⊗ 1` on the whole, so the maximum over the whole is
at least as large. This is Kosaki's variational expression; no operator convexity or Lieb's
concavity theorem is needed.

## Restriction: finite dimensions
All Hilbert spaces are finite-dimensional.

## Main results
- `relativeEntropy_reducedFst_le`: monotonicity under partial trace
- `relativeEntropy_mix_le`: joint convexity

## References
- H. Kosaki, *Relative entropy of states: a variational expression*, J. Operator Theory **16**,
  335 (1986)
- G. Lindblad, *Completely positive maps and entropy inequalities*, Commun. Math. Phys. **40**,
  147 (1975)
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder ComplexConjugate
open Real InnerProductSpace MeasureTheory Filter Topology Set

namespace PhysicsMath.QuantumMechanics.Entropy

open Foundations Composite MixedStates MixedStates.DensityOperator
  StatisticalMechanics.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (ρ σ : DensityOperator H)

/-! ### The variational expression -/

/-- The expression `2 Re Tr (ρ X) - Re Tr (σ X X†) - t Re Tr (ρ X† X)`. It is linear in the pair
of states. -/
noncomputable def variationalGain (t : ℝ) (X : H →L[ℂ] H) : ℝ :=
  2 * (tr (ρ.op * X)).re - (tr (σ.op * (X * star X))).re - t * (tr (ρ.op * (star X * X))).re

/-- `Q_t = ∑ i j, |⟪eᵢ, fⱼ⟫|² λᵢ² / (μⱼ + t λᵢ)`, the maximum of `variationalGain` for
`t > 0`. -/
noncomputable def variationalValue (t : ℝ) : ℝ :=
  ∑ i, ∑ j, overlap ρ σ i j * ρ.eigenvalues i ^ 2 / (σ.eigenvalues j + t * ρ.eigenvalues i)

/-- The expression in the eigenbases, with `xⱼᵢ = ⟪fⱼ, X eᵢ⟫`. -/
private theorem variationalGain_eq_sum (t : ℝ) (X : H →L[ℂ] H) :
    variationalGain ρ σ t X = ∑ i, ∑ j,
      (2 * (ρ.eigenvalues i * (⟪ρ.eigenvectorBasis i, σ.eigenvectorBasis j⟫_ℂ
          * ⟪σ.eigenvectorBasis j, X (ρ.eigenvectorBasis i)⟫_ℂ).re)
        - (σ.eigenvalues j + t * ρ.eigenvalues i)
          * ‖⟪σ.eigenvectorBasis j, X (ρ.eigenvectorBasis i)⟫_ℂ‖ ^ 2) := by
  set e := ρ.eigenvectorBasis with he
  set f := σ.eigenvectorBasis with hf
  have h1 : (tr (ρ.op * X)).re
      = ∑ i, ∑ j, ρ.eigenvalues i * (⟪e i, f j⟫_ℂ * ⟪f j, X (e i)⟫_ℂ).re := by
    rw [tr_mul_comm, tr_eq_sum_inner e, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, he, ρ.op_apply_eigenvectorBasis, map_smul, inner_smul_right,
      Complex.re_ofReal_mul, ← he, ← Finset.mul_sum, ← Complex.re_sum, f.sum_inner_mul_inner]
  have h2 : (tr (σ.op * (X * star X))).re
      = ∑ i, ∑ j, σ.eigenvalues j * ‖⟪f j, X (e i)⟫_ℂ‖ ^ 2 := by
    rw [tr_mul_comm, tr_eq_sum_inner f, Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_apply_eq_comp, hf, σ.op_apply_eigenvectorBasis, map_smul, inner_smul_right,
      Complex.re_ofReal_mul, ← hf, ← Finset.mul_sum]
    congr 1
    have : ⟪f j, (X * star X) (f j)⟫_ℂ = ⟪star X (f j), star X (f j)⟫_ℂ := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    rw [this, ← RCLike.re_to_complex, inner_self_eq_norm_sq, ← e.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      norm_inner_symm]
  have h3 : (tr (ρ.op * (star X * X))).re
      = ∑ i, ∑ j, ρ.eigenvalues i * ‖⟪f j, X (e i)⟫_ℂ‖ ^ 2 := by
    rw [tr_mul_comm, tr_eq_sum_inner e, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, he, ρ.op_apply_eigenvectorBasis, map_smul, inner_smul_right,
      Complex.re_ofReal_mul, ← he, ← Finset.mul_sum, f.sum_sq_norm_inner_right,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  rw [variationalGain, h1, h2, h3]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {ρ σ}

/-- Every operator gives at most `Q_t`. -/
theorem variationalGain_le {t : ℝ} (ht : 0 < t) (X : H →L[ℂ] H) :
    variationalGain ρ σ t X ≤ variationalValue ρ σ t := by
  rw [variationalGain_eq_sum, variationalValue]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  set l := ρ.eigenvalues i with hl
  set m := σ.eigenvalues j with hm
  set a := ⟪ρ.eigenvectorBasis i, σ.eigenvectorBasis j⟫_ℂ with ha
  set x := ⟪σ.eigenvectorBasis j, X (ρ.eigenvectorBasis i)⟫_ℂ with hx
  have hl0 : 0 ≤ l := ρ.eigenvalues_nonneg i
  have hm0 : 0 ≤ m := σ.eigenvalues_nonneg j
  have hov : overlap ρ σ i j = ‖a‖ ^ 2 := rfl
  rcases (add_nonneg hm0 (mul_nonneg ht.le hl0)).eq_or_lt with h | h
  · have hl' : l = 0 := by
      have : t * l = 0 := by linarith [mul_nonneg ht.le hl0]
      exact (mul_eq_zero.mp this).resolve_left ht.ne'
    have hm' : m = 0 := by rw [hl'] at h; linarith
    simp [hl', hm']
  rw [hov, le_div_iff₀ h]
  have hsq : 0 ≤ Complex.normSq (((m + t * l : ℝ) : ℂ) * x - (l : ℂ) * conj a) :=
    Complex.normSq_nonneg _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.conj_re, Complex.conj_im, Complex.mul_re] at hsq ⊢
  nlinarith [hsq]

variable (ρ σ)

/-- `Q_t` is attained. -/
theorem exists_variationalGain_eq (t : ℝ) :
    ∃ X : H →L[ℂ] H, variationalGain ρ σ t X = variationalValue ρ σ t := by
  classical
  set e := ρ.eigenvectorBasis with he
  set f := σ.eigenvectorBasis with hf
  set x : Fin (Module.finrank ℂ H) → Fin (Module.finrank ℂ H) → ℂ := fun j i =>
    ((ρ.eigenvalues i / (σ.eigenvalues j + t * ρ.eigenvalues i) : ℝ) : ℂ)
      * conj ⟪e i, f j⟫_ℂ with hx
  set X : H →L[ℂ] H := ∑ i, ∑ j, x j i • rankOne ℂ (f j) (e i) with hX
  have hXx : ∀ i j, ⟪f j, X (e i)⟫_ℂ = x j i := fun i j => by
    have h : X (e i) = ∑ k, x k i • f k := by
      rw [hX, _root_.sum_apply, Finset.sum_eq_single i]
      · rw [_root_.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_apply, rankOne_apply, e.inner_eq_one, one_smul]
      · intro l _ hl
        rw [_root_.sum_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [smul_apply, rankOne_apply, e.inner_eq_zero hl, zero_smul, smul_zero]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    rw [h, f.orthonormal.inner_right_fintype]
  refine ⟨X, ?_⟩
  rw [variationalGain_eq_sum, variationalValue]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← he, ← hf, hXx]
  set l := ρ.eigenvalues i with hl
  set m := σ.eigenvalues j with hm
  have hov : overlap ρ σ i j = Complex.normSq ⟪e i, f j⟫_ℂ := (Complex.normSq_eq_norm_sq _).symm
  have h1 : (⟪e i, f j⟫_ℂ * x j i).re = l / (m + t * l) * Complex.normSq ⟪e i, f j⟫_ℂ := by
    rw [hx]
    simp only [← hl, ← hm]
    rw [mul_left_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2 : ‖x j i‖ ^ 2 = (l / (m + t * l)) ^ 2 * Complex.normSq ⟪e i, f j⟫_ℂ := by
    rw [← Complex.normSq_eq_norm_sq, hx]
    simp only [← hl, ← hm]
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_conj, sq]
  rw [h1, h2, hov]
  by_cases h : m + t * l = 0
  · simp [h]
  · field_simp
    ring

/-! ### The integral representation -/

/-- `∫₀^∞ (λ/(μ + tλ) - 1/(1+t)) dt = log λ - log μ`. -/
private theorem integral_kernel {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    IntegrableOn (fun t => l / (m + t * l) - 1 / (1 + t)) (Ioi 0) ∧
      ∫ t in Ioi 0, (l / (m + t * l) - 1 / (1 + t)) = log l - log m := by
  set F : ℝ → ℝ := fun t => log (m + t * l) - log (1 + t) with hF
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F (l / (m + t * l) - 1 / (1 + t)) t := fun t (ht : 0 ≤ t) => by
    have h1 : 0 < m + t * l := by positivity
    have h2 : 0 < 1 + t := by positivity
    have d1 : HasDerivAt (fun t => m + t * l) l t := by
      simpa using ((hasDerivAt_id t).mul_const l).const_add m
    have d2 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id t).const_add 1
    exact (d1.log h1.ne').sub (d2.log h2.ne')
  have hlim : Tendsto F atTop (𝓝 (log l)) := by
    have h : Tendsto (fun t : ℝ => (m * t⁻¹ + l) / (t⁻¹ + 1)) atTop (𝓝 ((m * 0 + l) / (0 + 1))) :=
      ((tendsto_inv_atTop_zero.const_mul m).add_const l).div
        (tendsto_inv_atTop_zero.add_const 1) (by norm_num)
    rw [mul_zero, zero_add, zero_add, div_one] at h
    refine (h.log hl.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h1 : 0 < m + t * l := by positivity
    have h2 : 0 < 1 + t := by positivity
    have : (m * t⁻¹ + l) / (t⁻¹ + 1) = (m + t * l) / (1 + t) := by
      field_simp
    rw [this, log_div h1.ne' h2.ne']
  have hF0 : F 0 = log m := by simp [hF]
  have hfrac : ∀ t : ℝ, 0 < t → l / (m + t * l) - 1 / (1 + t)
      = (l - m) / ((m + t * l) * (1 + t)) := fun t ht => by
    have h1 : 0 < m + t * l := by positivity
    have h2 : 0 < 1 + t := by positivity
    rw [div_sub_div _ _ h1.ne' h2.ne']
    ring
  have hint : IntegrableOn (fun t => l / (m + t * l) - 1 / (1 + t)) (Ioi 0) := by
    rcases le_total m l with h | h
    · refine integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t (ht : 0 < t) => ?_) hlim
      rw [hfrac t ht]
      exact div_nonneg (by linarith) (by positivity)
    · refine integrableOn_Ioi_deriv_of_nonpos' hderiv (fun t (ht : 0 < t) => ?_) hlim
      rw [hfrac t ht]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim, hF0]

variable {ρ σ}

/-- **The relative entropy as an integral** of `Q_t - 1/(1+t)`. -/
theorem relativeEntropy_eq_integral (h : SupportedOn ρ σ) :
    IntegrableOn (fun t => variationalValue ρ σ t - 1 / (1 + t)) (Ioi 0) ∧
      relativeEntropy ρ σ = ∫ t in Ioi 0, (variationalValue ρ σ t - 1 / (1 + t)) := by
  set w := fun i j => overlap ρ σ i j with hw
  have hsum : ∀ t : ℝ, variationalValue ρ σ t - 1 / (1 + t)
      = ∑ i, ∑ j, w i j * ρ.eigenvalues i *
        (ρ.eigenvalues i / (σ.eigenvalues j + t * ρ.eigenvalues i) - 1 / (1 + t)) := fun t => by
    have h1 : ∑ i, ∑ j, w i j * ρ.eigenvalues i = 1 := by
      simp only [hw, ← Finset.sum_mul, sum_overlap_right, one_mul, ρ.sum_eigenvalues]
    have h2 : 1 / (1 + t) = ∑ i, ∑ j, w i j * ρ.eigenvalues i * (1 / (1 + t)) := by
      rw [show ∑ i, ∑ j, w i j * ρ.eigenvalues i * (1 / (1 + t))
          = (∑ i, ∑ j, w i j * ρ.eigenvalues i) * (1 / (1 + t)) by simp only [Finset.sum_mul],
        h1, one_mul]
    conv_lhs => rw [h2]
    rw [variationalValue, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hw]; ring
  have hterm : ∀ i j,
      IntegrableOn (fun t => w i j * ρ.eigenvalues i *
        (ρ.eigenvalues i / (σ.eigenvalues j + t * ρ.eigenvalues i) - 1 / (1 + t))) (Ioi 0) ∧
      ∫ t in Ioi 0, w i j * ρ.eigenvalues i *
          (ρ.eigenvalues i / (σ.eigenvalues j + t * ρ.eigenvalues i) - 1 / (1 + t))
        = w i j * (ρ.eigenvalues i * log (ρ.eigenvalues i)
          - ρ.eigenvalues i * log (σ.eigenvalues j)) := by
    intro i j
    by_cases h0 : w i j * ρ.eigenvalues i = 0
    · have h0' : w i j * (ρ.eigenvalues i * log (ρ.eigenvalues i)
          - ρ.eigenvalues i * log (σ.eigenvalues j)) = 0 := by
        rw [← mul_sub, ← mul_assoc, h0, zero_mul]
      simp [h0, h0']
    have hl : 0 < ρ.eigenvalues i :=
      (ρ.eigenvalues_nonneg i).lt_of_ne' (right_ne_zero_of_mul h0)
    have hm : 0 < σ.eigenvalues j := (σ.eigenvalues_nonneg j).lt_of_ne' fun hj =>
      hl.ne' (eigenvalues_eq_zero_of_supportedOn h hj (left_ne_zero_of_mul h0))
    have hk := integral_kernel hl hm
    refine ⟨hk.1.const_mul _, ?_⟩
    rw [integral_const_mul, hk.2]
    ring
  have hint : ∀ i, IntegrableOn (fun t => ∑ j, w i j * ρ.eigenvalues i *
      (ρ.eigenvalues i / (σ.eigenvalues j + t * ρ.eigenvalues i) - 1 / (1 + t))) (Ioi 0) :=
    fun i => integrable_finsetSum _ fun j _ => (hterm i j).1
  refine ⟨?_, ?_⟩
  · simp only [hsum]
    exact integrable_finsetSum _ fun i _ => hint i
  · simp only [hsum]
    rw [integral_finsetSum _ fun i _ => hint i, relativeEntropy_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hterm i j).1]
    exact Finset.sum_congr rfl fun j _ => (hterm i j).2.symm

/-! ### Joint convexity -/

omit [CompleteSpace H] in
/-- The support condition is preserved under mixing. -/
theorem supportedOn_mix {κ : Type*} [Fintype κ] {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hsum : ∑ k, w k = 1) {ρ σ : κ → DensityOperator H} (h : ∀ k, SupportedOn (ρ k) (σ k)) :
    SupportedOn (mix w hw hsum ρ) (mix w hw hsum σ) := by
  intro v hv
  have hexp : ∀ τ : κ → DensityOperator H, (⟪v, (mix w hw hsum τ).op v⟫_ℂ).re
      = ∑ k, w k * (⟪v, (τ k).op v⟫_ℂ).re := fun τ => by
    simp only [mix, _root_.sum_apply, smul_apply, inner_sum, inner_smul_right, Complex.re_sum,
      Complex.re_ofReal_mul]
  have h0 := hexp σ
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ w k * (⟪v, (σ k).op v⟫_ℂ).re := fun k _ =>
    mul_nonneg (hw k) ((σ k).isPositive.re_inner_nonneg_right v)
  rw [hv, inner_zero_right, Complex.zero_re, eq_comm, Finset.sum_eq_zero_iff_of_nonneg hnn] at h0
  have hk : ∀ k, (w k : ℂ) • (ρ k).op v = 0 := fun k => by
    rcases mul_eq_zero.mp (h0 k (Finset.mem_univ k)) with h1 | h1
    · rw [h1, Complex.ofReal_zero, zero_smul]
    · rw [h k v (apply_eq_zero_of_re_inner_eq_zero _ h1), smul_zero]
  simp only [mix, _root_.sum_apply, smul_apply, hk, Finset.sum_const_zero]

/-- **The relative entropy is jointly convex.** -/
theorem relativeEntropy_mix_le {κ : Type*} [Fintype κ] {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hsum : ∑ k, w k = 1) {ρ σ : κ → DensityOperator H} (h : ∀ k, SupportedOn (ρ k) (σ k)) :
    relativeEntropy (mix w hw hsum ρ) (mix w hw hsum σ)
      ≤ ∑ k, w k * relativeEntropy (ρ k) (σ k) := by
  have hmix := relativeEntropy_eq_integral (supportedOn_mix hw hsum h)
  have hk := fun k => relativeEntropy_eq_integral (h k)
  have hint : ∀ k, IntegrableOn
      (fun t => w k * (variationalValue (ρ k) (σ k) t - 1 / (1 + t))) (Ioi 0) :=
    fun k => (hk k).1.const_mul _
  have hR : ∑ k, w k * relativeEntropy (ρ k) (σ k)
      = ∫ t in Ioi 0, ∑ k, w k * (variationalValue (ρ k) (σ k) t - 1 / (1 + t)) := by
    rw [integral_finsetSum _ fun k _ => hint k]
    exact Finset.sum_congr rfl fun k _ => by rw [(hk k).2, integral_const_mul]
  rw [hmix.2, hR]
  refine setIntegral_mono_on hmix.1 (integrable_finsetSum _ fun k _ => hint k) measurableSet_Ioi
    fun t (ht : 0 < t) => ?_
  obtain ⟨X, hX⟩ := exists_variationalGain_eq (mix w hw hsum ρ) (mix w hw hsum σ) t
  have hlin : variationalGain (mix w hw hsum ρ) (mix w hw hsum σ) t X
      = ∑ k, w k * variationalGain (ρ k) (σ k) t X := by
    have htr : ∀ (τ : κ → DensityOperator H) (A : H →L[ℂ] H),
        (tr ((mix w hw hsum τ).op * A)).re = ∑ k, w k * (tr ((τ k).op * A)).re :=
      fun τ A => expectation_mix w hw hsum τ A
    simp only [variationalGain, htr, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h1 : ∑ k, w k * (variationalValue (ρ k) (σ k) t - 1 / (1 + t))
      = (∑ k, w k * variationalValue (ρ k) (σ k) t) - 1 / (1 + t) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [h1, ← hX, hlin]
  exact sub_le_sub_right (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (variationalGain_le ht X) (hw k)) _

/-! ### Monotonicity under partial trace -/

section PartialTrace

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]
variable {ρ σ : DensityOperator (H₁ ⊗[ℂ] H₂)}

omit [CompleteSpace H₂] in
/-- The support condition is preserved under the partial trace. -/
theorem supportedOn_reducedFst (h : SupportedOn ρ σ) :
    SupportedOn ρ.reducedFst σ.reducedFst := by
  intro v hv
  set f := stdOrthonormalBasis ℂ H₂
  have h0 := inner_reducedFst σ f v v
  rw [hv, inner_zero_right] at h0
  have h1 := congrArg Complex.re h0
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ (⟪v ⊗ₜ[ℂ] f k, σ.op (v ⊗ₜ[ℂ] f k)⟫_ℂ).re := fun k _ =>
    σ.isPositive.re_inner_nonneg_right _
  rw [Complex.zero_re, Complex.re_sum, eq_comm, Finset.sum_eq_zero_iff_of_nonneg hnn] at h1
  have h2 : (⟪v, ρ.reducedFst.op v⟫_ℂ).re = 0 := by
    rw [inner_reducedFst ρ f, Complex.re_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [h _ (apply_eq_zero_of_re_inner_eq_zero σ (h1 k hk)), inner_zero_right, Complex.zero_re]
  exact apply_eq_zero_of_re_inner_eq_zero _ h2

/-- An operator `X` on the first part gives the same value as `X ⊗ 1` on the whole. -/
private theorem variationalGain_rTensor (t : ℝ) (X : H₁ →L[ℂ] H₁) :
    variationalGain ρ.reducedFst σ.reducedFst t X = variationalGain ρ σ t (X.rTensor H₂) := by
  have hstar : star (X.rTensor H₂) = (star X).rTensor H₂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_rTensor,
      ← ContinuousLinearMap.star_eq_adjoint]
  have hmul : ∀ A B : H₁ →L[ℂ] H₁, A.rTensor H₂ * B.rTensor H₂ = (A * B).rTensor H₂ :=
    fun A B => (ContinuousLinearMap.rTensor_mul H₂ A B).symm
  simp only [variationalGain, tr_reducedFst_mul, hstar, hmul]

/-- **Monotonicity of the relative entropy**: discarding the second part of the system cannot
increase it. -/
theorem relativeEntropy_reducedFst_le (h : SupportedOn ρ σ) :
    relativeEntropy ρ.reducedFst σ.reducedFst ≤ relativeEntropy ρ σ := by
  have hA := relativeEntropy_eq_integral (supportedOn_reducedFst h)
  have hAB := relativeEntropy_eq_integral h
  rw [hA.2, hAB.2]
  refine setIntegral_mono_on hA.1 hAB.1 measurableSet_Ioi fun t (ht : 0 < t) => ?_
  obtain ⟨X, hX⟩ := exists_variationalGain_eq ρ.reducedFst σ.reducedFst t
  rw [← hX, variationalGain_rTensor]
  exact sub_le_sub_right (variationalGain_le ht _) _

end PartialTrace

end PhysicsMath.QuantumMechanics.Entropy
