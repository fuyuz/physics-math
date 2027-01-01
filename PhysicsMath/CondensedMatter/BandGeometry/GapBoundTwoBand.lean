module

public import PhysicsMath.CondensedMatter.BandGeometry.GapBound
public import PhysicsMath.CondensedMatter.ChernInsulators.Examples.QiWuZhang

/-!
# The bound on the gap for two bands and for the Qi–Wu–Zhang model

For `H = d(k) · σ` with the gap `|d| ≥ Δ` everything is explicit: the energies are `±|d|`, every
transition of the lower band costs `2|d|`, so that `W_ii = 2|d| g_ii`, and
`tr (P ∂_i² H) = -n · ∂_i² d` with `n = d/|d|`.

For the Qi–Wu–Zhang model `d = (sin k₁, sin k₂, m - cos k₁ - cos k₂)` with `0 < m < 2` one has
`|d| ≥ min (m, 2 - m)` and `|C| = 1`, hence

`4π min (m, 2 - m) ≤ ½ ∫∫ ∑_i (-n · ∂_i² d)`.

## Physical assumptions
Those of `ChernInsulators/TwoBand.lean` and `GapBound.lean`.

## Main results
- `isGappedBand_lowerBand`
- `bandMoment_lowerBand`: `W_ii = 2|d| g_ii`
- `diamagneticTerm_lowerBand`
- `QiWuZhang.four_pi_mul_gap_le`

## Not covered
Whether the bound is attained, and the best lower bound of the gap for other parameters: for
Qi–Wu–Zhang only `0 < m < 2` is treated.

## References
- X.-L. Qi, Y.-S. Wu, S.-C. Zhang, *Topological quantization of the spin Hall effect in
  two-dimensional paramagnetic semiconductors*, Phys. Rev. B **74**, 085308 (2006)
- Y. Onishi, L. Fu, *Fundamental bound on topological gap*, Phys. Rev. X **14**, 011052 (2024)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.BandGeometry

open Matrix Complex
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open scoped Real ComplexOrder

variable {d : ℝ × ℝ → Fin 3 → ℝ}

private theorem mul_lowerBand (hd : IsGappedTwoBand d) (k : ℝ × ℝ) :
    twoBandHamiltonian d k * lowerBand d k = -(dNorm d k : ℂ) • lowerBand d k
      ∧ lowerBand d k * twoBandHamiltonian d k = -(dNorm d k : ℂ) • lowerBand d k := by
  have h := hd.twoBandHamiltonian_mul_lowerBand k
  refine ⟨h, ?_⟩
  have h' := congrArg conjTranspose h
  rwa [conjTranspose_mul, (hd.isBand.isHermitian k).eq,
    show (twoBandHamiltonian d k)ᴴ = twoBandHamiltonian d k from (isHermitian_sigmaDot _).eq,
    conjTranspose_smul, (hd.isBand.isHermitian k).eq, star_neg, star_def, conj_ofReal] at h'

/-- `H = |d| (1 - 2P)`. -/
private theorem twoBandHamiltonian_eq (hd : IsGappedTwoBand d) (k : ℝ × ℝ) :
    twoBandHamiltonian d k = (dNorm d k : ℂ) • (1 - (2 : ℂ) • lowerBand d k) := by
  have h0 : (dNorm d k : ℂ) ≠ 0 := by exact_mod_cast (hd.dNorm_pos k).ne'
  have e : 1 - (2 : ℂ) • lowerBand d k = sigmaDot (unitVector d k) := by
    rw [lowerBand, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, sub_sub_cancel]
  rw [e, twoBandHamiltonian, sigmaDot, sigmaDot, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, unitVector, ofReal_div, mul_div_cancel₀ _ h0]

/-- The lower band of a two-band model with `|d| ≥ Δ` is a gapped band, with the filled energies
below `-Δ` and the empty ones above `Δ`. -/
theorem isGappedBand_lowerBand (hd : IsGappedTwoBand d) {Δ : ℝ} (hΔ : ∀ k, Δ ≤ dNorm d k) :
    IsGappedBand (twoBandHamiltonian d) (lowerBand d) (-Δ) Δ where
  band := hd.isBand
  smooth k a b := by
    have h : ContDiff ℝ 2 fun k => twoBandHamiltonian d k a b := by
      simp only [twoBandHamiltonian, sigmaDot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact ContDiff.sum fun i _ => (ofRealCLM.contDiff.comp (hd.smooth i)).mul contDiff_const
    exact h.contDiffAt
  periodic₁ k := by rw [twoBandHamiltonian, twoBandHamiltonian, hd.periodic_fst]
  periodic₂ k := by rw [twoBandHamiltonian, twoBandHamiltonian, hd.periodic_snd]
  isHermitian k := isHermitian_sigmaDot _
  commute k := (mul_lowerBand hd k).1.trans (mul_lowerBand hd k).2.symm
  le_filled k := by
    have idem := hd.isBand.idem k
    have psd : (lowerBand d k).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self (lowerBand d k)
      rwa [(hd.isBand.isHermitian k).eq, idem] at this
    have e : ((-Δ : ℝ) : ℂ) • lowerBand d k - twoBandHamiltonian d k * lowerBand d k
        = (dNorm d k - Δ) • lowerBand d k := by
      rw [(mul_lowerBand hd k).1, ← sub_smul, ← Complex.coe_smul (dNorm d k - Δ)]
      congr 1
      push_cast
      ring
    rw [e]
    exact psd.smul (sub_nonneg.2 (hΔ k))
  ge_empty k := by
    have idem := hd.isBand.idem k
    have i1 : (1 - lowerBand d k) * (1 - lowerBand d k) = 1 - lowerBand d k :=
      IsIdempotentElem.one_sub idem
    have psd : (1 - lowerBand d k).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self (1 - lowerBand d k)
      rwa [((isHermitian_one).sub (hd.isBand.isHermitian k)).eq, i1] at this
    have e : twoBandHamiltonian d k * (1 - lowerBand d k)
          - ((Δ : ℝ) : ℂ) • (1 - lowerBand d k)
        = (dNorm d k - Δ) • (1 - lowerBand d k) := by
      have h : twoBandHamiltonian d k * (1 - lowerBand d k)
          = (dNorm d k : ℂ) • (1 - lowerBand d k) := by
        rw [Matrix.mul_sub, Matrix.mul_one, (mul_lowerBand hd k).1, twoBandHamiltonian_eq hd]
        module
      rw [h, ← sub_smul, ← Complex.coe_smul (dNorm d k - Δ), ofReal_sub]
    rw [e]
    exact psd.smul (sub_nonneg.2 (hΔ k))

/-- **Every transition of the lower band costs `2|d|`**: `W_ii = 2|d| g_ii`. -/
theorem bandMoment_lowerBand (hd : IsGappedTwoBand d) (i : Fin 2) (k : ℝ × ℝ) :
    bandMoment (lowerBand d) (twoBandHamiltonian d) i k
      = 2 * dNorm d k * quantumMetric (lowerBand d) k i i := by
  set P := lowerBand d k with hP
  set X := bandTangent (lowerBand d) i k with hX
  have idem : P * P = P := hd.isBand.idem k
  have hPX : P * X = 0 := by
    rw [hX, bandTangent, ← hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_sub,
      Matrix.mul_one, idem, sub_self, Matrix.zero_mul, Matrix.zero_mul]
  have hXP : X * P = X := by rw [hX, bandTangent, ← hP, Matrix.mul_assoc, idem]
  have comm : twoBandHamiltonian d k * X - X * twoBandHamiltonian d k
      = (2 * dNorm d k : ℂ) • X := by
    rw [twoBandHamiltonian_eq hd, ← hP]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hPX, hXP]
    module
  rw [bandMoment, ← hX, comm, Matrix.mul_smul, trace_smul, smul_eq_mul,
    show (2 * dNorm d k : ℂ) = ((2 * dNorm d k : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul,
    quantumMetric_eq_trace_tangent hd.isBand, ← hX]

private theorem matrixDeriv_sigmaDot {v : ℝ × ℝ → Fin 3 → ℝ} {k e : ℝ × ℝ}
    (hv : ∀ a, DifferentiableAt ℝ (fun q => v q a) k) :
    matrixDeriv e (fun q => sigmaDot (v q)) k
      = sigmaDot fun a => fderiv ℝ (fun q => v q a) k e := by
  ext i j
  have h : ∀ a : Fin 3, HasFDerivAt (fun q => (v q a : ℂ) * pauliSigma a i j)
      (pauliSigma a i j • ofRealCLM.comp (fderiv ℝ (fun q => v q a) k)) k := fun a =>
    (ofRealCLM.hasFDerivAt.comp k (hv a).hasFDerivAt).mul_const _
  simp only [matrixDeriv_apply, sigmaDot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [(HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => h a).fderiv, _root_.sum_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The integrand of the f-sum rule: `tr (P ∂_i² H) = -n · ∂_i² d`. -/
theorem diamagneticTerm_lowerBand (hd : IsGappedTwoBand d) (i : Fin 2) (k : ℝ × ℝ) :
    diamagneticTerm (lowerBand d) (twoBandHamiltonian d) i k
      = -∑ a, unitVector d k a * fderiv ℝ
        (fun q => fderiv ℝ (fun r => d r a) q (direction i)) k (direction i) := by
  have h1 : ∀ a q, DifferentiableAt ℝ (fun r => d r a) q := fun a q =>
    (hd.smooth a).differentiable two_ne_zero q
  have h2 : ∀ a, DifferentiableAt ℝ (fun q => fderiv ℝ (fun r => d r a) q (direction i)) k :=
    fun a => ((((hd.smooth a).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
      k).clm_apply (differentiableAt_const _)
  have D1 : matrixDeriv (direction i) (twoBandHamiltonian d)
      = fun q => sigmaDot fun a => fderiv ℝ (fun r => d r a) q (direction i) :=
    funext fun q => matrixDeriv_sigmaDot (v := d) fun a => h1 a q
  have tr : ∀ u v : Fin 3 → ℝ,
      ((2 : ℂ)⁻¹ • (1 - sigmaDot u) * sigmaDot v).trace = ((-∑ a, u a * v a : ℝ) : ℂ) := by
    intro u v
    simp only [sigmaDot_eq_of, Matrix.trace_fin_two, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, empty_val', one_apply_eq,
      ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, one_ne_zero]
    push_cast
    linear_combination ((u 1 : ℂ) * v 1) * I_sq
  rw [diamagneticTerm, D1, matrixDeriv_sigmaDot h2, lowerBand, tr, ofReal_re]

namespace QiWuZhang

open PhysicsMath.CondensedMatter.ChernInsulators.QiWuZhang

private theorem le_dNorm {m : ℝ} (h0 : 0 < m) (k : ℝ × ℝ) :
    min m (2 - m) ≤ dNorm (ChernInsulators.QiWuZhang.d m) k := by
  have hc1 := Real.neg_one_le_cos k.1
  have hc1' := Real.cos_le_one k.1
  have hc2 := Real.neg_one_le_cos k.2
  have hc2' := Real.cos_le_one k.2
  have e : ∑ i, ChernInsulators.QiWuZhang.d m k i ^ 2
      = 2 + m ^ 2 - 2 * m * (Real.cos k.1 + Real.cos k.2) + 2 * Real.cos k.1 * Real.cos k.2 := by
    simp only [ChernInsulators.QiWuZhang.d, Fin.sum_univ_three, cons_val_zero, cons_val_one,
      cons_val]
    linear_combination Real.sin_sq_add_cos_sq k.1 + Real.sin_sq_add_cos_sq k.2
  have a : 0 ≤ (1 - Real.cos k.1) * (1 - Real.cos k.2) :=
    mul_nonneg (by linarith) (by linarith)
  have b : 0 ≤ (1 + Real.cos k.1) * (1 + Real.cos k.2) :=
    mul_nonneg (by linarith) (by linarith)
  have c : 0 ≤ (1 - Real.cos k.1) * (1 + Real.cos k.2) :=
    mul_nonneg (by linarith) (by linarith)
  have f : 0 ≤ (1 + Real.cos k.1) * (1 - Real.cos k.2) :=
    mul_nonneg (by linarith) (by linarith)
  refine Real.le_sqrt_of_sq_le ?_
  rw [e]
  rcases le_total m 1 with hm | hm
  · rw [min_eq_left (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + m) a,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - m) b]
  · rw [min_eq_right (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) b,
      mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) c,
      mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) f]

/-- **The bound on the gap in the Qi–Wu–Zhang model**: for `0 < m < 2`, where `|C| = 1` and the
gap is at least `2 min (m, 2 - m)`,
`4π min (m, 2 - m) ≤ ½ ∫∫ ∑_i tr (P ∂_i² H)`. -/
theorem four_pi_mul_gap_le {m : ℝ} (h0 : 0 < m) (h2 : m < 2) :
    4 * π * min m (2 - m)
      ≤ (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        ∑ i, diamagneticTerm (lowerBand (ChernInsulators.QiWuZhang.d m))
          (twoBandHamiltonian (ChernInsulators.QiWuZhang.d m)) i (x, y)) / 2 := by
  have hd := isGapped (m := m) (by linarith) h0.ne' h2.ne
  have h := (isGappedBand_lowerBand hd (le_dNorm h0)).two_pi_mul_gap_mul_chern_le
    (by linarith [le_min h0.le (by linarith : (0 : ℝ) ≤ 2 - m)])
  rw [chernNumber_of_pos_of_lt_two h0 h2, norm_one] at h
  linarith

end QiWuZhang

end PhysicsMath.CondensedMatter.BandGeometry
