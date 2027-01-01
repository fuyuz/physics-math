module

public import PhysicsMath.CondensedMatter.BandGeometry.OpticalMoments
public import PhysicsMath.CondensedMatter.BandGeometry.Roy
public import PhysicsMath.Mathematics.TorusTotalDerivative

/-!
# A band with a Chern number cannot have an arbitrarily large gap

Let the filled states of a periodic Bloch Hamiltonian `H(k)` be separated from the empty ones by a
gap `E_g`. Then the first moment `W_ii` of the optical absorption is at least `E_g` times the
metric `g_ii`, because every transition costs at least `E_g`. On the other hand
`tr (∂_i P ∂_i H) = -2 W_ii`, and the integral of `∂_i tr (P ∂_i H)` over the zone vanishes, so
that the **f-sum rule** holds:

`∫∫ W_ii = ½ ∫∫ tr (P ∂_i² H)`.

Hence `E_g ∫∫ tr g ≤ ½ ∫∫ tr (P (∂₁² + ∂₂²) H)`, and with Roy's inequality

`2π |C| E_g ≤ ½ ∫∫ tr (P (∂₁² + ∂₂²) H)` (Onishi, Fu).

The right-hand side is the integrated inverse mass of the filled states. For free electrons of
mass `m` (a plane-wave Hamiltonian `ħ²(k+G)²/2m + V` on finitely many `G`) the integrand is
`ħ²/m` times the number of filled bands at each momentum, which gives the form
`E_g ≤ 2πħ²n/(m|C|)` of Onishi and Fu. No finite matrix of this form is periodic in `k`, so this
last step is not a theorem here; the bound is proved with the right-hand side above.

## Physical assumptions
Non-interacting electrons in a crystal, translation invariance, zero temperature. The periodic
Hamiltonian `H(k)` with its filled bands is an input.

## Main definitions
- `IsGappedBand H P μ₋ μ₊`: filled states below `μ₋`, empty states above `μ₊`
- `diamagneticTerm P H i k`: `tr (P ∂_i² H)`

## Main results
- `IsGappedBand.gap_mul_metric_le_moment`: `(μ₊ - μ₋) g_ii ≤ W_ii`
- `IsGappedBand.trace_deriv_mul_deriv`: `tr (∂_i P ∂_i H) = -2 W_ii`
- `IsGappedBand.integral_bandMoment`: **the f-sum rule**
- `IsGappedBand.gap_mul_integral_metric_le`
- `IsGappedBand.two_pi_mul_gap_mul_chern_le`: **`2π |C| E_g ≤ ½ ∫∫ tr (P ∇²H)`**

## Not covered
Interactions, disorder, and the continuum with its unbounded Hamiltonian.

## References
- Y. Onishi, L. Fu, *Fundamental bound on topological gap*, Phys. Rev. X **14**, 011052 (2024)
- I. Souza, T. Wilkens, R. M. Martin, *Polarization and localization in insulators: generating
  function approach*, Phys. Rev. B **62**, 1666 (2000)
- R. Roy, *Band geometry of fractional topological insulators*, Phys. Rev. B **90**, 165139 (2014)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.BandGeometry

open Matrix Complex
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open scoped Real ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A periodic Bloch Hamiltonian `H(k)` whose filled states, with the projection `P(k)`, have
energies at most `μ₋`, and whose empty states have energies at least `μ₊`. -/
structure IsGappedBand (H P : ℝ × ℝ → Matrix n n ℂ) (μm μp : ℝ) : Prop where
  /-- The filled states form a band. -/
  band : IsBand P
  /-- The Hamiltonian is twice continuously differentiable. -/
  smooth : ∀ k, SmoothMatrixAt 2 H k
  /-- Period `2π` in the first momentum. -/
  periodic₁ : ∀ k, H (k + (2 * π, 0)) = H k
  /-- Period `2π` in the second momentum. -/
  periodic₂ : ∀ k, H (k + (0, 2 * π)) = H k
  /-- The Hamiltonian is Hermitian. -/
  isHermitian : ∀ k, (H k).IsHermitian
  /-- The filled states are made of eigenstates. -/
  commute : ∀ k, H k * P k = P k * H k
  /-- `H ≤ μ₋` on the filled states. -/
  le_filled : ∀ k, ((μm : ℂ) • P k - H k * P k).PosSemidef
  /-- `H ≥ μ₊` on the empty states. -/
  ge_empty : ∀ k, (H k * (1 - P k) - (μp : ℂ) • (1 - P k)).PosSemidef

/-- `tr (P ∂_i² H)`, the integrand of the f-sum rule: for free electrons `ħ²/m` times the number of
filled states. -/
noncomputable def diamagneticTerm (P H : ℝ × ℝ → Matrix n n ℂ) (i : Fin 2) (k : ℝ × ℝ) : ℝ :=
  (P k * matrixDeriv (direction i) (matrixDeriv (direction i) H) k).trace.re

namespace IsGappedBand

variable {H P : ℝ × ℝ → Matrix n n ℂ} {μm μp : ℝ} (h : IsGappedBand H P μm μp)
include h

private theorem differentiableAt_H (k : ℝ × ℝ) (a b : n) :
    DifferentiableAt ℝ (fun q => H q a b) k :=
  (h.smooth k).differentiableAt two_ne_zero a b

private theorem differentiableAt_P (k : ℝ × ℝ) (a b : n) :
    DifferentiableAt ℝ (fun q => P q a b) k :=
  (h.band.smooth k).differentiableAt two_ne_zero a b

/-- **Every transition costs at least the gap**: `(μ₊ - μ₋) g_ii ≤ W_ii`. -/
theorem gap_mul_metric_le_moment (i : Fin 2) (k : ℝ × ℝ) :
    (μp - μm) * quantumMetric P k i i ≤ bandMoment P H i k := by
  set X := bandTangent P i k with hX
  have hPX : (1 - P k) * X = X := by
    have e : (1 - P k) * (1 - P k) = 1 - P k := IsIdempotentElem.one_sub (h.band.idem k)
    rw [hX, bandTangent, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e]
  have hXP : X * P k = X := by
    rw [hX, bandTangent, Matrix.mul_assoc, h.band.idem]
  have hPXh : P k * Xᴴ = Xᴴ := by
    have := congrArg conjTranspose hXP
    rwa [conjTranspose_mul, (h.band.isHermitian k).eq] at this
  have up := (h.ge_empty k).conjTranspose_mul_mul_same X
  have low := (h.le_filled k).mul_mul_conjTranspose_same X
  have eup : Xᴴ * (H k * (1 - P k) - (μp : ℂ) • (1 - P k)) * X
      = Xᴴ * (H k * X) - (μp : ℂ) • (Xᴴ * X) := by
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc (H k), hPX,
      Matrix.mul_sub, Matrix.mul_smul]
  have elow : X * ((μm : ℂ) • P k - H k * P k) * Xᴴ
      = (μm : ℂ) • (X * Xᴴ) - X * (H k * Xᴴ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hPXh]
  have t1 := (Complex.nonneg_iff.1 (eup ▸ up).trace_nonneg).1
  have t2 := (Complex.nonneg_iff.1 (elow ▸ low).trace_nonneg).1
  have cyc : (X * (H k * Xᴴ)).trace = (Xᴴ * (X * H k)).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [trace_sub, trace_smul, sub_re, smul_eq_mul, re_ofReal_mul] at t1 t2
  rw [trace_mul_comm X, cyc] at t2
  rw [quantumMetric_eq_trace_tangent h.band, bandMoment, ← hX, Matrix.mul_sub, trace_sub, sub_re,
    sub_mul]
  linarith

/-- `tr (∂_i P ∂_i H) = -2 W_ii`. -/
theorem trace_deriv_mul_deriv (i : Fin 2) (k : ℝ × ℝ) :
    (bandDeriv P i k * matrixDeriv (direction i) H k).trace.re = -2 * bandMoment P H i k := by
  set X := bandTangent P i k with hX
  set D := matrixDeriv (direction i) H k with hD
  have hDh : Dᴴ = D := (isHermitian_matrixDeriv h.isHermitian _ k).eq
  have hXh : Xᴴ = P k * bandDeriv P i k * (1 - P k) := by
    have e1 : (1 - P k)ᴴ = 1 - P k := ((isHermitian_one).sub (h.band.isHermitian k)).eq
    rw [hX, bandTangent, conjTranspose_mul, conjTranspose_mul, (h.band.isHermitian k).eq,
      (isHermitian_bandDeriv h.band.isHermitian i k).eq, e1, Matrix.mul_assoc]
  have sum : bandDeriv P i k = X + Xᴴ := by
    have hXh' : Xᴴ = P k * bandDeriv P i k := by
      rw [hX, bandTangent_eq h.band, conjTranspose_mul, (h.band.isHermitian k).eq,
        (isHermitian_bandDeriv h.band.isHermitian i k).eq]
    rw [hXh', hX, bandTangent_eq h.band]
    exact bandDeriv_eq_add h.band i k
  have key : (Xᴴ * D).trace = -(Xᴴ * (H k * X - X * H k)).trace := by
    have e : Xᴴ = P k * Xᴴ * (1 - P k) := by
      have i1 : (1 - P k) * (1 - P k) = 1 - P k := IsIdempotentElem.one_sub (h.band.idem k)
      rw [hXh]
      simp only [Matrix.mul_assoc, i1]
      rw [← Matrix.mul_assoc (P k) (P k), h.band.idem]
    have v := one_sub_mul_deriv_mul h.band (i := i) (h.differentiableAt_H k) h.commute
    rw [← hX, ← hD] at v
    conv_lhs => rw [e]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, v, ← trace_neg,
      ← Matrix.mul_neg, neg_sub]
  have other : (X * D).trace = star (Xᴴ * D).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, hDh,
      trace_mul_comm]
  rw [sum, Matrix.add_mul, trace_add, other, add_re, star_def, conj_re, key, neg_re,
    bandMoment, ← hX]
  ring

private theorem contDiff_trace_deriv (i : Fin 2) :
    ContDiff ℝ 1 fun k => (P k * matrixDeriv (direction i) H k).trace.re := by
  refine contDiff_iff_contDiffAt.2 fun k => ?_
  have hd : SmoothMatrixAt 1 (matrixDeriv (direction i) H) k :=
    SmoothMatrixAt.matrixDeriv (N := 1) (by rw [one_add_one_eq_two]; exact h.smooth k)
  exact reCLM.contDiff.contDiffAt.comp k
    (((h.band.smooth k).of_le one_le_two).mul hd).trace

private theorem fderiv_trace_deriv (i : Fin 2) (k : ℝ × ℝ) :
    fderiv ℝ (fun k => (P k * matrixDeriv (direction i) H k).trace.re) k (direction i)
      = -2 * bandMoment P H i k + diamagneticTerm P H i k := by
  have hd : SmoothMatrixAt 1 (matrixDeriv (direction i) H) k :=
    SmoothMatrixAt.matrixDeriv (N := 1) (by rw [one_add_one_eq_two]; exact h.smooth k)
  have dD : ∀ a b, DifferentiableAt ℝ (fun q => matrixDeriv (direction i) H q a b) k :=
    fun a b => hd.differentiableAt one_ne_zero a b
  have hM : SmoothMatrixAt 1 (fun q => P q * matrixDeriv (direction i) H q) k :=
    ((h.band.smooth k).of_le one_le_two).mul hd
  have dM := hM.trace.differentiableAt one_ne_zero
  have c : (fun k => (P k * matrixDeriv (direction i) H k).trace.re)
      = reCLM ∘ fun k => (P k * matrixDeriv (direction i) H k).trace := rfl
  rw [c, (reCLM.hasFDerivAt.comp k dM.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_trace fun a b => hM.differentiableAt one_ne_zero a b,
    matrixDeriv_mul (h.differentiableAt_P k) dD, trace_add, reCLM_apply, add_re,
    ← h.trace_deriv_mul_deriv]
  rfl

private theorem continuous_bandMoment (i : Fin 2) : Continuous (bandMoment P H i) := by
  have e : bandMoment P H i = fun k => (-2)⁻¹ *
      (bandDeriv P i k * matrixDeriv (direction i) H k).trace.re := by
    funext k
    rw [h.trace_deriv_mul_deriv]
    ring
  rw [e]
  refine continuous_const.mul (continuous_iff_continuousAt.2 fun k => ?_)
  have dP : SmoothMatrixAt 1 (bandDeriv P i) k :=
    SmoothMatrixAt.matrixDeriv (N := 1) (by rw [one_add_one_eq_two]; exact h.band.smooth k)
  have dH : SmoothMatrixAt 1 (matrixDeriv (direction i) H) k :=
    SmoothMatrixAt.matrixDeriv (N := 1) (by rw [one_add_one_eq_two]; exact h.smooth k)
  exact reCLM.continuous.continuousAt.comp (dP.mul dH).trace.continuousAt

private theorem continuous_diamagneticTerm (i : Fin 2) :
    Continuous (diamagneticTerm P H i) := by
  have e : diamagneticTerm P H i = fun k =>
      fderiv ℝ (fun k => (P k * matrixDeriv (direction i) H k).trace.re) k (direction i)
        + 2 * bandMoment P H i k := by
    funext k
    rw [h.fderiv_trace_deriv]
    ring
  rw [e]
  exact (((h.contDiff_trace_deriv i).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).add (continuous_const.mul (h.continuous_bandMoment i))

/-- The integral of the derivative of `tr (P ∂_i H)` over the zone vanishes. -/
private theorem integral_fderiv_trace_deriv (i : Fin 2) :
    ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
      fderiv ℝ (fun k => (P k * matrixDeriv (direction i) H k).trace.re) (x, y) (direction i)
        = 0 := by
  have per : ∀ τ : ℝ × ℝ, (∀ k, H (k + τ) = H k) → (∀ k, P (k + τ) = P k) → ∀ k,
      (P (k + τ) * matrixDeriv (direction i) H (k + τ)).trace.re
        = (P k * matrixDeriv (direction i) H k).trace.re := by
    intro τ hH hP k
    have d : matrixDeriv (direction i) H (k + τ) = matrixDeriv (direction i) H k := by
      ext a b
      rw [matrixDeriv_apply, matrixDeriv_apply, ← fderiv_comp_add_right (f := fun q => H q a b)]
      exact congrArg (fun f : ℝ × ℝ → ℂ => fderiv ℝ f k (direction i))
        (funext fun q => by rw [hH])
    rw [hP, d]
  have hc := h.contDiff_trace_deriv i
  fin_cases i
  · exact integral_integral_fderiv_fst hc (per _ h.periodic₁ h.band.periodic_fst)
  · exact integral_integral_fderiv_snd hc (per _ h.periodic₂ h.band.periodic_snd)

omit [Fintype n] [DecidableEq n] h in
private theorem integrable₂ {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..2 * π, f (x, y)) MeasureTheory.volume 0
      (2 * π) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => f (x, y)) hf 0 (2 * π)).intervalIntegrable _ _

/-- **The f-sum rule for bands**: `∫∫ W_ii = ½ ∫∫ tr (P ∂_i² H)`. -/
theorem integral_bandMoment (i : Fin 2) :
    ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, bandMoment P H i (x, y)
      = (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, diamagneticTerm P H i (x, y)) / 2 := by
  have cW := h.continuous_bandMoment i
  have cT := h.continuous_diamagneticTerm i
  have z := h.integral_fderiv_trace_deriv i
  simp only [h.fderiv_trace_deriv] at z
  have slice : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → ∀ x : ℝ,
      IntervalIntegrable (fun y => f (x, y)) MeasureTheory.volume 0 (2 * π) := fun hf x =>
    (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have cW' : Continuous fun k => -2 * bandMoment P H i k := continuous_const.mul cW
  simp only [intervalIntegral.integral_add (slice cW' _) (slice cT _),
    intervalIntegral.integral_const_mul] at z
  rw [intervalIntegral.integral_add ((integrable₂ cW).const_mul _) (integrable₂ cT),
    intervalIntegral.integral_const_mul] at z
  linarith

/-- **The gap times the integrated metric is bounded by the f-sum**:
`(μ₊ - μ₋) ∫∫ tr g ≤ ½ ∫∫ tr (P (∂₁² + ∂₂²) H)`. -/
theorem gap_mul_integral_metric_le :
    (μp - μm) * ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, (quantumMetric P (x, y)).trace
      ≤ (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        ∑ i, diamagneticTerm P H i (x, y)) / 2 := by
  have cg : ∀ i, Continuous fun k => quantumMetric P k i i := by
    intro i
    refine continuous_iff_continuousAt.2 fun k => ?_
    have dP : SmoothMatrixAt 1 (bandDeriv P i) k :=
      SmoothMatrixAt.matrixDeriv (N := 1) (by rw [one_add_one_eq_two]; exact h.band.smooth k)
    exact (reCLM.continuous.continuousAt.comp (dP.mul dP).trace.continuousAt).div_const 2
  have le : ∀ k, (μp - μm) * (quantumMetric P k).trace ≤ ∑ i, bandMoment P H i k := by
    intro k
    rw [Matrix.trace, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h.gap_mul_metric_le_moment i k
  have ct : Continuous fun k => (μp - μm) * (quantumMetric P k).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => cg i)
  have cW : Continuous fun k => ∑ i, bandMoment P H i k :=
    continuous_finsetSum _ fun i _ => h.continuous_bandMoment i
  have sum : ∀ f : Fin 2 → ℝ × ℝ → ℝ, (∀ i, Continuous (f i)) →
      ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, ∑ i, f i (x, y)
        = ∑ i, ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, f i (x, y) := by
    intro f hf
    have e : ∀ x, ∫ y in (0 : ℝ)..2 * π, ∑ i, f i (x, y)
        = ∑ i, ∫ y in (0 : ℝ)..2 * π, f i (x, y) := fun x =>
      intervalIntegral.integral_finsetSum fun i _ =>
        ((hf i).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    simp only [e]
    exact intervalIntegral.integral_finsetSum fun i _ => integrable₂ (hf i)
  have π0 : (0 : ℝ) ≤ 2 * π := by positivity
  have mono : ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        (μp - μm) * (quantumMetric P (x, y)).trace
      ≤ ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, ∑ i, bandMoment P H i (x, y) :=
    intervalIntegral.integral_mono π0 (integrable₂ ct) (integrable₂ cW) fun x =>
      intervalIntegral.integral_mono π0
        ((ct.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        ((cW.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        fun y => le (x, y)
  simp only [intervalIntegral.integral_const_mul] at mono
  rw [sum _ h.continuous_bandMoment] at mono
  rw [sum _ h.continuous_diamagneticTerm, Finset.sum_div]
  exact mono.trans_eq (Finset.sum_congr rfl fun i _ => h.integral_bandMoment i)

/-- **A Chern band cannot have an arbitrarily large gap** (Onishi, Fu):
`2π |C| (μ₊ - μ₋) ≤ ½ ∫∫ tr (P (∂₁² + ∂₂²) H)`. -/
theorem two_pi_mul_gap_mul_chern_le (hμ : μm ≤ μp) :
    2 * π * ‖chernNumber P‖ * (μp - μm)
      ≤ (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        ∑ i, diamagneticTerm P H i (x, y)) / 2 := by
  refine le_trans ?_ h.gap_mul_integral_metric_le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (two_pi_mul_norm_chernNumber_le h.band) (sub_nonneg.2 hμ)

end IsGappedBand

end PhysicsMath.CondensedMatter.BandGeometry
