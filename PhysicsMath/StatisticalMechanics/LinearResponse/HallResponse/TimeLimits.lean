module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.CondensedMatter.ChernInsulators.HallConductance
public import PhysicsMath.StatisticalMechanics.LinearResponse.Kubo
public import PhysicsMath.StatisticalMechanics.LinearResponse.HallResponse.FieldDerivative

/-!
# The infinite past and adiabatic switching

The second and third limits of `HallResponse.lean`: the field has been switched on in the infinite
past (`T → ∞`), and arbitrarily slowly (`η → 0⁺`).
-/

@[expose] public section

open Matrix Filter intervalIntegral MeasureTheory Set InnerProductSpace
open scoped Topology InnerProductSpace ComplexConjugate Real Interval

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {H : ℝ × ℝ → Matrix n n ℂ} {μ : ℝ} (hH : IsGappedHamiltonian H μ)
variable (e ħ η T : ℝ) (k b c : ℝ × ℝ)

/-! ### Second limit: the field was switched on in the infinite past -/

/-- The matrix element `⟨a|M|a'⟩` between eigenstates of `H(k)`. -/
noncomputable def bandElem (M : Matrix n n ℂ) (a a' : n) : ℂ :=
  ((hH.eigenvectors k)ᴴ * M * hH.eigenvectors k) a a'

/-- The frequency `(E_{a'} - E_a)/ħ`. -/
noncomputable def bandFrequency (a a' : n) : ℝ := (bandEnergy hH k a' - bandEnergy hH k a) / ħ

/-- `⟨a|∂_b H|a'⟩⟨a'|∂_c H|a⟩`. -/
noncomputable def bandProduct (a a' : n) : ℂ :=
  bandElem hH k (matrixDeriv b H k) a a' * bandElem hH k (matrixDeriv c H k) a' a

/-- **The conductivity for a field that is switched on adiabatically** from the infinite past. -/
noncomputable def adiabaticConductivity (η : ℝ) : ℝ :=
  -(e / ħ) * (-(e / (ħ * η)) * ∑ a ∈ hH.filled k,
      (bandElem hH k (matrixDeriv b (matrixDeriv c H) k) a a).re
    + e / (ħ * η) * (2 / ħ) * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
      (bandProduct hH k b c a a'
        / ((η : ℂ) - Complex.I * bandFrequency hH ħ k a a')).im)

private theorem bandElem_eq (M : Matrix n n ℂ) (a a' : n) :
    bandElem hH k M a a' = ⟪(bandState hH k a).vec, toOp M (bandState hH k a').vec⟫_ℂ := by
  rw [bandElem, IsGappedHamiltonian.eigenvectors, bandState, bandState]
  change _ = ⟪(hH.isHermitian k).eigenvectorBasis a,
    toOp M ((hH.isHermitian k).eigenvectorBasis a')⟫_ℂ
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, Matrix.mul_assoc,
    Matrix.mul_apply, dotProduct_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.mul_apply]
  simp [Matrix.mulVec, dotProduct, Matrix.IsHermitian.eigenvectorUnitary_apply]

/-- The response of the filled state `a` as a sum over all states. -/
private theorem responseFunction_band (a : n) (t : ℝ) :
    responseFunction ħ (shiftedHamiltonian hH k b 0)
        (DensityOperator.ofState (bandState hH k a))
        (velocity hH k b c 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
        (toOp (matrixDeriv b H k)) t
      = 2 / ħ * ∑ a', (bandProduct hH k b c a a'
        * Complex.exp (Complex.I * bandFrequency hH ħ k a a' * t)).im := by
  set H₀ := shiftedHamiltonian hH k b 0 with hH₀
  set B := (velocity hH k b c 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) with hB
  set A := toOp (matrixDeriv b H k) with hA
  set ψ := (hH.isHermitian k).eigenvectorBasis with hψ
  have hvec : ∀ a, (bandState hH k a).vec = ψ a := fun _ => rfl
  have hBc : B = toOp (matrixDeriv c H k) := by
    rw [hB]
    change toOp (matrixDeriv c H (k + (0 : ℝ) • b)) = _
    rw [zero_smul, add_zero]
  have hBa : ∀ a a', ⟪ψ a, B (ψ a')⟫_ℂ = bandElem hH k (matrixDeriv c H k) a a' :=
    fun a a' => by rw [bandElem_eq, hvec, hvec, hBc]
  have hAa : ∀ a a', ⟪ψ a, A (ψ a')⟫_ℂ = bandElem hH k (matrixDeriv b H k) a a' :=
    fun a a' => by rw [bandElem_eq, hvec, hvec, hA]
  have heig : ∀ a, (H₀ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (ψ a)
      = (bandEnergy hH k a : ℂ) • ψ a := by
    intro a
    have h1 := (hH.isHermitian k).mulVec_eigenvectorBasis a
    refine (WithLp.ofLp_injective 2) ?_
    have h2 : ((H₀ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (ψ a)).ofLp
        = H k *ᵥ (ψ a).ofLp := by
      rw [hH₀]
      change (toOp (H (k + (0 : ℝ) • b)) (ψ a)).ofLp = _
      rw [zero_smul, add_zero]
      exact Matrix.ofLp_toEuclideanCLM _ _
    rw [h2, WithLp.ofLp_smul, Complex.coe_smul]
    exact h1
  -- matrix elements of the freely evolved velocity
  have hexp : ∀ (z : ℂ) a, NormedSpace.exp
      (z • (H₀ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) (ψ a)
      = Complex.exp (z * bandEnergy hH k a) • ψ a := fun z a =>
    exp_apply_of_apply_eq_smul (by rw [smul_apply, heig, smul_smul])
  have hBt : ∀ a a', ⟪ψ a, freeEvolution ħ H₀ t B (ψ a')⟫_ℂ
      = Complex.exp (Complex.I * t / ħ * ((bandEnergy hH k a : ℂ) - bandEnergy hH k a'))
        * ⟪ψ a, B (ψ a')⟫_ℂ := by
    intro a a'
    rw [freeEvolution, mul_apply_eq_comp, mul_apply_eq_comp, hexp, map_smul, map_smul,
      inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, star_exp_free, hexp, inner_smul_left,
      ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [map_mul, map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal]
    ring
  have hsum : ∀ (X Y : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (a : n),
      ⟪ψ a, (X * Y) (ψ a)⟫_ℂ = ∑ a', ⟪ψ a, X (ψ a')⟫_ℂ * ⟪ψ a', Y (ψ a)⟫_ℂ := by
    intro X Y a
    rw [mul_apply_eq_comp]
    conv_lhs => rw [← ψ.sum_repr' (Y (ψ a))]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
  have htr : tr ((DensityOperator.ofState (bandState hH k a)).op * ⁅freeEvolution ħ H₀ t B, A⁆)
      = ∑ a', (conj (bandProduct hH k b c a a'
          * Complex.exp (Complex.I * bandFrequency hH ħ k a a' * t))
        - bandProduct hH k b c a a'
          * Complex.exp (Complex.I * bandFrequency hH ħ k a a' * t)) := by
    rw [DensityOperator.tr_ofState_mul, hvec, Ring.lie_def, sub_apply, inner_sub_right, hsum,
      hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have hBs : (matrixDeriv c H k).IsHermitian := isHermitian_matrixDeriv hH.isHermitian _ _
      fun i j => (hH.smooth _).differentiableAt two_ne_zero i j
    have hAs : (matrixDeriv b H k).IsHermitian := isHermitian_matrixDeriv hH.isHermitian _ _
      fun i j => (hH.smooth _).differentiableAt two_ne_zero i j
    have hconj : ∀ M : Matrix n n ℂ, M.IsHermitian → ∀ a a',
        conj (bandElem hH k M a a') = bandElem hH k M a' a := fun M hM a a' =>
      (Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors k) hM).apply a' a
    rw [hBt, hBt, hBa, hBa, hAa, hAa]
    have hph : conj (Complex.exp (Complex.I * bandFrequency hH ħ k a a' * t))
        = Complex.exp (Complex.I * t / ħ * ((bandEnergy hH k a : ℂ) - bandEnergy hH k a')) := by
      rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal, bandFrequency]
      congr 1
      push_cast
      ring
    have hph' : Complex.exp (Complex.I * t / ħ
          * ((bandEnergy hH k a' : ℂ) - bandEnergy hH k a))
        = Complex.exp (Complex.I * bandFrequency hH ħ k a a' * t) := by
      rw [bandFrequency]
      congr 1
      push_cast
      ring
    rw [bandProduct, map_mul, map_mul, hconj _ hAs, hconj _ hBs, hph, hph']
    ring
  have hr : ∀ z : ℂ, (Complex.I / ħ * (conj z - z)).re = 2 / ħ * z.im := by
    intro z
    have h : conj z - z = ((-(2 * z.im) : ℝ) : ℂ) * Complex.I := by
      refine Complex.ext ?_ ?_
      · simp
      · simp
        ring
    rw [h]
    have h2 : Complex.I / ħ * (((-(2 * z.im) : ℝ) : ℂ) * Complex.I)
        = ((2 / ħ * z.im : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(2 * (z.im : ℂ) / ħ)) * Complex.I_sq
    rw [h2, Complex.ofReal_re]
  rw [responseFunction, htr, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a' _ => hr _

/-- `∫₀ᵀ (e^{-ηt} - e^{-ηT}) e^{iΩt} dt → 1/(η - iΩ)`. -/
private theorem tendsto_switching_integral {η Ω : ℝ} (hη : 0 < η) (hΩ : Ω ≠ 0) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
        ((Real.exp (-(η * t)) - Real.exp (-(η * T)) : ℝ) : ℂ) * Complex.exp (Complex.I * Ω * t))
      atTop (𝓝 (((η : ℂ) - Complex.I * Ω)⁻¹)) := by
  set z : ℂ := Complex.I * Ω - η with hz
  have hz0 : z ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [hz] at this
    exact hη.ne' this
  have hw0 : Complex.I * (Ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hΩ)
  have hdecay : Tendsto (fun T : ℝ => Real.exp (-(η * T))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη)
  have hval : ∀ T : ℝ, (∫ t in (0 : ℝ)..T,
        ((Real.exp (-(η * t)) - Real.exp (-(η * T)) : ℝ) : ℂ) * Complex.exp (Complex.I * Ω * t))
      = (Complex.exp (z * T) - 1) / z
        - (Real.exp (-(η * T)) : ℂ) * ((Complex.exp (Complex.I * Ω * T) - 1)
          / (Complex.I * Ω)) := by
    intro T
    have h : ∀ t : ℝ, ((Real.exp (-(η * t)) - Real.exp (-(η * T)) : ℝ) : ℂ)
          * Complex.exp (Complex.I * Ω * t)
        = Complex.exp (z * t) - (Real.exp (-(η * T)) : ℂ) * Complex.exp (Complex.I * Ω * t) := by
      intro t
      have h1 : Complex.exp (z * t)
          = (Real.exp (-(η * t)) : ℂ) * Complex.exp (Complex.I * Ω * t) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, hz]
        congr 1
        push_cast
        ring
      rw [h1, Complex.ofReal_sub, sub_mul]
    simp only [h]
    rw [integral_sub ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (z * t)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => (Real.exp (-(η * T)) : ℂ)
        * Complex.exp (Complex.I * Ω * t)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_exp_mul_complex hz0,
      integral_exp_mul_complex hw0]
    simp
  simp only [hval]
  have h1 : Tendsto (fun T : ℝ => Complex.exp (z * T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hdecay.congr fun T => ?_
    rw [Complex.norm_exp]
    congr 1
    simp [hz]
  have h2 : Tendsto (fun T : ℝ => (Real.exp (-(η * T)) : ℂ)
      * ((Complex.exp (Complex.I * Ω * T) - 1) / (Complex.I * Ω))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun T => Real.exp (-(η * T)) * (2 / |Ω|)) (fun T => ?_)
      (by simpa using hdecay.mul_const (2 / |Ω|))
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (abs_nonneg _))
      (Real.exp_pos _).le
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, norm_one]
    have : (Complex.I * (Ω : ℂ) * (T : ℂ)).re = 0 := by simp
    rw [this, Real.exp_zero]
    norm_num
  have h3 := ((h1.sub_const 1).div_const z).sub h2
  have h4 : (0 - 1) / z - 0 = ((η : ℂ) - Complex.I * Ω)⁻¹ := by
    rw [sub_zero, zero_sub, neg_div, one_div, ← inv_neg, hz, neg_sub]
  rwa [h4] at h3

/-- The frequencies between filled and empty states do not vanish. -/
theorem bandFrequency_ne_zero (hħ : ħ ≠ 0) {a a' : n} (ha : a ∈ hH.filled k)
    (ha' : a' ∈ (hH.filled k)ᶜ) : bandFrequency hH ħ k a a' ≠ 0 := by
  have h := (hH.isEigenbasis k).gap a ha a' (Finset.mem_compl.1 ha')
  exact div_ne_zero (sub_ne_zero.2 h.symm) hħ

/-- **The second limit**: `σ_cb(η, T) → σ_cb(η)` as `T → ∞`. -/
theorem tendsto_conductivityAt (hħ : ħ ≠ 0) (hη : 0 < η) :
    Tendsto (fun T => conductivityAt hH e ħ η T k b c) atTop
      (𝓝 (adiabaticConductivity hH e ħ k b c η)) := by
  set S := hH.filled k with hS
  set w := bandFrequency hH ħ k with hw
  set α := bandProduct hH k b c with hα
  set I := fun (Ω T : ℝ) => ∫ t in (0 : ℝ)..T,
    ((Real.exp (-(η * t)) - Real.exp (-(η * T)) : ℝ) : ℂ) * Complex.exp (Complex.I * Ω * t) with hI
  have hdiag : ∀ a, (DensityOperator.ofState (bandState hH k a)).expectation
        (toOp (matrixDeriv b (matrixDeriv c H) k))
      = (bandElem hH k (matrixDeriv b (matrixDeriv c H) k) a a).re := fun a => by
    rw [DensityOperator.expectation, DensityOperator.tr_ofState_mul, bandElem_eq]
  -- the time integral
  have hint : ∀ T a, (∫ s in (0 : ℝ)..T,
        responseFunction ħ (shiftedHamiltonian hH k b 0)
          (DensityOperator.ofState (bandState hH k a))
          (velocity hH k b c 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          (toOp (matrixDeriv b H k)) (T - s) * -momentumShift e ħ η T s)
      = e / (ħ * η) * (2 / ħ) * ∑ a', (α a a' * I (w a a') T).im := by
    intro T a
    set F := fun t : ℝ => ∑ a', ((α a a' * Complex.exp (Complex.I * w a a' * t)).im
      * (Real.exp (-(η * t)) - Real.exp (-(η * T)))) with hF
    have h1 : ∀ s : ℝ, responseFunction ħ (shiftedHamiltonian hH k b 0)
          (DensityOperator.ofState (bandState hH k a))
          (velocity hH k b c 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          (toOp (matrixDeriv b H k)) (T - s) * -momentumShift e ħ η T s
        = e / (ħ * η) * (2 / ħ) * F (T - s) := by
      intro s
      have h2 : -momentumShift e ħ η T s
          = e / (ħ * η) * (Real.exp (-(η * (T - s))) - Real.exp (-(η * T))) := by
        rw [momentumShift, neg_mul, neg_neg]
        congr 3
        ring_nf
      rw [responseFunction_band, h2, hF]
      change _ = _ * ∑ a', _
      rw [← Finset.sum_mul, ← hα, ← hw]
      ring
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, integral_comp_sub_left F T, sub_self, sub_zero, hF,
      integral_finsetSum fun a' _ => (by fun_prop : Continuous fun t : ℝ =>
        (α a a' * Complex.exp (Complex.I * w a a' * t)).im
          * (Real.exp (-(η * t)) - Real.exp (-(η * T)))).intervalIntegrable _ _]
    congr 1
    refine Finset.sum_congr rfl fun a' _ => ?_
    have h3 : ∀ t : ℝ, (α a a' * Complex.exp (Complex.I * w a a' * t)).im
          * (Real.exp (-(η * t)) - Real.exp (-(η * T)))
        = Complex.imCLM (α a a' * (((Real.exp (-(η * t)) - Real.exp (-(η * T)) : ℝ) : ℂ)
          * Complex.exp (Complex.I * w a a' * t))) := by
      intro t
      rw [Complex.imCLM_apply, mul_left_comm, Complex.im_ofReal_mul, mul_comm]
    simp only [h3]
    rw [Complex.imCLM.intervalIntegral_comp_comm ((by fun_prop : Continuous fun t : ℝ =>
        α a a' * (((Real.exp (-(η * t)) - Real.exp (-(η * T)) : ℝ) : ℂ)
          * Complex.exp (Complex.I * w a a' * t))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, Complex.imCLM_apply]
  -- the pairs of filled states cancel
  have hcancel : ∀ T, ∑ a ∈ S, ∑ a', (α a a' * I (w a a') T).im
      = ∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a' * I (w a a') T).im := by
    intro T
    have h1 : ∀ a a', (α a' a * I (w a' a) T).im = -(α a a' * I (w a a') T).im := by
      intro a a'
      have hHerm : ∀ d : ℝ × ℝ, (matrixDeriv d H k).IsHermitian := fun d =>
        isHermitian_matrixDeriv hH.isHermitian _ _
          fun i j => (hH.smooth _).differentiableAt two_ne_zero i j
      have hconj : ∀ d a a', conj (bandElem hH k (matrixDeriv d H k) a a')
          = bandElem hH k (matrixDeriv d H k) a' a := fun d a a' =>
        (Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors k) (hHerm d)).apply a' a
      have h2 : α a' a = conj (α a a') := by
        rw [hα, bandProduct, bandProduct, map_mul, hconj, hconj]
      have h3 : w a' a = -w a a' := by
        rw [hw, bandFrequency, bandFrequency]
        ring
      have h4 : I (-w a a') T = conj (I (w a a') T) := by
        rw [hI]
        simp only
        rw [intervalIntegral_eq_integral_uIoc, intervalIntegral_eq_integral_uIoc,
          Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
        congr 2
        funext t
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
          Complex.conj_ofReal, Complex.conj_ofReal]
        push_cast
        ring_nf
      rw [h2, h3, h4, ← map_mul, Complex.conj_im]
    have h5 : ∑ a ∈ S, ∑ a' ∈ S, (α a a' * I (w a a') T).im = 0 := by
      have h6 : ∑ a ∈ S, ∑ a' ∈ S, (α a a' * I (w a a') T).im
          = -∑ a ∈ S, ∑ a' ∈ S, (α a a' * I (w a a') T).im := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a' _ => h1 a a'
      linarith
    have h7 : ∀ a, ∑ a', (α a a' * I (w a a') T).im
        = ∑ a' ∈ S, (α a a' * I (w a a') T).im + ∑ a' ∈ Sᶜ, (α a a' * I (w a a') T).im :=
      fun a => (Finset.sum_add_sum_compl S _).symm
    simp only [h7, Finset.sum_add_distrib, h5, zero_add]
  have hform : ∀ T, conductivityAt hH e ħ η T k b c
      = -(e / ħ) * (momentumShift e ħ η T T
          * (∑ a ∈ S, (bandElem hH k (matrixDeriv b (matrixDeriv c H) k) a a).re)
        + e / (ħ * η) * (2 / ħ) * ∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a' * I (w a a') T).im) := by
    intro T
    rw [conductivityAt, ← hS, ← hcancel, Finset.sum_add_distrib, Finset.mul_sum S, Finset.mul_sum S]
    simp only [hdiag, hint]
  simp only [hform]
  unfold adiabaticConductivity
  rw [← hS, ← hα, ← hw]
  have hshift : Tendsto (fun T => momentumShift e ħ η T T) atTop (𝓝 (-(e / (ħ * η)))) := by
    have hdecay : Tendsto (fun T : ℝ => Real.exp (-(η * T))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη)
    have h := (hdecay.const_sub 1).const_mul (-(e / (ħ * η)))
    rw [sub_zero, mul_one] at h
    refine h.congr fun T => ?_
    rw [momentumShift, sub_self, mul_zero, Real.exp_zero]
  refine ((hshift.mul_const _).add (Tendsto.const_mul _ ?_)).const_mul _
  refine tendsto_finsetSum _ fun a ha => tendsto_finsetSum _ fun a' ha' => ?_
  have h := (tendsto_switching_integral hη
    (bandFrequency_ne_zero hH ħ k hħ ha ha')).const_mul (α a a')
  rw [← div_eq_mul_inv] at h
  exact (Complex.continuous_im.tendsto _).comp h

/-! ### Third limit: adiabatic switching -/

/-- The **static response** `M_cb = ∑ₐ ⟨a|∂_b∂_c H|a⟩ - 2 ∑ Re (⟨a|∂_b H|a'⟩⟨a'|∂_c H|a⟩) /
(E_{a'} - E_a)`: by second order perturbation theory the second derivative of the energy of the
filled states. -/
noncomputable def staticResponse : ℝ :=
  ∑ a ∈ hH.filled k, (bandElem hH k (matrixDeriv b (matrixDeriv c H) k) a a).re
    - 2 * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
      (bandProduct hH k b c a a').re / (bandEnergy hH k a' - bandEnergy hH k a)

/-- The limit of `σ_cb(η) - (e²/(ħ²η)) M_cb`. -/
theorem tendsto_adiabaticConductivity_sub (hħ : ħ ≠ 0) :
    Tendsto (fun η => adiabaticConductivity hH e ħ k b c η
        - e ^ 2 / (ħ ^ 2 * η) * staticResponse hH k b c) (𝓝[>] 0)
      (𝓝 (-(2 * e ^ 2 / ħ ^ 3) * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
        (bandProduct hH k b c a a').im / bandFrequency hH ħ k a a' ^ 2)) := by
  set S := hH.filled k with hS
  set w := bandFrequency hH ħ k with hw
  set α := bandProduct hH k b c with hα
  set F := fun η : ℝ => -(2 * e ^ 2 / ħ ^ 3) * ∑ a ∈ S, ∑ a' ∈ Sᶜ,
    ((α a a').im / (η ^ 2 + w a a' ^ 2)
      - η * (α a a').re / (w a a' * (η ^ 2 + w a a' ^ 2))) with hF
  have hw0 : ∀ a ∈ S, ∀ a' ∈ Sᶜ, w a a' ≠ 0 := fun a ha a' ha' =>
    bandFrequency_ne_zero hH ħ k hħ ha ha'
  have hlim : Tendsto F (𝓝 0) (𝓝 (-(2 * e ^ 2 / ħ ^ 3)
      * ∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a').im / w a a' ^ 2)) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun a ha => tendsto_finsetSum _
      fun a' ha' => ?_)
    have h0 := hw0 a ha a' ha'
    have h1 : ContinuousAt (fun η : ℝ => (α a a').im / (η ^ 2 + w a a' ^ 2)
        - η * (α a a').re / (w a a' * (η ^ 2 + w a a' ^ 2))) 0 := by
      have hne : (0 : ℝ) ^ 2 + w a a' ^ 2 ≠ 0 := by
        rw [zero_pow two_ne_zero, zero_add]
        exact pow_ne_zero 2 h0
      have d1 : ContinuousAt (fun η : ℝ => η ^ 2 + w a a' ^ 2) 0 := by fun_prop
      exact (continuousAt_const.div d1 hne).sub
        ((continuousAt_id.mul continuousAt_const).div (continuousAt_const.mul d1)
          (mul_ne_zero h0 hne))
    have h2 := h1.tendsto
    simpa using h2
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  refine eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => ?_
  have hterm : ∀ a ∈ S, ∀ a' ∈ Sᶜ,
      (α a a' / ((η : ℂ) - Complex.I * w a a')).im
        = η * ((α a a').im / (η ^ 2 + w a a' ^ 2)
          - η * (α a a').re / (w a a' * (η ^ 2 + w a a' ^ 2)))
          + (α a a').re / w a a' := by
    intro a ha a' ha'
    have h0 := hw0 a ha a' ha'
    have h1 : η ^ 2 + w a a' ^ 2 ≠ 0 := by positivity
    have hn : Complex.normSq ((η : ℂ) - Complex.I * w a a') = η ^ 2 + w a a' ^ 2 := by
      simp [Complex.normSq_apply, pow_two]
    rw [Complex.div_im, hn]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    field_simp
    ring
  have henergy : ∀ a ∈ S, ∀ a' ∈ Sᶜ,
      (α a a').re / (bandEnergy hH k a' - bandEnergy hH k a) = (α a a').re / w a a' / ħ := by
    intro a ha a' ha'
    rw [hw, bandFrequency]
    field_simp
  have h1 : ∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a' / ((η : ℂ) - Complex.I * w a a')).im
      = η * (∑ a ∈ S, ∑ a' ∈ Sᶜ, ((α a a').im / (η ^ 2 + w a a' ^ 2)
          - η * (α a a').re / (w a a' * (η ^ 2 + w a a' ^ 2))))
        + ∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a').re / w a a' := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a' ha' => hterm a ha a' ha'
  have h2 : ∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a').re / (bandEnergy hH k a' - bandEnergy hH k a)
      = (∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a').re / w a a') / ħ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a' ha' => henergy a ha a' ha'
  have hη0 := hη.ne'
  unfold adiabaticConductivity staticResponse
  rw [← hS, ← hα, ← hw]
  beta_reduce
  change -(2 * e ^ 2 / ħ ^ 3) * _ = _
  rw [h1, h2]
  field_simp
  ring

/-- The static response is symmetric in the directions of the current and of the field. -/
theorem staticResponse_comm : staticResponse hH k b c = staticResponse hH k c b := by
  have h1 : matrixDeriv b (matrixDeriv c H) k = matrixDeriv c (matrixDeriv b H) k :=
    matrixDeriv_comm (hH.smooth k)
  have hHerm : ∀ d : ℝ × ℝ, (matrixDeriv d H k).IsHermitian := fun d =>
    isHermitian_matrixDeriv hH.isHermitian _ _
      fun i j => (hH.smooth _).differentiableAt two_ne_zero i j
  have hconj : ∀ d a a', conj (bandElem hH k (matrixDeriv d H k) a a')
      = bandElem hH k (matrixDeriv d H k) a' a := fun d a a' =>
    (Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors k) (hHerm d)).apply a' a
  have h2 : ∀ a a', (bandProduct hH k b c a a').re = (bandProduct hH k c b a a').re := by
    intro a a'
    have : bandProduct hH k c b a a' = conj (bandProduct hH k b c a a') := by
      rw [bandProduct, bandProduct, map_mul, hconj, hconj, mul_comm]
    rw [this, Complex.conj_re]
  unfold staticResponse
  rw [h1]
  simp only [h2]

private theorem kuboSum_eq (k : ℝ × ℝ) :
    Complex.I * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k
      = ((2 * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
        (bandProduct hH k (0, 1) (1, 0) a a').im
          / (bandEnergy hH k a' - bandEnergy hH k a) ^ 2 : ℝ) : ℂ) := by
  have hHerm : ∀ d : ℝ × ℝ, (matrixDeriv d H k).IsHermitian := fun d =>
    isHermitian_matrixDeriv hH.isHermitian _ _
      fun i j => (hH.smooth _).differentiableAt two_ne_zero i j
  have hconj : ∀ d a a', conj (bandElem hH k (matrixDeriv d H k) a a')
      = bandElem hH k (matrixDeriv d H k) a' a := fun d a a' =>
    (Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors k) (hHerm d)).apply a' a
  rw [kuboSum, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  set α := bandProduct hH k (0, 1) (1, 0) a a' with hα
  have h1 : bandElem hH k (matrixDeriv (1, 0) H k) a a'
      * bandElem hH k (matrixDeriv (0, 1) H k) a' a = conj α := by
    rw [hα, bandProduct, map_mul, hconj, hconj, mul_comm]
  have h2 : bandElem hH k (matrixDeriv (0, 1) H k) a a'
      * bandElem hH k (matrixDeriv (1, 0) H k) a' a = α := rfl
  have h3 : conj α - α = ((-(2 * α.im) : ℝ) : ℂ) * Complex.I := by
    refine Complex.ext ?_ ?_
    · simp
    · simp
      ring
  change Complex.I * ((bandElem hH k (matrixDeriv (1, 0) H k) a a'
      * bandElem hH k (matrixDeriv (0, 1) H k) a' a
    - bandElem hH k (matrixDeriv (0, 1) H k) a a'
      * bandElem hH k (matrixDeriv (1, 0) H k) a' a)
      / ((bandEnergy hH k a' - bandEnergy hH k a : ℝ) : ℂ) ^ 2) = _
  rw [h1, h2, h3]
  generalize bandEnergy hH k a' - bandEnergy hH k a = d
  push_cast
  linear_combination (-(2 * (α.im : ℂ)) / (d : ℂ) ^ 2) * Complex.I_sq

private theorem limit_eq_kubo (hħ : ħ ≠ 0) :
    ((-(2 * e ^ 2 / ħ ^ 3) * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
        (bandProduct hH k (0, 1) (1, 0) a a').im
          / bandFrequency hH ħ k a a' ^ 2 : ℝ) : ℂ)
      = -(e ^ 2 / ħ : ℝ) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k) := by
  rw [kuboSum_eq, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [bandFrequency, div_pow]
  field_simp

/-- **The third limit, current in `x`, field in `y`**: `σ_xy(η) - (e²/(ħ²η)) M_xy` tends to
`-(e²/ħ)` times `i` times the sum of the Kubo formula. -/
theorem tendsto_adiabaticConductivity_xy (hħ : ħ ≠ 0) :
    Tendsto (fun η => ((adiabaticConductivity hH e ħ k (0, 1) (1, 0) η
        - e ^ 2 / (ħ ^ 2 * η) * staticResponse hH k (0, 1) (1, 0) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (-(e ^ 2 / ħ : ℝ) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k))) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_adiabaticConductivity_sub hH e ħ k (0, 1) (1, 0) hħ)
  rwa [limit_eq_kubo hH e ħ k hħ] at h

/-- **The third limit, current in `y`, field in `x`**: the opposite sign. -/
theorem tendsto_adiabaticConductivity_yx (hħ : ħ ≠ 0) :
    Tendsto (fun η => ((adiabaticConductivity hH e ħ k (1, 0) (0, 1) η
        - e ^ 2 / (ħ ^ 2 * η) * staticResponse hH k (1, 0) (0, 1) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((e ^ 2 / ħ : ℝ) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k))) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_adiabaticConductivity_sub hH e ħ k (1, 0) (0, 1) hħ)
  have hHerm : ∀ d : ℝ × ℝ, (matrixDeriv d H k).IsHermitian := fun d =>
    isHermitian_matrixDeriv hH.isHermitian _ _
      fun i j => (hH.smooth _).differentiableAt two_ne_zero i j
  have hconj : ∀ d a a', conj (bandElem hH k (matrixDeriv d H k) a a')
      = bandElem hH k (matrixDeriv d H k) a' a := fun d a a' =>
    (Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors k) (hHerm d)).apply a' a
  have h2 : ∀ a a', (bandProduct hH k (1, 0) (0, 1) a a').im
      = -(bandProduct hH k (0, 1) (1, 0) a a').im := by
    intro a a'
    have : bandProduct hH k (1, 0) (0, 1) a a'
        = conj (bandProduct hH k (0, 1) (1, 0) a a') := by
      rw [bandProduct, bandProduct, map_mul, hconj, hconj, mul_comm]
    rw [this, Complex.conj_im]
  have h3 : -(2 * e ^ 2 / ħ ^ 3) * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
        (bandProduct hH k (1, 0) (0, 1) a a').im / bandFrequency hH ħ k a a' ^ 2
      = -(-(2 * e ^ 2 / ħ ^ 3) * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
        (bandProduct hH k (0, 1) (1, 0) a a').im / bandFrequency hH ħ k a a' ^ 2) := by
    simp only [h2, neg_div, Finset.sum_neg_distrib, mul_neg]
  rw [h3] at h
  have h4 := limit_eq_kubo hH e ħ k hħ
  have h5 : ∀ x : ℝ, ((-x : ℝ) : ℂ) = -(x : ℂ) := Complex.ofReal_neg
  rw [h5, h4, neg_mul, neg_neg] at h
  exact h

/-- **The antisymmetric part of the conductivity** has a limit without any subtraction:
`σ_xy - σ_yx → -2 (e²/ħ) i ∑ (…)`. -/
theorem tendsto_antisymm_adiabaticConductivity (hħ : ħ ≠ 0) :
    Tendsto (fun η => ((adiabaticConductivity hH e ħ k (0, 1) (1, 0) η
        - adiabaticConductivity hH e ħ k (1, 0) (0, 1) η : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (-(2 * (e ^ 2 / ħ : ℝ)) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k))) := by
  have h := (tendsto_adiabaticConductivity_xy hH e ħ k hħ).sub
    (tendsto_adiabaticConductivity_yx hH e ħ k hħ)
  have h1 : -(e ^ 2 / ħ : ℝ) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k)
      - (e ^ 2 / ħ : ℝ) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k)
      = -(2 * (e ^ 2 / ħ : ℝ)) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k) := by ring
  rw [h1] at h
  refine h.congr fun η => ?_
  rw [staticResponse_comm hH k (0, 1) (1, 0)]
  push_cast
  ring

end PhysicsMath.StatisticalMechanics.LinearResponse
