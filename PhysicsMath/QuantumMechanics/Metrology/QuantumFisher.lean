module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import PhysicsMath.Mathematics.FisherInformation
public import PhysicsMath.QuantumMechanics.Entropy.Relative
public import PhysicsMath.QuantumMechanics.Foundations.BasisMeasurement
public import PhysicsMath.QuantumMechanics.Metrology.Measurement

/-!
# The quantum Fisher information

A family of states `ρ(θ)` is considered at one value of the parameter: the state `ρ` and the
derivative `D = ρ'`. A **symmetric logarithmic derivative** is a self-adjoint `L` with
`D = (L ρ + ρ L)/2`. It exists for the derivative of every differentiable curve of states, and
`F = tr (ρ L²)` does not depend on its choice. Every generalized measurement has a classical
Fisher information of at most `F`, and the measurement in an eigenbasis of `L` reaches `F`
(Helstrom; Braunstein and Caves). Hence every unbiased estimate of the parameter from `N` copies
measured one by one has a variance of at least `1/(N F)`.

## Physical assumptions
The probabilities `tr (ρ E y)` of generalized measurements (see `Metrology/Measurement`). The
family of states is arbitrary; the Hilbert space is finite-dimensional.

## Main definitions
- `IsSLD ρ D L`, `IsTangent ρ D`
- `quantumFisher ρ D`: `∑ 2 |⟨eᵢ, D eⱼ⟩|²/(λᵢ + λⱼ)` in an eigenbasis of `ρ`
- `effectDeriv M D y`: the derivative `tr (D E y)` of a probability

## Main results
- `isTangent_of_hasDerivAt`: the derivative of a curve of states has such an `L`
- `IsSLD.expectation_mul_self`: `tr (ρ L²) = F`, for every choice of `L`
- `IsTangent.fisherInformation_le`: `I ≤ F` for every measurement
- `IsTangent.exists_fisherInformation_eq`: a projective measurement reaches `F`
- `inv_mul_quantumFisher_le_variance`: `Var T ≥ 1/(N F)`

## Not covered
Joint measurements of several copies, adaptive measurements, several parameters, attainability of
the bound for many copies, other monotone metrics, infinite-dimensional spaces.

## References
- C. W. Helstrom, *Minimum mean-squared error of estimates in quantum statistics*,
  Phys. Lett. A 25, 101 (1967)
- C. W. Helstrom, *Quantum detection and estimation theory*, J. Stat. Phys. 1, 231 (1969)
- S. L. Braunstein, C. M. Caves, *Statistical distance and the geometry of quantum states*,
  Phys. Rev. Lett. 72, 3439 (1994)
-/

@[expose] public section

open Finset Filter InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

namespace PhysicsMath.QuantumMechanics.Metrology

open Foundations Mathematics MixedStates MixedStates.DensityOperator Channels Information Entropy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {μ : Type*} [Fintype μ]

/-- `L` is a **symmetric logarithmic derivative** of the state `ρ` with the derivative `D`. -/
structure IsSLD (ρ : DensityOperator H) (D L : Op H) : Prop where
  /-- `L` is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint L
  /-- `D = (L ρ + ρ L)/2`. -/
  eq : D = (2 : ℂ)⁻¹ • (L * ρ.op + ρ.op * L)

/-- `D` is a possible derivative of a curve of states at `ρ`: it has a symmetric logarithmic
derivative and no trace. -/
structure IsTangent (ρ : DensityOperator H) (D : Op H) : Prop where
  /-- There is a symmetric logarithmic derivative. -/
  exists_isSLD : ∃ L, IsSLD ρ D L
  /-- The trace of a state does not change. -/
  tr_eq_zero : tr D = 0

/-- The **quantum Fisher information** `∑ 2 |⟨eᵢ, D eⱼ⟩|²/(λᵢ + λⱼ)` in an eigenbasis `eᵢ` of `ρ`
with the eigenvalues `λᵢ`; a term with `λᵢ + λⱼ = 0` is zero. It has its meaning for a tangent
`D`, see `IsSLD.expectation_mul_self`. -/
noncomputable def quantumFisher (ρ : DensityOperator H) (D : Op H) : ℝ :=
  ∑ i, ∑ j, 2 * ‖⟪ρ.eigenvectorBasis i, D (ρ.eigenvectorBasis j)⟫_ℂ‖ ^ 2
    / (ρ.eigenvalues i + ρ.eigenvalues j)

/-- The derivative `tr (D E y)` of the probability of the outcome `y`. -/
noncomputable def effectDeriv (M : EffectMeasurement H μ) (D : Op H) (y : μ) : ℝ :=
  (tr (D * M.effect y)).re

/-! ### Traces in an eigenbasis -/

omit [CompleteSpace H] in
/-- `tr (ρ T) = ∑ λᵢ ⟨eᵢ, T eᵢ⟩`. -/
theorem tr_op_mul_eq_sum (ρ : DensityOperator H) (T : Op H) :
    tr (ρ.op * T) = ∑ i, (ρ.eigenvalues i : ℂ)
      * ⟪ρ.eigenvectorBasis i, T (ρ.eigenvectorBasis i)⟫_ℂ := by
  rw [tr_eq_sum_inner ρ.eigenvectorBasis]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, inner_eigenvectorBasis_op]

/-- **The Cauchy–Schwarz inequality** for the form `tr (ρ X† Y)`. -/
theorem norm_sq_tr_op_mul_le (ρ : DensityOperator H) (X Y : Op H) :
    ‖tr (ρ.op * (star X * Y))‖ ^ 2
      ≤ (tr (ρ.op * (star X * X))).re * (tr (ρ.op * (star Y * Y))).re := by
  have hinner : ∀ (A B : Op H) (v : H), ⟪v, (star A * B) v⟫_ℂ = ⟪A v, B v⟫_ℂ := fun A B v => by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hself : ∀ A : Op H, (tr (ρ.op * (star A * A))).re
      = ∑ i, ρ.eigenvalues i * ‖A (ρ.eigenvectorBasis i)‖ ^ 2 := fun A => by
    rw [tr_op_mul_eq_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hinner, Complex.re_ofReal_mul]
    exact congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  rw [hself, hself]
  have h1 : ‖tr (ρ.op * (star X * Y))‖
      ≤ ∑ i, ρ.eigenvalues i * (‖X (ρ.eigenvectorBasis i)‖ * ‖Y (ρ.eigenvectorBasis i)‖) := by
    rw [tr_op_mul_eq_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ρ.eigenvalues_nonneg i)]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (ρ.eigenvalues_nonneg i)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => mul_nonneg (ρ.eigenvalues_nonneg i) (sq_nonneg _))
    (fun i _ => mul_nonneg (ρ.eigenvalues_nonneg i) (sq_nonneg _)) fun i _ => le_of_eq ?_
  ring

/-! ### The symmetric logarithmic derivative -/

section SLD

variable {ρ : DensityOperator H} {D L : Op H}

/-- The matrix elements of `D` in the eigenbasis of `ρ`. -/
private theorem inner_deriv (h : IsSLD ρ D L) (i j : Fin (Module.finrank ℂ H)) :
    ⟪ρ.eigenvectorBasis i, D (ρ.eigenvectorBasis j)⟫_ℂ
      = ((ρ.eigenvalues i + ρ.eigenvalues j) / 2 : ℝ)
        * ⟪ρ.eigenvectorBasis i, L (ρ.eigenvectorBasis j)⟫_ℂ := by
  rw [h.eq, _root_.smul_apply, _root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    inner_smul_right, inner_add_right, inner_eigenvectorBasis_op, ρ.op_apply_eigenvectorBasis,
    map_smul, inner_smul_right]
  push_cast
  ring

/-- **The quantum Fisher information is `tr (ρ L²)`**, for every symmetric logarithmic derivative
`L`; so this number does not depend on the choice of `L`. -/
theorem IsSLD.expectation_mul_self (h : IsSLD ρ D L) :
    ρ.expectation (L * L) = quantumFisher ρ D := by
  set e := ρ.eigenvectorBasis with he
  set l := fun i j => ‖⟪e i, L (e j)⟫_ℂ‖ ^ 2 with hl
  have hsymm : ∀ x y : H, ⟪L x, y⟫_ℂ = ⟪x, L y⟫_ℂ := h.isSelfAdjoint.isSymmetric
  have hlsymm : ∀ i j, l i j = l j i := fun i j => by
    simp only [hl]
    rw [← hsymm, norm_inner_symm]
  have h1 : ρ.expectation (L * L) = ∑ i, ∑ j, ρ.eigenvalues i * l j i := by
    rw [DensityOperator.expectation, tr_op_mul_eq_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, mul_apply_eq_comp, ← hsymm, ← mul_sum,
      e.sum_sq_norm_inner_right]
    exact congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have h2 : ∑ i, ∑ j, ρ.eigenvalues i * l j i = ∑ i, ∑ j, ρ.eigenvalues j * l j i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hlsymm]
  have h3 : quantumFisher ρ D
      = ∑ i, ∑ j, (ρ.eigenvalues i * l j i + ρ.eigenvalues j * l j i) / 2 := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [inner_deriv h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ← he, hlsymm j i]
    simp only [hl]
    rcases eq_or_ne (ρ.eigenvalues i + ρ.eigenvalues j) 0 with h0 | h0
    · rw [h0, div_zero, ← add_mul, h0, zero_mul, zero_div]
    · field_simp
  rw [h3, h1]
  simp only [← sum_div, sum_add_distrib]
  rw [← h2]
  ring

theorem IsSLD.quantumFisher_nonneg (h : IsSLD ρ D L) : 0 ≤ quantumFisher ρ D := by
  rw [← h.expectation_mul_self]
  refine ρ.expectation_nonneg ?_
  have h1 := star_mul_self_nonneg L
  rwa [h.isSelfAdjoint.star_eq] at h1

end SLD

omit [CompleteSpace H] in
theorem quantumFisher_nonneg (ρ : DensityOperator H) (D : Op H) : 0 ≤ quantumFisher ρ D :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => div_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
    (add_nonneg (ρ.eigenvalues_nonneg i) (ρ.eigenvalues_nonneg j))

omit [CompleteSpace H] in
/-- The information is quadratic in the derivative: `F(ρ, t D) = t² F(ρ, D)`. -/
theorem quantumFisher_smul (ρ : DensityOperator H) (D : Op H) (t : ℝ) :
    quantumFisher ρ ((t : ℂ) • D) = t ^ 2 * quantumFisher ρ D := by
  simp only [quantumFisher, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [_root_.smul_apply, inner_smul_right, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  ring

/-- **Existence of the symmetric logarithmic derivative**: it is enough that `D` is self-adjoint
and has no matrix elements within the kernel of `ρ`. -/
theorem exists_isSLD_of_kernel {ρ : DensityOperator H} {D : Op H} (hD : IsSelfAdjoint D)
    (hker : ∀ v w, ρ.op v = 0 → ρ.op w = 0 → ⟪v, D w⟫_ℂ = 0) : ∃ L, IsSLD ρ D L := by
  set e := ρ.eigenvectorBasis with he
  set d := fun i j => ⟪e i, D (e j)⟫_ℂ with hd
  set c : Fin (Module.finrank ℂ H) → Fin (Module.finrank ℂ H) → ℂ := fun i j =>
    (2 / (ρ.eigenvalues i + ρ.eigenvalues j) : ℝ) * d i j with hc
  set L : Op H := ∑ i, ∑ j, c i j • rankOne ℂ (e i) (e j) with hL
  have hcstar : ∀ i j, conj (c i j) = c j i := by
    intro i j
    have h1 : conj (d i j) = d j i := by
      simp only [hd]
      rw [inner_conj_symm]
      exact hD.isSymmetric (e j) (e i)
    simp only [hc, map_mul, Complex.conj_ofReal, h1, add_comm (ρ.eigenvalues i)]
  have hLsa : IsSelfAdjoint L := by
    rw [IsSelfAdjoint, hL, star_sum]
    simp only [star_sum, star_smul, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne,
      Complex.star_def, hcstar]
    rw [sum_comm]
  have hLmat : ∀ k l, ⟪e k, L (e l)⟫_ℂ = c k l := by
    intro k l
    have horth := orthonormal_iff_ite.mp e.orthonormal
    simp only [hL, _root_.sum_apply, _root_.smul_apply, rankOne_apply, inner_sum,
      inner_smul_right, horth, mul_ite, mul_one, mul_zero, sum_ite_irrel,
      sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  refine ⟨L, hLsa, ?_⟩
  have hcoe : (D : H →ₗ[ℂ] H) = (((2 : ℂ)⁻¹ • (L * ρ.op + ρ.op * L) : Op H) : H →ₗ[ℂ] H) := by
    refine e.toBasis.ext fun l => ?_
    refine e.toBasis.repr.injective (Finsupp.ext fun k => ?_)
    rw [e.coe_toBasis_repr_apply, e.coe_toBasis_repr_apply, e.repr_apply_apply,
      e.repr_apply_apply]
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
    rw [_root_.smul_apply, _root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      inner_smul_right, inner_add_right, inner_eigenvectorBasis_op, ← he,
      ρ.op_apply_eigenvectorBasis, ← he, map_smul, inner_smul_right, hLmat]
    change d k l = _
    rcases eq_or_ne (ρ.eigenvalues k + ρ.eigenvalues l) 0 with h0 | h0
    · have hk : ρ.eigenvalues k = 0 :=
        le_antisymm (by linarith [ρ.eigenvalues_nonneg l]) (ρ.eigenvalues_nonneg k)
      have hl : ρ.eigenvalues l = 0 := by linarith
      have h1 : d k l = 0 := hker _ _
        (by rw [he, ρ.op_apply_eigenvectorBasis, hk, Complex.ofReal_zero, zero_smul])
        (by rw [he, ρ.op_apply_eigenvectorBasis, hl, Complex.ofReal_zero, zero_smul])
      rw [h1, hk, hl]
      simp
    · have h1 : ((ρ.eigenvalues k : ℂ) + ρ.eigenvalues l) ≠ 0 := by exact_mod_cast h0
      simp only [hc]
      push_cast
      field_simp
      ring
  exact ContinuousLinearMap.coe_inj.mp hcoe

/-- **A differentiable curve of states** has at every point a symmetric logarithmic derivative:
on the kernel of `ρ` the derivative has no block, because `⟨v, ρ(θ) v⟩ ≥ 0` has a minimum. -/
theorem isTangent_of_hasDerivAt {ρ : ℝ → DensityOperator H} {D : Op H} {θ : ℝ}
    (hd : HasDerivAt (fun t => (ρ t).op) D θ) : IsTangent (ρ θ) D := by
  have hDsa : IsSelfAdjoint D := by
    have h1 := hd.star
    simp only [fun t => ((ρ t).isPositive.isSelfAdjoint).star_eq] at h1
    exact h1.unique hd
  have htr : tr D = 0 := by
    have h1 := (traceCLM (H := H)).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt θ hd
    have h2 : HasDerivAt (fun _ : ℝ => (1 : ℂ)) (tr D) θ :=
      h1.congr_of_eventuallyEq (.of_forall fun t => ((ρ t).tr_op).symm)
    exact h2.unique (hasDerivAt_const θ 1)
  have hdiag : ∀ v, (ρ θ).op v = 0 → ⟪v, D v⟫_ℂ = 0 := by
    intro v hv
    have h1 : HasDerivAt (fun t => ⟪v, (ρ t).op v⟫_ℂ) ⟪v, D v⟫_ℂ θ := by
      have h2 := (innerSL ℂ v).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt θ
        (((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt θ hd)
      exact h2
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ h1
    have h4 : (⟪v, D v⟫_ℂ).re = 0 := by
      refine IsLocalMin.hasDerivAt_eq_zero (.of_forall fun t => ?_) h3
      simp only [Function.comp_apply, Complex.reCLM_apply, hv, inner_zero_right, Complex.zero_re]
      exact (ρ t).isPositive.re_inner_nonneg_right v
    have h5 : conj ⟪v, D v⟫_ℂ = ⟪v, D v⟫_ℂ := by
      rw [inner_conj_symm]
      exact hDsa.isSymmetric v v
    rw [← Complex.conj_eq_iff_re.mp h5, h4, Complex.ofReal_zero]
  refine ⟨exists_isSLD_of_kernel hDsa fun v w hv hw => ?_, htr⟩
  have h1 := hdiag (v + w) (by rw [map_add, hv, hw, add_zero])
  have h2 := hdiag (v + Complex.I • w) (by rw [map_add, map_smul, hv, hw, smul_zero, add_zero])
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, hdiag v hv, hdiag w hw, Complex.conj_I, mul_zero, add_zero,
    zero_add] at h1 h2
  have h3 : (2 * Complex.I) * ⟪v, D w⟫_ℂ = 0 := by linear_combination h2 + Complex.I * h1
  exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

/-! ### Measurements -/

section Measurement

variable {ρ : DensityOperator H} {D L : Op H} (M : EffectMeasurement H μ)

omit [FiniteDimensional ℂ H] in
private theorem exists_star_mul_self_eq (y : μ) : ∃ S : Op H, M.effect y = star S * S :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (M.isPositive y))

/-- `tr (D E) = Re tr (ρ E L)`. -/
private theorem effectDeriv_eq (h : IsSLD ρ D L) (y : μ) :
    effectDeriv M D y = (tr (ρ.op * (M.effect y * L))).re := by
  set E := M.effect y with hE
  have hEsa : star E = E := (M.isPositive y).isSelfAdjoint.star_eq
  have h1 : tr (L * ρ.op * E) = tr (ρ.op * (E * L)) := by
    rw [mul_assoc, tr_mul_comm, mul_assoc]
  have h2 : tr (ρ.op * L * E) = conj (tr (ρ.op * (E * L))) := by
    rw [← tr_star, star_mul, star_mul, h.isSelfAdjoint.star_eq, hEsa,
      ρ.isPositive.isSelfAdjoint.star_eq, tr_mul_comm (L * E)]
    rw [mul_assoc]
  have h3 : tr (D * E) = (2 : ℂ)⁻¹ * (tr (L * ρ.op * E) + tr (ρ.op * L * E)) := by
    rw [h.eq, smul_mul_assoc, tr_smul, add_mul]
    congr 1
    simp [tr]
  rw [effectDeriv, ← hE, h3, h1, h2, Complex.add_conj]
  push_cast
  rw [inv_mul_cancel_left₀ two_ne_zero, Complex.ofReal_re]

/-- The classical inequality behind `I ≤ F`: `(∂p)² ≤ p · tr (ρ L E L)`. -/
private theorem effectDeriv_sq_le (h : IsSLD ρ D L) (y : μ) :
    effectDeriv M D y ^ 2 ≤ M.prob ρ y * (tr (ρ.op * (L * M.effect y * L))).re := by
  obtain ⟨S, hS⟩ := exists_star_mul_self_eq M y
  have h1 := norm_sq_tr_op_mul_le ρ S (S * L)
  have e1 : star S * (S * L) = M.effect y * L := by rw [hS, mul_assoc]
  have e2 : star (S * L) * (S * L) = L * M.effect y * L := by
    rw [hS, star_mul, h.isSelfAdjoint.star_eq]
    simp only [mul_assoc]
  rw [e1, e2, ← hS] at h1
  refine le_trans ?_ h1
  rw [effectDeriv_eq M h, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- The probabilities of a measurement with their derivatives. -/
theorem IsTangent.isFisherTangent (h : IsTangent ρ D) :
    IsFisherTangent (M.prob ρ) (effectDeriv M D) where
  nonneg := (M.isDistribution_prob ρ).nonneg
  sum_eq_one := (M.isDistribution_prob ρ).sum_eq_one
  sum_deriv := by
    simp only [effectDeriv]
    rw [← Complex.re_sum, ← tr_sum, ← mul_sum, M.sum_effect, mul_one, h.tr_eq_zero,
      Complex.zero_re]
  deriv_eq_zero y hy := by
    obtain ⟨L, hL⟩ := h.exists_isSLD
    have h1 := effectDeriv_sq_le M hL y
    rw [hy, zero_mul] at h1
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))

/-- **No measurement has more Fisher information than `F`** (Braunstein and Caves). -/
theorem IsTangent.fisherInformation_le (h : IsTangent ρ D) :
    fisherInformation (M.prob ρ) (effectDeriv M D) ≤ quantumFisher ρ D := by
  obtain ⟨L, hL⟩ := h.exists_isSLD
  have hle : ∀ y, effectDeriv M D y ^ 2 / M.prob ρ y
      ≤ (tr (ρ.op * (L * M.effect y * L))).re := by
    intro y
    have h1 := effectDeriv_sq_le M hL y
    have h0 := (M.isDistribution_prob ρ).nonneg y
    rcases h0.eq_or_lt with h2 | h2
    · rw [← h2, div_zero]
      have h3 : 0 ≤ L * M.effect y * L := by
        have := star_left_conjugate_nonneg
          (ContinuousLinearMap.nonneg_iff_isPositive.mpr (M.isPositive y)) L
        rwa [hL.isSelfAdjoint.star_eq] at this
      exact ρ.expectation_nonneg h3
    · rwa [div_le_iff₀' h2]
  refine (sum_le_sum fun y _ => hle y).trans_eq ?_
  rw [← Complex.re_sum, ← tr_sum, ← mul_sum, ← sum_mul, ← mul_sum, M.sum_effect, mul_one,
    ← hL.expectation_mul_self, DensityOperator.expectation]

end Measurement

/-- **The measurement in an eigenbasis of `L` reaches `F`** (Helstrom; Braunstein and Caves). -/
theorem IsTangent.exists_fisherInformation_eq {ρ : DensityOperator H} {D : Op H}
    (h : IsTangent ρ D) :
    ∃ M : EffectMeasurement H (Fin (Module.finrank ℂ H)),
      fisherInformation (M.prob ρ) (effectDeriv M D) = quantumFisher ρ D := by
  obtain ⟨L, hL⟩ := h.exists_isSLD
  have hsymm : (L : H →ₗ[ℂ] H).IsSymmetric := hL.isSelfAdjoint.isSymmetric
  set f := hsymm.eigenvectorBasis rfl with hf
  set l := hsymm.eigenvalues rfl with hl
  have hLf : ∀ i, L (f i) = (l i : ℂ) • f i := fun i => hsymm.apply_eigenvectorBasis rfl i
  set M := (ProjectiveMeasurement.ofBasis f).toEffects with hM
  have htr : ∀ (T : Op H) (i), tr (T * M.effect i) = ⟪f i, T (f i)⟫_ℂ := fun T i =>
    tr_mul_rankOne T (f i) (f i)
  have hp : ∀ i, M.prob ρ i = (⟪f i, ρ.op (f i)⟫_ℂ).re := fun i => by
    rw [EffectMeasurement.prob, htr]
  have hdp : ∀ i, effectDeriv M D i = l i * M.prob ρ i := by
    intro i
    have h1 : ⟪f i, D (f i)⟫_ℂ = (l i : ℂ) * ⟪f i, ρ.op (f i)⟫_ℂ := by
      have h2 : ⟪f i, L (ρ.op (f i))⟫_ℂ = (l i : ℂ) * ⟪f i, ρ.op (f i)⟫_ℂ := by
        have h3 : ⟪L (f i), ρ.op (f i)⟫_ℂ = ⟪f i, L (ρ.op (f i))⟫_ℂ :=
          hL.isSelfAdjoint.isSymmetric (f i) (ρ.op (f i))
        rw [← h3, hLf, inner_smul_left, Complex.conj_ofReal]
      rw [hL.eq, _root_.smul_apply, _root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        inner_smul_right, inner_add_right, h2, hLf, map_smul, inner_smul_right]
      ring
    rw [effectDeriv, htr, h1, Complex.re_ofReal_mul, hp]
  refine ⟨M, ?_⟩
  have hterm : ∀ i, effectDeriv M D i ^ 2 / M.prob ρ i = l i ^ 2 * M.prob ρ i := by
    intro i
    rw [hdp]
    rcases eq_or_ne (M.prob ρ i) 0 with h0 | h0
    · rw [h0, mul_zero, zero_pow two_ne_zero, zero_div, mul_zero]
    · field_simp
  rw [fisherInformation, sum_congr rfl fun i _ => hterm i, ← hL.expectation_mul_self,
    DensityOperator.expectation, tr_mul_comm, tr_eq_sum_inner f, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have h1 : (L * L * ρ.op) (f i) = L (L (ρ.op (f i))) := rfl
  have h2 : ⟪f i, L (L (ρ.op (f i)))⟫_ℂ = ((l i ^ 2 : ℝ) : ℂ) * ⟪f i, ρ.op (f i)⟫_ℂ := by
    have h3 : ∀ w, ⟪f i, L w⟫_ℂ = (l i : ℂ) * ⟪f i, w⟫_ℂ := fun w => by
      have h4 : ⟪L (f i), w⟫_ℂ = ⟪f i, L w⟫_ℂ := hL.isSelfAdjoint.isSymmetric (f i) w
      rw [← h4, hLf, inner_smul_left, Complex.conj_ofReal]
    rw [h3, h3]
    push_cast
    ring
  rw [h1, h2, Complex.re_ofReal_mul, hp]

/-- **The precision of a quantum measurement**: `N` copies of the state `ρ(θ)` are measured one by
one, each with its own generalized measurement, and the estimate `est` of the outcomes is unbiased
near `θ`. Then `F > 0` and `Var ≥ 1/(N F)`. -/
theorem inv_mul_quantumFisher_le_variance {ρ : ℝ → DensityOperator H} {D : Op H} {θ : ℝ}
    (hd : HasDerivAt (fun t => (ρ t).op) D θ) {N : ℕ} (M : Fin N → EffectMeasurement H μ)
    {est : (Fin N → μ) → ℝ}
    (hest : ∀ᶠ t in 𝓝 θ, ∑ x, (∏ k, (M k).prob (ρ t) (x k)) * est x = t) :
    0 < N * quantumFisher (ρ θ) D ∧ (N * quantumFisher (ρ θ) D)⁻¹
      ≤ outcomeVariance (fun x => ∏ k, (M k).prob (ρ θ) (x k)) est := by
  have htan := isTangent_of_hasDerivAt hd
  have hdp : ∀ (k : Fin N) (y : μ),
      HasDerivAt (fun t => (M k).prob (ρ t) y) (effectDeriv (M k) D y) θ := by
    intro k y
    have h1 := (Complex.reCLM.comp ((traceCLM (H := H)).restrictScalars ℝ)).hasFDerivAt
      |>.comp_hasDerivAt θ (hd.mul_const ((M k).effect y))
    exact h1
  obtain ⟨hpos, hle⟩ := inv_sum_fisherInformation_le_variance
    (p := fun t k => (M k).prob (ρ t)) (fun k => htan.isFisherTangent (M k)) hdp hest
  have hF : ∑ k, fisherInformation ((M k).prob (ρ θ)) (effectDeriv (M k) D)
      ≤ N * quantumFisher (ρ θ) D := by
    refine (sum_le_sum fun k _ => htan.fisherInformation_le (M k)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨hpos.trans_le hF, (inv_anti₀ hpos hF).trans hle⟩

end PhysicsMath.QuantumMechanics.Metrology
