module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import PhysicsMath.QuantumMechanics.MixedStates.Purity
public import PhysicsMath.StatisticalMechanics.Canonical.Gibbs

/-!
# The von Neumann entropy

The entropy `S(ρ) = -Tr (ρ log ρ)` of a density operator is the entropy of the probability
distribution of its eigenvalues. It vanishes exactly for pure states, is largest exactly for the
maximally mixed state and does not change under unitary evolution.

No new postulate is used: everything follows from density operators and the trace.

## Units
As in `StatisticalMechanics/Canonical`, `k_B = 1`.

## Restriction: finite dimensions
The Hilbert space is finite-dimensional. In infinite dimensions the entropy can be infinite, which
is **not covered**. Time evolution enters only as an arbitrary unitary operator, so nothing here
says how fast, or whether, a system approaches equilibrium.

## Main definitions
- `diagonal b p hp`: the density operator with eigenvectors `b i` and probabilities `p i`
- `vonNeumannEntropy ρ`: the entropy of the eigenvalues of `ρ`
- `unitaryTransform U ρ`: the density operator `U ρ U†`

## Main results
- `vonNeumannEntropy_of_apply`: any orthonormal eigenbasis gives the entropy
- `vonNeumannEntropy_eq_tr`: `S(ρ) = -Tr (ρ log ρ)`
- `vonNeumannEntropy_nonneg`, `vonNeumannEntropy_le_log_finrank`: `0 ≤ S ≤ log d`
- `vonNeumannEntropy_eq_zero_iff`: `S = 0` exactly for pure states
- `vonNeumannEntropy_eq_log_finrank_iff`: `S = log d` exactly for `ρ = 1/d`
- `vonNeumannEntropy_unitaryTransform`: invariance under unitary transformations

## References
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*, Ch. V
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §11.3
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Entropy

open Foundations MixedStates MixedStates.DensityOperator StatisticalMechanics.Canonical

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℂ H] in
/-- The trace in an orthonormal basis: `Tr T = ∑ i, ⟪b i, T b i⟫`. -/
theorem tr_eq_sum_inner (b : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] H) :
    tr T = ∑ i, ⟪b i, T (b i)⟫_ℂ := by
  rw [tr, LinearMap.trace_eq_sum_inner _ b]
  rfl

/-- The density operator with the orthonormal eigenvectors `b i` and the probabilities `p i`. -/
noncomputable def diagonal (b : OrthonormalBasis ι ℂ H) (p : ι → ℝ) (hp : IsDistribution p) :
    DensityOperator H :=
  mix p hp.nonneg hp.sum_eq_one fun i => ofState ⟨b i, b.norm_eq_one i⟩

/-- `b i` is an eigenvector of `diagonal b p` with eigenvalue `p i`. -/
theorem diagonal_apply (b : OrthonormalBasis ι ℂ H) (p : ι → ℝ) (hp : IsDistribution p) (j : ι) :
    (diagonal b p hp).op (b j) = (p j : ℂ) • b j := by
  classical
  simp [diagonal, mix, ofState, _root_.sum_apply, rankOne_apply,
    b.inner_eq_ite, ite_smul]

omit [FiniteDimensional ℂ H] in
/-- A density operator with the orthonormal eigenvectors `b i` has a probability distribution of
eigenvalues. -/
theorem isDistribution_of_apply (ρ : DensityOperator H) (b : OrthonormalBasis ι ℂ H) (w : ι → ℝ)
    (h : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) : IsDistribution w := by
  have hw : ∀ i, ⟪b i, ρ.op (b i)⟫_ℂ = (w i : ℂ) := fun i => by
    rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one]
    simp
  refine ⟨fun i => ?_, ?_⟩
  · have := ρ.isPositive.re_inner_nonneg_right (b i)
    rwa [hw] at this
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← ρ.tr_op, tr_eq_sum_inner b]
    exact Finset.sum_congr rfl fun i _ => (hw i).symm

omit [FiniteDimensional ℂ H] in
/-- A density operator is determined by its eigenvectors and eigenvalues. -/
theorem op_eq_of_apply {S T : H →L[ℂ] H} (b : OrthonormalBasis ι ℂ H)
    (h : ∀ i, S (b i) = T (b i)) : S = T :=
  ContinuousLinearMap.coe_inj.mp (b.toBasis.ext fun i => by simpa using h i)

/-- A density operator with the eigenvectors `b i` is `diagonal b w`. -/
theorem eq_diagonal_of_apply (ρ : DensityOperator H) (b : OrthonormalBasis ι ℂ H) (w : ι → ℝ)
    (h : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) :
    ρ = diagonal b w (isDistribution_of_apply ρ b w h) :=
  DensityOperator.ext (op_eq_of_apply b fun i => by rw [h, diagonal_apply])

/-- The eigenvalues of a density operator form a probability distribution. -/
theorem isDistribution_eigenvalues (ρ : DensityOperator H) : IsDistribution ρ.eigenvalues :=
  ⟨ρ.eigenvalues_nonneg, ρ.sum_eigenvalues⟩

/-- A positive vector expectation value of zero means that `ρ` annihilates the vector. -/
theorem apply_eq_zero_of_re_inner_eq_zero (ρ : DensityOperator H) {v : H}
    (h : (⟪v, ρ.op v⟫_ℂ).re = 0) : ρ.op v = 0 := by
  have hsum : ∑ j, ‖⟪ρ.eigenvectorBasis j, v⟫_ℂ‖ ^ 2 * ρ.eigenvalues j = 0 := by
    rw [← h, ← ρ.eigenvectorBasis.sum_inner_mul_inner v (ρ.op v), Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ⟪ρ.eigenvectorBasis j, ρ.op v⟫_ℂ
        = (ρ.eigenvalues j : ℂ) * ⟪ρ.eigenvectorBasis j, v⟫_ℂ := by
      have := ρ.isPositive.isSymmetric (ρ.eigenvectorBasis j) v
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, ρ.op_apply_eigenvectorBasis, inner_smul_left, Complex.conj_ofReal]
    rw [hj, ← inner_conj_symm v, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  refine ρ.eigenvectorBasis.repr.injective (PiLp.ext fun j => ?_)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (sq_nonneg _) (ρ.eigenvalues_nonneg k)).mp hsum j (Finset.mem_univ j)
  have := ρ.isPositive.isSymmetric (ρ.eigenvectorBasis j) v
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [ρ.eigenvectorBasis.repr_apply_apply, ← this, ρ.op_apply_eigenvectorBasis, inner_smul_left,
    Complex.conj_ofReal, map_zero]
  change _ = (0 : ℂ)
  rcases mul_eq_zero.mp hj with h0 | h0
  · have : ⟪ρ.eigenvectorBasis j, v⟫_ℂ = 0 := by simpa using h0
    rw [this, mul_zero]
  · rw [h0, Complex.ofReal_zero, zero_mul]

variable [CompleteSpace H]

/-- The functional calculus acts on an eigenvector by applying the function to the eigenvalue. -/
theorem cfc_apply_eigenvector {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {v : H} {c : ℝ}
    (hv : T v = (c : ℂ) • v) (f : ℝ → ℝ) : cfc f T v = (f c : ℂ) • v := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hfin : (spectrum ℝ T).Finite := by
    have h : (spectrum ℂ T).Finite := by
      rw [ContinuousLinearMap.spectrum_eq]
      have : spectrum ℂ (T : Module.End ℂ H) = {μ | Module.End.HasEigenvalue (T : H →ₗ[ℂ] H) μ} :=
        Set.ext fun μ => Module.End.hasEigenvalue_iff_mem_spectrum.symm
      rw [this]
      exact Module.End.finite_hasEigenvalue _
    rw [← spectrum.preimage_algebraMap ℂ]
    exact h.preimage Complex.ofReal_injective.injOn
  have hc : c ∈ spectrum ℝ T := by
    rw [spectrum.mem_iff]
    intro hu
    have h0 : (algebraMap ℝ (H →L[ℂ] H) c - T) v = 0 := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hv,
        Complex.coe_smul, sub_self]
    refine hv0 ?_
    obtain ⟨u, hu⟩ := hu
    have := congrArg (fun S : H →L[ℂ] H => S v) (u.inv_mul)
    simp only [mul_apply_eq_comp, hu, h0, map_zero, one_apply_eq_self] at this
    exact this.symm
  classical
  let p := Lagrange.interpolate hfin.toFinset id f
  have hp : ∀ x ∈ spectrum ℝ T, p.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node f Function.injective_id.injOn (hfin.mem_toFinset.mpr hx)
  have hpow : ∀ n : ℕ, (T ^ n) v = ((c ^ n : ℝ) : ℂ) • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, ← Complex.ofReal_mul,
        ← pow_succ']
  have haeval : ∀ q : Polynomial ℝ, (Polynomial.aeval T q) v = ((q.eval c : ℝ) : ℂ) • v := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add, add_apply, hq, hr, Polynomial.eval_add, Complex.ofReal_add,
        add_smul]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_apply, hpow, Complex.ofReal_mul, mul_smul,
        Complex.coe_smul a]
  rw [cfc_congr fun x hx => (hp x hx).symm, cfc_polynomial p T hT, haeval, hp c hc]

/-- `Tr (ρ f(ρ)) = ∑ i, w i f(w i)` in any orthonormal eigenbasis of `ρ`. -/
theorem tr_op_mul_cfc (ρ : DensityOperator H) (b : OrthonormalBasis ι ℂ H) (w : ι → ℝ)
    (h : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) (f : ℝ → ℝ) :
    tr (ρ.op * cfc f ρ.op) = ((∑ i, w i * f (w i) : ℝ) : ℂ) := by
  rw [tr_eq_sum_inner b, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, cfc_apply_eigenvector ρ.isPositive.isSelfAdjoint (h i), map_smul, h,
    inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one,
    Complex.ofReal_mul]
  simp [mul_comm]

/-- The **von Neumann entropy**: the entropy of the eigenvalues of `ρ`. -/
noncomputable def vonNeumannEntropy (ρ : DensityOperator H) : ℝ := entropy ρ.eigenvalues

/-- **`S(ρ) = -Tr (ρ log ρ)`**. -/
theorem vonNeumannEntropy_eq_tr (ρ : DensityOperator H) :
    vonNeumannEntropy ρ = -(tr (ρ.op * CFC.log ρ.op)).re := by
  unfold vonNeumannEntropy entropy
  rw [CFC.log, tr_op_mul_cfc ρ ρ.eigenvectorBasis _ ρ.op_apply_eigenvectorBasis,
    Complex.ofReal_re, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [negMulLog, neg_mul]

/-- The entropy can be computed in any orthonormal eigenbasis. -/
theorem vonNeumannEntropy_of_apply (ρ : DensityOperator H) (b : OrthonormalBasis ι ℂ H)
    (w : ι → ℝ) (h : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) : vonNeumannEntropy ρ = entropy w := by
  rw [vonNeumannEntropy_eq_tr, CFC.log, tr_op_mul_cfc ρ b w h, Complex.ofReal_re, entropy,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [negMulLog, neg_mul]

/-- The entropy of `diagonal b p` is the entropy of `p`. -/
theorem vonNeumannEntropy_diagonal (b : OrthonormalBasis ι ℂ H) (p : ι → ℝ)
    (hp : IsDistribution p) : vonNeumannEntropy (diagonal b p hp) = entropy p :=
  vonNeumannEntropy_of_apply _ b p (diagonal_apply b p hp)

/-! ### Bounds -/

omit [CompleteSpace H] in
/-- **The entropy is nonnegative.** -/
theorem vonNeumannEntropy_nonneg (ρ : DensityOperator H) : 0 ≤ vonNeumannEntropy ρ := by
  unfold vonNeumannEntropy entropy
  exact Finset.sum_nonneg fun i _ =>
    negMulLog_nonneg (ρ.eigenvalues_nonneg i) (ρ.eigenvalues_le_one i)

omit [CompleteSpace H] in
/-- **The entropy vanishes exactly for pure states.** -/
theorem vonNeumannEntropy_eq_zero_iff (ρ : DensityOperator H) :
    vonNeumannEntropy ρ = 0 ↔ ρ.IsPure := by
  have h01 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (negMulLog x = 0 ↔ x * (1 - x) = 0) := by
    intro x hx0 hx1
    constructor
    · intro h
      rcases hx0.eq_or_lt with rfl | hx0
      · simp
      rw [negMulLog, neg_mul, neg_eq_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h hx0.ne'
      · rw [Real.eq_one_of_pos_of_log_eq_zero hx0 h]; ring
    · intro h
      rcases mul_eq_zero.mp h with rfl | h
      · simp
      · rw [show x = 1 by linarith, negMulLog_one]
  have hsum : ∑ i, ρ.eigenvalues i * (1 - ρ.eigenvalues i) = 1 - ρ.purity := by
    simp only [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]
    rw [ρ.sum_eigenvalues, ← ρ.purity_eq_sum]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ ρ.eigenvalues i * (1 - ρ.eigenvalues i) := fun i _ =>
    mul_nonneg (ρ.eigenvalues_nonneg i) (sub_nonneg.mpr (ρ.eigenvalues_le_one i))
  rw [← purity_eq_one_iff, vonNeumannEntropy, entropy,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      negMulLog_nonneg (ρ.eigenvalues_nonneg i) (ρ.eigenvalues_le_one i)]
  rw [show ρ.purity = 1 ↔ 1 - ρ.purity = 0 by rw [sub_eq_zero]; exact eq_comm, ← hsum,
    Finset.sum_eq_zero_iff_of_nonneg hnn]
  exact forall₂_congr fun i _ => h01 _ (ρ.eigenvalues_nonneg i) (ρ.eigenvalues_le_one i)

omit [CompleteSpace H] in
/-- A pure state has entropy zero. -/
theorem vonNeumannEntropy_ofState (ψ : State H) : vonNeumannEntropy (ofState ψ) = 0 :=
  (vonNeumannEntropy_eq_zero_iff _).mpr ⟨ψ, rfl⟩

omit [CompleteSpace H] in
/-- A space that carries a density operator has positive dimension. -/
theorem finrank_pos_of_densityOperator (ρ : DensityOperator H) : 0 < Module.finrank ℂ H := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have := ρ.sum_eigenvalues
  have : IsEmpty (Fin (Module.finrank ℂ H)) := by rw [h]; infer_instance
  simp at *

omit [CompleteSpace H] in
private theorem uniform_facts (ρ : DensityOperator H) :
    IsDistribution (fun _ : Fin (Module.finrank ℂ H) => (Module.finrank ℂ H : ℝ)⁻¹) ∧
      -∑ i, ρ.eigenvalues i * log ((Module.finrank ℂ H : ℝ)⁻¹)
        = log (Module.finrank ℂ H) := by
  have hd : (Module.finrank ℂ H : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_pos_of_densityOperator ρ).ne'
  refine ⟨⟨fun _ => by positivity, ?_⟩, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd]
  · rw [← Finset.sum_mul, ρ.sum_eigenvalues, one_mul, log_inv, neg_neg]

omit [CompleteSpace H] in
/-- **The entropy is at most `log d`**, where `d` is the dimension. -/
theorem vonNeumannEntropy_le_log_finrank (ρ : DensityOperator H) :
    vonNeumannEntropy ρ ≤ log (Module.finrank ℂ H) := by
  have h := uniform_facts ρ
  have hd : 0 < (Module.finrank ℂ H : ℝ) := Nat.cast_pos.mpr (finrank_pos_of_densityOperator ρ)
  rw [← h.2]
  exact entropy_le_neg_sum_mul_log (isDistribution_eigenvalues ρ) h.1
    fun _ h0 => absurd h0 (inv_pos.mpr hd).ne'

omit [CompleteSpace H] in
/-- **The entropy is `log d` exactly for the maximally mixed state** `ρ = 1/d`. -/
theorem vonNeumannEntropy_eq_log_finrank_iff (ρ : DensityOperator H) :
    vonNeumannEntropy ρ = log (Module.finrank ℂ H)
      ↔ ρ.op = (Module.finrank ℂ H : ℂ)⁻¹ • 1 := by
  have h := uniform_facts ρ
  have hd : 0 < (Module.finrank ℂ H : ℝ) := Nat.cast_pos.mpr (finrank_pos_of_densityOperator ρ)
  rw [← h.2, vonNeumannEntropy,
    entropy_eq_neg_sum_mul_log_iff (isDistribution_eigenvalues ρ) h.1
      fun _ h0 => absurd h0 (inv_pos.mpr hd).ne']
  constructor
  · intro he
    refine op_eq_of_apply ρ.eigenvectorBasis fun i => ?_
    rw [ρ.op_apply_eigenvectorBasis, congrFun he i]
    simp
  · intro he
    funext i
    have h1 := ρ.op_apply_eigenvectorBasis i
    rw [he, smul_apply, one_apply_eq_self] at h1
    have h2 := smul_left_injective ℂ (ρ.eigenvectorBasis.toBasis.ne_zero i)
      (show (fun c : ℂ => c • ρ.eigenvectorBasis.toBasis i) _ = _ by
        simpa [-Complex.coe_smul] using h1)
    apply Complex.ofReal_injective
    simpa using h2.symm

/-! ### Unitary transformations -/

variable [CompleteSpace K]

/-- The density operator `U ρ U†` for a unitary `U`, possibly onto another space. Unitary time
evolution has this form. -/
noncomputable def unitaryTransform (U : H ≃ₗᵢ[ℂ] K) (ρ : DensityOperator H) :
    DensityOperator K where
  op := (U.toContinuousLinearEquiv : H →L[ℂ] K) ∘L ρ.op
    ∘L (U.symm.toContinuousLinearEquiv : K →L[ℂ] H)
  isPositive := by
    have := FiniteDimensional.completeSpace ℂ H
    have := FiniteDimensional.completeSpace ℂ K
    have h := ρ.isPositive.conj_adjoint (U.toContinuousLinearEquiv : H →L[ℂ] K)
    rwa [LinearIsometryEquiv.adjoint_eq_symm] at h
  tr_op := by
    rw [← ρ.tr_op]
    exact LinearMap.trace_conj' (ρ.op : H →ₗ[ℂ] H) U.toLinearEquiv

omit [CompleteSpace H] [CompleteSpace K] in
/-- `(U ρ U†) v = U (ρ (U† v))`. -/
theorem unitaryTransform_apply (U : H ≃ₗᵢ[ℂ] K) (ρ : DensityOperator H) (v : K) :
    (unitaryTransform U ρ).op v = U (ρ.op (U.symm v)) :=
  (rfl)

omit [CompleteSpace H] [CompleteSpace K] in
/-- `U` maps the eigenvectors of `ρ` to eigenvectors of `U ρ U†` with the same eigenvalues. -/
theorem unitaryTransform_apply_eigenvectorBasis (U : H ≃ₗᵢ[ℂ] K) (ρ : DensityOperator H)
    (i : Fin (Module.finrank ℂ H)) :
    (unitaryTransform U ρ).op (ρ.eigenvectorBasis.map U i)
      = (ρ.eigenvalues i : ℂ) • ρ.eigenvectorBasis.map U i := by
  rw [OrthonormalBasis.map_apply, unitaryTransform_apply, U.symm_apply_apply,
    ρ.op_apply_eigenvectorBasis, map_smul]

omit [CompleteSpace H] in
/-- **The entropy is invariant under unitary transformations.** -/
theorem vonNeumannEntropy_unitaryTransform (U : H ≃ₗᵢ[ℂ] K) (ρ : DensityOperator H) :
    vonNeumannEntropy (unitaryTransform U ρ) = vonNeumannEntropy ρ :=
  vonNeumannEntropy_of_apply _ (ρ.eigenvectorBasis.map U) ρ.eigenvalues
    (unitaryTransform_apply_eigenvectorBasis U ρ)

omit [CompleteSpace H] [CompleteSpace K] in
/-- A unitary transformation maps the pure state `ψ` to the pure state `U ψ`. -/
theorem unitaryTransform_ofState (U : H ≃ₗᵢ[ℂ] K) (ψ : State H) :
    unitaryTransform U (ofState ψ) = ofState ⟨U ψ.vec, by rw [U.norm_map, ψ.norm_vec]⟩ := by
  refine DensityOperator.ext (ContinuousLinearMap.ext fun v => ?_)
  rw [unitaryTransform_apply]
  simp only [ofState, rankOne_apply, map_smul]
  rw [← U.inner_map_map ψ.vec, U.apply_symm_apply]

omit [CompleteSpace H] [CompleteSpace K] in
/-- `Tr (U ρ U† A) = Tr (ρ (U† A U))`, the Heisenberg picture. -/
theorem tr_unitaryTransform_mul (U : H ≃ₗᵢ[ℂ] K) (ρ : DensityOperator H) (A : K →L[ℂ] K)
    (B : H →L[ℂ] H) (hB : ∀ v, B v = U.symm (A (U v))) :
    tr ((unitaryTransform U ρ).op * A) = tr (ρ.op * B) := by
  have b := stdOrthonormalBasis ℂ H
  rw [tr_mul_comm, tr_mul_comm ρ.op, tr_eq_sum_inner (b.map U), tr_eq_sum_inner b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [OrthonormalBasis.map_apply, mul_apply_eq_comp, mul_apply_eq_comp, unitaryTransform_apply,
    U.symm_apply_apply, hB, ← U.inner_map_map (b i), U.apply_symm_apply]

end PhysicsMath.QuantumMechanics.Entropy
