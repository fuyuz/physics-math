module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import PhysicsMath.QuantumMechanics.Entropy.Measurement
public import PhysicsMath.QuantumMechanics.ManyBody.Support

/-!
# The state of a part of a lattice system and its entanglement entropy

The state of the sites in `X`, when the whole system is in the pure state `ψ`, is the partial trace
of `|ψ⟩⟨ψ|` over the other sites. The **entanglement entropy** of `X` is its von Neumann entropy.

## Physical assumptions
No new postulate: state vectors and density operators. The composition of the sites is that of
`ManyBody/Support.lean`.

## Main definitions
- `reducedState χ X`: the density operator of the sites in `X`
- `entanglementEntropy χ X`: its von Neumann entropy

## Main results
- `inner_onSites_eq_tr`: the reduced state gives the expectation values of all operators of `X`
- `outcomeProb_reducedState`: the probabilities of a measurement on `X`
- `purity_reducedState`: the purity in terms of the matrix elements
- `entanglementEntropy_eq_zero_of_product`, `entanglementEntropy_eq_zero_of_basis`: product
  states and basis states are not entangled
- `neg_log_purity_le_vonNeumannEntropy`: `S ≥ -log Tr ρ²`
- `continuous_vonNeumannEntropy`: the entropy depends continuously on the state

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.4.3, §11.3
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate ComplexOrder

namespace PhysicsMath.QuantumMechanics.ManyBodyLocalization

open Foundations MixedStates MixedStates.DensityOperator Entropy ManyBody

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

/-- The amplitudes of `ψ` as a matrix from the configurations outside `X` to those inside. -/
def amplitudeMatrix (ψ : Config Q → ℂ) (X : Finset Λ) :
    Matrix (Inside Q X) (Outside Q X) ℂ :=
  Matrix.of fun a p => ψ ((splitConfig X).symm (a, p))

/-- The reduced density matrix of the sites in `X`: the partial trace of `|ψ⟩⟨ψ|`. -/
def reducedMatrix (ψ : Config Q → ℂ) (X : Finset Λ) : Matrix (Inside Q X) (Inside Q X) ℂ :=
  amplitudeMatrix ψ X * (amplitudeMatrix ψ X)ᴴ

omit [∀ x, DecidableEq (Q x)] in
theorem reducedMatrix_apply (ψ : Config Q → ℂ) (X : Finset Λ) (a b : Inside Q X) :
    reducedMatrix ψ X a b
      = ∑ p, ψ ((splitConfig X).symm (a, p)) * conj (ψ ((splitConfig X).symm (b, p))) :=
  rfl

omit [∀ x, DecidableEq (Q x)] in
/-- A sum over all configurations is a sum over those inside and outside `X`. -/
theorem sum_config_split {M : Type*} [AddCommMonoid M] (X : Finset Λ) (f : Config Q → M) :
    ∑ σ, f σ = ∑ p, ∑ a, f ((splitConfig X).symm (a, p)) := by
  rw [← Equiv.sum_comp (splitConfig X).symm f, Fintype.sum_prod_type_right]

omit [(x : Λ) → DecidableEq (Q x)] in
theorem trace_reducedMatrix (χ : State (EuclideanSpace ℂ (Config Q))) (X : Finset Λ) :
    (reducedMatrix (⇑χ.vec) X).trace = 1 := by
  have h : ∑ σ, ‖χ.vec σ‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, χ.norm_vec, one_pow]
  rw [sum_config_split X, sum_comm] at h
  simp only [Matrix.trace, diag_apply, reducedMatrix_apply, Complex.mul_conj']
  exact_mod_cast h

/-- The trace of the operator of a matrix is the trace of the matrix. -/
theorem tr_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    tr (toEuclideanCLM (𝕜 := ℂ) M) = M.trace := by
  rw [tr, coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanLin_eq_toLin_orthonormal,
    trace_toLin_eq]

/-- The **state of the sites in `X`** when the whole system is in the state `χ`. -/
noncomputable def reducedState (χ : State (EuclideanSpace ℂ (Config Q))) (X : Finset Λ) :
    DensityOperator (EuclideanSpace ℂ (Inside Q X)) where
  op := toEuclideanCLM (𝕜 := ℂ) (reducedMatrix (⇑χ.vec) X)
  isPositive := by
    rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, coe_toEuclideanCLM_eq_toEuclideanLin,
      isPositive_toEuclideanLin_iff]
    exact posSemidef_self_mul_conjTranspose _
  tr_op := by rw [tr_toEuclideanCLM, trace_reducedMatrix]

/-- The **entanglement entropy** of the sites in `X` with the rest of the system. -/
noncomputable def entanglementEntropy (χ : State (EuclideanSpace ℂ (Config Q)))
    (X : Finset Λ) : ℝ :=
  vonNeumannEntropy (reducedState χ X)

/-- The reduced state gives the expectation values of all operators of the sites in `X`. -/
theorem inner_onSites_eq_tr (χ : State (EuclideanSpace ℂ (Config Q))) (X : Finset Λ)
    (m : Matrix (Inside Q X) (Inside Q X) ℂ) :
    ⟪χ.vec, toEuclideanCLM (𝕜 := ℂ) (onSites X m) χ.vec⟫_ℂ
      = tr ((reducedState χ X).op * toEuclideanCLM (𝕜 := ℂ) m) := by
  change _ = tr (toEuclideanCLM (𝕜 := ℂ) (reducedMatrix (⇑χ.vec) X)
    * toEuclideanCLM (𝕜 := ℂ) m)
  rw [← map_mul, tr_toEuclideanCLM, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change star ⇑χ.vec ⬝ᵥ (onSites X m *ᵥ ⇑χ.vec) = _
  set ψ : Config Q → ℂ := ⇑χ.vec
  have hc : ∀ (a : Inside Q X) (p : Outside Q X),
      (fun x : {x // x ∈ X} => (splitConfig X).symm (a, p) x) = a := fun a p =>
    congrArg Prod.fst ((splitConfig X).apply_symm_apply (a, p))
  have hp : ∀ (a : Inside Q X) (p : Outside Q X),
      (fun x : {x // x ∉ X} => (splitConfig X).symm (a, p) x) = p := fun a p =>
    congrArg Prod.snd ((splitConfig X).apply_symm_apply (a, p))
  have happly : ∀ a b p q, onSites X m ((splitConfig X).symm (a, p))
      ((splitConfig X).symm (b, q)) = if p = q then m a b else 0 := by
    intro a b p q
    have h : (∀ x ∉ X, (splitConfig X).symm (a, p) x = (splitConfig X).symm (b, q) x)
        ↔ p = q := by
      rw [← hp a p, ← hp b q, funext_iff, Subtype.forall]
      simp only [hp]
    simp only [onSites_apply, h, hc]
  have hmv : ∀ a p, (onSites X m *ᵥ ψ) ((splitConfig X).symm (a, p))
      = ∑ b, m a b * ψ ((splitConfig X).symm (b, p)) := by
    intro a p
    rw [mulVec, dotProduct, sum_config_split X]
    simp only [happly, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
      ite_true]
  rw [dotProduct, sum_config_split X, sum_comm]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, reducedMatrix_apply, Pi.star_apply, hmv,
    sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun p _ => by
    rw [← starRingEnd_apply]
    ring

/-- The probability of the outcome `k` of a measurement on the sites in `X` in the basis `b`:
`∑_p |∑_a conj (b k a) ψ (a, p)|²`. -/
theorem outcomeProb_reducedState {ι : Type*} [Fintype ι]
    (χ : State (EuclideanSpace ℂ (Config Q))) (X : Finset Λ)
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ (Inside Q X))) (k : ι) :
    outcomeProb (reducedState χ X) b k
      = ∑ p, ‖∑ a, conj (b k a) * χ.vec ((splitConfig X).symm (a, p))‖ ^ 2 := by
  have h : ⟪b k, (reducedState χ X).op (b k)⟫_ℂ
      = ((∑ p, ‖∑ a, conj (b k a) * χ.vec ((splitConfig X).symm (a, p))‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [← Complex.mul_conj', map_sum, map_mul, Complex.conj_conj]
    change ⟪b k, toEuclideanCLM (𝕜 := ℂ) (reducedMatrix (⇑χ.vec) X) (b k)⟫_ℂ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star ⇑(b k) ⬝ᵥ (reducedMatrix (⇑χ.vec) X *ᵥ ⇑(b k)) = _
    simp only [dotProduct, mulVec, reducedMatrix_apply, Pi.star_apply, ← starRingEnd_apply,
      sum_mul, mul_sum]
    symm
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun a' _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun a _ => by ring
  rw [outcomeProb, h, Complex.ofReal_re]

/-- The purity of the state of the sites in `X` is `∑_{a b} |ρ_{ab}|²`. -/
theorem purity_reducedState (χ : State (EuclideanSpace ℂ (Config Q))) (X : Finset Λ) :
    (reducedState χ X).purity = ∑ a, ∑ b, ‖reducedMatrix (⇑χ.vec) X a b‖ ^ 2 := by
  have h : tr ((reducedState χ X).op * (reducedState χ X).op)
      = ((∑ a, ∑ b, ‖reducedMatrix (⇑χ.vec) X a b‖ ^ 2 : ℝ) : ℂ) := by
    change tr (toEuclideanCLM (𝕜 := ℂ) (reducedMatrix (⇑χ.vec) X)
      * toEuclideanCLM (𝕜 := ℂ) (reducedMatrix (⇑χ.vec) X)) = _
    rw [← map_mul, tr_toEuclideanCLM]
    push_cast
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [← Complex.mul_conj']
    congr 1
    exact ((isHermitian_mul_conjTranspose_self (amplitudeMatrix (⇑χ.vec) X)).apply b a).symm
  rw [DensityOperator.purity, h, Complex.ofReal_re]

/-! ### Facts about the entropy -/

section Facts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The entropy of the second order is at most the entropy: `-log Tr ρ² ≤ S(ρ)`. -/
theorem neg_log_purity_le_vonNeumannEntropy (ρ : DensityOperator H) :
    -Real.log ρ.purity ≤ vonNeumannEntropy ρ := by
  have hpos : 0 < ρ.purity := by
    rw [purity_eq_sum]
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero
      (ρ.sum_eigenvalues.trans_ne one_ne_zero)
    exact sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩
  have hterm : ∀ i, ρ.eigenvalues i * -Real.log ρ.purity - Real.negMulLog (ρ.eigenvalues i)
      ≤ ρ.eigenvalues i ^ 2 / ρ.purity - ρ.eigenvalues i := by
    intro i
    rcases (ρ.eigenvalues_nonneg i).eq_or_lt with h | h
    · simp [← h]
    have h1 := Real.log_le_sub_one_of_pos (div_pos h hpos)
    rw [Real.log_div h.ne' hpos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : ρ.eigenvalues i * (ρ.eigenvalues i / ρ.purity - 1)
        = ρ.eigenvalues i ^ 2 / ρ.purity - ρ.eigenvalues i := by ring
    rw [h3] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [Real.negMulLog]
    ring
  have h := sum_le_sum fun i (_ : i ∈ univ) => hterm i
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, ← purity_eq_sum,
    ρ.sum_eigenvalues, one_mul, div_self hpos.ne', sub_self] at h
  exact sub_nonpos.1 h

variable [CompleteSpace H]

/-- The entropy is the trace of `-ρ log ρ`, defined by the functional calculus. -/
theorem vonNeumannEntropy_eq_tr_cfc_negMulLog (ρ : DensityOperator H) :
    vonNeumannEntropy ρ = (tr (cfc Real.negMulLog ρ.op)).re := by
  have hsa : IsSelfAdjoint ρ.op := ρ.isPositive.isSelfAdjoint
  rw [tr_eq_sum_inner ρ.eigenvectorBasis, Complex.re_sum, vonNeumannEntropy,
    StatisticalMechanics.Canonical.entropy]
  refine sum_congr rfl fun i _ => ?_
  rw [cfc_apply_eigenvector hsa (ρ.op_apply_eigenvectorBasis i), inner_smul_right,
    inner_self_eq_norm_sq_to_K, ρ.eigenvectorBasis.norm_eq_one]
  simp

/-- The entropy depends continuously on the density operator. -/
theorem continuous_vonNeumannEntropy {T : Type*} [TopologicalSpace T]
    {ρ : T → DensityOperator H} (hρ : Continuous fun t => (ρ t).op) :
    Continuous fun t => vonNeumannEntropy (ρ t) := by
  have hspec : ∀ t, spectrum ℝ (ρ t).op ⊆ Set.Icc (-1) 1 := fun t x hx => by
    have : Nontrivial H := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have := (ρ t).tr_op
      rw [Subsingleton.elim (ρ t).op 0] at this
      simp [tr] at this
    have h := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs] at h
    exact abs_le.1 (h.trans (ρ t).norm_op_le_one)
  have hc : Continuous fun t => cfc Real.negMulLog (ρ t).op :=
    Continuous.cfc' isCompact_Icc _ hρ hspec Real.continuous_negMulLog.continuousOn
      fun t => (ρ t).isPositive.isSelfAdjoint
  have htr : Continuous (traceCLM : (H →L[ℂ] H) →L[ℂ] ℂ) := traceCLM.continuous
  simp only [vonNeumannEntropy_eq_tr_cfc_negMulLog]
  exact Complex.continuous_re.comp (htr.comp hc)

end Facts

/-- **A product state is not entangled.** -/
theorem entanglementEntropy_eq_zero_of_product (χ : State (EuclideanSpace ℂ (Config Q)))
    (X : Finset Λ) (f : Inside Q X → ℂ) (g : Outside Q X → ℂ)
    (h : ∀ a p, χ.vec ((splitConfig X).symm (a, p)) = f a * g p) :
    entanglementEntropy χ X = 0 := by
  set F := ∑ a, ‖f a‖ ^ 2 with hF
  set G := ∑ p, ‖g p‖ ^ 2 with hG
  have hρ : ∀ a b, reducedMatrix (⇑χ.vec) X a b = f a * conj (f b) * (G : ℂ) := by
    intro a b
    rw [reducedMatrix_apply, hG]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [h, h, map_mul, ← Complex.mul_conj']
    ring
  have hFG : F * G = 1 := by
    have htr := trace_reducedMatrix χ X
    simp only [Matrix.trace, diag_apply, hρ, Complex.mul_conj'] at htr
    rw [← sum_mul] at htr
    exact_mod_cast htr
  have hpur : (reducedState χ X).purity = 1 := by
    have hG0 : 0 ≤ G := sum_nonneg fun _ _ => sq_nonneg _
    have hterm : ∀ a b, ‖reducedMatrix (⇑χ.vec) X a b‖ ^ 2
        = ‖f a‖ ^ 2 * ‖f b‖ ^ 2 * G ^ 2 := fun a b => by
      rw [hρ, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hG0]
      ring
    rw [purity_reducedState]
    simp only [hterm, ← sum_mul, ← mul_sum, ← hF]
    linear_combination (F * G + 1) * hFG
  rw [entanglementEntropy, vonNeumannEntropy_eq_zero_iff]
  exact (purity_eq_one_iff _).1 hpur

/-- **A basis state is not entangled**, for any part `X` of the system. In particular the
eigenstates of conserved local spins (`toEuclideanCLM_hamiltonian_single`), anywhere in the
spectrum, have no entanglement. -/
theorem entanglementEntropy_eq_zero_of_basis (χ : State (EuclideanSpace ℂ (Config Q)))
    (X : Finset Λ) (σ : Config Q) (h : χ.vec = EuclideanSpace.single σ 1) :
    entanglementEntropy χ X = 0 := by
  refine entanglementEntropy_eq_zero_of_product χ X (Pi.single (splitConfig X σ).1 1)
    (Pi.single (splitConfig X σ).2 1) fun a p => ?_
  rw [h, PiLp.single_apply]
  have e : (splitConfig X).symm (a, p) = σ ↔ a = (splitConfig X σ).1 ∧ p = (splitConfig X σ).2 := by
    rw [Equiv.symm_apply_eq, Prod.ext_iff]
  simp only [e, Pi.single_apply, ite_and]
  split_ifs <;> simp

end PhysicsMath.QuantumMechanics.ManyBodyLocalization
