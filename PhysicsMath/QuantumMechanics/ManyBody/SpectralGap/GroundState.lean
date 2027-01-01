module

public import PhysicsMath.Mathematics.PurityGap
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import PhysicsMath.QuantumMechanics.ManyBody.Evolution

/-!
# Gapped ground states and correlation functions

A vector `ψ` is the **unique ground state with energy `E₀` and spectral gap `γ > 0`** of the
Hamiltonian `H` if `‖ψ‖ = 1`, `H ψ = E₀ ψ`, and every vector orthogonal to `ψ` has an energy
expectation of at least `(E₀ + γ) ‖φ‖²`. `isGappedGroundState_iff_eigenvalues` shows that this is
the usual statement about the spectrum: the eigenspace of `E₀` is spanned by `ψ` and every other
eigenvalue is at least `E₀ + γ`.

A gap is a property of a particular system, an input of the theorems, and not a physical law. This
file contains no postulate.

The **correlation function** of `A` and `B` in the state `ψ` is `⟨A B⟩ - ⟨A⟩ ⟨B⟩`: it vanishes
exactly if the two measurements are uncorrelated in the sense of the product of mean values.

## Not covered
Degenerate ground states (several ground states of the same energy, as in a symmetry-broken or a
topologically ordered phase), infinite lattices and thermal states.

## Main definitions
- `IsGappedGroundState H E₀ γ ψ`
- `mean ψ A`: `⟨ψ, A ψ⟩`
- `correlation ψ A B`: `⟨A B⟩ - ⟨A⟩ ⟨B⟩`

## Main results
- `isGappedGroundState_iff_eigenvalues`: the statement about eigenvalues
- `norm_correlation_le`: `|⟨A B⟩ - ⟨A⟩ ⟨B⟩| ≤ ‖A‖ ‖B‖`

## References
- M. B. Hastings, T. Koma, *Spectral gap and exponential decay of correlations*, Commun. Math. Phys.
  265, 781 (2006)
-/

@[expose] public section

open Matrix Module PhysicsMath.Mathematics
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace PhysicsMath.QuantumMechanics.ManyBody

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

/-- The state vectors of the lattice system: `ℂ^(configurations)`. -/
abbrev StateSpace (Q : Λ → Type*) := EuclideanSpace ℂ (Config Q)

/-- `ψ` is the **unique ground state** of `H`, of energy `E₀`, and the **spectral gap** above it is
at least `γ > 0`. -/
structure IsGappedGroundState (H : selfAdjoint (Op Q)) (E₀ γ : ℝ) (ψ : StateSpace Q) : Prop where
  /-- The gap is positive. -/
  gap_pos : 0 < γ
  /-- The state is normalized. -/
  norm_eq_one : ‖ψ‖ = 1
  /-- The state has the energy `E₀`. -/
  eigen : toEuclideanCLM (𝕜 := ℂ) (H : Op Q) ψ = (E₀ : ℂ) • ψ
  /-- Every state orthogonal to `ψ` has an energy of at least `E₀ + γ`. -/
  gap : ∀ φ : StateSpace Q, ⟪ψ, φ⟫_ℂ = 0 →
    (E₀ + γ) * ‖φ‖ ^ 2 ≤ (⟪φ, toEuclideanCLM (𝕜 := ℂ) (H : Op Q) φ⟫_ℂ).re

/-- `IsGappedGroundState` is `IsGroundStateWithGap` with a positive gap, for state vectors in the
Euclidean space. -/
theorem isGappedGroundState_iff {H : selfAdjoint (Op Q)} {E₀ γ : ℝ} {ψ : StateSpace Q} :
    IsGappedGroundState H E₀ γ ψ ↔ 0 < γ ∧ IsGroundStateWithGap (H : Op Q) E₀ γ ψ.ofLp := by
  have hinner : ∀ a b : StateSpace Q, ⟪a, b⟫_ℂ = star a.ofLp ⬝ᵥ b.ofLp := fun a b => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have happ : ∀ a : StateSpace Q,
      (toEuclideanCLM (𝕜 := ℂ) (H : Op Q) a).ofLp = (H : Op Q) *ᵥ a.ofLp := fun _ => rfl
  have hsq : ∀ a : StateSpace Q, (star a.ofLp ⬝ᵥ a.ofLp).re = ‖a‖ ^ 2 := fun a => by
    rw [← hinner, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner]
  have hone : ‖ψ‖ = 1 ↔ star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
    rw [← hinner, inner_self_eq_norm_sq_to_K]
    refine ⟨fun h => by rw [h]; simp, fun h => ?_⟩
    have h' : ‖ψ‖ ^ 2 = 1 :=
      Complex.ofReal_injective (by rw [Complex.ofReal_pow, Complex.ofReal_one]; exact h)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'
  have heig : toEuclideanCLM (𝕜 := ℂ) (H : Op Q) ψ = (E₀ : ℂ) • ψ
      ↔ (H : Op Q) *ᵥ ψ.ofLp = (E₀ : ℂ) • ψ.ofLp := by
    rw [← (WithLp.ofLp_injective 2).eq_iff]
    rfl
  constructor
  · refine fun h => ⟨h.gap_pos, hone.1 h.norm_eq_one, heig.1 h.eigen, fun v hv => ?_⟩
    have h1 := h.gap (WithLp.toLp 2 v) (by rwa [hinner])
    rwa [← hsq, hinner, happ] at h1
  · refine fun ⟨hγ, h⟩ => ⟨hγ, hone.2 h.normalized, heig.2 h.eigen, fun φ hφ => ?_⟩
    rw [← hsq, hinner, happ]
    exact h.above _ (by rwa [← hinner])

/-- The mean value `⟨ψ, A ψ⟩` of the operator `A` in the state `ψ`. -/
noncomputable def mean (ψ : StateSpace Q) (A : Op Q) : ℂ := ⟪ψ, toEuclideanCLM (𝕜 := ℂ) A ψ⟫_ℂ

/-- **The correlation function** `⟨A B⟩ - ⟨A⟩ ⟨B⟩`: how much the mean value of the product of
`A` and `B` differs from the product of their mean values. -/
noncomputable def correlation (ψ : StateSpace Q) (A B : Op Q) : ℂ :=
  mean ψ (A * B) - mean ψ A * mean ψ B

/-- The fluctuation `A ψ - ⟨A⟩ ψ`: the part of `A ψ` orthogonal to `ψ`. -/
noncomputable def fluct (ψ : StateSpace Q) (A : Op Q) : StateSpace Q :=
  toEuclideanCLM (𝕜 := ℂ) A ψ - mean ψ A • ψ

/-- The adjoint of the action of an operator on the states. -/
theorem inner_toEuclideanCLM_left (M : Op Q) (x y : StateSpace Q) :
    ⟪toEuclideanCLM (𝕜 := ℂ) M x, y⟫_ℂ = ⟪x, toEuclideanCLM (𝕜 := ℂ) (star M) y⟫_ℂ := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- `⟨A†⟩` is the complex conjugate of `⟨A⟩`. -/
theorem mean_star (ψ : StateSpace Q) (A : Op Q) : mean ψ (star A) = starRingEnd ℂ (mean ψ A) := by
  rw [mean, mean, ← inner_toEuclideanCLM_left, inner_conj_symm]

/-- The fluctuation is orthogonal to the state. -/
theorem inner_fluct {ψ : StateSpace Q} (hψ : ‖ψ‖ = 1) (A : Op Q) : ⟪ψ, fluct ψ A⟫_ℂ = 0 := by
  rw [fluct, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp [mean]

/-- The fluctuation of `A` is at most `‖A‖`. -/
theorem norm_fluct_le {ψ : StateSpace Q} (hψ : ‖ψ‖ = 1) (A : Op Q) : ‖fluct ψ A‖ ≤ ‖A‖ := by
  have h1 : ‖toEuclideanCLM (𝕜 := ℂ) A ψ‖ ≤ ‖A‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hψ, mul_one, l2_opNorm_toEuclideanCLM]
  have h2 : ‖fluct ψ A‖ ^ 2 + ‖mean ψ A‖ ^ 2 = ‖toEuclideanCLM (𝕜 := ℂ) A ψ‖ ^ 2 := by
    have h0 : ⟪fluct ψ A, mean ψ A • ψ⟫_ℂ = 0 := by
      rw [inner_smul_right, ← inner_conj_symm (fluct ψ A), inner_fluct hψ, map_zero, mul_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
    rw [norm_smul, hψ, mul_one] at h
    rw [sq, sq, sq, ← h, fluct, sub_add_cancel]
  refine le_trans ?_ h1
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← h2]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The correlation function is the overlap of two fluctuations. -/
theorem correlation_eq_inner_fluct {ψ : StateSpace Q} (hψ : ‖ψ‖ = 1) (A B : Op Q) :
    correlation ψ A B = ⟪fluct ψ (star A), fluct ψ B⟫_ℂ := by
  have h : ⟪fluct ψ (star A), fluct ψ B⟫_ℂ
      = ⟪toEuclideanCLM (𝕜 := ℂ) (star A) ψ, fluct ψ B⟫_ℂ := by
    conv_lhs => rw [fluct]
    rw [inner_sub_left, inner_smul_left, inner_fluct hψ, mul_zero, sub_zero]
  rw [h, inner_toEuclideanCLM_left, star_star, fluct, map_sub, inner_sub_right, map_smul,
    inner_smul_right, correlation, mean, mean, map_mul, mul_apply_eq_comp]
  simp only [mean]
  ring

/-- **A correlation is at most `‖A‖ ‖B‖`**, whatever the state is. -/
theorem norm_correlation_le {ψ : StateSpace Q} (hψ : ‖ψ‖ = 1) (A B : Op Q) :
    ‖correlation ψ A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [correlation_eq_inner_fluct hψ]
  refine (norm_inner_le_norm _ _).trans ?_
  refine mul_le_mul ?_ (norm_fluct_le hψ B) (norm_nonneg _) (norm_nonneg _)
  exact (norm_fluct_le hψ _).trans_eq (norm_star A)

/-- A multiple of the identity is not correlated with anything. -/
theorem correlation_smul_one_left {ψ : StateSpace Q} (hψ : ‖ψ‖ = 1) (c : ℂ) (B : Op Q) :
    correlation ψ (c • 1) B = 0 := by
  have h : ∀ M : Op Q, mean ψ (c • M) = c * mean ψ M := fun M => by
    rw [mean, map_smul, _root_.smul_apply, inner_smul_right, mean]
  have h1 : mean ψ (1 : Op Q) = 1 := by
    rw [mean, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hψ]
    simp
  rw [correlation, smul_mul_assoc, one_mul, h, h, h1, mul_one, sub_self]

/-- The action of a self-adjoint Hamiltonian on the states is a symmetric linear map. -/
theorem isSymmetric_toEuclideanCLM (H : selfAdjoint (Op Q)) :
    (toEuclideanCLM (𝕜 := ℂ) (H : Op Q) : StateSpace Q →ₗ[ℂ] StateSpace Q).IsSymmetric := by
  intro x y
  have h := inner_toEuclideanCLM_left (H : Op Q) x y
  rwa [selfAdjoint.star_val_eq] at h

/-- **A gapped ground state in terms of eigenvalues**: the eigenspace of `E₀` is spanned by `ψ`,
and every other eigenvalue of `H` is at least `E₀ + γ`. -/
theorem isGappedGroundState_iff_eigenvalues (H : selfAdjoint (Op Q)) (E₀ γ : ℝ)
    (ψ : StateSpace Q) :
    IsGappedGroundState H E₀ γ ψ ↔
      0 < γ ∧ ‖ψ‖ = 1 ∧ toEuclideanCLM (𝕜 := ℂ) (H : Op Q) ψ = (E₀ : ℂ) • ψ
      ∧ (∀ φ : StateSpace Q, toEuclideanCLM (𝕜 := ℂ) (H : Op Q) φ = (E₀ : ℂ) • φ →
          ∃ c : ℂ, φ = c • ψ)
      ∧ (∀ (E : ℝ) (φ : StateSpace Q), φ ≠ 0 →
          toEuclideanCLM (𝕜 := ℂ) (H : Op Q) φ = (E : ℂ) • φ → E ≠ E₀ → E₀ + γ ≤ E) := by
  set T : StateSpace Q →L[ℂ] StateSpace Q := toEuclideanCLM (𝕜 := ℂ) (H : Op Q) with hT
  have hsym : (T : StateSpace Q →ₗ[ℂ] StateSpace Q).IsSymmetric := isSymmetric_toEuclideanCLM H
  have hre : ∀ (φ : StateSpace Q) (E : ℝ), T φ = (E : ℂ) • φ →
      (⟪φ, T φ⟫_ℂ).re = E * ‖φ‖ ^ 2 := by
    intro φ E h
    rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    norm_cast
  constructor
  · rintro ⟨hγ, hψ, heig, hgap⟩
    refine ⟨hγ, hψ, heig, fun φ hφ => ?_, fun E φ hφ0 hφ hE => ?_⟩
    · refine ⟨⟪ψ, φ⟫_ℂ, ?_⟩
      set χ := φ - ⟪ψ, φ⟫_ℂ • ψ with hχ
      have h0 : ⟪ψ, χ⟫_ℂ = 0 := by
        rw [hχ, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
        simp
      have h1 : T χ = (E₀ : ℂ) • χ := by
        rw [hχ, map_sub, map_smul, hφ, heig, smul_sub, smul_comm]
      have h2 := hgap χ h0
      rw [hre χ E₀ h1] at h2
      have h3 : ‖χ‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hγ) (sq_nonneg _)
      rwa [sq_eq_zero_iff, norm_eq_zero, hχ, sub_eq_zero] at h3
    · have h0 : ⟪ψ, φ⟫_ℂ = 0 := by
        have h : ⟪T ψ, φ⟫_ℂ = ⟪ψ, T φ⟫_ℂ := hsym ψ φ
        rw [heig, hφ, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
        have h' : ((E : ℂ) - E₀) * ⟪ψ, φ⟫_ℂ = 0 := by rw [sub_mul, h, sub_self]
        exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 (by exact_mod_cast hE))
      have h2 := hgap φ h0
      rw [hre φ E hφ] at h2
      exact le_of_mul_le_mul_right h2 (pow_pos (norm_pos_iff.2 hφ0) 2)
  · rintro ⟨hγ, hψ, heig, huniq, hev⟩
    refine ⟨hγ, hψ, heig, fun φ hφ => ?_⟩
    set b := hsym.eigenvectorBasis (n := finrank ℂ (StateSpace Q)) rfl with hb
    set ev := hsym.eigenvalues (n := finrank ℂ (StateSpace Q)) rfl with hev'
    have hbe : ∀ i, T (b i) = (ev i : ℂ) • b i := fun i => hsym.apply_eigenvectorBasis rfl i
    have hexp : (⟪φ, T φ⟫_ℂ).re = ∑ i, ev i * ‖⟪b i, φ⟫_ℂ‖ ^ 2 := by
      rw [← b.sum_inner_mul_inner φ (T φ), Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : ⟪b i, T φ⟫_ℂ = (ev i : ℂ) * ⟪b i, φ⟫_ℂ := by
        have h : ⟪T (b i), φ⟫_ℂ = ⟪b i, T φ⟫_ℂ := hsym (b i) φ
        rw [← h, hbe, inner_smul_left, Complex.conj_ofReal]
      rw [h, mul_left_comm, ← inner_conj_symm φ, Complex.conj_mul', Complex.re_ofReal_mul]
      norm_cast
    rw [hexp, ← b.sum_sq_norm_inner_right φ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : ev i = E₀
    · obtain ⟨c, hc⟩ := huniq (b i) (by rw [hbe, hi])
      have h : ⟪b i, φ⟫_ℂ = 0 := by rw [hc, inner_smul_left, hφ, mul_zero]
      simp [h]
    · exact mul_le_mul_of_nonneg_right (hev (ev i) (b i) (b.orthonormal.ne_zero i) (hbe i) hi)
        (sq_nonneg _)

end PhysicsMath.QuantumMechanics.ManyBody
