module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import PhysicsMath.Mathematics.SpinorCalculus
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# Dirac's argument and the gamma matrices

Dirac looked for a Hamiltonian that is linear in the momentum, `H = α·p + β m`, and whose square is
`(|p|² + m²) 1`, so that the energies are those of a relativistic particle. This file shows what
that requires of the matrices `α₁, α₂, α₃, β` and rewrites the requirement with the gamma matrices
`γ⁰ = β`, `γⁱ = β αᵢ`. Pure algebra; nothing is assumed about nature.

## Conventions
The signature is `(+, -, -, -)`, `ħ = c = 1`. The matrices have an arbitrary finite index type
`m`, so the dimension `N = Fintype.card m` is not fixed. `slash γ p = γ^μ p_μ`, where `p` is given
by its contravariant components.

## Main definitions
- `IsDiracFamily α β`: the four matrices square to `1` and anticommute pairwise
- `IsClifford γ`: `γ^μ γ^ν + γ^ν γ^μ = 2 η^μν`
- `IsGammaFamily γ`: in addition `(γ^μ)† = η^μμ γ^μ`, that is, `α` and `β` are Hermitian
- `gammaOf`: `γ⁰ = β`, `γⁱ = β αᵢ`
- `slash γ p`: `p̸ = γ^μ p_μ`

## Main results
- `forall_sq_dirac_iff`: for `m ≠ 0`, `(α·p + β m)² = (|p|² + m²) 1` for all `p` holds exactly if
  `α`, `β` form a Dirac family
- `isDiracFamily_iff_isClifford`: the same in terms of the gamma matrices
- `IsDiracFamily.trace_alpha`, `trace_beta`, `eigenvalue_of_mul_self`: traces vanish, eigenvalues
  are `±1`
- `IsClifford.slash_mul_slash_add`: `p̸ q̸ + q̸ p̸ = 2 (p · q)`

Traces of products of gamma matrices are in
`ParticlePhysics/DecaysAndCollisions/Traces.lean`.

## What is not covered
Pauli's fundamental theorem (that all irreducible representations of the relations are
equivalent). That the dimension is a multiple of four is shown in `Gamma5.lean`.

## References
- P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. A 117, 610 (1928)
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 1
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.2, §3.4
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The conditions of Dirac's argument: `αᵢ` and `β` square to one and anticommute pairwise. -/
structure IsDiracFamily (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) : Prop where
  /-- `αᵢ² = 1`. -/
  alpha_mul_self : ∀ i, α i * α i = 1
  /-- `β² = 1`. -/
  beta_mul_self : β * β = 1
  /-- Different `αᵢ` anticommute. -/
  alpha_anticomm : ∀ i j, i ≠ j → α i * α j + α j * α i = 0
  /-- Every `αᵢ` anticommutes with `β`. -/
  alpha_beta_anticomm : ∀ i, α i * β + β * α i = 0

/-- **Dirac's Hamiltonian** `H = α·p + β M` at the momentum `p`. -/
def diracMatrix (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M : ℝ) (p : Fin 3 → ℝ) :
    Matrix m m ℂ :=
  (∑ i, (p i : ℂ) • α i) + (M : ℂ) • β

variable {α : Fin 3 → Matrix m m ℂ} {β : Matrix m m ℂ}

/-- A Dirac family gives `H² = (|p|² + M²) 1`, for every mass `M`. -/
theorem IsDiracFamily.sq_diracMatrix (h : IsDiracFamily α β) (M : ℝ) (p : Fin 3 → ℝ) :
    diracMatrix α β M p * diracMatrix α β M p = ((∑ i, p i ^ 2 + M ^ 2 : ℝ) : ℂ) • 1 := by
  have h10 : α 1 * α 0 = -(α 0 * α 1) :=
    eq_neg_of_add_eq_zero_left (h.alpha_anticomm 1 0 (by decide))
  have h20 : α 2 * α 0 = -(α 0 * α 2) :=
    eq_neg_of_add_eq_zero_left (h.alpha_anticomm 2 0 (by decide))
  have h21 : α 2 * α 1 = -(α 1 * α 2) :=
    eq_neg_of_add_eq_zero_left (h.alpha_anticomm 2 1 (by decide))
  have hb : ∀ i, β * α i = -(α i * β) := fun i =>
    eq_neg_of_add_eq_zero_right (h.alpha_beta_anticomm i)
  simp only [diracMatrix, Fin.sum_univ_three, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    h.alpha_mul_self, h.beta_mul_self, h10, h20, h21, hb]
  push_cast
  module

/-- **Dirac's argument**: for a mass `M ≠ 0`, the square of `α·p + β M` is `(|p|² + M²) 1` for all
momenta `p` exactly if `α₁, α₂, α₃, β` square to one and anticommute pairwise. -/
theorem forall_sq_dirac_iff {M : ℝ} (hM : M ≠ 0) :
    (∀ p : Fin 3 → ℝ, diracMatrix α β M p * diracMatrix α β M p
        = ((∑ i, p i ^ 2 + M ^ 2 : ℝ) : ℂ) • 1) ↔ IsDiracFamily α β := by
  refine ⟨fun h => ?_, fun h p => h.sq_diracMatrix M p⟩
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM
  have hbeta : β * β = 1 := by
    have h0 := h 0
    simp [diracMatrix, smul_smul, pow_two] at h0
    rw [← ofReal_mul, Complex.coe_smul] at h0
    exact smul_right_injective _ (mul_ne_zero hM hM) h0
  have hH : ∀ (i : Fin 3) (s : ℝ),
      diracMatrix α β M (Pi.single i s) = (s : ℂ) • α i + (M : ℂ) • β := by
    intro i s
    rw [diracMatrix, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      (by simp), Pi.single_eq_same]
  have hsum : ∀ (i : Fin 3) (s : ℝ), ∑ j, (Pi.single i s : Fin 3 → ℝ) j ^ 2 = s ^ 2 := by
    intro i s
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
      Pi.single_eq_same]
  have haxis : ∀ (i : Fin 3) (s : ℝ), s * s = 1 →
      (α i * α i - 1) + ((s : ℂ) * M) • (α i * β + β * α i) = 0 := by
    intro i s hs
    have h0 := h (Pi.single i s)
    have hs' : (s : ℂ) * s = 1 := by rw [← ofReal_mul, hs, ofReal_one]
    rw [hH, hsum, pow_two s, hs] at h0
    have hz : ((s : ℂ) * s) • (α i * α i) = α i * α i := by rw [hs', one_smul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hbeta] at h0
    push_cast at h0
    linear_combination (norm := module) h0 - hz
  have halpha : ∀ i, α i * α i = 1 ∧ α i * β + β * α i = 0 := by
    intro i
    have hp := haxis i 1 (one_mul 1)
    have hn := haxis i (-1) (by rw [neg_mul_neg, one_mul])
    push_cast at hp hn
    have h1 : (2 : ℂ) • (α i * α i - 1) = 0 := by
      linear_combination (norm := module) hp + hn
    have h2 : (2 * M : ℂ) • (α i * β + β * α i) = 0 := by
      linear_combination (norm := module) hp - hn
    exact ⟨sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left two_ne_zero),
      (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hM')⟩
  refine ⟨fun i => (halpha i).1, hbeta, fun i j hij => ?_, fun i => (halpha i).2⟩
  have h0 := h (Pi.single i 1 + Pi.single j 1)
  have hH2 : diracMatrix α β M (Pi.single i 1 + Pi.single j 1)
      = α i + α j + (M : ℂ) • β := by
    have hsplit : ∀ k, (((Pi.single i 1 + Pi.single j 1 : Fin 3 → ℝ) k : ℝ) : ℂ) • α k
        = (((Pi.single i 1 : Fin 3 → ℝ) k : ℝ) : ℂ) • α k
          + (((Pi.single j 1 : Fin 3 → ℝ) k : ℝ) : ℂ) • α k := by
      intro k
      rw [Pi.add_apply, ofReal_add, add_smul]
    have hone : ∀ i : Fin 3,
        (∑ k, (((Pi.single i 1 : Fin 3 → ℝ) k : ℝ) : ℂ) • α k) = α i := by
      intro i
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp),
        Pi.single_eq_same, ofReal_one, one_smul]
    rw [diracMatrix, Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, hone,
      hone]
  have hsq : ∑ k, (Pi.single i 1 + Pi.single j 1 : Fin 3 → ℝ) k ^ 2 = 2 := by
    have hk : ∀ k, (Pi.single i 1 + Pi.single j 1 : Fin 3 → ℝ) k ^ 2
        = (Pi.single i 1 : Fin 3 → ℝ) k + (Pi.single j 1 : Fin 3 → ℝ) k := by
      intro k
      rcases eq_or_ne k i with rfl | hki
      · simp [Pi.single_eq_of_ne hij]
      · rcases eq_or_ne k j with rfl | hkj
        · simp [Pi.single_eq_of_ne hki]
        · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.sum_pi_single']
    simp [one_add_one_eq_two]
  rw [hH2, hsq] at h0
  have hexp : (α i + α j + (M : ℂ) • β) * (α i + α j + (M : ℂ) • β)
      = α i * α i + α j * α j + (α i * α j + α j * α i)
        + (M : ℂ) • (α i * β + β * α i) + (M : ℂ) • (α j * β + β * α j)
        + ((M : ℂ) * M) • (β * β) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [hexp, (halpha i).1, (halpha j).1, (halpha i).2, (halpha j).2, hbeta] at h0
  push_cast at h0
  linear_combination (norm := module) h0

/-- A matrix with square one has only the eigenvalues `1` and `-1`. -/
theorem eigenvalue_of_mul_self {M : Matrix m m ℂ} (hM : M * M = 1) {v : m → ℂ} (hv : v ≠ 0)
    {c : ℂ} (h : M *ᵥ v = c • v) : c = 1 ∨ c = -1 := by
  have h2 : (c * c) • v = (1 : ℂ) • v := by
    rw [one_smul, mul_smul, ← h, ← mulVec_smul, ← h, mulVec_mulVec, hM, one_mulVec]
  exact mul_self_eq_one_iff.1 (smul_left_injective ℂ hv h2)

/-- Every `αᵢ` of a Dirac family is traceless. -/
theorem IsDiracFamily.trace_alpha (h : IsDiracFamily α β) (i : Fin 3) : (α i).trace = 0 :=
  trace_eq_zero_of_anticomm (U := β) (c := 1) one_ne_zero (by rw [one_smul, h.beta_mul_self])
    (eq_neg_of_add_eq_zero_right (h.alpha_beta_anticomm i))

/-- The matrix `β` of a Dirac family is traceless. -/
theorem IsDiracFamily.trace_beta (h : IsDiracFamily α β) : β.trace = 0 :=
  trace_eq_zero_of_anticomm (U := α 0) (c := 1) one_ne_zero
    (by rw [one_smul, h.alpha_mul_self]) (eq_neg_of_add_eq_zero_left (h.alpha_beta_anticomm 0))

/-! ### Gamma matrices -/

/-- The relations of the gamma matrices: `γ^μ γ^ν + γ^ν γ^μ = 2 η^μν`. -/
structure IsClifford (γ : Fin 4 → Matrix m m ℂ) : Prop where
  /-- `γ^μ γ^ν + γ^ν γ^μ = 2 η^μν 1`. -/
  anticomm : ∀ μ ν, γ μ * γ ν + γ ν * γ μ
    = ((2 * if μ = ν then metricSign μ else 0 : ℝ) : ℂ) • 1

/-- Gamma matrices whose `γ⁰` is Hermitian and whose `γⁱ` are anti-Hermitian, so that `β = γ⁰` and
`αᵢ = γ⁰ γⁱ` are Hermitian. -/
structure IsGammaFamily (γ : Fin 4 → Matrix m m ℂ) : Prop extends IsClifford γ where
  /-- `(γ^μ)† = η^μμ γ^μ`. -/
  conjTranspose_eq : ∀ μ, (γ μ)ᴴ = (metricSign μ : ℂ) • γ μ

/-- The gamma matrices `γ⁰ = β`, `γⁱ = β αᵢ`. -/
def gammaOf (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) : Fin 4 → Matrix m m ℂ :=
  Fin.cons β fun i => β * α i

namespace IsClifford

variable {γ : Fin 4 → Matrix m m ℂ}

/-- `(γ^μ)² = η^μμ`. -/
theorem mul_self (h : IsClifford γ) (μ : Fin 4) : γ μ * γ μ = (metricSign μ : ℂ) • 1 := by
  have h2 := h.anticomm μ μ
  rw [ite_eq_left rfl, ofReal_mul, ofReal_ofNat, mul_smul, ← two_smul ℂ (γ μ * γ μ),
    ← sub_eq_zero, ← smul_sub, smul_eq_zero] at h2
  exact sub_eq_zero.1 (h2.resolve_left two_ne_zero)

/-- Different gamma matrices anticommute. -/
theorem mul_eq_neg (h : IsClifford γ) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    γ μ * γ ν = -(γ ν * γ μ) := by
  have h2 := h.anticomm μ ν
  rw [ite_eq_right hμν, mul_zero, ofReal_zero, zero_smul] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- `γ⁰ γ⁰ = 1`. -/
theorem gamma_zero_mul_self (h : IsClifford γ) : γ 0 * γ 0 = 1 := by
  rw [h.mul_self]
  simp [metricSign]

/-- The gamma matrices are traceless. -/
theorem trace_eq_zero (h : IsClifford γ) (μ : Fin 4) : (γ μ).trace = 0 := by
  obtain ⟨ν, hν⟩ := exists_ne μ
  refine trace_eq_zero_of_anticomm (U := γ ν) (c := metricSign ν) ?_ (h.mul_self ν)
    (h.mul_eq_neg hν)
  fin_cases ν <;> simp [metricSign]

end IsClifford

/-- **The conditions of Dirac are the Clifford relations**: with `γ⁰ = β` and `γⁱ = β αᵢ`, the
matrices `α`, `β` form a Dirac family exactly if `γ^μ γ^ν + γ^ν γ^μ = 2 η^μν`. -/
theorem isDiracFamily_iff_isClifford : IsDiracFamily α β ↔ IsClifford (gammaOf α β) := by
  have key : β * β = 1 → ∀ X : Matrix m m ℂ, β * (β * X) = X := fun hb X => by
    rw [← Matrix.mul_assoc, hb, Matrix.one_mul]
  constructor
  · intro h
    have hb := h.beta_mul_self
    have hab : ∀ i, α i * β = -(β * α i) := fun i =>
      eq_neg_of_add_eq_zero_left (h.alpha_beta_anticomm i)
    have hsp : ∀ i j, β * α i * (β * α j) = -(α i * α j) := by
      intro i j
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (α i), hab, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc, key hb]
    have h0 : ∀ i, β * (β * α i) + β * α i * β = 0 := by
      intro i
      rw [key hb, Matrix.mul_assoc, hab, Matrix.mul_neg, key hb, add_neg_cancel]
    refine ⟨fun μ ν => ?_⟩
    cases μ using Fin.cases with
    | zero =>
      cases ν using Fin.cases with
      | zero => simp [gammaOf, hb, metricSign, two_smul]
      | succ j =>
        simp [gammaOf, h0, (Fin.succ_ne_zero j).symm]
    | succ i =>
      cases ν using Fin.cases with
      | zero =>
        rw [add_comm]
        simp [gammaOf, h0, Fin.succ_ne_zero i]
      | succ j =>
        simp only [gammaOf, Fin.cons_succ, hsp, Fin.succ_inj]
        rcases eq_or_ne i j with rfl | hij
        · have hm : metricSign i.succ = -1 := by fin_cases i <;> simp [metricSign]
          rw [ite_eq_left rfl, hm, h.alpha_mul_self]
          push_cast
          module
        · rw [ite_eq_right hij, ← neg_add, h.alpha_anticomm i j hij]
          simp
  · intro h
    have hb : β * β = 1 := h.gamma_zero_mul_self
    have hb0 : ∀ i : Fin 3, β * (β * α i) = -(β * α i * β) := fun i => by
      have := h.mul_eq_neg (Fin.succ_ne_zero i).symm
      simpa [gammaOf] using this
    have hab : ∀ i, α i * β = -(β * α i) := by
      intro i
      have h1 := congrArg (β * ·) (hb0 i)
      simp only [key hb, Matrix.mul_neg, Matrix.mul_assoc] at h1
      rw [h1, neg_neg]
    have hsp : ∀ i j, β * α i * (β * α j) = -(α i * α j) := by
      intro i j
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (α i), hab, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc, key hb]
    refine ⟨fun i => ?_, hb, fun i j hij => ?_, fun i => by rw [hab, neg_add_cancel]⟩
    · have h1 := h.mul_self i.succ
      have hm : metricSign i.succ = -1 := by fin_cases i <;> simp [metricSign]
      simp only [gammaOf, Fin.cons_succ, hsp, hm] at h1
      push_cast at h1
      rw [neg_smul, one_smul, neg_inj] at h1
      exact h1
    · have h1 := h.mul_eq_neg (show i.succ ≠ j.succ from fun e => hij (Fin.succ_inj.1 e))
      simp only [gammaOf, Fin.cons_succ, hsp, neg_neg] at h1
      rw [add_comm, ← h1, neg_add_cancel]

namespace IsGammaFamily

variable {γ : Fin 4 → Matrix m m ℂ}

/-- `γ⁰` is Hermitian. -/
theorem conjTranspose_gamma_zero (h : IsGammaFamily γ) : (γ 0)ᴴ = γ 0 := by
  rw [h.conjTranspose_eq]
  simp [metricSign]

/-- `γ⁰ γ^μ` is Hermitian: it is `1` or `αᵢ`. -/
theorem conjTranspose_zero_mul (h : IsGammaFamily γ) (μ : Fin 4) :
    (γ 0 * γ μ)ᴴ = γ 0 * γ μ := by
  rw [conjTranspose_mul, h.conjTranspose_eq, h.conjTranspose_gamma_zero, Matrix.smul_mul]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [metricSign]
  · have hm : metricSign μ = -1 := by
      fin_cases μ <;> simp [metricSign] at hμ ⊢
    rw [hm, h.mul_eq_neg hμ, ofReal_neg, ofReal_one, neg_smul_neg, one_smul]

end IsGammaFamily

/-- Hermitian Dirac matrices give a family of gamma matrices. -/
theorem IsDiracFamily.isGammaFamily (h : IsDiracFamily α β) (hα : ∀ i, (α i).IsHermitian)
    (hβ : β.IsHermitian) : IsGammaFamily (gammaOf α β) := by
  refine ⟨isDiracFamily_iff_isClifford.1 h, fun μ => ?_⟩
  cases μ using Fin.cases with
  | zero => simp [gammaOf, metricSign, hβ.eq]
  | succ i =>
    have hm : metricSign i.succ = -1 := by fin_cases i <;> simp [metricSign]
    rw [gammaOf, Fin.cons_succ, conjTranspose_mul, (hα i).eq, hβ.eq, hm,
      eq_neg_of_add_eq_zero_left (h.alpha_beta_anticomm i)]
    simp

/-! ### The contraction `p̸ = γ^μ p_μ` -/

/-- `p̸ = γ^μ p_μ = ∑ η_μμ p^μ γ^μ` for a four-vector with contravariant components `p^μ`. -/
def slash (γ : Fin 4 → Matrix m m ℂ) (p : FourVector) : Matrix m m ℂ :=
  ∑ μ, ((metricSign μ * p μ : ℝ) : ℂ) • γ μ

/-- **`p̸ q̸ + q̸ p̸ = 2 (p · q)`.** -/
theorem IsClifford.slash_mul_slash_add {γ : Fin 4 → Matrix m m ℂ} (h : IsClifford γ)
    (p q : FourVector) :
    slash γ p * slash γ q + slash γ q * slash γ p = ((2 * minkowski p q : ℝ) : ℂ) • 1 := by
  have hA : slash γ p * slash γ q + slash γ q * slash γ p
      = ∑ μ, ∑ ν, (((metricSign μ * p μ : ℝ) : ℂ) * ((metricSign ν * q ν : ℝ) : ℂ))
          • (γ μ * γ ν + γ ν * γ μ) := by
    have h1 : slash γ q * slash γ p
        = ∑ μ, ∑ ν, (((metricSign μ * p μ : ℝ) : ℂ) * ((metricSign ν * q ν : ℝ) : ℂ))
          • (γ ν * γ μ) := by
      rw [slash, slash, Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [smul_mul_smul_comm, mul_comm]
    rw [h1, slash, slash, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_mul_smul_comm, smul_add]
  have hB : ∀ μ, ∑ ν, (((metricSign μ * p μ : ℝ) : ℂ) * ((metricSign ν * q ν : ℝ) : ℂ))
      • (γ μ * γ ν + γ ν * γ μ) = ((2 * (metricSign μ * p μ * q μ) : ℝ) : ℂ) • 1 := by
    intro μ
    rw [Finset.sum_eq_single μ (fun ν _ hν => by
      rw [h.anticomm, ite_eq_right (Ne.symm hν), mul_zero, ofReal_zero, zero_smul, smul_zero])
      (by simp),
      h.anticomm, ite_eq_left rfl, smul_smul]
    congr 1
    have hm : metricSign μ * metricSign μ = 1 := by fin_cases μ <;> simp [metricSign]
    have hm' : (metricSign μ : ℂ) * metricSign μ = 1 := by rw [← ofReal_mul, hm, ofReal_one]
    push_cast
    linear_combination (2 * metricSign μ * p μ * q μ : ℂ) * hm'
  rw [hA, Finset.sum_congr rfl fun μ _ => hB μ, ← Finset.sum_smul, minkowski_eq_sum,
    Finset.mul_sum]
  simp only [ofReal_sum, Finset.sum_smul]

/-- **`p̸ p̸ = p · p`.** -/
theorem IsClifford.slash_mul_self {γ : Fin 4 → Matrix m m ℂ} (h : IsClifford γ)
    (p : FourVector) : slash γ p * slash γ p = (minkowski p p : ℂ) • 1 := by
  have h2 := h.slash_mul_slash_add p p
  rw [← two_smul ℂ (slash γ p * slash γ p), ofReal_mul, ofReal_ofNat, mul_smul,
    ← sub_eq_zero, ← smul_sub, smul_eq_zero] at h2
  exact sub_eq_zero.1 (h2.resolve_left two_ne_zero)

end PhysicsMath.ParticlePhysics.DiracEquation
