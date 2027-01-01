module

public import PhysicsMath.CondensedMatter.BandGeometry.QuantumMetric
public import PhysicsMath.CondensedMatter.ChernInsulators.HallConductance

/-!
# The optical absorption of filled bands and the quantum metric

For a Bloch Hamiltonian `H(k)` that commutes with the projection `P(k)` on its filled states, the
matrix elements of the velocity `∂_i H` between empty and filled states are fixed by the tangent
direction `X_i = (1 - P) ∂_i P P` of the band:

`(1 - P)(∂_i H) P = X_i H - H X_i`,

so that `⟨b|∂_i H|a⟩ = (ε_a - ε_b) ⟨b|X_i|a⟩`. By the golden rule, light of frequency `ω`
linearly polarized along `i` is absorbed by the transitions from filled states `a` to empty states
`b` with `ħω = ε_b - ε_a`,

`Re σ_ii(ω) = (π e² / (ħ² ω)) ∫ d²k/(2π)² ∑_{a,b} |⟨b|∂_i H|a⟩|² δ(ε_b - ε_a - ħω)`.

The integrals `∫ f(ω) Re σ_ii(ω) dω` are therefore finite sums, and for the two simplest weights

* `∫ Re σ_ii / ω dω = (π e² / ħ) ∫ g_ii d²k/(2π)²`: **the quantum metric** (Souza, Wilkens,
  Martin);
* `∫ Re σ_ii dω = (π e² / ħ²) ∫ W_ii d²k/(2π)²`, with `W_ii = tr X_i† (H X_i - X_i H)`.

## Physical assumptions
Non-interacting electrons in a crystal with the Bloch Hamiltonian `H(k)`, filled bands, zero
temperature. The golden rule for the absorbed power is an input: `absorptionMoment` is defined by
it. The momentum `k` is in units of the inverse lattice constants.

## Main definitions
- `bandMoment P H i k`: `W_ii = tr X_i† (H X_i - X_i H)`
- `absorptionMoment e ħ H U E S i f`: `∫ f(ω) Re σ_ii(ω) dω` by the golden rule

## Main results
- `one_sub_mul_deriv_mul`: the velocity between filled and empty states
- `sum_transition_strength`, `sum_transition_energy`: the two sums over transitions
- `absorptionMoment_inv`, `absorptionMoment_one`

## Not covered
Disorder, interactions, the light field beyond the golden rule, and the Hall (antisymmetric) part
of the absorption.

## References
- I. Souza, T. Wilkens, R. M. Martin, *Polarization and localization in insulators: generating
  function approach*, Phys. Rev. B **62**, 1666 (2000)
- Y. Onishi, L. Fu, *Fundamental bound on topological gap*, Phys. Rev. X **14**, 011052 (2024)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.BandGeometry

open Matrix Complex
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open scoped Real

variable {n : Type*} [Fintype n] [DecidableEq n] {P H : ℝ × ℝ → Matrix n n ℂ}

/-- The first moment `W_ii = tr X_i† (H X_i - X_i H)` of the absorption at the momentum `k`: the
transition strengths weighted by the transition energies. -/
noncomputable def bandMoment (P H : ℝ × ℝ → Matrix n n ℂ) (i : Fin 2) (k : ℝ × ℝ) : ℝ :=
  ((bandTangent P i k)ᴴ * (H k * bandTangent P i k - bandTangent P i k * H k)).trace.re

/-- The diagonal metric is the squared norm `tr X_i† X_i` of the tangent direction. -/
theorem quantumMetric_eq_trace_tangent (hP : IsBand P) (i : Fin 2) (k : ℝ × ℝ) :
    quantumMetric P k i i = ((bandTangent P i k)ᴴ * bandTangent P i k).trace.re := by
  rw [quantumMetric_apply_eq_inner hP, inner_frobeniusVec]

/-- **The velocity between filled and empty states**: `(1 - P)(∂_i H) P = X_i H - H X_i`. -/
theorem one_sub_mul_deriv_mul (hP : IsBand P) {i : Fin 2} {k : ℝ × ℝ}
    (hH : ∀ a b, DifferentiableAt ℝ (fun q => H q a b) k) (hc : ∀ q, H q * P q = P q * H q) :
    (1 - P k) * matrixDeriv (direction i) H k * P k
      = bandTangent P i k * H k - H k * bandTangent P i k := by
  have dP : ∀ a b, DifferentiableAt ℝ (fun q => P q a b) k :=
    fun a b => (hP.smooth k).differentiableAt two_ne_zero a b
  have hcom : matrixDeriv (direction i) H k * P k + H k * bandDeriv P i k
      = bandDeriv P i k * H k + P k * matrixDeriv (direction i) H k := by
    rw [bandDeriv, ← matrixDeriv_mul hH dP, ← matrixDeriv_mul dP hH]
    exact congrArg (fun M => matrixDeriv (direction i) M k) (funext hc)
  have e0 : (1 - P k) * P k = 0 := by rw [sub_mul, one_mul, hP.idem, sub_self]
  have eH : (1 - P k) * H k = H k * (1 - P k) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have h := congrArg (fun M => (1 - P k) * M * P k) hcom
  have h1 : (1 - P k) * (matrixDeriv (direction i) H k * P k) * P k
      = (1 - P k) * matrixDeriv (direction i) H k * P k := by
    simp only [Matrix.mul_assoc, hP.idem]
  have h2 : (1 - P k) * (H k * bandDeriv P i k) * P k = H k * bandTangent P i k := by
    rw [← Matrix.mul_assoc (1 - P k), eH, bandTangent]
    simp only [Matrix.mul_assoc]
  have h3 : (1 - P k) * (bandDeriv P i k * H k) * P k = bandTangent P i k * H k := by
    rw [bandTangent]
    simp only [Matrix.mul_assoc]
    rw [hc]
  have h4 : (1 - P k) * (P k * matrixDeriv (direction i) H k) * P k = 0 := by
    rw [← Matrix.mul_assoc (1 - P k), e0, Matrix.zero_mul, Matrix.zero_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, h1, h2, h3, h4, add_zero] at h
  exact eq_sub_of_add_eq h

/-! ### Sums over the transitions -/

variable {U : Matrix n n ℂ} {E : n → ℝ} {S : Finset n}

/-- In the eigenbasis the velocity between a filled state `a` and an empty state `b` is
`(ε_a - ε_b) ⟨b|X_i|a⟩`, and `X_i` has no other matrix elements. -/
private theorem transition_elements (hP : IsBand P) {i : Fin 2} {k : ℝ × ℝ}
    (hH : ∀ a b, DifferentiableAt ℝ (fun q => H q a b) k) (hc : ∀ q, H q * P q = P q * H q)
    (h : IsEigenbasis (H k) (P k) U E S) :
    (∀ b a, ¬(b ∉ S ∧ a ∈ S) → (Uᴴ * bandTangent P i k * U) b a = 0)
      ∧ ∀ a ∈ S, ∀ b ∉ S, (Uᴴ * matrixDeriv (direction i) H k * U) b a
        = ((E a : ℂ) - E b) * (Uᴴ * bandTangent P i k * U) b a := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 h.unitary
  set χ : n → ℂ := fun a => if a ∈ S then 1 else 0 with hχ
  set D : Matrix n n ℂ := diagonal fun a => (E a : ℂ) with hD
  have hQ : Uᴴ * P k * U = diagonal χ := by
    rw [h.proj, ← hχ]
    simp only [Matrix.mul_assoc, h.unitary, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h.unitary, Matrix.one_mul]
  have hDH : Uᴴ * H k * U = D := by
    rw [Matrix.mul_assoc, h.eigen, ← Matrix.mul_assoc, h.unitary, Matrix.one_mul]
  have hmul : ∀ A B : Matrix n n ℂ, Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
  have h1Q : Uᴴ * (1 - P k) * U = 1 - diagonal χ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h.unitary, hQ]
  have h1 : (1 : Matrix n n ℂ) - diagonal χ = diagonal fun b => 1 - χ b := by
    rw [← diagonal_one, diagonal_sub]
  have hX : Uᴴ * bandTangent P i k * U
      = (1 - diagonal χ) * (Uᴴ * bandDeriv P i k * U) * diagonal χ := by
    rw [bandTangent, hmul, hmul, h1Q, hQ]
  refine ⟨fun b a hab => ?_, fun a ha b hb => ?_⟩
  · rw [hX, h1, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases not_and_or.1 hab with hb | ha
    · simp [hχ, not_not.1 hb]
    · simp [hχ, ha]
  · have hM := congrArg (fun M => (Uᴴ * M * U) b a) (one_sub_mul_deriv_mul hP (i := i) hH hc)
    have hR : Uᴴ * (bandTangent P i k * H k - H k * bandTangent P i k) * U
        = (Uᴴ * bandTangent P i k * U) * D - D * (Uᴴ * bandTangent P i k * U) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hmul, hmul, hDH]
    simp only [hR] at hM
    rw [hmul, hmul, h1Q, hQ, h1] at hM
    simp only [Matrix.sub_apply, hD, Matrix.mul_diagonal, Matrix.diagonal_mul] at hM
    have χa : χ a = 1 := by simp [hχ, ha]
    have χb : χ b = 0 := by simp [hχ, hb]
    rw [χa, χb, sub_zero, one_mul, mul_one] at hM
    rw [hM]
    ring

/-- The sum over filled `a` and empty `b` of `F a b |⟨b|X|a⟩|²`, for a matrix `Y` that has no
other elements, is the sum over all pairs. -/
private theorem sum_filled_empty {Y : Matrix n n ℂ} (hY : ∀ b a, ¬(b ∉ S ∧ a ∈ S) → Y b a = 0)
    (F : n → n → ℝ) :
    ∑ a ∈ S, ∑ b ∈ Sᶜ, F a b * normSq (Y b a) = ∑ a, ∑ b, F a b * normSq (Y b a) := by
  rw [← Finset.sum_subset (Finset.subset_univ S) fun a _ ha => Finset.sum_eq_zero fun b _ => by
    rw [hY b a (fun h => ha h.2), map_zero, mul_zero]]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
  rw [Finset.mem_compl, not_not] at hb
  rw [hY b a (fun h => h.1 hb), map_zero, mul_zero]

omit [DecidableEq n] in
private theorem re_trace_conjTranspose_mul (Y Z : Matrix n n ℂ) :
    (Yᴴ * Z).trace.re = ∑ a, ∑ b, (star (Y b a) * Z b a).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    re_sum]

private theorem trace_conj_unitary (h : U * Uᴴ = 1) (A B : Matrix n n ℂ) :
    ((Uᴴ * A * U)ᴴ * (Uᴴ * B * U)).trace = (Aᴴ * B).trace := by
  have e : (Uᴴ * A * U)ᴴ * (Uᴴ * B * U) = Uᴴ * (Aᴴ * B) * U := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, h, Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- **The zeroth moment is the metric**:
`∑_{a filled, b empty} |⟨b|∂_i H|a⟩|² / (ε_b - ε_a)² = g_ii`. -/
theorem sum_transition_strength (hP : IsBand P) {i : Fin 2} {k : ℝ × ℝ}
    (hH : ∀ a b, DifferentiableAt ℝ (fun q => H q a b) k) (hc : ∀ q, H q * P q = P q * H q)
    (h : IsEigenbasis (H k) (P k) U E S) :
    ∑ a ∈ S, ∑ b ∈ Sᶜ,
        normSq ((Uᴴ * matrixDeriv (direction i) H k * U) b a) / (E b - E a) ^ 2
      = quantumMetric P k i i := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 h.unitary
  obtain ⟨h0, h1⟩ := transition_elements hP (i := i) hH hc h
  set Y := Uᴴ * bandTangent P i k * U with hY
  have e : ∀ a ∈ S, ∀ b ∈ Sᶜ,
      normSq ((Uᴴ * matrixDeriv (direction i) H k * U) b a) / (E b - E a) ^ 2
        = 1 * normSq (Y b a) := by
    intro a ha b hb
    rw [Finset.mem_compl] at hb
    have d : E b - E a ≠ 0 := sub_ne_zero.2 (h.gap a ha b hb).symm
    rw [h1 a ha b hb, map_mul, ← ofReal_sub, normSq_ofReal, one_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (e a ha),
    sum_filled_empty h0 fun _ _ => 1, quantumMetric_eq_trace_tangent hP,
    ← trace_conj_unitary hU', ← hY, re_trace_conjTranspose_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [one_mul, star_def, ← normSq_eq_conj_mul_self, ofReal_re]

/-- **The first moment**:
`∑_{a filled, b empty} |⟨b|∂_i H|a⟩|² / (ε_b - ε_a) = W_ii`. -/
theorem sum_transition_energy (hP : IsBand P) {i : Fin 2} {k : ℝ × ℝ}
    (hH : ∀ a b, DifferentiableAt ℝ (fun q => H q a b) k) (hc : ∀ q, H q * P q = P q * H q)
    (h : IsEigenbasis (H k) (P k) U E S) :
    ∑ a ∈ S, ∑ b ∈ Sᶜ,
        normSq ((Uᴴ * matrixDeriv (direction i) H k * U) b a) / (E b - E a)
      = bandMoment P H i k := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 h.unitary
  obtain ⟨h0, h1⟩ := transition_elements hP (i := i) hH hc h
  set Y := Uᴴ * bandTangent P i k * U with hY
  have e : ∀ a ∈ S, ∀ b ∈ Sᶜ,
      normSq ((Uᴴ * matrixDeriv (direction i) H k * U) b a) / (E b - E a)
        = (E b - E a) * normSq (Y b a) := by
    intro a ha b hb
    rw [Finset.mem_compl] at hb
    have d : E b - E a ≠ 0 := sub_ne_zero.2 (h.gap a ha b hb).symm
    rw [h1 a ha b hb, map_mul, ← ofReal_sub, normSq_ofReal]
    field_simp
    ring
  have hDH : Uᴴ * H k * U = diagonal fun a => (E a : ℂ) := by
    rw [Matrix.mul_assoc, h.eigen, ← Matrix.mul_assoc, h.unitary, Matrix.one_mul]
  have hmul : ∀ A B : Matrix n n ℂ, Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
  have hcomm : Uᴴ * (H k * bandTangent P i k - bandTangent P i k * H k) * U
      = (diagonal fun a => (E a : ℂ)) * Y - Y * diagonal fun a => (E a : ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hmul, hmul, hDH, ← hY]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (e a ha),
    sum_filled_empty h0 fun a b => E b - E a, bandMoment, ← trace_conj_unitary hU', ← hY, hcomm,
    re_trace_conjTranspose_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e' : star (Y b a) * (((diagonal fun a => (E a : ℂ)) * Y
        - Y * diagonal fun a => (E a : ℂ)) b a)
      = ((E b - E a : ℝ) : ℂ) * (star (Y b a) * Y b a) := by
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    push_cast
    ring
  rw [e', star_def, ← normSq_eq_conj_mul_self, ← ofReal_mul, ofReal_re]

/-! ### The absorption spectrum -/

/-- The integral `∫ f(ω) Re σ_ii(ω) dω` of the absorptive part of the optical conductivity, **by
the golden rule**: `(π e²/ħ²) ∫ d²k/(2π)² ∑_{a,b} |⟨b|∂_i H|a⟩|² / (ε_b - ε_a) · f(ω_ba)` with
`ħ ω_ba = ε_b - ε_a`. -/
noncomputable def absorptionMoment (e ħ : ℝ) (H : ℝ × ℝ → Matrix n n ℂ)
    (U : ℝ × ℝ → Matrix n n ℂ) (E : ℝ × ℝ → n → ℝ) (S : ℝ × ℝ → Finset n) (i : Fin 2)
    (f : ℝ → ℝ) : ℝ :=
  π * e ^ 2 / ħ ^ 2 * ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
    (∑ a ∈ S (x, y), ∑ b ∈ (S (x, y))ᶜ,
      normSq (((U (x, y))ᴴ * matrixDeriv (direction i) H (x, y) * U (x, y)) b a)
        / (E (x, y) b - E (x, y) a) * f ((E (x, y) b - E (x, y) a) / ħ)) / (2 * π) ^ 2

variable {Uf : ℝ × ℝ → Matrix n n ℂ} {Ef : ℝ × ℝ → n → ℝ} {Sf : ℝ × ℝ → Finset n}

/-- **`∫ Re σ_ii dω = (π e²/ħ²) ∫ W_ii d²k/(2π)²`.** -/
theorem absorptionMoment_one (hP : IsBand P) (hH : ∀ k a b, DifferentiableAt ℝ (fun q => H q a b) k)
    (hc : ∀ q, H q * P q = P q * H q) (h : ∀ k, IsEigenbasis (H k) (P k) (Uf k) (Ef k) (Sf k))
    (e ħ : ℝ) (i : Fin 2) :
    absorptionMoment e ħ H Uf Ef Sf i (fun _ => 1)
      = π * e ^ 2 / ħ ^ 2 * ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        bandMoment P H i (x, y) / (2 * π) ^ 2 := by
  simp only [absorptionMoment, mul_one, sum_transition_energy hP (hH _) hc (h _)]

/-- **`∫ Re σ_ii / ω dω = (π e²/ħ) ∫ g_ii d²k/(2π)²`**: the quantum metric integrated over the
zone is measured by the optical absorption. -/
theorem absorptionMoment_inv (hP : IsBand P) (hH : ∀ k a b, DifferentiableAt ℝ (fun q => H q a b) k)
    (hc : ∀ q, H q * P q = P q * H q) (h : ∀ k, IsEigenbasis (H k) (P k) (Uf k) (Ef k) (Sf k))
    (e : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (i : Fin 2) :
    absorptionMoment e ħ H Uf Ef Sf i (fun ω => ω⁻¹)
      = π * e ^ 2 / ħ * ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        quantumMetric P (x, y) i i / (2 * π) ^ 2 := by
  have key : ∀ k, ∑ a ∈ Sf k, ∑ b ∈ (Sf k)ᶜ,
      normSq (((Uf k)ᴴ * matrixDeriv (direction i) H k * Uf k) b a) / (Ef k b - Ef k a)
        * ((Ef k b - Ef k a) / ħ)⁻¹ = ħ * quantumMetric P k i i := by
    intro k
    rw [← sum_transition_strength hP (hH k) hc (h k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inv_div, div_mul_div_comm, ← sq, mul_comm (normSq _), mul_div_assoc]
  simp only [absorptionMoment, key, mul_div_assoc, intervalIntegral.integral_const_mul]
  field_simp

end PhysicsMath.CondensedMatter.BandGeometry
