module

public import Mathlib.Algebra.Star.StarProjection
public import PhysicsMath.Mathematics.GramEnergy

/-!
# Two attracting electrons in a flat band

Electrons hop in a crystal with finitely many momenta, and one band of each spin is flat, at energy
zero, and separated from all others. Only its states are kept. A spin-up electron at the momentum
`s + q` is in the range of a projection `A s` on the orbitals, a spin-down electron at `-s` in the
range of `conj (B s)`; for a time-reversal invariant band `A s = P(s + q)` and `B s = P(s)`
(`PairDispersion.lean`). The pair has the amplitudes `ψ (s, α, β)` and the total momentum `q`.
Since both bands have the energy zero, its Hamiltonian is the attraction `-U` at each site,
projected onto the two bands.

With `F (α; s, β, γ) = A s α β · conj (B s α γ) / √N` the Hamiltonian is `-U F†F`, and the
nonzero eigenvalues are those of `-U FF† = -U h`, a matrix on the orbitals alone:

`h α β = (1/N) ∑ₛ A s α β · conj (B s α β)`.

## Physical assumptions
Two electrons of opposite spin; the bands are flat and separated from the others by gaps large
against `U`, so that they are projected out; the attraction acts only between electrons in the
same orbital of the same cell, with the same strength for all orbitals.

## Main definitions
- `bandProjector A B`, `attraction U`, `pairHamiltonian U A B = Π V Π`
- `pairMatrix A B`: the matrix `h`

## Main results
- `pairHamiltonian_eq`: `Π V Π = -U F†F`
- `pairMatrix_isHermitian`, `pairMatrix_posSemidef`
- `exists_pairHamiltonian_eigenvector_iff`: **the nonzero pair energies are those of `-U h`**
- `isLeastEnergy_pairHamiltonian`: the lowest energy of the pair is the one of `-U h`

## Not covered
More than two electrons (`ManyBody.lean`), a finite width of the bands, interactions between
different sites.

## References
- P. Törmä, L. Liang, S. Peotta, *Quantum metric and effective mass of a two-body bound state in a
  flat band*, Phys. Rev. B **98**, 220511 (2018)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FlatBandPairs

open Matrix Finset
open PhysicsMath.Mathematics
open scoped ComplexConjugate ComplexOrder

variable {ι α : Type*} [Fintype ι] [Fintype α] {A B : ι → Matrix α α ℂ} {U : ℝ}

/-- The matrix `h α β = (1/N) ∑ₛ A s α β · conj (B s α β)` of the pair, on the orbitals. -/
noncomputable def pairMatrix (A B : ι → Matrix α α ℂ) : Matrix α α ℂ :=
  Matrix.of fun a b => (Fintype.card ι : ℂ)⁻¹ * ∑ s, A s a b * conj (B s a b)

/-- The factor `F (α; s, β, γ) = A s α β · conj (B s α γ) / √N`. -/
noncomputable def pairFactor (A B : ι → Matrix α α ℂ) : Matrix α (ι × α × α) ℂ :=
  Matrix.of fun a p => ((√(Fintype.card ι))⁻¹ : ℝ) * (A p.1 a p.2.1 * conj (B p.1 a p.2.2))

/-- The projection `Π` of the pair states onto the two bands: `A s ⊗ conj (B s)` for each `s`. -/
def bandProjector [DecidableEq ι] (A B : ι → Matrix α α ℂ) :
    Matrix (ι × α × α) (ι × α × α) ℂ :=
  Matrix.of fun p p' =>
    if p.1 = p'.1 then A p.1 p.2.1 p'.2.1 * conj (B p.1 p.2.2 p'.2.2) else 0

/-- The attraction `-U ∑ |Rα Rα⟩⟨Rα Rα|` at the sites, between states of the same total
momentum: both electrons have to be in the same orbital, and every `s` is reached from every
`s'` with the amplitude `-U/N`. -/
noncomputable def attraction [DecidableEq α] (U : ℝ) : Matrix (ι × α × α) (ι × α × α) ℂ :=
  Matrix.of fun p p' =>
    if p.2.1 = p.2.2 ∧ p'.2.1 = p'.2.2 ∧ p.2.1 = p'.2.1 then -(U / Fintype.card ι : ℂ) else 0

/-- **The Hamiltonian of the pair**: the attraction projected onto the flat bands. -/
noncomputable def pairHamiltonian [DecidableEq ι] [DecidableEq α] (U : ℝ) (A B : ι → Matrix α α ℂ) :
    Matrix (ι × α × α) (ι × α × α) ℂ :=
  bandProjector A B * attraction U * bandProjector A B

private theorem apply_conj {M : Matrix α α ℂ} (h : IsStarProjection M) (a b : α) :
    conj (M a b) = M b a :=
  (show M.IsHermitian from h.isSelfAdjoint).apply b a

private theorem sum_apply_mul_conj {M : Matrix α α ℂ} (h : IsStarProjection M) (a a' : α) :
    ∑ b, M a b * conj (M a' b) = M a a' := by
  have e : (M * M) a a' = M a a' := by rw [h.isIdempotentElem.eq]
  rw [← e, Matrix.mul_apply]
  exact sum_congr rfl fun b _ => by rw [apply_conj h]

private theorem ofReal_inv_sqrt_sq (x : ℝ) (hx : 0 ≤ x) :
    (((√x)⁻¹ : ℝ) : ℂ) * (((√x)⁻¹ : ℝ) : ℂ) = (x : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hx, Complex.ofReal_inv]

/-- **`FF† = h`.** -/
theorem pairFactor_mul_conjTranspose (hA : ∀ s, IsStarProjection (A s))
    (hB : ∀ s, IsStarProjection (B s)) : pairFactor A B * (pairFactor A B)ᴴ = pairMatrix A B := by
  ext a a'
  have term : ∀ s, ∑ p : α × α, pairFactor A B a (s, p) * conj (pairFactor A B a' (s, p))
      = (Fintype.card ι : ℂ)⁻¹ * (A s a a' * conj (B s a a')) := by
    intro s
    rw [← sum_apply_mul_conj (hA s) a a', ← sum_apply_mul_conj (hB s) a a', map_sum,
      sum_mul_sum, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← Nat.cast_id (Fintype.card ι), ← Complex.ofReal_natCast,
      ← ofReal_inv_sqrt_sq _ (Nat.cast_nonneg _)]
    simp only [pairFactor, of_apply, map_mul, Complex.conj_conj, Complex.conj_ofReal, Nat.cast_id]
    ring
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, ← starRingEnd_apply, term, pairMatrix, of_apply, mul_sum]

theorem pairMatrix_posSemidef (hA : ∀ s, IsStarProjection (A s))
    (hB : ∀ s, IsStarProjection (B s)) : (pairMatrix A B).PosSemidef := by
  rw [← pairFactor_mul_conjTranspose hA hB]
  exact posSemidef_self_mul_conjTranspose _

theorem pairMatrix_isHermitian (hA : ∀ s, IsStarProjection (A s))
    (hB : ∀ s, IsStarProjection (B s)) : (pairMatrix A B).IsHermitian :=
  (pairMatrix_posSemidef hA hB).isHermitian

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem bandProjector_isHermitian (hA : ∀ s, IsStarProjection (A s))
    (hB : ∀ s, IsStarProjection (B s)) : (bandProjector A B).IsHermitian := by
  refine Matrix.IsHermitian.ext fun p p' => ?_
  rcases eq_or_ne p.1 p'.1 with h | h
  · simp only [bandProjector, of_apply, ite_eq_left h, ite_eq_left h.symm, ← starRingEnd_apply,
      map_mul, Complex.conj_conj]
    rw [h, apply_conj (hA _), ← apply_conj (hB _) p.2.2]
  · simp only [bandProjector, of_apply, ite_eq_right h, ite_eq_right h.symm, star_zero]

variable [DecidableEq α]

/-- The two electrons of a pair state are in the same orbital `a`: the matrix `D`. -/
private def sameOrbital : Matrix α (ι × α × α) ℂ :=
  Matrix.of fun a p => if p.2.1 = a ∧ p.2.2 = a then 1 else 0

omit [DecidableEq ι] in
/-- The attraction is `-(U/N) D†D`. -/
private theorem attraction_eq_conjTranspose_mul_self (U : ℝ) :
    attraction (ι := ι) (α := α) U
      = -(U / Fintype.card ι : ℂ) • ((sameOrbital (ι := ι))ᴴ * sameOrbital) := by
  ext p p'
  rw [Matrix.smul_apply, Matrix.mul_apply]
  have e : ∀ a, sameOrbitalᴴ p a * sameOrbital a p'
      = if a = p.2.1 then (if p.2.2 = p.2.1 ∧ p'.2.1 = p.2.1 ∧ p'.2.2 = p.2.1 then 1 else 0)
        else 0 := by
    intro a
    simp only [sameOrbital, conjTranspose_apply, of_apply, apply_ite star, star_one, star_zero]
    rcases eq_or_ne a p.2.1 with rfl | h
    · rw [ite_eq_left rfl]
      simp only [true_and, ite_and]
      split_ifs <;> simp
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1.symm, zero_mul]
  rw [sum_congr rfl fun a _ => e a, sum_ite_eq' univ p.2.1, ite_eq_left (mem_univ _)]
  have iff : (p.2.1 = p.2.2 ∧ p'.2.1 = p'.2.2 ∧ p.2.1 = p'.2.1)
      ↔ (p.2.2 = p.2.1 ∧ p'.2.1 = p.2.1 ∧ p'.2.2 = p.2.1) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.symm, h3.symm, h2.symm.trans h3.symm⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.symm, h2.trans h3.symm, h2.symm⟩
  simp only [attraction, of_apply, if_congr iff rfl rfl, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

/-- Projecting `D` onto the two bands gives `√N F`. -/
private theorem sameOrbital_mul_bandProjector :
    sameOrbital * bandProjector A B = ((√(Fintype.card ι) : ℝ) : ℂ) • pairFactor A B := by
  ext a p
  have c : ((√(Fintype.card ι) : ℝ) : ℂ) * (((√(Fintype.card ι))⁻¹ : ℝ) : ℂ) = 1 := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨p.1⟩
    rw [← Complex.ofReal_mul, mul_inv_cancel₀, Complex.ofReal_one]
    positivity
  rw [Matrix.mul_apply, sum_eq_single (p.1, a, a)]
  · simp only [sameOrbital, bandProjector, pairFactor, of_apply, and_self, ite_true, one_mul,
      Matrix.smul_apply, smul_eq_mul, ← mul_assoc, c]
  · intro q _ hq
    by_cases h : q.2.1 = a ∧ q.2.2 = a
    · have : q.1 ≠ p.1 := fun h' => hq (Prod.ext h' (Prod.ext h.1 h.2))
      simp only [bandProjector, of_apply, ite_eq_right this, mul_zero]
    · simp only [sameOrbital, of_apply, ite_eq_right h, zero_mul]
  · simp

/-- **The projected attraction is `-U F†F`.** -/
theorem pairHamiltonian_eq (hA : ∀ s, IsStarProjection (A s))
    (hB : ∀ s, IsStarProjection (B s)) :
    pairHamiltonian U A B = -(U : ℂ) • ((pairFactor A B)ᴴ * pairFactor A B) := by
  set Pr := bandProjector A B with hPr
  set D : Matrix α (ι × α × α) ℂ := sameOrbital with hD
  set N : ℂ := (Fintype.card ι : ℂ) with hN
  have V : attraction (ι := ι) (α := α) U = -(U / N) • (Dᴴ * D) :=
    attraction_eq_conjTranspose_mul_self U
  have DP : D * Pr = (((√(Fintype.card ι)) : ℝ) : ℂ) • pairFactor A B :=
    sameOrbital_mul_bandProjector
  have PD : Pr * Dᴴ = (D * Pr)ᴴ := by
    rw [conjTranspose_mul, (bandProjector_isHermitian hA hB).eq]
  have e : pairHamiltonian U A B = -(U / N) • ((D * Pr)ᴴ * (D * Pr)) := by
    rw [pairHamiltonian, ← hPr, V, ← PD, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [e, DP, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal]
  rcases isEmpty_or_nonempty ι with h | h
  · ext p
    exact (h.false p.1).elim
  have n0 : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have sq : ((√(Fintype.card ι) : ℝ) : ℂ) * ((√(Fintype.card ι) : ℝ) : ℂ) = N := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [mul_assoc, sq]
  congr 1
  field_simp

/-- **The nonzero energies of the pair are the eigenvalues of `-U h`.** -/
theorem exists_pairHamiltonian_eigenvector_iff (hA : ∀ s, IsStarProjection (A s))
    (hB : ∀ s, IsStarProjection (B s)) {E : ℝ} (hE : E ≠ 0) :
    (∃ ψ : ι × α × α → ℂ, ψ ≠ 0 ∧ pairHamiltonian U A B *ᵥ ψ = (E : ℂ) • ψ)
      ↔ ∃ v : α → ℂ, v ≠ 0 ∧ (-(U : ℂ) • pairMatrix A B) *ᵥ v = (E : ℂ) • v := by
  rw [pairHamiltonian_eq hA hB, ← pairFactor_mul_conjTranspose hA hB]
  exact exists_eigenvector_gram_iff _ _ (Complex.ofReal_ne_zero.2 hE)

/-- **The lowest energy of the pair** is the lowest eigenvalue of `-U h`. -/
theorem isLeastEnergy_pairHamiltonian [Nonempty ι]
    (hA : ∀ s, IsStarProjection (A s)) (hB : ∀ s, IsStarProjection (B s)) (hU : 0 ≤ U) {E : ℝ}
    (h : IsLeastEnergy (-(U : ℂ) • pairMatrix A B) (fun _ => True) E) :
    IsLeastEnergy (pairHamiltonian U A B) (fun _ => True) E := by
  have := h.nonempty
  rw [pairHamiltonian_eq hA hB]
  rw [← pairFactor_mul_conjTranspose hA hB] at h
  exact isLeastEnergy_neg_gram hU h

end PhysicsMath.CondensedMatter.FlatBandPairs
