module

public import PhysicsMath.CondensedMatter.FlatBandPairs.ProjectedOperators

/-!
# Exact ground states of many pairs in a flat band

For the electrons of `ProjectedOperators.lean` the Hamiltonian

`H = (U/2) ∑ᵢ (n̄_{i↑} - n̄_{i↓})²`

is not negative for `U ≥ 0`, and `η†` commutes with every `n̄_{i↑} - n̄_{i↓}`, so the states
`(η†)ᵐ Ω` have the energy zero: **a ground state for every number `m` of pairs**. Since
`n̄_{iσ}² = P i i · n̄_{iσ}`, for sites that are equally filled, `P i i = ν`,

`H = -U ∑ᵢ n̄_{i↑} n̄_{i↓} + (U ν/2) N̄`,

where `N̄` counts the electrons in the band. So **the lowest energy of `m` pairs of the projected
attractive Hubbard model is exactly `-U ν m`**, `m` times the energy of one pair, however small
`U` is. That the states do not vanish for `m ≤ rank P` is in `PairStates.lean`.

## Physical assumptions
Those of `ProjectedOperators.lean`, with a vacuum; the gaps to the other bands are large against
`U`, and the attraction is between electrons at the same site and of the same strength
everywhere. The Hamiltonian is an input.

## Main results
- `re_inner_squareHamiltonian_nonneg`, `squareHamiltonian_pairState`
- `bandParticleNumber_pairState`
- `squareHamiltonian_eq`
- `neg_le_re_inner_attractive`, `attractiveHamiltonian_pairState`: **the ground energy `-Uνm`**

## Not covered
Whether the ground states are unique; bands of a finite width; sites that are not equally filled.

## References
- M. Tovmasyan, S. Peotta, P. Törmä, S. D. Huber, *Effective theory and emergent SU(2) symmetry in
  the flat bands of attractive Hubbard models*, Phys. Rev. B **94**, 245149 (2016)
- J. Herzog-Arbeitman, A. Chew, K.-E. Huhtinen, P. Törmä, B. A. Bernevig, *Many-body
  superconductivity in topological flat bands*, arXiv:2209.00007 (2022)
- S. Peotta, P. Törmä, *Superfluidity in topologically nontrivial flat bands*, Nat. Commun. **6**,
  8944 (2015)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FlatBandPairs

open Matrix Finset ContinuousLinearMap
open PhysicsMath.QuantumFieldTheory.FermionicFock
open scoped InnerProductSpace ComplexConjugate

variable {Λ : Type*} [Fintype Λ] {U ν : ℝ}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {a : EuclideanSpace ℂ (Λ × Fin 2) → (K →L[ℂ] K)} {P : Matrix Λ Λ ℂ} {Ω : K}

variable (h : IsCAR a) (hP : IsStarProjection P)

/-! ### Ground states -/

variable (hΩ : ∀ f, a f Ω = 0)
include h hΩ

omit [Fintype Λ] h in
private theorem bandNumberUp_vacuum (i : Λ) : bandNumberUp a P i Ω = 0 := by
  rw [bandNumberUp, mul_apply_eq_comp, hΩ, map_zero]

omit [Fintype Λ] h in
private theorem bandNumberDown_vacuum (i : Λ) : bandNumberDown a P i Ω = 0 := by
  rw [bandNumberDown, mul_apply_eq_comp, hΩ, map_zero]

include hP

private theorem numberDiff_pairState (i : Λ) (m : ℕ) :
    (bandNumberUp a P i - bandNumberDown a P i) (pairState a P Ω m) = 0 := by
  have c := DFunLike.congr_fun ((commute_numberDiff_eta h hP i).pow_right m).eq Ω
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at c
  rw [pairState, c, sub_apply, bandNumberUp_vacuum hΩ,
    bandNumberDown_vacuum hΩ, sub_zero, map_zero]

/-- **The states `(η†)ᵐ Ω` have the energy zero.** -/
theorem squareHamiltonian_pairState (U : ℝ) (m : ℕ) :
    squareHamiltonian a P U (pairState a P Ω m) = 0 := by
  rw [squareHamiltonian, _root_.smul_apply, _root_.sum_apply,
    sum_eq_zero fun i _ => by
      rw [mul_apply_eq_comp, numberDiff_pairState h hP hΩ, map_zero],
    smul_zero]

/-- `N̄ (η†)ᵐ Ω = 2m (η†)ᵐ Ω`: there are `m` pairs in the band. -/
theorem bandParticleNumber_pairState (m : ℕ) :
    bandParticleNumber a P (pairState a P Ω m) = (2 * m : ℂ) • pairState a P Ω m := by
  have comm : bandParticleNumber a P * etaBand a P
      = etaBand a P * bandParticleNumber a P + (2 : ℂ) • etaBand a P := by
    have e : ∀ i, (bandNumberUp a P i + bandNumberDown a P i) * etaBand a P
        = etaBand a P * (bandNumberUp a P i + bandNumberDown a P i)
          + (2 : ℂ) • pairOperator a (siteState P i) (siteState P i) := fun i => by
      rw [add_mul, mul_add, bandNumberUp_eta h hP, bandNumberDown_eta h hP, two_smul]
      abel
    rw [bandParticleNumber, sum_mul, sum_congr rfl fun i _ => e i, sum_add_distrib, ← mul_sum,
      ← smul_sum, ← etaBand]
  have vac : bandParticleNumber a P Ω = 0 := by
    rw [bandParticleNumber, _root_.sum_apply]
    exact sum_eq_zero fun i _ => by
      rw [_root_.add_apply, bandNumberUp_vacuum hΩ, bandNumberDown_vacuum hΩ, add_zero]
  induction m with
  | zero => simp [pairState, vac]
  | succ m ih =>
    have s : pairState a P Ω (m + 1) = etaBand a P (pairState a P Ω m) := by
      rw [pairState, pow_succ', mul_apply_eq_comp, ← pairState]
    rw [s, ← mul_apply_eq_comp, comm, _root_.add_apply, mul_apply_eq_comp,
      ih, map_smul, _root_.smul_apply, ← add_smul]
    push_cast
    congr 1
    ring

omit hΩ

omit h hP in
/-- **`H` is not negative.** -/
theorem re_inner_squareHamiltonian_nonneg (hU : 0 ≤ U) (ψ : K) :
    0 ≤ (⟪ψ, squareHamiltonian a P U ψ⟫_ℂ).re := by
  have sa : ∀ i, IsSelfAdjoint (bandNumberUp a P i - bandNumberDown a P i) := fun i =>
    (IsSelfAdjoint.star_mul_self _).sub (IsSelfAdjoint.star_mul_self _)
  have e : ∀ i, ⟪ψ, ((bandNumberUp a P i - bandNumberDown a P i)
        * (bandNumberUp a P i - bandNumberDown a P i)) ψ⟫_ℂ
      = ((‖(bandNumberUp a P i - bandNumberDown a P i) ψ‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [mul_apply_eq_comp, ← adjoint_inner_left, ← star_eq_adjoint, (sa i).star_eq,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [squareHamiltonian, _root_.smul_apply, _root_.sum_apply, inner_smul_right, inner_sum,
    sum_congr rfl fun i _ => e i, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)

/-- **For equally filled sites** the square is the attraction plus a multiple of the number of
electrons: `H = -U ∑ᵢ n̄_{i↑} n̄_{i↓} + (Uν/2) N̄`. -/
theorem squareHamiltonian_eq (hν : ∀ i, P i i = ν) (U : ℝ) :
    squareHamiltonian a P U
      = attractiveHamiltonian a P U + ((U * ν / 2 : ℝ) : ℂ) • bandParticleNumber a P := by
  have sq : ∀ f : EuclideanSpace ℂ (Λ × Fin 2), ⟪f, f⟫_ℂ = ν →
      star (a f) * a f * (star (a f) * a f) = (ν : ℂ) • (star (a f) * a f) := fun f hf => by
    rw [h.occupation_mul_self, hf]
  have term : ∀ i, (bandNumberUp a P i - bandNumberDown a P i)
        * (bandNumberUp a P i - bandNumberDown a P i)
      = (ν : ℂ) • (bandNumberUp a P i + bandNumberDown a P i)
        - (2 : ℂ) • (bandNumberUp a P i * bandNumberDown a P i) := by
    intro i
    set x := spinUp (siteState P i) with hx
    set y := spinDown (siteState P i) with hy
    have up : bandNumberUp a P i * bandNumberUp a P i = (ν : ℂ) • bandNumberUp a P i :=
      sq x (by rw [hx, inner_spinUp, dotProduct_siteState hP, hν])
    have down : bandNumberDown a P i * bandNumberDown a P i = (ν : ℂ) • bandNumberDown a P i :=
      sq y (by rw [hy, inner_spinDown, dotProduct_siteState hP, hν])
    have comm : bandNumberDown a P i * bandNumberUp a P i
        = bandNumberUp a P i * bandNumberDown a P i := by
      have cr : ∀ f g : EuclideanSpace ℂ (Λ × Fin 2), ⟪f, g⟫_ℂ = 0 →
          Commute (star (a f) * a f) (star (a g)) := fun f g hfg => by
        change star (a f) * a f * star (a g) = star (a g) * (star (a f) * a f)
        rw [mul_assoc, annihilate_mul_create h, hfg, zero_smul, zero_sub, mul_neg, ← mul_assoc,
          create_anticomm h f g, neg_mul, neg_neg, mul_assoc]
      have an : ∀ f g : EuclideanSpace ℂ (Λ × Fin 2), ⟪f, g⟫_ℂ = 0 →
          Commute (star (a f) * a f) (a g) := fun f g hfg => by
        have c := congrArg star (cr f g hfg).eq
        simp only [star_mul, star_star] at c
        change star (a f) * a f * a g = a g * (star (a f) * a f)
        exact c.symm
      exact ((cr x y (by rw [hx, hy, inner_spinUp_spinDown])).mul_right
        (an x y (by rw [hx, hy, inner_spinUp_spinDown]))).eq.symm
    rw [sub_mul, mul_sub, mul_sub, up, down, comm, smul_add, two_smul]
    abel
  rw [squareHamiltonian, attractiveHamiltonian, bandParticleNumber,
    sum_congr rfl fun i _ => term i, sum_sub_distrib, ← smul_sum, ← smul_sum, smul_sub, smul_smul,
    smul_smul, sub_eq_neg_add, ← neg_smul]
  congr 3
  · push_cast
    ring
  · push_cast
    ring

/-- **No state of `m` pairs in the band has an energy below `-U ν m`.** -/
theorem neg_le_re_inner_attractive (hν : ∀ i, P i i = ν) (hU : 0 ≤ U) {ψ : K} {m : ℕ}
    (hψ : bandParticleNumber a P ψ = (2 * m : ℂ) • ψ) :
    -(U * ν * m) * ‖ψ‖ ^ 2 ≤ (⟪ψ, attractiveHamiltonian a P U ψ⟫_ℂ).re := by
  have pos := re_inner_squareHamiltonian_nonneg (a := a) (P := P) hU ψ
  rw [squareHamiltonian_eq h hP hν, _root_.add_apply, _root_.smul_apply, hψ, smul_smul,
    inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.add_re] at pos
  have e : (((U * ν / 2 : ℝ) : ℂ) * (2 * m) * (‖ψ‖ : ℂ) ^ 2).re = U * ν * m * ‖ψ‖ ^ 2 := by
    rw [show ((U * ν / 2 : ℝ) : ℂ) * (2 * m) * (‖ψ‖ : ℂ) ^ 2
        = ((U * ν * m * ‖ψ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  erw [e] at pos
  linarith

include hΩ

/-- **The states `(η†)ᵐ Ω` reach the bound**: `H_att (η†)ᵐ Ω = -U ν m (η†)ᵐ Ω`. -/
theorem attractiveHamiltonian_pairState (hν : ∀ i, P i i = ν) (U : ℝ) (m : ℕ) :
    attractiveHamiltonian a P U (pairState a P Ω m)
      = -((U * ν * m : ℝ) : ℂ) • pairState a P Ω m := by
  have z := squareHamiltonian_pairState h hP hΩ U m
  rw [squareHamiltonian_eq h hP hν, _root_.add_apply, _root_.smul_apply,
    bandParticleNumber_pairState h hP hΩ, smul_smul] at z
  rw [eq_neg_of_add_eq_zero_left z, ← neg_smul]
  congr 1
  push_cast
  ring

end PhysicsMath.CondensedMatter.FlatBandPairs
