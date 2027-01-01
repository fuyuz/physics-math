module

public import PhysicsMath.Mathematics.HermitianLevels

/-!
# Electrons on a ring with arbitrary hoppings

A ring of `N` sites `i ∈ ℤ/N`, on which an electron hops between `i` and `i+1` with the amplitude
`w_i`: the one-particle Hamiltonian is the symmetric matrix `T_w` with
`(T_w)_{i,i+1} = (T_w)_{i+1,i} = w_i`, written as a sum of two shifts (so that for `N = 2` the two
bonds add). Electrons of two spins that do not interact occupy each level of `T_w` at most once per
spin. Since the trace of `T_w` vanishes, the lowest energy over all numbers of electrons is

`2 ∑_{λ<0} λ = -∑_λ |λ|`,

and for even `N` it is reached with one electron per site. With the elastic energy
`(κ/2) ∑ (w_i - b)²` of the bonds, the energy of the ring with the hoppings `w` is
`E(w) = (κ/2) ∑ (w_i - b)² - ∑_λ |λ(T_w)|`.

## Physical assumptions
- The Hamiltonian `T_w` (independent electrons, hopping between neighbours), an input that
  describes the system.
- The elastic energy `(κ/2) ∑ (w_i - b)²` of the bonds, an input: the hoppings depend linearly on
  the lengths of the bonds and the lattice is harmonic. The nuclei are classical and at rest.

## Main definitions
- `ringHopping w`: the matrix `T_w`
- `levelSum w`: `∑_λ |λ(T_w)|`
- `peierlsEnergy κ b w`: `E(w)`

## Main results
- `isLeast_fillingEnergy`: the lowest energy of the electrons is `-∑ |λ|`
- `exists_halfFilling_fillingEnergy`: for even `N` it is reached with `N` electrons

## References
- W. P. Su, J. R. Schrieffer, A. J. Heeger, *Solitons in polyacetylene*, Phys. Rev. Lett. **42**,
  1698 (1979)
- T. Kennedy, E. H. Lieb, *Proof of the Peierls instability in one dimension*, Phys. Rev. Lett.
  **59**, 1309 (1987)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.PeierlsInstability

open Matrix Finset
open PhysicsMath.Mathematics

variable {N : ℕ}

/-- **The hopping matrix of the ring**: `(T_w)_{i,i+1} = (T_w)_{i+1,i} = w_i`. -/
def ringHopping (w : ZMod N → ℝ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun i j =>
    (if j = i + 1 then (w i : ℂ) else 0) + (if i = j + 1 then (w j : ℂ) else 0)

theorem isHermitian_ringHopping (w : ZMod N → ℝ) : (ringHopping w).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [ringHopping, of_apply, star_add, apply_ite (star : ℂ → ℂ), star_zero,
    Complex.star_def, Complex.conj_ofReal]
  exact add_comm _ _

variable [NeZero N]

theorem ringHopping_mulVec (w : ZMod N → ℝ) (v : ZMod N → ℂ) (i : ZMod N) :
    (ringHopping w *ᵥ v) i = w i * v (i + 1) + w (i - 1) * v (i - 1) := by
  simp only [ringHopping, mulVec, dotProduct, of_apply, add_mul, ite_mul, zero_mul,
    sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have h : ∀ j : ZMod N, (i = j + 1) = (j = i - 1) := fun j => by
    rw [eq_sub_iff_add_eq]
    exact propext eq_comm
  simp only [h, sum_ite_eq', mem_univ, ite_true]

/-- The levels `λ` of the electrons: the eigenvalues of `T_w`. -/
noncomputable def level (w : ZMod N → ℝ) : ZMod N → ℝ := (isHermitian_ringHopping w).eigenvalues

/-- The sum `∑_λ |λ(T_w)|`. -/
noncomputable def levelSum (w : ZMod N → ℝ) : ℝ := ∑ k, |level w k|

/-- The energy of independent electrons of which those with the spin `σ` occupy the levels of
`S σ` (at most one of each spin in a level). -/
noncomputable def fillingEnergy (w : ZMod N → ℝ) (S : Fin 2 → Finset (ZMod N)) : ℝ :=
  ∑ σ, ∑ k ∈ S σ, level w k

/-- The elastic energy `(κ/2) ∑ (w_i - b)²` of the bonds (an input). -/
noncomputable def elasticEnergy (κ b : ℝ) (w : ZMod N → ℝ) : ℝ := κ / 2 * ∑ i, (w i - b) ^ 2

/-- **The energy of the ring** with the hoppings `w`: elastic energy plus the lowest energy of
the electrons (`isLeast_fillingEnergy`). -/
noncomputable def peierlsEnergy (κ b : ℝ) (w : ZMod N → ℝ) : ℝ := elasticEnergy κ b w - levelSum w

/-- The sum of the levels is the trace, which vanishes on a ring of at least two sites. -/
theorem sum_level (hN : 1 < N) (w : ZMod N → ℝ) : ∑ k, level w k = 0 := by
  have : Fact (1 < N) := ⟨hN⟩
  have h := (isHermitian_ringHopping w).trace_eq_sum_eigenvalues
  have h0 : (ringHopping w).trace = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have hi : i ≠ i + 1 := fun h => one_ne_zero (left_eq_add.1 h)
    simp only [diag_apply, ringHopping, of_apply, ite_eq_right hi, add_zero]
  rw [h0] at h
  exact (Complex.ofReal_eq_zero (z := ∑ k, level w k)).1 (by
    rw [Complex.ofReal_sum]
    exact h.symm)

/-- The energy of the filled negative levels of one spin. -/
private theorem two_mul_sum_negative (hN : 1 < N) (w : ZMod N → ℝ) :
    2 * ∑ k ∈ univ.filter (fun k => level w k < 0), level w k = -levelSum w := by
  have h : ∀ k, level w k - |level w k| = 2 * if level w k < 0 then level w k else 0 := by
    intro k
    split_ifs with h
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonneg (not_lt.1 h), sub_self, mul_zero]
  rw [sum_filter, mul_sum, ← sum_congr rfl fun k _ => h k, sum_sub_distrib, sum_level hN,
    levelSum, zero_sub]

private theorem sum_negative_le (w : ZMod N → ℝ) (S : Finset (ZMod N)) :
    ∑ k ∈ univ.filter (fun k => level w k < 0), level w k ≤ ∑ k ∈ S, level w k := by
  rw [sum_filter, ← sum_ite_mem_eq S]
  refine sum_le_sum fun k _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact h1.le
  · exact not_lt.1 h1
  · exact le_rfl

/-- **The lowest energy of the electrons**, over all numbers of electrons, is
`2 ∑_{λ<0} λ = -∑_λ |λ|`. -/
theorem isLeast_fillingEnergy (hN : 1 < N) (w : ZMod N → ℝ) :
    IsLeast (Set.range (fillingEnergy w)) (-levelSum w) := by
  constructor
  · refine ⟨fun _ => univ.filter (fun k => level w k < 0), ?_⟩
    rw [fillingEnergy, Fin.sum_univ_two, ← two_mul, two_mul_sum_negative hN]
  · rintro _ ⟨S, rfl⟩
    rw [fillingEnergy, Fin.sum_univ_two, ← two_mul_sum_negative hN, two_mul]
    exact add_le_add (sum_negative_le w _) (sum_negative_le w _)

/-- The sign `(-1)^i` that alternates from site to site. -/
def altSign (i : ZMod N) : ℝ := (-1) ^ i.val

omit [NeZero N] in
@[simp] theorem altSign_zero : altSign (0 : ZMod N) = 1 := by rw [altSign, ZMod.val_zero, pow_zero]

theorem altSign_add_one (hN : Even N) (i : ZMod N) : altSign (i + 1) = -altSign i := by
  have h : ∀ n : ℕ, (-1 : ℝ) ^ (n % N) = (-1) ^ n := fun n => by
    conv_rhs => rw [← Nat.mod_add_div n N]
    rw [pow_add, pow_mul, hN.neg_one_pow, one_pow, mul_one]
  have hv : (i + 1).val = (i.val + 1) % N := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  simp only [altSign, hv, h, pow_succ, mul_neg, mul_one]

omit [NeZero N] in
theorem altSign_mul_self (i : ZMod N) : altSign i * altSign i = 1 := by
  rw [altSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- On a ring of even length the levels come in pairs `±λ`. -/
theorem sum_level_neg (hN : Even N) (w : ZMod N → ℝ) (f : ℝ → ℝ) :
    ∑ k, f (level w k) = ∑ k, f (-level w k) := by
  -- the sign that alternates from site to site anticommutes with `T_w`
  set s : ZMod N → ℂ := fun i => (altSign i : ℂ) with hs
  have hstep : ∀ i : ZMod N, s (i + 1) = -s i := fun i => by
    simp only [hs, altSign_add_one hN, Complex.ofReal_neg]
  have hsq : ∀ i, s i * s i = 1 := fun i => by
    simp only [hs, ← Complex.ofReal_mul, altSign_mul_self, Complex.ofReal_one]
  have hD : diagonal s * diagonal s = (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
    rw [diagonal_mul_diagonal]
    simp only [hsq, diagonal_one]
  set W : (Matrix (ZMod N) (ZMod N) ℂ)ˣ := ⟨diagonal s, diagonal s, hD, hD⟩ with hW
  have hneg : (-ringHopping w).IsHermitian := (isHermitian_ringHopping w).neg
  have hcomm : ringHopping w * W.val = W.val * (-ringHopping w) := by
    ext i j
    rw [hW, mul_diagonal, diagonal_mul, Matrix.neg_apply]
    have h1 : j = i + 1 → s j = -s i := fun h => by rw [h, hstep]
    have h2 : i = j + 1 → s j = -s i := fun h => by rw [h, hstep, neg_neg]
    simp only [ringHopping, of_apply]
    by_cases a : j = i + 1
    · rw [h1 a]
      ring
    · by_cases c : i = j + 1
      · rw [h2 c]
        ring
      · simp only [ite_eq_right a, ite_eq_right c, add_zero, neg_zero, mul_zero, zero_mul]
  have h3 := sum_eigenvalues_eq_of_mul_eq (isHermitian_ringHopping w) hneg W hcomm f
  set B := (isHermitian_ringHopping w).eigenvectorBasis.toBasis.map
    (WithLp.linearEquiv 2 ℂ (ZMod N → ℂ)) with hB
  have h4 := sum_eigenvalues_eq_of_basis hneg B (fun k => -level w k) (fun k => ?_) f
  · exact h3.trans h4
  · have hb : B k = ((isHermitian_ringHopping w).eigenvectorBasis k).ofLp := by
      simp [hB]
    rw [hb, neg_mulVec, (isHermitian_ringHopping w).mulVec_eigenvectorBasis, level,
      Complex.ofReal_neg, neg_smul, Complex.coe_smul]

/-- **Half filling**: for even `N` the lowest energy is reached with one electron per site. -/
theorem exists_halfFilling_fillingEnergy (hN : Even N) (w : ZMod N → ℝ) :
    ∃ S : Fin 2 → Finset (ZMod N),
      (S 0).card + (S 1).card = N ∧ fillingEnergy w S = -levelSum w := by
  have h1 : 1 < N := by
    obtain ⟨n, hn⟩ := hN
    have := NeZero.ne N
    lia
  -- as many negative as positive levels
  have hsym : (univ.filter fun k => level w k < 0).card
      = (univ.filter fun k => 0 < level w k).card := by
    have h := sum_level_neg hN w fun x => if x < 0 then 1 else 0
    simp only [neg_lt_zero, sum_boole, Nat.cast_inj] at h
    exact h
  refine ⟨![univ.filter fun k => level w k < 0, univ.filter fun k => level w k ≤ 0], ?_, ?_⟩
  · have h := card_filter_add_card_filter_not (s := univ) fun k => level w k ≤ 0
    simp only [not_le] at h
    rw [card_univ, ZMod.card] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    lia
  · have h0 : ∑ k ∈ univ.filter (fun k => level w k ≤ 0), level w k
        = ∑ k ∈ univ.filter (fun k => level w k < 0), level w k := by
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy (level w k) 0 with h | h | h
      · rw [ite_eq_left h.le, ite_eq_left h]
      · simp [h]
      · rw [ite_eq_right h.not_ge, ite_eq_right h.not_gt]
    simp only [fillingEnergy, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, h0, ← two_mul, two_mul_sum_negative h1]

end PhysicsMath.CondensedMatter.PeierlsInstability
