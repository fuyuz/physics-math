module

public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.Chain
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Fock

/-!
# The chain as free fermions

In the basis in which the `σˣ_j` are diagonal, which is the Fock space of the Jordan–Wigner
fermions, `σˣ_j = i b_j a_j`, and `σᶻ_j σᶻ_(j+1) = i a_(j+1) b_j` up to a sign on the bond that
closes the ring. The change of basis is the matrix `charMatrix` of characters. On the states that
are even (`g(-s) = g(s)`) or odd under the reversal of all spins, the Hamiltonian becomes the
quadratic form `fockHamiltonian J h s` in Majorana operators, with the closing sign `(-1)^s`:
antiperiodic (`s = 1`) on the even and periodic (`s = 0`) on the odd states. For the open chain,
whose closing coupling vanishes, this holds on the whole space.

## Physical assumptions
Those of `Chain`.

## Main definitions
- `fockHamiltonian J h s`: `-∑ J_j i τ_j a_(j+1) b_j - ∑ h_j i b_j a_j`
- `modeMap J h s`: the matrix of the commutator with the Majorana operators

## Main results
- `fockHamiltonian_mulVec_charMatrix`: `H_s W g = W H g` for `g(-s) = (-1)^(s+1) g(s)`
- `fockHamiltonian_mulVec_charMatrix_of_open`: the same for all `g`, on the open chain
- `fockHamiltonian_commutator`: `[H_s, γ(v)] = γ(M v)`

## References
- E. Lieb, T. Schultz, D. Mattis, *Two soluble models of an antiferromagnetic chain*, Ann. Phys.
  **16**, 407 (1961)
- P. Pfeuty, *The one-dimensional Ising model with a transverse field*, Ann. Phys. **57**, 79 (1970)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset Complex PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.StatisticalMechanics.IsingModel

variable {N : ℕ} [NeZero N]

/-- The chain in terms of Majorana operators, `-∑ J_j i τ_j a_(j+1) b_j - ∑ h_j i b_j a_j`, where
`τ_j = 1` except for the closing bond, where it is `(-1)^s`. -/
noncomputable def fockHamiltonian (J h : Fin N → ℝ) (s : ℕ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  -(∑ j, (J j : ℂ) • pairTerm majorana (rowPairs N) (closingSign s) j)
    - ∑ j, (h j : ℂ) • pairTerm majorana (Equiv.sumComm (Fin N) (Fin N)) (fun _ => (1 : ℝ)) j

/-- The matrix `M` with `[H_s, γ(v)] = γ(M v)`. -/
noncomputable def modeMap (J h : Fin N → ℝ) (s : ℕ) (v : Fin N ⊕ Fin N → ℂ) :
    Fin N ⊕ Fin N → ℂ :=
  Sum.elim
    (fun j => 2 * I * (h j * v (.inr j)
      - J (j - 1) * closingSign s (j - 1) * v (.inr (j - 1))))
    (fun j => 2 * I * (J j * closingSign s j * v (.inl (j + 1)) - h j * v (.inl j)))

variable {J h : Fin N → ℝ}

theorem isHermitian_fockHamiltonian (s : ℕ) : (fockHamiltonian J h s).IsHermitian := by
  have key : ∀ (c : Fin N → ℝ) (T : Fin N → Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ),
      (∀ j, (T j).IsHermitian) → (∑ j, (c j : ℂ) • T j).IsHermitian := by
    intro c T hT
    rw [IsHermitian, conjTranspose_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, (hT j).eq, Complex.star_def, conj_ofReal]
  exact ((key J _ fun j => isHermitian_pairTerm isCliffordFamily_majorana j).neg).sub
    (key h _ fun j => isHermitian_pairTerm isCliffordFamily_majorana j)

theorem trace_fockHamiltonian (s : ℕ) : (fockHamiltonian J h s).trace = 0 := by
  have key : ∀ x y : Fin N ⊕ Fin N, x ≠ y → (majorana x * majorana y).trace = 0 := by
    intro x y hxy
    have h1 := congrArg Matrix.trace (isCliffordFamily_majorana.mul_eq_neg hxy)
    rw [trace_neg, trace_mul_comm (majorana y)] at h1
    exact CharZero.eq_neg_self_iff.mp h1
  have h1 : ∀ j, (pairTerm majorana (rowPairs N) (closingSign s) j).trace = 0 := fun j => by
    rw [pairTerm, trace_smul, key _ _ (by simp [rowPairs]), smul_zero]
  have h2 : ∀ j : Fin N, (pairTerm majorana (Equiv.sumComm (Fin N) (Fin N))
      (fun _ => (1 : ℝ)) j).trace = 0 := fun j => by
    rw [pairTerm, trace_smul, key _ _ (by simp), smul_zero]
  simp only [fockHamiltonian, trace_sub, trace_neg, trace_sum, trace_smul, h1, h2, smul_zero,
    sum_const_zero, neg_zero, sub_self]

/-- On states of definite parity under spin reversal the chain is quadratic in fermions. -/
theorem fockHamiltonian_mulVec_charMatrix (s : ℕ) {g : Finset (Fin N) → ℂ}
    (hg : ∀ T, g Tᶜ = (-1) ^ (s + 1) * g T) :
    fockHamiltonian J h s *ᵥ (charMatrix N *ᵥ g)
      = charMatrix N *ᵥ ((chainHamiltonian J h).map Complex.ofRealHom *ᵥ g) := by
  have hbond : ∀ j, pairTerm majorana (rowPairs N) (closingSign s) j *ᵥ (charMatrix N *ᵥ g)
      = charMatrix N *ᵥ fun T => ((rowSpin T j * rowSpin T (j + 1) : ℝ) : ℂ) * g T :=
    fun j => pairTerm_closing_mulVec_charMatrix s j hg
  have hfield : ∀ j : Fin N, pairTerm majorana (Equiv.sumComm (Fin N) (Fin N))
        (fun _ => (1 : ℝ)) j *ᵥ (charMatrix N *ᵥ g)
      = charMatrix N *ᵥ fun T => g (flipSite j T) := by
    intro j
    rw [pairTerm_bond_mulVec]
    funext S
    simp only [charMatrix_mulVec_apply, mul_sum]
    have hinv : Function.Involutive (flipSite j) := flipSite_flipSite j
    refine Fintype.sum_bijective (flipSite j) hinv.bijective _ _ fun T => ?_
    rw [flipSite_flipSite, rowChar_comm S (flipSite j T), rowChar_flipSite, rowChar_comm T S]
    push_cast
    ring
  have hH : (chainHamiltonian J h).map Complex.ofRealHom *ᵥ g
      = -(∑ j, (J j : ℂ) • fun T => ((rowSpin T j * rowSpin T (j + 1) : ℝ) : ℂ) * g T)
        - ∑ j, (h j : ℂ) • fun T => g (flipSite j T) := by
    funext T
    rw [chainHamiltonian_map_mulVec]
    simp only [bondEnergy, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ofRealHom_eq_coe]
    push_cast
    rw [neg_mul, sum_mul]
    simp only [mul_assoc]
  rw [hH, fockHamiltonian, sub_mulVec, neg_mulVec, sum_mulVec, sum_mulVec, mulVec_sub,
    mulVec_neg, mulVec_sum, mulVec_sum]
  simp only [smul_mulVec, mulVec_smul, hbond, hfield]

/-- On the open chain the Hamiltonian is quadratic in fermions on the whole space. -/
theorem fockHamiltonian_mulVec_charMatrix_of_open (hJ : ∀ j : Fin N, j + 1 = 0 → J j = 0)
    (s : ℕ) (g : Finset (Fin N) → ℂ) :
    fockHamiltonian J h s *ᵥ (charMatrix N *ᵥ g)
      = charMatrix N *ᵥ ((chainHamiltonian J h).map Complex.ofRealHom *ᵥ g) := by
  have hs : ∀ t, fockHamiltonian J h t = fockHamiltonian J h s := by
    intro t
    refine congrArg (fun A => -A - _) (sum_congr rfl fun j _ => ?_)
    by_cases hj : j + 1 = 0
    · rw [hJ j hj, ofReal_zero, zero_smul, zero_smul]
    · simp only [pairTerm, closingSign, ite_eq_right hj]
  -- split into the states that are even and odd under spin reversal
  set e : Finset (Fin N) → ℂ := fun T => (g T + g Tᶜ) / 2 with he
  set o : Finset (Fin N) → ℂ := fun T => (g T - g Tᶜ) / 2 with ho
  have hg : g = e + o := by
    funext T
    simp only [he, ho, Pi.add_apply]
    ring
  have h1 := fockHamiltonian_mulVec_charMatrix (J := J) (h := h) 1 (g := e) (fun T => by
    simp only [he, _root_.compl_compl]
    ring)
  have h0 := fockHamiltonian_mulVec_charMatrix (J := J) (h := h) 0 (g := o) (fun T => by
    simp only [ho, _root_.compl_compl]
    ring)
  rw [hs] at h1 h0
  rw [hg]
  simp only [mulVec_add, h1, h0]

omit [NeZero N] in
private theorem commutator_pair {x y : Fin N ⊕ Fin N} (hxy : x ≠ y) (v : Fin N ⊕ Fin N → ℂ) :
    majorana x * majorana y * majoranaLin majorana v
        - majoranaLin majorana v * (majorana x * majorana y)
      = (2 * v y) • majorana x - (2 * v x) • majorana y := by
  have h : ∀ z, majorana x * majorana y * majorana z - majorana z * (majorana x * majorana y)
      = (if y = z then (2 : ℂ) • majorana x else 0)
        - (if x = z then (2 : ℂ) • majorana y else 0) := by
    intro z
    have h2 : ∀ u w : Fin N ⊕ Fin N, majorana u * majorana w
        = (if u = w then 2 else 0) - majorana w * majorana u := fun u w =>
      eq_sub_of_add_eq (majorana_anticomm u w)
    rw [Matrix.mul_assoc, h2 y z, ← Matrix.mul_assoc (majorana z), h2 z x, Matrix.mul_sub,
      Matrix.sub_mul, ← Matrix.mul_assoc]
    have htwo : (2 : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ) = (2 : ℂ) • 1 := by
      rw [two_smul, one_add_one_eq_two]
    by_cases hy : y = z <;> by_cases hx : x = z
    · exact absurd (hx.trans hy.symm) hxy
    · have hzx : ¬z = x := fun e => hx e.symm
      simp [hy, hx, hzx, htwo]
    · simp [hy, hx, htwo]
      abel
    · have hzx : ¬z = x := fun e => hx e.symm
      simp [hy, hx, hzx]
  simp only [majoranaLin, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← sum_sub_distrib, ← smul_sub, h]
  simp only [smul_sub, smul_ite, smul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true,
    smul_smul]
  rw [mul_comm (v y), mul_comm (v x)]

/-- **The commutator of the Hamiltonian with a Majorana operator** is linear in the Majorana
operators. -/
theorem fockHamiltonian_commutator (s : ℕ) (v : Fin N ⊕ Fin N → ℂ) :
    fockHamiltonian J h s * majoranaLin majorana v
        - majoranaLin majorana v * fockHamiltonian J h s
      = majoranaLin majorana (modeMap J h s v) := by
  have hb : ∀ j, pairTerm majorana (rowPairs N) (closingSign s) j * majoranaLin majorana v
        - majoranaLin majorana v * pairTerm majorana (rowPairs N) (closingSign s) j
      = (I * closingSign s j) • ((2 * v (.inr j)) • majorana (.inl (j + 1))
          - (2 * v (.inl (j + 1))) • majorana (.inr j)) := by
    intro j
    rw [pairTerm, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
      commutator_pair (by simp [rowPairs])]
    rfl
  have hf : ∀ j : Fin N, pairTerm majorana (Equiv.sumComm (Fin N) (Fin N)) (fun _ => (1 : ℝ)) j
          * majoranaLin majorana v
        - majoranaLin majorana v
          * pairTerm majorana (Equiv.sumComm (Fin N) (Fin N)) (fun _ => (1 : ℝ)) j
      = I • ((2 * v (.inl j)) • majorana (.inr j) - (2 * v (.inr j)) • majorana (.inl j)) := by
    intro j
    rw [pairTerm, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, commutator_pair (by simp),
      ofReal_one, mul_one]
    rfl
  have hsplit : fockHamiltonian J h s * majoranaLin majorana v
        - majoranaLin majorana v * fockHamiltonian J h s
      = -(∑ j, (J j : ℂ) • ((I * closingSign s j)
            • ((2 * v (.inr j)) • majorana (.inl (j + 1))
              - (2 * v (.inl (j + 1))) • majorana (.inr j))))
        - ∑ j, (h j : ℂ) • (I • ((2 * v (.inl j)) • majorana (.inr j)
              - (2 * v (.inr j)) • majorana (.inl j))) := by
    simp only [← hb, ← hf, smul_sub, sum_sub_distrib, fockHamiltonian, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul]
    abel
  have hshift : ∑ j : Fin N, (-(2 * I * J j * closingSign s j * v (.inr j)))
        • majorana (.inl (j + 1))
      = ∑ j : Fin N, (-(2 * I * J (j - 1) * closingSign s (j - 1) * v (.inr (j - 1))))
        • majorana (.inl j) := by
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have hR : majoranaLin majorana (modeMap J h s v)
      = ((∑ j : Fin N, (-(2 * I * J (j - 1) * closingSign s (j - 1) * v (.inr (j - 1))))
              • majorana (.inl j))
          + ∑ j : Fin N, (2 * I * h j * v (.inr j)) • majorana (.inl j))
        + ((∑ j : Fin N, (2 * I * J j * closingSign s j * v (.inl (j + 1)))
              • majorana (.inr j))
          + ∑ j : Fin N, (-(2 * I * h j * v (.inl j))) • majorana (.inr j)) := by
    refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_ ?_) <;>
      rw [← sum_add_distrib] <;> refine sum_congr rfl fun j _ => ?_ <;>
      simp only [modeMap, Sum.elim_inl, Sum.elim_inr, ← add_smul] <;> congr 1 <;> ring
  rw [hsplit, hR, ← hshift, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  module

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
