module

public import Mathlib.Analysis.Matrix.PosDef
public import PhysicsMath.Mathematics.SupportCounting
public import PhysicsMath.QuantumMechanics.QuantumCodes.FiveQubit

/-!
# The bound of Hamming for codes that are not degenerate

If the images of a code in `n` qubits under all Pauli errors on at most `t` qubits are orthogonal,
their dimensions add up to at most `2^n`:
`K ∑_{j ≤ t} 3^j C(n, j) ≤ 2^n`. The code of five qubits reaches this bound.

## Physical assumptions
None beyond the postulates of quantum mechanics. That the code is not degenerate is a hypothesis of
the theorem.

## Main definitions
- `pauliString f`: the Pauli operator with the letter `f i` at the qubit `i`

## Main results
- `hammingBound`
- `fiveQubit_orthogonal_images`, `fiveQubit_saturates_hammingBound`

## Not covered
Degenerate codes (such as Shor's), for which this argument does not apply.

## References
- D. Gottesman, *Class of quantum error-correcting codes saturating the quantum Hamming bound*,
  Phys. Rev. A **54**, 1862 (1996), doi 10.1103/PhysRevA.54.1862
- R. Laflamme, C. Miquel, J. P. Paz, W. H. Zurek, *Perfect Quantum Error Correcting Code*, Phys.
  Rev. Lett. **77**, 198 (1996), doi 10.1103/PhysRevLett.77.198
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.QuantumMechanics.QuantumCodes

open Mathematics ManyBody CondensedMatter.ToricCode

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The Pauli operator with the letter `f i = (a, b)` at the qubit `i`, that is `X^a Z^b`. -/
noncomputable def pauliString (f : E → ZMod 2 × ZMod 2) : QubitOp E :=
  pauliOp (fun i => (f i).1) fun i => (f i).2

/-- **The bound of Hamming**: if the images of the code under the Pauli errors on at most `t`
qubits are orthogonal, `K ∑_{j ≤ t} 3^j C(n, j) ≤ 2^n`. -/
theorem hammingBound {P : QubitOp E} (hP : IsStarProjection P) (t : ℕ)
    (horth : ∀ f g : E → ZMod 2 × ZMod 2, hammingNorm f ≤ t → hammingNorm g ≤ t → f ≠ g →
      P * ((pauliString f)ᴴ * pauliString g) * P = 0) :
    Module.finrank ℂ (LinearMap.range (Complex2.toHilbert P).toLinearMap)
        * ∑ j ∈ range (t + 1), 3 ^ j * (Fintype.card E).choose j ≤ 2 ^ Fintype.card E := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPs : Pᴴ = P := hP.isSelfAdjoint.star_eq
  set B := univ.filter fun f : E → ZMod 2 × ZMod 2 => hammingNorm f ≤ t with hB
  set U : (E → ZMod 2 × ZMod 2) → QubitOp E := pauliString with hU
  have hUU : ∀ f, (U f)ᴴ * U f = 1 := fun f =>
    Unitary.star_mul_self_of_mem (pauliOp_mem_unitary _ _)
  set Q : QubitOp E := ∑ f ∈ B, U f * P * (U f)ᴴ with hQ
  -- the projections onto the images of the code are orthogonal
  have hmul : ∀ f ∈ B, ∀ g ∈ B, U f * P * (U f)ᴴ * (U g * P * (U g)ᴴ)
      = if f = g then U g * P * (U g)ᴴ else 0 := by
    intro f hf g hg
    have h : U f * P * (U f)ᴴ * (U g * P * (U g)ᴴ)
        = U f * (P * ((U f)ᴴ * U g) * P) * (U g)ᴴ := by simp only [mul_assoc]
    rw [h]
    split_ifs with hfg
    · subst hfg
      rw [hUU, mul_one, hPP]
    · rw [horth f g (mem_filter.1 hf).2 (mem_filter.1 hg).2 hfg, mul_zero, zero_mul]
  have hQQ : Q * Q = Q := by
    rw [hQ, sum_mul_sum]
    refine sum_congr rfl fun f hf => ?_
    rw [sum_congr rfl fun g hg => hmul f hf g hg, sum_ite_eq, ite_eq_left hf]
  have hQs : Qᴴ = Q := by
    rw [hQ, conjTranspose_sum]
    exact sum_congr rfl fun f _ => by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hPs, mul_assoc]
  have htr : Q.trace = #B * P.trace := by
    rw [hQ, trace_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun f _ => by rw [trace_mul_cycle, hUU, one_mul]
  -- `1 - Q` is a projection, so its trace is not negative
  have h0 : 0 ≤ (1 - Q).trace := by
    have h : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
      rw [conjTranspose_sub, conjTranspose_one, hQs, sub_mul, one_mul, mul_sub, mul_one, hQQ,
        sub_self, sub_zero]
    rw [← h]
    exact (posSemidef_conjTranspose_mul_self _).trace_nonneg
  rw [trace_sub, trace_one, htr, ← finrank_range_eq_trace hP.isIdempotentElem, Fintype.card_fun,
    ZMod.card, sub_nonneg] at h0
  have h1 : #B * Module.finrank ℂ (LinearMap.range (Complex2.toHilbert P).toLinearMap)
      ≤ 2 ^ Fintype.card E := by exact_mod_cast h0
  have h2 : #B = ∑ j ∈ range (t + 1), 3 ^ j * (Fintype.card E).choose j := by
    rw [hB, card_hammingNorm_le]
    exact sum_congr rfl fun j _ => by
      rw [mul_comm, show Fintype.card (ZMod 2 × ZMod 2) - 1 = 3 from rfl]
  rwa [mul_comm, ← h2]

/-! ### The code of five qubits is perfect -/

/-- The images of the code of five qubits under the errors on at most one qubit are orthogonal. -/
theorem fiveQubit_orthogonal_images (f g : Fin 5 → ZMod 2 × ZMod 2) (hf : hammingNorm f ≤ 1)
    (hg : hammingNorm g ≤ 1) (hfg : f ≠ g) :
    fiveQubit.proj * ((pauliString f)ᴴ * pauliString g) * fiveQubit.proj = 0 := by
  set a : Fin 5 → ZMod 2 := fun i => (f i).1
  set b : Fin 5 → ZMod 2 := fun i => (f i).2
  set a' : Fin 5 → ZMod 2 := fun i => (g i).1
  set b' : Fin 5 → ZMod 2 := fun i => (g i).2
  have hadj : (pauliOp a b)ᴴ = binSign (a ⬝ᵥ b) • pauliOp a b := by
    rw [pauliOp, conjTranspose_mul, conjTranspose_xOp, conjTranspose_zOp, zOp_mul_xOp]
  have hsyn : fiveQubit.syndrome (a + a') (b + b') ≠ 0 := by
    intro h
    set S : Finset (Fin 5) := univ.filter (fun i => f i ≠ 0) ∪ univ.filter fun i => g i ≠ 0
      with hS
    have hcard : #S < 3 := by
      have h1 : #(univ.filter fun i => f i ≠ 0) ≤ 1 := hf
      have h2 : #(univ.filter fun i => g i ≠ 0) ≤ 1 := hg
      have h3 := card_union_le (univ.filter fun i => f i ≠ 0) (univ.filter fun i => g i ≠ 0)
      rw [← hS] at h3
      omega
    have hzero : ∀ i ∉ S, f i = 0 ∧ g i = 0 := fun i hi => by
      simpa only [hS, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] using hi
    obtain ⟨ha, hb⟩ := fiveQubit_eq_zero_of_syndrome hcard (a := a + a') (b := b + b')
      (fun i hi => by simp [a, a', hzero i hi]) (fun i hi => by simp [b, b', hzero i hi]) h
    refine hfg (funext fun i => Prod.ext ?_ ?_)
    · exact CharTwo.add_eq_zero.1 (congrFun ha i)
    · exact CharTwo.add_eq_zero.1 (congrFun hb i)
  have h := fiveQubit.proj_pauliOp_proj_of_syndrome_ne_zero hsyn
  rw [pauliString, pauliString, hadj, smul_mul_assoc, pauliOp_mul, smul_smul, mul_smul_comm,
    smul_mul_assoc, h, smul_zero]

/-- **The code of five qubits reaches the bound of Hamming**: `2 (1 + 3 · 5) = 2^5`. -/
theorem fiveQubit_saturates_hammingBound :
    Module.finrank ℂ (LinearMap.range (Complex2.toHilbert fiveQubit.proj).toLinearMap)
        * ∑ j ∈ range (1 + 1), 3 ^ j * (Fintype.card (Fin 5)).choose j
      = 2 ^ Fintype.card (Fin 5) := by
  rw [fiveQubit_finrank]
  rfl

end PhysicsMath.QuantumMechanics.QuantumCodes
