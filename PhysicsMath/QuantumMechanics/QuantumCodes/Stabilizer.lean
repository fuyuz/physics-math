module

public import PhysicsMath.Mathematics.InvolutionProjection
public import PhysicsMath.QuantumMechanics.QuantumCodes.Basic

/-!
# Stabilizer codes

Gottesman's codes: for finitely many operators `g i` that are Hermitian, of square one and commute,
the code is the common eigenspace of eigenvalue `+1`, with the projection `P = ∏ (1 + g i)/2`. An
operator that anticommutes with one `g i` is zero between code states, and a product of the `g i`
is the identity on the code. So errors can be corrected if every product `(E a)† (E b)` is of one of
these two kinds.

If the `g i` are Pauli operators `X^x Z^z`, which of the two happens is decided by bit strings: the
**syndrome** of `X^a Z^b` and the span of the generators. The code of `r` independent generators on
`n` qubits has the dimension `2^(n - r)`.

## Physical assumptions
None beyond the postulates of quantum mechanics. The choice of the operators `g i` describes the
code (an input).

## Main definitions
- `PauliGenerators E κ`: Hermitian, commuting Pauli operators `X^(x i) Z^(z i)`
- `PauliGenerators.proj`, `PauliGenerators.syndrome`, `PauliGenerators.Spans`,
  `PauliGenerators.Independent`

## Main results
- `isCorrectable_of_stabilizer`: correction of errors, for any such `g i`
- `PauliGenerators.proj_pauliOp_proj_of_syndrome_ne_zero`, `proj_pauliOp_proj_of_spans`
- `PauliGenerators.hasCodeDistance`: the distance is a property of bit strings
- `PauliGenerators.trace_proj`: the dimension is `2^(n - r)`
- `PauliGenerators.proj_pauliOp_proj_ne_smul`: logical operators

## Not covered
Faulty measurements of the generators, and codes of systems that are not qubits.

## References
- D. Gottesman, *Class of quantum error-correcting codes saturating the quantum Hamming bound*,
  Phys. Rev. A **54**, 1862 (1996), doi 10.1103/PhysRevA.54.1862
- E. Knill, R. Laflamme, *Theory of quantum error-correcting codes*, Phys. Rev. A **55**, 900
  (1997), doi 10.1103/PhysRevA.55.900
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.QuantumMechanics.QuantumCodes

open Mathematics ManyBody Channels CondensedMatter.ToricCode

variable {E κ : Type*} [Fintype E] [DecidableEq E] [Fintype κ]

/-- **Errors of a stabilizer code can be corrected** if every product `(K i)† (K j)` of two of them
either anticommutes with one of the generators or is a multiple of a product of generators. -/
theorem isCorrectable_of_stabilizer {g : κ → QubitOp E} (hg : ∀ i j, Commute (g i) (g j))
    (hsq : ∀ i, g i * g i = 1) (hstar : ∀ i, IsSelfAdjoint (g i)) {ι : Type*} [Fintype ι]
    {K : ι → QubitOp E}
    (htr : involutionProj hg * (∑ i, (K i)ᴴ * K i) * involutionProj hg = involutionProj hg)
    (h : ∀ i j, (∃ k, (K i)ᴴ * K j * g k = -(g k * ((K i)ᴴ * K j)))
      ∨ ∃ (s : Finset κ) (c : ℂ), (K i)ᴴ * K j
          = c • s.noncommProd g (pairwise_commute_of_commute hg s)) :
    IsCorrectable (Complex2.toHilbert (involutionProj hg))
      fun i => Complex2.toHilbert (K i) := by
  have hP := isStarProjection_involutionProj hg hsq hstar
  refine isCorrectable_of_knill hP htr fun i j => ?_
  rcases h i j with ⟨k, hk⟩ | ⟨s, c, hc⟩
  · exact ⟨0, by rw [involutionProj_mul_mul_eq_zero hg hsq hk, zero_smul]⟩
  · refine ⟨c, ?_⟩
    rw [hc, mul_smul_comm, smul_mul_assoc, mul_assoc,
      noncommProd_mul_involutionProj hg hsq, hP.isIdempotentElem.eq]

/-! ### Pauli generators -/

/-- Generators `X^(x i) Z^(z i)` of a stabilizer code: Hermitian Pauli operators that commute. -/
structure PauliGenerators (E κ : Type*) [Fintype E] where
  /-- Where the `i`-th generator flips qubits. -/
  x : κ → E → ZMod 2
  /-- Where the `i`-th generator measures qubits. -/
  z : κ → E → ZMod 2
  /-- Each generator is Hermitian, hence of square one. -/
  hermitian : ∀ i, x i ⬝ᵥ z i = 0
  /-- Any two generators commute. -/
  commute : ∀ i j, x i ⬝ᵥ z j + x j ⬝ᵥ z i = 0

namespace PauliGenerators

variable (G : PauliGenerators E κ)

/-- The `i`-th generator. -/
noncomputable def op (i : κ) : QubitOp E := pauliOp (G.x i) (G.z i)

/-- The **syndrome** of `X^a Z^b`: which generators anticommute with it. -/
def syndrome (a b : E → ZMod 2) : κ → ZMod 2 := fun i => G.x i ⬝ᵥ b + a ⬝ᵥ G.z i

/-- The string `(a, b)` is a sum of generators. -/
def Spans (a b : E → ZMod 2) : Prop := ∃ s : Finset κ, a = ∑ i ∈ s, G.x i ∧ b = ∑ i ∈ s, G.z i

/-- No generator is a product of the others. -/
def Independent : Prop := ∀ s : Finset κ, ∑ i ∈ s, G.x i = 0 → ∑ i ∈ s, G.z i = 0 → s = ∅

private theorem pauliOp_comm (a b a' b' : E → ZMod 2) :
    pauliOp a b * pauliOp a' b'
      = binSign (a ⬝ᵥ b' + a' ⬝ᵥ b) • (pauliOp a' b' * pauliOp a b) := by
  rw [pauliOp_mul, pauliOp_mul, smul_smul, add_comm a a', add_comm b b', AddChar.map_add_eq_mul,
    mul_right_comm, binSign_mul_self, one_mul]

omit [Fintype κ] in
theorem commute_op (i j : κ) : Commute (G.op i) (G.op j) := by
  rw [commute_iff_eq, op, op, pauliOp_comm, G.commute, AddChar.map_zero_eq_one, one_smul]

omit [Fintype κ] in
theorem op_mul_self (i : κ) : G.op i * G.op i = 1 := by
  rw [op, pauliOp_mul, G.hermitian, AddChar.map_zero_eq_one, one_smul, add_self_binary,
    add_self_binary, pauliOp, xOp_zero, zOp_zero, one_mul]

omit [Fintype κ] in
theorem isSelfAdjoint_op (i : κ) : IsSelfAdjoint (G.op i) := by
  rw [isSelfAdjoint_iff, star_eq_conjTranspose, op, pauliOp, conjTranspose_mul, conjTranspose_xOp,
    conjTranspose_zOp, zOp_mul_xOp, G.hermitian, AddChar.map_zero_eq_one, one_smul]

/-- The projection onto the code. -/
noncomputable def proj : QubitOp E := involutionProj G.commute_op

theorem isStarProjection_proj : IsStarProjection G.proj :=
  isStarProjection_involutionProj _ G.op_mul_self G.isSelfAdjoint_op

/-- A Pauli operator with vanishing syndrome commutes with the code projection. -/
theorem commute_proj_of_syndrome_eq_zero {a b : E → ZMod 2} (h : G.syndrome a b = 0) :
    Commute (pauliOp a b) G.proj := by
  refine commute_involutionProj _ fun i => ?_
  have h' : a ⬝ᵥ G.z i + G.x i ⬝ᵥ b = 0 := by
    rw [add_comm]
    exact congrFun h i
  rw [commute_iff_eq, op, pauliOp_comm, h', AddChar.map_zero_eq_one, one_smul]

/-- A Pauli operator with a nonzero syndrome is zero between code states. -/
theorem proj_pauliOp_proj_of_syndrome_ne_zero {a b : E → ZMod 2} (h : G.syndrome a b ≠ 0) :
    G.proj * pauliOp a b * G.proj = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine involutionProj_mul_mul_eq_zero _ G.op_mul_self (i := i) ?_
  have h1 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
  have h' : a ⬝ᵥ G.z i + G.x i ⬝ᵥ b = 1 := by
    rw [add_comm]
    exact h1 _ hi
  rw [op, pauliOp_comm, h', binSign_one, neg_one_smul]

omit [Fintype κ] in
/-- A product of generators is a multiple of the Pauli operator of the summed strings. -/
private theorem exists_noncommProd_eq (s : Finset κ) :
    ∃ c : ℂ, c ≠ 0 ∧ s.noncommProd G.op (pairwise_commute_of_commute G.commute_op s)
      = c • pauliOp (∑ i ∈ s, G.x i) (∑ i ∈ s, G.z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [noncommProd_empty, sum_empty, sum_empty, one_smul, pauliOp, xOp_zero, zOp_zero, one_mul]
  | insert k s hk ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * binSign ((∑ i ∈ s, G.x i) ⬝ᵥ G.z k), mul_ne_zero hc fun h0 => by
      simpa [h0] using binSign_mul_self ((∑ i ∈ s, G.x i) ⬝ᵥ G.z k), ?_⟩
    rw [noncommProd_insert_of_notMem _ _ _ _ hk, h, sum_insert hk, sum_insert hk, mul_smul_comm,
      op, pauliOp_mul, smul_smul]

/-- A sum of generators is the identity on the code, up to a factor. -/
theorem proj_pauliOp_proj_of_spans {a b : E → ZMod 2} (h : G.Spans a b) :
    ∃ c : ℂ, G.proj * pauliOp a b * G.proj = c • G.proj := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨c, hc, h⟩ := G.exists_noncommProd_eq s
  have hP : G.proj * G.proj = G.proj := G.isStarProjection_proj.isIdempotentElem.eq
  refine ⟨c⁻¹, ?_⟩
  have h1 : pauliOp (∑ i ∈ s, G.x i) (∑ i ∈ s, G.z i) * G.proj = c⁻¹ • G.proj := by
    have h2 := noncommProd_mul_involutionProj G.commute_op G.op_mul_self s
      (pairwise_commute_of_commute G.commute_op s)
    rw [h, smul_mul_assoc] at h2
    change c • (_ * G.proj) = G.proj at h2
    conv_rhs => rw [← h2]
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [mul_assoc, h1, mul_smul_comm, hP]

/-- **The distance is a property of bit strings**: if every string on fewer than `d` qubits with
vanishing syndrome is a sum of generators, the code has the distance `d`. -/
theorem hasCodeDistance {d : ℕ}
    (h : ∀ S : Finset E, #S < d → ∀ a b : E → ZMod 2, VanishesOn a S → VanishesOn b S →
      G.syndrome a b = 0 → G.Spans a b) : HasCodeDistance G.proj d := by
  refine hasCodeDistance_of_pauli fun S hS a b ha hb => ?_
  by_cases hs : G.syndrome a b = 0
  · exact G.proj_pauliOp_proj_of_spans (h S hS a b ha hb hs)
  · exact ⟨0, by rw [G.proj_pauliOp_proj_of_syndrome_ne_zero hs, zero_smul]⟩

/-- **The dimension of the code** of `r` independent generators on `n` qubits is `2^(n - r)`. -/
theorem trace_proj (hG : G.Independent) :
    G.proj.trace = (2 : ℂ)⁻¹ ^ Fintype.card κ * 2 ^ Fintype.card E := by
  classical
  rw [proj, involutionProj_eq_sum G.commute_op, trace_smul, trace_sum, smul_eq_mul]
  congr 1
  rw [sum_eq_single_of_mem ∅ (empty_mem_powerset _)]
  · rw [noncommProd_empty, trace_one, Fintype.card_fun, ZMod.card]
    push_cast
    rfl
  · intro s _ hs
    obtain ⟨c, -, h⟩ := G.exists_noncommProd_eq s
    have h0 : ¬(∑ i ∈ s, G.x i = 0 ∧ ∑ i ∈ s, G.z i = 0) := fun h => hs (hG s h.1 h.2)
    rw [h, trace_smul, trace_pauliOp, ite_eq_right h0, smul_zero]

/-- The code of `r` independent generators on `n` qubits, the range of the projection, has the
dimension `2^(n - r)`. -/
theorem finrank_mul_two_pow (hG : G.Independent) :
    Module.finrank ℂ (LinearMap.range (Complex2.toHilbert G.proj).toLinearMap)
      * 2 ^ Fintype.card κ = 2 ^ Fintype.card E := by
  have h := finrank_range_eq_trace G.isStarProjection_proj.isIdempotentElem
  rw [G.trace_proj hG, inv_pow, inv_mul_eq_div,
    eq_div_iff (pow_ne_zero _ two_ne_zero)] at h
  exact_mod_cast h

/-- A code with independent generators is not zero. -/
theorem proj_ne_zero (hG : G.Independent) : G.proj ≠ 0 := by
  intro h
  have h1 := G.trace_proj hG
  rw [h, trace_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero two_ne_zero)) (pow_ne_zero _ two_ne_zero) h1.symm

/-- **Logical operators**: two strings with vanishing syndrome whose Pauli operators anticommute
both act on the stored state. -/
theorem proj_pauliOp_proj_ne_smul (hG : G.Independent) {a b a' b' : E → ZMod 2}
    (h : G.syndrome a b = 0) (h' : G.syndrome a' b' = 0) (hanti : a ⬝ᵥ b' + a' ⬝ᵥ b = 1)
    (c : ℂ) : G.proj * pauliOp a b * G.proj ≠ c • G.proj := by
  refine not_smul_of_anticommute G.isStarProjection_proj (G.proj_ne_zero hG)
    (G.commute_proj_of_syndrome_eq_zero h) (G.commute_proj_of_syndrome_eq_zero h')
    (pauliOp_mem_unitary _ _) (pauliOp_mem_unitary _ _) ?_ c
  rw [pauliOp_comm, hanti, binSign_one, neg_one_smul]

end PauliGenerators

end PhysicsMath.QuantumMechanics.QuantumCodes
