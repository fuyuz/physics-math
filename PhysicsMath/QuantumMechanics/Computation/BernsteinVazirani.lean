module

public import PhysicsMath.Mathematics.BinaryCharacters
public import PhysicsMath.QuantumMechanics.Computation.Register

/-!
# One question instead of many

The algorithms of Deutsch and Jozsa and of Bernstein and Vazirani. The register has the basis
states `x : Fin n → ZMod 2` of `n` qubits. The Hadamard transform `H` is applied to the state `|0⟩`,
then the oracle `|x⟩ ↦ (-1)^(f x) |x⟩` of a function `f` once, then `H` again, and the register is
measured. For `f x = s · x` the outcome is `s` with certainty. A classical procedure that asks for
values of `s · x` needs at least `n` questions, however it chooses them.

## Physical assumptions
None beyond the postulates of quantum mechanics. That `f` can be called as the unitary operator
`phaseOracle f` is an input that describes the system.

## Main definitions
- `hadamardUnitary n`, `phaseOracle f`, `oneQueryState f`
- `classicalAnswers`: the answers to a sequence of questions that are chosen one after the other

## Main results
- `hadamardUnitary_hadamardUnitary`: the Hadamard transform is its own inverse
- `born_oneQueryState_dotProduct`: **Bernstein–Vazirani**: the outcome is `s` with certainty
- `born_oneQueryState_constant`, `born_oneQueryState_balanced`: **Deutsch–Jozsa**: the outcome `0`
  has the probability one for a constant `f` and zero for a balanced one
- `exists_ne_classicalAnswers_eq`: fewer than `n` classical questions cannot determine `s`

## Not covered
Randomized classical procedures, and the number of elementary gates.

## References
- D. Deutsch, R. Jozsa, *Rapid solution of problems by quantum computation*, Proc. R. Soc. Lond. A
  439, 553 (1992), doi 10.1098/rspa.1992.0167
- E. Bernstein, U. Vazirani, *Quantum Complexity Theory*, SIAM J. Comput. 26, 1411 (1997),
  doi 10.1137/S0097539796300921
- R. Cleve, A. Ekert, C. Macchiavello, M. Mosca, *Quantum algorithms revisited*, Proc. R. Soc.
  Lond. A 454, 339 (1998), doi 10.1098/rspa.1998.0164
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Computation

open Foundations Mathematics

variable {n : ℕ}

/-- The image `2^(-n/2) ∑ y, (-1)^(x·y) |y⟩` of the basis state `x`. -/
noncomputable def hadamardVec (x : Fin n → ZMod 2) : EuclideanSpace ℂ (Fin n → ZMod 2) :=
  WithLp.toLp 2 fun y => ((√(2 ^ n))⁻¹ : ℝ) * signChar (x ⬝ᵥ y)

/-- The sum of `(-1)^(x·z) (-1)^(x'·z)` over `z`, with the normalization. -/
theorem sum_hadamard_mul (x x' : Fin n → ZMod 2) :
    ∑ z, (((√(2 ^ n))⁻¹ : ℝ) * signChar (x ⬝ᵥ z)) * (((√(2 ^ n))⁻¹ : ℝ) * signChar (x' ⬝ᵥ z))
      = if x = x' then 1 else 0 := by
  have hs : (((√(2 ^ n))⁻¹ : ℝ) : ℂ) * (((√(2 ^ n))⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ n)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have h : ∀ z, (((√(2 ^ n))⁻¹ : ℝ) * signChar (x ⬝ᵥ z))
      * (((√(2 ^ n))⁻¹ : ℝ) * signChar (x' ⬝ᵥ z))
      = ((2 : ℂ) ^ n)⁻¹ * signChar ((x + x') ⬝ᵥ z) := fun z => by
    rw [mul_mul_mul_comm, hs, add_dotProduct, AddChar.map_add_eq_mul]
  have hchar : x + x' = 0 ↔ x = x' := by
    have hne : -x' = x' := funext fun i => ZMod.neg_eq_self_mod_two _
    rw [add_eq_zero_iff_eq_neg, hne]
  rw [Finset.sum_congr rfl fun z _ => h z, ← Finset.mul_sum, sum_signChar_dotProduct,
    Fintype.card_fin]
  by_cases hx : x = x'
  · rw [ite_eq_left (hchar.mpr hx), ite_eq_left hx, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
  · rw [ite_eq_right (mt hchar.mp hx), ite_eq_right hx, mul_zero]

/-- The vectors `H |x⟩` are orthonormal. -/
theorem orthonormal_hadamardVec : Orthonormal ℂ (hadamardVec (n := n)) := by
  rw [orthonormal_iff_ite]
  intro x x'
  rw [hadamardVec, hadamardVec, inner_toLp_toLp]
  simp only [map_mul, Complex.conj_ofReal, conj_signChar]
  exact sum_hadamard_mul x x'

variable (n) in
/-- The Hadamard transform of `n` qubits. -/
noncomputable def hadamardUnitary :
    EuclideanSpace ℂ (Fin n → ZMod 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2) :=
  unitaryOfOrthonormal hadamardVec orthonormal_hadamardVec

/-- The components of `H ψ`. -/
theorem hadamardUnitary_apply (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    hadamardUnitary n ψ y = ∑ x, ψ x * (((√(2 ^ n))⁻¹ : ℝ) * signChar (x ⬝ᵥ y)) := by
  rw [hadamardUnitary, unitaryOfOrthonormal_apply_apply]
  rfl

/-- `H |x⟩ = 2^(-n/2) ∑ y, (-1)^(x·y) |y⟩`. -/
theorem hadamardUnitary_single (x : Fin n → ZMod 2) :
    hadamardUnitary n (EuclideanSpace.single x 1) = hadamardVec x :=
  unitaryOfOrthonormal_single _ _

/-- **The Hadamard transform is its own inverse.** -/
theorem hadamardUnitary_hadamardUnitary (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) :
    hadamardUnitary n (hadamardUnitary n ψ) = ψ := by
  ext z
  simp only [hadamardUnitary_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ x, ∑ y, ψ x * (((√(2 ^ n))⁻¹ : ℝ) * signChar (x ⬝ᵥ y))
      * (((√(2 ^ n))⁻¹ : ℝ) * signChar (y ⬝ᵥ z)) = ψ x * if x = z then 1 else 0 := fun x => by
    rw [← sum_hadamard_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [dotProduct_comm y z, mul_assoc]
  rw [Finset.sum_congr rfl fun x _ => h x]
  simp

/-- The oracle of `f`: `|x⟩ ↦ (-1)^(f x) |x⟩`. -/
noncomputable def phaseOracle (f : (Fin n → ZMod 2) → ZMod 2) :
    EuclideanSpace ℂ (Fin n → ZMod 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2) :=
  diagonalUnitary (fun x => signChar (f x)) fun _ => norm_signChar _

/-- The state `H O_f H |0⟩` of the computation with one call of the oracle. -/
noncomputable def oneQueryState (f : (Fin n → ZMod 2) → ZMod 2) :
    State (EuclideanSpace ℂ (Fin n → ZMod 2)) :=
  ⟨hadamardUnitary n (phaseOracle f (hadamardUnitary n (EuclideanSpace.single 0 1))), by simp⟩

/-- The components of the final state: `2^(-n) ∑ x, (-1)^(f x) (-1)^(x·y)`. -/
theorem oneQueryState_apply (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    (oneQueryState f).vec y
      = ∑ x, (((√(2 ^ n))⁻¹ : ℝ) * signChar (f x))
          * (((√(2 ^ n))⁻¹ : ℝ) * signChar (x ⬝ᵥ y)) := by
  change hadamardUnitary n _ y = _
  rw [hadamardUnitary_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [phaseOracle, diagonalUnitary_apply, hadamardUnitary_single]
  simp only [hadamardVec, zero_dotProduct, AddChar.map_zero_eq_one, mul_one]
  rw [mul_comm (signChar (f x))]

/-- **Bernstein–Vazirani**: for `f x = s · x` one call of the oracle gives `s` with certainty. -/
theorem born_oneQueryState_dotProduct (s : Fin n → ZMod 2) {p : (Fin n → ZMod 2) → ℝ}
    (hp : IsBornDistribution (readRegister id) (oneQueryState (s ⬝ᵥ ·)) p)
    (y : Fin n → ZMod 2) : p y = if y = s then 1 else 0 := by
  have h : (oneQueryState (s ⬝ᵥ ·)).vec y = if s = y then 1 else 0 := by
    rw [oneQueryState_apply, ← sum_hadamard_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [dotProduct_comm y x]
  rw [hp.computational_apply, h]
  by_cases hy : y = s
  · simp [hy]
  · simp [hy, Ne.symm hy]

/-- The amplitude of the outcome `0` is the mean of `(-1)^(f x)`. -/
theorem oneQueryState_apply_zero (f : (Fin n → ZMod 2) → ZMod 2) :
    (oneQueryState f).vec 0 = ((2 : ℂ) ^ n)⁻¹ * ∑ x, signChar (f x) := by
  have hs : (((√(2 ^ n))⁻¹ : ℝ) : ℂ) * (((√(2 ^ n))⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ n)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  rw [oneQueryState_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dotProduct_zero, AddChar.map_zero_eq_one, mul_one, mul_right_comm, hs]

/-- **Deutsch–Jozsa**, constant case: the outcome `0` is certain. -/
theorem born_oneQueryState_constant {f : (Fin n → ZMod 2) → ZMod 2} (c : ZMod 2)
    (hf : ∀ x, f x = c) {p : (Fin n → ZMod 2) → ℝ}
    (hp : IsBornDistribution (readRegister id) (oneQueryState f) p) : p 0 = 1 := by
  rw [hp.computational_apply, oneQueryState_apply_zero]
  simp [hf]

/-- **Deutsch–Jozsa**, balanced case: if `f` takes both values equally often, the outcome `0` does
not occur. -/
theorem born_oneQueryState_balanced {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : (Finset.univ.filter fun x => f x = 0).card
      = (Finset.univ.filter fun x => f x ≠ 0).card) {p : (Fin n → ZMod 2) → ℝ}
    (hp : IsBornDistribution (readRegister id) (oneQueryState f) p) : p 0 = 0 := by
  have h : ∑ x, signChar (f x) = 0 := by
    simp only [signChar_apply, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hf]
    ring
  rw [hp.computational_apply, oneQueryState_apply_zero, h]
  simp

/-- The answers `s · x` to the first `k` questions, where the question number `j` is chosen by
`question j` from the earlier answers. -/
def classicalAnswers (question : (j : ℕ) → (Fin j → ZMod 2) → Fin n → ZMod 2)
    (s : Fin n → ZMod 2) : (k : ℕ) → Fin k → ZMod 2
  | 0 => Fin.elim0
  | k + 1 => Fin.snoc (classicalAnswers question s k)
      (s ⬝ᵥ question k (classicalAnswers question s k))

/-- **Classically `n` questions are needed**: with fewer than `n` questions, chosen one after the
other depending on the answers, two different strings `s` give the same answers. -/
theorem exists_ne_classicalAnswers_eq
    (question : (j : ℕ) → (Fin j → ZMod 2) → Fin n → ZMod 2) {q : ℕ} (hq : q < n) :
    ∃ s s' : Fin n → ZMod 2,
      s ≠ s' ∧ classicalAnswers question s q = classicalAnswers question s' q := by
  refine Fintype.exists_ne_map_eq_of_card_lt (fun s => classicalAnswers question s q) ?_
  simpa using Nat.pow_lt_pow_right one_lt_two hq

end PhysicsMath.QuantumMechanics.Computation
