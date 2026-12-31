module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.QuantumMechanics.Channels.ErrorCorrection

/-!
# The three-qubit bit-flip code

The code spanned by `|000⟩` and `|111⟩`. If with some probabilities nothing happens or exactly one
of the three qubits is flipped, the state of the code can be recovered. The basis of the three-qubit
space is labelled by the bit strings `Fin 3 → Fin 2`.

## Main results
- `knill_condition_bitFlip`: `P (E a)† (E b) P = δ_ab p_a P`
- `isCorrectable_bitFlip`: **a single bit flip can be corrected**, whatever its probabilities

## Not covered
Phase errors, which this code does not correct, and two or more flips. Shor's code, which corrects
every error on one qubit, is in `QuantumMechanics/QuantumCodes/Shor.lean`.

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §10.1.1
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace PhysicsMath.QuantumMechanics.Channels.BitFlipCode

/-- The bit strings of three qubits. -/
abbrev Bits := Fin 3 → Fin 2

/-- The Hilbert space of three qubits. -/
abbrev Qubits := EuclideanSpace ℂ Bits

/-- Which qubits the error `a` flips: none for `a = 0`, and the qubit `a - 1` otherwise. -/
def pattern : Fin 4 → Bits := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Flipping the bits where `pattern a` is `1`, as a permutation of the bit strings. -/
def flip (a : Fin 4) : Bits ≃ Bits := Equiv.addRight (pattern a)

/-- The error `a` as a unitary operator: `1`, `X₁`, `X₂` or `X₃`. -/
noncomputable def bitFlip (a : Fin 4) : Qubits ≃ₗᵢ[ℂ] Qubits :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (flip a)

/-- The strings of the code, `000` and `111`. -/
def IsCodeWord (s : Bits) : Prop := s = ![0, 0, 0] ∨ s = ![1, 1, 1]

instance : DecidablePred IsCodeWord := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The projection onto the code. -/
noncomputable def codeProj : Op Qubits :=
  Matrix.toEuclideanCLM (n := Bits) (𝕜 := ℂ)
    (Matrix.diagonal fun s => if IsCodeWord s then 1 else 0)

/-- The projection keeps the components of the code words. -/
theorem codeProj_apply (v : Qubits) (s : Bits) :
    codeProj v s = if IsCodeWord s then v s else 0 := by
  change Matrix.mulVec (Matrix.diagonal fun s => if IsCodeWord s then (1 : ℂ) else 0) v.ofLp s = _
  rw [Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- `codeProj` is an orthogonal projection. -/
theorem isStarProjection_codeProj : IsStarProjection codeProj := by
  refine IsStarProjection.map ⟨?_, ?_⟩ (Matrix.toEuclideanCLM (n := Bits) (𝕜 := ℂ))
  · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    split_ifs <;> simp
  · rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext s
    simp only [Pi.star_apply]
    split_ifs <;> simp

/-- The components after an error. -/
theorem bitFlip_apply (a : Fin 4) (v : Qubits) (s : Bits) :
    bitFlip a v s = v ((flip a).symm s) := by
  simp [bitFlip, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- Two different errors never turn a code word into the same string. -/
theorem not_isCodeWord_of_ne : ∀ (a b : Fin 4), a ≠ b → ∀ s : Bits, IsCodeWord s →
    ¬ IsCodeWord ((flip b).symm (flip a s)) := by
  decide

/-- The Kraus operators of the noise: the flip `a` happens with probability `p a`. -/
noncomputable def noise (p : Fin 4 → ℝ) (a : Fin 4) : Op Qubits :=
  (√(p a) : ℂ) • ((bitFlip a : Qubits ≃L[ℂ] Qubits) : Qubits →L[ℂ] Qubits)

/-- The noise is a channel when the probabilities add up to `1`. -/
theorem sum_noise (p : Fin 4 → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    ∑ a, (noise p a).adjoint ∘L noise p a = 1 := by
  have h : ∀ a, (noise p a).adjoint ∘L noise p a = (p a : ℂ) • (1 : Op Qubits) := fun a => by
    have hU : ((bitFlip a : Qubits ≃L[ℂ] Qubits) : Qubits →L[ℂ] Qubits).adjoint ∘L
        ((bitFlip a : Qubits ≃L[ℂ] Qubits) : Qubits →L[ℂ] Qubits) = 1 :=
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (bitFlip a).norm_map
    rw [noise, map_smulₛₗ, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hU,
      smul_smul, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp a)]
  simp only [h, ← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]

/-- **The Knill–Laflamme condition** for the bit-flip code: `P (E a)† (E b) P = δ_ab p_a P`. -/
theorem knill_condition_bitFlip (p : Fin 4 → ℝ) (hp : ∀ a, 0 ≤ p a) (a b : Fin 4) :
    codeProj * (noise p a).adjoint * noise p b * codeProj
      = (if a = b then (p a : ℂ) else 0) • codeProj := by
  have hsymm := isStarProjection_codeProj.isSelfAdjoint.isSymmetric
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  have h : ⟪w, (codeProj * (noise p a).adjoint * noise p b * codeProj) v⟫_ℂ
      = ⟪noise p a (codeProj w), noise p b (codeProj v)⟫_ℂ := by
    change ⟪w, codeProj ((noise p a).adjoint (noise p b (codeProj v)))⟫_ℂ = _
    have h1 := hsymm w ((noise p a).adjoint (noise p b (codeProj v)))
    simp only [ContinuousLinearMap.coe_coe] at h1
    rw [← h1, ContinuousLinearMap.adjoint_inner_right]
  rw [h]
  simp only [noise, _root_.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  change (√(p b) : ℂ) * ((√(p a) : ℂ) * ⟪bitFlip a (codeProj w), bitFlip b (codeProj v)⟫_ℂ) = _
  split_ifs with hab
  · subst hab
    have h2 := hsymm w (codeProj v)
    simp only [ContinuousLinearMap.coe_coe] at h2
    have h3 : codeProj (codeProj v) = codeProj v := by
      rw [← mul_apply_eq_comp, isStarProjection_codeProj.isIdempotentElem.eq]
    rw [(bitFlip a).inner_map_map, h2, h3, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hp a)]
  · have h0 : ⟪bitFlip a (codeProj w), bitFlip b (codeProj v)⟫_ℂ = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [bitFlip_apply, bitFlip_apply, codeProj_apply, codeProj_apply]
      by_cases hs : IsCodeWord ((flip a).symm s)
      · have := not_isCodeWord_of_ne a b hab _ hs
        rw [Equiv.apply_symm_apply] at this
        rw [ite_eq_right this, inner_zero_right]
      · rw [ite_eq_right hs, inner_zero_left]
    rw [h0, mul_zero, mul_zero, zero_mul]

/-- **The bit-flip code corrects a single flip**: for all probabilities `p` of no error and of the
flips of the three qubits there is a recovery channel. -/
theorem isCorrectable_bitFlip (p : Fin 4 → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    IsCorrectable codeProj (noise p) :=
  isCorrectable_of_knill_condition isStarProjection_codeProj
    (by rw [sum_noise p hp hsum, mul_one, isStarProjection_codeProj.isIdempotentElem.eq])
    (α := fun a b => if a = b then (p a : ℂ) else 0) (knill_condition_bitFlip p hp)

end PhysicsMath.QuantumMechanics.Channels.BitFlipCode
