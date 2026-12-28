module

public import PhysicsMath.Mathematics.Pfaffian
public import PhysicsMath.StatisticalMechanics.QuantumTransport.WavePackets

/-!
# Conduction without backscattering

A conductor has the same number `n` of channels at each of two ends. The incoming amplitudes `a`
and the outgoing amplitudes `b` are related by the unitary scattering matrix, `b = S a`. Time
reversal with `Θ² = -1` takes the wave with the amplitudes `(a, b)` into the one with `(b̄, -ā)`,
in a suitable choice of the phases of the channels. That this is again a solution means
`Sᵀ = -S`. Then the reflection matrix is antisymmetric, so for an **odd** number of channels it
has a kernel: one channel is transmitted perfectly, whatever the disorder, and the conductance is
at least `e²/h` (Ando and Suzuura). This is the situation at the edge of a quantum spin Hall
insulator, where `n = 1`. For even `n` there is no such protection.

## Physical assumptions
Coherent elastic scattering of non-interacting electrons with the unitary matrix `S`, and time
reversal symmetry with `Θ² = -1`, which acts on the channel amplitudes by `(a, b) ↦ (b̄, -ā)`.
These describe the system.

## Main definitions
- `IsTimeReversalScattering S`: with `b = S a`, also the time-reversed wave solves the scattering
  problem

## Main results
- `isTimeReversalScattering_iff`: this means `Sᵀ = -S`
- `det_reflection_eq_zero`: for an odd number of channels `det r = 0`
- `exists_perfectly_transmitted`: **one channel is transmitted perfectly**
- `one_le_trace_transmission`: `tr t†t ≥ 1`
- `one_le_sum_transmission`: the same for the transmission probabilities of a `ScatteringSystem`
- `exists_timeReversal_without_transmission`: for every even `n` there is such an `S` with `t = 0`

## Not covered
Interactions and inelastic scattering, which remove the protection; magnetic fields; the
localization of long wires with an even number of channels.

## References
- T. Ando, H. Suzuura, *Presence of perfectly conducting channel in metallic carbon nanotubes*,
  J. Phys. Soc. Jpn. **71**, 2753 (2002)
- C. Wu, B. A. Bernevig, S.-C. Zhang, *Helical liquid and the edge of quantum spin Hall
  systems*, Phys. Rev. Lett. **96**, 106401 (2006)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.TimeReversal

open Matrix Finset
open PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.QuantumTransport

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `S` is **compatible with time reversal**: if the wave with the incoming amplitudes `a` and
the outgoing ones `b = S a` solves the scattering problem, so does the time-reversed wave, with
the incoming amplitudes `b̄` and the outgoing ones `-ā`. -/
def IsTimeReversalScattering (S : Matrix κ κ ℂ) : Prop := ∀ a, S *ᵥ star (S *ᵥ a) = -star a

/-- **Time reversal means `Sᵀ = -S`** for a unitary scattering matrix. -/
theorem isTimeReversalScattering_iff {S : Matrix κ κ ℂ} (hS : Sᴴ * S = 1) :
    IsTimeReversalScattering S ↔ Sᵀ = -S := by
  have h1 : ∀ a, star (S *ᵥ a) = Sᴴᵀ *ᵥ star a := fun a => by
    rw [star_mulVec, ← mulVec_transpose]
  have h2 : IsTimeReversalScattering S ↔ S * Sᴴᵀ = -1 := by
    constructor
    · intro h
      refine ext_iff_mulVec.2 fun v => ?_
      have hv := h (star v)
      rw [h1, star_star, mulVec_mulVec] at hv
      rw [neg_mulVec, one_mulVec]
      exact hv
    · intro h a
      rw [h1, mulVec_mulVec, h, neg_mulVec, one_mulVec]
  have hc : Sᴴᵀ * Sᵀ = 1 := by rw [← transpose_mul, mul_eq_one_comm.1 hS, transpose_one]
  have hc' : Sᵀ * Sᴴᵀ = 1 := mul_eq_one_comm.1 hc
  rw [h2]
  constructor
  · intro h
    calc Sᵀ = -(S * Sᴴᵀ) * Sᵀ := by rw [h, neg_neg, Matrix.one_mul]
      _ = -S := by rw [Matrix.neg_mul, Matrix.mul_assoc, hc, Matrix.mul_one]
  · intro h
    have : S = -Sᵀ := by rw [h, neg_neg]
    conv_lhs => arg 1; rw [this]
    rw [Matrix.neg_mul, hc']

variable {ν : Type*} [Fintype ν] [DecidableEq ν] {S : Matrix (ν ⊕ ν) (ν ⊕ ν) ℂ}

omit [Fintype ν] [DecidableEq ν] in
/-- The reflection matrix `r` at one end is antisymmetric. -/
theorem transpose_reflection (h : Sᵀ = -S) : S.toBlocks₁₁ᵀ = -S.toBlocks₁₁ := by
  ext i j
  exact congrFun (congrFun h (Sum.inl i)) (Sum.inl j)

/-- **For an odd number of channels the reflection matrix is singular.** -/
theorem det_reflection_eq_zero (h : Sᵀ = -S) (hν : Odd (Fintype.card ν)) :
    S.toBlocks₁₁.det = 0 := by
  have hd := congrArg det (transpose_reflection h)
  rw [det_transpose, det_neg, hν.neg_one_pow, neg_one_mul] at hd
  exact CharZero.eq_neg_self_iff.1 hd

/-- Unitarity: `|r v|² + |t v|² = |v|²`. -/
theorem sum_normSq_reflection_add_transmission (hS : Sᴴ * S = 1) (v : ν → ℂ) :
    ∑ i, Complex.normSq ((S.toBlocks₁₁ *ᵥ v) i)
      + ∑ i, Complex.normSq ((S.toBlocks₂₁ *ᵥ v) i) = ∑ i, Complex.normSq (v i) := by
  have hn : ∀ {m : Type _} [Fintype m] (u : m → ℂ),
      ((∑ i, Complex.normSq (u i) : ℝ) : ℂ) = star u ⬝ᵥ u := fun u => by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => Complex.normSq_eq_conj_mul_self
  set w : ν ⊕ ν → ℂ := Sum.elim v 0 with hw
  have h1 : star (S *ᵥ w) ⬝ᵥ (S *ᵥ w) = star w ⬝ᵥ w := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hS, one_mulVec]
  have h2 : S *ᵥ w = Sum.elim (S.toBlocks₁₁ *ᵥ v) (S.toBlocks₂₁ *ᵥ v) := by
    conv_lhs => rw [← fromBlocks_toBlocks S]
    rw [fromBlocks_mulVec, hw]
    simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, hn, hn, hn]
  have h3 : ∀ x y : ν → ℂ, star (Sum.elim x y) ⬝ᵥ Sum.elim x y
      = star x ⬝ᵥ x + star y ⬝ᵥ y := by
    intro x y
    simp [dotProduct, Fintype.sum_sum_type]
  rw [h2, h3, hw, h3] at h1
  simpa using h1

/-- **One channel is transmitted perfectly**: for an odd number of channels there is a
superposition of the incoming channels that is not reflected at all. -/
theorem exists_perfectly_transmitted (hS : Sᴴ * S = 1) (h : Sᵀ = -S)
    (hν : Odd (Fintype.card ν)) :
    ∃ v : ν → ℂ, v ≠ 0 ∧ S.toBlocks₁₁ *ᵥ v = 0
      ∧ ∑ i, Complex.normSq ((S.toBlocks₂₁ *ᵥ v) i) = ∑ i, Complex.normSq (v i) := by
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 (det_reflection_eq_zero h hν)
  refine ⟨v, hv0, hv, ?_⟩
  have := sum_normSq_reflection_add_transmission hS v
  simpa [hv] using this

/-- **The conductance is at least one quantum**: `tr t†t = ∑_{ij} |t_{ij}|² ≥ 1` for an odd
number of channels, however strong the disorder. -/
theorem one_le_sum_normSq_transmission (hS : Sᴴ * S = 1) (h : Sᵀ = -S)
    (hν : Odd (Fintype.card ν)) :
    1 ≤ ∑ i, ∑ j, Complex.normSq (S.toBlocks₂₁ i j) := by
  obtain ⟨v, hv0, -, ht⟩ := exists_perfectly_transmitted hS h hν
  set t := S.toBlocks₂₁
  have hpos : 0 < ∑ j, Complex.normSq (v j) := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
    exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨j, mem_univ j, Complex.normSq_pos.2 hj⟩
  have hCS : ∀ i, Complex.normSq ((t *ᵥ v) i)
      ≤ (∑ j, Complex.normSq (t i j)) * ∑ j, Complex.normSq (v j) := by
    intro i
    simp only [Complex.normSq_eq_norm_sq]
    have h1 : ‖(t *ᵥ v) i‖ ≤ ∑ j, ‖t i j‖ * ‖v j‖ :=
      (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ => norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
  have := (sum_le_sum fun i (_ : i ∈ univ) => hCS i)
  rw [ht, ← sum_mul] at this
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hpos

/-- The same, written as a trace: **`tr t†t ≥ 1`**. -/
theorem one_le_trace_transmission (hS : Sᴴ * S = 1) (h : Sᵀ = -S)
    (hν : Odd (Fintype.card ν)) :
    1 ≤ (S.toBlocks₂₁ᴴ * S.toBlocks₂₁).trace.re := by
  have e : (S.toBlocks₂₁ᴴ * S.toBlocks₂₁).trace
      = ((∑ i, ∑ j, Complex.normSq (S.toBlocks₂₁ i j) : ℝ) : ℂ) := by
    rw [sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [e, Complex.ofReal_re]
  exact one_le_sum_normSq_transmission hS h hν

/-- **A conductor with time reversal symmetry and an odd number of channels** conducts: the total
transmission probability from the left leads to the right ones is at least `1`, at every energy.
-/
theorem one_le_sum_transmission (X : ScatteringSystem (ν ⊕ ν)) (E : ℝ)
    (h : IsTimeReversalScattering (X.S E)) (hν : Odd (Fintype.card ν)) :
    1 ≤ ∑ j, ∑ k, X.transmission (Sum.inr j) (Sum.inl k) E := by
  have hS : (X.S E)ᴴ * X.S E = 1 := mul_eq_one_comm.1 (X.unitary E)
  exact one_le_sum_normSq_transmission hS ((isTimeReversalScattering_iff hS).1 h) hν

/-- **An even number of channels is not protected**: there is a scattering matrix with time
reversal symmetry that transmits nothing. -/
theorem exists_timeReversal_without_transmission (hν : Even (Fintype.card ν)) :
    ∃ S : Matrix (ν ⊕ ν) (ν ⊕ ν) ℂ,
      Sᴴ * S = 1 ∧ IsTimeReversalScattering S ∧ S.toBlocks₂₁ = 0 := by
  obtain ⟨m, hm⟩ := hν
  have hc : Fintype.card ν = Fintype.card (Fin m × Fin 2) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm, mul_two]
  set e := Fintype.equivOfCardEq hc
  set J : Matrix ν ν ℂ := (standardSymplectic ℂ m).submatrix e e with hJ
  have hJt : Jᵀ = -J := by
    rw [hJ, transpose_submatrix, transpose_standardSymplectic]
    rfl
  have hJr : Jᴴ = -J := by
    have hr : (standardSymplectic ℂ m).map (starRingEnd ℂ) = standardSymplectic ℂ m := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [map_apply, standardSymplectic, of_apply]
      split_ifs
      · fin_cases a <;> fin_cases b <;> simp
      · simp
    have : Jᴴ = (Jᵀ).map (starRingEnd ℂ) := rfl
    rw [this, hJt, hJ]
    ext i j
    simpa using congrFun (congrFun hr (e i)) (e j)
  have hJu : Jᴴ * J = 1 := by
    rw [hJr, hJ]
    have h := standardSymplectic_mul_neg (K := ℂ) (r := m)
    rw [Matrix.mul_neg] at h
    change (-(standardSymplectic ℂ m).submatrix e e) * (standardSymplectic ℂ m).submatrix e e = 1
    rw [Matrix.neg_mul, submatrix_mul_equiv, ← submatrix_one_equiv e, ← h]
    rfl
  set S : Matrix (ν ⊕ ν) (ν ⊕ ν) ℂ := fromBlocks J 0 0 J with hSdef
  have hS : Sᴴ * S = 1 := by
    rw [hSdef, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [hJu]
  refine ⟨S, hS, (isTimeReversalScattering_iff hS).2 ?_, toBlocks_fromBlocks₂₁ _ _ _ _⟩
  rw [hSdef, fromBlocks_transpose, hJt, fromBlocks_neg]
  simp

end PhysicsMath.QuantumMechanics.TimeReversal
