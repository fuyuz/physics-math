module

public import PhysicsMath.QuantumMechanics.QuantumCodes.CalderbankShorSteane

/-!
# Steane's code of seven qubits

Both parity checks are the matrix of Hamming's code, with the rows `0001111`, `0110011`, `1010101`.
The code stores one qubit in seven and has the distance three, so it corrects an arbitrary error on
one qubit.

## Physical assumptions
None beyond the postulates of quantum mechanics. The matrices describe the code (an input).

## Main definitions
- `hammingMatrix`, `steane`

## Main results
- `steane_finrank`: the code has the dimension two
- `steane_hasDistance`, `steane_not_hasCodeDistance`: the distance is exactly three
- `steane_exists_recovery`: every channel on any one qubit can be undone

## Not covered
Encoding circuits, faulty measurements and faulty gates.

## References
- A. M. Steane, *Error Correcting Codes in Quantum Theory*, Phys. Rev. Lett. **77**, 793 (1996),
  doi 10.1103/PhysRevLett.77.793
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.QuantumMechanics.QuantumCodes

open Mathematics ManyBody Channels CondensedMatter.ToricCode

/-- The parity check matrix of Hamming's code of length seven. -/
def hammingMatrix : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![0, 0, 0, 1, 1, 1, 1; 0, 1, 1, 0, 0, 1, 1; 1, 0, 1, 0, 1, 0, 1]

/-- **Steane's code**: `X` checks and `Z` checks given by Hamming's code. -/
def steane : Complex2 (Fin 3) (Fin 7) (Fin 3) where
  d1 := hammingMatrix
  d2 := hammingMatrixᵀ
  d1_mul_d2 := by decide

/-- A string with fewer than three ones that satisfies the parity checks vanishes. -/
private theorem hamming_weight : ∀ b : Fin 7 → ZMod 2, hammingMatrix *ᵥ b = 0 →
    #(univ.filter fun e => b e ≠ 0) < 3 → b = 0 := by
  decide +kernel

private theorem eq_zero_of_vanishesOn {S : Finset (Fin 7)} (hS : #S < 3) {b : Fin 7 → ZMod 2}
    (hb : VanishesOn b S) (h : hammingMatrix *ᵥ b = 0) : b = 0 := by
  refine hamming_weight b h (lt_of_le_of_lt (card_le_card fun e he => ?_) hS)
  by_contra heS
  exact (mem_filter.1 he).2 (hb e heS)

/-- **The distance of Steane's code is at least three.** -/
theorem steane_hasDistance : steane.HasDistance 3 := by
  intro S hS
  refine ⟨fun b hbS hb => ?_, fun a haS ha => ?_⟩
  · rw [eq_zero_of_vanishesOn hS hbS hb]
    exact zero_mem _
  · have h : hammingMatrix *ᵥ a = 0 := by
      rw [← vecMul_transpose]
      exact ha
    rw [eq_zero_of_vanishesOn hS haS h]
    exact zero_mem _

/-- The boundaries of Steane's code: eight strings. -/
private theorem steane_natCard_boundaries : Nat.card steane.boundaries = 8 := by
  have h : Function.Injective steane.d2.mulVecLin := by
    have : ∀ x y : Fin 3 → ZMod 2, hammingMatrixᵀ *ᵥ x = hammingMatrixᵀ *ᵥ y → x = y := by
      decide
    exact fun x y => this x y
  rw [Complex2.boundaries, ← Nat.card_congr (LinearEquiv.ofInjective _ h).toEquiv,
    Nat.card_eq_fintype_card]
  rfl

private theorem steane_natCard_range : Nat.card (LinearMap.range steane.d1.mulVecLin) = 8 := by
  have h : Function.Surjective steane.d1.mulVecLin := by
    have : ∀ y : Fin 3 → ZMod 2, ∃ x : Fin 7 → ZMod 2, hammingMatrix *ᵥ x = y := by decide
    exact this
  rw [LinearMap.range_eq_top.2 h, Nat.card_congr Submodule.topEquiv.toEquiv,
    Nat.card_eq_fintype_card]
  rfl

/-- **Steane's code stores one qubit.** -/
theorem steane_finrank : Module.finrank ℂ steane.groundSpace = 2 := by
  rw [steane.finrank_groundSpace]
  have h := steane.natCard_homology_mul
  rw [steane_natCard_range, steane_natCard_boundaries, Fintype.card_fin] at h
  omega

/-- The trace of the code projection is two. -/
theorem steane_trace : steane.groundProj.trace = 2 := by
  rw [trace_groundProj, ← steane.finrank_groundSpace, steane_finrank, Nat.cast_ofNat]

/-- **The distance of Steane's code is not more than three.** -/
theorem steane_not_hasCodeDistance : ¬ HasCodeDistance steane.groundProj 4 := by
  rw [hasCodeDistance_groundProj_iff]
  intro h
  have hb : VanishesOn (![1, 1, 1, 0, 0, 0, 0] : Fin 7 → ZMod 2) {0, 1, 2} := by
    unfold VanishesOn
    decide
  have hmem := (h {0, 1, 2} (by decide)).cycle _ hb (by
    change hammingMatrix *ᵥ _ = 0
    decide)
  have : ∀ x : Fin 3 → ZMod 2, hammingMatrixᵀ *ᵥ x ≠ ![1, 1, 1, 0, 0, 0, 0] := by decide
  obtain ⟨x, hx⟩ := hmem
  exact this x hx

/-- **Every error on one qubit can be corrected** by Steane's code. -/
theorem steane_exists_recovery :
    ∃ R : Channels.SuperOp (EuclideanSpace ℂ (Fin 7 → ZMod 2))
        (EuclideanSpace ℂ (Fin 7 → ZMod 2)),
      IsChannel R ∧ ∀ (q : Fin 7) (n : ℕ) (K : Fin n → QubitOp (Fin 7)),
        (∀ i, IsSupportedOn {q} (K i)) → ∑ i, (K i)ᴴ * K i = 1 →
        ∀ ρ, IsCodeState (Complex2.toHilbert steane.groundProj) ρ →
          R (krausMap (fun i => Complex2.toHilbert (K i)) ρ.op) = ρ.op :=
  exists_recovery_of_hasDistance steane steane_hasDistance

end PhysicsMath.QuantumMechanics.QuantumCodes
