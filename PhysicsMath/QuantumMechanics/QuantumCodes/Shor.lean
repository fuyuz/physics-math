module

public import PhysicsMath.QuantumMechanics.QuantumCodes.CalderbankShorSteane

/-!
# Shor's code of nine qubits

The qubits form three blocks of three. The `Z` checks compare neighbours in a block
(`Z₁Z₂`, `Z₂Z₃`, …) and the two `X` checks compare neighbouring blocks. The code stores one qubit
and has the distance three, so it corrects an arbitrary error on one qubit. It is **degenerate**:
the different errors `Z₁` and `Z₂` act on the code in the same way.

## Physical assumptions
None beyond the postulates of quantum mechanics. The matrices describe the code (an input).

## Main definitions
- `shor`

## Main results
- `shor_finrank`: the code has the dimension two
- `shor_hasDistance`, `shor_not_hasCodeDistance`: the distance is exactly three
- `shor_exists_recovery`: every channel on any one qubit can be undone
- `shor_degenerate`: `Z₁` and `Z₂` agree on the code

## Not covered
Encoding circuits, faulty measurements and faulty gates.

## References
- P. W. Shor, *Scheme for reducing decoherence in quantum computer memory*, Phys. Rev. A **52**,
  R2493 (1995), doi 10.1103/PhysRevA.52.R2493
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.QuantumMechanics.QuantumCodes

open Mathematics ManyBody Channels CondensedMatter.ToricCode

/-- The two `X` checks of Shor's code, each on two neighbouring blocks. -/
def shorX : Matrix (Fin 2) (Fin 9) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 1, 0, 0, 0; 0, 0, 0, 1, 1, 1, 1, 1, 1]

/-- The six `Z` checks of Shor's code (as columns), each on two neighbours of a block. -/
def shorZ : Matrix (Fin 9) (Fin 6) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0; 0, 0, 1, 1, 0, 0; 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 1]

/-- **Shor's code** of nine qubits. -/
def shor : Complex2 (Fin 2) (Fin 9) (Fin 6) where
  d1 := shorX
  d2 := shorZ
  d1_mul_d2 := by decide

/-- A closed chain on fewer than three qubits is a boundary. -/
private theorem shor_closed : ∀ b : Fin 9 → ZMod 2, shorX *ᵥ b = 0 →
    #(univ.filter fun e => b e ≠ 0) < 3 → ∃ f : Fin 6 → ZMod 2, shorZ *ᵥ f = b := by
  decide +kernel

/-- A closed dual chain on fewer than three qubits vanishes. -/
private theorem shor_coclosed : ∀ a : Fin 9 → ZMod 2, a ᵥ* shorZ = 0 →
    #(univ.filter fun e => a e ≠ 0) < 3 → a = 0 := by
  decide +kernel

private theorem card_support_lt {S : Finset (Fin 9)} (hS : #S < 3) {b : Fin 9 → ZMod 2}
    (hb : VanishesOn b S) : #(univ.filter fun e => b e ≠ 0) < 3 := by
  refine lt_of_le_of_lt (card_le_card fun e he => ?_) hS
  by_contra heS
  exact (mem_filter.1 he).2 (hb e heS)

/-- **The distance of Shor's code is at least three.** -/
theorem shor_hasDistance : shor.HasDistance 3 := by
  intro S hS
  refine ⟨fun b hbS hb => ?_, fun a haS ha => ?_⟩
  · exact shor_closed b hb (card_support_lt hS hbS)
  · rw [shor_coclosed a ha (card_support_lt hS haS)]
    exact zero_mem _

private theorem shor_natCard_boundaries : Nat.card shor.boundaries = 64 := by
  have h : Function.Injective shor.d2.mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 ?_
    have : ∀ x : Fin 6 → ZMod 2, shorZ *ᵥ x = 0 → x = 0 := by decide +kernel
    exact this
  rw [Complex2.boundaries, ← Nat.card_congr (LinearEquiv.ofInjective _ h).toEquiv,
    Nat.card_eq_fintype_card]
  rfl

private theorem shor_natCard_range : Nat.card (LinearMap.range shor.d1.mulVecLin) = 4 := by
  have h : Function.Surjective shor.d1.mulVecLin := by
    have : ∀ y : Fin 2 → ZMod 2, ∃ x : Fin 9 → ZMod 2, shorX *ᵥ x = y := by decide
    exact this
  rw [LinearMap.range_eq_top.2 h, Nat.card_congr Submodule.topEquiv.toEquiv,
    Nat.card_eq_fintype_card]
  rfl

/-- **Shor's code stores one qubit.** -/
theorem shor_finrank : Module.finrank ℂ shor.groundSpace = 2 := by
  rw [shor.finrank_groundSpace]
  have h := shor.natCard_homology_mul
  rw [shor_natCard_range, shor_natCard_boundaries, Fintype.card_fin] at h
  generalize Nat.card shor.Homology = n at h ⊢
  have h2 : (2 : ℕ) ^ 9 = 512 := by norm_num
  omega

/-- The trace of the code projection is two. -/
theorem shor_trace : shor.groundProj.trace = 2 := by
  rw [trace_groundProj, ← shor.finrank_groundSpace, shor_finrank, Nat.cast_ofNat]

/-- **The distance of Shor's code is not more than three**: a flip of one qubit in every block is
not an operator that the code can detect. -/
theorem shor_not_hasCodeDistance : ¬ HasCodeDistance shor.groundProj 4 := by
  rw [hasCodeDistance_groundProj_iff]
  intro h
  have hb : VanishesOn (![1, 0, 0, 1, 0, 0, 1, 0, 0] : Fin 9 → ZMod 2) {0, 3, 6} := by
    unfold VanishesOn
    decide
  have hmem := (h {0, 3, 6} (by decide)).cycle _ hb (by
    change shorX *ᵥ _ = 0
    decide)
  have : ∀ x : Fin 6 → ZMod 2, shorZ *ᵥ x ≠ ![1, 0, 0, 1, 0, 0, 1, 0, 0] := by decide
  obtain ⟨x, hx⟩ := hmem
  exact this x hx

/-- **Every error on one qubit can be corrected** by Shor's code. -/
theorem shor_exists_recovery :
    ∃ R : Channels.SuperOp (EuclideanSpace ℂ (Fin 9 → ZMod 2))
        (EuclideanSpace ℂ (Fin 9 → ZMod 2)),
      IsChannel R ∧ ∀ (q : Fin 9) (n : ℕ) (K : Fin n → QubitOp (Fin 9)),
        (∀ i, IsSupportedOn {q} (K i)) → ∑ i, (K i)ᴴ * K i = 1 →
        ∀ ρ, IsCodeState (Complex2.toHilbert shor.groundProj) ρ →
          R (krausMap (fun i => Complex2.toHilbert (K i)) ρ.op) = ρ.op :=
  exists_recovery_of_hasDistance shor shor_hasDistance

/-- **Shor's code is degenerate**: the phase flips of the first and of the second qubit are
different operators, but they act on the code in the same way. -/
theorem shor_degenerate :
    zOp (Pi.single (0 : Fin 9) 1) ≠ zOp (Pi.single (1 : Fin 9) 1) ∧
      zOp (Pi.single (0 : Fin 9) 1) * shor.groundProj
        = zOp (Pi.single (1 : Fin 9) 1) * shor.groundProj := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := congrFun (congrFun h (Pi.single 0 1)) (Pi.single 0 1)
    have h2 : (Pi.single (0 : Fin 9) 1 : Fin 9 → ZMod 2) ⬝ᵥ Pi.single 0 1 = 1 := by decide
    have h3 : (Pi.single (1 : Fin 9) 1 : Fin 9 → ZMod 2) ⬝ᵥ Pi.single 0 1 = 0 := by decide
    rw [zOp, zOp, diagonal_apply_eq, diagonal_apply_eq, h2, h3, binSign_one,
      AddChar.map_zero_eq_one] at h1
    norm_num at h1
  · have h : (Pi.single (0 : Fin 9) 1 : Fin 9 → ZMod 2)
        = Pi.single 1 1 + shor.d2 *ᵥ Pi.single 0 1 := by
      change _ = Pi.single 1 1 + shorZ *ᵥ Pi.single 0 1
      decide
    rw [h, ← zOp_mul, mul_assoc, shor.zOp_mul_groundProj]

end PhysicsMath.QuantumMechanics.QuantumCodes
