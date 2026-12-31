module

public import PhysicsMath.QuantumMechanics.QuantumCodes.Stabilizer

/-!
# The code of five qubits

The stabilizer code with the generators `XZZXI`, `IXZZX`, `XIXZZ`, `ZXIXZ` stores one qubit in
five. Its distance is three, so it corrects an arbitrary error on one qubit.

## Physical assumptions
None beyond the postulates of quantum mechanics. The generators describe the code (an input).

## Main definitions
- `fiveQubit`: the generators

## Main results
- `fiveQubit_trace`, `fiveQubit_finrank`: the code has the dimension two
- `fiveQubit_hasCodeDistance`, `fiveQubit_not_hasCodeDistance`: the distance is exactly three
- `fiveQubit_exists_recovery`: every channel on any one qubit can be undone by one recovery

## Not covered
Encoding circuits, faulty measurements and faulty gates.

## References
- R. Laflamme, C. Miquel, J. P. Paz, W. H. Zurek, *Perfect Quantum Error Correcting Code*, Phys.
  Rev. Lett. **77**, 198 (1996), doi 10.1103/PhysRevLett.77.198
- D. Gottesman, *Class of quantum error-correcting codes saturating the quantum Hamming bound*,
  Phys. Rev. A **54**, 1862 (1996), doi 10.1103/PhysRevA.54.1862
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.QuantumMechanics.QuantumCodes

open Mathematics ManyBody Channels CondensedMatter.ToricCode

/-- The generators `XZZXI`, `IXZZX`, `XIXZZ`, `ZXIXZ` of the code of five qubits. -/
def fiveQubit : PauliGenerators (Fin 5) (Fin 4) where
  x := ![![1, 0, 0, 1, 0], ![0, 1, 0, 0, 1], ![1, 0, 1, 0, 0], ![0, 1, 0, 1, 0]]
  z := ![![0, 1, 1, 0, 0], ![0, 0, 1, 1, 0], ![0, 0, 0, 1, 1], ![1, 0, 0, 0, 1]]
  hermitian := by decide
  commute := by decide

theorem fiveQubit_independent : fiveQubit.Independent := by
  unfold PauliGenerators.Independent
  decide

/-- The trace of the code projection is two. -/
theorem fiveQubit_trace : fiveQubit.proj.trace = 2 := by
  rw [fiveQubit.trace_proj fiveQubit_independent]
  norm_num

/-- **The code of five qubits stores one qubit.** -/
theorem fiveQubit_finrank : Module.finrank ℂ (LinearMap.range
    (Complex2.toHilbert fiveQubit.proj).toLinearMap) = 2 := by
  have h := finrank_range_eq_trace fiveQubit.isStarProjection_proj.isIdempotentElem
  rw [fiveQubit_trace] at h
  exact_mod_cast h

/-- A Pauli operator on at most two qubits with vanishing syndrome is the identity. -/
private theorem fiveQubit_syndrome_two : ∀ i j : Fin 5, ∀ x z x' z' : ZMod 2,
    fiveQubit.syndrome (Pi.single i x + Pi.single j x') (Pi.single i z + Pi.single j z') = 0 →
      (Pi.single i x + Pi.single j x' : Fin 5 → ZMod 2) = 0
        ∧ (Pi.single i z + Pi.single j z' : Fin 5 → ZMod 2) = 0 := by
  unfold PauliGenerators.syndrome
  decide

/-- **The syndromes of the errors on at most two qubits are not zero.** -/
theorem fiveQubit_eq_zero_of_syndrome {S : Finset (Fin 5)} (hS : #S < 3) {a b : Fin 5 → ZMod 2}
    (ha : VanishesOn a S) (hb : VanishesOn b S) (h : fiveQubit.syndrome a b = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨q, r, ha', hb'⟩ := exists_two_singles hS ha hb
  rw [ha', hb'] at h ⊢
  exact fiveQubit_syndrome_two _ _ _ _ _ _ h

/-- **The distance is at least three.** -/
theorem fiveQubit_hasCodeDistance : HasCodeDistance fiveQubit.proj 3 :=
  fiveQubit.hasCodeDistance fun _ hS a b ha hb h => by
    obtain ⟨rfl, rfl⟩ := fiveQubit_eq_zero_of_syndrome hS ha hb h
    exact ⟨∅, by rw [sum_empty], by rw [sum_empty]⟩

/-- **The distance is not more than three**: the operator `IIXYX` on three qubits is not a number
on the code. -/
theorem fiveQubit_not_hasCodeDistance : ¬ HasCodeDistance fiveQubit.proj 4 := by
  intro h
  have ha : VanishesOn (![0, 0, 1, 1, 1] : Fin 5 → ZMod 2) {2, 3, 4} := by
    unfold VanishesOn
    decide
  have hb : VanishesOn (![0, 0, 0, 1, 0] : Fin 5 → ZMod 2) {2, 3, 4} := by
    unfold VanishesOn
    decide
  obtain ⟨c, hc⟩ := h {2, 3, 4} (by decide) _ (isSupportedOn_pauliOp ha hb)
  refine fiveQubit.proj_pauliOp_proj_ne_smul fiveQubit_independent
    (a' := ![0, 0, 1, 0, 1]) (b' := ![0, 0, 1, 1, 1]) ?_ ?_ (by decide) c hc
  all_goals
    unfold PauliGenerators.syndrome
    decide

/-- **Every error on one qubit can be corrected**: one recovery restores every code state after any
channel on any one of the five qubits. -/
theorem fiveQubit_exists_recovery :
    ∃ R : Channels.SuperOp (EuclideanSpace ℂ (Fin 5 → ZMod 2))
        (EuclideanSpace ℂ (Fin 5 → ZMod 2)),
      IsChannel R ∧ ∀ (q : Fin 5) (n : ℕ) (K : Fin n → QubitOp (Fin 5)),
        (∀ i, IsSupportedOn {q} (K i)) → ∑ i, (K i)ᴴ * K i = 1 →
        ∀ ρ, IsCodeState (Complex2.toHilbert fiveQubit.proj) ρ →
          R (krausMap (fun i => Complex2.toHilbert (K i)) ρ.op) = ρ.op :=
  fiveQubit_hasCodeDistance.exists_recovery_one_qubit fiveQubit.isStarProjection_proj

end PhysicsMath.QuantumMechanics.QuantumCodes
