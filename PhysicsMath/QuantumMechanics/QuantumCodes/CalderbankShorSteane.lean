module

public import PhysicsMath.QuantumMechanics.QuantumCodes.Basic

/-!
# Codes from two classical codes

A code of Calderbank, Shor and Steane takes two parity check matrices `d1` and `d2ᵀ` over
`ZMod 2` with `d1 * d2 = 0`: the generators are `X` on the support of each row of `d1` and `Z` on
the support of each column of `d2`. This is the same as a complex `Complex2`, and the code is the
ground space of the toric code on it. So its dimension is the number of homology classes, and its
distance is decided by closed chains that are not boundaries.

## Physical assumptions
None beyond the postulates of quantum mechanics. The matrices describe the code (inputs).

## Main results
- `hasCodeDistance_groundProj_iff`: the distance of the code is that of the complex
- `trace_groundProj`: the dimension is the number of homology classes
- `exists_recovery_of_hasDistance`: every channel on any one qubit can be undone

## Not covered
Encoding circuits, faulty measurements and faulty gates.

## References
- A. R. Calderbank, P. W. Shor, *Good quantum error-correcting codes exist*, Phys. Rev. A **54**,
  1098 (1996), doi 10.1103/PhysRevA.54.1098
- A. M. Steane, *Error Correcting Codes in Quantum Theory*, Phys. Rev. Lett. **77**, 793 (1996),
  doi 10.1103/PhysRevLett.77.793
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.QuantumMechanics.QuantumCodes

open Mathematics ManyBody Channels CondensedMatter.ToricCode

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq V]
  [DecidableEq F] (C : Complex2 V E F)

/-- **The distance of the code is that of the complex**: every operator on fewer than `d` qubits is
a number on the code iff every closed chain (of the lattice and of the dual) on fewer than `d`
edges is a boundary. -/
theorem hasCodeDistance_groundProj_iff (d : ℕ) :
    HasCodeDistance C.groundProj d ↔ C.HasDistance d :=
  ⟨fun h S hS => (C.noLogical_iff S).2 (h S hS),
    fun h S hS => (C.noLogical_iff S).1 (h S hS)⟩

/-- The dimension of the code is the number of homology classes. -/
theorem trace_groundProj : C.groundProj.trace = Nat.card C.Homology := by
  classical
  rw [Complex2.groundProj, C.trace_sector, ite_eq_left C.isSyndrome_zero]

/-- A code of distance three from a complex has one recovery that restores every code state after
any channel on any one qubit. -/
theorem exists_recovery_of_hasDistance [Nonempty E] (h : C.HasDistance 3) :
    ∃ R : Channels.SuperOp (EuclideanSpace ℂ (E → ZMod 2)) (EuclideanSpace ℂ (E → ZMod 2)),
      IsChannel R ∧ ∀ (q : E) (n : ℕ) (K : Fin n → QubitOp E), (∀ i, IsSupportedOn {q} (K i)) →
        ∑ i, (K i)ᴴ * K i = 1 →
        ∀ ρ, IsCodeState (Complex2.toHilbert C.groundProj) ρ →
          R (krausMap (fun i => Complex2.toHilbert (K i)) ρ.op) = ρ.op :=
  ((hasCodeDistance_groundProj_iff C 3).2 h).exists_recovery_one_qubit C.isStarProjection_groundProj

end PhysicsMath.QuantumMechanics.QuantumCodes
