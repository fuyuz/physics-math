module

public import PhysicsMath.CondensedMatter.HubbardModel.FlatBand.Lattice
public import PhysicsMath.CondensedMatter.HubbardModel.Symmetry
public import PhysicsMath.CondensedMatter.HubbardModel.SinglyOccupied

/-!
# States built from the localized orbitals of the flat band

The products `∏_p a†_{p σ_p}` of the creation operators of the localized states of
`FlatBand/Lattice.lean`: each is annihilated by every `b_{eσ}`, is not zero, and has the numbers of
electrons of its spins. The product with all spins up is a state of zero energy.

## Physical assumptions
Those of `FlatBand/Lattice.lean`.

## Main definitions
- `flatGroundSpace`: the states of `|V|` electrons with `H ψ = 0`
- `orbitalState`: `∏_{p ∈ l} a†_{p σ_p} φ`

## Main results
- `exists_polarized_mem_flatGroundSpace`
- `exists_flatBand_ferromagnet`: the lowest energy is `0`, reached with all spins up

## References
- A. Mielke, *Ferromagnetic ground states for the Hubbard model on line graphs*, J. Phys. A **24**,
  L73 (1991)
- H. Tasaki, *Ferromagnetism in the Hubbard models with degenerate single-electron ground states*,
  Phys. Rev. Lett. **69**, 1608 (1992)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

variable {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (ε : V ⊕ G.edgeSet ≃ Fin N)

/-- The states of `|V|` electrons with `H ψ = 0`. For `τ, U ≥ 0` the Hamiltonian is positive
semidefinite, and these are the ground states of `|V|` electrons. -/
def flatGroundSpace (τ ν U : ℝ) : Submodule ℂ (ModeSet N → ℂ) where
  carrier := {ψ | IsSupported (fun S : ModeSet N => S.card = Fintype.card V) ψ
    ∧ hubbard (flatHopping G ε τ ν) U *ᵥ ψ = 0}
  add_mem' h h' := ⟨h.1.add h'.1, by rw [mulVec_add, h.2, h'.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, mulVec_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, by rw [mulVec_smul, h.2, smul_zero]⟩

theorem mem_flatGroundSpace {τ ν U : ℝ} {ψ : ModeSet N → ℂ} :
    ψ ∈ flatGroundSpace G ε τ ν U ↔ IsSupported (fun S : ModeSet N => S.card = Fintype.card V) ψ
      ∧ hubbard (flatHopping G ε τ ν) U *ᵥ ψ = 0 := Iff.rfl

/-! ### States built from the localized orbitals -/

/-- The product `∏_{p ∈ l} a†_{p, σ_p}` of the creation operators of the localized states, applied
to the state `φ`. -/
def orbitalState (ν : ℝ) (σ : V → Fin 2) (φ : ModeSet N → ℂ) : List V → (ModeSet N → ℂ)
  | [] => φ
  | p :: l => (smear (localizedState G ε ν p) (σ p))ᴴ *ᵥ orbitalState ν σ φ l

theorem anticomm_apply {A B : HubbardOp N} {c : ℂ} (h : A * B + B * A = c • 1)
    (φ : ModeSet N → ℂ) : A *ᵥ (B *ᵥ φ) = c • φ - B *ᵥ (A *ᵥ φ) := by
  rw [mulVec_mulVec, eq_sub_of_add_eq h, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec]

omit [Fintype V] in
/-- `b_{eσ}` annihilates every product of orbital creation operators on a state that it
annihilates. -/
theorem bond_orbitalState [Finite V] {ν : ℝ} {σ : V → Fin 2} {φ : ModeSet N → ℂ} (e : G.edgeSet)
    (τ : Fin 2) (h : smear (bondVector G ε ν e) τ *ᵥ φ = 0) (l : List V) :
    smear (bondVector G ε ν e) τ *ᵥ orbitalState G ε ν σ φ l = 0 := by
  have := Fintype.ofFinite V
  induction l with
  | nil => exact h
  | cons p l ih =>
    rw [orbitalState, anticomm_apply (smear_anticomm_conjTranspose_smear _ _ _ _),
      bondVector_dotProduct_localizedState, ih, mulVec_zero, sub_zero, Complex.ofReal_zero,
      ite_self, zero_smul]

omit [Fintype V] [DecidableRel G.Adj] in
/-- `c_{xτ}` annihilates a product whose orbitals with the spin `τ` vanish at `x`. -/
theorem electron_orbitalState {ν : ℝ} {σ : V → Fin 2} {φ : ModeSet N → ℂ} (x : Fin N)
    (τ : Fin 2) (h : electron (x, τ) *ᵥ φ = 0) {l : List V}
    (hl : ∀ p ∈ l, σ p = τ → localizedState G ε ν p x = 0) :
    electron (x, τ) *ᵥ orbitalState G ε ν σ φ l = 0 := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    have h0 : (if τ = σ p then ((localizedState G ε ν p x : ℝ) : ℂ) else 0) = 0 := by
      split_ifs with hp
      · rw [hl p List.mem_cons_self hp.symm, Complex.ofReal_zero]
      · rfl
    rw [orbitalState, anticomm_apply (electron_mul_conjTranspose_smear _ _ _ _), h0, zero_smul,
      ih fun q hq => hl q (List.mem_cons_of_mem _ hq), mulVec_zero, sub_zero]

omit [Fintype V] [DecidableRel G.Adj] in
/-- A product of orbital creation operators on a nonzero state without electrons at the vertex
sites of these orbitals is not zero. -/
theorem orbitalState_ne_zero {ν : ℝ} {σ : V → Fin 2} {φ : ModeSet N → ℂ} (hφ : φ ≠ 0)
    {l : List V} (hl : l.Nodup)
    (h : ∀ p ∈ l, electron (ε (Sum.inl p), σ p) *ᵥ φ = 0) : orbitalState G ε ν σ φ l ≠ 0 := by
  induction l with
  | nil => exact hφ
  | cons p l ih =>
    obtain ⟨hp, hl'⟩ := List.nodup_cons.1 hl
    intro h0
    refine ih hl' (fun q hq => h q (List.mem_cons_of_mem _ hq)) ?_
    have hc := congrArg (electron (ε (Sum.inl p), σ p) *ᵥ ·) h0
    have hz : electron (ε (Sum.inl p), σ p) *ᵥ orbitalState G ε ν σ φ l = 0 := by
      refine electron_orbitalState G ε _ _ (h p List.mem_cons_self) fun q hq _ => ?_
      rw [localizedState_vertex, ite_eq_right fun e : p = q => hp (e ▸ hq)]
    simp only [orbitalState, mulVec_zero] at hc
    rwa [anticomm_apply (electron_mul_conjTranspose_smear _ _ _ _), hz, mulVec_zero, sub_zero,
      ite_eq_left rfl, localizedState_vertex, ite_eq_left rfl, Complex.ofReal_one, one_smul] at hc

omit [Fintype V] [DecidableRel G.Adj] in
/-- Each creation operator adds one electron of its spin. -/
theorem isSupported_orbitalState {ν : ℝ} {σ : V → Fin 2} {φ : ModeSet N → ℂ} {a b : ℕ}
    (hφ : IsSupported (fun S => (spinSet S 0).card = a ∧ (spinSet S 1).card = b) φ) (l : List V) :
    IsSupported (fun S => (spinSet S 0).card = a + l.countP (fun p => σ p = 0)
      ∧ (spinSet S 1).card = b + l.countP (fun p => σ p = 1)) (orbitalState G ε ν σ φ l) := by
  induction l with
  | nil => simpa [orbitalState] using hφ
  | cons p l ih =>
    intro S hS
    rw [orbitalState, conjTranspose_smear, sum_mulVec, Finset.sum_apply]
    refine sum_eq_zero fun x _ => ?_
    rw [smul_mulVec, Pi.smul_apply, conjTranspose_electron_mulVec_apply]
    split_ifs with hx
    swap
    · rw [smul_zero]
    rw [ih _ fun h => hS ?_, mul_zero, smul_zero]
    have key : ∀ τ : Fin 2, (spinSet S τ).card
        = (spinSet (S.erase (mode (x, σ p))) τ).card + if σ p = τ then 1 else 0 := by
      intro τ
      split_ifs with hτ
      · have e : spinSet (S.erase (mode (x, σ p))) τ = (spinSet S τ).erase x := by
          ext y
          simp [hτ, finProdFinEquiv.injective.eq_iff]
        rw [e, card_erase_add_one]
        rwa [mem_spinSet, ← hτ]
      · have e : spinSet (S.erase (mode (x, σ p))) τ = spinSet S τ := by
          ext y
          simp [finProdFinEquiv.injective.eq_iff, Ne.symm hτ]
        rw [e, add_zero]
    simp only [key 0, key 1, h.1, h.2, List.countP_cons, decide_eq_true_eq, add_assoc,
      and_self]

/-! ### The ferromagnetic ground state -/

/-- The empty state. -/
def emptyState (N : ℕ) : ModeSet N → ℂ := occupationKet ∅

theorem electron_emptyState (p : Fin N × Fin 2) : electron p *ᵥ emptyState N = 0 := by
  rw [emptyState, electron_mulVec_ket, ite_eq_right (notMem_empty _)]

theorem smear_emptyState (v : Fin N → ℝ) (σ : Fin 2) : smear v σ *ᵥ emptyState N = 0 := by
  simp only [smear, sum_mulVec, smul_mulVec, electron_emptyState, smul_zero, sum_const_zero]

theorem isSupported_emptyState :
    IsSupported (fun S : ModeSet N => (spinSet S 0).card = 0 ∧ (spinSet S 1).card = 0)
      (emptyState N) := by
  intro S hS
  rw [emptyState, occupationKet, Pi.single_eq_of_ne]
  rintro rfl
  exact hS (by simp [spinSet])

/-- There is a ground state of `|V|` electrons with all spins up. -/
theorem exists_polarized_mem_flatGroundSpace {τ U : ℝ} (hτ : 0 < τ) (hU : 0 < U) (ν : ℝ) :
    ∃ ψ, ψ ≠ 0 ∧ ψ ∈ flatGroundSpace G ε τ ν U ∧
      IsSupported (fun S => (spinSet S 0).card = Fintype.card V ∧ (spinSet S 1).card = 0) ψ := by
  set ψ := orbitalState G ε ν (fun _ => 0) (emptyState N) univ.toList with hψ
  have hsup : IsSupported
      (fun S => (spinSet S 0).card = Fintype.card V ∧ (spinSet S 1).card = 0) ψ := by
    have h := isSupported_orbitalState G ε (ν := ν) (σ := fun _ => 0) isSupported_emptyState
      univ.toList
    simpa [hψ, List.countP_eq_length_filter] using h
  refine ⟨ψ, ?_, (mem_flatGroundSpace G ε).2 ⟨fun S hS => hsup S fun h => hS ?_, ?_⟩, hsup⟩
  · refine orbitalState_ne_zero G ε ?_ (nodup_toList _) fun p _ => electron_emptyState _
    exact occupationKet_ne_zero _
  · dsimp only
    rw [card_eq_card_spinSet, h.1, h.2, add_zero]
  refine (hubbard_flatHopping_mulVec_eq_zero_iff G ε hτ hU ν ψ).2 ⟨fun e σ => ?_, fun x => ?_⟩
  · exact bond_orbitalState G ε e σ (smear_emptyState _ _) _
  · have h : electron (x, 1) *ᵥ ψ = 0 :=
      electron_orbitalState G ε x 1 (electron_emptyState _) fun _ _ h => absurd h zero_ne_one
    have hc : electron (x, 1) * electron (x, 0) = -(electron (x, 0) * electron (x, 1)) :=
      eq_neg_of_add_eq_zero_left (isAnticommuting_electron.anticomm _ _)
    rw [hc, neg_mulVec, ← mulVec_mulVec, h, mulVec_zero, neg_zero]

/-- **The lowest energy is `0`**: `H ≥ 0`, and a state with all spins up has zero energy. -/
theorem exists_flatBand_ferromagnet {τ U : ℝ} (hτ : 0 < τ) (hU : 0 < U) (ν : ℝ) :
    (hubbard (flatHopping G ε τ ν) U).PosSemidef ∧
      ∃ ψ, ψ ≠ 0 ∧ ψ ∈ flatGroundSpace G ε τ ν U ∧
        electronSpinSq N *ᵥ ψ
          = ((Fintype.card V / 2 : ℂ) * (Fintype.card V / 2 + 1)) • ψ := by
  obtain ⟨ψ, h0, h1, h2⟩ := exists_polarized_mem_flatGroundSpace G ε hτ hU ν
  exact ⟨posSemidef_hubbard_flatHopping G ε hτ.le hU.le ν, ψ, h0, h1,
    electronSpinSq_mulVec_polarized h2⟩

end PhysicsMath.CondensedMatter.HubbardModel
