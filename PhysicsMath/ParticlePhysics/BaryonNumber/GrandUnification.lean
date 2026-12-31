module

public import PhysicsMath.ParticlePhysics.BaryonNumber.HeavyBosons

/-!
# The heavy gauge bosons of SU(5) and baryon number

In their couplings to `5̄ ⊕ 10` the heavy bosons of SU(5) (`HeavyBosons.lean`) turn quarks into
leptons: they change `B`, but a current of these bosons changes `B - L` by the same amount `∓2/3`
in every term, so that the exchange of one between two currents **conserves `B - L`** (Buras,
Ellis, Gaillard, Nanopoulos).

`SU(5)` is a **hypothetical** unification; neither its heavy bosons nor the decay of the proton has
been observed.

## Physical assumptions
The gauge group `SU(5)` and the fermions in `5̄ ⊕ 10` are **inputs** that describe a model.

## Main definitions
- `baryonNumberState`, `leptonNumberState` on the basis of `5̄ ⊕ 10`
- `complexRep M`: the action of a complexified generator on `5̄ ⊕ 10`

## Main results
- `baryonNumberState_generationEquiv`, `leptonNumberState_generationEquiv`
- `heavyCurrent_sub_baryon_lepton`, `exists_baryon_violating_exchange`

## Not covered
The masses of fermions; the rate of the decay of the proton; the heavy coloured scalars.

## References
- A. J. Buras, J. Ellis, M. K. Gaillard, D. V. Nanopoulos, *Aspects of the grand unification of
  strong, weak and electromagnetic interactions*, Nucl. Phys. B **135**, 66 (1978),
  doi 10.1016/0550-3213(78)90214-6
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.GaugeTheory.YangMills
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.BaryonNumber

open Anomalies Electroweak Unification

/-! ### Baryon and lepton number in `5̄ ⊕ 10` -/

/-- The baryon number of the basis states of `5̄ ⊕ 10`: `d^c` and `L` in `5̄`; `u^c`, `Q` and `e^c`
in `10`. -/
def baryonNumberState : Fin 5 ⊕ OrderedPairs 5 → ℚ :=
  Sum.elim (fun i => if i.val < 3 then -(1 / 3) else 0)
    fun p => if p.1.2.val < 3 then -(1 / 3) else if p.1.1.val < 3 then 1 / 3 else 0

/-- The lepton number of the basis states of `5̄ ⊕ 10`. -/
def leptonNumberState : Fin 5 ⊕ OrderedPairs 5 → ℚ :=
  Sum.elim (fun i => if i.val < 3 then 0 else 1)
    fun p => if p.1.1.val < 3 then 0 else -1

/-- The baryon numbers agree with those of the fields of one generation. -/
theorem baryonNumberState_generationEquiv (x : Generation 3) :
    baryonNumberState (generationEquiv x)
      = Sum.elim (Sum.elim (fun _ => 1 / 3) fun _ => -(1 / 3))
        (Sum.elim (fun _ => -(1 / 3)) fun _ => 0) x := by
  rw [generationEquiv, Equiv.ofBijective_apply]
  rcases x with (⟨i, a⟩ | k) | (k | a | e)
  · simp [generationMap, baryonNumberState]
  · fin_cases k <;> simp [generationMap, baryonNumberState]
  · simp [generationMap, baryonNumberState]
  · fin_cases a <;> simp [generationMap, baryonNumberState]
  · simp [generationMap, baryonNumberState]

/-- The lepton numbers agree with those of the fields of one generation. -/
theorem leptonNumberState_generationEquiv (x : Generation 3) :
    leptonNumberState (generationEquiv x)
      = Sum.elim (Sum.elim (fun _ => 0) fun _ => 0)
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => -1)) x := by
  rw [generationEquiv, Equiv.ofBijective_apply]
  rcases x with (⟨i, a⟩ | k) | (k | a | e)
  · simp [generationMap, leptonNumberState]
  · fin_cases k <;> simp [generationMap, leptonNumberState]
  · simp [generationMap, leptonNumberState]
  · fin_cases a <;> simp [generationMap, leptonNumberState]
  · simp [generationMap, leptonNumberState]

/-- The matrix by which a complexified generator `M` acts on `5̄ ⊕ 10`. -/
def complexRep (M : CMatrix 5) :
    Matrix (Fin 5 ⊕ OrderedPairs 5) (Fin 5 ⊕ OrderedPairs 5) ℂ :=
  fromBlocks (-Mᵀ) 0 0 (antisymmSquare M)

/-- On `su(5)` it is the representation `5̄ ⊕ 10`. -/
theorem su5Rep_eq_complexRep (M : (specialUnitaryAlgebra 5).carrier) :
    su5Rep M = complexRep M := rfl

/-- The heavy generators are the current of `Z` minus its adjoint. -/
theorem su5Rep_heavyGenerator (Z : Matrix (Fin 3) (Fin 2) ℂ) :
    su5Rep (heavyGenerator Z)
      = complexRep (cornerMatrix Z) - complexRep (cornerMatrix Z)ᴴ := by
  rw [su5Rep_eq_complexRep]
  change complexRep (cornerMatrix Z - (cornerMatrix Z)ᴴ) = _
  rw [complexRep, complexRep, complexRep, antisymmSquare_sub, transpose_sub, neg_sub, sub_eq_add_neg
    (fromBlocks _ _ _ _), fromBlocks_neg, fromBlocks_add]
  simp only [neg_zero, add_zero, neg_neg, ← sub_eq_add_neg]
  congr 1
  rw [neg_add_eq_sub]

/-- **Every term of a heavy current changes `B - L` by the same amount `-2/3`**: the boson carries
`B - L`, and `B - L` is conserved at the vertex. -/
theorem heavyCurrent_sub_baryon_lepton (Z : Matrix (Fin 3) (Fin 2) ℂ)
    {x y : Fin 5 ⊕ OrderedPairs 5} (h : complexRep (cornerMatrix Z) x y ≠ 0) :
    (baryonNumberState x - leptonNumberState x)
      - (baryonNumberState y - leptonNumberState y) = -(2 / 3) := by
  set h5 : Fin 5 → ℚ := fun i => if i.val < 3 then -(4 / 15) else 2 / 5 with hh
  have hsupp : ∀ i j, cornerMatrix Z i j ≠ 0 → h5 i - h5 j = -(2 / 3) := fun i j hij => by
    rw [cornerMatrix_apply] at hij
    split_ifs at hij with hc
    · simp only [hh, ite_eq_left hc.1, ite_eq_right (show ¬j.val < 3 by omega)]
      norm_num
    · exact absurd rfl hij
  have hfive : ∀ i, baryonNumberState (.inl i) - leptonNumberState (.inl i)
      = -h5 i - 3 / 5 := fun i => by
    simp only [baryonNumberState, leptonNumberState, Sum.elim_inl, hh]
    split_ifs <;> norm_num
  have hten : ∀ p : OrderedPairs 5, baryonNumberState (.inr p) - leptonNumberState (.inr p)
      = h5 p.1.1 + h5 p.1.2 + 1 / 5 := fun p => by
    have hp : p.1.1.val < p.1.2.val := p.2
    simp only [baryonNumberState, leptonNumberState, Sum.elim_inr, hh]
    split_ifs <;> first | omega | norm_num
  rcases x with i | p <;> rcases y with j | q
  · rw [complexRep, fromBlocks_apply₁₁, Matrix.neg_apply, transpose_apply, neg_ne_zero] at h
    have := hsupp _ _ h
    rw [hfive, hfive]
    linear_combination this
  · exact absurd rfl h
  · exact absurd rfl h
  · rw [complexRep, fromBlocks_apply₂₂, antisymmSquare_apply] at h
    rw [hten, hten]
    by_contra hne
    have zero : ∀ i j k l : Fin 5,
        (k = l → h5 p.1.1 + h5 p.1.2 - (h5 q.1.1 + h5 q.1.2) = h5 i - h5 j)
        → cornerMatrix Z i j * (if k = l then 1 else 0) = 0 := fun i j k l hkl => by
      split_ifs with he
      · rw [mul_one]
        by_contra h0
        exact hne (by rw [← hsupp i j h0, ← hkl he]; ring)
      · rw [mul_zero]
    refine h ?_
    rw [mul_comm (if p.1.1 = q.1.1 then (1 : ℂ) else 0),
      mul_comm (if p.1.1 = q.1.2 then (1 : ℂ) else 0),
      zero _ _ _ _ (fun e => by rw [e]; ring), zero _ _ _ _ (fun e => by rw [e]; ring),
      zero _ _ _ _ (fun e => by rw [e]; ring), zero _ _ _ _ (fun e => by rw [e]; ring)]
    ring

/-- **Baryon number is violated**: a current of a heavy boson and one of its conjugate can be
joined to a transition of four fermions that changes `B`. -/
theorem exists_baryon_violating_exchange :
    ∃ (Z : Matrix (Fin 3) (Fin 2) ℂ) (x y x' y' : Fin 5 ⊕ OrderedPairs 5),
      complexRep (cornerMatrix Z) x y ≠ 0 ∧ complexRep (cornerMatrix Z)ᴴ x' y' ≠ 0
        ∧ (baryonNumberState x - baryonNumberState y)
          + (baryonNumberState x' - baryonNumberState y') ≠ 0 := by
  set Z : Matrix (Fin 3) (Fin 2) ℂ := of fun _ _ => 1 with hZ
  have h1 : cornerMatrix Z 0 3 = 1 := by
    rw [cornerMatrix_apply, dite_eq_left (by decide)]
    rfl
  -- `d^c → L` in `5̄`, and `u^c → Q` in `10`
  refine ⟨Z, .inl 3, .inl 0, .inr ⟨(1, 3), by decide⟩, .inr ⟨(0, 1), by decide⟩, ?_, ?_, ?_⟩
  · rw [complexRep, fromBlocks_apply₁₁, Matrix.neg_apply, transpose_apply, h1]
    exact neg_ne_zero.2 one_ne_zero
  · rw [complexRep, fromBlocks_apply₂₂, antisymmSquare_apply]
    simp [h1]
  · norm_num [baryonNumberState]

end PhysicsMath.ParticlePhysics.BaryonNumber
