module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PhysicsMath.CondensedMatter.HubbardModel.Basic

/-!
# A Hubbard model with a flat band

Let `G` be a graph with the vertices `V` and the edges `E`. The lattice has one site for every
vertex and one for every edge, `V ⊕ E`. For `ν ∈ ℝ` and an edge `e = {p, q}` let
`b_{eσ} = c_{eσ} + ν (c_{pσ} + c_{qσ})`. The Hamiltonian

`H = τ ∑_{e,σ} b†_{eσ} b_{eσ} + U ∑_x n_{x↑} n_{x↓}`

is the Hubbard Hamiltonian with the hopping matrix `t = -τ ∑_e β_e β_eᵀ`, where `β_e` has the
entries `1` at `e` and `ν` at the ends of `e` (the models of Mielke and Tasaki). For `τ > 0` and
`ν ≠ 0` an electron hops between an edge and its ends, between the two ends of an edge (next
neighbours), and each site has an energy of its own. For `τ, U ≥ 0` the Hamiltonian is positive.
Its lowest one-particle band is **flat**: the hopping matrix vanishes on the `|V|`-dimensional
space spanned by the localized states

`α_p = δ_p - ν ∑_{e ∋ p} δ_e`.

## Physical assumptions
- Those of `HubbardModel/Basic.lean`.
- The hopping matrix `t = -τ ∑_e β_e β_eᵀ`, an input that describes the system.

## Main definitions
- `bondVector G ε ν e` (`β_e`), `localizedState G ε ν p` (`α_p`)
- `flatHopping G ε τ ν`: the matrix `t`
- `smear v σ`: the operator `∑_x v_x c_{xσ}`

## Main results
- `hubbard_flatHopping_eq`: `H = τ ∑ b† b + U ∑ n_↑ n_↓`
- `posSemidef_hubbard_flatHopping`
- `hubbard_flatHopping_mulVec_eq_zero_iff`: `H ψ = 0` means `b_{eσ} ψ = 0` and
  `c_{x↓} c_{x↑} ψ = 0`
- `ker_flatHopping`: **the flat band**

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

open PhysicsMath.Mathematics

variable {N : ℕ}

/-! ### Superpositions of the annihilation operators -/

/-- The annihilation operator `∑_x v_x c_{xσ}` of the one-particle state `v`. -/
def smear (v : Fin N → ℝ) (σ : Fin 2) : HubbardOp N := ∑ x, (v x : ℂ) • electron (x, σ)

theorem conjTranspose_smear (v : Fin N → ℝ) (σ : Fin 2) :
    (smear v σ)ᴴ = ∑ x, (v x : ℂ) • (electron (x, σ))ᴴ := by
  simp only [smear, conjTranspose_sum, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

theorem smear_mulVec_apply (v : Fin N → ℝ) (σ : Fin 2) (ψ : ModeSet N → ℂ) (S : ModeSet N) :
    (smear v σ *ᵥ ψ) S = ∑ x, (v x : ℂ) * (electron (x, σ) *ᵥ ψ) S := by
  simp only [smear, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- `c_{xσ}` anticommutes with the creation operator of `w` up to the number `w_x`. -/
theorem electron_mul_conjTranspose_smear (x : Fin N) (σ τ : Fin 2) (w : Fin N → ℝ) :
    electron (x, σ) * (smear w τ)ᴴ + (smear w τ)ᴴ * electron (x, σ)
      = (if σ = τ then (w x : ℂ) else 0) • 1 := by
  rw [conjTranspose_smear, mul_sum, sum_mul, ← sum_add_distrib]
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_add,
    isAnticommuting_electron.anticomm_create, Prod.mk.injEq]
  split_ifs with h
  · simp [h, smul_ite]
  · simp [h]

/-- A creation or annihilation operator of one orbital squares to zero. -/
theorem smear_mul_self (v : Fin N → ℝ) (σ : Fin 2) : smear v σ * smear v σ = 0 := by
  simp only [smear, sum_mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  have ha : ∀ x y : Fin N, electron (x, σ) * electron (y, σ)
      = -(electron (y, σ) * electron (x, σ)) := fun x y =>
    eq_neg_of_add_eq_zero_left (isAnticommuting_electron.anticomm _ _)
  refine (smul_eq_zero.1 ((two_smul ℂ _).trans
    (add_eq_zero_iff_eq_neg.2 ?_))).resolve_left two_ne_zero
  conv_lhs => rw [sum_comm]
  simp only [← sum_neg_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [ha y x, smul_neg, mul_comm (v y : ℂ)]

/-- `{b, a†} = ⟨w, v⟩` for the operators of the one-particle states `v` and `w`. -/
theorem smear_anticomm_conjTranspose_smear (v w : Fin N → ℝ) (σ τ : Fin 2) :
    smear v σ * (smear w τ)ᴴ + (smear w τ)ᴴ * smear v σ
      = (if σ = τ then ((v ⬝ᵥ w : ℝ) : ℂ) else 0) • 1 := by
  have h : ∀ x, ((v x : ℂ) • electron (x, σ)) * (smear w τ)ᴴ
      + (smear w τ)ᴴ * ((v x : ℂ) • electron (x, σ))
      = ((v x : ℂ) * if σ = τ then (w x : ℂ) else 0) • 1 := fun x => by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, electron_mul_conjTranspose_smear, smul_smul]
  conv_lhs => rw [smear, sum_mul, mul_sum, ← sum_add_distrib]
  rw [sum_congr rfl fun x _ => h x, ← sum_smul]
  congr 1
  split_ifs
  · simp [dotProduct]
  · simp

/-! ### The lattice -/

section Lattice

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (ε : V ⊕ G.edgeSet ≃ Fin N)

/-- The one-particle state `β_e` of the edge `e`: `1` at the site of `e` and `ν` at its ends. -/
def bondVector (ν : ℝ) (e : G.edgeSet) (x : Fin N) : ℝ :=
  Sum.elim (fun p => if p ∈ (e : Sym2 V) then ν else 0) (fun e' => if e' = e then 1 else 0)
    (ε.symm x)

/-- The localized state `α_p` of the vertex `p`: `1` at `p` and `-ν` at the edges that end at
`p`. -/
def localizedState (ν : ℝ) (p : V) (x : Fin N) : ℝ :=
  Sum.elim (fun q => if q = p then 1 else 0)
    (fun e : G.edgeSet => if p ∈ (e : Sym2 V) then -ν else 0) (ε.symm x)

/-- The hopping matrix `t = -τ ∑_e β_e β_eᵀ`. -/
def flatHopping (τ ν : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun x y => -τ * ∑ e, bondVector G ε ν e x * bondVector G ε ν e y

omit [Fintype V] [DecidableRel G.Adj] in
@[simp] theorem bondVector_vertex (ν : ℝ) (e : G.edgeSet) (p : V) :
    bondVector G ε ν e (ε (Sum.inl p)) = if p ∈ (e : Sym2 V) then ν else 0 := by
  rw [bondVector, ε.symm_apply_apply, Sum.elim_inl]

omit [Fintype V] [DecidableRel G.Adj] in
@[simp] theorem bondVector_edge (ν : ℝ) (e e' : G.edgeSet) :
    bondVector G ε ν e (ε (Sum.inr e')) = if e' = e then 1 else 0 := by
  rw [bondVector, ε.symm_apply_apply, Sum.elim_inr]

omit [Fintype V] [DecidableRel G.Adj] in
@[simp] theorem localizedState_vertex (ν : ℝ) (p q : V) :
    localizedState G ε ν p (ε (Sum.inl q)) = if q = p then 1 else 0 := by
  rw [localizedState, ε.symm_apply_apply, Sum.elim_inl]

omit [Fintype V] [DecidableRel G.Adj] in
@[simp] theorem localizedState_edge (ν : ℝ) (p : V) (e : G.edgeSet) :
    localizedState G ε ν p (ε (Sum.inr e)) = if p ∈ (e : Sym2 V) then -ν else 0 := by
  rw [localizedState, ε.symm_apply_apply, Sum.elim_inr]

omit [DecidableEq V] in
/-- A sum over the sites of the lattice: the vertices and the edges. -/
theorem sum_sites {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ∑ x, f x = ∑ p, f (ε (Sum.inl p)) + ∑ e, f (ε (Sum.inr e)) := by
  rw [← Equiv.sum_comp ε f, Fintype.sum_sum_type]

/-- `β_e · v = v_e + ν (v_p + v_q)`. -/
theorem bondVector_dotProduct (ν : ℝ) (e : G.edgeSet) (v : Fin N → ℝ) :
    bondVector G ε ν e ⬝ᵥ v
      = v (ε (Sum.inr e)) + ν * ∑ p, if p ∈ (e : Sym2 V) then v (ε (Sum.inl p)) else 0 := by
  rw [dotProduct, sum_sites G ε, add_comm, mul_sum]
  simp only [bondVector_edge, bondVector_vertex, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true, mul_ite, mul_zero]

omit [Fintype V] in
/-- The localized states are orthogonal to every `β_e`. -/
theorem bondVector_dotProduct_localizedState [Finite V] (ν : ℝ) (e : G.edgeSet) (p : V) :
    bondVector G ε ν e ⬝ᵥ localizedState G ε ν p = 0 := by
  have := Fintype.ofFinite V
  have h : ∀ q, (if q ∈ (e : Sym2 V) then (if q = p then (1 : ℝ) else 0) else 0)
      = if q = p then (if p ∈ (e : Sym2 V) then 1 else 0) else 0 := fun q => by
    by_cases hq : q = p
    · simp [hq]
    · simp [hq]
  rw [bondVector_dotProduct]
  simp only [localizedState_edge, localizedState_vertex, h, sum_ite_eq', mem_univ, ite_true]
  split_ifs <;> ring

theorem isSymm_flatHopping (τ ν : ℝ) : (flatHopping G ε τ ν).IsSymm := by
  refine IsSymm.ext fun x y => ?_
  simp only [flatHopping, of_apply, mul_comm (bondVector G ε ν _ y)]

/-- The hopping matrix connects only sites of a common edge (the edge and its two ends). -/
theorem exists_bond_of_flatHopping_ne_zero {τ ν : ℝ} {x y : Fin N}
    (h : flatHopping G ε τ ν x y ≠ 0) :
    ∃ e, bondVector G ε ν e x ≠ 0 ∧ bondVector G ε ν e y ≠ 0 := by
  obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  exact ⟨e, left_ne_zero_of_mul he, right_ne_zero_of_mul he⟩

/-! ### The Hamiltonian -/

/-- The hopping term is `τ ∑_{e,σ} b†_{eσ} b_{eσ}`. -/
theorem kinetic_flatHopping (τ ν : ℝ) :
    kinetic (flatHopping G ε τ ν)
      = (τ : ℂ) • ∑ e, ∑ σ, (smear (bondVector G ε ν e) σ)ᴴ * smear (bondVector G ε ν e) σ := by
  have h : ∀ (β : Fin N → ℝ) (σ : Fin 2), (smear β σ)ᴴ * smear β σ
      = ∑ x, ∑ y, ((β x : ℂ) * β y) • ((electron (x, σ))ᴴ * electron (y, σ)) := by
    intro β σ
    rw [conjTranspose_smear, smear, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : ∑ e, ∑ σ, (smear (bondVector G ε ν e) σ)ᴴ * smear (bondVector G ε ν e) σ
      = ∑ x, ∑ y, ∑ σ, (∑ e, (bondVector G ε ν e x : ℂ) * bondVector G ε ν e y)
        • ((electron (x, σ))ᴴ * electron (y, σ)) := by
    simp only [h, sum_smul]
    rw [sum_congr rfl fun e _ => sum_comm, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl fun e _ => sum_comm, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
  rw [kinetic_eq_sum, h2]
  simp only [smul_sum, smul_smul, ← sum_neg_distrib, ← neg_smul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun σ _ => ?_
  congr 2
  simp only [flatHopping, of_apply]
  push_cast
  ring

omit [Fintype V] [DecidableEq V] in
/-- `n_{x↑} n_{x↓} = (c_{x↓} c_{x↑})† (c_{x↓} c_{x↑})`. -/
theorem density_mul_density_eq_pair (x : Fin N) :
    density (x, 0) * density (x, 1)
      = (electron (x, 1) * electron (x, 0))ᴴ * (electron (x, 1) * electron (x, 0)) := by
  have h : electron (x, 0) * (electron (x, 1))ᴴ
      = -((electron (x, 1))ᴴ * electron (x, 0)) := by
    rw [eq_neg_iff_add_eq_zero, isAnticommuting_electron.anticomm_create,
      ite_eq_right (by simp)]
  have h' : electron (x, 0) * electron (x, 1) = -(electron (x, 1) * electron (x, 0)) :=
    eq_neg_of_add_eq_zero_left (isAnticommuting_electron.anticomm _ _)
  rw [density, density, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (electron (x, 0)),
    h, Matrix.neg_mul, Matrix.mul_assoc, h']
  simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- **The Hamiltonian** is `τ ∑_{e,σ} b†_{eσ} b_{eσ} + U ∑_x n_{x↑} n_{x↓}`. -/
theorem hubbard_flatHopping_eq (τ ν U : ℝ) :
    hubbard (flatHopping G ε τ ν) U
      = (τ : ℂ) • ∑ e, ∑ σ, (smear (bondVector G ε ν e) σ)ᴴ * smear (bondVector G ε ν e) σ
        + (U : ℂ) • ∑ x : Fin N, (electron (x, 1) * electron (x, 0))ᴴ
          * (electron (x, 1) * electron (x, 0)) := by
  rw [hubbard, kinetic_flatHopping, interaction]
  simp only [density_mul_density_eq_pair]

theorem posSemidef_hubbard_flatHopping {τ U : ℝ} (hτ : 0 ≤ τ) (hU : 0 ≤ U) (ν : ℝ) :
    (hubbard (flatHopping G ε τ ν) U).PosSemidef := by
  rw [hubbard_flatHopping_eq]
  refine (PosSemidef.smul (posSemidef_sum _ fun e _ => posSemidef_sum _ fun σ _ =>
    posSemidef_conjTranspose_mul_self _) (Complex.zero_le_real.2 hτ)).add
    (PosSemidef.smul (posSemidef_sum _ fun x _ => posSemidef_conjTranspose_mul_self _)
      (Complex.zero_le_real.2 hU))

/-- **A state has zero energy exactly if it is annihilated by every `b_{eσ}` and no site is
doubly occupied.** -/
theorem hubbard_flatHopping_mulVec_eq_zero_iff {τ U : ℝ} (hτ : 0 < τ) (hU : 0 < U) (ν : ℝ)
    (ψ : ModeSet N → ℂ) :
    hubbard (flatHopping G ε τ ν) U *ᵥ ψ = 0 ↔
      (∀ e σ, smear (bondVector G ε ν e) σ *ᵥ ψ = 0)
        ∧ ∀ x : Fin N, (electron (x, 1) * electron (x, 0)) *ᵥ ψ = 0 := by
  rw [hubbard_flatHopping_eq]
  refine ⟨fun h => ?_, fun ⟨hb, hn⟩ => ?_⟩
  swap
  · simp only [add_mulVec, smul_mulVec, sum_mulVec, ← mulVec_mulVec _ (_ᴴ), hb, hn,
      mulVec_zero, sum_const_zero, smul_zero, add_zero]
  have hq : ∀ M : HubbardOp N, star ψ ⬝ᵥ ((Mᴴ * M) *ᵥ ψ) = star (M *ᵥ ψ) ⬝ᵥ (M *ᵥ ψ) :=
    fun M => by rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  have h0 := congrArg (fun φ => star ψ ⬝ᵥ φ) h
  simp only [add_mulVec, smul_mulVec, sum_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_sum, hq, dotProduct_zero, smul_eq_mul] at h0
  have hτ' : (0 : ℂ) < τ := Complex.zero_lt_real.2 hτ
  have hU' : (0 : ℂ) < U := Complex.zero_lt_real.2 hU
  have hb0 : ∀ e : G.edgeSet, 0 ≤ ∑ σ, star (smear (bondVector G ε ν e) σ *ᵥ ψ)
      ⬝ᵥ (smear (bondVector G ε ν e) σ *ᵥ ψ) :=
    fun e => sum_nonneg fun σ _ => dotProduct_star_self_nonneg _
  have hn0 : 0 ≤ ∑ x : Fin N, star ((electron (x, 1) * electron (x, 0)) *ᵥ ψ)
      ⬝ᵥ ((electron (x, 1) * electron (x, 0)) *ᵥ ψ) :=
    sum_nonneg fun x _ => dotProduct_star_self_nonneg _
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg
    (mul_nonneg hτ'.le (sum_nonneg fun e _ => hb0 e)) (mul_nonneg hU'.le hn0)).1 h0
  have h3 := (mul_eq_zero.1 h1).resolve_left hτ'.ne'
  have h4 := (mul_eq_zero.1 h2).resolve_left hU'.ne'
  refine ⟨fun e σ => ?_, fun x => ?_⟩
  · have h5 := (sum_eq_zero_iff_of_nonneg fun e _ => hb0 e).1 h3 e (mem_univ e)
    exact dotProduct_star_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg
      fun σ _ => dotProduct_star_self_nonneg _).1 h5 σ (mem_univ σ))
  · exact dotProduct_star_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg
      fun x _ => dotProduct_star_self_nonneg _).1 h4 x (mem_univ x))

/-! ### The flat band -/

omit [Fintype V] [DecidableRel G.Adj] in
theorem linearIndependent_localizedState [Finite V] (ν : ℝ) :
    LinearIndependent ℝ (localizedState G ε ν) := by
  have := Fintype.ofFinite V
  refine Fintype.linearIndependent_iff.2 fun g hg p => ?_
  have h := congrFun hg (ε (Sum.inl p))
  simpa [Finset.sum_apply] using h

private theorem flatHopping_mulVec (τ ν : ℝ) (v : Fin N → ℝ) :
    flatHopping G ε τ ν *ᵥ v
      = -τ • ∑ e, (bondVector G ε ν e ⬝ᵥ v) • bondVector G ε ν e := by
  funext x
  simp only [mulVec, dotProduct, flatHopping, of_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_congr rfl fun y _ => by ring

/-- **The flat band**: the states of zero energy of one particle are the superpositions of the
`|V|` localized states `α_p`. -/
theorem ker_flatHopping {τ : ℝ} (hτ : τ ≠ 0) (ν : ℝ) :
    LinearMap.ker (flatHopping G ε τ ν).mulVecLin
      = Submodule.span ℝ (Set.range (localizedState G ε ν)) := by
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
  swap
  · rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, flatHopping_mulVec]
    simp only [bondVector_dotProduct_localizedState, zero_smul, sum_const_zero, smul_zero]
  rw [LinearMap.mem_ker, mulVecLin_apply, flatHopping_mulVec, smul_eq_zero,
    or_iff_right (neg_ne_zero.2 hτ)] at hv
  have h0 : ∀ e, bondVector G ε ν e ⬝ᵥ v = 0 := by
    have h := congrArg (fun w => w ⬝ᵥ v) hv
    simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at h
    intro e
    exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun e _ => mul_self_nonneg _).1 h e
      (mem_univ e))
  have hv' : v = ∑ p, v (ε (Sum.inl p)) • localizedState G ε ν p := by
    funext x
    obtain ⟨y, rfl⟩ := ε.surjective x
    rcases y with q | e
    · simp [Finset.sum_apply]
    · have h := h0 e
      rw [bondVector_dotProduct] at h
      rw [eq_neg_of_add_eq_zero_left h, mul_sum, ← sum_neg_distrib, Finset.sum_apply]
      refine sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, localizedState_edge, smul_eq_mul]
      split_ifs <;> ring
  rw [hv']
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

end Lattice

end PhysicsMath.CondensedMatter.HubbardModel
