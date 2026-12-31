module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PhysicsMath.CondensedMatter.ToricCode.Pauli

/-!
# The toric code on a two-dimensional complex

Qubits sit on the edges `E` of a finite complex with vertices `V` and faces `F`, given by its
boundary maps over `ZMod 2`, with `∂∂ = 0`. Kitaev's Hamiltonian is

  `H = - ∑_v A_v - ∑_p B_p`,

where the star operator `A_v` flips the qubits of the edges at the vertex `v`, and the plaquette
operator `B_p` measures the parity of the qubits of the edges around the face `p`. All of these
commute. The common eigenvalues `A_v = (-1)^(s v)`, `B_p = (-1)^(t p)` are the **syndrome**
`(s, t)`; the projector onto its eigenspace is written out as an average over the group of
products of stars and plaquettes.

The complex and the Hamiltonian describe the system; they are inputs, not physical laws.

## Physical assumptions
None beyond the postulates of quantum mechanics.

## Main definitions
- `Complex2 V E F`: the boundary maps, and `Complex2.dual`
- `Complex2.starOp v`, `Complex2.plaqOp p`, `Complex2.hamiltonian`
- `Complex2.Homology`: closed chains of edges modulo boundaries
- `Complex2.sector s t`: the projector onto the syndrome `(s, t)`
- `Complex2.IsSyndrome s t`: `s` is a boundary and `t` a coboundary

## Main results
- `star_commute_plaq`: the terms of the Hamiltonian commute
- `starProj_mul_zOp`, `plaqProj_mul_xOp`: a Pauli error flips the syndrome projectors
- `sum_sector`, `sector_mul_sector`: the sectors decompose the space
- `trace_sector`: a sector is empty unless `(s, t)` is a syndrome, and then has the dimension
  `|H₁|`

## References
- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Phys. 303, 2 (2003)
- E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*,
  J. Math. Phys. 43, 4452 (2002)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody

/-- A two-dimensional chain complex `C₂ → C₁ → C₀` over `ZMod 2`: faces, edges and vertices. -/
structure Complex2 (V E F : Type*) [Fintype E] where
  /-- The boundary of edges: `d1 v e = 1` if the vertex `v` is an end of `e`. -/
  d1 : Matrix V E (ZMod 2)
  /-- The boundary of faces: `d2 e p = 1` if the edge `e` belongs to the boundary of `p`. -/
  d2 : Matrix E F (ZMod 2)
  /-- The boundary of a boundary is empty. -/
  d1_mul_d2 : d1 * d2 = 0

namespace Complex2

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] (C : Complex2 V E F)

/-- The dual complex: faces and vertices exchange their roles. -/
def dual : Complex2 F E V where
  d1 := C.d2ᵀ
  d2 := C.d1ᵀ
  d1_mul_d2 := by rw [← transpose_mul, C.d1_mul_d2, transpose_zero]

omit [Fintype V] in
/-- The boundary of a boundary is empty, on chains. -/
theorem d1_mulVec_d2 (f : F → ZMod 2) : C.d1 *ᵥ (C.d2 *ᵥ f) = 0 := by
  rw [mulVec_mulVec, C.d1_mul_d2, zero_mulVec]

omit [Fintype F] in
/-- The coboundary of a coboundary is empty. -/
theorem vecMul_d1_vecMul_d2 (g : V → ZMod 2) : (g ᵥ* C.d1) ᵥ* C.d2 = 0 := by
  rw [vecMul_vecMul, C.d1_mul_d2, vecMul_zero]

/-- A coboundary and a boundary overlap on an even number of edges. -/
theorem vecMul_d1_dotProduct_d2 (g : V → ZMod 2) (f : F → ZMod 2) :
    (g ᵥ* C.d1) ⬝ᵥ (C.d2 *ᵥ f) = 0 := by
  rw [dotProduct_mulVec, C.vecMul_d1_vecMul_d2, zero_dotProduct]

/-! ### Homology -/

/-- Closed chains of edges, `∂b = 0`. -/
abbrev cycles : Submodule (ZMod 2) (E → ZMod 2) := LinearMap.ker C.d1.mulVecLin

/-- Boundaries of sets of faces. -/
abbrev boundaries : Submodule (ZMod 2) (E → ZMod 2) := LinearMap.range C.d2.mulVecLin

/-- Coboundaries: the sets of edges flipped by products of stars. -/
abbrev coboundaries : Submodule (ZMod 2) (E → ZMod 2) := LinearMap.range C.d1.vecMulLinear

omit [Fintype V] in
theorem boundaries_le_cycles : C.boundaries ≤ C.cycles := by
  rintro b ⟨f, rfl⟩
  exact C.d1_mulVec_d2 f

/-- The first homology: closed chains modulo boundaries. -/
abbrev Homology : Type _ := C.cycles ⧸ C.boundaries.comap C.cycles.subtype

omit [Fintype V] in
theorem natCard_homology_mul_boundaries :
    Nat.card C.Homology * Nat.card C.boundaries = Nat.card C.cycles := by
  rw [Submodule.card_eq_card_quotient_mul_card (C.boundaries.comap C.cycles.subtype), mul_comm,
    Nat.card_congr (Submodule.comapSubtypeEquivOfLe C.boundaries_le_cycles).toEquiv]

omit [Fintype V] in
/-- `|H₁| |im ∂₁| |im ∂₂| = 2^E`. -/
theorem natCard_homology_mul :
    Nat.card C.Homology
        * (Nat.card (LinearMap.range C.d1.mulVecLin) * Nat.card C.boundaries)
      = 2 ^ Fintype.card E := by
  classical
  rw [mul_comm (Nat.card (LinearMap.range _)), ← mul_assoc, C.natCard_homology_mul_boundaries,
    natCard_ker_mul_natCard_range, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

/-- The dual complex has as many homology classes. -/
theorem natCard_homology_dual : Nat.card C.dual.Homology = Nat.card C.Homology := by
  have h1 : Nat.card (LinearMap.range C.dual.d1.mulVecLin) = Nat.card C.boundaries := by
    rw [← natCard_range_vecMulLinear]
    have : C.dual.d1.vecMulLinear = C.d2.mulVecLin :=
      LinearMap.ext fun u => vecMul_transpose C.d2 u
    rw [this]
  have h2 : Nat.card C.dual.boundaries = Nat.card (LinearMap.range C.d1.mulVecLin) := by
    rw [← natCard_range_vecMulLinear C.d1]
    have : C.dual.d2.mulVecLin = C.d1.vecMulLinear :=
      LinearMap.ext fun u => mulVec_transpose C.d1 u
    rw [show C.dual.boundaries = LinearMap.range C.dual.d2.mulVecLin from rfl, this]
  have h := C.dual.natCard_homology_mul
  rw [h1, h2, mul_comm (Nat.card C.boundaries), ← C.natCard_homology_mul] at h
  exact Nat.eq_of_mul_eq_mul_right (mul_pos Nat.card_pos Nat.card_pos) h

/-! ### Stars, plaquettes and the Hamiltonian -/

/-- The star operator `A_v`: flips the qubits of the edges at the vertex `v`. -/
noncomputable def starOp (v : V) : QubitOp E := xOp (C.d1 v)

variable [DecidableEq E]

/-- The plaquette operator `B_p`: the parity of the edges around the face `p`. -/
noncomputable def plaqOp (p : F) : QubitOp E := zOp fun e => C.d2 e p

/-- **Kitaev's Hamiltonian** `H = - ∑_v A_v - ∑_p B_p`. -/
noncomputable def hamiltonian : QubitOp E := -(∑ v, C.starOp v) - ∑ p, C.plaqOp p

omit [Fintype V] [Fintype F] [DecidableEq E] in
theorem isHermitian_star (v : V) : (C.starOp v).IsHermitian := conjTranspose_xOp _

omit [Fintype V] [Fintype F] [DecidableEq E] in
theorem isHermitian_plaq (p : F) : (C.plaqOp p).IsHermitian := conjTranspose_zOp _

omit [DecidableEq E] in
theorem isHermitian_hamiltonian : C.hamiltonian.IsHermitian :=
  .sub (.neg (isSelfAdjoint_sum _ fun v _ => C.isHermitian_star v))
    (isSelfAdjoint_sum _ fun p _ => C.isHermitian_plaq p)

omit [Fintype V] [Fintype F] in
theorem star_mul_self (v : V) : C.starOp v * C.starOp v = 1 := xOp_mul_self _

omit [Fintype V] [Fintype F] in
theorem plaq_mul_self (p : F) : C.plaqOp p * C.plaqOp p = 1 := zOp_mul_self _

omit [Fintype V] [Fintype F] in
theorem star_commute_star (v w : V) : Commute (C.starOp v) (C.starOp w) := by
  rw [commute_iff_eq, starOp, starOp, xOp_mul, xOp_mul, add_comm]

omit [Fintype V] [Fintype F] in
theorem plaq_commute_plaq (p q : F) : Commute (C.plaqOp p) (C.plaqOp q) := by
  rw [commute_iff_eq, plaqOp, plaqOp, zOp_mul, zOp_mul, add_comm]

/-- `X^(δg)` and `Z^(∂f)` commute. -/
theorem xOp_commute_zOp (g : V → ZMod 2) (f : F → ZMod 2) :
    Commute (xOp (g ᵥ* C.d1)) (zOp (C.d2 *ᵥ f)) := by
  rw [commute_iff_eq, zOp_mul_xOp, C.vecMul_d1_dotProduct_d2, AddChar.map_zero_eq_one, one_smul]

omit [Fintype F] [DecidableEq E] in
theorem star_eq_xOp [DecidableEq V] (v : V) : C.starOp v = xOp (Pi.single v 1 ᵥ* C.d1) := by
  rw [starOp, single_one_vecMul]
  rfl

omit [Fintype V] [DecidableEq E] in
theorem plaq_eq_zOp [DecidableEq F] (p : F) : C.plaqOp p = zOp (C.d2 *ᵥ Pi.single p 1) := by
  rw [plaqOp, mulVec_single_one]
  rfl

omit [Fintype V] [Fintype F] in
/-- **Stars and plaquettes commute**, because `∂∂ = 0`. -/
theorem star_commute_plaq [Finite V] [Finite F] (v : V) (p : F) :
    Commute (C.starOp v) (C.plaqOp p) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite F
  classical
  rw [C.star_eq_xOp, C.plaq_eq_zOp]
  exact C.xOp_commute_zOp _ _

/-! ### The sectors of given syndrome -/

/-- The projector onto `A_v = (-1)^(s v)`, an average over the products of stars. -/
noncomputable def starProj (s : V → ZMod 2) [DecidableEq V] : QubitOp E :=
  ((2 : ℂ) ^ Fintype.card V)⁻¹ • ∑ g : V → ZMod 2, binSign (s ⬝ᵥ g) • xOp (g ᵥ* C.d1)

/-- The projector onto `B_p = (-1)^(t p)`, an average over the products of plaquettes. -/
noncomputable def plaqProj (t : F → ZMod 2) [DecidableEq F] : QubitOp E :=
  ((2 : ℂ) ^ Fintype.card F)⁻¹ • ∑ f : F → ZMod 2, binSign (t ⬝ᵥ f) • zOp (C.d2 *ᵥ f)

variable [DecidableEq V] [DecidableEq F]

/-- The projector onto the states with the syndrome `(s, t)`. -/
noncomputable def sector (s : V → ZMod 2) (t : F → ZMod 2) : QubitOp E :=
  C.starProj s * C.plaqProj t

omit [Fintype F] [DecidableEq F] in
theorem xOp_mul_starProj (g s : V → ZMod 2) :
    xOp (g ᵥ* C.d1) * C.starProj s = binSign (s ⬝ᵥ g) • C.starProj s := by
  rw [starProj, mul_smul_comm, smul_comm (binSign (s ⬝ᵥ g))]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft g) _ _ fun h => ?_
  rw [Equiv.coe_addLeft, mul_smul_comm, xOp_mul, ← add_vecMul, smul_smul, dotProduct_add,
    AddChar.map_add_eq_mul, ← mul_assoc, binSign_mul_self, one_mul]

omit [Fintype V] [DecidableEq V] in
theorem zOp_mul_plaqProj (f t : F → ZMod 2) :
    zOp (C.d2 *ᵥ f) * C.plaqProj t = binSign (t ⬝ᵥ f) • C.plaqProj t := by
  rw [plaqProj, mul_smul_comm, smul_comm (binSign (t ⬝ᵥ f))]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft f) _ _ fun h => ?_
  rw [Equiv.coe_addLeft, mul_smul_comm, zOp_mul, ← mulVec_add, smul_smul, dotProduct_add,
    AddChar.map_add_eq_mul, ← mul_assoc, binSign_mul_self, one_mul]

theorem starProj_commute_plaqProj (s : V → ZMod 2) (t : F → ZMod 2) :
    Commute (C.starProj s) (C.plaqProj t) :=
  .smul_left (.smul_right (.sum_left _ _ _ fun g _ => .sum_right _ _ _ fun f _ =>
    .smul_left (.smul_right (C.xOp_commute_zOp g f) _) _) _) _

omit [Fintype F] [DecidableEq F] in
theorem starProj_mul_starProj (s s' : V → ZMod 2) :
    C.starProj s * C.starProj s' = if s = s' then C.starProj s' else 0 := by
  have h : C.starProj s * C.starProj s'
      = (((2 : ℂ) ^ Fintype.card V)⁻¹ * ∑ g : V → ZMod 2, binSign (g ⬝ᵥ (s + s')))
        • C.starProj s' := by
    conv_lhs => rw [starProj]
    simp only [smul_mul_assoc, Finset.sum_mul, C.xOp_mul_starProj, smul_smul, ← sum_smul,
      dotProduct_comm _ (s + s'), add_dotProduct, AddChar.map_add_eq_mul]
  have h0 : s + s' = 0 ↔ s = s' := by
    rw [eq_comm, eq_add_binary_iff, zero_add, eq_comm]
  rw [h, sum_binSign_dotProduct]
  simp only [h0]
  split_ifs
  · rw [inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  · rw [mul_zero, zero_smul]

omit [Fintype V] [DecidableEq V] in
theorem plaqProj_mul_plaqProj (t t' : F → ZMod 2) :
    C.plaqProj t * C.plaqProj t' = if t = t' then C.plaqProj t' else 0 := by
  have h : C.plaqProj t * C.plaqProj t'
      = (((2 : ℂ) ^ Fintype.card F)⁻¹ * ∑ f : F → ZMod 2, binSign (f ⬝ᵥ (t + t')))
        • C.plaqProj t' := by
    conv_lhs => rw [plaqProj]
    simp only [smul_mul_assoc, Finset.sum_mul, C.zOp_mul_plaqProj, smul_smul, ← sum_smul,
      dotProduct_comm _ (t + t'), add_dotProduct, AddChar.map_add_eq_mul]
  have h0 : t + t' = 0 ↔ t = t' := by
    rw [eq_comm, eq_add_binary_iff, zero_add, eq_comm]
  rw [h, sum_binSign_dotProduct]
  simp only [h0]
  split_ifs
  · rw [inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  · rw [mul_zero, zero_smul]

/-- Sectors of different syndromes are orthogonal, and each sector is a projector. -/
theorem sector_mul_sector (s s' : V → ZMod 2) (t t' : F → ZMod 2) :
    C.sector s t * C.sector s' t' = if s = s' ∧ t = t' then C.sector s' t' else 0 := by
  rw [sector, sector, mul_assoc, ← mul_assoc (C.plaqProj t),
    ← (C.starProj_commute_plaqProj s' t).eq, mul_assoc, ← mul_assoc, C.starProj_mul_starProj,
    C.plaqProj_mul_plaqProj, ite_and]
  split_ifs <;> simp

omit [Fintype F] [DecidableEq F] [DecidableEq E] in
theorem sum_starProj : ∑ s, C.starProj s = 1 := by
  have h : ∀ g : V → ZMod 2, ∑ s : V → ZMod 2, binSign (s ⬝ᵥ g) • xOp (g ᵥ* C.d1)
      = if g = 0 then (2 : ℂ) ^ Fintype.card V • (1 : QubitOp E) else 0 := fun g => by
    rw [← sum_smul, sum_binSign_dotProduct]
    split_ifs with hg
    · rw [hg, zero_vecMul, xOp_zero]
    · rw [zero_smul]
  simp only [starProj, ← smul_sum]
  rw [sum_comm]
  simp only [h, sum_ite_eq', mem_univ, ite_true]
  rw [inv_smul_smul₀ (pow_ne_zero _ two_ne_zero)]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem sum_plaqProj : ∑ t, C.plaqProj t = 1 := by
  have h : ∀ f : F → ZMod 2, ∑ t : F → ZMod 2, binSign (t ⬝ᵥ f) • zOp (C.d2 *ᵥ f)
      = if f = 0 then (2 : ℂ) ^ Fintype.card F • (1 : QubitOp E) else 0 := fun f => by
    rw [← sum_smul, sum_binSign_dotProduct]
    split_ifs with hf
    · rw [hf, mulVec_zero, zOp_zero]
    · rw [zero_smul]
  simp only [plaqProj, ← smul_sum]
  rw [sum_comm]
  simp only [h, sum_ite_eq', mem_univ, ite_true]
  rw [inv_smul_smul₀ (pow_ne_zero _ two_ne_zero)]

/-- **The sectors decompose the space.** -/
theorem sum_sector : ∑ s, ∑ t, C.sector s t = 1 := by
  simp only [sector, ← Finset.mul_sum, C.sum_plaqProj, mul_one, C.sum_starProj]

theorem star_mul_sector (v : V) (s : V → ZMod 2) (t : F → ZMod 2) :
    C.starOp v * C.sector s t = binSign (s v) • C.sector s t := by
  rw [C.star_eq_xOp, sector, ← mul_assoc, C.xOp_mul_starProj, dotProduct_single_one,
    smul_mul_assoc]

theorem plaq_mul_sector (p : F) (s : V → ZMod 2) (t : F → ZMod 2) :
    C.plaqOp p * C.sector s t = binSign (t p) • C.sector s t := by
  rw [C.plaq_eq_zOp, sector, ← mul_assoc,
    ← show C.starProj s * zOp (C.d2 *ᵥ Pi.single p 1)
        = zOp (C.d2 *ᵥ Pi.single p 1) * C.starProj s from
      (Commute.smul_left (.sum_left _ _ _ fun g _ =>
        .smul_left (C.xOp_commute_zOp g _) _) _).eq,
    mul_assoc, C.zOp_mul_plaqProj, dotProduct_single_one, mul_smul_comm]

/-! ### Which sectors are not empty -/

/-- `(s, t)` is a syndrome: `s = ∂b` for a chain `b`, and `t = δa` for a set of edges `a`. -/
def IsSyndrome (s : V → ZMod 2) (t : F → ZMod 2) : Prop :=
  s ∈ LinearMap.range C.d1.mulVecLin ∧ t ∈ LinearMap.range C.d2.vecMulLinear

omit [DecidableEq E] [DecidableEq V] [DecidableEq F] [Fintype V] [Fintype F] in
theorem isSyndrome_zero : C.IsSyndrome 0 0 := ⟨zero_mem _, zero_mem _⟩

theorem trace_sector_eq_sum (s : V → ZMod 2) (t : F → ZMod 2) :
    (C.sector s t).trace
      = ((2 : ℂ) ^ Fintype.card V)⁻¹ * ((2 : ℂ) ^ Fintype.card F)⁻¹ * (2 : ℂ) ^ Fintype.card E
        * ((∑ g ∈ univ.filter fun g => g ᵥ* C.d1 = 0, binSign (s ⬝ᵥ g))
          * ∑ f ∈ univ.filter fun f => C.d2 *ᵥ f = 0, binSign (t ⬝ᵥ f)) := by
  have h : ∀ (g : V → ZMod 2) (f : F → ZMod 2), (xOp (g ᵥ* C.d1) * zOp (C.d2 *ᵥ f)).trace
      = if g ᵥ* C.d1 = 0 ∧ C.d2 *ᵥ f = 0 then (2 : ℂ) ^ Fintype.card E else 0 :=
    fun g f => trace_pauliOp _ _
  have key : Matrix.trace ((∑ g : V → ZMod 2, binSign (s ⬝ᵥ g) • xOp (g ᵥ* C.d1))
        * (∑ f : F → ZMod 2, binSign (t ⬝ᵥ f) • zOp (C.d2 *ᵥ f)))
      = (2 : ℂ) ^ Fintype.card E
        * ((∑ g : V → ZMod 2, if g ᵥ* C.d1 = 0 then binSign (s ⬝ᵥ g) else 0)
          * ∑ f : F → ZMod 2, if C.d2 *ᵥ f = 0 then binSign (t ⬝ᵥ f) else 0) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, trace_sum, Finset.mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [trace_sum, Finset.mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [smul_mul_smul_comm, trace_smul, h, smul_eq_mul]
    by_cases hg : g ᵥ* C.d1 = 0 <;> by_cases hf : C.d2 *ᵥ f = 0 <;> simp [hg, hf, mul_comm]
  rw [sector, starProj, plaqProj, smul_mul_smul_comm, trace_smul, smul_eq_mul, key, sum_filter,
    sum_filter]
  ring

/-- **The dimension of a sector**: `|H₁|` if `(s, t)` is a syndrome, zero otherwise. -/
theorem trace_sector (s : V → ZMod 2) (t : F → ZMod 2) [Decidable (C.IsSyndrome s t)] :
    (C.sector s t).trace = if C.IsSyndrome s t then (Nat.card C.Homology : ℂ) else 0 := by
  classical
  have h1 : s ∈ LinearMap.range C.d1.mulVecLin
      ↔ ∀ g ∈ LinearMap.ker C.d1.vecMulLinear, s ⬝ᵥ g = 0 := by
    rw [mem_range_mulVecLin_iff]
    exact forall_congr' fun w => by rw [dotProduct_comm]; rfl
  have h2 : t ∈ LinearMap.range C.d2.vecMulLinear ↔ ∀ f ∈ LinearMap.ker C.d2.mulVecLin,
      t ⬝ᵥ f = 0 := mem_range_vecMulLinear_iff _ _
  rw [C.trace_sector_eq_sum,
    sum_filter_binSign (LinearMap.ker C.d1.vecMulLinear) s (fun g => g ᵥ* C.d1 = 0)
      fun g => Iff.rfl,
    sum_filter_binSign (LinearMap.ker C.d2.mulVecLin) t (fun f => C.d2 *ᵥ f = 0)
      fun f => Iff.rfl]
  simp only [← h1, ← h2]
  by_cases h : C.IsSyndrome s t
  swap
  · rw [ite_eq_right h]
    rcases not_and_or.1 h with hs | ht
    · rw [ite_eq_right hs, zero_mul, mul_zero]
    · rw [ite_eq_right ht, mul_zero, mul_zero]
  rw [ite_eq_left h, ite_eq_left h.1, ite_eq_left h.2]
  have hV := natCard_ker_mul_natCard_range C.d1.vecMulLinear
  have hF := natCard_ker_mul_natCard_range C.d2.mulVecLin
  rw [natCard_range_vecMulLinear, Nat.card_eq_fintype_card (α := V → ZMod 2), Fintype.card_fun,
    ZMod.card] at hV
  rw [Nat.card_eq_fintype_card (α := F → ZMod 2), Fintype.card_fun, ZMod.card] at hF
  have hH := C.natCard_homology_mul
  have key : Nat.card (LinearMap.ker C.d1.vecMulLinear)
      * Nat.card (LinearMap.ker C.d2.mulVecLin) * 2 ^ Fintype.card E
      = Nat.card C.Homology * (2 ^ Fintype.card V * 2 ^ Fintype.card F) := by
    rw [← hH, ← hV, ← hF]
    ring
  have keyc := congrArg (Nat.cast (R := ℂ)) key
  push_cast at keyc
  field_simp
  linear_combination keyc

omit [Fintype F] [DecidableEq F] [DecidableEq E] in
theorem isHermitian_starProj (s : V → ZMod 2) : (C.starProj s)ᴴ = C.starProj s := by
  rw [starProj, conjTranspose_smul, conjTranspose_sum, star_inv₀, star_pow, star_ofNat]
  exact congrArg _ (sum_congr rfl fun g _ => by
    rw [conjTranspose_smul, conjTranspose_xOp, star_binSign])

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem isHermitian_plaqProj (t : F → ZMod 2) : (C.plaqProj t)ᴴ = C.plaqProj t := by
  rw [plaqProj, conjTranspose_smul, conjTranspose_sum, star_inv₀, star_pow, star_ofNat]
  exact congrArg _ (sum_congr rfl fun f _ => by
    rw [conjTranspose_smul, conjTranspose_zOp, star_binSign])

omit [Fintype F] [DecidableEq F] in
/-- A flip `Z^b` changes the syndrome of the stars by `∂b`. -/
theorem starProj_mul_zOp (s : V → ZMod 2) (b : E → ZMod 2) :
    C.starProj s * zOp b = zOp b * C.starProj (s + C.d1 *ᵥ b) := by
  rw [starProj, starProj, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  refine congrArg _ (sum_congr rfl fun g _ => ?_)
  have h : xOp (g ᵥ* C.d1) * zOp b = binSign (g ⬝ᵥ C.d1 *ᵥ b) • (zOp b * xOp (g ᵥ* C.d1)) := by
    rw [zOp_mul_xOp, ← dotProduct_mulVec, smul_smul, binSign_mul_self, one_smul]
  rw [smul_mul_assoc, mul_smul_comm, h, smul_smul, add_dotProduct, dotProduct_comm (C.d1 *ᵥ b),
    AddChar.map_add_eq_mul]

omit [Fintype V] [DecidableEq V] in
/-- A flip `X^a` changes the syndrome of the plaquettes by `δa`. -/
theorem plaqProj_mul_xOp (t : F → ZMod 2) (a : E → ZMod 2) :
    C.plaqProj t * xOp a = xOp a * C.plaqProj (t + C.dual.d1 *ᵥ a) := by
  rw [plaqProj, plaqProj, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  refine congrArg _ (sum_congr rfl fun f _ => ?_)
  have h : zOp (C.d2 *ᵥ f) * xOp a
      = binSign (f ⬝ᵥ C.dual.d1 *ᵥ a) • (xOp a * zOp (C.d2 *ᵥ f)) := by
    rw [zOp_mul_xOp, dotProduct_mulVec a, dotProduct_comm f]
    change _ = binSign ((C.d2ᵀ *ᵥ a) ⬝ᵥ f) • _
    rw [mulVec_transpose]
  rw [smul_mul_assoc, mul_smul_comm, h, smul_smul, add_dotProduct,
    dotProduct_comm (C.dual.d1 *ᵥ a), AddChar.map_add_eq_mul]

/-- The sector projectors are Hermitian. -/
theorem isHermitian_sector (s : V → ZMod 2) (t : F → ZMod 2) : (C.sector s t).IsHermitian := by
  change (C.sector s t)ᴴ = C.sector s t
  rw [sector, conjTranspose_mul, C.isHermitian_starProj, C.isHermitian_plaqProj,
    (C.starProj_commute_plaqProj s t).eq]

/-- A sector is not empty exactly if its labels are a syndrome. -/
theorem sector_ne_zero_iff (s : V → ZMod 2) (t : F → ZMod 2) :
    C.sector s t ≠ 0 ↔ C.IsSyndrome s t := by
  classical
  have hH : (C.sector s t)ᴴ = C.sector s t := C.isHermitian_sector s t
  have hP : (C.sector s t)ᴴ * C.sector s t = C.sector s t := by
    rw [hH, C.sector_mul_sector, ite_eq_left ⟨rfl, rfl⟩]
  have h := C.trace_sector s t
  rw [Ne, ← trace_conjTranspose_mul_self_eq_zero_iff, hP, h]
  split_ifs with hs
  · exact iff_of_true (Nat.cast_ne_zero.2 Nat.card_pos.ne') hs
  · exact iff_of_false (not_not_intro rfl) hs

end Complex2

end PhysicsMath.CondensedMatter.ToricCode
