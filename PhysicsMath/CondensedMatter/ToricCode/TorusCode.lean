module

public import PhysicsMath.CondensedMatter.ToricCode.Indistinguishability
public import PhysicsMath.CondensedMatter.ToricCode.Torus

/-!
# The toric code as an error-correcting code

On the `L₁ × L₂` torus, no set of fewer than `min L₁ L₂` edges contains a logical operator. Hence
no operator of such a set distinguishes the four ground states, and noise whose errors act on
fewer than `min L₁ L₂ / 2` edges can be undone. Both bounds are sharp: a loop around the torus
acts nontrivially on the ground space, and its two halves cannot both be corrected.

## Physical assumptions
None beyond the postulates of quantum mechanics.

## Main results
- `exists_cycle_decomposition`, `exists_cocycle_decomposition`: the loops around the two
  directions generate the homology and the cohomology
- `torus_hasDistance`: the code distance is at least `min L₁ L₂`
- `torus_groundProj_mul_mul_groundProj`, `torus_isCorrectable`: no local order parameter, and
  error correction
- `torus_basis_groundSpace`: the four ground states written out
- `torus_exists_logical`: an operator of `min L₁ L₂` edges that is not a number on the ground
  space
- `torus_exists_not_isCorrectable`: two errors of at most `(min L₁ L₂ + 1) / 2` edges that
  cannot both be corrected

## References
- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Phys. 303, 2 (2003)
- E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*,
  J. Math. Phys. 43, 4452 (2002)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody
  PhysicsMath.QuantumMechanics.Channels

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-! ### Generators of homology and cohomology -/

/-- A boundary meets a closed dual loop in an even number of edges. -/
private theorem dotProduct_eq_zero_of_mem_boundaries {V E F : Type*} [Fintype V] [Fintype E]
    [Fintype F] (C : Complex2 V E F) {w b : E → ZMod 2} (hw : w ᵥ* C.d2 = 0)
    (hb : b ∈ C.boundaries) : w ⬝ᵥ b = 0 := by
  obtain ⟨f, rfl⟩ := hb
  rw [mulVecLin_apply, dotProduct_mulVec, hw, zero_dotProduct]

private theorem dotProduct_eq_zero_of_mem_coboundaries {V E F : Type*} [Fintype V] [Fintype E]
    (C : Complex2 V E F) {a b : E → ZMod 2} (hb : C.d1 *ᵥ b = 0)
    (ha : a ∈ C.coboundaries) : a ⬝ᵥ b = 0 := by
  obtain ⟨g, rfl⟩ := ha
  rw [vecMulLinear_apply, ← dotProduct_mulVec, hb, dotProduct_zero]

/-- Every closed chain of the torus is a sum of the two loops around it and a boundary. -/
theorem exists_cycle_decomposition {b : TorusEdge L₁ L₂ → ZMod 2}
    (hb : (torus L₁ L₂).d1 *ᵥ b = 0) :
    ∃ c₁ c₂ : ZMod 2, b + (c₁ • latticeLoopX 0 + c₂ • latticeLoopY 0)
      ∈ (torus L₁ L₂).boundaries := by
  set C := torus L₁ L₂ with hC
  have hmem : ∀ c : ZMod 2 × ZMod 2,
      c.1 • latticeLoopX 0 + c.2 • latticeLoopY 0 ∈ C.cycles := fun c =>
    add_mem (C.cycles.smul_mem _ (d1_mulVec_latticeLoopX 0))
      (C.cycles.smul_mem _ (d1_mulVec_latticeLoopY 0))
  let φ : ZMod 2 × ZMod 2 → C.Homology := fun c => Submodule.Quotient.mk ⟨_, hmem c⟩
  have hinj : Function.Injective φ := by
    intro c c' h
    rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub, Submodule.subtype_apply,
      Submodule.subtype_apply, sub_binary] at h
    have h1 := dotProduct_eq_zero_of_mem_boundaries C (dualLoopX_vecMul_d2 0) h
    have h2 := dotProduct_eq_zero_of_mem_boundaries C (dualLoopY_vecMul_d2 0) h
    rw [dotProduct_comm] at h1 h2
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, latticeLoopX_dotProduct_dualLoopX,
      latticeLoopY_dotProduct_dualLoopY, latticeLoopX_dotProduct_dualLoopY,
      latticeLoopY_dotProduct_dualLoopX, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext (CharTwo.add_eq_zero.1 h1) (CharTwo.add_eq_zero.1 h2)
  have hsurj : Function.Surjective φ := by
    have : Finite C.Homology := Quotient.finite _
    refine (Nat.bijective_iff_injective_and_card φ).2 ⟨hinj, ?_⟩ |>.surjective
    rw [torus_natCard_homology, Nat.card_prod, Nat.card_zmod]
  obtain ⟨c, hc⟩ := hsurj (Submodule.Quotient.mk ⟨b, hb⟩)
  refine ⟨c.1, c.2, ?_⟩
  have h := (Submodule.Quotient.eq _).1 hc.symm
  rwa [Submodule.mem_comap, map_sub, Submodule.subtype_apply, Submodule.subtype_apply,
    sub_binary] at h

/-- Every closed dual loop of the torus is a sum of the two dual loops around it and a
coboundary. -/
theorem exists_cocycle_decomposition {a : TorusEdge L₁ L₂ → ZMod 2}
    (ha : a ᵥ* (torus L₁ L₂).d2 = 0) :
    ∃ c₁ c₂ : ZMod 2, a + (c₁ • dualLoopX 0 + c₂ • dualLoopY 0)
      ∈ (torus L₁ L₂).coboundaries := by
  set C := torus L₁ L₂ with hC
  have hmem : ∀ c : ZMod 2 × ZMod 2,
      c.1 • dualLoopX 0 + c.2 • dualLoopY 0 ∈ C.dual.cycles := fun c =>
    add_mem (C.dual.cycles.smul_mem _ (C.mem_dual_cycles_iff.2 (dualLoopX_vecMul_d2 0)))
      (C.dual.cycles.smul_mem _ (C.mem_dual_cycles_iff.2 (dualLoopY_vecMul_d2 0)))
  let φ : ZMod 2 × ZMod 2 → C.dual.Homology := fun c => Submodule.Quotient.mk ⟨_, hmem c⟩
  have hinj : Function.Injective φ := by
    intro c c' h
    rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub, Submodule.subtype_apply,
      Submodule.subtype_apply, sub_binary, C.dual_boundaries] at h
    have h1 := dotProduct_eq_zero_of_mem_coboundaries C (d1_mulVec_latticeLoopX 0) h
    have h2 := dotProduct_eq_zero_of_mem_coboundaries C (d1_mulVec_latticeLoopY 0) h
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (dualLoopX _),
      dotProduct_comm (dualLoopY _), latticeLoopX_dotProduct_dualLoopX,
      latticeLoopY_dotProduct_dualLoopY, latticeLoopX_dotProduct_dualLoopY,
      latticeLoopY_dotProduct_dualLoopX, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext (CharTwo.add_eq_zero.1 h1) (CharTwo.add_eq_zero.1 h2)
  have hsurj : Function.Surjective φ := by
    have : Finite C.dual.Homology := Quotient.finite _
    refine (Nat.bijective_iff_injective_and_card φ).2 ⟨hinj, ?_⟩ |>.surjective
    rw [C.natCard_homology_dual, torus_natCard_homology, Nat.card_prod, Nat.card_zmod]
  obtain ⟨c, hc⟩ := hsurj (Submodule.Quotient.mk ⟨a, C.mem_dual_cycles_iff.2 ha⟩)
  refine ⟨c.1, c.2, ?_⟩
  have h := (Submodule.Quotient.eq _).1 hc.symm
  rwa [Submodule.mem_comap, map_sub, Submodule.subtype_apply, Submodule.subtype_apply,
    sub_binary, C.dual_boundaries] at h

/-! ### The distance -/

/-- A string that vanishes outside fewer than `n` edges misses one of `n` parallel loops. -/
private theorem exists_dotProduct_eq_zero {n : ℕ} [NeZero n] {E : Type*} [Fintype E]
    {S : Finset E} (hS : #S < n) (π : E → ZMod n) {a : E → ZMod 2} (ha : VanishesOn a S)
    (loop : ZMod n → E → ZMod 2) (hl : ∀ k e, π e ≠ k → loop k e = 0) :
    ∃ k, a ⬝ᵥ loop k = 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, k ∉ S.image π := by
    by_contra hc
    push Not at hc
    have h : #(univ : Finset (ZMod n)) ≤ #(S.image π) := card_le_card fun k _ => hc k
    rw [card_univ, ZMod.card] at h
    exact absurd (h.trans card_image_le) (not_le.2 hS)
  refine ⟨k, sum_eq_zero fun e _ => ?_⟩
  by_cases he : e ∈ S
  · rw [hl k e fun h => hk (mem_image.2 ⟨e, he, h⟩), mul_zero]
  · rw [ha e he, zero_mul]

/-- **The distance of the toric code** is at least `min L₁ L₂`. -/
theorem torus_hasDistance : (torus L₁ L₂).HasDistance (min L₁ L₂) := by
  intro S hS
  have h1 : #S < L₁ := hS.trans_le (min_le_left _ _)
  have h2 : #S < L₂ := hS.trans_le (min_le_right _ _)
  set C := torus L₁ L₂ with hC
  refine ⟨fun b hbS hb => (mem_range_mulVecLin_iff _ _).2 fun w hw => ?_,
    fun a haS ha => (mem_range_vecMulLinear_iff _ _).2 fun z hz => ?_⟩
  · -- the chain `b` meets every closed dual loop evenly
    obtain ⟨c₁, c₂, hc⟩ := exists_cocycle_decomposition hw
    have hx : b ⬝ᵥ dualLoopX 0 = 0 := by
      obtain ⟨k, hk⟩ := exists_dotProduct_eq_zero h1 (fun e => e.1.1) hbS dualLoopX
        fun k e h => ite_eq_right fun h' => h h'.2
      have h := dotProduct_eq_zero_of_mem_coboundaries C hb (dualLoopX_add_mem k)
      rw [add_dotProduct, dotProduct_comm, hk, zero_add, dotProduct_comm] at h
      exact h
    have hy : b ⬝ᵥ dualLoopY 0 = 0 := by
      obtain ⟨k, hk⟩ := exists_dotProduct_eq_zero h2 (fun e => e.1.2) hbS dualLoopY
        fun k e h => ite_eq_right fun h' => h h'.2
      have h := dotProduct_eq_zero_of_mem_coboundaries C hb (dualLoopY_add_mem k)
      rw [add_dotProduct, dotProduct_comm, hk, zero_add, dotProduct_comm] at h
      exact h
    have h := dotProduct_eq_zero_of_mem_coboundaries C hb hc
    rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm
      (dualLoopX 0), dotProduct_comm (dualLoopY 0), hx, hy, smul_zero, smul_zero, add_zero,
      add_zero] at h
    exact h
  · -- the dual chain `a` meets every closed chain evenly
    obtain ⟨c₁, c₂, hc⟩ := exists_cycle_decomposition hz
    have hx : a ⬝ᵥ latticeLoopX 0 = 0 := by
      obtain ⟨k, hk⟩ := exists_dotProduct_eq_zero h2 (fun e => e.1.2) haS latticeLoopX
        fun k e h => ite_eq_right fun h' => h h'.2
      have h := dotProduct_eq_zero_of_mem_boundaries C ha (latticeLoopX_add_mem k)
      rwa [dotProduct_add, hk, zero_add] at h
    have hy : a ⬝ᵥ latticeLoopY 0 = 0 := by
      obtain ⟨k, hk⟩ := exists_dotProduct_eq_zero h1 (fun e => e.1.1) haS latticeLoopY
        fun k e h => ite_eq_right fun h' => h h'.2
      have h := dotProduct_eq_zero_of_mem_boundaries C ha (latticeLoopY_add_mem k)
      rwa [dotProduct_add, hk, zero_add] at h
    have h := dotProduct_eq_zero_of_mem_boundaries C ha hc
    rwa [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, hx, hy, smul_zero,
      smul_zero, add_zero, add_zero] at h

/-- No operator of fewer than `min L₁ L₂` edges distinguishes the ground states. -/
theorem torus_groundProj_mul_mul_groundProj {S : Finset (TorusEdge L₁ L₂)}
    (hS : #S < min L₁ L₂) {O : QubitOp (TorusEdge L₁ L₂)} (hO : IsSupportedOn S O) :
    ∃ c : ℂ, (torus L₁ L₂).groundProj * O * (torus L₁ L₂).groundProj
      = c • (torus L₁ L₂).groundProj :=
  (torus L₁ L₂).groundProj_mul_mul_groundProj (torus_hasDistance S hS) hO

/-- Noise whose errors act on fewer than `min L₁ L₂ / 2` edges each can be undone on the ground
space. -/
theorem torus_isCorrectable {ι : Type*} [Fintype ι] (K : ι → QubitOp (TorusEdge L₁ L₂))
    (S : ι → Finset (TorusEdge L₁ L₂)) (hK : ∀ i, IsSupportedOn (S i) (K i))
    (hS : ∀ i, 2 * #(S i) < min L₁ L₂)
    (htr : (torus L₁ L₂).groundProj * (∑ i, (K i)ᴴ * K i) * (torus L₁ L₂).groundProj
      = (torus L₁ L₂).groundProj) :
    IsCorrectable (Complex2.toHilbert (torus L₁ L₂).groundProj)
      fun i => Complex2.toHilbert (K i) :=
  (torus L₁ L₂).isCorrectable_of_hasDistance torus_hasDistance K S hK hS htr

/-! ### The four ground states -/

/-- **The four ground states**: the loop states of the empty set, of the two loops around the
torus on the dual lattice, and of their sum, form a basis of the ground space. -/
theorem torus_basis_groundSpace :
    ∃ b : Module.Basis (ZMod 2 × ZMod 2) ℂ (torus L₁ L₂).groundSpace,
      ∀ c, (b c : (TorusEdge L₁ L₂ → ZMod 2) → ℂ)
        = (torus L₁ L₂).loopState (c.1 • dualLoopX 0 + c.2 • dualLoopY 0) := by
  set C := torus L₁ L₂ with hC
  have hmem : ∀ c : ZMod 2 × ZMod 2,
      c.1 • dualLoopX 0 + c.2 • dualLoopY 0 ∈ C.dual.cycles := fun c =>
    add_mem (C.dual.cycles.smul_mem _ (C.mem_dual_cycles_iff.2 (dualLoopX_vecMul_d2 0)))
      (C.dual.cycles.smul_mem _ (C.mem_dual_cycles_iff.2 (dualLoopY_vecMul_d2 0)))
  let e : ZMod 2 × ZMod 2 → C.dual.Homology := fun c => Submodule.Quotient.mk ⟨_, hmem c⟩
  have hsurj : Function.Surjective e := by
    intro h
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    obtain ⟨c₁, c₂, hc⟩ := exists_cocycle_decomposition (C.mem_dual_cycles_iff.1 ha)
    refine ⟨(c₁, c₂), (Submodule.Quotient.eq _).2 ?_⟩
    rw [Submodule.mem_comap, map_sub, Submodule.subtype_apply, Submodule.subtype_apply,
      sub_binary, C.dual_boundaries, add_comm]
    exact hc
  have : Finite C.dual.Homology := Quotient.finite _
  have hbij : Function.Bijective e := by
    refine (Nat.bijective_iff_surjective_and_card e).2 ⟨hsurj, ?_⟩
    rw [C.natCard_homology_dual, torus_natCard_homology, Nat.card_prod, Nat.card_zmod]
  obtain ⟨b, hb⟩ := C.basis_groundSpace
  refine ⟨b.reindex (Equiv.ofBijective e hbij).symm, fun c => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply, hb,
    C.loopState_eq_iff]
  have hout : (Submodule.Quotient.mk (e c).out : C.dual.Homology) = e c := Quotient.out_eq _
  have h := (Submodule.Quotient.eq _).1 hout
  rw [Submodule.mem_comap, map_sub, Submodule.subtype_apply, Submodule.subtype_apply,
    sub_binary] at h
  exact C.dual_boundaries ▸ h

/-! ### Sharpness -/

private theorem latticeLoopX_not_mem :
    (latticeLoopX 0 : TorusEdge L₁ L₂ → ZMod 2) ∉ (torus L₁ L₂).boundaries := fun h => by
  have h1 := dotProduct_eq_zero_of_mem_boundaries _ (dualLoopX_vecMul_d2 0) h
  rw [dotProduct_comm, latticeLoopX_dotProduct_dualLoopX] at h1
  exact one_ne_zero h1

private theorem latticeLoopY_not_mem :
    (latticeLoopY 0 : TorusEdge L₁ L₂ → ZMod 2) ∉ (torus L₁ L₂).boundaries := fun h => by
  have h1 := dotProduct_eq_zero_of_mem_boundaries _ (dualLoopY_vecMul_d2 0) h
  rw [dotProduct_comm, latticeLoopY_dotProduct_dualLoopY] at h1
  exact one_ne_zero h1

/-- A nontrivial closed loop of exactly `min L₁ L₂` edges. -/
private theorem exists_short_loop :
    ∃ (S : Finset (TorusEdge L₁ L₂)) (b : TorusEdge L₁ L₂ → ZMod 2), #S = min L₁ L₂ ∧
      VanishesOn b S ∧ (torus L₁ L₂).d1 *ᵥ b = 0 ∧ b ∉ (torus L₁ L₂).boundaries := by
  classical
  rcases le_total L₁ L₂ with h | h
  · refine ⟨univ.image fun k : ZMod L₁ => ((k, 0), 0), latticeLoopX 0, ?_, fun e he => ?_,
      d1_mulVec_latticeLoopX 0, latticeLoopX_not_mem⟩
    · rw [card_image_of_injective _ fun a b hab => by simpa using hab, card_univ, ZMod.card,
        min_eq_left h]
    · refine ite_eq_right fun ⟨h0, h1⟩ => he (mem_image.2 ⟨e.1.1, mem_univ _, ?_⟩)
      exact Prod.ext (Prod.ext rfl h1.symm) h0.symm
  · refine ⟨univ.image fun k : ZMod L₂ => ((0, k), 1), latticeLoopY 0, ?_, fun e he => ?_,
      d1_mulVec_latticeLoopY 0, latticeLoopY_not_mem⟩
    · rw [card_image_of_injective _ fun a b hab => by simpa using hab, card_univ, ZMod.card,
        min_eq_right h]
    · refine ite_eq_right fun ⟨h0, h1⟩ => he (mem_image.2 ⟨e.1.2, mem_univ _, ?_⟩)
      exact Prod.ext (Prod.ext h1.symm rfl) h0.symm

/-- **Sharpness**: an operator of `min L₁ L₂` edges that is not a number on the ground space. -/
theorem torus_exists_logical :
    ∃ (S : Finset (TorusEdge L₁ L₂)) (O : QubitOp (TorusEdge L₁ L₂)), #S = min L₁ L₂ ∧
      IsSupportedOn S O ∧ ∀ c : ℂ,
        (torus L₁ L₂).groundProj * O * (torus L₁ L₂).groundProj
          ≠ c • (torus L₁ L₂).groundProj := by
  obtain ⟨S, b, hS, hbS, hb, hnb⟩ := exists_short_loop (L₁ := L₁) (L₂ := L₂)
  refine ⟨S, zOp b, hS, ?_, (torus L₁ L₂).groundProj_mul_zOp_ne_smul hb hnb⟩
  have h := isSupportedOn_pauliOp (a := 0) (fun _ _ => rfl) hbS
  rwa [pauliOp, xOp_zero, one_mul] at h

/-- **Sharpness of the threshold**: there are two errors, each on at most `(min L₁ L₂ + 1) / 2`
edges, that cannot both be corrected. -/
theorem torus_exists_not_isCorrectable :
    ∃ (S₁ S₂ : Finset (TorusEdge L₁ L₂)) (K₁ K₂ : QubitOp (TorusEdge L₁ L₂)),
      2 * #S₁ ≤ min L₁ L₂ + 1 ∧ 2 * #S₂ ≤ min L₁ L₂ + 1 ∧
      IsSupportedOn S₁ K₁ ∧ IsSupportedOn S₂ K₂ ∧
      ¬ IsCorrectable (Complex2.toHilbert (torus L₁ L₂).groundProj)
        ![Complex2.toHilbert K₁, Complex2.toHilbert K₂] := by
  classical
  obtain ⟨S, b, hS, hbS, hb, hnb⟩ := exists_short_loop (L₁ := L₁) (L₂ := L₂)
  obtain ⟨S₁, hS₁, hcard⟩ := exists_subset_card_eq (s := S) (n := (#S + 1) / 2) (by omega)
  set b₁ : TorusEdge L₁ L₂ → ZMod 2 := fun e => if e ∈ S₁ then b e else 0 with hb₁
  set b₂ : TorusEdge L₁ L₂ → ZMod 2 := fun e => if e ∈ S₁ then 0 else b e with hb₂
  have hsum : b₁ + b₂ = b := funext fun e => by
    rw [Pi.add_apply, hb₁, hb₂]
    dsimp only
    split_ifs
    exacts [add_zero _, zero_add _]
  have hsupp : ∀ (T : Finset (TorusEdge L₁ L₂)) (c : TorusEdge L₁ L₂ → ZMod 2),
      VanishesOn c T → IsSupportedOn T (zOp c) := fun T c hc => by
    have h := isSupportedOn_pauliOp (a := 0) (fun _ _ => rfl) hc
    rwa [pauliOp, xOp_zero, one_mul] at h
  refine ⟨S₁, S \ S₁, zOp b₁, zOp b₂, by omega, ?_, hsupp _ _ fun e he => ite_eq_right he,
    hsupp _ _ fun e he => ?_,
    (torus L₁ L₂).not_isCorrectable_of_cycle (hsum ▸ hb) (hsum ▸ hnb)⟩
  · rw [card_sdiff_of_subset hS₁]
    omega
  · rw [hb₂]
    dsimp only
    split_ifs with h
    · rfl
    · exact hbS e fun hc => he (mem_sdiff.2 ⟨hc, h⟩)

end PhysicsMath.CondensedMatter.ToricCode
