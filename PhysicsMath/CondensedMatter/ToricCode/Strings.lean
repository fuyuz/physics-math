module

public import PhysicsMath.CondensedMatter.ToricCode.Indistinguishability

/-!
# String operators and anyons

The operator `Z^b` of a chain of edges `b` creates violated stars, called `e` particles, exactly
at the ends `∂b` of the chain; `X^a` for a set `a` of edges of the dual lattice creates violated
plaquettes, `m` particles, at its ends `δa`. The energy counts the ends only, however long the
string is: the particles are not confined. On a state without plaquettes inside, the string can be
deformed. Moving an `e` particle around a closed string gives the sign `(-1)^n`, where `n` counts
the `m` particles enclosed.

A closed string commutes with the Hamiltonian: the loop operators act on the ground space.

## Physical assumptions
None beyond the postulates of quantum mechanics.

## Main results
- `HasSyndrome.zOp_mulVec`, `HasSyndrome.xOp_mulVec`: what strings do to the syndrome
- `HasSyndrome.hamiltonian_mulVec_zOp`: the energy of a string counts its ends only
- `commute_hamiltonian_zOp`, `commute_hamiltonian_xOp`: closed strings commute with `H`
- `zOp_mulVec_add_boundary`, `forall_zOp_mulVec_eq_iff`: a string can be deformed by boundaries,
  and only by boundaries
- `HasSyndrome.zOp_boundary_mulVec`, `HasSyndrome.xOp_coboundary_mulVec`: **braiding**
- `anyons_of_isSupportedOn`: an operator of the edges in `S` creates anyons only next to `S`, and
  only in the combinations allowed by the homology

## References
- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Phys. 303, 2 (2003)
- A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Phys. 321, 2 (2006)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody

namespace Complex2

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq E]
  (C : Complex2 V E F)

/-! ### Strings and the terms of the Hamiltonian -/

omit [Fintype V] [Fintype F] in
/-- `A_v Z^b = (-1)^((∂b) v) Z^b A_v`. -/
theorem starOp_mul_zOp (v : V) (b : E → ZMod 2) :
    C.starOp v * zOp b = binSign ((C.d1 *ᵥ b) v) • (zOp b * C.starOp v) := by
  rw [starOp, zOp_mul_xOp, smul_smul, show (C.d1 *ᵥ b) v = C.d1 v ⬝ᵥ b from rfl,
    binSign_mul_self, one_smul]

omit [Fintype V] [Fintype F] in
/-- `B_p X^a = (-1)^((δa) p) X^a B_p`. -/
theorem plaqOp_mul_xOp (p : F) (a : E → ZMod 2) :
    C.plaqOp p * xOp a = binSign ((a ᵥ* C.d2) p) • (xOp a * C.plaqOp p) := by
  rw [plaqOp, zOp_mul_xOp]
  rfl

omit [Fintype V] [Fintype F] in
/-- **`Z^b` creates `e` particles at the ends of `b`.** -/
theorem HasSyndrome.zOp_mulVec {ψ : (E → ZMod 2) → ℂ} {s : V → ZMod 2} {t : F → ZMod 2}
    (h : C.HasSyndrome ψ s t) (b : E → ZMod 2) :
    C.HasSyndrome (zOp b *ᵥ ψ) (s + C.d1 *ᵥ b) t where
  star v := by
    rw [mulVec_mulVec, C.starOp_mul_zOp, smul_mulVec, ← mulVec_mulVec, h.star, mulVec_smul,
      smul_smul, ← AddChar.map_add_eq_mul, add_comm, Pi.add_apply]
  plaq p := by
    have hc : Commute (C.plaqOp p) (zOp b) := by
      rw [commute_iff_eq, plaqOp, zOp_mul, zOp_mul, add_comm]
    rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, h.plaq, mulVec_smul]

omit [Fintype V] [Fintype F] in
/-- **`X^a` creates `m` particles at the ends of the dual string `a`.** -/
theorem HasSyndrome.xOp_mulVec {ψ : (E → ZMod 2) → ℂ} {s : V → ZMod 2} {t : F → ZMod 2}
    (h : C.HasSyndrome ψ s t) (a : E → ZMod 2) :
    C.HasSyndrome (xOp a *ᵥ ψ) s (t + a ᵥ* C.d2) where
  star v := by
    have hc : Commute (C.starOp v) (xOp a) := by
      rw [commute_iff_eq, starOp, xOp_mul, xOp_mul, add_comm]
    rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, h.star, mulVec_smul]
  plaq p := by
    rw [mulVec_mulVec, C.plaqOp_mul_xOp, smul_mulVec, ← mulVec_mulVec, h.plaq, mulVec_smul,
      smul_smul, ← AddChar.map_add_eq_mul, add_comm, Pi.add_apply]

/-- **No confinement**: the energy of an open string counts its ends only, whatever its length
and shape. -/
theorem HasSyndrome.hamiltonian_mulVec_zOp {ψ : (E → ZMod 2) → ℂ} (h : C.HasSyndrome ψ 0 0)
    (b : E → ZMod 2) :
    C.hamiltonian *ᵥ (zOp b *ᵥ ψ)
      = ((C.groundEnergy + 2 * hammingNorm (C.d1 *ᵥ b) : ℝ) : ℂ) • (zOp b *ᵥ ψ) := by
  rw [(h.zOp_mulVec C b).hamiltonian_mulVec, zero_add, energy, hammingNorm_zero, Nat.cast_zero,
    add_zero]

/-- The energy of an open string of `X` on the dual lattice counts its ends only. -/
theorem HasSyndrome.hamiltonian_mulVec_xOp {ψ : (E → ZMod 2) → ℂ} (h : C.HasSyndrome ψ 0 0)
    (a : E → ZMod 2) :
    C.hamiltonian *ᵥ (xOp a *ᵥ ψ)
      = ((C.groundEnergy + 2 * hammingNorm (a ᵥ* C.d2) : ℝ) : ℂ) • (xOp a *ᵥ ψ) := by
  rw [(h.xOp_mulVec C a).hamiltonian_mulVec, zero_add, energy, hammingNorm_zero, Nat.cast_zero,
    zero_add]

/-! ### Closed strings -/

/-- A closed string of `Z` commutes with the Hamiltonian. -/
theorem commute_hamiltonian_zOp {b : E → ZMod 2} (hb : C.d1 *ᵥ b = 0) :
    Commute C.hamiltonian (zOp b) := by
  refine .sub_left (.neg_left (.sum_left _ _ _ fun v _ => ?_)) (.sum_left _ _ _ fun p _ => ?_)
  · rw [commute_iff_eq, C.starOp_mul_zOp, hb, Pi.zero_apply, AddChar.map_zero_eq_one, one_smul]
  · rw [commute_iff_eq, plaqOp, zOp_mul, zOp_mul, add_comm]

/-- A closed string of `X` on the dual lattice commutes with the Hamiltonian. -/
theorem commute_hamiltonian_xOp {a : E → ZMod 2} (ha : a ᵥ* C.d2 = 0) :
    Commute C.hamiltonian (xOp a) := by
  refine .sub_left (.neg_left (.sum_left _ _ _ fun v _ => ?_)) (.sum_left _ _ _ fun p _ => ?_)
  · rw [commute_iff_eq, starOp, xOp_mul, xOp_mul, add_comm]
  · rw [commute_iff_eq, C.plaqOp_mul_xOp, ha, Pi.zero_apply, AddChar.map_zero_eq_one, one_smul]

/-! ### Deforming strings, and braiding -/

variable [DecidableEq V] [DecidableEq F]

omit [Fintype V] [DecidableEq V] [DecidableEq F] in
/-- **Braiding** of `e` around `m`: a closed `Z` string that bounds the faces `f` acts by the sign
`(-1)^(t · f)`, the parity of the number of `m` particles on these faces. -/
theorem HasSyndrome.zOp_boundary_mulVec [Finite V] {ψ : (E → ZMod 2) → ℂ} {s : V → ZMod 2}
    {t : F → ZMod 2} (h : C.HasSyndrome ψ s t) (f : F → ZMod 2) :
    zOp (C.d2 *ᵥ f) *ᵥ ψ = binSign (t ⬝ᵥ f) • ψ := by
  have := Fintype.ofFinite V
  classical
  have hc : Commute (zOp (C.d2 *ᵥ f)) (C.starProj s) :=
    (Commute.smul_left (.sum_left _ _ _ fun g _ =>
      .smul_left (C.xOp_commute_zOp g f) _) _).symm
  conv_lhs => rw [← C.hasSyndrome_iff_sector_mulVec.1 h]
  rw [mulVec_mulVec, sector, ← mul_assoc, hc.eq, mul_assoc, C.zOp_mul_plaqProj, mul_smul_comm,
    smul_mulVec, ← sector, C.hasSyndrome_iff_sector_mulVec.1 h]

omit [Fintype F] [DecidableEq V] [DecidableEq F] in
/-- **Braiding** of `m` around `e`: a closed `X` string around the vertices `g` acts by the parity
of the number of `e` particles on these vertices. -/
theorem HasSyndrome.xOp_coboundary_mulVec [Finite F] {ψ : (E → ZMod 2) → ℂ} {s : V → ZMod 2}
    {t : F → ZMod 2} (h : C.HasSyndrome ψ s t) (g : V → ZMod 2) :
    xOp (g ᵥ* C.d1) *ᵥ ψ = binSign (s ⬝ᵥ g) • ψ := by
  have := Fintype.ofFinite F
  classical
  conv_lhs => rw [← C.hasSyndrome_iff_sector_mulVec.1 h]
  rw [mulVec_mulVec, sector, ← mul_assoc, C.xOp_mul_starProj, smul_mul_assoc, smul_mulVec,
    ← sector, C.hasSyndrome_iff_sector_mulVec.1 h]

omit [Fintype V] [DecidableEq V] [DecidableEq F] in
/-- Without `m` particles, a `Z` string can be deformed by the boundary of a set of faces. -/
theorem zOp_mulVec_add_boundary [Finite V] {ψ : (E → ZMod 2) → ℂ} {s : V → ZMod 2}
    (h : C.HasSyndrome ψ s 0) (b : E → ZMod 2) (f : F → ZMod 2) :
    zOp (b + C.d2 *ᵥ f) *ᵥ ψ = zOp b *ᵥ ψ := by
  have := Fintype.ofFinite V
  classical
  rw [← zOp_mul, ← mulVec_mulVec, h.zOp_boundary_mulVec, zero_dotProduct,
    AddChar.map_zero_eq_one, one_smul]

omit [Fintype F] [DecidableEq V] [DecidableEq F] in
/-- Without `e` particles, an `X` string can be deformed by a coboundary. -/
theorem xOp_mulVec_add_coboundary [Finite F] {ψ : (E → ZMod 2) → ℂ} {t : F → ZMod 2}
    (h : C.HasSyndrome ψ 0 t) (a : E → ZMod 2) (g : V → ZMod 2) :
    xOp (a + g ᵥ* C.d1) *ᵥ ψ = xOp a *ᵥ ψ := by
  have := Fintype.ofFinite F
  classical
  rw [← xOp_mul, ← mulVec_mulVec, h.xOp_coboundary_mulVec, zero_dotProduct,
    AddChar.map_zero_eq_one, one_smul]

omit [Fintype V] [DecidableEq V] [DecidableEq F] in
/-- Two strings give the same state from every ground state exactly if they differ by a
boundary; in particular they then have the same ends. -/
theorem forall_zOp_mulVec_eq_iff [Finite V] (b b' : E → ZMod 2) :
    (∀ ψ, C.HasSyndrome ψ 0 0 → zOp b *ᵥ ψ = zOp b' *ᵥ ψ) ↔ b + b' ∈ C.boundaries := by
  have := Fintype.ofFinite V
  classical
  constructor
  · intro h
    have h1 : ∀ ψ, C.HasSyndrome ψ 0 0 → zOp (b + b') *ᵥ ψ = ψ := fun ψ hψ => by
      rw [← zOp_mul, ← mulVec_mulVec, ← h ψ hψ, mulVec_mulVec, zOp_mul_self, one_mulVec]
    have h0 := C.hasSyndrome_loopState (zero_vecMul C.d2)
    have hc : C.d1 *ᵥ (b + b') = 0 := funext fun v => by
      have h2 := (h0.zOp_mulVec C (b + b')).star v
      rw [h1 _ h0, h0.star, Pi.zero_apply, AddChar.map_zero_eq_one, zero_add] at h2
      exact (binSign_eq_one_iff _).1 (smul_left_injective ℂ (C.loopState_ne_zero 0) h2).symm
    by_contra hnb
    refine C.groundProj_mul_zOp_ne_smul hc hnb 1 ?_
    have h2 : zOp (b + b') * C.groundProj = C.groundProj := by
      refine ext_of_mulVec_single fun σ => ?_
      rw [← mulVec_mulVec, h1 (C.groundProj *ᵥ Pi.single σ 1)
        (C.hasSyndrome_sector_mulVec 0 0 _)]
    rw [one_smul, mul_assoc, h2, C.isStarProjection_groundProj.isIdempotentElem.eq]
  · rintro ⟨f, hf⟩ ψ hψ
    rw [mulVecLin_apply] at hf
    have h : b = b' + C.d2 *ᵥ f := by
      rw [hf, add_comm b, ← add_assoc, add_self_binary, zero_add]
    rw [h, C.zOp_mulVec_add_boundary hψ]

/-! ### Local operators -/

omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] in
/-- **Anyons cannot be created at a distance or alone**: if an operator of the edges in `S`
turns a ground state into a state with the syndrome `(s, t)`, then every violated star and
plaquette touches `S`, and `(s, t)` is a boundary and a coboundary. -/
theorem anyons_of_isSupportedOn [Finite V] [Finite F] {S : Finset E} {O : QubitOp E}
    (hO : IsSupportedOn S O)
    {ψ : (E → ZMod 2) → ℂ} (hψ : C.HasSyndrome ψ 0 0) {s : V → ZMod 2} {t : F → ZMod 2}
    (h : C.HasSyndrome (O *ᵥ ψ) s t) (h0 : O *ᵥ ψ ≠ 0) :
    (∀ v, s v ≠ 0 → ∃ e ∈ S, C.d1 v e ≠ 0) ∧ (∀ p, t p ≠ 0 → ∃ e ∈ S, C.d2 e p ≠ 0)
      ∧ C.IsSyndrome s t := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite F
  classical
  have key : ∀ (A : QubitOp E) (T : Finset E) (x : ZMod 2), IsSupportedOn T A → Disjoint T S →
      A *ᵥ ψ = ψ → A *ᵥ (O *ᵥ ψ) = binSign x • (O *ᵥ ψ) → x = 0 := by
    intro A T x hA hd hAψ hx
    rw [mulVec_mulVec, (hA.commute hO hd).eq, ← mulVec_mulVec, hAψ] at hx
    have h1 : (binSign x - 1) • (O *ᵥ ψ) = 0 := by rw [sub_smul, one_smul, ← hx, sub_self]
    exact (binSign_eq_one_iff x).1 (sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right h0))
  refine ⟨fun v hv => ?_, fun p hp => ?_, h.isSyndrome C h0⟩
  · by_contra hc
    push Not at hc
    refine hv (key (C.starOp v) (univ.filter fun e => C.d1 v e ≠ 0) _ ?_ ?_ ?_ (h.star v))
    · have hs := isSupportedOn_pauliOp (S := univ.filter fun e => C.d1 v e ≠ 0) (a := C.d1 v)
        (b := 0) (fun e he => by simpa using he) fun _ _ => rfl
      rwa [pauliOp, zOp_zero, mul_one] at hs
    · exact disjoint_left.2 fun e he heS => (mem_filter.1 he).2 (hc e heS)
    · rw [hψ.star, Pi.zero_apply, AddChar.map_zero_eq_one, one_smul]
  · by_contra hc
    push Not at hc
    refine hp (key (C.plaqOp p) (univ.filter fun e => C.d2 e p ≠ 0) _ ?_ ?_ ?_ (h.plaq p))
    · have hs := isSupportedOn_pauliOp (S := univ.filter fun e => C.d2 e p ≠ 0) (a := 0)
        (b := fun e => C.d2 e p) (fun _ _ => rfl) fun e he => by simpa using he
      rwa [pauliOp, xOp_zero, one_mul] at hs
    · exact disjoint_left.2 fun e he heS => (mem_filter.1 he).2 (hc e heS)
    · rw [hψ.plaq, Pi.zero_apply, AddChar.map_zero_eq_one, one_smul]

end Complex2

end PhysicsMath.CondensedMatter.ToricCode
