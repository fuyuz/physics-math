module

public import PhysicsMath.CondensedMatter.ToricCode.GroundStates
public import PhysicsMath.QuantumMechanics.Channels.ErrorCorrection

/-!
# No local measurement distinguishes the ground states

Call a set `S` of edges *without logical operators* if every closed chain of edges inside `S` is
a boundary, and every closed loop of the dual lattice inside `S` is a dual boundary. Then for every
operator `O` of the qubits in `S` and the projector `P` onto the ground space, `P O P = c P`: all
ground states give the same matrix elements of `O`. There is no local order parameter. By the
theorem of Knill and Laflamme, errors on such sets can be corrected. The condition on `S` is also
necessary.

## Physical assumptions
None beyond the postulates of quantum mechanics.

## Main definitions
- `groundProj`: the projector onto the ground space
- `NoLogical S`: `S` contains no nontrivial loop, on the lattice or on the dual lattice
- `HasDistance d`: every set of fewer than `d` edges is without logical operators

## Main results
- `noLogical_iff`: `P O P = c P` for all `O` on `S` exactly if `S` is without logical operators
- `inner_mulVec_of_noLogical`: matrix elements of such `O` between ground states
- `isCorrectable_of_noLogical`, `isCorrectable_of_hasDistance`: error correction
- `not_isCorrectable_of_cycle`: two halves of a nontrivial loop cannot both be corrected

## References
- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Phys. 303, 2 (2003)
- S. Bravyi, M. B. Hastings, S. Michalakis, *Topological quantum order: stability under local
  perturbations*, J. Math. Phys. 51, 093512 (2010)
- E. Knill, R. Laflamme, *Theory of quantum error-correcting codes*, Phys. Rev. A 55, 900 (1997)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody
  PhysicsMath.QuantumMechanics.Channels

namespace Complex2

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq V]
  [DecidableEq F] (C : Complex2 V E F)

/-- The projector onto the ground space. -/
noncomputable def groundProj : QubitOp E := C.sector 0 0

theorem isStarProjection_groundProj : IsStarProjection C.groundProj where
  isIdempotentElem := by
    rw [IsIdempotentElem, groundProj, C.sector_mul_sector, ite_eq_left ⟨rfl, rfl⟩]
  isSelfAdjoint := C.isHermitian_sector 0 0

/-- The ground states are the states fixed by the projector. -/
theorem groundProj_mulVec_eq_iff (ψ : (E → ZMod 2) → ℂ) :
    C.groundProj *ᵥ ψ = ψ ↔ C.HasSyndrome ψ 0 0 :=
  C.hasSyndrome_iff_sector_mulVec.symm

theorem xOp_mul_groundProj (g : V → ZMod 2) :
    xOp (g ᵥ* C.d1) * C.groundProj = C.groundProj := by
  rw [groundProj, sector, ← mul_assoc, C.xOp_mul_starProj, zero_dotProduct,
    AddChar.map_zero_eq_one, one_smul]

theorem zOp_mul_groundProj (f : F → ZMod 2) :
    zOp (C.d2 *ᵥ f) * C.groundProj = C.groundProj := by
  have h : Commute (zOp (C.d2 *ᵥ f)) (C.starProj 0) :=
    (Commute.smul_left (.sum_left _ _ _ fun g _ =>
      .smul_left (C.xOp_commute_zOp g f) _) _).symm
  rw [groundProj, sector, ← mul_assoc, h.eq, mul_assoc, C.zOp_mul_plaqProj, zero_dotProduct,
    AddChar.map_zero_eq_one, one_smul]

theorem groundProj_mul_xOp (g : V → ZMod 2) :
    C.groundProj * xOp (g ᵥ* C.d1) = C.groundProj := by
  have h := congrArg conjTranspose (C.xOp_mul_groundProj g)
  rwa [conjTranspose_mul, conjTranspose_xOp,
    show (C.groundProj)ᴴ = C.groundProj from C.isHermitian_sector 0 0] at h

theorem groundProj_mul_zOp (f : F → ZMod 2) :
    C.groundProj * zOp (C.d2 *ᵥ f) = C.groundProj := by
  have h := congrArg conjTranspose (C.zOp_mul_groundProj f)
  rwa [conjTranspose_mul, conjTranspose_zOp,
    show (C.groundProj)ᴴ = C.groundProj from C.isHermitian_sector 0 0] at h

/-! ### Sets without logical operators -/

/-- `S` contains no closed loop that is not a boundary, neither on the lattice nor on the dual
lattice. -/
structure NoLogical (S : Finset E) : Prop where
  /-- Closed chains inside `S` are boundaries. -/
  cycle : ∀ b : E → ZMod 2, VanishesOn b S → C.d1 *ᵥ b = 0 → b ∈ C.boundaries
  /-- Closed dual loops inside `S` are coboundaries. -/
  cocycle : ∀ a : E → ZMod 2, VanishesOn a S → a ᵥ* C.d2 = 0 → a ∈ C.coboundaries

/-- An operator that anticommutes with a term of the Hamiltonian vanishes on the ground space. -/
private theorem groundProj_mul_mul_eq_zero {A M : QubitOp E} (hPA : C.groundProj * A = C.groundProj)
    (hAP : A * C.groundProj = C.groundProj) (h : M * A = -(A * M)) :
    C.groundProj * M * C.groundProj = 0 := by
  have h1 : C.groundProj * M * C.groundProj = -(C.groundProj * M * C.groundProj) :=
    calc C.groundProj * M * C.groundProj = C.groundProj * M * (A * C.groundProj) := by rw [hAP]
      _ = C.groundProj * (M * A) * C.groundProj := by simp only [mul_assoc]
      _ = -(C.groundProj * A * M * C.groundProj) := by
        rw [h]
        simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(C.groundProj * M * C.groundProj) := by rw [hPA]
  have h2 : (2 : ℂ) • (C.groundProj * M * C.groundProj) = 0 := by
    rw [two_smul]
    nth_rw 2 [h1]
    rw [add_neg_cancel]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

private theorem binSign_of_ne {x : ZMod 2} (h : x ≠ 0) : binSign x = -1 := by
  rw [binSign_eq_ite, ite_eq_right h]

/-- On the ground space a Pauli operator of a set without logical operators is a number. -/
theorem groundProj_mul_pauliOp_mul_groundProj {S : Finset E} (hS : C.NoLogical S)
    {a b : E → ZMod 2} (ha : VanishesOn a S) (hb : VanishesOn b S) :
    ∃ c : ℂ, C.groundProj * pauliOp a b * C.groundProj = c • C.groundProj := by
  by_cases hb0 : C.d1 *ᵥ b = 0
  swap
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 hb0
    have hsign : binSign (C.d1 v ⬝ᵥ b) = -1 := binSign_of_ne hv
    have hC : Pi.single v 1 ᵥ* C.d1 = C.d1 v := single_one_vecMul _ _
    refine ⟨0, ?_⟩
    rw [zero_smul]
    refine C.groundProj_mul_mul_eq_zero (A := xOp (C.d1 v))
      (hC ▸ C.groundProj_mul_xOp _) (hC ▸ C.xOp_mul_groundProj _) ?_
    rw [pauliOp, mul_assoc, zOp_mul_xOp, hsign, neg_one_smul, mul_neg, ← mul_assoc, ← mul_assoc,
      xOp_mul, xOp_mul, add_comm]
  by_cases ha0 : a ᵥ* C.d2 = 0
  swap
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 ha0
    classical
    have hsign : binSign (a ⬝ᵥ (C.d2 *ᵥ Pi.single p 1)) = -1 := by
      rw [mulVec_single_one]
      exact binSign_of_ne hp
    refine ⟨0, ?_⟩
    rw [zero_smul]
    refine C.groundProj_mul_mul_eq_zero (A := zOp (C.d2 *ᵥ Pi.single p 1))
      (C.groundProj_mul_zOp _) (C.zOp_mul_groundProj _) ?_
    rw [pauliOp, ← mul_assoc (zOp _), zOp_mul_xOp, hsign, neg_one_smul, neg_mul, neg_neg,
      mul_assoc, mul_assoc, zOp_mul, zOp_mul, add_comm]
  obtain ⟨f, hf⟩ := hS.cycle b hb hb0
  obtain ⟨g, hg⟩ := hS.cocycle a ha ha0
  rw [mulVecLin_apply] at hf
  rw [vecMulLinear_apply] at hg
  refine ⟨1, ?_⟩
  rw [one_smul, pauliOp, ← hf, ← hg, ← mul_assoc, C.groundProj_mul_xOp, C.groundProj_mul_zOp,
    C.isStarProjection_groundProj.isIdempotentElem.eq]

/-- **No local order parameter**: on the ground space every operator of a set without logical
operators is a number. -/
theorem groundProj_mul_mul_groundProj {S : Finset E} (hS : C.NoLogical S) {O : QubitOp E}
    (hO : IsSupportedOn S O) : ∃ c : ℂ, C.groundProj * O * C.groundProj = c • C.groundProj := by
  have h : ∀ a b : E → ZMod 2, ∃ c : ℂ,
      C.groundProj * (pauliCoeff O a b • pauliOp a b) * C.groundProj = c • C.groundProj := by
    intro a b
    by_cases h0 : pauliCoeff O a b = 0
    · exact ⟨0, by rw [h0, zero_smul, zero_smul, mul_zero, zero_mul]⟩
    · obtain ⟨ha, hb⟩ := vanishesOn_of_pauliCoeff_ne_zero hO h0
      obtain ⟨c, hc⟩ := C.groundProj_mul_pauliOp_mul_groundProj hS ha hb
      exact ⟨pauliCoeff O a b * c, by rw [mul_smul_comm, smul_mul_assoc, hc, smul_smul]⟩
  choose c hc using h
  refine ⟨∑ a, ∑ b, c a b, ?_⟩
  conv_lhs => rw [← sum_pauliCoeff_smul O]
  simp only [Finset.mul_sum, Finset.sum_mul, hc, sum_smul]

omit [DecidableEq V] [DecidableEq F] in
/-- The matrix elements of such an operator between ground states are those of a number. -/
theorem inner_mulVec_of_noLogical {S : Finset E} (hS : C.NoLogical S) {O : QubitOp E}
    (hO : IsSupportedOn S O) :
    ∃ c : ℂ, ∀ φ ψ, C.HasSyndrome φ 0 0 → C.HasSyndrome ψ 0 0 →
      star φ ⬝ᵥ (O *ᵥ ψ) = c * (star φ ⬝ᵥ ψ) := by
  classical
  obtain ⟨c, hc⟩ := C.groundProj_mul_mul_groundProj hS hO
  refine ⟨c, fun φ ψ hφ hψ => ?_⟩
  rw [← C.groundProj_mulVec_eq_iff] at hφ hψ
  have hPφ : star φ ᵥ* C.groundProj = star φ := by
    conv_rhs => rw [← hφ]
    rw [star_mulVec, show (C.groundProj)ᴴ = C.groundProj from C.isHermitian_sector 0 0]
  calc star φ ⬝ᵥ (O *ᵥ ψ)
      = star φ ⬝ᵥ ((C.groundProj * O * C.groundProj) *ᵥ ψ) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hψ, dotProduct_mulVec (star φ) C.groundProj, hPφ]
    _ = c * (star φ ⬝ᵥ ψ) := by rw [hc, smul_mulVec, hψ, dotProduct_smul, smul_eq_mul]

/-! ### The condition is necessary -/

omit [Fintype F] [DecidableEq F] [DecidableEq V] in
theorem zOp_mulVec_loopState {b : E → ZMod 2} (hb : C.d1 *ᵥ b = 0) (γ : E → ZMod 2) :
    zOp b *ᵥ C.loopState γ = binSign (b ⬝ᵥ γ) • C.loopState γ := by
  classical
  funext σ
  rw [zOp_mulVec, Pi.smul_apply, smul_eq_mul, loopState]
  split_ifs with h
  swap
  · rw [mul_zero, mul_zero]
  obtain ⟨g, hg⟩ := h
  rw [vecMulLinear_apply] at hg
  have hσ : σ = γ + g ᵥ* C.d1 := by
    rw [hg, add_comm σ, ← add_assoc, add_self_binary, zero_add]
  have h0 : b ⬝ᵥ (g ᵥ* C.d1) = 0 := by
    rw [dotProduct_comm, ← dotProduct_mulVec, hb, dotProduct_zero]
  rw [hσ, dotProduct_add, h0, add_zero]

/-- A closed chain that is not a boundary distinguishes ground states. -/
theorem groundProj_mul_zOp_ne_smul {b : E → ZMod 2} (hb : C.d1 *ᵥ b = 0)
    (hnb : b ∉ C.boundaries) (c : ℂ) :
    C.groundProj * zOp b * C.groundProj ≠ c • C.groundProj := by
  intro h
  obtain ⟨w, hw, hwb⟩ : ∃ w, w ᵥ* C.d2 = 0 ∧ w ⬝ᵥ b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hnb ((mem_range_mulVecLin_iff _ _).2 hc)
  have key : ∀ γ, γ ᵥ* C.d2 = 0 → binSign (b ⬝ᵥ γ) = c := by
    intro γ hγ
    have hψ := (C.groundProj_mulVec_eq_iff _).2 (C.hasSyndrome_loopState hγ)
    have h1 := congrArg (· *ᵥ C.loopState γ) h
    simp only [← mulVec_mulVec, smul_mulVec, hψ, C.zOp_mulVec_loopState hb, mulVec_smul] at h1
    exact smul_left_injective ℂ (C.loopState_ne_zero γ) h1
  have h0 := key 0 (zero_vecMul _)
  rw [← key w hw, dotProduct_zero, AddChar.map_zero_eq_one, dotProduct_comm,
    binSign_of_ne hwb] at h0
  norm_num at h0

/-- A closed dual loop that is not a coboundary maps ground states to orthogonal ones. -/
theorem groundProj_mul_xOp_ne_smul {a : E → ZMod 2} (ha : a ᵥ* C.d2 = 0)
    (hnc : a ∉ C.coboundaries) (c : ℂ) :
    C.groundProj * xOp a * C.groundProj ≠ c • C.groundProj := by
  classical
  intro h
  have hX : xOp a *ᵥ C.loopState 0 = C.loopState a := by
    funext σ
    rw [xOp_mulVec, loopState, loopState, add_zero]
  have h1 := congrArg (· *ᵥ C.loopState 0) h
  have h0 := (C.groundProj_mulVec_eq_iff _).2 (C.hasSyndrome_loopState (zero_vecMul C.d2))
  have h2 := (C.groundProj_mulVec_eq_iff _).2 (C.hasSyndrome_loopState ha)
  simp only [← mulVec_mulVec, smul_mulVec, h0, hX, h2] at h1
  have h3 := congrFun h1 0
  rw [Pi.smul_apply, C.loopState_self, loopState, zero_add, ite_eq_right hnc, smul_eq_mul,
    mul_one] at h3
  exact C.loopState_ne_zero a (h1.trans (by rw [← h3, zero_smul]))

/-- **The exact condition**: every operator of `S` is a number on the ground space iff `S` is
without logical operators. -/
theorem noLogical_iff (S : Finset E) :
    C.NoLogical S ↔ ∀ O : QubitOp E, IsSupportedOn S O →
      ∃ c : ℂ, C.groundProj * O * C.groundProj = c • C.groundProj := by
  refine ⟨fun hS O hO => C.groundProj_mul_mul_groundProj hS hO, fun h => ⟨?_, ?_⟩⟩
  · intro b hbS hb
    by_contra hnb
    have h0 : VanishesOn (0 : E → ZMod 2) S := fun _ _ => rfl
    obtain ⟨c, hc⟩ := h _ (isSupportedOn_pauliOp h0 hbS)
    rw [pauliOp, xOp_zero, one_mul] at hc
    exact C.groundProj_mul_zOp_ne_smul hb hnb c hc
  · intro a haS ha
    by_contra hnc
    have h0 : VanishesOn (0 : E → ZMod 2) S := fun _ _ => rfl
    obtain ⟨c, hc⟩ := h _ (isSupportedOn_pauliOp haS h0)
    rw [pauliOp, zOp_zero, mul_one] at hc
    exact C.groundProj_mul_xOp_ne_smul ha hnc c hc

/-! ### Error correction -/

/-- A qubit operator as an operator on the Hilbert space of the qubits. -/
noncomputable abbrev toHilbert :
    QubitOp E ≃⋆ₐ[ℂ] (EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2)) :=
  toEuclideanCLM (𝕜 := ℂ)

/-- **Error correction**: a noise channel can be undone on the ground space if the union of the
supports of any two of its Kraus operators is without logical operators. -/
theorem isCorrectable_of_noLogical {ι : Type*} [Fintype ι] (K : ι → QubitOp E)
    (S : ι → Finset E) (hK : ∀ i, IsSupportedOn (S i) (K i))
    (hS : ∀ i j, C.NoLogical (S i ∪ S j))
    (htr : C.groundProj * (∑ i, (K i)ᴴ * K i) * C.groundProj = C.groundProj) :
    IsCorrectable (toHilbert C.groundProj) fun i => toHilbert (K i) := by
  have hadj : ∀ M : QubitOp E, (toHilbert M).adjoint = toHilbert Mᴴ := fun M => by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    rfl
  have hsupp : ∀ i j, IsSupportedOn (S i ∪ S j) ((K i)ᴴ * K j) := fun i j =>
    ((hK i).star.mono subset_union_left).mul ((hK j).mono subset_union_right)
  choose α hα using fun i j => C.groundProj_mul_mul_groundProj (hS i j) (hsupp i j)
  refine isCorrectable_of_knill_condition (α := α)
    (C.isStarProjection_groundProj.map toHilbert) ?_ fun i j => ?_
  · simp only [hadj, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_sum, htr]
  · rw [hadj, ← map_mul, ← map_mul, ← map_mul, mul_assoc C.groundProj, hα, map_smul]

/-- Every set of fewer than `d` edges is without logical operators. -/
def HasDistance (d : ℕ) : Prop := ∀ S : Finset E, #S < d → C.NoLogical S

/-- A code of distance `d` corrects every noise whose errors act on fewer than `d / 2` edges
each. -/
theorem isCorrectable_of_hasDistance {d : ℕ} (hd : C.HasDistance d) {ι : Type*} [Fintype ι]
    (K : ι → QubitOp E) (S : ι → Finset E) (hK : ∀ i, IsSupportedOn (S i) (K i))
    (hS : ∀ i, 2 * #(S i) < d)
    (htr : C.groundProj * (∑ i, (K i)ᴴ * K i) * C.groundProj = C.groundProj) :
    IsCorrectable (toHilbert C.groundProj) fun i => toHilbert (K i) := by
  refine C.isCorrectable_of_noLogical K S hK (fun i j => hd _ ?_) htr
  have h := card_union_le (S i) (S j)
  have hi := hS i
  have hj := hS j
  omega

/-- **The bound is sharp**: if `b₁ + b₂` is a nontrivial loop, the two errors `Z^(b₁)` and
`Z^(b₂)` cannot both be corrected. -/
theorem not_isCorrectable_of_cycle {b₁ b₂ : E → ZMod 2} (hb : C.d1 *ᵥ (b₁ + b₂) = 0)
    (hnb : b₁ + b₂ ∉ C.boundaries) :
    ¬ IsCorrectable (toHilbert C.groundProj) ![toHilbert (zOp b₁), toHilbert (zOp b₂)] := by
  intro h
  obtain ⟨α, hα⟩ := knill_condition_of_isCorrectable
    (C.isStarProjection_groundProj.map toHilbert) h
  have h1 := hα 0 1
  have hadj : (toHilbert (zOp b₁)).adjoint = toHilbert (zOp b₁) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose,
      conjTranspose_zOp]
  simp only [cons_val_zero, cons_val_one] at h1
  rw [hadj, ← map_mul, ← map_mul, ← map_mul, mul_assoc C.groundProj, zOp_mul, ← map_smul] at h1
  exact C.groundProj_mul_zOp_ne_smul hb hnb _ (toHilbert.injective h1)

end Complex2

end PhysicsMath.CondensedMatter.ToricCode
