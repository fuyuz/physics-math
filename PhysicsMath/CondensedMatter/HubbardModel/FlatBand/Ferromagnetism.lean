module

public import PhysicsMath.CondensedMatter.HubbardModel.FlatBand.VertexAmplitudes

/-!
# Ferromagnetism in a flat band (Mielke, Tasaki)

The model of `FlatBand/Lattice.lean` on a finite connected graph with the vertices `V`, filled with
`|V|` electrons: as many as the flat band has one-particle states. For `τ, U > 0` the
lowest energy is `0`, and for `ν ≠ 0` **every ground state has the largest total spin** `|V|/2`:
the ground states form one multiplet of dimension `|V| + 1`, for **every** repulsion `U > 0`. For
`ν = 0` the spins of the vertices are independent of each other. Without
repulsion there are also ground states with a smaller spin: the ferromagnetism comes from the
interaction.

The proof: a state of zero energy is annihilated by every `b_{eσ}` and by every
`c_{x↓} c_{x↑}`. The first condition determines it by its amplitudes with all electrons on the
vertices, the second says that there is one electron on each vertex and, applied at the site of an
edge `{p, q}`, that the amplitude does not change when the spins at `p` and `q` are exchanged.
These exchanges generate all permutations of the vertices, so the amplitude depends only on the
number of down spins.

## Physical assumptions
Those of `FlatBand/Lattice.lean`; the graph is connected.

## Main results
- `flatBand_ground_states_ferromagnetic`: **every ground state has the spin `|V|/2`**
- `finrank_flatGroundSpace`: **they form a space of dimension `|V| + 1`**
- `exists_ground_state_smaller_spin`: for `U = 0` and `|V| ≥ 2` there are others

## Not covered
Graphs that are not connected, other fillings, flat bands that are not isolated or not exactly flat,
positive temperature.

## References
- A. Mielke, J. Phys. A **24**, L73 (1991)
- H. Tasaki, Phys. Rev. Lett. **69**, 1608 (1992)
- A. Mielke, H. Tasaki, Commun. Math. Phys. **158**, 341 (1993)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

variable {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (ε : V ⊕ G.edgeSet ≃ Fin N)

/-! ### The multiplet -/

/-- `S^+ S^- = S^- S^+ + 2 S^z`. -/
private theorem spinRaise_mul_spinLower :
    (spinRaise : HubbardOp N) * spinLower = spinLower * spinRaise + (2 : ℂ) • electronSpin 2 := by
  rw [← sub_eq_iff_eq_add', spinRaise, spinLower, spinBilinear_commutator, electronSpin,
    ← spinBilinear_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliSigma]

private theorem isSupported_spinLower {ψ : ModeSet N → ℂ} {a b : ℕ}
    (h : IsSupported (fun S => (spinSet S 0).card = a + 1 ∧ (spinSet S 1).card = b) ψ) :
    IsSupported (fun S => (spinSet S 0).card = a ∧ (spinSet S 1).card = b + 1)
      (spinLower *ᵥ ψ) := by
  intro S hS
  rw [spinLower, spinBilinear_single, sum_mulVec, Finset.sum_apply]
  refine sum_eq_zero fun x _ => ?_
  rw [← mulVec_mulVec, conjTranspose_electron_mulVec_apply]
  split_ifs with h1
  swap
  · rfl
  rw [electron_mulVec_apply]
  split_ifs with h0
  · rw [mul_zero]
  rw [h _ fun h' => hS ?_, mul_zero, mul_zero]
  have hx0 : x ∉ spinSet S 0 := by
    rw [mem_spinSet]
    refine fun hx => h0 (mem_erase.2 ⟨fun e => ?_, hx⟩)
    exact zero_ne_one (Prod.mk.inj (finProdFinEquiv.injective e)).2
  have hx1 : x ∈ spinSet S 1 := mem_spinSet.2 h1
  have e0 : spinSet (insert (mode (x, 0)) (S.erase (mode (x, 1)))) 0 = insert x (spinSet S 0) := by
    ext y
    simp [finProdFinEquiv.injective.eq_iff]
  have e1 : spinSet (insert (mode (x, 0)) (S.erase (mode (x, 1)))) 1 = (spinSet S 1).erase x := by
    ext y
    simp [finProdFinEquiv.injective.eq_iff]
  dsimp only at h' ⊢
  rw [e0, e1, card_insert_of_notMem hx0, card_erase_of_mem hx1] at h'
  have := card_pos.2 ⟨x, hx1⟩
  omega

/-- **The multiplet of the ferromagnetic state**: the states `(S^-)^k ψ₀` are nonzero ground
states with `|V| - k` up and `k` down spins for `k ≤ |V|`. -/
private theorem multiplet {τ ν U : ℝ} {ψ : ModeSet N → ℂ} (h0 : ψ ≠ 0)
    (hψ : ψ ∈ flatGroundSpace G ε τ ν U)
    (hsup : IsSupported
      (fun S => (spinSet S 0).card = Fintype.card V ∧ (spinSet S 1).card = 0) ψ) :
    ∀ k ≤ Fintype.card V, ∃ φ, φ ≠ 0 ∧ φ ∈ flatGroundSpace G ε τ ν U
      ∧ IsSupported
        (fun S => (spinSet S 0).card = Fintype.card V - k ∧ (spinSet S 1).card = k) φ
      ∧ electronSpinSq N *ᵥ φ
        = ((Fintype.card V / 2 : ℂ) * (Fintype.card V / 2 + 1)) • φ := by
  set n := Fintype.card V with hn
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨ψ, h0, hψ, by rwa [Nat.sub_zero], electronSpinSq_mulVec_polarized hsup⟩
  | succ k ih =>
    intro hk
    obtain ⟨φ, hφ0, hφ, hφs, hφS⟩ := ih (by omega)
    have hnk : n - k = (n - (k + 1)) + 1 := by omega
    have hs : IsSupported
        (fun S => (spinSet S 0).card = n - (k + 1) ∧ (spinSet S 1).card = k + 1)
        (spinLower *ᵥ φ) := isSupported_spinLower (hnk ▸ hφs)
    refine ⟨spinLower *ᵥ φ, ?_, ?_, hs, ?_⟩
    · -- `S^+ S^- φ = (n - k)(k + 1) φ`
      intro h
      have hz := electronSpin_two_mulVec_of_sector hφs
      have hS := hφS
      rw [electronSpinSq_eq_lower_mul_raise, add_mulVec, add_mulVec, ← mulVec_mulVec,
        ← mulVec_mulVec, hz, mulVec_smul, hz, smul_smul] at hS
      have h' := congrArg (spinRaise *ᵥ ·) h
      simp only [mulVec_zero] at h'
      rw [mulVec_mulVec, spinRaise_mul_spinLower, add_mulVec, ← mulVec_mulVec, smul_mulVec, hz,
        smul_smul] at h'
      rw [eq_sub_of_add_eq (eq_sub_of_add_eq hS)] at h'
      have e : ((n / 2 : ℂ) * (n / 2 + 1)) • φ
            - (2⁻¹ * (((n - k : ℕ) : ℂ) - k)) • φ
            - (2⁻¹ * (((n - k : ℕ) : ℂ) - k) * (2⁻¹ * (((n - k : ℕ) : ℂ) - k))) • φ
            + (2 * (2⁻¹ * (((n - k : ℕ) : ℂ) - k))) • φ
          = (((n - k : ℕ) : ℂ) * (k + 1)) • φ := by
        rw [← sub_smul, ← sub_smul, ← add_smul]
        congr 1
        rw [Nat.cast_sub (by omega : k ≤ n)]
        ring
      rw [e] at h'
      refine (smul_eq_zero.1 h').elim (mul_ne_zero ?_ ?_) hφ0
      · exact Nat.cast_ne_zero.2 (by omega)
      · exact Nat.cast_add_one_ne_zero k
    · obtain ⟨-, hH⟩ := (mem_flatGroundSpace G ε).1 hφ
      refine (mem_flatGroundSpace G ε).2 ⟨fun S hS => hs S fun h => hS ?_, ?_⟩
      · dsimp only
        rw [card_eq_card_spinSet, h.1, h.2]
        omega
      · have hc : Commute (hubbard (flatHopping G ε τ ν) U) spinLower :=
          commute_hubbard_spinBilinear _ _ _
        rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, hH, mulVec_zero]
    · rw [mulVec_mulVec, commute_electronSpinSq_spinLower.eq, ← mulVec_mulVec, hφS, mulVec_smul]

/-- The ground space has the dimension `|V| + 1`, and all its states have the spin `|V|/2`. -/
private theorem ground_states_aux (hG : G.Preconnected) {τ ν U : ℝ} (hτ : 0 < τ) (hU : 0 < U)
    (hν : ν ≠ 0) :
    Module.finrank ℂ (flatGroundSpace G ε τ ν U) = Fintype.card V + 1 ∧
      ∀ ψ ∈ flatGroundSpace G ε τ ν U, electronSpinSq N *ᵥ ψ
        = ((Fintype.card V / 2 : ℂ) * (Fintype.card V / 2 + 1)) • ψ := by
  set n := Fintype.card V with hn
  set W := flatGroundSpace G ε τ ν U with hW
  obtain ⟨ψ₀, h0, h1, h2⟩ := exists_polarized_mem_flatGroundSpace G ε hτ hU ν
  choose φ hφ0 hφW hφs hφS using
    fun k : Fin (n + 1) => multiplet G ε h0 h1 h2 k (Nat.le_of_lt_succ k.2)
  -- the states of the multiplet are linearly independent
  have hli : LinearIndependent ℂ fun k => (⟨φ k, hφW k⟩ : W) := by
    refine LinearIndependent.of_comp W.subtype (Fintype.linearIndependent_iff.2 fun g hg k => ?_)
    obtain ⟨S, hS⟩ := Function.ne_iff.1 (hφ0 k)
    have hk := hφs k
    have hSk : (spinSet S 1).card = k := by
      by_contra h
      exact hS (hk S fun h' => h h'.2)
    have h := congrFun hg S
    rw [Finset.sum_apply, sum_eq_single k] at h
    · exact (mul_eq_zero.1 h).resolve_right hS
    · intro j _ hj
      have hj0 : φ j S = 0 := hφs j S fun h' => hj (Fin.ext (h'.2.symm.trans hSk))
      simp [hj0]
    · simp
  -- and there are no others
  have hrep : ∀ k : Fin (n + 1), ∃ s : V → Fin 2, (univ.filter fun p => s p = 1).card = k := by
    intro k
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := k)
      (by rw [card_univ, ← hn]; omega)
    refine ⟨fun p => if p ∈ A then 1 else 0, ?_⟩
    rw [← hA]
    congr 1
    ext p
    by_cases h : p ∈ A <;> simp [h]
  choose r hr using hrep
  let f : W →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    { toFun := fun ψ k => strip G ε (r k) ψ.1 univ.toList ∅
      map_add' := fun ψ ψ' => by
        funext k
        have h : ∀ (s : V → Fin 2) (a b : ModeSet N → ℂ) (l : List V),
            strip G ε s (a + b) l = strip G ε s a l + strip G ε s b l := by
          intro s a b l
          induction l with
          | nil => rfl
          | cons p l ih => rw [strip, strip, strip, ih, mulVec_add]
        rw [Submodule.coe_add, h]
        rfl
      map_smul' := fun c ψ => by
        funext k
        have h : ∀ (s : V → Fin 2) (a : ModeSet N → ℂ) (l : List V),
            strip G ε s (c • a) l = c • strip G ε s a l := by
          intro s a l
          induction l with
          | nil => rfl
          | cons p l ih => rw [strip, strip, ih, mulVec_smul]
        rw [Submodule.coe_smul, h]
        rfl }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun ψ hψ => ?_
    refine Subtype.ext (eq_zero_of_representatives G ε hG hτ hU hν ψ.2 r hr fun k => ?_)
    exact congrFun hψ k
  have hrank : Module.finrank ℂ W = n + 1 := by
    refine le_antisymm ?_ ?_
    · simpa using LinearMap.finrank_le_finrank_of_injective hf
    · simpa using hli.fintype_card_le_finrank
  refine ⟨hrank, fun ψ hψ => ?_⟩
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hrank])
  have hmem : (⟨ψ, hψ⟩ : W) ∈ Submodule.span ℂ (Set.range fun k => (⟨φ k, hφW k⟩ : W)) := by
    rw [hspan]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  have hψ' : ψ = ∑ k, c k • φ k := by
    have h := congrArg Subtype.val hc
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h.symm
  rw [hψ', mulVec_sum, smul_sum]
  exact sum_congr rfl fun k _ => by rw [mulVec_smul, hφS, smul_comm]

/-- **Ferromagnetism in a flat band**: the ground states of `|V|` electrons form a space of the
dimension `|V| + 1`, one spin multiplet, for every repulsion `U > 0`. -/
theorem finrank_flatGroundSpace (hG : G.Preconnected) {τ ν U : ℝ} (hτ : 0 < τ) (hU : 0 < U)
    (hν : ν ≠ 0) :
    Module.finrank ℂ (flatGroundSpace G ε τ ν U) = Fintype.card V + 1 :=
  (ground_states_aux G ε hG hτ hU hν).1

/-- **Every ground state of `|V|` electrons has the largest total spin `|V|/2`.** -/
theorem flatBand_ground_states_ferromagnetic (hG : G.Preconnected) {τ ν U : ℝ} (hτ : 0 < τ)
    (hU : 0 < U) (hν : ν ≠ 0) {ψ : ModeSet N → ℂ} (hψ : ψ ∈ flatGroundSpace G ε τ ν U) :
    electronSpinSq N *ᵥ ψ = ((Fintype.card V / 2 : ℂ) * (Fintype.card V / 2 + 1)) • ψ :=
  (ground_states_aux G ε hG hτ hU hν).2 ψ hψ

/-! ### Without repulsion -/

/-- **The magnetism comes from the repulsion**: for `U = 0` and `|V| ≥ 2` there are ground states
of `|V|` electrons with the smaller spin `|V|/2 - 1`. -/
theorem exists_ground_state_smaller_spin (hV : 1 < Fintype.card V) (τ ν : ℝ) :
    ∃ ψ, ψ ≠ 0 ∧ ψ ∈ flatGroundSpace G ε τ ν 0 ∧ electronSpinSq N *ᵥ ψ
      = ((Fintype.card V / 2 - 1 : ℂ) * (Fintype.card V / 2)) • ψ := by
  obtain ⟨p, q, hpq⟩ := Fintype.exists_pair_of_one_lt_card hV
  set n := Fintype.card V with hn
  set l := ((univ.erase p).erase q).toList with hl
  have hlen : l.length + 2 = n := by
    rw [hl, length_toList, card_erase_of_mem (mem_erase.2 ⟨hpq.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ]
    omega
  have hpl : p ∉ l := by simp [hl, hpq]
  have hlnd : l.Nodup := nodup_toList _
  set up : V → Fin 2 := fun _ => 0 with hup
  set down : V → Fin 2 := fun _ => 1 with hdown
  set φ := orbitalState G ε ν up (emptyState N) l with hφ
  set φ₁ := orbitalState G ε ν up (emptyState N) (p :: l) with hφ₁
  set ψ := orbitalState G ε ν down φ₁ [p] with hψ
  have hnd : (p :: l).Nodup := List.nodup_cons.2 ⟨hpl, hlnd⟩
  have hnodown : ∀ x : Fin N, ∀ m : List V,
      electron (x, 1) *ᵥ orbitalState G ε ν up (emptyState N) m = 0 := fun x m =>
    electron_orbitalState G ε x 1 (electron_emptyState _) fun _ _ h => absurd h zero_ne_one
  have hcount : ∀ m : List V, m.countP (fun r => up r = 0) = m.length
      ∧ m.countP (fun r => up r = 1) = 0 := fun m => by
    simp [hup]
  have hsup₁ : IsSupported (fun S => (spinSet S 0).card = l.length + 1
      ∧ (spinSet S 1).card = 0) φ₁ := by
    have h := isSupported_orbitalState G ε (ν := ν) (σ := up) isSupported_emptyState (p :: l)
    simpa only [hcount, List.length_cons, zero_add] using h
  have hsup : IsSupported (fun S => (spinSet S 0).card = l.length + 1
      ∧ (spinSet S 1).card = 1) ψ := by
    have h := isSupported_orbitalState G ε (ν := ν) (σ := down) hsup₁ [p]
    simpa [hdown] using h
  have hb : ∀ e σ, smear (bondVector G ε ν e) σ *ᵥ ψ = 0 := fun e σ =>
    bond_orbitalState G ε e σ (bond_orbitalState G ε e σ (smear_emptyState _ _) _) _
  refine ⟨ψ, ?_, (mem_flatGroundSpace G ε).2 ⟨fun S hS => hsup S fun h => hS ?_, ?_⟩, ?_⟩
  · refine orbitalState_ne_zero G ε ?_ (List.nodup_singleton p) fun r _ => hnodown _ _
    exact orbitalState_ne_zero G ε (occupationKet_ne_zero _) hnd fun r _ => electron_emptyState _
  · dsimp only
    rw [card_eq_card_spinSet, h.1, h.2]
    omega
  · rw [hubbard_flatHopping_eq]
    simp only [Complex.ofReal_zero, zero_smul, add_zero, smul_mulVec, sum_mulVec,
      ← mulVec_mulVec _ (_ᴴ), hb, mulVec_zero, sum_const_zero, smul_zero]
  have hraise : spinRaise *ᵥ ψ = 0 := by
    rw [spinRaise, spinBilinear_single, sum_mulVec]
    have h : ∀ x, ((electron (x, 0))ᴴ * electron (x, 1)) *ᵥ ψ
        = (localizedState G ε ν p x : ℂ) • ((electron (x, 0))ᴴ *ᵥ φ₁) := by
      intro x
      rw [← mulVec_mulVec, hψ, orbitalState, orbitalState,
        anticomm_apply (electron_mul_conjTranspose_smear _ _ _ _), ite_eq_left rfl, hφ₁,
        hnodown, mulVec_zero, sub_zero, mulVec_smul]
    simp only [h, ← smul_mulVec, ← sum_mulVec, ← conjTranspose_smear]
    rw [hφ₁, orbitalState, mulVec_mulVec]
    have hsq : (smear (localizedState G ε ν p) 0)ᴴ * (smear (localizedState G ε ν p) 0)ᴴ
        = 0 := by
      have h := smear_anticomm_conjTranspose_smear (localizedState G ε ν p)
        (localizedState G ε ν p) 0 0
      rw [← conjTranspose_mul]
      suffices smear (localizedState G ε ν p) 0 * smear (localizedState G ε ν p) 0 = 0 by
        rw [this, conjTranspose_zero]
      simp only [smear, sum_mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
      have ha : ∀ x y : Fin N, electron (x, 0) * electron (y, 0)
          = -(electron (y, 0) * electron (x, 0)) := fun x y =>
        eq_neg_of_add_eq_zero_left (isAnticommuting_electron.anticomm _ _)
      refine (smul_eq_zero.1 ((two_smul ℂ _).trans
        (add_eq_zero_iff_eq_neg.2 ?_))).resolve_left two_ne_zero
      conv_lhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [ha y x, smul_neg, mul_comm (localizedState G ε ν p y : ℂ)]
    rw [show up p = 0 from rfl, hsq, zero_mulVec]
  have hz := electronSpin_two_mulVec_of_sector hsup
  rw [electronSpinSq_mulVec_of_raise hraise hz]
  congr 1
  rw [← hlen]
  push_cast
  ring

end PhysicsMath.CondensedMatter.HubbardModel
