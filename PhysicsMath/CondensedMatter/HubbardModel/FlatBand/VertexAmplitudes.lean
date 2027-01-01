module

public import PhysicsMath.CondensedMatter.HubbardModel.FlatBand.OrbitalStates
public import PhysicsMath.Mathematics.GraphSwaps

/-!
# The ground states of the flat band are determined by their spins on the vertices

A state of zero energy of the model of `FlatBand/Lattice.lean` with `|V|` electrons is determined
by its amplitudes with one electron on each vertex, and for a connected graph these depend only on
the number of down spins: the condition `b_{eσ} ψ = 0` removes the electrons from the edges, the
condition `c_{x↓} c_{x↑} ψ = 0` forbids two electrons on a vertex and, applied at the site of an
edge `{p, q}`, says that the amplitude does not change when the spins at `p` and `q` are exchanged.

## Physical assumptions
Those of `FlatBand/Lattice.lean`; the graph is connected.

## Main results
- `eq_zero_of_representatives`: a ground state whose amplitudes vanish for one configuration with
  each number of down spins is zero

## References
- H. Tasaki, *Ferromagnetism in the Hubbard models with degenerate single-electron ground states*,
  Phys. Rev. Lett. **69**, 1608 (1992)
- A. Mielke, H. Tasaki, *Ferromagnetism in the Hubbard model*, Commun. Math. Phys. **158**, 341
  (1993)
-/

@[expose] public section

open Matrix Finset Equiv

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

variable {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (ε : V ⊕ G.edgeSet ≃ Fin N)

/-! ### The ground states are determined by the amplitudes on the vertices -/

/-- The number of electrons at the sites of the edges. -/
private def edgeCount (S : ModeSet N) : ℕ :=
  (S.filter fun j => (ε.symm (finProdFinEquiv.symm j).1).isRight).card

/-- A state that every `b_{eσ}` annihilates and that has no amplitude without electrons on the
edges vanishes. -/
private theorem eq_zero_of_vertex {ν : ℝ} {ψ : ModeSet N → ℂ}
    (hb : ∀ e σ, smear (bondVector G ε ν e) σ *ᵥ ψ = 0)
    (h0 : ∀ S, edgeCount G ε S = 0 → ψ S = 0) : ψ = 0 := by
  suffices h : ∀ n S, edgeCount G ε S = n → ψ S = 0 from funext fun S => h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0 S hS
    -- an electron at the site of an edge
    obtain ⟨j, hj⟩ := card_pos.1 (hS ▸ hn : 0 < edgeCount G ε S)
    rw [mem_filter] at hj
    obtain ⟨⟨x, σ⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨e, he⟩ := Sum.isRight_iff.1
      (show (ε.symm x).isRight = true by simpa only [symm_apply_apply] using hj.2)
    have hx : x = ε (Sum.inr e) := by rw [← he, apply_symm_apply]
    subst hx
    set m := mode (ε (Sum.inr e), σ) with hm
    have h := congrFun (hb e σ) (S.erase m)
    rw [smear_mulVec_apply, sum_sites G ε, Pi.zero_apply] at h
    have hvert : ∑ p, (bondVector G ε ν e (ε (Sum.inl p)) : ℂ)
        * (electron (ε (Sum.inl p), σ) *ᵥ ψ) (S.erase m) = 0 := by
      refine sum_eq_zero fun p _ => ?_
      rw [electron_mulVec_apply]
      split_ifs with hp
      · rw [mul_zero]
      set q := mode (ε (Sum.inl p), σ) with hq
      have hlt : edgeCount G ε (insert q (S.erase m)) < n := by
        have hsub : edgeCount G ε (insert q (S.erase m))
            = ((S.filter fun j => (ε.symm (finProdFinEquiv.symm j).1).isRight).erase m).card := by
          rw [edgeCount, filter_insert, ite_eq_right, filter_erase]
          rw [hq, mode, symm_apply_apply, symm_apply_apply]
          simp
        rw [hsub, ← hS]
        exact card_erase_lt_of_mem (mem_filter.2 hj)
      rw [ih _ hlt _ rfl, mul_zero, mul_zero]
    have hedge : ∑ e', (bondVector G ε ν e (ε (Sum.inr e')) : ℂ)
        * (electron (ε (Sum.inr e'), σ) *ᵥ ψ) (S.erase m)
        = jwSign m (S.erase m) * ψ S := by
      simp only [bondVector_edge, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one,
        Complex.ofReal_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      rw [electron_mulVec_apply, ← hm, ite_eq_right (notMem_erase _ _), insert_erase hj.1]
    rw [hvert, hedge, zero_add] at h
    refine (mul_eq_zero.1 h).resolve_left fun h => ?_
    have := jwSign_mul_self m (S.erase m)
    rw [h, zero_mul] at this
    exact zero_ne_one this

/-- The basis state with one electron on each vertex, with the spin `s p` at `p`. -/
private def vertexSet (s : V → Fin 2) : ModeSet N := univ.image fun p => mode (ε (Sum.inl p), s p)

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- `|V|` electrons on the vertices, not two at the same vertex, sit one on each vertex. -/
private theorem exists_vertexSet {S : ModeSet N} (hc : S.card = Fintype.card V)
    (h0 : edgeCount G ε S = 0)
    (h2 : ∀ x : Fin N, ¬(mode (x, 0) ∈ S ∧ mode (x, 1) ∈ S)) : ∃ s, S = vertexSet G ε s := by
  have hv : ∀ j ∈ S, ∃ p σ, j = mode (ε (Sum.inl p), σ) := by
    intro j hj
    obtain ⟨⟨x, σ⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨y, rfl⟩ := ε.surjective x
    rcases y with p | e
    · exact ⟨p, σ, rfl⟩
    rw [edgeCount, card_eq_zero] at h0
    refine absurd (show mode (ε (Sum.inr e), σ)
      ∈ S.filter (fun j => (ε.symm (finProdFinEquiv.symm j).1).isRight) from
        mem_filter.2 ⟨hj, ?_⟩) (h0 ▸ notMem_empty _)
    rw [mode, symm_apply_apply, symm_apply_apply]
    rfl
  -- every vertex carries an electron
  have hsurj : ∀ p : V, ∃ σ, mode (ε (Sum.inl p), σ) ∈ S := by
    have hsite : ∀ j ∈ S, ∃ p, (finProdFinEquiv.symm j).1 = ε (Sum.inl p) := by
      intro j hj
      obtain ⟨p, σ, rfl⟩ := hv j hj
      exact ⟨p, by rw [mode, symm_apply_apply]⟩
    have himage : S.image (fun j => (finProdFinEquiv.symm j).1)
        = univ.image fun p => ε (Sum.inl p) := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        obtain ⟨p, hp⟩ := hsite j hj
        exact mem_image.2 ⟨p, mem_univ _, hp.symm⟩
      · rw [card_image_of_injective _ fun p q h => Sum.inl_injective (ε.injective h),
          card_univ, ← hc, card_image_of_injOn]
        intro j hj k hk h
        obtain ⟨⟨x, σ⟩, rfl⟩ := finProdFinEquiv.surjective j
        obtain ⟨⟨y, τ⟩, rfl⟩ := finProdFinEquiv.surjective k
        simp only [symm_apply_apply] at h
        subst h
        rcases eq_or_ne σ τ with rfl | hne
        · rfl
        refine absurd ?_ (h2 x)
        revert hj hk hne
        fin_cases σ <;> fin_cases τ <;> simp +contextual [mode]
    intro p
    have hp : ε (Sum.inl p) ∈ S.image (fun j => (finProdFinEquiv.symm j).1) := by
      rw [himage]
      exact mem_image_of_mem _ (mem_univ p)
    obtain ⟨j, hj, h⟩ := mem_image.1 hp
    obtain ⟨⟨x, σ⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [symm_apply_apply] at h
    exact ⟨σ, h ▸ hj⟩
  choose s hs using hsurj
  refine ⟨s, (eq_of_subset_of_card_le (fun j hj => ?_) ?_).symm⟩
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hj
    exact hs p
  · rw [vertexSet, card_image_of_injective, card_univ, hc]
    intro p q h
    exact Sum.inl_injective (ε.injective (Prod.mk.inj (finProdFinEquiv.injective h)).1)

/-- The product `∏_{p ∈ l} c_{p, s p}` of annihilation operators at the vertices. -/
def strip (s : V → Fin 2) (ψ : ModeSet N → ℂ) : List V → (ModeSet N → ℂ)
  | [] => ψ
  | p :: l => electron (ε (Sum.inl p), s p) *ᵥ strip s ψ l

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Stripping is additive in the state. -/
theorem strip_add (s : V → Fin 2) (a b : ModeSet N → ℂ) (l : List V) :
    strip G ε s (a + b) l = strip G ε s a l + strip G ε s b l := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [strip, strip, strip, ih, mulVec_add]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Stripping commutes with scalar factors. -/
theorem strip_smul (s : V → Fin 2) (c : ℂ) (a : ModeSet N → ℂ) (l : List V) :
    strip G ε s (c • a) l = c • strip G ε s a l := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [strip, strip, ih, mulVec_smul]

private theorem electron_anticomm_apply (p q : Fin N × Fin 2) (φ : ModeSet N → ℂ) :
    electron p *ᵥ (electron q *ᵥ φ) = -(electron q *ᵥ (electron p *ᵥ φ)) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec,
    eq_neg_of_add_eq_zero_left (isAnticommuting_electron.anticomm p q)]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Reordering the annihilation operators changes at most the sign, which does not depend on the
spins or the state. -/
theorem strip_perm {l l' : List V} (h : l.Perm l') :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (s : V → Fin 2) ψ, strip G ε s ψ l = c • strip G ε s ψ l' := by
  induction h with
  | nil => exact ⟨1, one_ne_zero, fun s ψ => (one_smul _ _).symm⟩
  | cons p _ ih =>
    obtain ⟨c, hc, h⟩ := ih
    exact ⟨c, hc, fun s ψ => by rw [strip, strip, h, mulVec_smul]⟩
  | swap p q l =>
    refine ⟨-1, neg_ne_zero.2 one_ne_zero, fun s ψ => ?_⟩
    rw [strip, strip, strip, strip, electron_anticomm_apply, neg_one_smul]
  | trans _ _ ih ih' =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨c', hc', h'⟩ := ih'
    exact ⟨c * c', mul_ne_zero hc hc', fun s ψ => by rw [h, h', smul_smul]⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Two annihilation operators commute with every other one. -/
private theorem strip_pair (s : V → Fin 2) (p q : Fin N × Fin 2) (ψ : ModeSet N → ℂ)
    (l : List V) :
    electron p *ᵥ (electron q *ᵥ strip G ε s ψ l)
      = strip G ε s (electron p *ᵥ (electron q *ᵥ ψ)) l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [strip, strip, ← ih, electron_anticomm_apply q, mulVec_neg, electron_anticomm_apply p,
      neg_neg]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem strip_congr {s s' : V → Fin 2} (ψ : ModeSet N → ℂ) {l : List V}
    (h : ∀ p ∈ l, s p = s' p) : strip G ε s ψ l = strip G ε s' ψ l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [strip, strip, h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The amplitude of `∏_{p ∈ l} c_{p, s p} ψ` is, up to a sign, that of `ψ` with these modes
added. -/
theorem strip_apply (s : V → Fin 2) {l : List V} (hl : l.Nodup) (T : ModeSet N)
    (hT : ∀ p ∈ l, mode (ε (Sum.inl p), s p) ∉ T) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ ψ : ModeSet N → ℂ, strip G ε s ψ l T
      = c * ψ (T ∪ (l.map fun p => mode (ε (Sum.inl p), s p)).toFinset) := by
  induction l generalizing T with
  | nil => exact ⟨1, one_ne_zero, fun ψ => by simp [strip]⟩
  | cons p l ih =>
    obtain ⟨hp, hl'⟩ := List.nodup_cons.1 hl
    set m := mode (ε (Sum.inl p), s p) with hm
    have hmT : m ∉ T := hT p List.mem_cons_self
    obtain ⟨c, hc, h⟩ := ih hl' (insert m T) fun q hq => by
      rw [mem_insert, not_or]
      refine ⟨fun e => hp ?_, hT q (List.mem_cons_of_mem _ hq)⟩
      have := Sum.inl_injective (ε.injective
        (Prod.mk.inj (finProdFinEquiv.injective e)).1)
      exact this ▸ hq
    have hj : jwSign m T ≠ 0 := fun h0 => by
      have := jwSign_mul_self m T
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    refine ⟨jwSign m T * c, mul_ne_zero hj hc, fun ψ => ?_⟩
    rw [strip, electron_mulVec_apply, ← hm, ite_eq_right hmT, h, ← mul_assoc, List.map_cons,
      List.toFinset_cons, union_insert, insert_union]

/-- **Exchanging the spins at the two ends of an edge** does not change the state that remains
after removing the two electrons. -/
private theorem pair_swap {ν : ℝ} {ψ : ModeSet N → ℂ}
    (hb : ∀ e σ, smear (bondVector G ε ν e) σ *ᵥ ψ = 0)
    (hn : ∀ x : Fin N, (electron (x, 1) * electron (x, 0)) *ᵥ ψ = 0) (hν : ν ≠ 0) {p q : V}
    (hpq : G.Adj p q) (σ τ : Fin 2) :
    electron (ε (Sum.inl p), σ) *ᵥ (electron (ε (Sum.inl q), τ) *ᵥ ψ)
      = electron (ε (Sum.inl p), τ) *ᵥ (electron (ε (Sum.inl q), σ) *ᵥ ψ) := by
  set e : G.edgeSet := ⟨s(p, q), hpq⟩ with he
  set x := ε (Sum.inr e) with hx
  set P := ε (Sum.inl p) with hP
  set Q := ε (Sum.inl q) with hQ
  -- `c_{eσ} ψ = -ν (c_{pσ} + c_{qσ}) ψ`
  have hedge : ∀ ρ, electron (x, ρ) *ᵥ ψ
      = -(ν : ℂ) • (electron (P, ρ) *ᵥ ψ + electron (Q, ρ) *ᵥ ψ) := by
    intro ρ
    have h := hb e ρ
    rw [smear, sum_mulVec, sum_sites G ε] at h
    have h1 : ∑ r, ((bondVector G ε ν e (ε (Sum.inl r)) : ℂ)
        • electron (ε (Sum.inl r), ρ)) *ᵥ ψ
        = (ν : ℂ) • (electron (P, ρ) *ᵥ ψ + electron (Q, ρ) *ᵥ ψ) := by
      have hsub : ({p, q} : Finset V) ⊆ univ := subset_univ _
      rw [← sum_subset hsub, sum_pair hpq.ne, smul_add, ← hP, ← hQ]
      · have hp : bondVector G ε ν e P = ν := by
          rw [hP, bondVector_vertex, ite_eq_left (Sym2.mem_mk_left p q)]
        have hq : bondVector G ε ν e Q = ν := by
          rw [hQ, bondVector_vertex, ite_eq_left (Sym2.mem_mk_right p q)]
        rw [hp, hq, smul_mulVec, smul_mulVec]
      · intro r _ hr
        rw [bondVector_vertex, ite_eq_right, Complex.ofReal_zero, zero_smul, zero_mulVec]
        rw [he, Sym2.mem_iff]
        simpa using hr
    have h2 : ∑ e', ((bondVector G ε ν e (ε (Sum.inr e')) : ℂ)
        • electron (ε (Sum.inr e'), ρ)) *ᵥ ψ = electron (x, ρ) *ᵥ ψ := by
      rw [sum_eq_single e, bondVector_edge, ite_eq_left rfl, Complex.ofReal_one, one_smul]
      · intro e' _ h
        rw [bondVector_edge, ite_eq_right h, Complex.ofReal_zero, zero_smul, zero_mulVec]
      · simp
    rw [h1, h2, add_comm] at h
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  -- no double occupancy
  have hdouble : ∀ y : Fin N, ∀ ρ ρ' : Fin 2, electron (y, ρ) *ᵥ (electron (y, ρ') *ᵥ ψ) = 0 := by
    intro y ρ ρ'
    have h10 : electron (y, 1) *ᵥ (electron (y, 0) *ᵥ ψ) = 0 := by rw [mulVec_mulVec, hn]
    have hsq : ∀ m, electron m *ᵥ (electron m *ᵥ ψ) = 0 := fun m => by
      rw [mulVec_mulVec, isAnticommuting_electron.mul_self, zero_mulVec]
    fin_cases ρ <;> fin_cases ρ'
    · exact hsq _
    · rw [electron_anticomm_apply, neg_eq_zero]
      exact h10
    · exact h10
    · exact hsq _
  -- apply `c_{e↓} c_{e↑} ψ = 0`
  have key : electron (P, 1) *ᵥ (electron (Q, 0) *ᵥ ψ)
      + electron (Q, 1) *ᵥ (electron (P, 0) *ᵥ ψ) = 0 := by
    have h : electron (x, 1) *ᵥ (electron (x, 0) *ᵥ ψ) = 0 := by rw [mulVec_mulVec, hn]
    rw [hedge 0, mulVec_smul, mulVec_add, electron_anticomm_apply (x, 1),
      electron_anticomm_apply (x, 1), hedge 1] at h
    simp only [mulVec_smul, mulVec_add, smul_add, hdouble, smul_zero, zero_add, add_zero] at h
    rw [electron_anticomm_apply (P, 0) (Q, 1), electron_anticomm_apply (Q, 0) (P, 1)] at h
    have h' : ((ν : ℂ) * ν) • (electron (P, 1) *ᵥ (electron (Q, 0) *ᵥ ψ)
        + electron (Q, 1) *ᵥ (electron (P, 0) *ᵥ ψ)) = 0 := by
      refine Eq.trans ?_ h
      module
    exact (smul_eq_zero.1 h').resolve_left
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hν) (Complex.ofReal_ne_zero.2 hν))
  have key' : electron (P, 1) *ᵥ (electron (Q, 0) *ᵥ ψ)
      = electron (P, 0) *ᵥ (electron (Q, 1) *ᵥ ψ) := by
    rw [electron_anticomm_apply (P, 0)]
    exact eq_neg_of_add_eq_zero_left key
  fin_cases σ <;> fin_cases τ
  · rfl
  · exact key'.symm
  · exact key'
  · rfl

/-- The amplitude of a ground state does not change when the spins at the two ends of an edge are
exchanged. -/
private theorem strip_swap {ν : ℝ} {ψ : ModeSet N → ℂ}
    (hb : ∀ e σ, smear (bondVector G ε ν e) σ *ᵥ ψ = 0)
    (hn : ∀ x : Fin N, (electron (x, 1) * electron (x, 0)) *ᵥ ψ = 0) (hν : ν ≠ 0) {p q : V}
    (hpq : G.Adj p q) (s : V → Fin 2) :
    strip G ε (s ∘ swap p q) ψ univ.toList = strip G ε s ψ univ.toList := by
  set l := ((univ.erase p).erase q).toList with hl
  have hperm : univ.toList.Perm (p :: q :: l) := by
    refine (List.perm_ext_iff_of_nodup (nodup_toList _) ?_).2 fun r => ?_
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, nodup_toList _⟩⟩
      · simp [hl, hpq.ne]
      · simp [hl]
    · simp only [mem_toList, mem_univ, List.mem_cons, hl, mem_erase, ne_eq, and_true, true_iff]
      by_cases h1 : r = q <;> by_cases h2 : r = p <;> simp [h1, h2]
  obtain ⟨c, -, hc⟩ := strip_perm G ε hperm
  rw [hc, hc]
  congr 1
  have hrest : strip G ε (s ∘ swap p q) (electron (ε (Sum.inl p), s q)
      *ᵥ (electron (ε (Sum.inl q), s p) *ᵥ ψ)) l
      = strip G ε s (electron (ε (Sum.inl p), s q)
        *ᵥ (electron (ε (Sum.inl q), s p) *ᵥ ψ)) l := by
    refine strip_congr G ε _ fun r hr => ?_
    rw [hl, mem_toList, mem_erase, mem_erase] at hr
    rw [Function.comp_apply, swap_apply_of_ne_of_ne hr.2.1 hr.1]
  simp only [strip, Function.comp_apply, swap_apply_left, swap_apply_right]
  rw [strip_pair, strip_pair]
  exact hrest.trans (by rw [pair_swap G ε hb hn hν hpq])

omit [DecidableEq V] in
/-- Two configurations of the spins with the same number of down spins differ by a permutation of
the vertices. -/
private theorem exists_perm_of_card_eq {s s' : V → Fin 2}
    (h : (univ.filter fun p => s p = 1).card = (univ.filter fun p => s' p = 1).card) :
    ∃ π : Perm V, s = s' ∘ π := by
  have hfib : ∀ a : Fin 2, Fintype.card {p // s p = a} = Fintype.card {p // s' p = a} := by
    intro a
    have h1 : Fintype.card {p // s p = 1} = Fintype.card {p // s' p = 1} := by
      simpa only [Fintype.card_subtype] using h
    have h0 : ∀ t : V → Fin 2, Fintype.card {p // t p = 0}
        = Fintype.card V - Fintype.card {p // t p = 1} := fun t => by
      rw [← Fintype.card_subtype_compl]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun p => ?_)
      omega
    fin_cases a
    · simp only [Fin.zero_eta, h0, h1]
    · exact h1
  refine ⟨ofFiberEquiv (f := s) (g := s') fun a => Fintype.equivOfCardEq (hfib a), ?_⟩
  funext p
  exact (ofFiberEquiv_map (fun a => Fintype.equivOfCardEq (hfib a)) p).symm

/-- A ground state whose amplitudes on the vertices vanish for one configuration with each number
of down spins is zero. -/
theorem eq_zero_of_representatives (hG : G.Preconnected) {τ ν U : ℝ} (hτ : 0 < τ)
    (hU : 0 < U) (hν : ν ≠ 0) {ψ : ModeSet N → ℂ} (hψ : ψ ∈ flatGroundSpace G ε τ ν U)
    (r : Fin (Fintype.card V + 1) → V → Fin 2)
    (hr : ∀ k : Fin (Fintype.card V + 1), (univ.filter fun p => r k p = 1).card = k)
    (h0 : ∀ k, strip G ε (r k) ψ univ.toList ∅ = 0) : ψ = 0 := by
  obtain ⟨hsup, hH⟩ := (mem_flatGroundSpace G ε).1 hψ
  obtain ⟨hb, hn⟩ := (hubbard_flatHopping_mulVec_eq_zero_iff G ε hτ hU ν ψ).1 hH
  -- the amplitude does not change under permutations of the spins
  have hinv : ∀ (π : Perm V) (s : V → Fin 2),
      strip G ε (s ∘ π) ψ univ.toList = strip G ε s ψ univ.toList := by
    intro π
    have hπ : π ∈ Subgroup.closure {σ : Perm V | ∃ x y, G.Adj x y ∧ σ = swap x y} := by
      rw [closure_swap_adj_eq_top hG]
      trivial
    induction hπ using Subgroup.closure_induction'' with
    | one => exact fun s => rfl
    | mem σ hσ =>
      obtain ⟨x, y, hxy, rfl⟩ := hσ
      exact fun s => strip_swap G ε hb hn hν hxy s
    | inv_mem σ hσ =>
      obtain ⟨x, y, hxy, rfl⟩ := hσ
      rw [swap_inv]
      exact fun s => strip_swap G ε hb hn hν hxy s
    | mul σ σ' _ _ ih ih' =>
      intro s
      rw [Perm.coe_mul, ← Function.comp_assoc, ih', ih]
  refine eq_zero_of_vertex G ε hb fun S hS => ?_
  by_cases hc : S.card = Fintype.card V
  swap
  · exact hsup S hc
  by_cases h2 : ∃ x : Fin N, mode (x, 0) ∈ S ∧ mode (x, 1) ∈ S
  · obtain ⟨x, h0x, h1x⟩ := h2
    have hne : mode (x, 1) ≠ mode (x, 0) := fun e =>
      one_ne_zero (Prod.mk.inj (finProdFinEquiv.injective e)).2
    set T := (S.erase (mode (x, 0))).erase (mode (x, 1)) with hT
    have h := congrFun (hn x) T
    have h1 : mode (x, 1) ∉ T := notMem_erase _ _
    have h0' : mode (x, 0) ∉ insert (mode (x, 1)) T := by
      rw [mem_insert, not_or, hT]
      exact ⟨hne.symm, fun h => notMem_erase _ _ (mem_of_mem_erase h)⟩
    have hins : insert (mode (x, 0)) (insert (mode (x, 1)) T) = S := by
      rw [hT, insert_erase (mem_erase.2 ⟨hne, h1x⟩), insert_erase h0x]
    rw [← mulVec_mulVec, electron_mulVec_apply, ite_eq_right h1, electron_mulVec_apply,
      ite_eq_right h0', hins, Pi.zero_apply, ← mul_assoc] at h
    refine (mul_eq_zero.1 h).resolve_left (mul_ne_zero ?_ ?_) <;>
    · intro h0
      have := congrArg (fun z => z * z) h0
      simp [jwSign_mul_self] at this
  push Not at h2
  obtain ⟨s, rfl⟩ := exists_vertexSet G ε hc hS fun x h => h2 x h.1 h.2
  have hk : (univ.filter fun p => s p = 1).card < Fintype.card V + 1 :=
    Nat.lt_succ_of_le (card_le_univ _)
  obtain ⟨π, hπ⟩ := exists_perm_of_card_eq (s := s) (s' := r ⟨_, hk⟩) (hr ⟨_, hk⟩).symm
  have h : strip G ε s ψ univ.toList ∅ = 0 := by rw [hπ, hinv, h0]
  obtain ⟨c, hc0, hstrip⟩ := strip_apply G ε s (nodup_toList univ) ∅ fun _ _ => notMem_empty _
  rw [hstrip, empty_union] at h
  have himage : (univ.toList.map fun p => mode (ε (Sum.inl p), s p)).toFinset
      = vertexSet G ε s := by
    ext j
    simp [vertexSet]
  rw [himage] at h
  exact (mul_eq_zero.1 h).resolve_left hc0

end PhysicsMath.CondensedMatter.HubbardModel
