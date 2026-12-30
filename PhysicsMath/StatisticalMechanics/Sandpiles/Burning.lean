module

public import PhysicsMath.StatisticalMechanics.Sandpiles.Counting

/-!
# The burning test of Dhar

Is a given stable configuration recurrent? Burn a site as soon as it has at least as many grains
as the unburnt sites would send to it if each of them toppled once. The configuration is recurrent
if and only if all sites burn in the end, that is, if there is no forbidden set of sites.

The test is stated for matrices `Δ` such that both `Δ` and its transpose are toppling matrices: no
site receives more grains than it loses when all topple, and grains from outside can reach every
site. Symmetric toppling matrices are of this kind; their off-diagonal entries need not be `-1`.

## Physical assumptions
The rule of toppling of `Toppling.lean` and the assumption that an avalanche is over before the
next grain is added. Both are inputs that describe a model.

## Main results
- `isRecurrent_iff_burning`: **the burning test**

## References
- D. Dhar, *Self-organized critical state of sandpile automaton models*, Phys. Rev. Lett. **64**,
  1613 (1990)
- S. N. Majumdar, D. Dhar, *Equivalence between the Abelian sandpile model and the q→0 limit of
  the Potts model*, Physica A **185**, 129 (1992)
- A. E. Holroyd, L. Levine, K. Mészáros, Y. Peres, J. Propp, D. B. Wilson, *Chip-Firing and
  Rotor-Routing on Directed Graphs*, Progress in Probability **60**, 331 (2008)
-/

@[expose] public section

open Finset Matrix

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : Matrix V V ℤ} {hΔ : IsTopplingMatrix Δ}

/-- The grains that the sites receive from outside in the burning test: at every site the column
sum of `Δ`. -/
def burningGrains (Δ : Matrix V V ℤ) : V → ℕ := fun x => (∑ y, Δ y x).toNat

omit [DecidableEq V] in
theorem grains_burningGrains (hT : IsTopplingMatrix Δᵀ) :
    grains (burningGrains Δ) = (1 : V → ℤ) ᵥ* Δ := by
  funext x
  have h : (1 : V → ℤ) ᵥ* Δ = fun x => ∑ y, Δ y x := by
    funext z
    simp [vecMul, dotProduct]
  rw [h]
  exact Int.toNat_of_nonneg (hT.rowSum_nonneg x)

omit [DecidableEq V] in
/-- After the burning grains have been added, every site topples once. -/
private theorem topple_burning (hT : IsTopplingMatrix Δᵀ) (η : V → ℤ) :
    topple Δ (η + grains (burningGrains Δ)) 1 = η := by
  rw [topple, grains_burningGrains hT, add_sub_cancel_right]

/-- With enough burning grains a legal sequence of topplings leads above any configuration. -/
private theorem exists_isLegal_ge (hΔ : IsTopplingMatrix Δ) (hT : IsTopplingMatrix Δᵀ)
    (c : V → ℕ) :
    ∃ (n : ℕ) (l : List V), IsLegal Δ (grains (n • burningGrains Δ)) l ∧
      grains c ≤ topple Δ (grains (n • burningGrains Δ)) (counts l) := by
  -- the numbers of grains that can be produced
  set Reach : (V → ℕ) → Prop := fun c => ∃ (n : ℕ) (l : List V),
    IsLegal Δ (grains (n • burningGrains Δ)) l ∧
      grains c ≤ topple Δ (grains (n • burningGrains Δ)) (counts l) with hReach
  have hadd : ∀ c c', Reach c → Reach c' → Reach (c + c') := by
    rintro c c' ⟨n, l, hl, h⟩ ⟨n', l', hl', h'⟩
    have e : grains ((n + n') • burningGrains Δ)
        = grains (n • burningGrains Δ) + grains (n' • burningGrains Δ) := by
      rw [add_smul, grains_add]
    have htop : topple Δ (grains ((n + n') • burningGrains Δ)) (counts l)
        = topple Δ (grains (n • burningGrains Δ)) (counts l) + grains (n' • burningGrains Δ) := by
      rw [e, topple, topple, sub_add_eq_add_sub]
    refine ⟨n + n', l ++ l', isLegal_append.2 ⟨hl.mono ?_, hl'.mono ?_⟩, ?_⟩
    · rw [e]
      exact le_add_of_nonneg_right (grains_nonneg _)
    · rw [htop]
      exact le_add_of_nonneg_left ((grains_nonneg c).trans h)
    · have e' : topple Δ (grains ((n + n') • burningGrains Δ)) (counts (l ++ l'))
          = topple Δ (grains (n • burningGrains Δ)) (counts l)
            + topple Δ (grains (n' • burningGrains Δ)) (counts l') := by
        rw [counts_append, ← topple_topple, htop, topple, topple, topple, add_sub_assoc]
      rw [e', grains_add]
      exact add_le_add h h'
  have h0 : Reach 0 := ⟨0, [], trivial, by
    have h : grains (0 : V → ℕ) = 0 := by
      funext x
      simp [grains]
    simp [h, counts_nil]⟩
  have hsmul : ∀ (m : ℕ) c, Reach c → Reach (m • c) := fun m c h => by
    induction m with
    | zero => rwa [zero_smul]
    | succ m ih =>
      rw [succ_nsmul]
      exact hadd _ _ ih h
  -- one grain at any site: follow a chain from a site that receives burning grains
  have hsingle : ∀ x, Reach (Pi.single x 1) := fun x => by
    obtain ⟨y, hxy, hy⟩ := hT.chain x
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨1, [], trivial, fun z => ?_⟩
      rw [counts_nil, topple_zero, one_smul]
      simp only [grains, burningGrains, Pi.single_apply]
      split_ifs with h
      · subst h
        change 0 < ∑ w, Δ w z at hy
        omega
      · exact_mod_cast Nat.zero_le _
    | @head a b hab _ ih =>
      change Δ b a < 0 at hab
      obtain ⟨n, l, hl, h⟩ := hsmul (Δ b b).toNat _ ih
      have hd : ((Δ b b).toNat : ℤ) = Δ b b := Int.toNat_of_nonneg (hΔ.diag_pos b).le
      have hb : Δ b b ≤ topple Δ (grains (n • burningGrains Δ)) (counts l) b := by
        refine le_trans ?_ (h b)
        simp [grains, hd]
      refine ⟨n, l ++ [b], isLegal_append.2 ⟨hl, hb, trivial⟩, fun z => ?_⟩
      have hz := h z
      rw [counts_append, ← topple_topple, topple_counts_cons, counts_nil, topple_zero,
        Pi.sub_apply]
      have hne : b ≠ a := fun e => by
        rw [e] at hab
        exact (hΔ.diag_pos a).not_gt hab
      simp only [grains, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Nat.cast_ite, Nat.cast_zero, hd] at hz ⊢
      have key : (if z = a then (1 : ℤ) else 0)
          ≤ (if z = b then Δ b b else 0) - Δ b z := by
        by_cases hzb : z = b
        · have hza : z ≠ a := fun e => hne (hzb.symm.trans e)
          rw [ite_eq_right hza, ite_eq_left hzb, hzb, sub_self]
        rw [ite_eq_right hzb, zero_sub]
        split_ifs with hza
        · rw [hza]
          omega
        · exact neg_nonneg.2 (hΔ.offDiag_nonpos b z (Ne.symm hzb))
      rw [Nat.cast_one]
      linarith
  have hsum : ∀ s : Finset V, Reach (∑ x ∈ s, c x • Pi.single x 1) := fun s => by
    induction s using Finset.induction with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [sum_insert ha]
      exact hadd _ _ (hsmul _ _ (hsingle a)) ih
  have hc : ∑ x, c x • (Pi.single x 1 : V → ℕ) = c := by
    funext z
    simp [Finset.sum_apply, Pi.single_apply]
  exact hc ▸ hsum univ

/-- **The burning test** (Dhar): a stable configuration is recurrent if and only if every nonempty
set `F` of sites has a site with at least as many grains as the others of `F` send to it when each
of them topples once. -/
theorem isRecurrent_iff_burning (hT : IsTopplingMatrix Δᵀ) (η : StableConfig Δ) :
    IsRecurrent hΔ η
      ↔ ∀ F : Finset V, F.Nonempty → ∃ x ∈ F, ∑ y ∈ F.erase x, -Δ y x ≤ (η : V → ℤ) x := by
  set β := burningGrains Δ with hβ
  have hfix := topple_burning (Δ := Δ) hT η
  constructor
  · intro hη F hF
    have hmem : grains β ∈ rowLattice Δ := ⟨1, (grains_burningGrains hT).symm⟩
    have h := congrArg Subtype.val (addGrains_of_mem_rowLattice hη hmem)
    rw [coe_addGrains] at h
    have h0 : 0 ≤ (η : V → ℤ) + grains β := add_nonneg η.nonneg (grains_nonneg β)
    obtain ⟨l, hl, -, hc⟩ := exists_isLegal_counts_eq_odometer hΔ h0
    -- every site has toppled exactly once
    have h1 : counts l = 1 := by
      refine sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero hΔ.det_pos.ne' ?_)
      rw [hc, sub_vecMul, sub_eq_zero, ← grains_burningGrains hT]
      rw [stabilize, topple] at h
      have := sub_eq_iff_eq_add.1 h
      exact (add_left_cancel this).symm
    have hfin : topple Δ ((η : V → ℤ) + grains β) (counts l) = η := by
      rw [h1, hfix]
    obtain ⟨x, hx, hle⟩ := hl.exists_le_topple hΔ.offDiag_nonpos hF fun x _ => by
      have := congrFun h1 x
      simp only [counts, Pi.one_apply, Nat.cast_eq_one] at this
      exact List.count_pos_iff.1 (by omega)
    exact ⟨x, hx, hfin ▸ hle⟩
  · intro h
    obtain ⟨l, hl, hc⟩ := exists_isLegal_of_burns (Δ := Δ) (η := (η : V → ℤ) + grains β)
      (F := univ) fun G _ hG => by
        obtain ⟨z, hz, hle⟩ := h G hG
        refine ⟨z, hz, ?_⟩
        have hcol : (grains β) z = ∑ y ∈ univ \ G, Δ y z + (∑ y ∈ G.erase z, Δ y z + Δ z z) := by
          rw [sum_erase_add _ _ hz, sum_sdiff (subset_univ G), hβ, grains_burningGrains hT]
          simp [vecMul, dotProduct]
        rw [sum_neg_distrib] at hle
        rw [Pi.add_apply, hcol, sum_neg_distrib]
        omega
    have h1 : counts l = 1 := hc.trans (funext fun x => ite_eq_left (mem_univ x))
    have hst : stabilize Δ ((η : V → ℤ) + grains β) = η := by
      have hfin : topple Δ ((η : V → ℤ) + grains β) (counts l) = η := by
        rw [h1, hfix]
      rw [← hl.topple_eq_stabilize hΔ.offDiag_nonpos (hfin.symm ▸ η.isStable), hfin]
    have hη : addGrains hΔ β η = η := Subtype.ext hst
    have hiter : ∀ n : ℕ, addGrains hΔ (n • β) η = η := fun n => by
      induction n with
      | zero => rw [zero_smul, addGrains_zero]
      | succ n ih => rw [succ_nsmul, add_comm, ← addGrains_addGrains, hη, ih]
    -- many burning grains give a recurrent configuration
    obtain ⟨n, l', hl', hge⟩ := exists_isLegal_ge hΔ hT fun x => (Δ x x - 1).toNat
    have h0 : 0 ≤ (η : V → ℤ) + grains (n • β) := add_nonneg η.nonneg (grains_nonneg _)
    have hmono := hl'.mono (le_add_of_nonneg_left (a := grains (n • β)) η.nonneg)
    set c := topple Δ ((η : V → ℤ) + grains (n • β)) (counts l') with hcdef
    have hmax : (maxConfig hΔ : V → ℤ) ≤ c := fun x => by
      have h1 := hge x
      have h2 := η.nonneg x
      have h3 := hΔ.diag_pos x
      have e : c x = (η : V → ℤ) x + topple Δ (grains (n • β)) (counts l') x := by
        simp only [hcdef, topple, Pi.sub_apply, Pi.add_apply]
        ring
      change (((Δ x x - 1).toNat : ℕ) : ℤ) ≤ topple Δ (grains (n • β)) (counts l') x at h1
      simp only [Pi.zero_apply] at h2
      rw [coe_maxConfig]
      have h4 := Int.self_le_toNat (Δ x x - 1)
      linarith
    set ξ : V → ℕ := fun x => (c x - (maxConfig hΔ : V → ℤ) x).toNat with hξ
    have hsum : (maxConfig hΔ : V → ℤ) + grains ξ = c := by
      funext x
      have := hmax x
      simp only [Pi.add_apply, grains, hξ]
      rw [Int.toNat_of_nonneg (sub_nonneg.2 this), add_sub_cancel]
    have e : addGrains hΔ (n • β) η = addGrains hΔ ξ (maxConfig hΔ) := by
      refine Subtype.ext ?_
      rw [coe_addGrains, coe_addGrains, hsum, hmono.stabilize_eq hΔ h0]
    rw [← hiter n, e]
    exact isRecurrent_maxConfig.addGrains ξ

end PhysicsMath.StatisticalMechanics.Sandpiles
