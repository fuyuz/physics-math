module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import PhysicsMath.Elasticity.Frames.Basic
public import PhysicsMath.Mathematics.Stiemke
public import PhysicsMath.Mathematics.ZeroInInteriorHull
public import PhysicsMath.SoftMatter.Jamming.Basic

/-!
# Contact forces in jammed packings

The contacts of a packing form a frame of bars in which the fixed spheres do not move. A set of
contact forces is **in balance** if at every free sphere the pushing forces along the contact
normals add up to zero. A packing is jammed exactly if it is rigid as a frame and carries strictly
positive pushing forces at all contacts in balance (Donev, Torquato, Stillinger and Connelly).
Consequently a jammed packing of `N ≥ 1` free spheres in `d ≥ 1` dimensions has at least
`d N + 1` contacts; if there is no second state of self-stress it has exactly `d N + 1`, and it is
not jammed without any one of them. So the average sphere has about `2 d` contacts, if the walls
are few.

## Physical assumptions
Those of `Jamming/Basic.lean`. The forces are frictionless: they act along the normals of the
contacts. Balance of forces at a sphere is Newton's first law for a sphere at rest without
external load.

## Main definitions
- `Packing.Contact`, `Packing.frame`, `Packing.contactMap`
- `Packing.IsSelfStress`

## Main results
- `Packing.isUnjamming_iff`: first-order motions in terms of the frame
- `Packing.isSelfStress_iff`: balance of forces at every free sphere
- `Packing.isJammed_iff_rigid_and_forces`
- `Packing.IsJammed.card_contacts_ge`: at least `d N + 1` contacts
- `Packing.IsJammed.card_contacts_eq`, `Packing.IsJammed.exists_unjamming_of_contact_removed`
- `Packing.isJammed_iff_mem_interior`, `Packing.IsJammed.card_touchingWall_ge`: a single sphere

## Not covered
Friction at the contacts; the density of random close packing; the number of contacts above the
jamming point.

## References
- R. Connelly, *Rigidity of packings*, Eur. J. Combin. **29**, 1862 (2008)
- A. Donev, S. Torquato, F. H. Stillinger, R. Connelly, *Jamming in hard sphere and disk
  packings*, J. Appl. Phys. **95**, 989 (2004)
- C. F. Moukarzel, *Isostatic Phase Transition and Instability in Stiff Granular Materials*,
  Phys. Rev. Lett. **81**, 1634 (1998)
-/

@[expose] public section

open Module PhysicsMath.Mathematics PhysicsMath.Elasticity.Frames
open scoped InnerProductSpace

namespace PhysicsMath.SoftMatter.Jamming.Packing

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : Packing E ι κ)

/-- The **contacts** of a packing: unordered pairs of different free spheres that touch, and pairs
of a free and a fixed sphere that touch. -/
def Contact : Type _ :=
  {s : Sym2 ι // ¬s.IsDiag ∧ P.Touching s.out.1 s.out.2} ⊕ {x : ι × κ // P.TouchingWall x.1 x.2}

instance [Finite ι] [Finite κ] : Finite P.Contact := by
  unfold Contact
  infer_instance

omit [InnerProductSpace ℝ E] in
private theorem out_ne {s : Sym2 ι} (h : ¬s.IsDiag) : s.out.1 ≠ s.out.2 := by
  intro e
  apply h
  rw [← s.out_eq]
  exact e

/-- The **frame of the contacts**: the centres of all spheres are its joints and the contacts its
bars. A contact with a fixed sphere points from the fixed sphere to the free one. -/
noncomputable def frame : Frame E (ι ⊕ κ) P.Contact where
  pos := Sum.elim P.center P.wall
  src := Sum.elim (fun s => .inl s.1.out.1) (fun x => .inr x.1.2)
  tgt := Sum.elim (fun s => .inl s.1.out.2) (fun x => .inl x.1.1)
  ne := by
    rintro (⟨s, _, hs⟩ | ⟨x, hx⟩) h
    · have h0 : ‖P.center s.out.2 - P.center s.out.1‖ = 0 := by
        rw [sub_eq_zero.2 (show P.center s.out.2 = P.center s.out.1 from h.symm), norm_zero]
      rw [Touching, h0] at hs
      exact (add_pos (P.radius_pos (.inl s.out.1)) (P.radius_pos (.inl s.out.2))).ne hs
    · have h0 : ‖P.center x.1 - P.wall x.2‖ = 0 := by
        rw [sub_eq_zero.2 (show P.center x.1 = P.wall x.2 from h.symm), norm_zero]
      rw [TouchingWall, h0] at hx
      exact (add_pos (P.radius_pos (.inl x.1)) (P.radius_pos (.inr x.2))).ne hx

/-- A displacement of the free spheres as a displacement of all joints of the frame: the fixed
spheres do not move. -/
def extend : (ι → E) →ₗ[ℝ] (ι ⊕ κ → E) where
  toFun u := Sum.elim u 0
  map_add' u v := by
    ext a
    cases a <;> simp
  map_smul' c u := by
    ext a
    cases a <;> simp

/-- The compatibility map of the packing: the rates, to first order, at which the distances of
touching spheres grow under a displacement of the free spheres. -/
noncomputable def contactMap : (ι → E) →ₗ[ℝ] (P.Contact → ℝ) := P.frame.compat ∘ₗ extend

theorem contactMap_nonneg_iff (u : ι → E) (b : P.Contact) :
    0 ≤ P.contactMap u b ↔
      0 ≤ ⟪P.frame.edge b, extend u (P.frame.tgt b) - extend u (P.frame.src b)⟫_ℝ := by
  have h : 0 < ‖P.frame.edge b‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (P.frame.edge_ne_zero b))
  change 0 ≤ ⟪P.frame.dir b, _⟫_ℝ ↔ _
  rw [Frame.dir, real_inner_smul_left, mul_nonneg_iff_of_pos_left h]

/-- A displacement is unjamming exactly if no contact shortens in the frame. -/
theorem isUnjamming_iff (u : ι → E) : P.IsUnjamming u ↔ 0 ≤ P.contactMap u := by
  have key : ∀ i j : ι, ⟪P.center j - P.center i, u j - u i⟫_ℝ
      = ⟪P.center i - P.center j, u i - u j⟫_ℝ := fun i j => by
    rw [← neg_sub (P.center i), ← neg_sub (u i), inner_neg_neg]
  constructor
  · intro h b
    refine (P.contactMap_nonneg_iff u b).2 ?_
    rcases b with ⟨s, hd, hs⟩ | ⟨x, hx⟩
    · exact h.free _ _ (out_ne hd) hs
    · simpa [frame, Frame.edge, extend] using h.wall _ _ hx
  · intro h
    refine ⟨fun i j hij ht => ?_, fun i k ht => ?_⟩
    · set s : Sym2 ι := s(i, j) with hs
      have hd : ¬s.IsDiag := by simpa [hs] using hij
      have hout : (s.out.1 = i ∧ s.out.2 = j) ∨ (s.out.1 = j ∧ s.out.2 = i) := by
        have h1 : s(s.out.1, s.out.2) = s(i, j) := s.out_eq
        exact Sym2.eq_iff.1 h1
      have htouch : P.Touching s.out.1 s.out.2 := by
        rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        exacts [ht, ht.symm]
      have h1 := (P.contactMap_nonneg_iff u _).1 (h (.inl ⟨s, hd, htouch⟩))
      change 0 ≤ ⟪P.center s.out.2 - P.center s.out.1, u s.out.2 - u s.out.1⟫_ℝ at h1
      rcases hout with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at h1
      · exact h1
      · rwa [key]
    · have h1 := (P.contactMap_nonneg_iff u _).1 (h (.inr ⟨(i, k), ht⟩))
      simpa [frame, Frame.edge, extend] using h1

section Forces

variable [Finite ι] [Finite κ] [Fintype P.Contact]

/-- A set of contact forces `f` is **in balance**, a state of self-stress, if it does no work in
any displacement of the free spheres. -/
def IsSelfStress (f : P.Contact → ℝ) : Prop := ∀ u, ∑ b, f b * P.contactMap u b = 0

omit [Finite ι] [Finite κ] in
/-- **Balance of forces**: the contact forces are in balance exactly if at every free sphere they
add up to zero. -/
theorem isSelfStress_iff [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : P.Contact → ℝ) : P.IsSelfStress f ↔ ∀ i, P.frame.forces f (.inl i) = 0 := by
  have h : ∀ u, ∑ b, f b * P.contactMap u b = ∑ i, ⟪P.frame.forces f (.inl i), u i⟫_ℝ := by
    intro u
    have h1 := P.frame.sum_inner_forces f (extend u)
    rw [Fintype.sum_sum_type] at h1
    simpa [extend, contactMap] using h1.symm
  refine ⟨fun hf i => ext_inner_right ℝ fun x => ?_, fun hf u => by simp [h, hf]⟩
  have h1 := hf (Pi.single i x)
  rw [h, Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, inner_zero_right],
    Pi.single_eq_same] at h1
  rw [h1, inner_zero_left]

variable [FiniteDimensional ℝ E]

/-- **A packing is jammed exactly if it is rigid as a frame and carries strictly positive pushing
forces at all contacts in balance.** -/
theorem isJammed_iff_rigid_and_forces :
    P.IsJammed ↔ (∀ u, P.contactMap u = 0 → u = 0) ∧
      ∃ f : P.Contact → ℝ, (∀ b, 0 < f b) ∧ P.IsSelfStress f := by
  have hst := stiemke (LinearMap.range P.contactMap)
  simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff] at hst
  rw [P.isJammed_iff]
  simp only [isUnjamming_iff]
  constructor
  · intro h
    have h0 : ∀ u, P.contactMap u = 0 → u = 0 := fun u hu => h u hu.ge
    exact ⟨h0, hst.1 fun u hu => by rw [h u hu, map_zero]⟩
  · rintro ⟨h0, hf⟩ u hu
    exact h0 u (hst.2 hf u hu)

omit [Finite ι] [Finite κ] [FiniteDimensional ℝ E] in
/-- The states of self-stress and the rank of the contact map add up to the number of
contacts. -/
private theorem finrank_selfStress_add_rank (S : Submodule ℝ (P.Contact → ℝ))
    (hS : ∀ f, f ∈ S ↔ P.IsSelfStress f) :
    finrank ℝ S + finrank ℝ (LinearMap.range P.contactMap) = Fintype.card P.Contact := by
  classical
  have e : S = (LinearMap.range P.contactMap).dualAnnihilator.comap
      (dotProductEquiv ℝ P.Contact).toLinearMap := by
    ext f
    rw [hS, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    simp [IsSelfStress, dotProductEquiv, dotProduct]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range P.contactMap)
  rw [finrank_fintype_fun_eq_card] at h
  rw [e, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  omega

/-- The submodule of the states of self-stress. -/
def selfStresses : Submodule ℝ (P.Contact → ℝ) where
  carrier := {f | P.IsSelfStress f}
  add_mem' hf hg u := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hf u, hg u, add_zero]
  zero_mem' u := by simp
  smul_mem' c f hf u := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hf u, mul_zero]

/-- In a jammed packing the number of contacts is `d N` plus the number of states of
self-stress. -/
theorem IsJammed.card_contacts [Fintype ι] {P : Packing E ι κ} [Fintype P.Contact]
    (hP : P.IsJammed) :
    Fintype.card P.Contact
      = finrank ℝ E * Fintype.card ι + finrank ℝ P.selfStresses := by
  have h0 := (P.isJammed_iff_rigid_and_forces.1 hP).1
  have h1 := LinearMap.finrank_range_of_inj (f := P.contactMap)
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 h0))
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h1
  have h2 := P.finrank_selfStress_add_rank P.selfStresses fun _ => Iff.rfl
  omega

/-- A jammed packing with at least one free sphere, in at least one dimension, has a state of
self-stress. -/
private theorem IsJammed.selfStresses_pos [Nonempty ι] [Nontrivial E] {P : Packing E ι κ}
    [Fintype P.Contact] (hP : P.IsJammed) : 0 < finrank ℝ P.selfStresses := by
  obtain ⟨h0, f, hf, hfs⟩ := P.isJammed_iff_rigid_and_forces.1 hP
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hu : (fun _ : ι => x) ≠ 0 := fun h => hx (congrFun h (Classical.arbitrary ι))
  obtain ⟨b, -⟩ := Function.ne_iff.1 fun h => hu (h0 _ h)
  refine finrank_pos_iff_exists_ne_zero.2 ⟨⟨f, hfs⟩, fun h => (hf b).ne' ?_⟩
  exact congrFun (congrArg Subtype.val h) b

/-- **A jammed packing of `N ≥ 1` spheres has at least `d N + 1` contacts.** -/
theorem IsJammed.card_contacts_ge [Fintype ι] [Nonempty ι] [Nontrivial E] {P : Packing E ι κ}
    [Fintype P.Contact] (hP : P.IsJammed) :
    finrank ℝ E * Fintype.card ι + 1 ≤ Fintype.card P.Contact := by
  have h1 := hP.card_contacts
  have h2 := hP.selfStresses_pos
  omega

/-- Without a second state of self-stress a jammed packing has exactly `d N + 1` contacts. -/
theorem IsJammed.card_contacts_eq [Fintype ι] [Nonempty ι] [Nontrivial E] {P : Packing E ι κ}
    [Fintype P.Contact] (hP : P.IsJammed) (h : finrank ℝ P.selfStresses ≤ 1) :
    Fintype.card P.Contact = finrank ℝ E * Fintype.card ι + 1 := by
  have h1 := hP.card_contacts
  have h2 := hP.selfStresses_pos
  omega

/-- **Without a second state of self-stress every contact is needed**: for each contact there is a
displacement other than zero that does not shorten any other contact. -/
theorem IsJammed.exists_unjamming_of_contact_removed [Nonempty ι] [Nontrivial E]
    {P : Packing E ι κ} [Fintype P.Contact] (hP : P.IsJammed)
    (h : finrank ℝ P.selfStresses ≤ 1) (b : P.Contact) :
    ∃ u ≠ 0, ∀ b' ≠ b, 0 ≤ P.contactMap u b' := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨-, f, hf, hfs⟩ := P.isJammed_iff_rigid_and_forces.1 hP
  have hf0 : (⟨f, hfs⟩ : P.selfStresses) ≠ 0 := fun h =>
    (hf b).ne' (congrFun (congrArg Subtype.val h) b)
  have hspan : ∀ g, P.IsSelfStress g → g b = 0 → g = 0 := by
    intro g hg hgb
    have h1 : finrank ℝ P.selfStresses = 1 :=
      le_antisymm h hP.selfStresses_pos
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hf0).1 h1 ⟨g, hg⟩
    have hc' : c • f = g := congrArg Subtype.val hc
    have hc0 : c = 0 := by
      have := congrFun hc' b
      rw [Pi.smul_apply, smul_eq_mul, hgb] at this
      exact (mul_eq_zero.1 this).resolve_right (hf b).ne'
    rw [← hc', hc0, zero_smul]
  set T : (ι → E) →ₗ[ℝ] ({b' // b' ≠ b} → ℝ) :=
    LinearMap.pi fun b' => LinearMap.proj b'.1 ∘ₗ P.contactMap with hT
  have surj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
      inferInstance
    obtain ⟨g, rfl⟩ := (dotProductEquiv ℝ {b' // b' ≠ b}).surjective φ
    refine hφ0 ?_
    set G : P.Contact → ℝ := fun b' => if h : b' ≠ b then g ⟨b', h⟩ else 0 with hG
    have hGs : P.IsSelfStress G := by
      intro u
      have h1 : dotProductEquiv ℝ {b' // b' ≠ b} g (T u)
          ∈ (LinearMap.range T).map (dotProductEquiv ℝ {b' // b' ≠ b} g) :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
      rw [hφ, Submodule.mem_bot] at h1
      rw [Fintype.sum_eq_add_sum_subtype_ne _ b]
      simp only [hG, ne_eq, not_true_eq_false, dite_false, zero_mul, zero_add]
      refine Eq.trans (Finset.sum_congr rfl fun b' _ => ?_) h1
      rw [dite_eq_left b'.2]
      rfl
    have hG0 := hspan G hGs (by simp [hG])
    have : g = 0 := by
      funext b'
      have := congrFun hG0 b'.1
      simpa [hG, b'.2] using this
    rw [this, map_zero]
  obtain ⟨u, hu⟩ := surj fun _ => 1
  have hu1 : ∀ b' ≠ b, P.contactMap u b' = 1 := fun b' hb' => congrFun hu ⟨b', hb'⟩
  refine ⟨u, fun h0 => ?_, fun b' hb' => (hu1 b' hb').symm ▸ zero_le_one⟩
  have h1 := hP.card_contacts_ge
  have h2 : 0 < finrank ℝ E * Fintype.card ι := Nat.mul_pos finrank_pos Fintype.card_pos
  obtain ⟨b', hb'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card P.Contact) b
  have h3 := hu1 b' hb'
  rw [h0, map_zero] at h3
  exact zero_ne_one h3

end Forces

section Single

variable [Unique ι] [Finite κ] [FiniteDimensional ℝ E] [Nontrivial E]

/-- The unit normals at the contacts of a single free sphere, pointing from the fixed spheres to
it. -/
def wallNormals : Set E :=
  {n | ∃ k, P.TouchingWall default k ∧
    n = ‖P.center default - P.wall k‖⁻¹ • (P.center default - P.wall k)}

/-- **A single sphere is held exactly if** zero lies in the interior of the convex hull of the
normals of its contacts. -/
theorem isJammed_iff_mem_interior :
    P.IsJammed ↔ (0 : E) ∈ interior (convexHull ℝ P.wallNormals) := by
  have key : ∀ u : ι → E, P.IsUnjamming u ↔ ∀ n ∈ P.wallNormals, ⟪n, -u default⟫_ℝ ≤ 0 := by
    intro u
    have pos : ∀ k, 0 < ‖P.center default - P.wall k‖⁻¹ := fun k => inv_pos.2
      ((add_pos (P.radius_pos (.inl default)) (P.radius_pos (.inr k))).trans_le
        (P.le_dist_wall default k))
    have sign : ∀ k, ⟪‖P.center default - P.wall k‖⁻¹ • (P.center default - P.wall k),
        -u default⟫_ℝ ≤ 0 ↔ 0 ≤ ⟪P.center default - P.wall k, u default⟫_ℝ := fun k => by
      rw [inner_neg_right, neg_nonpos, real_inner_smul_left, mul_nonneg_iff_of_pos_left (pos k)]
    constructor
    · rintro h n ⟨k, hk, rfl⟩
      exact (sign k).2 (h.wall _ _ hk)
    · intro h
      refine ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun i k hk => ?_⟩
      obtain rfl := Unique.eq_default i
      exact (sign k).1 (h _ ⟨k, hk, rfl⟩)
  rw [P.isJammed_iff, zero_mem_interior_convexHull_iff]
  constructor
  · intro h x hx
    have h1 := h (fun _ => -x) ((key _).2 (by simpa using hx))
    exact neg_eq_zero.1 (congrFun h1 default)
  · intro h u hu
    have h1 := h _ ((key u).1 hu)
    funext i
    rw [Unique.eq_default i]
    exact neg_eq_zero.1 h1

/-- **A single sphere needs at least `d + 1` contacts** to be held. -/
theorem IsJammed.card_touchingWall_ge {P : Packing E ι κ} (hP : P.IsJammed) :
    finrank ℝ E + 1 ≤ Nat.card {k // P.TouchingWall default k} := by
  have : Fintype P.Contact := Fintype.ofFinite _
  have h := hP.card_contacts_ge
  rw [Fintype.card_unique, mul_one, ← Nat.card_eq_fintype_card] at h
  have empty : IsEmpty {s : Sym2 ι // ¬s.IsDiag ∧ P.Touching s.out.1 s.out.2} :=
    ⟨fun s => out_ne s.2.1 (Subsingleton.elim _ _)⟩
  have e : P.Contact ≃ {k // P.TouchingWall default k} :=
    (Equiv.emptySum _ _).trans
      { toFun := fun x => ⟨x.1.2, by
          have h := x.2
          rwa [Unique.eq_default x.1.1] at h⟩
        invFun := fun k => ⟨(default, k.1), k.2⟩
        left_inv := fun x => Subtype.ext (Prod.ext (Unique.eq_default _).symm rfl)
        right_inv := fun _ => rfl }
  rwa [Nat.card_congr e] at h

end Single

end PhysicsMath.SoftMatter.Jamming.Packing
