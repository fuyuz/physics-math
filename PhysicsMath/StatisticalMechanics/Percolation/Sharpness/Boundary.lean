module

public import PhysicsMath.Mathematics.GraphDistance
public import PhysicsMath.StatisticalMechanics.Percolation.Correlations
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sym

/-!
# The boundary decomposition of a connection

For a finite set of sites `S` that contains `v` let `φ_p(S)` be `p` times the sum over the bonds
`xy` that leave `S` of the probability that `v` is connected to `x` inside `S`. A connection from
`v` to a site outside `S` leaves the cluster of `v` in `S` through such a bond, and afterwards does
not touch that cluster. The two pieces use different bonds, so they are independent.

## Physical assumptions
- Bond percolation (`Percolation/Basic.lean`) on a locally finite graph.

## Main definitions
- `connWithin`: connection by open bonds inside a set of sites
- `edgeBoundary`, `phi`: the bonds that leave `S`, and `φ_p(S)`

## Main results
- `exists_last_exit`, `exists_exit_of_reachable`: a connection leaves a set for the last time
- `real_le_phi_mul`: the decomposition at the boundary of `S`

Not covered: graphs that are not locally finite, bonds of long range.

## References
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for
  Bernoulli percolation and the Ising model*, Commun. Math. Phys. **343**, 725 (2016)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph Set unitInterval PhysicsMath.Mathematics
open Finset (sum_le_sum)

namespace PhysicsMath.StatisticalMechanics.Percolation

variable {V : Type*} {G : SimpleGraph V} {p : I} {ω ω' : Set (Sym2 V)} {T : Set V} {v x y z : V}

/-! ### Connections inside a set of sites -/

/-- The bonds with both ends in `T`. -/
def bondsWithin (T : Set V) : Set (Sym2 V) := {e | ∀ a ∈ e, a ∈ T}

@[simp]
theorem mk_mem_bondsWithin : s(x, y) ∈ bondsWithin T ↔ x ∈ T ∧ y ∈ T := by
  simp [bondsWithin, Sym2.mem_iff]

/-- The event that `x` is connected to `y` by open bonds inside `T`. -/
def connWithin (G : SimpleGraph V) (T : Set V) (x y : V) : Set (Set (Sym2 V)) :=
  (fun ω => ω ∩ bondsWithin T) ⁻¹' connEvent G x y

theorem mem_connWithin :
    ω ∈ connWithin G T x y ↔ (openGraph G (ω ∩ bondsWithin T)).Reachable x y := Iff.rfl

theorem connWithin_univ (G : SimpleGraph V) (x y : V) :
    connWithin G univ x y = connEvent G x y := by
  have : bondsWithin (univ : Set V) = univ := eq_univ_of_forall fun e a _ => mem_univ a
  simp only [connWithin, this, inter_univ, preimage_id']

theorem measurableSet_connWithin [Countable V] (G : SimpleGraph V) (T : Set V) (x y : V) :
    MeasurableSet (connWithin G T x y) :=
  measurable_inter_const _ (measurableSet_connEvent G x y)

theorem isUpperSet_connWithin (G : SimpleGraph V) (T : Set V) (x y : V) :
    IsUpperSet (connWithin G T x y) := fun _ _ h hr =>
  isUpperSet_connEvent G x y (inter_subset_inter_left _ h) hr

theorem determinedBy_connWithin (G : SimpleGraph V) (T : Set V) (x y : V) :
    DeterminedBy (bondsWithin T) (connWithin G T x y) := fun s t h => by
  simp only [connWithin, mem_preimage, h]

theorem connWithin_mono {T' : Set V} (h : T ⊆ T') :
    connWithin G T x y ⊆ connWithin G T' x y := fun ω hr => by
  have hb : bondsWithin T ⊆ bondsWithin T' := fun e he a ha => h (he a ha)
  exact isUpperSet_connEvent G x y (inter_subset_inter_right ω hb) hr

/-- Open connections inside `T` see only the bonds of the graph inside `T`. -/
theorem openGraph_inter_congr {s t F : Set (Sym2 V)}
    (hF : ∀ e ∈ G.edgeSet, e ∈ bondsWithin T → e ∈ F) (h : s ∩ F = t ∩ F) :
    openGraph G (s ∩ bondsWithin T) = openGraph G (t ∩ bondsWithin T) := by
  ext a b
  simp only [openGraph_adj, mem_inter_iff]
  refine and_congr_right fun hadj => and_congr_left fun hT => ?_
  simpa [hF _ hadj hT] using Set.ext_iff.1 h s(a, b)

open scoped Classical in
/-- The bonds of the graph inside a finite set of sites. -/
noncomputable def bondsIn (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  S.sym2.filter (· ∈ G.edgeSet)

theorem mem_bondsIn {S : Finset V} {e : Sym2 V} :
    e ∈ bondsIn G S ↔ e ∈ G.edgeSet ∧ e ∈ bondsWithin (S : Set V) := by
  classical
  rw [bondsIn, Finset.mem_filter, Finset.mem_sym2_iff, and_comm]
  rfl

theorem bondsIn_subset_edgeSet (S : Finset V) : (bondsIn G S : Set (Sym2 V)) ⊆ G.edgeSet :=
  fun _ he => (mem_bondsIn.1 he).1

theorem determinedBy_connWithin_bondsIn (S : Finset V) (x y : V) :
    DeterminedBy (bondsIn G S : Set (Sym2 V)) (connWithin G S x y) := fun s t h => by
  rw [mem_connWithin, mem_connWithin,
    openGraph_inter_congr (fun _ he hw => mem_bondsIn.2 ⟨he, hw⟩) h]

/-- **The last exit**: an open connection to a site outside `C` either avoids `C`, or has a last
bond from `C` to its complement after which it avoids `C`. -/
theorem exists_last_exit {C : Set V} (hz : z ∉ C) (h : (openGraph G ω).Reachable v z)
    (hv : v ∈ C) : ∃ a b, a ∈ C ∧ b ∉ C ∧ (openGraph G ω).Adj a b ∧
      (openGraph G (ω ∩ bondsWithin Cᶜ)).Reachable b z := by
  have key : ∀ {a b : V}, (openGraph G ω).Walk a b → b ∉ C →
      (a ∉ C ∧ (openGraph G (ω ∩ bondsWithin Cᶜ)).Reachable a b) ∨
      ∃ c d, c ∈ C ∧ d ∉ C ∧ (openGraph G ω).Adj c d ∧
        (openGraph G (ω ∩ bondsWithin Cᶜ)).Reachable d b := by
    intro a b w
    induction w with
    | nil => exact fun h => Or.inl ⟨h, .rfl⟩
    | @cons a c b hac _ ih =>
      intro hb
      rcases ih hb with ⟨hc, hcb⟩ | h
      swap
      · exact Or.inr h
      by_cases ha : a ∈ C
      · exact Or.inr ⟨a, c, ha, hc, hac, hcb⟩
      · refine Or.inl ⟨ha, (Adj.reachable ?_).trans hcb⟩
        rw [openGraph_adj] at hac ⊢
        exact ⟨hac.1, hac.2, mk_mem_bondsWithin.2 ⟨ha, hc⟩⟩
  obtain ⟨w⟩ := h
  exact (key w hz).resolve_left fun h => h.1 hv

/-! ### The boundary of a set and `φ_p(S)` -/

section Boundary

variable [DecidableEq V] [G.LocallyFinite] {S : Finset V}

/-- The bonds that leave `S`, each with its end in `S` first. -/
def edgeBoundary (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V) : Finset (V × V) :=
  S.biUnion fun x => (G.neighborFinset x \ S).image (x, ·)

theorem mem_edgeBoundary {b : V × V} :
    b ∈ edgeBoundary G S ↔ b.1 ∈ S ∧ b.2 ∉ S ∧ G.Adj b.1 b.2 := by
  obtain ⟨a, c⟩ := b
  simp only [edgeBoundary, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
    mem_neighborFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, y, ⟨hadj, hy⟩, rfl, rfl⟩
    exact ⟨hx, hy, hadj⟩
  · rintro ⟨hx, hy, hadj⟩
    exact ⟨a, hx, c, ⟨hadj, hy⟩, rfl, rfl⟩

/-- `φ_p(S) = p ∑_{xy ∈ ∂S} P_p(v ↔ x inside S)`: the mean number of open ways out of `S`. -/
noncomputable def phi (G : SimpleGraph V) [G.LocallyFinite] (p : I) (v : V) (S : Finset V) : ℝ :=
  p * ∑ b ∈ edgeBoundary G S, (bondMeasure G p).real (connWithin G S v b.1)

theorem phi_nonneg (p : I) (v : V) (S : Finset V) : 0 ≤ phi G p v S :=
  mul_nonneg p.2.1 (Finset.sum_nonneg fun _ _ => measureReal_nonneg)

theorem phi_mono [Countable V] {q : I} (h : p ≤ q) (v : V) (S : Finset V) :
    phi G p v S ≤ phi G q v S :=
  mul_le_mul h (sum_le_sum fun _ _ => setBernoulli_mono (measurableSet_connWithin ..)
    (isUpperSet_connWithin ..) subset_rfl h)
    (Finset.sum_nonneg fun _ _ => measureReal_nonneg) q.2.1

/-- The sites of `S` that are connected to `v` inside `S`. -/
noncomputable def clusterWithin (G : SimpleGraph V) (S : Finset V) (v : V)
    (ω : Set (Sym2 V)) : Finset V :=
  open scoped Classical in S.filter fun x => ω ∈ connWithin G S v x

omit [DecidableEq V] [G.LocallyFinite] in
theorem mem_clusterWithin (hv : v ∈ S) :
    x ∈ clusterWithin G S v ω ↔ ω ∈ connWithin G S v x := by
  classical
  refine Finset.mem_filter.trans (and_iff_right_of_imp fun h => ?_)
  refine mem_of_reachable (C := (S : Set V)) (fun a b _ hab => ?_) (by exact_mod_cast hv) h
  exact (mk_mem_bondsWithin.1 (openGraph_adj.1 hab).2.2).2

/-- The bonds inside `S` with an end in `C`. -/
private def exploredBonds (S C : Finset V) : Set (Sym2 V) :=
  {e | e ∈ bondsWithin (S : Set V) ∧ ∃ a ∈ e, a ∈ C}

omit [DecidableEq V] [G.LocallyFinite] in
/-- The cluster of `v` in `S` is found by looking at the bonds that touch it. -/
private theorem determinedBy_clusterWithin (hv : v ∈ S) (C : Finset V) :
    DeterminedBy (exploredBonds S C) {ω | clusterWithin G S v ω = C} := by
  have key : ∀ s t : Set (Sym2 V), s ∩ exploredBonds S C = t ∩ exploredBonds S C →
      clusterWithin G S v s = C → clusterWithin G S v t = C := by
    intro s t h hC
    have hvC : v ∈ C := hC ▸ (mem_clusterWithin hv).2 .rfl
    have hbond : ∀ a b, a ∈ C → a ∈ S → b ∈ S → (s(a, b) ∈ s ↔ s(a, b) ∈ t) :=
      fun a b ha haS hbS => by
        have he : s(a, b) ∈ exploredBonds S C :=
          ⟨mk_mem_bondsWithin.2 ⟨haS, hbS⟩, a, Sym2.mem_mk_left a b, ha⟩
        have := Set.ext_iff.1 h s(a, b)
        simpa [he] using this
    have hCs : ∀ x, x ∈ C ↔ (openGraph G (s ∩ bondsWithin S)).Reachable v x := fun x => by
      rw [← hC, mem_clusterWithin hv, mem_connWithin]
    ext x
    rw [mem_clusterWithin hv, mem_connWithin]
    constructor
    · -- No open bond of `t` leaves `C`.
      refine fun hx => mem_of_reachable (C := (C : Set V)) (fun a b ha hab => ?_) hvC hx
      obtain ⟨hadj, hω, hS⟩ := openGraph_adj.1 hab
      rw [mk_mem_bondsWithin] at hS
      have hs : s(a, b) ∈ s := (hbond a b ha hS.1 hS.2).2 hω
      refine (hCs b).2 (((hCs a).1 ha).trans (Adj.reachable ?_))
      exact openGraph_adj.2 ⟨hadj, hs, mk_mem_bondsWithin.2 hS⟩
    · intro hx
      -- Every site of `C` is reached in `t` as well.
      have : x ∈ {y : V | y ∈ C ∧ (openGraph G (t ∩ bondsWithin S)).Reachable v y} := by
        refine mem_of_reachable (fun a b ha hab => ?_) ⟨hvC, .rfl⟩ ((hCs x).1 hx)
        obtain ⟨hadj, hω, hS⟩ := openGraph_adj.1 hab
        have hS' := mk_mem_bondsWithin.1 hS
        refine ⟨(hCs b).2 (((hCs a).1 ha.1).trans (Adj.reachable hab)), ha.2.trans
          (Adj.reachable (openGraph_adj.2 ⟨hadj, ?_, hS⟩))⟩
        exact (hbond a b ha.1 hS'.1 hS'.2).1 hω
      exact this.2
  exact fun s t h => ⟨key s t h, key t s h.symm⟩

omit [G.LocallyFinite] in
private theorem measurableSet_clusterWithin [Countable V] (hv : v ∈ S) (C : Finset V) :
    MeasurableSet {ω | clusterWithin G S v ω = C} := by
  have : {ω | clusterWithin G S v ω = C}
      = ⋂ x, {ω | ω ∈ connWithin G S v x ↔ x ∈ C} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff, mem_clusterWithin hv]
  rw [this]
  refine MeasurableSet.iInter fun x => ?_
  by_cases hx : x ∈ C
  · simp only [hx, iff_true]
    exact measurableSet_connWithin ..
  · simp only [hx, iff_false]
    exact (measurableSet_connWithin ..).compl

omit [G.LocallyFinite] in
private theorem sum_real_clusterWithin [Countable V] (hv : v ∈ S) :
    ∑ C ∈ S.powerset with x ∈ C, (bondMeasure G p).real {ω | clusterWithin G S v ω = C}
      = (bondMeasure G p).real (connWithin G S v x) := by
  rw [← measureReal_biUnion_finset
    (fun C _ D _ hCD => Set.disjoint_left.2 fun ω h1 h2 =>
      hCD ((show clusterWithin G S v ω = C from h1).symm.trans h2))
    fun C _ => measurableSet_clusterWithin hv C]
  congr 1
  ext ω
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_powerset, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨C, ⟨-, hxC⟩, rfl⟩
    exact (mem_clusterWithin hv).1 hxC
  · intro h
    exact ⟨_, ⟨by classical exact Finset.filter_subset _ _, (mem_clusterWithin hv).2 h⟩, rfl⟩

/-- **The decomposition at the boundary of `S`.** Let `A` be covered by the events: the cluster of
`v` in `S` is `C`, a bond `ab` from `C` out of `S` is open, and `B b C` happens, an event of the
bonds that do not touch `C`. If `P(B b C) ≤ M`, then `P(A) ≤ φ_p(S) M`. -/
theorem real_le_phi_mul [Countable V] (hv : v ∈ S) {A : Set (Set (Sym2 V))}
    {B : V → Finset V → Set (Set (Sym2 V))} {M : V → ℝ}
    (hBm : ∀ (b : V) (C : Finset V), MeasurableSet (B b C))
    (hBd : ∀ (b : V) (C : Finset V), DeterminedBy (bondsWithin (C : Set V)ᶜ) (B b C))
    (hBM : ∀ b ∈ edgeBoundary G S, ∀ C : Finset V, (bondMeasure G p).real (B b.2 C) ≤ M b.2)
    (hcover : ∀ ω, ω ⊆ G.edgeSet → ω ∈ A → ∃ C ⊆ S, ∃ b ∈ edgeBoundary G S,
      b.1 ∈ C ∧ ω ∈ connWithin G S v b.1 ∧ clusterWithin G S v ω = C ∧
        s(b.1, b.2) ∈ ω ∧ ω ∈ B b.2 C) :
    (bondMeasure G p).real A
      ≤ p * ∑ b ∈ edgeBoundary G S, (bondMeasure G p).real (connWithin G S v b.1) * M b.2 := by
  set μ := bondMeasure G p with hμ
  set E : Finset V → Set (Set (Sym2 V)) := fun C => {ω | clusterWithin G S v ω = C} with hE
  have hae : μ.real A ≤ μ.real (⋃ b ∈ edgeBoundary G S, ⋃ C ∈ S.powerset.filter (b.1 ∈ ·),
      E C ∩ {ω | s(b.1, b.2) ∈ ω} ∩ B b.2 C) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    refine (setBernoulli_ae_subset (u := G.edgeSet) (p := p)).mono fun ω hsub hA => ?_
    obtain ⟨C, hCS, b, hb, hbC, -, hC, he, hB⟩ := hcover ω hsub hA
    exact mem_iUnion₂.2 ⟨b, hb, mem_iUnion₂.2 ⟨C,
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hCS, hbC⟩, ⟨hC, he⟩, hB⟩⟩
  refine hae.trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [Finset.mul_sum]
  refine sum_le_sum fun b hb => (measureReal_biUnion_finset_le _ _).trans ?_
  obtain ⟨hbS, hbn, hadj⟩ := mem_edgeBoundary.1 hb
  rw [← sum_real_clusterWithin hv, Finset.sum_mul, Finset.mul_sum]
  refine sum_le_sum fun C hC => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  have hbond := measurableSet_setOf_mem s(b.1, b.2)
  have hdbond := determinedBy_setOf_mem s(b.1, b.2)
  have hpbond : μ.real {ω | s(b.1, b.2) ∈ ω} = p := setBernoulli_real_setOf_mem hadj p
  have hdE := determinedBy_clusterWithin (G := G) hv C
  have h1 : Disjoint (exploredBonds S C) {s(b.1, b.2)} :=
    disjoint_singleton_right.2 fun h => hbn (mk_mem_bondsWithin.1 h.1).2
  have h2 : Disjoint (exploredBonds S C ∪ {s(b.1, b.2)}) (bondsWithin (C : Set V)ᶜ) := by
    rw [disjoint_union_left, Set.disjoint_left, Set.disjoint_left]
    refine ⟨fun e he h => ?_, fun e he h => ?_⟩
    · obtain ⟨a, ha, haC⟩ := he.2
      exact h a ha haC
    · rw [mem_singleton_iff] at he
      subst he
      exact (mk_mem_bondsWithin.1 h).1 hC.2
  have hEm := measurableSet_clusterWithin (G := G) hv C
  have hprod : μ.real (E C ∩ {ω | s(b.1, b.2) ∈ ω} ∩ B b.2 C)
      = μ.real (E C) * p * μ.real (B b.2 C) := by
    rw [← hpbond, hμ, bondMeasure, setBernoulli_real_inter_of_disjoint (hEm.inter hbond)
      (hBm _ _) ((hdE.mono subset_union_left).inter (hdbond.mono subset_union_right))
      (hBd _ _) h2, setBernoulli_real_inter_of_disjoint hEm hbond hdE hdbond h1]
  rw [hprod]
  refine (mul_le_mul_of_nonneg_left (hBM b hb C)
    (mul_nonneg measureReal_nonneg p.2.1)).trans_eq ?_
  ring

/-- **The decomposition applied to a connection that leaves `S`**, made of some of the open
bonds: the cluster of `v` in `S` is that of all open bonds. -/
theorem exists_exit_of_reachable {η : Set (Sym2 V)} (hv : v ∈ S)
    (hz : z ∉ clusterWithin G S v ω) (hη : η ⊆ ω) (h : (openGraph G η).Reachable v z) :
    ∃ b ∈ edgeBoundary G S, b.1 ∈ clusterWithin G S v ω ∧
      ω ∈ connWithin G S v b.1 ∧ s(b.1, b.2) ∈ η ∧
      (openGraph G (η ∩ bondsWithin (clusterWithin G S v ω : Set V)ᶜ)).Reachable b.2 z := by
  obtain ⟨a, b, ha, hb, hab, hr⟩ := exists_last_exit
    (C := (clusterWithin G S v ω : Set V)) hz h ((mem_clusterWithin hv).2 .rfl)
  have haconn := (mem_clusterWithin hv).1 ha
  have haS : a ∈ S := by
    classical exact Finset.filter_subset _ _ ha
  obtain ⟨hadj, hω⟩ := openGraph_adj.1 hab
  have hbS : b ∉ S := fun hbS => by
    refine hb ((mem_clusterWithin hv).2 (haconn.trans (Adj.reachable ?_)))
    exact openGraph_adj.2 ⟨hadj, hη hω, mk_mem_bondsWithin.2 ⟨haS, hbS⟩⟩
  exact ⟨(a, b), mem_edgeBoundary.2 ⟨haS, hbS, hadj⟩, ha, haconn, hω, hr⟩

omit [DecidableEq V] in
theorem clusterWithin_subset (G : SimpleGraph V) (S : Finset V) (v : V) (ω : Set (Sym2 V)) :
    ∀ x ∈ clusterWithin G S v ω, x ∈ S := fun _ h => by
  classical exact Finset.filter_subset _ _ h

end Boundary

end PhysicsMath.StatisticalMechanics.Percolation
