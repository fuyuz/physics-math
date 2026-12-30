module

public import PhysicsMath.StatisticalMechanics.Percolation.Sharpness.Decay

/-!
# The differential inequality of Duminil-Copin and Tassion

Let `A_n` be the event that the cluster of `o` reaches the distance `n`. If it does not, let `S`
be the set of sites of the ball that are not connected to the sphere inside the ball. Every open
way from `o` to the boundary of `S` ends at a pivotal bond, and `S` can be found without looking
at the bonds inside it. With Russo's formula this gives
`d/dp P_p(A_n) ≥ (1/(p (1 - p))) inf_S φ_p(S) (1 - P_p(A_n))`.

## Physical assumptions
- Bond percolation (`Percolation/Basic.lean`) on a locally finite connected graph.

## Main definitions
- `graphBall`: the sites within distance `n` of `o`

## Main results
- `le_deriv_real_farEvent`: the differential inequality

## References
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for
  Bernoulli percolation and the Ising model*, Commun. Math. Phys. **343**, 725 (2016)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph Set unitInterval PhysicsMath.Mathematics
open Finset (sum_le_sum)

namespace PhysicsMath.StatisticalMechanics.Percolation

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {p : I} {ω : Set (Sym2 V)}
  {o x y z : V} {n : ℕ}

theorem finite_setOf_dist_le (hG : G.Preconnected) (o : V) (n : ℕ) :
    {x | G.dist o x ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (finite_singleton o).subset fun x (hx : G.dist o x ≤ 0) => ?_
    exact ((hG o x).dist_eq_zero_iff.1 (Nat.le_zero.1 hx)).symm
  | succ n ih =>
    refine (ih.union (ih.biUnion fun y _ => (G.neighborSet y).toFinite)).subset
      fun x (hx : G.dist o x ≤ n + 1) => ?_
    rcases Nat.lt_or_ge (G.dist o x) (n + 1) with h | h
    · exact Or.inl (show G.dist o x ≤ n by omega)
    obtain ⟨w, hw⟩ := (hG x o).exists_walk_length_eq_dist
    rw [dist_comm] at hw
    cases w with
    | nil => simp at h
    | @cons _ y _ hadj w =>
      rw [Walk.length_cons] at hw
      refine Or.inr (mem_biUnion (x := y) ?_ hadj.symm)
      have := dist_le w.reverse
      rw [Walk.length_reverse] at this
      exact show G.dist o y ≤ n by omega

/-- The sites within distance `n` of `o`. -/
noncomputable def graphBall (hG : G.Preconnected) (o : V) (n : ℕ) : Finset V :=
  (finite_setOf_dist_le hG o n).toFinset

@[simp]
theorem mem_graphBall (hG : G.Preconnected) : x ∈ graphBall hG o n ↔ G.dist o x ≤ n :=
  (finite_setOf_dist_le hG o n).mem_toFinset

omit [G.LocallyFinite] in
private theorem dist_le_succ_of_adj (hG : G.Preconnected) (o : V) (h : G.Adj x y) :
    G.dist o y ≤ G.dist o x + 1 := by
  have := Reachable.dist_triangle_left (hG o x) y
  rwa [dist_eq_one_iff_adj.2 h] at this

/-- `x` is connected to the sphere of radius `n` inside the ball. -/
private def Reaches (hG : G.Preconnected) (o : V) (n : ℕ) (ω : Set (Sym2 V)) (x : V) : Prop :=
  ∃ z, G.dist o z = n ∧ ω ∈ connWithin G (graphBall hG o n) x z

private theorem reaches_self (hG : G.Preconnected) (h : G.dist o x = n) :
    Reaches hG o n ω x := ⟨x, h, .rfl⟩

/-- A step of an open path inside the ball. -/
private theorem reaches_of_adj (hG : G.Preconnected) (h : (openGraph G ω).Adj x y)
    (hx : G.dist o x ≤ n) (hy : G.dist o y ≤ n) (hr : Reaches hG o n ω y) :
    Reaches hG o n ω x := by
  obtain ⟨z, hz, hc⟩ := hr
  refine ⟨z, hz, (Adj.reachable ?_).trans hc⟩
  obtain ⟨hadj, hω⟩ := openGraph_adj.1 h
  exact openGraph_adj.2 ⟨hadj, hω, mk_mem_bondsWithin.2 (by simp [hx, hy])⟩

/-- **First passage**: a connection to distance `n` or more passes through the sphere. -/
private theorem reaches_of_reachable (hG : G.Preconnected) (hx : G.dist o x ≤ n)
    (hz : n ≤ G.dist o z) (h : (openGraph G ω).Reachable x z) : Reaches hG o n ω x := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact reaches_self hG (le_antisymm hx hz)
  | @cons a c b hac _ ih =>
    rcases hx.eq_or_lt with h | h
    · exact reaches_self hG h
    have hc : G.dist o c ≤ n :=
      (dist_le_succ_of_adj hG o (openGraph_adj.1 hac).1).trans (Nat.succ_le_of_lt h)
    exact reaches_of_adj hG hac hx hc (ih hc hz)

private theorem mem_farEvent_iff_reaches (hG : G.Preconnected) :
    ω ∈ farEvent G o n ↔ Reaches hG o n ω o := by
  constructor
  · intro h
    obtain ⟨z, hz, hr⟩ := mem_iUnion₂.1 h
    exact reaches_of_reachable hG (by simp) hz hr
  · rintro ⟨z, hz, hr⟩
    exact mem_iUnion₂.2 ⟨z, hz.symm.le,
      isUpperSet_connEvent G o z inter_subset_left hr⟩

open scoped Classical in
/-- The sites of the ball that are not connected to the sphere. -/
private noncomputable def unreached (hG : G.Preconnected) (o : V) (n : ℕ) (ω : Set (Sym2 V)) :
    Finset V :=
  (graphBall hG o n).filter fun x => ¬Reaches hG o n ω x

private theorem mem_unreached (hG : G.Preconnected) :
    x ∈ unreached hG o n ω ↔ G.dist o x ≤ n ∧ ¬Reaches hG o n ω x := by
  classical
  rw [unreached, Finset.mem_filter, mem_graphBall]

/-- The set of unreached sites is found without looking at the bonds inside it. -/
private theorem determinedBy_unreached (hG : G.Preconnected) (T : Finset V) :
    DeterminedBy (bondsWithin (T : Set V))ᶜ {ω | unreached hG o n ω = T} := by
  have key : ∀ s t : Set (Sym2 V),
      s ∩ (bondsWithin (T : Set V))ᶜ = t ∩ (bondsWithin (T : Set V))ᶜ →
      unreached hG o n s = T → unreached hG o n t = T := by
    intro s t h hT
    have hmem : ∀ u, u ∈ T ↔ G.dist o u ≤ n ∧ ¬Reaches hG o n s u := fun u => by
      rw [← hT, mem_unreached]
    have hbond : ∀ a c : V, c ∉ T ∨ a ∉ T → (s(a, c) ∈ s ↔ s(a, c) ∈ t) := fun a c h' => by
      have he : s(a, c) ∈ (bondsWithin (T : Set V))ᶜ := fun hm => by
        rw [mk_mem_bondsWithin] at hm
        exact h'.elim (fun h => h hm.2) fun h => h hm.1
      simpa [he] using Set.ext_iff.1 h s(a, c)
    -- Open paths to the sphere in `s` and in `t` avoid `T`.
    have h1 : ∀ u, u ∉ T → Reaches hG o n s u → Reaches hG o n t u := by
      rintro u hu ⟨z, hz, ⟨w⟩⟩
      induction w with
      | nil => exact reaches_self hG hz
      | @cons a c b hac w ih =>
        obtain ⟨hadj, hω, hin⟩ := openGraph_adj.1 hac
        rw [mk_mem_bondsWithin, Finset.mem_coe, Finset.mem_coe, mem_graphBall,
          mem_graphBall] at hin
        have hc : c ∉ T := fun hc => ((hmem c).1 hc).2 ⟨b, hz, ⟨w⟩⟩
        exact reaches_of_adj hG (openGraph_adj.2 ⟨hadj, (hbond a c (Or.inl hc)).1 hω⟩)
          hin.1 hin.2 (ih hc hz)
    have h2 : ∀ u, Reaches hG o n t u → Reaches hG o n s u := by
      rintro u ⟨z, hz, ⟨w⟩⟩
      induction w with
      | nil => exact reaches_self hG hz
      | @cons a c b hac w ih =>
        obtain ⟨hadj, hω, hin⟩ := openGraph_adj.1 hac
        rw [mk_mem_bondsWithin, Finset.mem_coe, Finset.mem_coe, mem_graphBall,
          mem_graphBall] at hin
        have hc := ih hz
        have hcT : c ∉ T := fun h => ((hmem c).1 h).2 hc
        exact reaches_of_adj hG (openGraph_adj.2 ⟨hadj, (hbond a c (Or.inl hcT)).2 hω⟩)
          hin.1 hin.2 hc
    ext u
    rw [mem_unreached]
    refine ⟨fun ⟨hu, hnr⟩ => ?_, fun hu => ?_⟩
    · by_contra huT
      refine hnr (h1 u huT ?_)
      by_contra hr
      exact huT ((hmem u).2 ⟨hu, hr⟩)
    · exact ⟨((hmem u).1 hu).1, fun hr => ((hmem u).1 hu).2 (h2 u hr)⟩
  exact fun s t h => ⟨key s t h, key t s h.symm⟩

private theorem measurableSet_unreached [Countable V] (hG : G.Preconnected) (T : Finset V) :
    MeasurableSet {ω | unreached hG o n ω = T} := by
  have hR : ∀ x, MeasurableSet {ω | Reaches hG o n ω x} := fun x => by
    have : {ω | Reaches hG o n ω x}
        = ⋃ z ∈ {z : V | G.dist o z = n}, connWithin G (graphBall hG o n) x z := by
      ext ω
      simp only [Reaches, mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [this]
    exact MeasurableSet.biUnion (to_countable _) fun z _ => measurableSet_connWithin ..
  have : {ω | unreached hG o n ω = T}
      = ⋂ x, {ω | (G.dist o x ≤ n ∧ ¬Reaches hG o n ω x) ↔ x ∈ T} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff, mem_unreached]
  rw [this]
  refine MeasurableSet.iInter fun x => ?_
  have hm : MeasurableSet {ω | G.dist o x ≤ n ∧ ¬Reaches hG o n ω x} :=
    (MeasurableSet.const _).inter (hR x).compl
  by_cases hx : x ∈ T
  · simpa only [hx, iff_true] using hm
  · simp only [hx, iff_false]
    exact hm.compl

variable [DecidableEq V]

/-- An open way to the boundary of the unreached set ends at a pivotal bond. -/
private theorem unreached_inter_subset_pivotal (hG : G.Preconnected) {T : Finset V} {b : V × V}
    (hb : b ∈ edgeBoundary G T) (hT : ∀ u ∈ T, G.dist o u ≤ n) (ho : o ∈ T) :
    {ω | unreached hG o n ω = T} ∩ connWithin G T o b.1
      ⊆ pivotalEvent s(b.1, b.2) (farEvent G o n) ∩ (farEvent G o n)ᶜ
        ∧ G.dist o b.1 ≤ n ∧ G.dist o b.2 ≤ n ∨
      {ω | unreached hG o n ω = T} ∩ connWithin G T o b.1 = ∅ := by
  rcases ({ω | unreached hG o n ω = T} ∩ connWithin G T o b.1).eq_empty_or_nonempty with h | h
  · exact Or.inr h
  refine Or.inl ?_
  obtain ⟨hb1, hb2, hadj⟩ := mem_edgeBoundary.1 hb
  obtain ⟨ω₀, h₀, -⟩ := h
  have hx : ¬G.dist o b.1 = n := fun h => by
    have h' : unreached hG o n ω₀ = T := h₀
    rw [← h', mem_unreached] at hb1
    exact hb1.2 (reaches_self hG h)
  have h1 := hT _ hb1
  have h2 : G.dist o b.2 ≤ n := (dist_le_succ_of_adj hG o hadj).trans (by omega)
  refine ⟨fun ω ⟨(hU : _ = T), hconn⟩ => ?_, h1, h2⟩
  have hfar : ω ∉ farEvent G o n := fun h => by
    rw [mem_farEvent_iff_reaches hG] at h
    rw [← hU, mem_unreached] at ho
    exact ho.2 h
  refine ⟨⟨?_, fun h => hfar (isUpperSet_farEvent G o n sdiff_subset h)⟩, hfar⟩
  have hr2 : Reaches hG o n ω b.2 := by
    by_contra h
    exact hb2 (hU ▸ (mem_unreached hG).2 ⟨h2, h⟩)
  obtain ⟨z, hz, hc⟩ := hr2
  refine mem_iUnion₂.2 ⟨z, hz.symm.le, ?_⟩
  have hox : (openGraph G (insert s(b.1, b.2) ω)).Reachable o b.1 :=
    isUpperSet_connEvent G o b.1 (inter_subset_left.trans (subset_insert _ _)) hconn
  have hyz : (openGraph G (insert s(b.1, b.2) ω)).Reachable b.2 z :=
    isUpperSet_connEvent G b.2 z (inter_subset_left.trans (subset_insert _ _)) hc
  exact hox.trans ((Adj.reachable (openGraph_adj.2 ⟨hadj, mem_insert _ _⟩)).trans hyz)

omit [G.LocallyFinite] [DecidableEq V] in
private theorem openGraph_inter_congr {s t F : Set (Sym2 V)} {T : Set V}
    (hF : ∀ e ∈ G.edgeSet, e ∈ bondsWithin T → e ∈ F) (h : s ∩ F = t ∩ F) :
    openGraph G (s ∩ bondsWithin T) = openGraph G (t ∩ bondsWithin T) := by
  ext a b
  simp only [openGraph_adj, mem_inter_iff]
  refine and_congr_right fun hadj => and_congr_left fun hT => ?_
  have := Set.ext_iff.1 h s(a, b)
  simpa [hF _ hadj hT] using this

open scoped Classical in
/-- The bonds of the graph inside the ball. -/
private noncomputable def ballBonds (hG : G.Preconnected) (o : V) (n : ℕ) : Finset (Sym2 V) :=
  (graphBall hG o n).sym2.filter (· ∈ G.edgeSet)

omit [DecidableEq V] in
private theorem mem_ballBonds (hG : G.Preconnected) {e : Sym2 V} :
    e ∈ ballBonds hG o n ↔ e ∈ G.edgeSet ∧ e ∈ bondsWithin (graphBall hG o n : Set V) := by
  classical
  rw [ballBonds, Finset.mem_filter, Finset.mem_sym2_iff, and_comm]
  rfl

omit [DecidableEq V] in
private theorem determinedBy_farEvent (hG : G.Preconnected) :
    DeterminedBy (ballBonds hG o n : Set (Sym2 V)) (farEvent G o n) := fun s t h => by
  have hF : ∀ e ∈ G.edgeSet, e ∈ bondsWithin (graphBall hG o n : Set V) →
      e ∈ (ballBonds hG o n : Set (Sym2 V)) := fun e he hw => (mem_ballBonds hG).2 ⟨he, hw⟩
  simp only [mem_farEvent_iff_reaches hG, Reaches, mem_connWithin, openGraph_inter_congr hF h]

/-- The sum of the probabilities to be pivotal, outside the event, is at least
`E[φ_p(S) / p ; o ∈ S]`. -/
private theorem le_sum_real_pivotal [Countable V] (hG : G.Preconnected) {m : ℝ}
    (hm : ∀ S : Finset V, o ∈ S → m ≤ phi G p o S) :
    m * (1 - (bondMeasure G p).real (farEvent G o n))
      ≤ p * ∑ e ∈ ballBonds hG o n,
        (bondMeasure G p).real (pivotalEvent e (farEvent G o n) ∩ (farEvent G o n)ᶜ) := by
  set μ := bondMeasure G p with hμ
  set B := graphBall hG o n with hB
  set U : Finset V → Set (Set (Sym2 V)) := fun T => {ω | unreached hG o n ω = T} with hU
  set P : Sym2 V → Set (Set (Sym2 V)) :=
    fun e => pivotalEvent e (farEvent G o n) ∩ (farEvent G o n)ᶜ with hP
  set 𝒯 := B.powerset.filter (o ∈ ·) with h𝒯
  have hUm : ∀ T, MeasurableSet (U T) := fun T => measurableSet_unreached hG T
  have hPm : ∀ e, MeasurableSet (P e) := fun e =>
    (measurableSet_pivotalEvent (measurableSet_farEvent ..) e).inter
      (measurableSet_farEvent ..).compl
  have hUdisj : (𝒯 : Set (Finset V)).PairwiseDisjoint U := fun S _ T _ hST =>
    Set.disjoint_left.2 fun ω h1 h2 =>
      hST ((show unreached hG o n ω = S from h1).symm.trans h2)
  -- `o` is unreached exactly if the event fails.
  have htot : ∑ T ∈ 𝒯, μ.real (U T) = 1 - μ.real (farEvent G o n) := by
    rw [← probReal_compl_eq_one_sub (measurableSet_farEvent ..),
      ← measureReal_biUnion_finset hUdisj fun T _ => hUm T]
    congr 1
    ext ω
    simp only [mem_iUnion, exists_prop, h𝒯, Finset.mem_filter, Finset.mem_powerset, mem_compl_iff,
      mem_farEvent_iff_reaches hG]
    constructor
    · rintro ⟨T, ⟨-, ho⟩, (h : _ = T)⟩
      rw [← h, mem_unreached] at ho
      exact ho.2
    · intro h
      refine ⟨_, ⟨fun u hu => ?_, (mem_unreached hG).2 ⟨by simp, h⟩⟩, rfl⟩
      rw [hB, mem_graphBall]
      exact ((mem_unreached hG).1 hu).1
  have hT : ∀ T ∈ 𝒯, m * μ.real (U T)
      ≤ p * ∑ e ∈ ballBonds hG o n, μ.real (U T ∩ P e) := by
    intro T hT
    rw [h𝒯, Finset.mem_filter, Finset.mem_powerset] at hT
    have hTn : ∀ u ∈ T, G.dist o u ≤ n := fun u hu => (mem_graphBall hG).1 (hT.1 hu)
    have hind : ∀ x, μ.real (U T ∩ connWithin G T o x)
        = μ.real (U T) * μ.real (connWithin G T o x) := fun x =>
      setBernoulli_real_inter_of_disjoint (hUm T) (measurableSet_connWithin ..)
        (determinedBy_unreached hG T) (determinedBy_connWithin ..) disjoint_compl_left
    have hle : ∑ b ∈ edgeBoundary G T, μ.real (U T ∩ connWithin G T o b.1)
        ≤ ∑ e ∈ ballBonds hG o n, μ.real (U T ∩ P e) := by
      classical
      set E := (edgeBoundary G T).filter fun b => (U T ∩ connWithin G T o b.1).Nonempty with hE
      have h1 : ∑ b ∈ edgeBoundary G T, μ.real (U T ∩ connWithin G T o b.1)
          = ∑ b ∈ E, μ.real (U T ∩ connWithin G T o b.1) := by
        refine (Finset.sum_filter_of_ne fun b _ h => ?_).symm
        refine ne_empty_iff_nonempty.1 fun he => h ?_
        rw [he, measureReal_empty]
      have hprop : ∀ b ∈ E, U T ∩ connWithin G T o b.1 ⊆ U T ∩ P s(b.1, b.2)
          ∧ s(b.1, b.2) ∈ ballBonds hG o n := fun b hb => by
        rw [hE, Finset.mem_filter] at hb
        rcases unreached_inter_subset_pivotal hG hb.1 hTn hT.2 with ⟨hs, hx, hy⟩ | he
        · refine ⟨subset_inter inter_subset_left hs, (mem_ballBonds hG).2
            ⟨(mem_edgeBoundary.1 hb.1).2.2, mk_mem_bondsWithin.2 ?_⟩⟩
          simp [hx, hy]
        · exact absurd he hb.2.ne_empty
      have hinj : Set.InjOn (fun b : V × V => s(b.1, b.2)) E := by
        intro b hb c hc h
        have hb' := mem_edgeBoundary.1 (Finset.mem_filter.1 hb).1
        have hc' := mem_edgeBoundary.1 (Finset.mem_filter.1 hc).1
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact Prod.ext h1 h2
        · exact absurd (h1 ▸ hb'.1) hc'.2.1
      rw [h1]
      refine (sum_le_sum fun b hb => measureReal_mono (hprop b hb).1).trans ?_
      rw [← Finset.sum_image (f := fun e => μ.real (U T ∩ P e)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => measureReal_nonneg
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
      exact (hprop b hb).2
    calc m * μ.real (U T) ≤ phi G p o T * μ.real (U T) :=
          mul_le_mul_of_nonneg_right (hm T hT.2) measureReal_nonneg
      _ = p * ∑ b ∈ edgeBoundary G T, μ.real (U T ∩ connWithin G T o b.1) := by
          simp only [hind, ← Finset.mul_sum, phi, ← hμ]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle p.2.1
  rw [← htot, Finset.mul_sum]
  refine (sum_le_sum hT).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) p.2.1
  rw [← measureReal_biUnion_finset (fun S hS T hT h => (hUdisj hS hT h).mono inter_subset_left
    inter_subset_left) fun T _ => (hUm T).inter (hPm e)]
  exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right)

/-- **The differential inequality**: if `φ_p(S) ≥ m` for all finite `S` that contain `o`, then
`d/dp P_p(A_n) ≥ m (1 - P_p(A_n)) / (p (1 - p))`. -/
theorem le_deriv_real_farEvent [Countable V] (hG : G.Preconnected) (o : V) (n : ℕ)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {m : ℝ}
    (hm : ∀ S : Finset V, o ∈ S → m ≤ phi G p o S) :
    ∃ D, HasDerivWithinAt
        (fun x => (bondMeasure G (projIcc 0 1 zero_le_one x)).real (farEvent G o n)) D
        (Icc 0 1) p ∧
      m * (1 - (bondMeasure G p).real (farEvent G o n)) / (p * (1 - p)) ≤ D := by
  have hF : (ballBonds hG o n : Set (Sym2 V)) ⊆ G.edgeSet := fun e he =>
    ((mem_ballBonds hG).1 he).1
  refine ⟨_, russo hF (measurableSet_farEvent ..) (isUpperSet_farEvent ..)
    (determinedBy_farEvent hG) p, ?_⟩
  rw [div_le_iff₀ (mul_pos hp0 (sub_pos.2 hp1))]
  refine (le_sum_real_pivotal hG hm).trans_eq ?_
  rw [Finset.sum_congr rfl fun e he => bondMeasure_real_pivotalEvent_inter_compl (p := p)
    (measurableSet_farEvent G o n) (determinedBy_farEvent hG) (hF he), ← Finset.mul_sum]
  ring

end PhysicsMath.StatisticalMechanics.Percolation
