module

public import PhysicsMath.StatisticalMechanics.Percolation.Sharpness.Boundary
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The finite-size criterion for exponential decay

If `φ_p(S) < 1` for some finite set `S` on a transitive graph, every step of the size of `S` costs
a factor `φ_p(S)` (`Sharpness/Boundary.lean`): the probability to reach the distance `n` decays
exponentially and the mean cluster size is finite.

## Physical assumptions
- Bond percolation (`Percolation/Basic.lean`) on a locally finite, connected, vertex-transitive
  graph, such as `ℤ^d`.

## Main definitions
- `IsTransitive`: some automorphism maps any site to any other
- `farEvent`: the cluster reaches the distance `n`

## Main results
- `real_farEvent_le_exp`: exponential decay if `φ_p(S) < 1`
- `meanClusterSize_le_of_phi_lt_one`: `χ(p) ≤ |S| / (1 - φ_p(S))`

## References
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for
  Bernoulli percolation and the Ising model*, Commun. Math. Phys. **343**, 725 (2016)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph Set unitInterval PhysicsMath.Mathematics
open Finset (sum_le_sum)
open scoped ENNReal

namespace PhysicsMath.StatisticalMechanics.Percolation

variable {V : Type*} {G : SimpleGraph V} {p : I} {ω ω' : Set (Sym2 V)} {T : Set V} {v x y z : V}

/-! ### Transitive graphs -/

section Automorphisms

variable [DecidableEq V] [G.LocallyFinite]

/-- Some automorphism of the graph maps any given site to any other. -/
def IsTransitive (G : SimpleGraph V) : Prop := ∀ x y : V, ∃ g : G ≃g G, g x = y

omit [DecidableEq V] [G.LocallyFinite] in
/-- **Automorphisms preserve probabilities.** -/
theorem bondMeasure_real_preimage (g : G ≃g G) {A : Set (Set (Sym2 V))} (hA : MeasurableSet A)
    (p : I) : (bondMeasure G p).real ((fun ω => Sym2.map g ⁻¹' ω) ⁻¹' A)
      = (bondMeasure G p).real A := by
  have h : G.comap g = G := by
    ext a b
    exact g.map_adj_iff
  have := bondMeasure_map_preimage (f := g) g.injective G p
  rw [h] at this
  rw [measureReal_def, measureReal_def, ← Measure.map_apply
    (measurable_preimage_sym2Map g) hA, this]

omit [DecidableEq V] [G.LocallyFinite] in
private theorem reachable_iso (g : G ≃g G) (T : Set V) (x y : V) (η : Set (Sym2 V))
    (h : (openGraph G ((Sym2.map g ⁻¹' η) ∩ bondsWithin T)).Reachable x y) :
    (openGraph G (η ∩ bondsWithin (g '' T))).Reachable (g x) (g y) := by
  have hs : (Sym2.map g ⁻¹' η) ∩ bondsWithin T
      ⊆ Sym2.map g ⁻¹' (η ∩ bondsWithin (g '' T)) := by
    rintro e ⟨he, heT⟩
    refine ⟨he, fun a ha => ?_⟩
    obtain ⟨c, hc, rfl⟩ := Sym2.mem_map.1 ha
    exact mem_image_of_mem g (heT c hc)
  exact reachable_map (G := G) (H := G) (f := g) g.injective (fun a b h => g.map_adj_iff.2 h)
    (Reachable.mono (openGraph_mono hs) h)

omit [DecidableEq V] [G.LocallyFinite] in
/-- Connections inside `T` are moved by an automorphism to connections inside its image. -/
theorem connWithin_image [Countable V] (g : G ≃g G) (T : Set V) (x y : V) (p : I) :
    (bondMeasure G p).real (connWithin G (g '' T) (g x) (g y))
      = (bondMeasure G p).real (connWithin G T x y) := by
  have h : (fun ω => Sym2.map g ⁻¹' ω) ⁻¹' connWithin G T x y
      = connWithin G (g '' T) (g x) (g y) := by
    ext η
    refine ⟨reachable_iso g T x y η, fun hη => ?_⟩
    have hid : Sym2.map g.symm ⁻¹' (Sym2.map g ⁻¹' η) = η := by
      ext e
      simp only [mem_preimage, Sym2.map_map]
      rw [show (g ∘ g.symm) = id from funext g.apply_symm_apply, Sym2.map_id, id]
    have := reachable_iso g.symm (g '' T) (g x) (g y) (Sym2.map g ⁻¹' η) (by rwa [hid])
    rwa [show g.symm '' (g '' T) = T by
      rw [image_image]; simp, g.symm_apply_apply, g.symm_apply_apply] at this
  rw [← h, bondMeasure_real_preimage g (measurableSet_connWithin ..)]

/-- `φ_p` does not change if the set and the site are moved by an automorphism. -/
theorem phi_image [Countable V] (g : G ≃g G) (p : I) (v : V) (S : Finset V) :
    phi G p (g v) (S.image g) = phi G p v S := by
  have hb : edgeBoundary G (S.image g)
      = (edgeBoundary G S).image (Prod.map g g) := by
    ext ⟨a, b⟩
    obtain ⟨a, rfl⟩ := g.surjective a
    obtain ⟨b, rfl⟩ := g.surjective b
    have hinj : Function.Injective (Prod.map g g : V × V → V × V) :=
      g.injective.prodMap g.injective
    rw [show (g a, g b) = Prod.map g g (a, b) from rfl, hinj.mem_finset_image,
      mem_edgeBoundary, mem_edgeBoundary]
    simp only [Prod.map_fst, Prod.map_snd, g.injective.mem_finset_image, g.map_adj_iff]
  unfold phi
  rw [hb, Finset.sum_image (g.injective.prodMap g.injective).injOn]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Prod.map_fst, Finset.coe_image, connWithin_image]

end Automorphisms

/-! ### The distance that the cluster reaches -/

/-- The event that the cluster of `v` reaches a site at distance at least `n`. -/
def farEvent (G : SimpleGraph V) (v : V) (n : ℕ) : Set (Set (Sym2 V)) :=
  ⋃ z ∈ {z : V | n ≤ G.dist v z}, connEvent G v z

theorem measurableSet_farEvent [Countable V] (G : SimpleGraph V) (v : V) (n : ℕ) :
    MeasurableSet (farEvent G v n) :=
  MeasurableSet.biUnion (to_countable _) fun _ _ => measurableSet_connEvent ..

theorem isUpperSet_farEvent (G : SimpleGraph V) (v : V) (n : ℕ) : IsUpperSet (farEvent G v n) :=
  isUpperSet_iUnion₂ fun _ _ => isUpperSet_connEvent ..

/-- The distances are preserved by automorphisms. -/
theorem dist_iso (hG : G.Preconnected) (g : G ≃g G) (x y : V) :
    G.dist (g x) (g y) = G.dist x y := by
  have h : ∀ (g : G ≃g G) (x y : V), G.dist (g x) (g y) ≤ G.dist x y := fun g x y => by
    obtain ⟨w, hw⟩ := (hG x y).exists_walk_length_eq_dist
    rw [← hw, ← Walk.length_map g.toHom w]
    exact dist_le _
  refine le_antisymm (h g x y) ?_
  have := h g.symm (g x) (g y)
  rwa [g.symm_apply_apply, g.symm_apply_apply] at this

theorem real_farEvent_eq [Countable V] (hG : G.Preconnected) (ht : IsTransitive G) (x y : V)
    (n : ℕ) (p : I) :
    (bondMeasure G p).real (farEvent G x n) = (bondMeasure G p).real (farEvent G y n) := by
  have h : ∀ x y : V, (bondMeasure G p).real (farEvent G x n)
      ≤ (bondMeasure G p).real (farEvent G y n) := fun x y => by
    obtain ⟨g, rfl⟩ := ht x y
    rw [← bondMeasure_real_preimage g (measurableSet_farEvent G x n)]
    refine measureReal_mono fun η hη => ?_
    obtain ⟨z, hz, hr⟩ := mem_iUnion₂.1 hη
    refine mem_iUnion₂.2 ⟨g z, by rwa [mem_ofPred_eq, dist_iso hG], ?_⟩
    exact reachable_map (f := g) g.injective (fun a b h => g.map_adj_iff.2 h) hr
  exact le_antisymm (h x y) (h y x)

section Decay

variable [Countable V] [DecidableEq V] [G.LocallyFinite] {S : Finset V} {o : V} {L : ℕ}

omit [Countable V] in
/-- Sites next to a set within distance `< L` of `v` are within distance `L`. -/
private theorem dist_le_of_mem_boundary (hG : G.Preconnected) (hS : ∀ x ∈ S, G.dist v x < L)
    {b : V × V} (hb : b ∈ edgeBoundary G S) : G.dist v b.2 ≤ L := by
  obtain ⟨hb1, -, hadj⟩ := mem_edgeBoundary.1 hb
  have := hS _ hb1
  have h2 := Reachable.dist_triangle_left (hG v b.1) b.2
  rw [dist_eq_one_iff_adj.2 hadj] at h2
  omega

/-- **Every step of the size of `S` costs a factor `φ_p(S)`.** -/
theorem real_farEvent_add_le (hG : G.Preconnected) (ht : IsTransitive G) (ho : o ∈ S)
    (hS : ∀ x ∈ S, G.dist o x < L) (n : ℕ) :
    (bondMeasure G p).real (farEvent G o (n + L))
      ≤ phi G p o S * (bondMeasure G p).real (farEvent G o n) := by
  set a : ℝ := (bondMeasure G p).real (farEvent G o n) with ha
  -- `B b C`: from `b` the distance `n` is reached without touching `C`.
  set B : V → Finset V → Set (Set (Sym2 V)) := fun b C =>
    (fun ω => ω ∩ bondsWithin (C : Set V)ᶜ) ⁻¹' farEvent G b n with hB
  have hm : ∀ C : Finset V, Measurable fun ω : Set (Sym2 V) => ω ∩ bondsWithin (C : Set V)ᶜ :=
    fun C => measurable_set_iff.2 fun e => (measurable_set_mem e).and measurable_const
  refine (real_le_phi_mul (B := B) (M := fun _ => a) ho
    (fun b C => hm C (measurableSet_farEvent ..))
    (fun b C s t h => by simp only [hB, mem_preimage, h])
    (fun b _ C => ?_) fun ω hsub hω => ?_).trans_eq ?_
  · rw [ha, real_farEvent_eq hG ht o b.2]
    exact measureReal_mono fun ω hω => isUpperSet_farEvent G b.2 n inter_subset_left hω
  · obtain ⟨z, hz, hr⟩ := mem_iUnion₂.1 hω
    have hzC : z ∉ clusterWithin G S o ω := fun h => by
      have := hS z (clusterWithin_subset G S o ω z h)
      rw [mem_ofPred_eq] at hz
      omega
    obtain ⟨b, hb, hbC, hconn, he, hrest⟩ := exists_exit_of_reachable ho hzC hr
    refine ⟨_, clusterWithin_subset G S o ω, b, hb, hbC, hconn, rfl, he,
      mem_iUnion₂.2 ⟨z, ?_, hrest⟩⟩
    have h1 := dist_le_of_mem_boundary hG hS hb
    have h2 := Reachable.dist_triangle_left (hG o b.2) z
    rw [mem_ofPred_eq] at hz ⊢
    omega
  · rw [phi, mul_assoc, Finset.sum_mul]

/-- **Exponential decay**: if `φ_p(S) < 1` for some finite set `S` that contains `o`, the
probability that the cluster of `o` reaches the distance `n` decays exponentially. -/
theorem real_farEvent_le_exp (hG : G.Preconnected) (ht : IsTransitive G) (ho : o ∈ S)
    (hφ : phi G p o S < 1) :
    ∃ c > 0, ∃ C, ∀ n, (bondMeasure G p).real (farEvent G o n) ≤ C * Real.exp (-c * n) := by
  set L : ℕ := S.sup (G.dist o) + 1 with hL
  have hL0 : 0 < L := by omega
  have hS : ∀ x ∈ S, G.dist o x < L := fun x hx => Nat.lt_succ_of_le (Finset.le_sup hx)
  set q : ℝ := max (phi G p o S) (1 / 2) with hq
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq1 : q < 1 := max_lt hφ (by norm_num)
  set a : ℕ → ℝ := fun n => (bondMeasure G p).real (farEvent G o n) with ha
  have hmul : ∀ k, a (k * L) ≤ q ^ k := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact measureReal_le_one
    | succ k ih =>
      rw [Nat.succ_mul, pow_succ']
      exact (real_farEvent_add_le hG ht ho hS _).trans
        (mul_le_mul (le_max_left _ _) ih measureReal_nonneg hq0.le)
  have hanti : Antitone a := fun m n h => measureReal_mono
    (biUnion_subset_biUnion_left fun z (hz : n ≤ G.dist o z) => h.trans hz)
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  refine ⟨-Real.log q / L, div_pos (neg_pos.2 hlog) hLr, q⁻¹, fun n => ?_⟩
  have h1 : a n ≤ q ^ (n / L) := (hanti (Nat.div_mul_le_self n L)).trans (hmul _)
  have h2 : (n : ℝ) / L ≤ (n / L : ℕ) + 1 := by
    rw [div_le_iff₀ hLr]
    have := Nat.lt_mul_div_succ n hL0
    exact_mod_cast (this.le.trans_eq (mul_comm _ _))
  refine h1.trans ?_
  rw [← Real.exp_log hq0, ← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp,
    Real.log_exp]
  have h3 := mul_le_mul_of_nonpos_left h2 hlog.le
  have h4 : -(-Real.log q / L) * n = Real.log q * (n / L) := by ring
  rw [h4]
  linarith

/-- The mean number of sites of `Λ` that are connected to `v` inside `Λ`. -/
private noncomputable def chiWithin (G : SimpleGraph V) (p : I) (Λ : Finset V) (v : V) : ℝ :=
  ∑ z ∈ Λ, (bondMeasure G p).real (connWithin G Λ v z)

private theorem chiWithin_le (ho : o ∈ S) (ht : IsTransitive G) (hφ : phi G p o S < 1)
    (Λ : Finset V) (v : V) : chiWithin G p Λ v ≤ S.card / (1 - phi G p o S) := by
  have : Nonempty V := ⟨o⟩
  set M : ℝ := ⨆ v, chiWithin G p Λ v with hM
  have hbdd : BddAbove (range (chiWithin G p Λ)) := ⟨Λ.card, by
    rintro _ ⟨v, rfl⟩
    exact (Finset.sum_le_card_nsmul _ _ 1 fun z _ => measureReal_le_one).trans_eq (by simp)⟩
  have hstep : ∀ v, chiWithin G p Λ v ≤ S.card + phi G p o S * M := fun v => by
    obtain ⟨g, rfl⟩ := ht o v
    set S' := S.image g with hS'
    have hv : g o ∈ S' := Finset.mem_image_of_mem g ho
    have hz : ∀ z ∈ Λ, z ∉ S' → (bondMeasure G p).real (connWithin G Λ (g o) z)
        ≤ p * ∑ b ∈ edgeBoundary G S', (bondMeasure G p).real (connWithin G S' (g o) b.1)
          * (bondMeasure G p).real (connWithin G Λ b.2 z) := by
      intro z _ hzS
      refine real_le_phi_mul (B := fun b C => connWithin G ((Λ : Set V) \ C) b z)
        (M := fun b => (bondMeasure G p).real (connWithin G Λ b z)) hv
        (fun _ _ => measurableSet_connWithin ..)
        (fun _ C => (determinedBy_connWithin ..).mono fun e he a ha => (he a ha).2)
        (fun _ _ _ => measureReal_mono (connWithin_mono sdiff_subset)) fun ω hsub hω => ?_
      have hzC : z ∉ clusterWithin G S' (g o) (ω ∩ bondsWithin Λ) := fun h =>
        hzS (clusterWithin_subset _ _ _ _ z h)
      have hzC' : z ∉ clusterWithin G S' (g o) ω := fun h =>
        hzS (clusterWithin_subset _ _ _ _ z h)
      -- Explore the cluster of the whole configuration.
      have hsubΛ : ω ∩ bondsWithin (Λ : Set V) ⊆ G.edgeSet := inter_subset_left.trans hsub
      set C := clusterWithin G S' (g o) ω with hC
      have hr : (openGraph G (ω ∩ bondsWithin Λ)).Reachable (g o) z := hω
      obtain ⟨a, b, ha, hb, hab, hrest⟩ := exists_last_exit (C := (C : Set V)) hzC' hr
        ((mem_clusterWithin hv).2 .rfl)
      have haconn := (mem_clusterWithin hv).1 ha
      have haS : a ∈ S' := clusterWithin_subset _ _ _ _ a ha
      obtain ⟨hadj, hω', -⟩ := openGraph_adj.1 hab
      have hbS : b ∉ S' := fun hbS => by
        refine hb ((mem_clusterWithin hv).2 (haconn.trans (Adj.reachable ?_)))
        exact openGraph_adj.2 ⟨hadj, hω', mk_mem_bondsWithin.2 ⟨haS, hbS⟩⟩
      refine ⟨C, clusterWithin_subset _ _ _ _, (a, b), mem_edgeBoundary.2 ⟨haS, hbS, hadj⟩, ha,
        haconn, rfl, hω', Reachable.mono (openGraph_mono fun e he => ?_) hrest⟩
      exact ⟨he.1.1, fun c hc => ⟨he.1.2 c hc, he.2 c hc⟩⟩
    calc chiWithin G p Λ (g o)
        ≤ ∑ z ∈ Λ, ((if z ∈ S' then 1 else 0)
          + p * ∑ b ∈ edgeBoundary G S', (bondMeasure G p).real (connWithin G S' (g o) b.1)
            * (bondMeasure G p).real (connWithin G Λ b.2 z)) := by
          refine sum_le_sum fun z hzΛ => ?_
          have h0 : 0 ≤ p * ∑ b ∈ edgeBoundary G S',
              (bondMeasure G p).real (connWithin G S' (g o) b.1)
                * (bondMeasure G p).real (connWithin G Λ b.2 z) :=
            mul_nonneg p.2.1 (Finset.sum_nonneg fun _ _ =>
              mul_nonneg measureReal_nonneg measureReal_nonneg)
          split_ifs with hzS
          · exact measureReal_le_one.trans (le_add_of_nonneg_right h0)
          · rw [zero_add]
            exact hz z hzΛ hzS
      _ ≤ S.card + p * ∑ b ∈ edgeBoundary G S',
            (bondMeasure G p).real (connWithin G S' (g o) b.1) * chiWithin G p Λ b.2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          simp only [← Finset.mul_sum]
          refine add_le_add ?_ le_rfl
          rw [Finset.sum_boole]
          exact_mod_cast (Finset.card_le_card fun z hz => (Finset.mem_filter.1 hz).2).trans
            Finset.card_image_le
      _ ≤ S.card + phi G p (g o) S' * M := by
          rw [phi, mul_assoc, Finset.sum_mul]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) p.2.1)
          exact mul_le_mul_of_nonneg_left (le_ciSup hbdd b.2) measureReal_nonneg
      _ = S.card + phi G p o S * M := by rw [hS', phi_image]
  have hMle : M ≤ S.card + phi G p o S * M := ciSup_le hstep
  refine (le_ciSup hbdd v).trans ?_
  rw [← hM, le_div_iff₀ (sub_pos.2 hφ)]
  linear_combination hMle

omit [G.LocallyFinite] [DecidableEq V] [Countable V] in
/-- A connection lies inside some finite set of sites. -/
private theorem connEvent_eq_iUnion (v z : V) :
    connEvent G v z = ⋃ Λ : Finset V, connWithin G Λ v z := by
  classical
  refine Set.Subset.antisymm (fun ω h => ?_) (iUnion_subset fun Λ ω h => ?_)
  · obtain ⟨w, hw⟩ := reachable_openGraph_iff.1 h
    refine mem_iUnion.2 ⟨w.support.toFinset, mem_connWithin.2
      (reachable_openGraph_iff.2 ⟨w, fun e he => ⟨hw e he, fun a ha => ?_⟩⟩)⟩
    exact List.mem_toFinset.2 (w.mem_support_of_mem_edges he ha)
  · exact isUpperSet_connEvent G v z inter_subset_left h

/-- **Finite mean cluster size**: `χ(p) ≤ |S| / (1 - φ_p(S))` if `φ_p(S) < 1`. -/
theorem meanClusterSize_le_of_phi_lt_one (ht : IsTransitive G) (ho : o ∈ S)
    (hφ : phi G p o S < 1) (v : V) :
    meanClusterSize G p v ≤ ENNReal.ofReal (S.card / (1 - phi G p o S)) := by
  rw [meanClusterSize, tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have hmono : ∀ z, Monotone fun Λ : Finset V => connWithin G (Λ : Set V) v z :=
    fun z Λ Λ' h => connWithin_mono (Finset.coe_subset.2 h)
  have hlim : Filter.Tendsto
      (fun Λ : Finset V => ∑ z ∈ F, bondMeasure G p (connWithin G Λ v z)) Filter.atTop
      (nhds (∑ z ∈ F, bondMeasure G p (connEvent G v z))) := by
    refine tendsto_finsetSum _ fun z _ => ?_
    rw [connEvent_eq_iUnion]
    exact tendsto_measure_iUnion_atTop (hmono z)
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop F] with Λ hΛ
  calc ∑ z ∈ F, bondMeasure G p (connWithin G Λ v z)
      ≤ ∑ z ∈ Λ, bondMeasure G p (connWithin G Λ v z) := Finset.sum_le_sum_of_subset hΛ
    _ = ENNReal.ofReal (chiWithin G p Λ v) := by
        rw [chiWithin, ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
        exact Finset.sum_congr rfl fun z _ => (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (chiWithin_le ho ht hφ Λ v)

end Decay

end PhysicsMath.StatisticalMechanics.Percolation
