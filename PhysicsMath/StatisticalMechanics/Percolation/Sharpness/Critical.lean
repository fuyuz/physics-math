module

public import PhysicsMath.StatisticalMechanics.Percolation.Lattice
public import PhysicsMath.StatisticalMechanics.Percolation.Sharpness.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The percolation transition is sharp

On a transitive graph, and in particular on `ℤ^d`: below the critical probability the probability
to reach the distance `n` decays exponentially and the mean cluster size is finite. Above it
`θ(p) ≥ (p - p_c) / (p (1 - p_c))`. The mean cluster size therefore diverges exactly from `p_c`
on: the two natural definitions of the transition agree.

The proof is that of Duminil-Copin and Tassion. The point where no finite set `S` has
`φ_p(S) < 1` any more separates exponential decay (`Sharpness/Decay.lean`) from the lower bound
that follows from the differential inequality (`Sharpness/Derivative.lean`), so it is `p_c`.

## Physical assumptions
- Bond percolation (`Percolation/Basic.lean`) on a locally finite, connected, vertex-transitive
  graph, such as `ℤ^d`.

## Main results
- `exists_real_farEvent_le_exp`: exponential decay below `p_c`
- `meanClusterSize_lt_top`: finite mean cluster size below `p_c`
- `le_theta_of_criticalProbability_lt`: the mean-field lower bound above `p_c`
- `meanClusterSize_eq_top_iff`: the mean cluster size is infinite exactly for `p ≥ p_c`

## Not covered
The value of `θ(p_c)`, the uniqueness of the infinite cluster, and `p_c = 1/2` on the square
lattice.

## References
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for
  Bernoulli percolation and the Ising model*, Commun. Math. Phys. **343**, 725 (2016)
- H. Kesten, *The critical probability of bond percolation on the square lattice equals 1/2*,
  Commun. Math. Phys. **74**, 41 (1980)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph Set unitInterval PhysicsMath.Mathematics Filter
open Finset (sum_le_sum)
open scoped ENNReal Topology

namespace PhysicsMath.StatisticalMechanics.Percolation

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] [Countable V] [DecidableEq V]
  {p : I} {o : V}

/-- The parameters at which some finite set `S` containing `o` has `φ_p(S) < 1`. -/
private def subcritical (G : SimpleGraph V) [G.LocallyFinite] (o : V) : Set ℝ :=
  (↑) '' {p : I | ∃ S : Finset V, o ∈ S ∧ phi G p o S < 1}

omit [Countable V] in
private theorem zero_mem_subcritical : (0 : ℝ) ∈ subcritical G o :=
  ⟨0, ⟨{o}, Finset.mem_singleton_self o, by simp [phi]⟩, rfl⟩

omit [Countable V] in
private theorem bddAbove_subcritical : BddAbove (subcritical G o) :=
  ⟨1, by rintro _ ⟨p, -, rfl⟩; exact p.2.2⟩

omit [DecidableEq V] [Countable V] in
/-- An infinite cluster reaches every distance. -/
private theorem percolationEvent_eq_iInter_farEvent (hG : G.Preconnected) (o : V) :
    percolationEvent G o = ⋂ n, farEvent G o n := by
  ext ω
  refine ⟨fun h => mem_iInter.2 fun n => ?_, fun h hfin => ?_⟩
  · obtain ⟨x, hx, hxn⟩ := Set.Infinite.exists_notMem_finite (h : (cluster G ω o).Infinite)
      (finite_setOf_dist_le hG o n)
    rw [mem_ofPred_eq, not_le] at hxn
    exact mem_iUnion₂.2 ⟨x, hxn.le, hx⟩
  · obtain ⟨M, hM⟩ := (hfin.image (G.dist o)).bddAbove
    obtain ⟨z, hz, hr⟩ := mem_iUnion₂.1 (mem_iInter.1 h (M + 1))
    have := hM (mem_image_of_mem _ (show z ∈ cluster G ω o from hr))
    rw [mem_ofPred_eq] at hz
    omega

omit [DecidableEq V] in
private theorem tendsto_real_farEvent (hG : G.Preconnected) (p : I) (o : V) :
    Tendsto (fun n => (bondMeasure G p).real (farEvent G o n)) atTop (𝓝 (theta G p o)) := by
  have hanti : Antitone (farEvent G o) := fun m n h =>
    biUnion_subset_biUnion_left fun z (hz : n ≤ G.dist o z) => h.trans hz
  rw [theta, percolationEvent_eq_iInter_farEvent hG]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (measurableSet_farEvent ..).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩)

/-- Below the threshold some finite set has `φ_p(S) < 1`. -/
private theorem exists_phi_lt_one_of_lt (h : (p : ℝ) < sSup (subcritical G o)) :
    ∃ S : Finset V, o ∈ S ∧ phi G p o S < 1 := by
  obtain ⟨_, ⟨q, ⟨S, hS, hq⟩, rfl⟩, hpq⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_subcritical⟩ h
  exact ⟨S, hS, (phi_mono (le_of_lt hpq) o S).trans_lt hq⟩

private theorem theta_eq_zero_of_lt_sSup (hG : G.Preconnected) (ht : IsTransitive G)
    (h : (p : ℝ) < sSup (subcritical G o)) : theta G p o = 0 := by
  obtain ⟨S, hS, hφ⟩ := exists_phi_lt_one_of_lt h
  obtain ⟨c, hc, C, hC⟩ := real_farEvent_le_exp hG ht hS hφ
  have h0 : Tendsto (fun n : ℕ => C * Real.exp (-c * n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => -c * n) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hc)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul C
  exact le_antisymm (le_of_tendsto_of_tendsto' (tendsto_real_farEvent hG p o) h0 hC)
    measureReal_nonneg

/-- The differential inequality integrated between two parameters above the threshold. -/
private theorem le_real_farEvent (hG : G.Preconnected) {a b : I}
    (ha : sSup (subcritical G o) < a) (hab : (a : ℝ) ≤ b) (hb : (b : ℝ) < 1) (n : ℕ) :
    ((b : ℝ) - a) / (b * (1 - a)) ≤ (bondMeasure G b).real (farEvent G o n) := by
  have ha0 : (0 : ℝ) < a :=
    (le_csSup bddAbove_subcritical zero_mem_subcritical).trans_lt ha
  have ha1 : (a : ℝ) < 1 := hab.trans_lt hb
  set f : ℝ → ℝ := fun x => (bondMeasure G (projIcc 0 1 zero_le_one x)).real (farEvent G o n)
    with hf
  have hfp : ∀ q : I, f q = (bondMeasure G q).real (farEvent G o n) := fun q => by
    simp only [hf, projIcc_val]
  have hsub : Icc (a : ℝ) b ⊆ Icc 0 1 := Icc_subset_Icc ha0.le hb.le
  have hderiv : ∀ x ∈ Icc (a : ℝ) b, ∃ D, HasDerivWithinAt f D (Icc a b) x ∧
      (1 - f x) / (x * (1 - x)) ≤ D := fun x hx => by
    obtain ⟨q, rfl⟩ : ∃ q : I, (q : ℝ) = x := ⟨⟨x, hsub hx⟩, rfl⟩
    have hm : ∀ S : Finset V, o ∈ S → 1 ≤ phi G q o S := fun S hS => by
      by_contra h
      have := le_csSup (bddAbove_subcritical (G := G) (o := o))
        ⟨q, ⟨S, hS, not_le.1 h⟩, rfl⟩
      exact (ha.trans_le hx.1).not_ge this
    obtain ⟨D, hD, hle⟩ := le_deriv_real_farEvent hG o n (ha0.trans_le hx.1)
      (hx.2.trans_lt hb) hm
    rw [one_mul, ← hfp] at hle
    exact ⟨D, hD.mono hsub, hle⟩
  -- `(1 - f) x / (1 - x)` does not increase.
  set g : ℝ → ℝ := fun x => (1 - f x) * (x / (1 - x)) with hg
  have h1x : ∀ x ∈ Icc (a : ℝ) b, (0 : ℝ) < 1 - x := fun x hx =>
    sub_pos.2 (hx.2.trans_lt hb)
  have hid : ∀ x ∈ Icc (a : ℝ) b,
      HasDerivAt (fun y : ℝ => y / (1 - y)) (1 / (1 - x) ^ 2) x := fun x hx => by
    refine ((hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) (h1x x hx).ne').congr_deriv ?_
    simp only [id_eq]
    ring
  have hgd : ∀ x ∈ Icc (a : ℝ) b, ∃ D ≤ 0, HasDerivWithinAt g D (Icc a b) x := fun x hx => by
    obtain ⟨D, hD, hle⟩ := hderiv x hx
    refine ⟨_, ?_, (hD.const_sub 1).mul (hid x hx).hasDerivWithinAt⟩
    have hx0 : 0 < x := ha0.trans_le hx.1
    have h1 := h1x x hx
    have h2 := mul_le_mul_of_nonneg_right hle (div_pos hx0 h1).le
    have h3 : (1 - f x) / (x * (1 - x)) * (x / (1 - x)) = (1 - f x) * (1 / (1 - x) ^ 2) := by
      field_simp
    rw [h3] at h2
    rw [neg_mul]
    linarith
  choose! D hD0 hD using hgd
  have hanti : AntitoneOn g (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (hD x hx).continuousWithinAt)
      (fun x hx => (hD x (interior_subset hx)).mono interior_subset)
      (fun x hx => hD0 x (interior_subset hx))
  have h := hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hfa : 0 ≤ f a := measureReal_nonneg
  have h' : g b ≤ a / (1 - a) :=
    h.trans (mul_le_of_le_one_left (div_pos ha0 (sub_pos.2 ha1)).le (by linarith))
  have hb0 : (0 : ℝ) < b := ha0.trans_le hab
  have h1a := sub_pos.2 ha1
  have h1b := sub_pos.2 hb
  rw [← hfp]
  simp only [hg] at h'
  rw [mul_div_assoc', div_le_div_iff₀ h1b h1a] at h'
  rw [div_le_iff₀ (mul_pos hb0 h1a)]
  nlinarith

/-- The lower bound for `θ` above the threshold. -/
private theorem le_theta_of_sSup_lt (hG : G.Preconnected)
    (h : sSup (subcritical G o) < p) :
    ((p : ℝ) - sSup (subcritical G o)) / (p * (1 - sSup (subcritical G o))) ≤ theta G p o := by
  set c := sSup (subcritical G o) with hc
  have hc0 : 0 ≤ c := le_csSup bddAbove_subcritical zero_mem_subcritical
  have hp0 : (0 : ℝ) < p := hc0.trans_lt h
  have hc1 : c < 1 := h.trans_le p.2.2
  refine ge_of_tendsto' (tendsto_real_farEvent hG p o) fun n => ?_
  have hmono : ∀ b : I, b ≤ p → (bondMeasure G b).real (farEvent G o n)
      ≤ (bondMeasure G p).real (farEvent G o n) := fun b hb =>
    setBernoulli_mono (measurableSet_farEvent ..) (isUpperSet_farEvent ..) subset_rfl hb
  -- First the lower end of the integration tends to the threshold.
  have hb : ∀ b : ℝ, c < b → b < p → (b - c) / (b * (1 - c))
      ≤ (bondMeasure G p).real (farEvent G o n) := fun b hcb hbp => by
    have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hc0.trans hcb.le, hbp.le.trans p.2.2⟩
    have hb0 : 0 < b := hc0.trans_lt hcb
    have htend : Tendsto (fun a => (b - a) / (b * (1 - a))) (𝓝[>] c)
        (𝓝 ((b - c) / (b * (1 - c)))) :=
      ((tendsto_const_nhds.sub tendsto_id).div (tendsto_const_nhds.mul
        (tendsto_const_nhds.sub tendsto_id)) (mul_pos hb0 (sub_pos.2 hc1)).ne').mono_left
          nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hcb] with a ha
    exact (le_real_farEvent hG (a := ⟨a, hc0.trans ha.1.le, ha.2.le.trans hbI.2⟩)
      (b := ⟨b, hbI⟩) ha.1 ha.2.le (hbp.trans_le p.2.2) n).trans (hmono _ hbp.le)
  have htend : Tendsto (fun b => (b - c) / (b * (1 - c))) (𝓝[<] (p : ℝ))
      (𝓝 ((p - c) / (p * (1 - c)))) :=
    ((tendsto_id.sub tendsto_const_nhds).div (tendsto_id.mul tendsto_const_nhds)
      (mul_pos hp0 (sub_pos.2 hc1)).ne').mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT h] with b hb'
  exact hb b hb'.1 hb'.2

/-- **The threshold of `φ_p` is the critical probability.** -/
private theorem criticalProbability_eq_sSup (hG : G.Preconnected) (ht : IsTransitive G) :
    criticalProbability G o = sSup (subcritical G o) := by
  have hc0 : 0 ≤ sSup (subcritical G o) := le_csSup bddAbove_subcritical zero_mem_subcritical
  refine criticalProbability_eq_of
    ⟨hc0, csSup_le ⟨0, zero_mem_subcritical⟩ (by rintro _ ⟨p, -, rfl⟩; exact p.2.2)⟩
    (fun p hp => theta_eq_zero_of_lt_sSup hG ht hp) fun p hp => ?_
  refine lt_of_lt_of_le ?_ (le_theta_of_sSup_lt hG hp)
  exact div_pos (sub_pos.2 hp) (mul_pos (hc0.trans_lt hp) (sub_pos.2 (hp.trans_le p.2.2)))

/-- **Exponential decay below `p_c`.** -/
theorem exists_real_farEvent_le_exp (hG : G.Preconnected) (ht : IsTransitive G)
    (h : (p : ℝ) < criticalProbability G o) :
    ∃ c > 0, ∃ C, ∀ n, (bondMeasure G p).real (farEvent G o n) ≤ C * Real.exp (-c * n) := by
  rw [criticalProbability_eq_sSup hG ht] at h
  obtain ⟨S, hS, hφ⟩ := exists_phi_lt_one_of_lt h
  exact real_farEvent_le_exp hG ht hS hφ

/-- **The mean cluster size is finite below `p_c`.** -/
theorem meanClusterSize_lt_top (hG : G.Preconnected) (ht : IsTransitive G)
    (h : (p : ℝ) < criticalProbability G o) : meanClusterSize G p o < ∞ := by
  rw [criticalProbability_eq_sSup hG ht] at h
  obtain ⟨S, hS, hφ⟩ := exists_phi_lt_one_of_lt h
  exact (meanClusterSize_le_of_phi_lt_one ht hS hφ o).trans_lt ENNReal.ofReal_lt_top

/-- **The mean-field lower bound**: `θ(p) ≥ (p - p_c) / (p (1 - p_c))` above `p_c`. In particular
`θ` grows at least linearly: the exponent `β` is at most one. -/
theorem le_theta_of_criticalProbability_lt (hG : G.Preconnected) (ht : IsTransitive G)
    (h : criticalProbability G o < p) :
    ((p : ℝ) - criticalProbability G o) / (p * (1 - criticalProbability G o)) ≤ theta G p o := by
  rw [criticalProbability_eq_sSup hG ht] at h ⊢
  exact le_theta_of_sSup_lt hG h

/-! ### At the critical point -/

omit [DecidableEq V] [G.LocallyFinite] [Countable V] in
/-- With all bonds open every site is reached. -/
private theorem bondMeasure_one_connEvent (hG : G.Preconnected) (x y : V) :
    bondMeasure G 1 (connEvent G x y) = 1 := by
  classical
  refine le_antisymm prob_le_one ?_
  obtain ⟨w⟩ := hG x y
  set F := w.edges.toFinset with hF
  have hsub : (F : Set (Sym2 V)) ⊆ G.edgeSet := fun e he =>
    w.edges_subset_edgeSet (List.mem_toFinset.1 he)
  have h1 : (bondMeasure G 1).real {ω | ∀ e ∈ F, e ∈ ω} = 1 := by
    rw [bondMeasure, setBernoulli_real_forall_mem hsub]
    simp
  have h2 : {ω : Set (Sym2 V) | ∀ e ∈ F, e ∈ ω} ⊆ connEvent G x y := fun ω hω =>
    reachable_openGraph_iff.2 ⟨w, fun e he => hω e (List.mem_toFinset.2 he)⟩
  have h3 := measureReal_mono (μ := bondMeasure G 1) h2
  rw [h1, measureReal_def] at h3
  have := ENNReal.ofReal_le_of_le_toReal h3
  rwa [ENNReal.ofReal_one] at this

/-- With all bonds open there is a way out of every finite set. -/
private theorem one_le_phi_one [Infinite V] (hG : G.Preconnected) {S : Finset V} (hS : o ∈ S) :
    1 ≤ phi G 1 o S := by
  classical
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset S
  obtain ⟨w⟩ := hG o z
  have hsub : ({e | e ∈ G.edgeSet} : Set (Sym2 V)) = G.edgeSet := rfl
  have h1 : bondMeasure G 1 = Measure.dirac G.edgeSet := by
    rw [bondMeasure, setBernoulli_one]
  have hr : (openGraph G G.edgeSet).Reachable o z :=
    reachable_openGraph_iff.2 ⟨w, fun e he => w.edges_subset_edgeSet he⟩
  obtain ⟨a, b, ha, hb, hab, -⟩ := exists_last_exit (C := (clusterWithin G S o G.edgeSet : Set V))
    (fun h => hz (clusterWithin_subset _ _ _ _ z h)) hr
    ((mem_clusterWithin hS).2 .rfl)
  have haconn := (mem_clusterWithin hS).1 ha
  have haS : a ∈ S := clusterWithin_subset _ _ _ _ a ha
  obtain ⟨hadj, hω⟩ := openGraph_adj.1 hab
  have hbS : b ∉ S := fun hbS => by
    refine hb ((mem_clusterWithin hS).2 (haconn.trans (Adj.reachable ?_)))
    exact openGraph_adj.2 ⟨hadj, hω, mk_mem_bondsWithin.2 ⟨haS, hbS⟩⟩
  have hmem : (a, b) ∈ edgeBoundary G S := mem_edgeBoundary.2 ⟨haS, hbS, hadj⟩
  have h2 : (bondMeasure G 1).real (connWithin G S o a) = 1 := by
    rw [h1, measureReal_def, Measure.dirac_apply' _ (measurableSet_connWithin ..),
      indicator_of_mem haconn, Pi.one_apply, ENNReal.toReal_one]
  rw [phi, Icc.coe_one, one_mul, ← h2]
  exact Finset.single_le_sum (f := fun b => (bondMeasure G 1).real (connWithin G S o b.1))
    (fun _ _ => measureReal_nonneg) hmem

/-- **The mean cluster size diverges at `p_c`.** -/
theorem meanClusterSize_criticalProbability [Infinite V] (hG : G.Preconnected)
    (ht : IsTransitive G) (hp : (p : ℝ) = criticalProbability G o) :
    meanClusterSize G p o = ∞ := by
  by_contra hfin
  rcases p.2.2.eq_or_lt with h1 | h1
  · have : p = 1 := Subtype.ext h1
    subst this
    refine hfin ?_
    simp only [meanClusterSize, bondMeasure_one_connEvent hG]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  -- No finite set has `φ_{p_c}(S) < 1`, because `φ` is continuous and `p_c` is the threshold.
  have hφ : ∀ S : Finset V, o ∈ S → 1 ≤ phi G p o S := fun S hS => by
    by_contra hlt
    rw [not_le] at hlt
    set f : ℝ → ℝ := fun x => phi G (projIcc 0 1 zero_le_one x) o S with hf
    have hcont : ContinuousOn f (Icc 0 1) := by
      refine (continuous_subtypeVal.comp continuous_projIcc).continuousOn.mul
        (continuousOn_finsetSum _ fun b _ => ?_)
      classical
      set F := S.sym2.filter (· ∈ G.edgeSet) with hF
      have hFsub : (F : Set (Sym2 V)) ⊆ G.edgeSet := fun e he => (Finset.mem_filter.1 he).2
      have hdet : DeterminedBy (F : Set (Sym2 V)) (connWithin G S o b.1) := fun s t h => by
        have : openGraph G (s ∩ bondsWithin S) = openGraph G (t ∩ bondsWithin S) := by
          ext u v
          simp only [openGraph_adj, mem_inter_iff]
          refine and_congr_right fun hadj => and_congr_left fun hw => ?_
          have he : s(u, v) ∈ (F : Set (Sym2 V)) :=
            Finset.mem_filter.2 ⟨Finset.mem_sym2_iff.2 hw, hadj⟩
          simpa [he] using Set.ext_iff.1 h s(u, v)
        rw [mem_connWithin, mem_connWithin, this]
      intro x hx
      obtain ⟨q, rfl⟩ : ∃ q : I, (q : ℝ) = x := ⟨⟨x, hx⟩, rfl⟩
      exact (russo hFsub (measurableSet_connWithin ..) (isUpperSet_connWithin ..) hdet
        q).continuousWithinAt
    have hfp : f p = phi G p o S := by simp only [hf, projIcc_val]
    have hev : ∀ᶠ x in 𝓝[Ioo (p : ℝ) 1] (p : ℝ), f x < 1 :=
      ((hcont p p.2).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left p.2.1))).eventually
        (gt_mem_nhds (hfp.trans_lt hlt))
    have : (𝓝[Ioo (p : ℝ) 1] (p : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot h1
    obtain ⟨x, hx1, hx⟩ := (hev.and self_mem_nhdsWithin).exists
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨p.2.1.trans hx.1.le, hx.2.le⟩
    have hmem : x ∈ subcritical G o := ⟨⟨x, hxI⟩, ⟨S, hS, by
      simpa only [hf, projIcc_of_mem zero_le_one hxI] using hx1⟩, rfl⟩
    have := le_csSup bddAbove_subcritical hmem
    rw [← criticalProbability_eq_sSup hG ht, ← hp] at this
    exact this.not_gt hx.1
  -- But the sum over the spheres converges.
  set a : V → ℝ := fun x => (bondMeasure G p).real (connEvent G o x) with ha
  have hsum : Summable a := ENNReal.summable_toReal hfin
  set sph : ℕ → Finset V := fun L => (graphBall hG o L).filter fun x => G.dist o x = L
    with hsph
  have hmem : ∀ L x, x ∈ sph L ↔ G.dist o x = L := fun L x => by
    rw [hsph, Finset.mem_filter, mem_graphBall]
    exact and_iff_right_of_imp Eq.le
  have hsph0 : Tendsto (fun L => ∑ x ∈ sph L, a x) atTop (𝓝 0) := by
    refine (summable_of_sum_le (c := ∑' x, a x)
      (fun _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg) fun F => ?_).tendsto_atTop_zero
    have hdisj : (F : Set ℕ).PairwiseDisjoint sph := fun m _ n _ hmn =>
      Finset.disjoint_left.2 fun x hm hn => hmn (((hmem _ _).1 hm).symm.trans ((hmem _ _).1 hn))
    rw [← Finset.sum_biUnion hdisj]
    exact hsum.sum_le_tsum _ fun _ _ => measureReal_nonneg
  have hdeg : ∀ x, G.degree x = G.degree o := fun x => by
    obtain ⟨g, rfl⟩ := ht o x
    exact g.degree_eq o
  have hbound : ∀ L, phi G p o (graphBall hG o L) ≤ G.degree o * ∑ x ∈ sph L, a x := by
    intro L
    have hsubb : edgeBoundary G (graphBall hG o L)
        ⊆ (sph L).biUnion fun x => (G.neighborFinset x).image (x, ·) := by
      rintro ⟨x, y⟩ h
      obtain ⟨hx, hy, hadj⟩ := mem_edgeBoundary.1 h
      rw [mem_graphBall] at hx hy
      have h2 := Reachable.dist_triangle_left (hG o x) y
      rw [dist_eq_one_iff_adj.2 hadj] at h2
      refine Finset.mem_biUnion.2 ⟨x, (hmem _ _).2 (by dsimp only at hx hy h2; omega),
        Finset.mem_image.2 ⟨y, (G.mem_neighborFinset x y).2 hadj, rfl⟩⟩
    calc phi G p o (graphBall hG o L)
        ≤ ∑ b ∈ edgeBoundary G (graphBall hG o L), a b.1 := by
          refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
            p.2.2).trans (sum_le_sum fun b _ => ?_)
          have h := connWithin_mono (G := G) (x := o) (y := b.1)
            (subset_univ (graphBall hG o L : Set V))
          rw [connWithin_univ] at h
          exact measureReal_mono h
      _ ≤ ∑ b ∈ (sph L).biUnion fun x => (G.neighborFinset x).image (x, ·), a b.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubb fun _ _ _ => measureReal_nonneg
      _ ≤ ∑ x ∈ sph L, ∑ b ∈ (G.neighborFinset x).image (x, ·), a b.1 := by
          rw [Finset.sum_biUnion]
          intro x _ y _ hxy
          refine Finset.disjoint_left.2 fun b hx hy => hxy ?_
          obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨_, -, h⟩ := Finset.mem_image.1 hy
          exact (Prod.ext_iff.1 h).1.symm
      _ = G.degree o * ∑ x ∈ sph L, a x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_image fun _ _ _ _ h => (Prod.ext_iff.1 h).2]
          simp only [Finset.sum_const, card_neighborFinset_eq_degree, hdeg, nsmul_eq_mul]
  have h0 := hsph0.const_mul (G.degree o : ℝ)
  rw [mul_zero] at h0
  obtain ⟨L, hL⟩ := (h0.eventually (gt_mem_nhds one_pos)).exists
  have h1' := hφ (graphBall hG o L) (by simp)
  exact (h1'.trans (hbound L)).not_gt hL

/-- **The mean cluster size diverges exactly from `p_c` on**: the transition of the mean cluster
size is the transition of percolation. -/
theorem meanClusterSize_eq_top_iff [Infinite V] (hG : G.Preconnected) (ht : IsTransitive G) :
    meanClusterSize G p o = ∞ ↔ criticalProbability G o ≤ p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hlt
    exact (meanClusterSize_lt_top hG ht (not_le.1 hlt)).ne h
  · have hc := criticalProbability_mem_Icc G o
    have h1 := meanClusterSize_criticalProbability (p := ⟨_, hc⟩) (o := o) hG ht rfl
    refine top_le_iff.1 (h1.symm.le.trans (_root_.tsum_le_tsum fun y => ?_))
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      (setBernoulli_mono (measurableSet_connEvent ..) (isUpperSet_connEvent ..) subset_rfl
        (show (⟨_, hc⟩ : I) ≤ p from h))

/-! ### The lattice `ℤ^d` -/

open scoped Classical in
/-- The lattice looks the same from every site. -/
theorem isTransitive_latticeGraph (d : ℕ) : IsTransitive (latticeGraph d) := fun x y =>
  ⟨latticeTranslation (y - x), add_sub_cancel x y⟩

/-- **The transition is sharp on `ℤ^d`**: below `p_c` the probability to reach the distance `n`
decays exponentially, above `p_c` the density of the infinite cluster is bounded from below by
the mean-field expression, and the mean cluster size is infinite exactly from `p_c` on. -/
theorem sharpness_latticeGraph {d : ℕ} (hd : d ≠ 0) (p : I) (o : Fin d → ℤ) :
    ((p : ℝ) < criticalProbability (latticeGraph d) o → ∃ c > 0, ∃ C, ∀ n : ℕ,
        (bondMeasure (latticeGraph d) p).real (farEvent (latticeGraph d) o n)
          ≤ C * Real.exp (-c * n)) ∧
      (criticalProbability (latticeGraph d) o < p →
        ((p : ℝ) - criticalProbability (latticeGraph d) o)
            / (p * (1 - criticalProbability (latticeGraph d) o))
          ≤ theta (latticeGraph d) p o) ∧
      (meanClusterSize (latticeGraph d) p o = ∞ ↔ criticalProbability (latticeGraph d) o ≤ p) := by
  classical
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hd)
  exact ⟨exists_real_farEvent_le_exp (preconnected_latticeGraph d) (isTransitive_latticeGraph d),
    le_theta_of_criticalProbability_lt (preconnected_latticeGraph d) (isTransitive_latticeGraph d),
    meanClusterSize_eq_top_iff (preconnected_latticeGraph d) (isTransitive_latticeGraph d)⟩

end PhysicsMath.StatisticalMechanics.Percolation
