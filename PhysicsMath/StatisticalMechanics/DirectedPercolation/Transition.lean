module

public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.Mathematics.PlanarFill
public import PhysicsMath.StatisticalMechanics.DirectedPercolation.Bonds

/-!
# The transition of bond percolation in one direction

For `p` near `1` the origin is connected to infinity with positive probability (Durrett). The
argument is that of Peierls: in the coordinates `(a, b) = (x, n - x)` the bonds are those of a
quadrant of the square lattice, directed to the right and upwards. If the set of reached sites is
finite, one half of the bonds of a contour around it point out of it, and all of these are closed.
Together with `Bonds.lean` this gives a transition at a critical probability
`1/2 ≤ p_c < 1`.

## Physical assumptions
The bonds are open independently, each with the same probability `p`.

## Main results
- `one_fourth_le_theta`: `θ(p) ≥ 1/4` for `p ≥ 143/144`
- `exists_criticalProbability`: **there is a transition** at some `p_c ∈ [1/2, 143/144]`

## Not covered
The value of `p_c` and the behaviour at `p_c`.

## References
- R. Durrett, *Oriented Percolation in Two Dimensions*, Ann. Probab. **12**, 999 (1984)
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory unitInterval Relation PhysicsMath.Mathematics
open PhysicsMath.Mathematics.PlanarContours
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.DirectedPercolation

variable {ω : Set Bond} {p : I}

/-- The bond of percolation that the contour argument calls `(v, i)`: from the point `v`, that is
the site `v 0` at the time `v 0 + v 1`, in the direction `i`. -/
def percBond (b : Edge) : Bond := (b.1 0, (b.1 0 + b.1 1).toNat, decide (b.2 = 0))

/-- The reached sites in the coordinates of the quadrant. -/
private def reachedPoints (ω : Set Bond) : Set Point :=
  {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 ∈ reached ω (v 0 + v 1).toNat}

private theorem mem_reached_succ {n : ℕ} {y : ℤ} :
    y ∈ reached ω (n + 1) ↔
      (y ∈ reached ω n ∧ (y, n, false) ∈ ω) ∨ (y - 1 ∈ reached ω n ∧ (y - 1, n, true) ∈ ω) := by
  classical
  rw [reached, nextSites, mem_filter, mem_candidates, and_iff_right_of_imp]
  exact Or.imp And.left And.left

private theorem reached_eq_empty {N m : ℕ} (h : reached ω N = ∅) (hm : N ≤ m) :
    reached ω m = ∅ := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    refine eq_empty_of_forall_notMem fun y hy => ?_
    simp [mem_reached_succ, ih] at hy

private theorem finite_reachedPoints {N : ℕ} (h : reached ω N = ∅) :
    (reachedPoints ω).Finite := by
  refine (Set.Finite.pi' (t := fun _ : Fin 2 => Set.Icc (0 : ℤ) N)
    fun _ => Set.finite_Icc _ _).subset fun v ⟨h0, h1, hv⟩ i => ?_
  have hN : (v 0 + v 1).toNat < N := by
    refine not_le.1 fun hc => ?_
    rw [reached_eq_empty h hc] at hv
    simp at hv
  fin_cases i <;> exact ⟨by assumption, by simp; omega⟩

private theorem sub_add_e (v : Point) (i : Fin 2) : v - e i + e i = v := sub_add_cancel _ _

/-- Every reached point is connected to the origin inside the reached points. -/
private theorem reflTransGen_reachedPoints {v : Point} (hv : v ∈ reachedPoints ω) :
    ReflTransGen (StepIn (reachedPoints ω)) 0 v := by
  suffices ∀ n : ℕ, ∀ v ∈ reachedPoints ω, (v 0 + v 1).toNat = n →
      ReflTransGen (StepIn (reachedPoints ω)) 0 v from this _ v hv rfl
  intro n
  induction n with
  | zero =>
    rintro v ⟨h0, h1, -⟩ hn
    have : v = 0 := funext fun j => by
      fin_cases j <;> simp <;> omega
    exact this ▸ ReflTransGen.refl
  | succ n ih =>
    intro v hv hn
    obtain ⟨h0, h1, hr⟩ := hv
    rw [hn, mem_reached_succ] at hr
    -- the parent of `v`
    obtain ⟨i, hu⟩ : ∃ i, v - e i ∈ reachedPoints ω ∧ ((v - e i) 0 + (v - e i) 1).toNat = n := by
      rcases hr with ⟨hr, -⟩ | ⟨hr, -⟩
      · have hI := mem_Icc.1 (reached_subset_Icc ω n hr)
        have e0 : (v - e 1) 0 = v 0 := by simp
        have e1 : (v - e 1) 1 = v 1 - 1 := by simp
        have hn' : ((v - e 1) 0 + (v - e 1) 1).toNat = n := by
          rw [e0, e1]
          omega
        refine ⟨1, ⟨by omega, by omega, ?_⟩, hn'⟩
        rw [hn', e0]
        exact hr
      · have hI := mem_Icc.1 (reached_subset_Icc ω n hr)
        have e0 : (v - e 0) 0 = v 0 - 1 := by simp
        have e1 : (v - e 0) 1 = v 1 := by simp
        have hn' : ((v - e 0) 0 + (v - e 0) 1).toNat = n := by
          rw [e0, e1]
          omega
        refine ⟨0, ⟨by omega, by omega, ?_⟩, hn'⟩
        rw [hn', e0]
        exact hr
    exact (ih _ hu.1 hu.2).tail
      ⟨hu.1, ⟨h0, h1, by rwa [hn, mem_reached_succ]⟩, i, Or.inl (sub_add_e v i).symm⟩

/-- A bond that leaves the reached points is closed. -/
private theorem percBond_notMem {v : Point} {i : Fin 2} (hv : v ∈ reachedPoints ω)
    (hi : v + e i ∉ reachedPoints ω) : percBond (v, i) ∉ ω := by
  intro hopen
  obtain ⟨h0, h1, hr⟩ := hv
  have key : ∀ (y s t : ℤ), y = (v + e i) 0 → s = (v + e i) 0 → t = (v + e i) 1 →
      0 ≤ s → 0 ≤ t → y ∈ reached ω ((v 0 + v 1).toNat + 1) → False := by
    rintro y s t rfl rfl rfl hs ht hy
    refine hi ⟨hs, ht, ?_⟩
    have : ((v + e i) 0 + (v + e i) 1).toNat = (v 0 + v 1).toNat + 1 := by
      fin_cases i <;> simp <;> omega
    rwa [this]
  fin_cases i
  · refine key (v 0 + 1) _ _ (by simp) rfl rfl (by simp; omega) (by simpa using h1) ?_
    rw [mem_reached_succ]
    refine Or.inr ?_
    rw [add_sub_cancel_right]
    exact ⟨hr, by simpa [percBond] using hopen⟩
  · refine key (v 0) _ _ (by simp) rfl rfl (by simpa using h0) (by simp; omega) ?_
    rw [mem_reached_succ]
    exact Or.inl ⟨hr, by simpa [percBond] using hopen⟩

/-- The bonds of a contour that point out of its inside. -/
private def exits (C : Finset Edge) : Finset Edge := C.filter fun b => insideSign C b.1 = -1

/-- If the reached sites die out, some contour has all its outgoing bonds closed. -/
private theorem exists_closed_contour {N : ℕ} (h : reached ω N = ∅) :
    ∃ C : Finset Edge, C ∈ contours #C ∧ 2 * #(exits C) = #C
      ∧ (∀ b ∈ exits C, 0 ≤ b.1 0 ∧ 0 ≤ b.1 1) ∧ ∀ b ∈ exits C, percBond b ∉ ω := by
  have hfin := finite_reachedPoints h
  set K := hfin.toFinset with hK
  have hcoe : (↑K : Set Point) = reachedPoints ω := hfin.coe_toFinset
  have hmem : ∀ v, v ∈ K ↔ v ∈ reachedPoints ω := fun v => hfin.mem_toFinset
  have h0 : (0 : Point) ∈ K := (hmem 0).2 ⟨le_rfl, le_rfl, by simp [reached]⟩
  obtain ⟨C, hC, hhalf, hexit⟩ := exists_contour_around h0 fun v hv => by
    rw [hcoe]
    exact reflTransGen_reachedPoints ((hmem v).1 hv)
  refine ⟨C, hC, hhalf, fun b hb => ?_, fun b hb => ?_⟩
  · have := (hmem _).1 (hexit b hb).1
    exact ⟨this.1, this.2.1⟩
  · exact percBond_notMem ((hmem _).1 (hexit b hb).1) fun hc => (hexit b hb).2 ((hmem _).2 hc)

private theorem injOn_percBond {s : Set Edge} (hs : ∀ b ∈ s, 0 ≤ b.1 0 ∧ 0 ≤ b.1 1) :
    Set.InjOn percBond s := by
  rintro ⟨x, i⟩ hx ⟨y, j⟩ hy h
  simp only [percBond, Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨h0, h1, h2⟩ := h
  have hx' := hs _ hx
  have hy' := hs _ hy
  dsimp only at hx' hy'
  have hxy : x = y := funext fun k => by
    fin_cases k
    · exact h0
    · change x 1 = y 1
      omega
  have hij : i = j := by
    have : ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b := by decide
    exact this i j h2
  rw [hxy, hij]

private theorem measurableSet_reached_nonempty (n : ℕ) :
    MeasurableSet {ω : Set Bond | (reached ω n).Nonempty} := by
  have : {ω : Set Bond | (reached ω n).Nonempty}
      = ⋃ B ∈ (Icc 0 (n : ℤ)).powerset.filter Finset.Nonempty, {ω | reached ω n = B} := by
    ext ω
    simp [reached_subset_Icc]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun B _ => measurableSet_reached n B

/-- **Peierls' bound**: `θ(p) ≥ 1/4` for `p ≥ 143/144`. -/
theorem one_fourth_le_theta (hp : 143 / 144 ≤ (p : ℝ)) : 1 / 4 ≤ theta p := by
  classical
  set q : ℝ := 1 - p with hqdef
  have hq0 : 0 ≤ q := sub_nonneg.2 p.2.2
  have hq : q ≤ (1 / 12) ^ 2 := by
    norm_num
    linarith
  set μ := bondLaw p with hμ
  set good : ℕ → Finset (Finset Edge) := fun n => (contours n).filter fun C =>
    #C = n ∧ 2 * #(exits C) = #C ∧ ∀ b ∈ exits C, 0 ≤ b.1 0 ∧ 0 ≤ b.1 1 with hgood
  set closed : Finset Edge → Set (Set Bond) :=
    fun C => {ω | ∀ a ∈ (exits C).image percBond, a ∉ ω} with hclosed
  set level : ℕ → Set (Set Bond) := fun n => ⋃ C ∈ good n, closed C with hlevel
  have hlevel_le : ∀ n, μ.real (level n) ≤ n * (1 / 3 : ℝ) ^ n := fun n => by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ ((1 / 12 : ℝ) ^ n) fun C hC => ?_).trans ?_
    · obtain ⟨-, hn, hhalf, hpos⟩ := mem_filter.1 hC
      rw [hμ, bondLaw, hclosed,
        setBernoulli_real_forall_notMem (Set.subset_univ _),
        card_image_of_injOn (injOn_percBond fun b hb => hpos b hb), ← hqdef]
      refine (pow_le_pow_left₀ hq0 hq _).trans_eq ?_
      rw [← pow_mul, hhalf, hn]
    · have hcard : (#(good n) : ℝ) ≤ n * 4 ^ n := by
        exact_mod_cast (card_filter_le _ _).trans (card_contours_le n)
      have e : (1 / 3 : ℝ) ^ n = 4 ^ n * (1 / 12) ^ n := by
        rw [← mul_pow]
        norm_num
      rw [nsmul_eq_mul, e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hser := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 3)
    (by rw [Real.norm_of_nonneg] <;> norm_num)
  have hcover : {ω : Set Bond | ∀ n, (reached ω n).Nonempty}ᶜ ⊆ ⋃ n, level n := fun ω hω => by
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨N, hN⟩ := hω
    obtain ⟨C, hC, hhalf, hpos, hcl⟩ := exists_closed_contour (not_nonempty_iff_eq_empty.1 hN)
    refine Set.mem_iUnion.2 ⟨#C, Set.mem_iUnion₂.2 ⟨C, mem_filter.2 ⟨hC, rfl, hhalf, hpos⟩, ?_⟩⟩
    exact (forall_mem_image (f := percBond) (s := exits C) (p := fun a => a ∉ ω)).2 hcl
  have hsummable : Summable fun n => μ.real (level n) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hlevel_le hser.summable
  have hunion : μ.real (⋃ n, level n) ≤ 3 / 4 := by
    have h3 : (∑' n : ℕ, (n : ℝ) * (1 / 3) ^ n) = 3 / 4 := by
      rw [hser.tsum_eq]
      norm_num
    refine le_trans ?_ ((hsummable.tsum_le_tsum hlevel_le hser.summable).trans_eq h3)
    have h := measure_iUnion_le (μ := μ) level
    have htop : ∑' n, μ (level n) = ENNReal.ofReal (∑' n, μ.real (level n)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsummable]
      exact tsum_congr fun n => (ofReal_measureReal (measure_ne_top _ _)).symm
    rw [htop] at h
    exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ => measureReal_nonneg) h
  have hcompl := (measureReal_mono (μ := μ) hcover).trans hunion
  have hmeas : MeasurableSet {ω : Set Bond | ∀ n, (reached ω n).Nonempty} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_reached_nonempty n
  rw [probReal_compl_eq_one_sub hmeas] at hcompl
  rw [theta, ← hμ]
  linarith

/-- **Bond percolation in one direction has a transition**: there is a critical probability
`p_c ∈ [1/2, 143/144]` below which `θ` vanishes and above which it is positive. -/
theorem exists_criticalProbability :
    ∃ pc ∈ Set.Icc (1 / 2 : ℝ) (143 / 144),
      (∀ p : I, (p : ℝ) < pc → theta p = 0) ∧ ∀ p : I, pc < p → 0 < theta p := by
  set S : Set ℝ := (fun p : I => (p : ℝ)) '' {p | theta p = 0} with hS
  have hhalf : (1 / 2 : ℝ) ∈ S :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, theta_eq_zero_of_le_half _ le_rfl, rfl⟩
  have hbound : ∀ x ∈ S, x ≤ 143 / 144 := by
    rintro _ ⟨p, hp, rfl⟩
    by_contra h
    have := one_fourth_le_theta (not_le.1 h).le
    rw [show theta p = 0 from hp] at this
    norm_num at this
  have hbdd : BddAbove S := ⟨_, hbound⟩
  refine ⟨sSup S, ⟨le_csSup hbdd hhalf, csSup_le ⟨_, hhalf⟩ hbound⟩, fun p hp => ?_,
    fun p hp => ?_⟩
  · obtain ⟨_, ⟨p', hp', rfl⟩, h⟩ := exists_lt_of_lt_csSup ⟨_, hhalf⟩ hp
    exact le_antisymm ((monotone_theta (Subtype.coe_le_coe.1 h.le)).trans_eq hp')
      measureReal_nonneg
  · refine lt_of_le_of_ne measureReal_nonneg fun h => ?_
    exact hp.not_ge (le_csSup hbdd ⟨p, h.symm, rfl⟩)

end PhysicsMath.StatisticalMechanics.DirectedPercolation
