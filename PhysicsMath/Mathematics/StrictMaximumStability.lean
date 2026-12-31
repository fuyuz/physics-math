module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# A strict maximum of a function that increases along the paths is asymptotically stable

Lyapunov's theorem for paths that stay in a compact set `S`. A continuous `G` has near `p` a
strict maximum at `p`, and along the paths `dG/dt = D (x t)` with `D` continuous, nonnegative near
`p` and positive away from `p`. Then every path that starts close enough to `p` stays close and
tends to `p`. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_of_strict_maximum`: every path in a compact set on which `p` is a strict maximum
- `exists_forall_tendsto_of_strict_maximum`: the local version, with stability
-/

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace PhysicsMath.Mathematics

variable {E : Type*} [MetricSpace E] {S : Set E} {p : E} {G D : E → ℝ} {ε : ℝ}

/-- **Every path in a compact set tends to the strict maximum** of an increasing function. -/
theorem tendsto_of_strict_maximum (hS : IsCompact S) (hG : ContinuousOn G S)
    (hD : ContinuousOn D S) (hmax : ∀ y ∈ S, y ≠ p → G y < G p) (hD0 : ∀ y ∈ S, 0 ≤ D y)
    (hDpos : ∀ y ∈ S, y ≠ p → 0 < D y) {x : ℝ → E}
    (hxS : ∀ t, 0 ≤ t → x t ∈ S)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun u => G (x u)) (D (x t)) (Ici 0) t) :
    Tendsto x atTop (𝓝 p) := by
  have hdc : Continuous fun y : E => dist y p := continuous_id.dist continuous_const
  have hGx : ContinuousOn (fun t => G (x t)) (Ici 0) := fun t ht => (hd t ht).continuousWithinAt
  have hg : MonotoneOn (fun t => G (x t)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hGx (f' := fun t => D (x t))
      (fun t ht => ?_) fun t ht => ?_
    all_goals rw [interior_Ici] at ht
    · rw [interior_Ici]
      exact (hd t (le_of_lt ht)).mono Ioi_subset_Ici_self
    · exact hD0 _ (hxS t (le_of_lt ht))
  have hgp : ∀ t, 0 ≤ t → G (x t) ≤ G p := fun t ht => by
    rcases eq_or_ne (x t) p with h | h
    · rw [h]
    · exact (hmax _ (hxS t ht) h).le
  -- `G` comes arbitrarily close to `G p`
  have hreach : ∀ b < G p, ∃ t, 0 ≤ t ∧ b < G (x t) := by
    intro b hb
    by_contra hcon
    push Not at hcon
    set C := S ∩ G ⁻¹' Icc (G (x 0)) b with hC
    have hCc : IsCompact C := hS.of_isClosed_subset
      (hG.preimage_isClosed_of_isClosed hS.isClosed isClosed_Icc) inter_subset_left
    have hmem : ∀ t, 0 ≤ t → x t ∈ C := fun t ht =>
      ⟨hxS t ht, hg self_mem_Ici ht ht, hcon t ht⟩
    have hDC : ContinuousOn D C := hD.mono fun y hy => hy.1
    obtain ⟨m, hm, hmin⟩ := hCc.exists_isMinOn ⟨_, hmem 0 le_rfl⟩ hDC
    have hmp : 0 < D m := hDpos m hm.1 fun he => by
      have h := hm.2.2
      rw [he] at h
      exact hb.not_ge h
    have hgrow : ∀ t, 0 ≤ t → G (x 0) + D m * t ≤ G (x t) := by
      intro t ht
      have hmono' : MonotoneOn (fun u => G (x u) - D m * u) (Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (hGx.sub (continuousOn_const.mul continuousOn_id))
          (f' := fun u => D (x u) - D m * 1) (fun u hu => ?_) fun u hu => ?_
        all_goals rw [interior_Ici] at hu
        · rw [interior_Ici]
          exact ((hd u (le_of_lt hu)).mono Ioi_subset_Ici_self).sub
            ((hasDerivWithinAt_id u _).const_mul _)
        · have : D m ≤ D (x u) := hmin (hmem u (le_of_lt hu))
          rw [mul_one]
          exact sub_nonneg.2 this
      have h := hmono' self_mem_Ici ht ht
      simp only [mul_zero, sub_zero] at h
      linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (b - G (x 0)) / D m + 1 := ⟨_, rfl⟩
    have hb0 : G (x 0) ≤ b := hcon 0 le_rfl
    have ht0 : 0 ≤ t := ht ▸ add_nonneg (div_nonneg (sub_nonneg.2 hb0) hmp.le) zero_le_one
    have h1 := (hgrow t ht0).trans (hcon t ht0)
    have h2 : D m * t = b - G (x 0) + D m := by
      rw [ht, mul_add, mul_div_cancel₀ _ hmp.ne', mul_one]
    linarith
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set C := S ∩ {y | η ≤ dist y p} with hC
  have hCc : IsCompact C := hS.inter_right (isClosed_le continuous_const hdc)
  obtain ⟨b, hb, hbC⟩ : ∃ b < G p, ∀ y ∈ C, G y ≤ b := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨G p - 1, sub_one_lt _, fun y hy => by
        rw [h] at hy
        exact hy.elim⟩
    obtain ⟨m, hm, hmm⟩ := hCc.exists_isMaxOn h (hG.mono inter_subset_left)
    refine ⟨G m, hmax m hm.1 fun he => ?_, fun y hy => hmm hy⟩
    have h2 : η ≤ dist m p := hm.2
    rw [he, dist_self] at h2
    exact hη.not_ge h2
  obtain ⟨t₀, ht₀, hbt⟩ := hreach b hb
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have ht' := ht₀.trans ht
  refine lt_of_not_ge fun h => ?_
  exact (hbt.trans_le (hg ht₀ ht' ht)).not_ge
    (hbC _ ⟨hxS t ht', h⟩)

/-- **Lyapunov's theorem** for a strict maximum of an increasing function. -/
theorem exists_forall_tendsto_of_strict_maximum (hS : IsCompact S) (hp : p ∈ S)
    (hG : ContinuousOn G S) (hD : ContinuousOn D S) (hε : 0 < ε)
    (hmax : ∀ y ∈ S, dist y p ≤ ε → y ≠ p → G y < G p)
    (hD0 : ∀ y ∈ S, dist y p ≤ ε → 0 ≤ D y)
    (hDpos : ∀ y ∈ S, dist y p ≤ ε → y ≠ p → 0 < D y) :
    ∃ δ > 0, ∀ x : ℝ → E, ContinuousOn x (Ici 0) → (∀ t, 0 ≤ t → x t ∈ S) →
      (∀ t, 0 ≤ t → HasDerivWithinAt (fun u => G (x u)) (D (x t)) (Ici 0) t) →
      dist (x 0) p < δ →
      (∀ t, 0 ≤ t → dist (x t) p < ε) ∧ Tendsto x atTop (𝓝 p) := by
  have hdc : Continuous fun y : E => dist y p := continuous_id.dist continuous_const
  -- on the sphere around `p`, `G` stays below a value `c < G p`
  obtain ⟨c, hc, hsphere⟩ : ∃ c < G p, ∀ y ∈ S, dist y p = ε → G y ≤ c := by
    set K := S ∩ {y | dist y p = ε} with hK
    have hKc : IsCompact K := hS.inter_right (isClosed_eq hdc continuous_const)
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨G p - 1, sub_one_lt _, fun y hy hd => by
        have hyK : y ∈ K := ⟨hy, hd⟩
        rw [h] at hyK
        exact hyK.elim⟩
    obtain ⟨m, hm, hmm⟩ := hKc.exists_isMaxOn h (hG.mono inter_subset_left)
    refine ⟨G m, hmax m hm.1 hm.2.le fun he => ?_, fun y hy hd => hmm ⟨hy, hd⟩⟩
    have h2 : dist m p = ε := hm.2
    rw [he, dist_self] at h2
    exact hε.ne h2
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.1 (hG p hp) (G p - c) (sub_pos.2 hc)
  refine ⟨min δ ε, lt_min hδ hε, fun x hx hxS hd h0 => ?_⟩
  have h0ε : dist (x 0) p < ε := h0.trans_le (min_le_right _ _)
  have hG0 : c < G (x 0) := by
    have h := hnear (hxS 0 le_rfl) (h0.trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1]
  have hdist : ContinuousOn (fun t => dist (x t) p) (Ici 0) := hdc.comp_continuousOn hx
  have hGx : ContinuousOn (fun t => G (x t)) (Ici 0) := fun t ht => (hd t ht).continuousWithinAt
  -- `G` increases as long as the path is in the ball
  have hmono : ∀ T, 0 ≤ T → (∀ t ∈ Ico 0 T, dist (x t) p ≤ ε) →
      MonotoneOn (fun t => G (x t)) (Icc 0 T) := fun T _ hin => by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (hGx.mono Icc_subset_Ici_self) (f' := fun t => D (x t)) (fun t ht => ?_) fun t ht => ?_
    all_goals rw [interior_Icc] at ht
    · rw [interior_Icc]
      exact (hd t ht.1.le).mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)
    · exact hD0 _ (hxS t ht.1.le) (hin t (Ioo_subset_Ico_self ht))
  have hstay : ∀ t, 0 ≤ t → dist (x t) p < ε := by
    intro t ht
    by_contra hcon
    set A := Icc 0 t ∩ (fun s => dist (x s) p) ⁻¹' Ici ε with hA
    have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
      ((hdist.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
    have hAne : A.Nonempty := ⟨t, right_mem_Icc.2 ht, not_lt.1 hcon⟩
    obtain ⟨T, hTA, hT⟩ := hAc.exists_isLeast hAne
    have hT0 : 0 ≤ T := hTA.1.1
    have hbefore : ∀ s ∈ Ico 0 T, dist (x s) p ≤ ε := fun s hs => le_of_not_gt fun h =>
      hs.2.not_ge (hT ⟨⟨hs.1, hs.2.le.trans hTA.1.2⟩, mem_Ici.2 h.le⟩)
    have hTε : dist (x T) p = ε := by
      obtain ⟨s, hs, hse⟩ := intermediate_value_Icc hT0 (hdist.mono Icc_subset_Ici_self)
        ⟨h0ε.le, mem_Ici.1 hTA.2⟩
      have hsA : s ∈ A := ⟨⟨hs.1, hs.2.trans hTA.1.2⟩, mem_Ici.2 (ge_of_eq hse)⟩
      rwa [le_antisymm hs.2 (hT hsA)] at hse
    have h1 := hmono T hT0 hbefore (left_mem_Icc.2 hT0) (right_mem_Icc.2 hT0) hT0
    exact (hG0.trans_le h1).not_ge (hsphere _ (hxS T hT0) hTε)
  refine ⟨hstay, ?_⟩
  -- the path stays in the compact set `S ∩ {y | dist y p ≤ ε}`
  have hBc : IsCompact (S ∩ {y | dist y p ≤ ε}) := hS.inter_right (isClosed_le hdc continuous_const)
  exact tendsto_of_strict_maximum hBc (hG.mono inter_subset_left) (hD.mono inter_subset_left)
    (fun y hy h => hmax y hy.1 hy.2 h) (fun y hy => hD0 y hy.1 hy.2)
    (fun y hy h => hDpos y hy.1 hy.2 h) (fun t ht => ⟨hxS t ht, (hstay t ht).le⟩) hd

end PhysicsMath.Mathematics
