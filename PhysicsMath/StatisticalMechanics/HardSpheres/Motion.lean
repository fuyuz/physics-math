module

public import PhysicsMath.StatisticalMechanics.HardSpheres.Conservation

/-!
# Uniqueness, joining and reversal of hard sphere motions

The collision law and the conservation laws are in `Conservation.lean`.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main results
- `IsHardSphereMotion.unique`: a motion with contacts between two spheres only is determined by
  its initial state
- `IsHardSphereMotion.reverse`: **the motion is reversible**
- `IsHardSphereMotion.shift`, `IsHardSphereMotion.glue`, `IsHardSphereMotion.comp_perm`

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.KineticTheory
open scoped Topology Matrix

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε T t : ℝ} {x v x' v' : ℝ → Fin N → Space3} {w w' y : Fin N → Space3}
  {i j k : Fin N}

/-! ## Uniqueness -/

/-- **A motion with contacts between two spheres only is the only motion with its initial
state.** -/
theorem IsHardSphereMotion.unique (h : IsHardSphereMotion ε T x v)
    (h' : IsHardSphereMotion ε T x' v') (hε : 0 < ε)
    (hb : ∀ t ∈ Icc 0 T, HasBinaryContacts ε (x t)) (hx : x' 0 = x 0) (hv : v' 0 = v 0)
    (ht : t ∈ Icc 0 T) : x' t = x t ∧ v' t = v t := by
  set s : Set ℝ := {t | x' t = x t ∧ v' t = v t} with hs
  suffices Icc 0 T ⊆ s from this ht
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2
  by_contra hbad
  set B := Icc 0 T \ s with hB
  have hne : B.Nonempty := by
    obtain ⟨r, hr, hr'⟩ := not_subset.1 hbad
    exact ⟨r, hr, hr'⟩
  have hbdd : BddBelow B := ⟨0, fun r hr => hr.1.1⟩
  set b := sInf B with hbB
  have hb0 : 0 ≤ b := le_csInf hne fun r hr => hr.1.1
  have hbT : b ≤ T := by
    obtain ⟨r, hr⟩ := hne
    exact (csInf_le hbdd hr).trans hr.1.2
  have hbefore : ∀ r, 0 ≤ r → r < b → r ∈ s := by
    intro r hr0 hrb
    by_contra hr
    exact absurd (csInf_le hbdd ⟨⟨hr0, hrb.le.trans hbT⟩, hr⟩) (not_le.2 hrb)
  have hbs : b ∈ s := by
    rcases hb0.eq_or_lt with h0 | h0
    · rw [← h0]
      exact ⟨hx, hv⟩
    have hmem : b ∈ Ioc 0 T := ⟨h0, hbT⟩
    obtain ⟨w, hw⟩ := h.free_before b hmem
    obtain ⟨w', hw'⟩ := h'.free_before b hmem
    obtain ⟨r, ⟨hr, hr2⟩, hr'⟩ := ((hw.and hw').and (Ioo_mem_nhdsLT h0)).exists
    have h1 : x' r = x r ∧ v' r = v r := hbefore r hr'.1.le hr'.2
    have hww : w' = w := by rw [← hr2.1, ← hr.1]; exact h1.2
    rw [hww] at hw' hr2
    have hxb : x' b = x b := by
      have := h1.1
      rw [hr.2, hr2.2] at this
      exact add_right_cancel this
    have hbin := hb b ⟨hb0, hbT⟩
    refine ⟨hxb, funext fun i => ?_⟩
    by_cases hi : ∃ j, InContact ε (x b) i j
    · obtain ⟨j, hj⟩ := hi
      have h2 := h.collision hε hmem hw (hbin.isBinaryContact hj)
      have h3 := h'.collision (i := i) (j := j) hε hmem hw' (hxb ▸ hbin.isBinaryContact hj)
      rw [hxb, ← h2] at h3
      exact (Prod.mk.inj h3).1
    · rw [h.velocity_of_no_contact b hmem w hw i (not_exists.1 hi),
        h'.velocity_of_no_contact b hmem w hw' i (hxb ▸ not_exists.1 hi)]
  rcases hbT.eq_or_lt with hbT' | hbT'
  · obtain ⟨r, hr⟩ := hne
    have : r < b := by
      refine (hr.1.2.trans_eq hbT'.symm).lt_of_ne fun h => hr.2 (h ▸ hbs)
    exact absurd (csInf_le hbdd hr) (not_le.2 this)
  · obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      ((h.free_after b ⟨hb0, hbT'⟩).and (h'.free_after b ⟨hb0, hbT'⟩))
    obtain ⟨r, hr, hru⟩ := exists_lt_of_csInf_lt hne (show sInf B < u from hu)
    have hbr : b ≤ r := csInf_le hbdd hr
    refine hr.2 ?_
    have h1 := hsub ⟨hbr, hru⟩
    refine ⟨?_, ?_⟩
    · rw [h1.1.2, h1.2.2, hbs.1, hbs.2]
    · rw [h1.1.1, h1.2.1, hbs.2]

/-! ## Exchanging the spheres -/

/-- Numbering the spheres differently gives a motion again. -/
theorem IsHardSphereMotion.comp_perm (h : IsHardSphereMotion ε T x v) (σ : Equiv.Perm (Fin N)) :
    IsHardSphereMotion ε T (fun t => x t ∘ σ) (fun t => v t ∘ σ) := by
  have hin : ∀ t w, IsIncomingVelocity (fun t => x t ∘ σ) (fun t => v t ∘ σ) t w →
      IsIncomingVelocity x v t (w ∘ σ.symm) := by
    intro t w hw
    refine hw.mono fun s hs => ⟨?_, ?_⟩
    · funext i
      simpa using congrFun hs.1 (σ.symm i)
    · funext i
      simpa using congrFun hs.2 (σ.symm i)
  have hc : ∀ (y : Fin N → Space3) i j, InContact ε (y ∘ σ) i j ↔ InContact ε y (σ i) (σ j) :=
    fun y i j => and_congr σ.injective.ne_iff.symm Iff.rfl
  have hbc : ∀ (y : Fin N → Space3) i j, IsBinaryContact ε (y ∘ σ) i j →
      IsBinaryContact ε y (σ i) (σ j) := by
    intro y i j hb
    refine ⟨(hc y i j).1 hb.1, fun k hki hkj => ?_⟩
    obtain ⟨k, rfl⟩ := σ.surjective k
    have h := hb.2 k (fun h => hki (congrArg σ h)) (fun h => hkj (congrArg σ h))
    exact ⟨mt (hc y i k).2 h.1, mt (hc y j k).2 h.2⟩
  have hsum : ∀ f : Fin N → Space3, ∑ i, f (σ i) = ∑ i, f i := fun f => Equiv.sum_comp σ f
  have hsum' : ∀ f : Fin N → ℝ, ∑ i, f (σ i) = ∑ i, f i := fun f => Equiv.sum_comp σ f
  have hw' : ∀ (w : Fin N → Space3) i, (w ∘ σ.symm) (σ i) = w i := fun w i => by simp
  refine ⟨fun t ht i j hij => h.outside t ht _ _ (σ.injective.ne hij), fun t ht => ?_,
    fun t ht => ?_, fun t ht w hw i hi => ?_, fun t ht w hw i j hb => ?_,
    fun t ht w hw i j hb => ?_, fun t ht w hw => ?_, fun t ht w hw => ?_,
    fun hT i j hb => h.leaves_end hT _ _ ((hc _ i j).1 hb)⟩
  · exact (h.free_after t ht).mono fun s hs =>
      ⟨congrArg (fun f => f ∘ σ) hs.1, congrArg (fun f => f ∘ σ) hs.2⟩
  · obtain ⟨w, hw⟩ := h.free_before t ht
    exact ⟨w ∘ σ, hw.mono fun s hs =>
      ⟨congrArg (fun f => f ∘ σ) hs.1, congrArg (fun f => f ∘ σ) hs.2⟩⟩
  · have := h.velocity_of_no_contact t ht _ (hin t w hw) (σ i) (fun j => by
      obtain ⟨j, rfl⟩ := σ.surjective j
      exact mt (hc _ i j).2 (hi j))
    rwa [hw'] at this
  · obtain ⟨κ, h1, h2⟩ := h.momentum_transfer t ht _ (hin t w hw) _ _ (hbc _ i j hb)
    rw [hw'] at h1 h2
    exact ⟨κ, h1, h2⟩
  · have := h.pair_energy t ht _ (hin t w hw) _ _ (hbc _ i j hb)
    rwa [hw', hw'] at this
  · have := h.momentum t ht _ (hin t w hw)
    rw [← hsum (v t), ← hsum (w ∘ σ.symm)] at this
    simpa using this
  · have := h.energy t ht _ (hin t w hw)
    rw [← hsum' fun i => radiusSq (v t i),
      ← hsum' fun i => radiusSq ((w ∘ σ.symm) i)] at this
    simpa using this

/-! ## Shifting and joining -/

/-- A part of a motion, with the clock started anew, is a motion. -/
theorem IsHardSphereMotion.shift (h : IsHardSphereMotion ε T x v) {s S : ℝ} (hs : 0 ≤ s)
    (hS : s + S ≤ T) :
    IsHardSphereMotion ε S (fun t => x (s + t)) (fun t => v (s + t)) := by
  have hmaps : MapsTo (fun t => s + t) (Icc 0 S) (Icc 0 T) := fun t ht =>
    ⟨add_nonneg hs ht.1, by linarith [ht.2]⟩
  have hge : ∀ t : ℝ, Tendsto (fun r => s + r) (𝓝[≥] t) (𝓝[≥] (s + t)) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const_add s).tendsto t |>.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : t ≤ r) => show s + t ≤ s + r by linarith)
  have hlt : ∀ t : ℝ, Tendsto (fun r => s + r) (𝓝[<] t) (𝓝[<] (s + t)) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const_add s).tendsto t |>.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : r < t) => show s + r < s + t by linarith)
  have hsub : ∀ t : ℝ, Tendsto (fun r => r - s) (𝓝[<] (s + t)) (𝓝[<] t) := fun t => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun r (hr : r < s + t) => show r - s < t by linarith)
    have := (by fun_prop : Continuous fun r : ℝ => r - s).tendsto (s + t)
    rw [add_sub_cancel_left] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hin : ∀ t w, IsIncomingVelocity (fun t => x (s + t)) (fun t => v (s + t)) t w →
      IsIncomingVelocity x v (s + t) w := by
    intro t w hw
    refine ((hsub t).eventually hw).mono fun r hr => ?_
    simp only [add_sub_cancel] at hr
    refine ⟨hr.1, hr.2.trans ?_⟩
    congr 2
    ring
  have hIoc : ∀ t ∈ Ioc 0 S, s + t ∈ Ioc 0 T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun t ht => h.outside _ (hmaps ht),
    fun t ht => ?_, fun t ht => ?_,
    fun t ht w hw => h.velocity_of_no_contact _ (hIoc t ht) w (hin t w hw),
    fun t ht w hw => h.momentum_transfer _ (hIoc t ht) w (hin t w hw),
    fun t ht w hw => h.pair_energy _ (hIoc t ht) w (hin t w hw),
    fun t ht w hw => h.momentum _ (hIoc t ht) w (hin t w hw),
    fun t ht w hw => h.energy _ (hIoc t ht) w (hin t w hw),
      fun hS => h.leaves _ (hIoc _ ⟨hS, le_rfl⟩)⟩
  · have ht' : s + t ∈ Ico 0 T := ⟨add_nonneg hs ht.1, by linarith [ht.2]⟩
    refine ((hge t).eventually (h.free_after _ ht')).mono fun r hr => ⟨hr.1, hr.2.trans ?_⟩
    congr 2
    ring
  · obtain ⟨w, hw⟩ := h.free_before _ (hIoc t ht)
    refine ⟨w, ((hlt t).eventually hw).mono fun r hr => ⟨hr.1, hr.2.trans ?_⟩⟩
    congr 2
    ring

/-- **Two motions that follow one another** make one motion. -/
theorem IsHardSphereMotion.glue {a b : ℝ} {x₁ v₁ x₂ v₂ : ℝ → Fin N → Space3}
    (h₁ : IsHardSphereMotion ε a x₁ v₁) (h₂ : IsHardSphereMotion ε b x₂ v₂)
    (hx : x₂ 0 = x₁ a) (hv : v₂ 0 = v₁ a) :
    IsHardSphereMotion ε (a + b) (fun t => if t ≤ a then x₁ t else x₂ (t - a))
      (fun t => if t ≤ a then v₁ t else v₂ (t - a)) := by
  set x : ℝ → Fin N → Space3 := fun t => if t ≤ a then x₁ t else x₂ (t - a) with hxdef
  set v : ℝ → Fin N → Space3 := fun t => if t ≤ a then v₁ t else v₂ (t - a) with hvdef
  have hxl : ∀ t ≤ a, x t = x₁ t := fun t ht => ite_eq_left ht
  have hvl : ∀ t ≤ a, v t = v₁ t := fun t ht => ite_eq_left ht
  have hxr : ∀ t, a ≤ t → x t = x₂ (t - a) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [hxl _ le_rfl, sub_self, hx]
    · exact ite_eq_right (not_le.2 ht)
  have hvr : ∀ t, a ≤ t → v t = v₂ (t - a) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [hvl _ le_rfl, sub_self, hv]
    · exact ite_eq_right (not_le.2 ht)
  have hsub : ∀ t, a < t → Tendsto (fun r => r - a) (𝓝[<] t) (𝓝[<] (t - a)) := fun t _ =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : r < t) => show r - a < t - a by linarith)
  have hge : ∀ t : ℝ, Tendsto (fun r => r - a) (𝓝[≥] t) (𝓝[≥] (t - a)) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : t ≤ r) => show t - a ≤ r - a by linarith)
  -- the incoming velocity is that of the part before
  have hinl : ∀ t ≤ a, ∀ w, IsIncomingVelocity x v t w → IsIncomingVelocity x₁ v₁ t w := by
    intro t ht w hw
    refine (hw.and eventually_mem_nhdsWithin).mono fun r hr => ?_
    have hr' : r ≤ a := (show r < t from hr.2).le.trans ht
    rw [← hvl r hr', ← hxl r hr', ← hxl t ht]
    exact hr.1
  have hinr : ∀ t, a < t → ∀ w, IsIncomingVelocity x v t w →
      IsIncomingVelocity x₂ v₂ (t - a) w := by
    intro t ht w hw
    have hback : Tendsto (fun r => r + a) (𝓝[<] (t - a)) (𝓝[<] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_mem_nhdsWithin.mono fun r (hr : r < t - a) => show r + a < t by linarith)
      have := (continuous_add_const a).tendsto (t - a)
      rw [sub_add_cancel] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ r in 𝓝[<] (t - a), 0 < r :=
      mem_of_superset (Ioo_mem_nhdsLT (sub_pos.2 ht)) fun r hr => hr.1
    refine ((hback.eventually hw).and hpos).mono fun r hr => ?_
    have hr' : a ≤ r + a := by linarith [hr.2]
    have h1 := hr.1.1
    have h2 := hr.1.2
    rw [hvr _ hr', add_sub_cancel_right] at h1
    rw [hxr _ hr', add_sub_cancel_right, hxr t ht.le] at h2
    refine ⟨h1, h2.trans ?_⟩
    congr 2
    ring
  have hIocl : ∀ t ∈ Ioc 0 (a + b), t ≤ a → t ∈ Ioc 0 a := fun t ht h => ⟨ht.1, h⟩
  have hIocr : ∀ t ∈ Ioc 0 (a + b), a < t → t - a ∈ Ioc 0 b := fun t ht h =>
    ⟨sub_pos.2 h, by linarith [ht.2]⟩
  -- a property at the time of a collision follows from the part that contains it
  have hat : ∀ P : (Fin N → Space3) → (Fin N → Space3) → (Fin N → Space3) → Prop,
      (∀ t ∈ Ioc 0 a, ∀ w, IsIncomingVelocity x₁ v₁ t w → P (x₁ t) (v₁ t) w) →
      (∀ t ∈ Ioc 0 b, ∀ w, IsIncomingVelocity x₂ v₂ t w → P (x₂ t) (v₂ t) w) →
      ∀ t ∈ Ioc 0 (a + b), ∀ w, IsIncomingVelocity x v t w → P (x t) (v t) w := by
    intro P hP₁ hP₂ t ht w hw
    by_cases hta : t ≤ a
    · rw [hxl t hta, hvl t hta]
      exact hP₁ t (hIocl t ht hta) w (hinl t hta w hw)
    · have hta' := not_le.1 hta
      rw [hxr t hta'.le, hvr t hta'.le]
      exact hP₂ _ (hIocr t ht hta') w (hinr t hta' w hw)
  refine ⟨fun t ht i j hij => ?_, fun t ht => ?_, fun t ht => ?_,
    hat (fun y u w => ∀ i, (∀ j, ¬InContact ε y i j) → u i = w i)
      h₁.velocity_of_no_contact h₂.velocity_of_no_contact,
    hat (fun y u w => ∀ i j, IsBinaryContact ε y i j →
        ∃ κ : ℝ, u i - w i = κ • (y i - y j) ∧ u j - w j = -(κ • (y i - y j)))
      h₁.momentum_transfer h₂.momentum_transfer,
    hat (fun y u w => ∀ i j, IsBinaryContact ε y i j →
        radiusSq (u i) + radiusSq (u j) = radiusSq (w i) + radiusSq (w j))
      h₁.pair_energy h₂.pair_energy,
    hat (fun _ u w => ∑ i, u i = ∑ i, w i) h₁.momentum h₂.momentum,
    hat (fun _ u w => ∑ i, radiusSq (u i) = ∑ i, radiusSq (w i)) h₁.energy h₂.energy,
    fun hab i j hc => ?_⟩
  · by_cases hta : t ≤ a
    · rw [hxl t hta]
      exact h₁.outside t ⟨ht.1, hta⟩ i j hij
    · have hta' := (not_le.1 hta).le
      rw [hxr t hta']
      exact h₂.outside _ ⟨sub_nonneg.2 hta', by linarith [ht.2]⟩ i j hij
  · by_cases hta : t < a
    · have h := h₁.free_after t ⟨ht.1, hta⟩
      have hlt : ∀ᶠ r in 𝓝[≥] t, r < a := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hta)
      refine (h.and hlt).mono fun r hr => ?_
      rw [hvl r hr.2.le, hvl t hta.le, hxl r hr.2.le, hxl t hta.le]
      exact hr.1
    · have hta' := not_lt.1 hta
      have h := h₂.free_after (t - a) ⟨sub_nonneg.2 hta', by linarith [ht.2]⟩
      refine (((hge t).eventually h).and eventually_mem_nhdsWithin).mono fun r hr => ?_
      have hr' : a ≤ r := hta'.trans hr.2
      rw [hvr r hr', hvr t hta', hxr r hr', hxr t hta']
      refine ⟨hr.1.1, hr.1.2.trans ?_⟩
      congr 2
      ring
  · by_cases hta : t ≤ a
    · obtain ⟨w, hw⟩ := h₁.free_before t (hIocl t ht hta)
      refine ⟨w, (hw.and eventually_mem_nhdsWithin).mono fun r hr => ?_⟩
      have hr' : r ≤ a := (show r < t from hr.2).le.trans hta
      rw [hvl r hr', hxl r hr', hxl t hta]
      exact hr.1
    · have hta' := not_le.1 hta
      obtain ⟨w, hw⟩ := h₂.free_before _ (hIocr t ht hta')
      have har : ∀ᶠ r in 𝓝[<] t, a < r :=
        mem_of_superset (Ioo_mem_nhdsLT hta') fun r hr => hr.1
      refine ⟨w, (((hsub t hta').eventually hw).and har).mono fun r hr => ?_⟩
      rw [hvr r hr.2.le, hxr r hr.2.le, hxr t hta'.le]
      refine ⟨hr.1.1, hr.1.2.trans ?_⟩
      congr 2
      ring
  · have ht : a + b ∈ Ioc 0 (a + b) := ⟨hab, le_rfl⟩
    by_cases hta : a + b ≤ a
    · rw [hxl _ hta] at hc ⊢
      rw [hvl _ hta]
      exact h₁.leaves _ (hIocl _ ht hta) i j hc
    · have hta' := not_le.1 hta
      rw [hxr _ hta'.le] at hc ⊢
      rw [hvr _ hta'.le]
      exact h₂.leaves _ (hIocr _ ht hta') i j hc

/-! ## Time reversal -/

open Classical in
/-- The velocities with which the spheres arrive at the time `t > 0`; at `t ≤ 0` the initial
velocities. -/
noncomputable def incomingVelocity (x v : ℝ → Fin N → Space3) (t : ℝ) : Fin N → Space3 :=
  if h : 0 < t ∧ ∃ w, IsIncomingVelocity x v t w then h.2.choose else v 0

theorem incomingVelocity_eq (ht : 0 < t) (hw : IsIncomingVelocity x v t w) :
    incomingVelocity x v t = w := by
  have h : 0 < t ∧ ∃ w, IsIncomingVelocity x v t w := ⟨ht, w, hw⟩
  rw [incomingVelocity, dite_eq_left_of_eq_true (eq_true h)]
  exact h.2.choose_spec.unique hw

theorem incomingVelocity_zero : incomingVelocity x v 0 = v 0 := by
  rw [incomingVelocity, dite_eq_right_of_eq_false (eq_false fun h => lt_irrefl 0 h.1)]

/-- On a piece of free flight just before `t` the arriving velocities are those of that piece. -/
theorem eventually_incomingVelocity_before (ht : 0 < t) (hw : IsIncomingVelocity x v t w) :
    ∀ᶠ s in 𝓝[<] t, incomingVelocity x v s = w := by
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (inter_mem hw (Ioo_mem_nhdsLT ht))
  refine mem_of_superset (Ioo_mem_nhdsLT (show l < t from hl)) fun s hs => ?_
  have hs' := hsub hs
  refine incomingVelocity_eq hs'.2.1 ?_
  refine mem_of_superset (Ioo_mem_nhdsLT hs.1) fun r hr => ?_
  have hr' := hsub ⟨hr.1, hr.2.trans hs.2⟩
  refine ⟨hr'.1.1, ?_⟩
  rw [hr'.1.2, hs'.1.2, add_assoc, ← add_smul]
  congr 2
  ring

/-- On a piece of free flight from the time `t` on, the arriving velocities are those of that
piece. -/
theorem IsHardSphereMotion.eventually_incomingVelocity_after (h : IsHardSphereMotion ε T x v)
    (ht : t ∈ Ico 0 T) : ∀ᶠ r in 𝓝[>] t,
      incomingVelocity x v r = v t ∧ x r = x t + (r - t) • v t := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (h.free_after _ ht)
  refine mem_of_superset (Ioo_mem_nhdsGT (show t < u from hu)) fun r hr => ?_
  have hr' := hsub ⟨hr.1.le, hr.2⟩
  refine ⟨incomingVelocity_eq (ht.1.trans_lt hr.1) ?_, hr'.2⟩
  refine mem_of_superset (Ioo_mem_nhdsLT hr.1) fun q hq => ?_
  have hq' := hsub ⟨hq.1.le, hq.2.trans hr.2⟩
  refine ⟨hq'.1, ?_⟩
  rw [hq'.2, hr'.2, add_assoc, ← add_smul]
  congr 2
  ring

/-- **Reversibility**: a motion run backwards from the time `T`, with the velocities reversed, is
again a motion. It can be run back to the initial time if no spheres touch there. -/
theorem IsHardSphereMotion.reverse (h : IsHardSphereMotion ε T x v) {S : ℝ} (hST : S ≤ T)
    (h0 : S < T ∨ ∀ i j, ¬InContact ε (x 0) i j) :
    IsHardSphereMotion ε S (fun t => x (T - t)) (fun t => -incomingVelocity x v (T - t)) := by
  have hmaps : MapsTo (fun t => T - t) (Icc 0 S) (Icc 0 T) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hflip : ∀ t : ℝ, Tendsto (fun r => T - r) (𝓝[≥] t) (𝓝[≤] (T - t)) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto t).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : t ≤ r) => show T - r ≤ T - t by linarith)
  have hflip' : ∀ t : ℝ, Tendsto (fun r => T - r) (𝓝[<] t) (𝓝[>] (T - t)) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto t).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : r < t) => show T - t < T - r by linarith)
  -- the velocities with which the reversed spheres arrive
  have hin : ∀ t ∈ Ioc 0 S,
      IsIncomingVelocity (fun t => x (T - t)) (fun t => -incomingVelocity x v (T - t)) t
        (-v (T - t)) := by
    intro t ht
    have ht' : T - t ∈ Ico 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ((hflip' t).eventually (h.eventually_incomingVelocity_after ht')).mono
      fun r hr => ⟨congrArg Neg.neg hr.1, hr.2.trans ?_⟩
    rw [smul_neg, ← neg_smul]
    congr 2
    ring
  -- the two velocities of the original motion at the corresponding time
  have horig : ∀ t ∈ Ioc 0 S, 0 < T - t →
      IsIncomingVelocity x v (T - t) (incomingVelocity x v (T - t)) := by
    intro t ht hs
    have hmem : T - t ∈ Ioc 0 T := ⟨hs, by linarith [ht.1]⟩
    obtain ⟨w, hw⟩ := h.free_before _ hmem
    rwa [incomingVelocity_eq hs hw]
  have hcases : ∀ t ∈ Ioc 0 S,
      (T - t = 0 ∧ ∀ i j, ¬InContact ε (x (T - t)) i j) ∨ T - t ∈ Ioc 0 T := by
    intro t ht
    rcases (show 0 ≤ T - t by linarith [ht.2]).eq_or_lt with h | h
    · rcases h0 with h0 | h0
      · exact absurd h (by linarith [ht.2])
      · exact Or.inl ⟨h.symm, h ▸ h0⟩
    · exact Or.inr ⟨h, by linarith [ht.1]⟩
  have hneg : ∀ u : Space3, radiusSq (-u) = radiusSq u := fun u => by
    simp only [radiusSq_eq_dotProduct_self, neg_dotProduct_neg]
  refine ⟨fun t ht => h.outside _ (hmaps ht),
    fun t ht => ?_, fun t ht => ⟨_, hin t ht⟩, fun t ht w hw i hfree => ?_,
    fun t ht w hw i j hc => ?_, fun t ht w hw i j hc => ?_, fun t ht w hw => ?_,
    fun t ht w hw => ?_, fun hS i j hc => ?_⟩
  · have ht' : T - t ∈ Ioc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨w, hw⟩ := h.free_before _ ht'
    have hev : ∀ᶠ r in 𝓝[≤] (T - t),
        incomingVelocity x v r = w ∧ x r = x (T - t) + (r - (T - t)) • w := by
      rw [← insert_Iio, nhdsWithin_insert, eventually_sup]
      refine ⟨?_, (eventually_incomingVelocity_before ht'.1 hw).and (hw.mono fun r hr => hr.2)⟩
      rw [eventually_pure]
      exact ⟨incomingVelocity_eq ht'.1 hw, by simp⟩
    refine ((hflip t).eventually hev).mono fun r hr => ?_
    rw [incomingVelocity_eq ht'.1 hw]
    refine ⟨congrArg Neg.neg hr.1, hr.2.trans ?_⟩
    rw [smul_neg, ← neg_smul]
    congr 2
    ring
  · obtain rfl := hw.unique (hin t ht)
    refine congrArg Neg.neg ?_
    rcases hcases t ht with ⟨hs, -⟩ | hs
    · rw [hs, incomingVelocity_zero]
    · exact (h.velocity_of_no_contact _ hs _ (horig t ht hs.1) i hfree).symm
  · obtain rfl := hw.unique (hin t ht)
    rcases hcases t ht with ⟨-, hn⟩ | hs
    · exact absurd hc.1 (hn i j)
    · obtain ⟨κ, h1, h2⟩ := h.momentum_transfer _ hs _ (horig t ht hs.1) i j hc
      refine ⟨κ, ?_, ?_⟩
      · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
        exact h1
      · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
        exact h2
  · obtain rfl := hw.unique (hin t ht)
    simp only [Pi.neg_apply, hneg]
    rcases hcases t ht with ⟨hs, -⟩ | hs
    · rw [hs, incomingVelocity_zero]
    · exact (h.pair_energy _ hs _ (horig t ht hs.1) i j hc).symm
  · obtain rfl := hw.unique (hin t ht)
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    refine congrArg Neg.neg ?_
    rcases hcases t ht with ⟨hs, -⟩ | hs
    · rw [hs, incomingVelocity_zero]
    · exact (h.momentum _ hs _ (horig t ht hs.1)).symm
  · obtain rfl := hw.unique (hin t ht)
    simp only [Pi.neg_apply, hneg]
    rcases hcases t ht with ⟨hs, -⟩ | hs
    · rw [hs, incomingVelocity_zero]
    · exact (h.energy _ hs _ (horig t ht hs.1)).symm
  · have ht : S ∈ Ioc 0 S := ⟨hS, le_rfl⟩
    rcases hcases S ht with ⟨-, hn⟩ | hs
    · exact absurd hc (hn i j)
    · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub (incomingVelocity x v (T - S) i),
        dotProduct_neg, neg_nonneg]
      exact h.incoming_nonpos hs (horig S ht hs.1) hc

end PhysicsMath.StatisticalMechanics.HardSpheres
