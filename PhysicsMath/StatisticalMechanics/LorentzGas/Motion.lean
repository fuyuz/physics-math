module

public import PhysicsMath.Mathematics.PiecewiseAffinePath
public import PhysicsMath.StatisticalMechanics.LorentzGas.Postulates

/-!
# Consequences of the equations of motion

## Physical assumptions
Those of `Postulates.lean`: a particle among fixed hard spheres (`IsBilliardMotion`).

## Main results
- `IsBilliardMotion.continuousOn`: the particle does not jump
- `IsBilliardMotion.reflection`: the law of reflection `v' = v - 2 (v·n) n`
- `IsBilliardMotion.radiusSq_velocity`: the speed is conserved
- `IsBilliardMotion.reverse`: **the motion is reversible**
- `IsBilliardMotion.shift`: the motion after a time `s` is again a motion

## References
- G. Gallavotti, *Divergences and the approach to equilibrium in the Lorentz and the wind-tree
  models*, Phys. Rev. **185** (1969) 308
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.LorentzGas

variable {ε T : ℝ} {C : Set Space3} {x v : ℝ → Space3} {t : ℝ} {w w' : Space3}

/-- **After a contact the particle does not move towards the centre**: it moves on for a while
without entering the ball. -/
theorem IsBilliardMotion.leaves (h : IsBilliardMotion ε C T x v) :
    ∀ t ∈ Ioc 0 T, ∀ c ∈ C, radiusSq (x t - c) = ε ^ 2 → 0 ≤ (x t - c) ⬝ᵥ v t := by
  intro t ht c hcC hc
  rcases ht.2.eq_or_lt with rfl | htT
  · exact h.leaves_end ht.1 c hcC hc
  refine dotProduct_nonneg_of_eventually_radiusSq_le ?_
  have h1 : ∀ᶠ s in 𝓝[>] t, x s = x t + (s - t) • v t :=
    ((h.free_after t ⟨ht.1.le, htT⟩).filter_mono (nhdsWithin_mono t Ioi_subset_Ici_self)).mono
      fun s hs => hs.2
  have h2 : ∀ᶠ s in 𝓝[>] t, s ∈ Icc 0 T :=
    mem_of_superset (Ioo_mem_nhdsGT htT) fun s hs => ⟨(ht.1.trans hs.1).le, hs.2.le⟩
  have hshift : Tendsto (fun τ : ℝ => t + τ) (𝓝[>] 0) (𝓝[>] t) := by
    simp [Tendsto, map_add_left_nhdsGT]
  filter_upwards [hshift.eventually (h1.and h2)] with τ hτ
  have h3 := h.outside _ hτ.2 c hcC
  rw [hτ.1, add_sub_cancel_left, ← hc] at h3
  refine h3.trans_eq (congrArg radiusSq ?_)
  abel

/-- **The particle does not jump**: it moves on straight lines before and after every time. -/
theorem IsBilliardMotion.continuousOn (h : IsBilliardMotion ε C T x v) :
    ContinuousOn x (Icc 0 T) :=
  continuousOn_of_affine_sides
    (fun t ht => ⟨v t, (h.free_after t ht).mono fun _ hs => hs.2⟩) fun t ht =>
      (h.free_before t ht).imp fun _ hw => hw.mono fun _ hs => hs.2

theorem IsIncomingVelocity.unique (h : IsIncomingVelocity x v t w)
    (h' : IsIncomingVelocity x v t w') : w = w' := by
  obtain ⟨s, hs⟩ := (h.and h').exists
  exact hs.1.1.symm.trans hs.2.1

/-- A particle that arrives at a sphere moves towards it. -/
theorem IsBilliardMotion.incoming_dotProduct_nonpos (h : IsBilliardMotion ε C T x v)
    (ht : t ∈ Ioc 0 T) (hw : IsIncomingVelocity x v t w) {c : Space3} (hc : c ∈ C)
    (hct : radiusSq (x t - c) = ε ^ 2) : (x t - c) ⬝ᵥ w ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have hwpos : 0 < radiusSq w := by
    refine radiusSq_pos fun h0 => ?_
    rw [h0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  set δ := (x t - c) ⬝ᵥ w / radiusSq w with hδ
  have hδ0 : 0 < δ := div_pos hpos hwpos
  have h1 : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo (max 0 (t - δ)) t := by
    refine Ioo_mem_nhdsLT (max_lt ht.1 (by linarith))
  obtain ⟨s, ⟨-, hsx⟩, hs⟩ := (hw.and h1).exists
  have hs0 : 0 < s := (le_max_left _ _).trans_lt hs.1
  have hsδ : t - δ < s := (le_max_right _ _).trans_lt hs.1
  have hout := h.outside s ⟨hs0.le, hs.2.le.trans ht.2⟩ c hc
  have hexp : radiusSq (x s - c)
      = radiusSq (x t - c) + 2 * (s - t) * ((x t - c) ⬝ᵥ w) + (s - t) ^ 2 * radiusSq w := by
    rw [hsx, show x t + (s - t) • w - c = (x t - c) + (s - t) • w by abel]
    simp only [radiusSq_eq_dotProduct_self, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm w (x t - c)]
    ring
  have hδw : δ * radiusSq w = (x t - c) ⬝ᵥ w := by
    rw [hδ, div_mul_cancel₀ _ hwpos.ne']
  rw [hexp, hct] at hout
  have h2 : 0 < t - s := by linarith [hs.2]
  have h3 : t - s < 2 * δ := by linarith
  have h4 : (t - s) * radiusSq w < 2 * ((x t - c) ⬝ᵥ w) := by
    have := mul_lt_mul_of_pos_right h3 hwpos
    linear_combination this + 2 * hδw
  have h5 := mul_lt_mul_of_pos_left h4 h2
  nlinarith

/-- **The law of reflection**: at a collision with one sphere with the unit normal `n` the velocity
changes from `w` to `w - 2 (w·n) n`. -/
theorem IsBilliardMotion.reflection (h : IsBilliardMotion ε C T x v) (hε : 0 < ε)
    (ht : t ∈ Ioc 0 T) (hw : IsIncomingVelocity x v t w) {c : Space3} (hc : c ∈ C)
    (hct : radiusSq (x t - c) = ε ^ 2)
    (hone : ∀ c' ∈ C, radiusSq (x t - c') = ε ^ 2 → c' = c) :
    v t = reflect (ε⁻¹ • (x t - c)) w := by
  obtain ⟨κ, hκ⟩ := h.momentum_transfer t ht w hw c hc hct hone
  set d := x t - c with hd
  have hv : v t = w + κ • d := by rw [← hκ]; abel
  have hdd : d ⬝ᵥ d = ε ^ 2 := by rw [← radiusSq_eq_dotProduct_self, hct]
  have henergy := h.energy t ht w hw
  rw [hv] at henergy
  have hquad : κ * (2 * (w ⬝ᵥ d) + κ * ε ^ 2) = 0 := by
    have : radiusSq (w + κ • d) = radiusSq w + κ * (2 * (w ⬝ᵥ d) + κ * ε ^ 2) := by
      simp only [radiusSq_eq_dotProduct_self, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, dotProduct_comm d w, hdd]
      ring
    rw [this] at henergy
    linarith
  have hκ' : κ * ε ^ 2 = -(2 * (w ⬝ᵥ d)) := by
    rcases mul_eq_zero.1 hquad with h0 | h0
    · have hin := h.incoming_dotProduct_nonpos ht hw hc hct
      have hout := h.leaves t ht c hc hct
      rw [← hd] at hin hout
      rw [hv, h0, zero_smul, add_zero] at hout
      have : w ⬝ᵥ d = 0 := by
        rw [dotProduct_comm]
        exact le_antisymm hin hout
      rw [h0, this]
      ring
    · linarith
  have hκ'' : κ = -(2 * (w ⬝ᵥ (ε⁻¹ • d))) * ε⁻¹ := by
    rw [dotProduct_smul, smul_eq_mul]
    field_simp
    linear_combination hκ'
  rw [hv, reflect, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  rw [hκ'']
  ring

theorem IsBilliardMotion.shift (h : IsBilliardMotion ε C T x v) {s : ℝ} (hs : 0 ≤ s) :
    IsBilliardMotion ε C (T - s) (fun t => x (s + t)) (fun t => v (s + t)) := by
  have hmaps : MapsTo (fun t => s + t) (Icc 0 (T - s)) (Icc 0 T) := fun t ht =>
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
  have hIoc : ∀ t ∈ Ioc 0 (T - s), s + t ∈ Ioc 0 T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun t ht => h.outside _ (hmaps ht),
    fun t ht => ?_, fun t ht => ?_, fun t ht w hw => h.velocity_of_no_contact _ (hIoc t ht) w
      (hin t w hw), fun t ht w hw => h.momentum_transfer _ (hIoc t ht) w (hin t w hw),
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

/-- **The kinetic energy is conserved** along the whole motion. -/
theorem IsBilliardMotion.radiusSq_velocity (h : IsBilliardMotion ε C T x v)
    (ht : t ∈ Icc 0 T) : radiusSq (v t) = radiusSq (v 0) := by
  set s : Set ℝ := {t | radiusSq (v t) = radiusSq (v 0)} with hs
  suffices Icc 0 T ⊆ s from this ht
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2
  by_contra hbad
  set B := Icc 0 T \ s with hB
  have hne : B.Nonempty := by
    obtain ⟨r, hr, hr'⟩ := not_subset.1 hbad
    exact ⟨r, hr, hr'⟩
  have hbdd : BddBelow B := ⟨0, fun r hr => hr.1.1⟩
  set b := sInf B with hb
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
      rfl
    · have hmem : b ∈ Ioc 0 T := ⟨h0, hbT⟩
      obtain ⟨w, hw⟩ := h.free_before b hmem
      obtain ⟨r, hr, hr'⟩ := (hw.and (Ioo_mem_nhdsLT h0)).exists
      have h1 := hbefore r hr'.1.le hr'.2
      rw [hs, mem_ofPred_eq, hr.1] at h1
      exact (h.energy b hmem w hw).trans h1
  rcases hbT.eq_or_lt with hbT' | hbT'
  · obtain ⟨r, hr⟩ := hne
    have : r < b := by
      refine (hr.1.2.trans_eq hbT'.symm).lt_of_ne fun h => hr.2 (h ▸ hbs)
    exact absurd (csInf_le hbdd hr) (not_le.2 this)
  · obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (h.free_after b ⟨hb0, hbT'⟩)
    obtain ⟨r, hr, hru⟩ := exists_lt_of_csInf_lt hne (show sInf B < u from hu)
    have hbr : b ≤ r := csInf_le hbdd hr
    refine hr.2 ?_
    rw [hs, mem_ofPred_eq, (hsub ⟨hbr, hru⟩).1]
    exact hbs

/-! ## Time reversal -/

open Classical in
/-- The velocity with which the particle arrives at the time `t > 0`; at `t ≤ 0` the initial
velocity. -/
noncomputable def incomingVelocity (x v : ℝ → Space3) (t : ℝ) : Space3 :=
  if h : 0 < t ∧ ∃ w, IsIncomingVelocity x v t w then h.2.choose else v 0

theorem incomingVelocity_eq (ht : 0 < t) (hw : IsIncomingVelocity x v t w) :
    incomingVelocity x v t = w := by
  have h : 0 < t ∧ ∃ w, IsIncomingVelocity x v t w := ⟨ht, w, hw⟩
  rw [incomingVelocity, dite_eq_left_of_eq_true (eq_true h)]
  exact h.2.choose_spec.unique hw

/-- On a piece of free flight just before `t` the arriving velocity is the one of that piece. -/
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

/-- **Reversibility**: a motion run backwards, with the velocities reversed, is again a motion.
(The particle is assumed not to touch a sphere at the initial time.) -/
theorem IsBilliardMotion.reverse (h : IsBilliardMotion ε C T x v)
    (h0 : ∀ c ∈ C, radiusSq (x 0 - c) ≠ ε ^ 2) :
    IsBilliardMotion ε C T (fun t => x (T - t)) (fun t => -incomingVelocity x v (T - t)) := by
  have hmaps : MapsTo (fun t => T - t) (Icc 0 T) (Icc 0 T) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hflip : ∀ t : ℝ, Tendsto (fun r => T - r) (𝓝[≥] t) (𝓝[≤] (T - t)) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto t).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : t ≤ r) => show T - r ≤ T - t by linarith)
  have hflip' : ∀ t : ℝ, Tendsto (fun r => T - r) (𝓝[<] t) (𝓝[>] (T - t)) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto t).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : r < t) => show T - t < T - r by
        linarith)
  -- the velocity with which the reversed particle arrives
  have hin : ∀ t ∈ Ioc 0 T,
      IsIncomingVelocity (fun t => x (T - t)) (fun t => -incomingVelocity x v (T - t)) t
        (-v (T - t)) := by
    intro t ht
    have ht' : T - t ∈ Ico 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (h.free_after _ ht')
    have hev : ∀ᶠ r in 𝓝[>] (T - t),
        incomingVelocity x v r = v (T - t) ∧ x r = x (T - t) + (r - (T - t)) • v (T - t) := by
      refine mem_of_superset (Ioo_mem_nhdsGT (show T - t < u from hu)) fun r hr => ?_
      have hr' := hsub ⟨hr.1.le, hr.2⟩
      refine ⟨incomingVelocity_eq (ht'.1.trans_lt hr.1) ?_, hr'.2⟩
      refine mem_of_superset (Ioo_mem_nhdsLT hr.1) fun q hq => ?_
      have hq' := hsub ⟨hq.1.le, hq.2.trans hr.2⟩
      refine ⟨hq'.1, ?_⟩
      rw [hq'.2, hr'.2, add_assoc, ← add_smul]
      congr 2
      ring
    refine ((hflip' t).eventually hev).mono fun r hr => ⟨congrArg Neg.neg hr.1, hr.2.trans ?_⟩
    rw [smul_neg, ← neg_smul]
    congr 2
    ring
  -- the two velocities of the original motion at the corresponding time
  have horig : ∀ t ∈ Ioc 0 T, 0 < T - t →
      IsIncomingVelocity x v (T - t) (incomingVelocity x v (T - t)) := by
    intro t ht hs
    have hmem : T - t ∈ Ioc 0 T := ⟨hs, by linarith [ht.1]⟩
    obtain ⟨w, hw⟩ := h.free_before _ hmem
    rwa [incomingVelocity_eq hs hw]
  have hzero : incomingVelocity x v 0 = v 0 := by
    rw [incomingVelocity, dite_eq_right_of_eq_false (eq_false fun h => lt_irrefl 0 h.1)]
  have hcases : ∀ t ∈ Ioc 0 T, T - t = 0 ∨ T - t ∈ Ioc 0 T := by
    intro t ht
    rcases (show 0 ≤ T - t by linarith [ht.2]).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, by linarith [ht.1]⟩
  refine ⟨fun t ht => h.outside _ (hmaps ht),
    fun t ht => ?_, fun t ht => ⟨_, hin t ht⟩, fun t ht w hw hfree => ?_,
    fun t ht w hw c hc hct hone => ?_, fun t ht w hw => ?_, fun _ c hc hct => ?_⟩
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
    rcases hcases t ht with hs | hs
    · rw [hs, hzero]
    · exact (h.velocity_of_no_contact _ hs _ (horig t ht hs.1) hfree).symm
  · obtain rfl := hw.unique (hin t ht)
    rcases hcases t ht with hs | hs
    · exact absurd (hs ▸ hct) (h0 c hc)
    · obtain ⟨κ, hκ⟩ := h.momentum_transfer _ hs _ (horig t ht hs.1) c hc hct hone
      refine ⟨κ, ?_⟩
      rw [neg_sub_neg]
      exact hκ
  · obtain rfl := hw.unique (hin t ht)
    have hneg : ∀ u : Space3, radiusSq (-u) = radiusSq u := fun u => by
      simp only [radiusSq_eq_dotProduct_self, neg_dotProduct_neg]
    rw [hneg, hneg]
    rcases hcases t ht with hs | hs
    · rw [hs, hzero]
    · exact (h.energy _ hs _ (horig t ht hs.1)).symm
  · -- at the end the reversed particle is where it started, where it touches nothing
    exact absurd (by rwa [sub_self] at hct) (h0 c hc)

end PhysicsMath.StatisticalMechanics.LorentzGas
