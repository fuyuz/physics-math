module

public import PhysicsMath.StatisticalMechanics.HardSpheres.TwoPairs
public import PhysicsMath.Mathematics.OtherPair

/-!
# Counting the collisions step by step

The number of collisions of two spheres, and the bound for the collisions of one time step: unless
two pairs are close to contact or the two spheres only graze, there is at most one, and then the
motion in separate pairs has it too.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `collisionCount ε t i j E`: the number of collisions of `i` and `j` during `(0, t]`

## Main results
- `tsum_step_le`: the collisions of one step
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε t δ L h : ℝ} {i j a b : Fin N} {z w : State N}
  {x v : ℝ → Fin N → Space3} {E : Set (State N)}

/-! ## The motion near a single pair -/

/-- Until the spheres of a pair meet, they fly freely. -/
private theorem pairState_free {r : ℝ} {p q : Particle}
    (h : Hits ε (p.1 - q.1) (p.2 - q.2) → r ≤ hitTime ε (p.1 - q.1) (p.2 - q.2)) :
    (pairState ε r p q).1 = (drift r p).1 ∧ pairIn ε r p q = p.2 := by
  have h' : Hits ε (p - q).1 (p - q).2 → r ≤ hitTime ε (p - q).1 (p - q).2 := h
  have h1 : (billiard ε r (p - q)).1 = (p - q).1 + r • (p - q).2 := by
    rw [billiard_fst_eq]
    split
    · rename_i hh
      rw [max_eq_right (sub_nonpos.2 (h' hh)), zero_smul, add_zero]
    · rw [add_zero]
  have h2 : billiardIn ε r (p - q) = (p - q).2 := by
    unfold billiardIn
    exact ite_eq_right fun hh => (h' hh.1).not_gt hh.2
  constructor
  · have e : (pairState ε r p q).1
        = (1 / 2 : ℝ) • ((drift r (p + q)).1 + (billiard ε r (p - q)).1) := rfl
    rw [e, h1]
    simp only [drift, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    module
  · rw [pairIn, h2, Prod.snd_sub]
    module

/-- If only `i` and `j` are paired and they have not passed their contact, the matched motion is
free flight. -/
theorem matched_free {G : Fin N → Fin N → Bool} (hG : IsMatching G)
    (honly : ∀ a b, G a b = true → a = i ∧ b = j ∨ a = j ∧ b = i) {r : ℝ}
    (hr : Hits ε ((w i).1 - (w j).1) ((w i).2 - (w j).2) →
      r ≤ hitTime ε ((w i).1 - (w j).1) ((w i).2 - (w j).2)) :
    stateOf (fun k => (matchedFlow ε G r w k).1) (matchedIn ε G r w) = freeFlight r w := by
  have hr' : Hits ε ((w j).1 - (w i).1) ((w j).2 - (w i).2) →
      r ≤ hitTime ε ((w j).1 - (w i).1) ((w j).2 - (w i).2) := by
    rw [← neg_sub (w i).1, ← neg_sub (w i).2, hits_neg, hitTime_neg]
    exact hr
  funext k
  rcases unpaired_or_mate G k with hk | hk
  · rw [stateOf, matchedFlow_of_unpaired hk, matchedIn_of_unpaired hk]
    rfl
  set l := mate G k with hl
  have h1 := (hG.matchedFlow_eq (ε := ε) (t := r) (z := w) hk).1
  have h2 := (hG.matchedIn_eq (ε := ε) (t := r) (z := w) hk).1
  have h3 := pairState_free (ε := ε) (r := r) (p := w k) (q := w l) (by
    rcases honly _ _ hk with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      exact hr
    · rw [e1, e2]
      exact hr')
  rw [stateOf, h1, h2, h3.1, h3.2]
  rfl

/-! ## Counting the collisions -/

/-- The number of collisions of `i` and `j` during `(0, t]` that arrive in a configuration of
`E`. -/
noncomputable def collisionCount (ε t : ℝ) (i j : Fin N) (E : Set (State N)) (z : State N) :
    ℝ≥0∞ :=
  ∑' s : ↥(contactTimes ε i j z ∩ Ioc 0 t), E.indicator 1 (incomingState ε s z)

theorem measurable_collisionCount (ε t : ℝ) (i j : Fin N) (hE : MeasurableSet E) :
    Measurable (collisionCount ε t i j E) := by
  refine measurable_tsum_contactTimes ε i j
    (F := fun p : State N × ℝ => E.indicator 1 (incomingState ε p.2 p.1)) ?_ 0 t
  exact (measurable_one.indicator hE).comp
    (Measurable.comp (g := fun p : ℝ × State N => incomingState ε p.1 p.2)
      (f := fun p : State N × ℝ => (p.2, p.1)) (measurable_incomingState ε)
      (measurable_snd.prodMk measurable_fst))

/-- The states in which `i` and `j` would only touch each other in passing. -/
def grazingPair (ε : ℝ) (i j : Fin N) : Set (State N) :=
  {z | z i - z j ∈ grazing ε}

/-- They have volume zero. -/
theorem volume_grazingPair (hε : 0 < ε) (hij : j ≠ i) :
    volume (grazingPair (N := N) ε i j) = 0 := by
  have hm : MeasurableSet (grazingPair (N := N) ε i j) :=
    ((measurable_pi_apply i).sub (measurable_pi_apply j)) (measurableSet_grazing ε)
  have hjn := measurePreserving_joinState (N := N) i
  rw [← hjn.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hjn.measurable hm)]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun q => ?_)
  have e : (fun a : Particle => (a, q)) ⁻¹' ((fun p : Particle × Others i =>
      joinState i p.1 p.2) ⁻¹' grazingPair ε i j)
      = (fun a : Particle => a + -q ⟨j, hij⟩) ⁻¹' grazing ε := by
    ext a
    simp only [grazingPair, mem_preimage, mem_ofPred_eq, joinState_self,
      joinState_of_ne _ _ hij, sub_eq_add_neg]
  have : (volume : Measure Particle).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  change volume ((fun a : Particle => (a, q)) ⁻¹' ((fun p : Particle × Others i =>
    joinState i p.1 p.2) ⁻¹' grazingPair ε i j)) = 0
  rw [e, measure_preimage_add_right, volume_grazing hε]

/-- What bounds the number of collisions in one step. -/
noncomputable def stepBound (ε δ L h : ℝ) (i j : Fin N) (E : Set (State N))
    (w : State N) : ℝ≥0∞ :=
  freeHit ε δ i j (E.indicator 1) w + (twoShells ε L h).indicator 1 w
    + (grazingPair ε i j).indicator 1 w

/-- The values at a time of contact. -/
theorem state_at_contact (hε : 0 < ε) {m k : ℕ} (hδ : 0 < δ)
    (hz : z ∈ regularSet ε N) (hf : Follows ε z x v) (hgood : z ∈ goodSteps ε m δ (k + 1)) :
    (stepFlow ε m δ)^[k] z = stateOf (x (k * δ)) (v (k * δ))
      ∧ ∀ r ∈ Icc (0 : ℝ) δ, x (k * δ + r)
        = fun l => (matchedFlow ε (closePairs ε m δ ((stepFlow ε m δ)^[k] z)) r
            ((stepFlow ε m δ)^[k] z) l).1 := by
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hsep : z ∈ separated ε N := (exists_follows_of_mem hz).1
  obtain ⟨x', v', hmot, h0, hend, -⟩ := exists_motion_of_goodSteps hε hm0 hδ hsep
    (n := k) fun l hl => hgood l (hl.trans k.lt_succ_self)
  have hz0 : ∀ l, (x 0 l, v 0 l) = z l := fun l => congrFun hf.init l
  have hkδ : (0 : ℝ) ≤ k * δ := mul_nonneg k.cast_nonneg hδ.le
  have huniq := (hf.motion.isGlobalMotion (k * δ)).unique hmot hε (fun s _ => hf.binary s)
    (funext fun l => (congrArg Prod.fst (h0 l)).trans (congrArg Prod.fst (hz0 l)).symm)
    (funext fun l => (congrArg Prod.snd (h0 l)).trans (congrArg Prod.snd (hz0 l)).symm)
    ⟨hkδ, le_rfl⟩
  have hw : (stepFlow ε m δ)^[k] z = stateOf (x (k * δ)) (v (k * δ)) := by
    funext l
    rw [← hend l, huniq.1, huniq.2]
    rfl
  refine ⟨hw, fun r hr => ?_⟩
  set w := (stepFlow ε m δ)^[k] z with hwdef
  have hgw : w ∈ goodStep ε m δ := hgood k k.lt_succ_self
  obtain ⟨hm', hbin', -⟩ := isHardSphereMotion_step hε hm0 hgw.1
  have hw0 : matchedFlow ε (closePairs ε m δ w) 0 w = w :=
    matchedFlow_zero (admissible_of_separated hgw.1.1)
  have hshift := (hf.motion.shift (k * δ)).isGlobalMotion δ
  have h2 := hm'.unique hshift hε hbin'
    (funext fun l => by
      rw [hw0, add_zero]
      exact (congrArg Prod.fst (congrFun hw l)).symm)
    (funext fun l => by
      rw [hw0, add_zero]
      exact (congrArg Prod.snd (congrFun hw l)).symm) hr
  exact h2.1

/-- A collision during the step `k` is the one that free flight from the state after `k` steps
predicts. -/
private theorem contact_in_step (hε : 0 < ε) (hij : i ≠ j) {m k : ℕ} (hδ : 0 < δ)
    (hz : z ∈ regularSet ε N) (hf : Follows ε z x v) (hgood : z ∈ goodSteps ε m δ (k + 1))
    (hwk : (stepFlow ε m δ)^[k] z = w) {s : ℝ}
    (hs' : s ∈ contactTimes ε i j z ∩ Ioc (k * δ) ((k + 1 : ℕ) * δ)) :
    (s - k * δ = hitTime ε ((w i).1 - (w j).1) ((w i).2 - (w j).2))
      ∧ Hits ε ((w i).1 - (w j).1) ((w i).2 - (w j).2) ∧ closePairs ε m δ w i j = true
      ∧ incomingState ε s z
        = stateOf (fun l => (matchedFlow ε (closePairs ε m δ w) (s - k * δ) w l).1)
            (matchedIn ε (closePairs ε m δ w) (s - k * δ) w) := by
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  obtain ⟨hw, hxr⟩ := state_at_contact hε hδ hz hf hgood
  rw [hwk] at hw hxr
  set G := closePairs ε m δ w with hGdef
  have hgw : w ∈ goodStep ε m δ := hwk ▸ hgood k k.lt_succ_self
  have hsep : w ∈ separated ε N := hgw.1.1
  have hG : IsMatching G := hgw.1.2.2
  have hsucc : ((k + 1 : ℕ) : ℝ) * δ = k * δ + δ := by push_cast; ring
  obtain ⟨hs, hs1, hs2⟩ := hs'
  set r := s - k * δ with hr
  have hr0 : 0 < r := sub_pos.2 hs1
  have hrδ : r ≤ δ := by
    rw [hsucc] at hs2
    linarith
  have hsr : s = k * δ + r := by rw [hr]; ring
  have hc := (mem_contactTimes_iff hz hf).1 hs
  rw [hsr, hxr r ⟨hr0.le, hrδ⟩] at hc
  have hGij : G i j = true := by
    by_contra hno
    exact (apart_of_not_close hε hm0 hgw.1 hij (Bool.eq_false_iff.2 hno)
      ⟨hr0.le, hrδ⟩).ne' hc.2
  have h1 := hG.matchedFlow_eq (ε := ε) (t := r) (z := w) hGij
  have h2 : (billiard ε r (w i - w j)).1 ⬝ᵥ (billiard ε r (w i - w j)).1 = ε ^ 2 := by
    rw [← pairState_fst_sub, ← radiusSq_eq_dotProduct_self, ← h1.1, ← h1.2]
    exact hc.2
  have h3 : ε ^ 2 < (w i - w j).1 ⬝ᵥ (w i - w j).1 := by
    rw [← radiusSq_eq_dotProduct_self]
    exact hsep i j hij
  obtain ⟨hhit, htime⟩ := billiard_contact hε h3 hr0.le h2
  refine ⟨htime, hhit, hGij, ?_⟩
  -- the velocities with which the spheres arrive
  have hin : IsIncomingVelocity x v s (matchedIn ε G r w) := by
    have hlt : Tendsto (fun q => q - k * δ) (𝓝[<] s) (𝓝[<] r) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_mem_nhdsWithin.mono fun q (hq : q < s) =>
          show q - k * δ < r by rw [hr]; linarith)
      have := (by fun_prop : Continuous fun q : ℝ => q - k * δ).tendsto s
      exact this.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ q in 𝓝[<] s, k * δ < q :=
      mem_of_superset (Ioo_mem_nhdsLT hs1) fun q hq => hq.1
    have hbefore : ∀ᶠ q in 𝓝[<] r, ∀ l, (matchedFlow ε G q w l).2 = matchedIn ε G r w l
        ∧ (matchedFlow ε G q w l).1
          = (matchedFlow ε G r w l).1 + (q - r) • matchedIn ε G r w l :=
      eventually_all.2 fun l => matchedFlow_before ε G r w l
    obtain ⟨u, hu⟩ := hf.motion.exists_incoming s
    have : u = matchedIn ε G r w := by
      obtain ⟨q, ⟨⟨hqu, hqm⟩, hqk⟩, hqs⟩ := (((hu.and (hlt.eventually hbefore)).and
        hpos).and (eventually_mem_nhdsWithin (s := Iio s))).exists
      have hqs' : q < s := hqs
      set q' := q - k * δ with hq'
      have hq0 : 0 < q' := sub_pos.2 hqk
      have hqr : q' < r := by rw [hq', hr]; linarith
      -- two times of free flight determine the velocity
      have hfree : ∀ᶠ p in 𝓝[≥] q, p < s :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqs')
      have hqsum : q = k * δ + q' := by rw [hq']; ring
      have e1 : v q = fun l => (matchedFlow ε G q' w l).2 := by
        have hgw' := isHardSphereMotion_step hε hm0 hgw.1
        have hw0 : matchedFlow ε G 0 w = w :=
          matchedFlow_zero (admissible_of_separated hsep)
        have h2 := hgw'.1.unique ((hf.motion.shift (k * δ)).isGlobalMotion δ) hε hgw'.2.1
          (funext fun l => by
            rw [hw0, add_zero]
            exact (congrArg Prod.fst (congrFun hw l)).symm)
          (funext fun l => by
            rw [hw0, add_zero]
            exact (congrArg Prod.snd (congrFun hw l)).symm)
          (t := q') ⟨hq0.le, (hqr.trans_le hrδ).le⟩
        rw [hqsum]
        exact h2.2
      rw [← hqu.1, e1]
      exact funext fun l => (hqm l).1
    exact this ▸ hu
  rw [incomingState_eq hz hf hin]
  have : x s = fun l => (matchedFlow ε G r w l).1 := by
    rw [hsr]
    exact hxr r ⟨hr0.le, hrδ⟩
  rw [this]

/-- **The collisions of one step** are bounded by the flux of free flight and by the rare
states. -/
theorem tsum_step_le (hε : 0 < ε) (hij : i ≠ j) {m k : ℕ} (hδ : 0 < δ)
    (hz : z ∈ regularSet ε N) (hgood : z ∈ goodSteps ε m δ (k + 1)) {L' h : ℝ}
    (hh : 2 * m * δ ≤ h) (hhε : h ≤ ε)
    (hbound : ∀ l, radius ((stepFlow ε m δ)^[k] z l).1 ≤ L'
      ∧ radius ((stepFlow ε m δ)^[k] z l).2 ≤ L') :
    ∑' s : ↥(contactTimes ε i j z ∩ Ioc (k * δ) ((k + 1 : ℕ) * δ)),
        E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z)
      ≤ stepBound ε δ L' h i j E ((stepFlow ε m δ)^[k] z) := by
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
  set w := (stepFlow ε m δ)^[k] z with hwdef
  set G := closePairs ε m δ w with hGdef
  have hgw : w ∈ goodStep ε m δ := hgood k k.lt_succ_self
  have hsep : w ∈ separated ε N := hgw.1.1
  have hG : IsMatching G := hgw.1.2.2
  have hsucc : ((k + 1 : ℕ) : ℝ) * δ = k * δ + δ := by push_cast; ring
  -- what happens at a time of contact of the step
  have key := fun s hs => contact_in_step (i := i) (j := j) (s := s) hε hij hδ hz hf hgood
    hwdef.symm hs
  refine tsum_le_of_subsingleton (f := fun s => E.indicator (1 : State N → ℝ≥0∞)
    (incomingState ε s z)) (fun s hs => ?_) fun s hs s' hs' => ?_
  swap
  · have h1 := (key s hs).1
    have h2 := (key s' hs').1
    linarith
  obtain ⟨htime, hhit, hGij, hin⟩ := key s hs
  have hle1 : E.indicator (1 : State N → ℝ≥0∞) (incomingState ε s z) ≤ 1 :=
    indicator_le_self' (fun _ _ => zero_le) _
  unfold stepBound
  by_cases honly : ∀ a b, G a b = true → a = i ∧ b = j ∨ a = j ∧ b = i
  swap
  · -- another pair is close as well
    have hmem : w ∈ twoShells ε L' h := by
      simp only [not_forall] at honly
      obtain ⟨a, b, hab, hne⟩ := honly
      have hclose : ∀ p q, G p q = true →
          (w p).1 - (w q).1 ∈ shell (ε - h) (2 * h) ∧ p ≠ q := by
        intro p q hpq
        obtain ⟨hpq', hle⟩ := closePairs_eq_true.1 hpq
        refine ⟨⟨?_, hle.trans ?_⟩, hpq'⟩
        · exact (pow_le_pow_left₀ (sub_nonneg.2 hhε) (sub_le_self _ (le_trans
            (by positivity) hh)) 2).trans (hsep p q hpq').le
        · have e : ε - h + 2 * h = ε + h := by ring
          rw [e]
          have h0 : 0 ≤ ε + 2 * m * δ := by
            have h1 : 0 ≤ (2 : ℝ) * m * δ := by positivity
            linarith
          exact pow_le_pow_left₀ h0 (by linarith) 2
      have hsymm : ∀ p q : Fin N, (w p).1 - (w q).1 ∈ shell (ε - h) (2 * h) →
          (w q).1 - (w p).1 ∈ shell (ε - h) (2 * h) := by
        intro p q hpq
        have e : radiusSq ((w q).1 - (w p).1) = radiusSq ((w p).1 - (w q).1) := by
          rw [← neg_sub, radiusSq_eq_dotProduct_self, neg_dotProduct_neg,
            ← radiusSq_eq_dotProduct_self]
        exact ⟨e ▸ hpq.1, e ▸ hpq.2⟩
      exact ⟨hbound, exists_of_other_pair hsymm hij (hclose a b hab).2 (hclose i j hGij).1
        (hclose a b hab).1 hne⟩
    rw [indicator_of_mem hmem]
    exact hle1.trans (le_add_right (le_add_left le_rfl))
  by_cases hgraze : w ∈ grazingPair ε i j
  · rw [indicator_of_mem hgraze]
    exact hle1.trans (le_add_left le_rfl)
  -- the free flight leads to the same configuration
  refine le_add_right (le_add_right (le_of_eq ?_))
  have hfree := matched_free (ε := ε) (w := w) hG honly (r := s - k * δ) fun _ => htime.le
  have hmeets : MeetsFreely ε δ i j w := by
    refine ⟨⟨?_, hhit.1, lt_of_le_of_ne hhit.2 fun h => hgraze h⟩, ?_⟩
    · rw [← radiusSq_eq_dotProduct_self]
      exact hsep i j hij
    · rw [← htime]
      have := hs.2.2
      rw [hsucc] at this
      linarith
  rw [freeHit, ite_eq_left hmeets, ← htime, ← hfree, ← hin]

end PhysicsMath.StatisticalMechanics.HardSpheres
