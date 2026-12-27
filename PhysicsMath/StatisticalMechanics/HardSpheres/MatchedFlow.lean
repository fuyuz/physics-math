module

public import Mathlib.MeasureTheory.Integral.Marginal
public import PhysicsMath.StatisticalMechanics.HardSpheres.Pair

/-!
# Spheres that meet in separate pairs

`matchedFlow ε G t z` moves the spheres that are paired by the matching `G` as isolated pairs
(`pairState`) and all others freely. It is a motion as long as spheres that are not paired stay
apart, and it preserves the phase space volume.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `State N`: positions and velocities of all spheres
- `IsMatching G`, `mate G i`
- `matchedFlow ε G t z`

## Main results
- `isHardSphereMotion_matchedFlow`: `matchedFlow` is a motion
- `measurePreserving_matchedFlow`: it preserves the phase space volume

## References
- R. K. Alexander, *Time evolution for infinitely many hard spheres*, Commun. Math. Phys. **49**
  (1976) 217
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε t : ℝ} {i j k : Fin N} {G : Fin N → Fin N → Bool}

/-- The state of the gas: position and velocity of every sphere. -/
abbrev State (N : ℕ) := Fin N → Particle

variable {z : State N}

/-- `G` pairs some of the spheres: it is symmetric, no sphere is paired with itself, and no sphere
with two others. -/
structure IsMatching (G : Fin N → Fin N → Bool) : Prop where
  /-- Pairing is mutual. -/
  symm : ∀ i j, G i j = true → G j i = true
  /-- No sphere is paired with itself. -/
  irrefl : ∀ i, G i i = false
  /-- No sphere has two partners. -/
  unique : ∀ i j k, G i j = true → G i k = true → j = k

open Classical in
/-- The partner of `i`, or `i` itself. -/
noncomputable def mate (G : Fin N → Fin N → Bool) (i : Fin N) : Fin N :=
  if h : ∃ j, G i j = true then h.choose else i

theorem IsMatching.mate_eq (hG : IsMatching G) (h : G i j = true) : mate G i = j := by
  have h' : ∃ j, G i j = true := ⟨j, h⟩
  rw [mate, dite_eq_left_of_eq_true (eq_true h')]
  exact hG.unique i _ j h'.choose_spec h

theorem mate_of_unpaired (h : ∀ j, G i j = false) : mate G i = i := by
  rw [mate, dite_eq_right_of_eq_false (eq_false fun ⟨j, hj⟩ => by simp [h j] at hj)]

/-- Every sphere either has no partner, or is paired with its `mate`. -/
theorem unpaired_or_mate (G : Fin N → Fin N → Bool) (i : Fin N) :
    (∀ j, G i j = false) ∨ G i (mate G i) = true := by
  by_cases h : ∃ j, G i j = true
  · right
    rw [mate, dite_eq_left_of_eq_true (eq_true h)]
    exact h.choose_spec
  · exact Or.inl fun j => Bool.eq_false_iff.2 fun hj => h ⟨j, hj⟩

theorem IsMatching.mate_mate (hG : IsMatching G) (i : Fin N) : mate G (mate G i) = i := by
  rcases unpaired_or_mate G i with h | h
  · rw [mate_of_unpaired h, mate_of_unpaired h]
  · exact hG.mate_eq (hG.symm _ _ h)

/-- The state at the time `t` when the spheres paired by `G` move as isolated pairs and the others
move freely. -/
noncomputable def matchedFlow (ε : ℝ) (G : Fin N → Fin N → Bool) (t : ℝ) (z : State N) :
    State N := fun i =>
  if G i (mate G i) = true then pairState ε t (z i) (z (mate G i)) else drift t (z i)

open Classical in
/-- The velocity with which the sphere `i` of `matchedFlow` arrives at the time `t`. -/
noncomputable def matchedIn (ε : ℝ) (G : Fin N → Fin N → Bool) (t : ℝ) (z : State N) :
    Fin N → Space3 := fun i =>
  if G i (mate G i) = true then pairIn ε t (z i) (z (mate G i)) else (z i).2

theorem matchedFlow_of_unpaired (h : ∀ j, G i j = false) :
    matchedFlow ε G t z i = drift t (z i) := by
  rw [matchedFlow, ite_eq_right (by simp [h])]

theorem matchedIn_of_unpaired (h : ∀ j, G i j = false) : matchedIn ε G t z i = (z i).2 := by
  rw [matchedIn, ite_eq_right (by simp [h])]

theorem IsMatching.matchedFlow_eq (hG : IsMatching G) (h : G i j = true) :
    matchedFlow ε G t z i = pairState ε t (z i) (z j)
      ∧ matchedFlow ε G t z j = pairState ε t (z j) (z i) := by
  have h' := hG.symm _ _ h
  refine ⟨?_, ?_⟩
  · rw [matchedFlow, hG.mate_eq h, ite_eq_left h]
  · rw [matchedFlow, hG.mate_eq h', ite_eq_left h']

theorem IsMatching.matchedIn_eq (hG : IsMatching G) (h : G i j = true) :
    matchedIn ε G t z i = pairIn ε t (z i) (z j)
      ∧ matchedIn ε G t z j = pairIn ε t (z j) (z i) := by
  have h' := hG.symm _ _ h
  refine ⟨?_, ?_⟩
  · rw [matchedIn, hG.mate_eq h, ite_eq_left h]
  · rw [matchedIn, hG.mate_eq h', ite_eq_left h']

theorem matchedFlow_after (ε : ℝ) (G : Fin N → Fin N → Bool) (t : ℝ) (z : State N) (i : Fin N) :
    ∀ᶠ s in 𝓝[≥] t, (matchedFlow ε G s z i).2 = (matchedFlow ε G t z i).2
      ∧ (matchedFlow ε G s z i).1
        = (matchedFlow ε G t z i).1 + (s - t) • (matchedFlow ε G t z i).2 := by
  unfold matchedFlow
  split
  · exact pairState_after ε t _ _
  · refine Eventually.of_forall fun s => ⟨rfl, ?_⟩
    simp only [drift]
    module

theorem matchedFlow_before (ε : ℝ) (G : Fin N → Fin N → Bool) (t : ℝ) (z : State N) (i : Fin N) :
    ∀ᶠ s in 𝓝[<] t, (matchedFlow ε G s z i).2 = matchedIn ε G t z i
      ∧ (matchedFlow ε G s z i).1
        = (matchedFlow ε G t z i).1 + (s - t) • matchedIn ε G t z i := by
  unfold matchedFlow matchedIn
  split
  · exact pairState_before ε t _ _
  · refine Eventually.of_forall fun s => ⟨rfl, ?_⟩
    simp only [drift]
    module

theorem continuous_matchedFlow_fst (ε : ℝ) (G : Fin N → Fin N → Bool) (z : State N) (i : Fin N) :
    Continuous fun t => (matchedFlow ε G t z i).1 := by
  unfold matchedFlow
  split
  · exact continuous_pairState_fst ε _ _
  · simp only [drift]
    fun_prop

theorem matchedFlow_zero (hA : ∀ i j, G i j = true → Admissible ε (z i - z j)) :
    matchedFlow ε G 0 z = z := by
  funext i
  rcases unpaired_or_mate G i with h | h
  · rw [matchedFlow_of_unpaired h]
    exact Prod.ext (by simp [drift]) rfl
  · rw [matchedFlow, ite_eq_left h, pairState_zero (hA _ _ h)]

/-- **Conservation of the kinetic energy.** -/
theorem sum_radiusSq_matchedFlow (hG : IsMatching G) (hε : ε ≠ 0) (t : ℝ) (z : State N) :
    ∑ i, radiusSq (matchedFlow ε G t z i).2 = ∑ i, radiusSq (z i).2 := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  set f : Fin N → ℝ := fun i => radiusSq (matchedFlow ε G t z i).2 - radiusSq (z i).2 with hf
  have h0 : ∀ i, (∀ j, G i j = false) → f i = 0 := fun i h => by
    simp [hf, matchedFlow_of_unpaired h, drift]
  refine Finset.sum_involution (fun i _ => mate G i) (fun i _ => ?_) (fun i _ hne => ?_)
    (fun _ _ => Finset.mem_univ _) (fun i _ => hG.mate_mate i)
  · show f i + f (mate G i) = 0
    rcases unpaired_or_mate G i with h | h
    · rw [mate_of_unpaired h, h0 i h, add_zero]
    · have h1 := hG.matchedFlow_eq (ε := ε) (t := t) (z := z) h
      have h2 := pairState_energy hε t (z i) (z (mate G i))
      simp only [hf, h1.1, h1.2]
      linarith
  · rcases unpaired_or_mate G i with h | h
    · exact absurd (h0 i h) hne
    · intro h'
      rw [h', hG.irrefl] at h
      exact Bool.false_ne_true h

theorem radiusSq_matchedFlow_le (hG : IsMatching G) (hε : ε ≠ 0) {R : ℝ}
    (hR : ∑ i, radiusSq (z i).2 ≤ R ^ 2) (t : ℝ) (i : Fin N) :
    radiusSq (matchedFlow ε G t z i).2 ≤ R ^ 2 :=
  (Finset.single_le_sum (f := fun i => radiusSq (matchedFlow ε G t z i).2)
    (fun _ _ => radiusSq_nonneg _) (Finset.mem_univ i)).trans
    ((sum_radiusSq_matchedFlow hG hε t z).trans_le hR)

/-- **The spheres that meet in separate pairs**: if the paired spheres do not start moving into
one another and unpaired spheres stay apart, then `matchedFlow` is a motion. -/
theorem isHardSphereMotion_matchedFlow {T : ℝ} (hε : 0 < ε) (hG : IsMatching G)
    (hA : ∀ i j, G i j = true → Admissible ε (z i - z j))
    (hfree : ∀ i j, i ≠ j → G i j = false → ∀ t ∈ Icc 0 T,
      ε ^ 2 < radiusSq ((matchedFlow ε G t z i).1 - (matchedFlow ε G t z j).1)) :
    IsHardSphereMotion ε T (fun t i => (matchedFlow ε G t z i).1)
      (fun t i => (matchedFlow ε G t z i).2) := by
  set x : ℝ → Fin N → Space3 := fun t i => (matchedFlow ε G t z i).1 with hx
  set v : ℝ → Fin N → Space3 := fun t i => (matchedFlow ε G t z i).2 with hv
  have hin : ∀ t, IsIncomingVelocity x v t (matchedIn ε G t z) := by
    intro t
    refine (eventually_all.2 fun i => matchedFlow_before ε G t z i).mono fun s hs => ?_
    exact ⟨funext fun i => (hs i).1, funext fun i => (hs i).2⟩
  have hsub : ∀ t i j, G i j = true →
      x t i - x t j = (billiard ε t (z i - z j)).1
        ∧ v t i - v t j = (billiard ε t (z i - z j)).2 := by
    intro t i j h
    have h1 := hG.matchedFlow_eq (ε := ε) (t := t) (z := z) h
    simp only [hx, hv, h1.1, h1.2]
    exact ⟨pairState_fst_sub _ _ _ _, pairState_snd_sub _ _ _ _⟩
  -- only paired spheres can touch
  have hpaired : ∀ t ∈ Icc 0 T, ∀ i j, InContact ε (x t) i j → G i j = true := by
    intro t ht i j hc
    by_contra h
    exact (hfree i j hc.1 (Bool.eq_false_iff.2 h) t ht).ne' hc.2
  have hjump : ∀ t i j, G i j = true → ∃ κ : ℝ,
      v t i - matchedIn ε G t z i = κ • (x t i - x t j) ∧
      v t j - matchedIn ε G t z j = -(κ • (x t i - x t j)) ∧
      (κ ≠ 0 → radiusSq (x t i - x t j) = ε ^ 2) := by
    intro t i j h
    have h1 := hG.matchedFlow_eq (ε := ε) (t := t) (z := z) h
    have h2 := hG.matchedIn_eq (ε := ε) (t := t) (z := z) h
    simp only [hx, hv, h1.1, h1.2, h2.1, h2.2]
    exact pairState_jump hε.ne' t (z i) (z j)
  -- sums of the jumps vanish
  have hsum : ∀ {M : Type} [AddCommGroup M] (f : Fin N → M),
      (∀ i, (∀ j, G i j = false) → f i = 0) → (∀ i j, G i j = true → f i + f j = 0) →
      ∑ i, f i = 0 := by
    intro M _ f h0 h2
    refine Finset.sum_involution (fun i _ => mate G i) (fun i _ => ?_) (fun i _ hne => ?_)
      (fun _ _ => Finset.mem_univ _) (fun i _ => hG.mate_mate i)
    · rcases unpaired_or_mate G i with h | h
      · rw [mate_of_unpaired h, h0 i h, add_zero]
      · exact h2 _ _ h
    · rcases unpaired_or_mate G i with h | h
      · exact absurd (h0 i h) hne
      · intro h'
        rw [h', hG.irrefl] at h
        exact Bool.false_ne_true h
  refine ⟨?_, fun t ht i j hij => ?_, fun t _ => ?_, fun t _ => ⟨_, hin t⟩,
    fun t ht w hw i hi => ?_, fun t ht w hw i j hc => ?_, fun t _ w hw i j hc => ?_,
    fun t _ w hw => ?_, fun t _ w hw => ?_, fun t ht i j hc => ?_⟩
  · exact (continuous_pi fun i => continuous_matchedFlow_fst ε G z i).continuousOn
  · by_cases h : G i j = true
    · rw [(hsub t i j h).1, radiusSq_eq_dotProduct_self]
      exact billiard_dotProduct_self_ge hε (hA i j h) ht.1
    · exact (hfree i j hij (Bool.eq_false_iff.2 h) t ht).le
  · refine (eventually_all.2 fun i => matchedFlow_after ε G t z i).mono fun s hs => ?_
    exact ⟨funext fun i => (hs i).1, funext fun i => (hs i).2⟩
  · rw [hw.unique (hin t)]
    rcases unpaired_or_mate G i with h | h
    · show (matchedFlow ε G t z i).2 = _
      rw [matchedFlow_of_unpaired h, matchedIn_of_unpaired h]
      rfl
    · obtain ⟨κ, h1, -, h3⟩ := hjump t _ _ h
      have hκ : κ = 0 := by
        by_contra hκ
        exact hi (mate G i) ⟨fun h' => by rw [← h', hG.irrefl] at h; exact Bool.false_ne_true h,
          h3 hκ⟩
      rw [hκ, zero_smul, sub_eq_zero] at h1
      exact h1
  · rw [hw.unique (hin t)]
    obtain ⟨κ, h1, h2, -⟩ := hjump t i j (hpaired t (Ioc_subset_Icc_self ht) i j hc.1)
    exact ⟨κ, h1, h2⟩
  · rw [hw.unique (hin t)]
    have h := hpaired t (by assumption |> Ioc_subset_Icc_self) i j hc.1
    have h1 := hG.matchedFlow_eq (ε := ε) (t := t) (z := z) h
    have h2 := hG.matchedIn_eq (ε := ε) (t := t) (z := z) h
    simp only [hv, h1.1, h1.2, h2.1, h2.2]
    rw [pairState_energy hε.ne', pairIn_energy hε.ne']
  · rw [hw.unique (hin t), ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine hsum _ (fun i h => ?_) (fun i j h => ?_)
    · simp only [hv, matchedFlow_of_unpaired h, matchedIn_of_unpaired h, drift, sub_self]
    · obtain ⟨κ, h1, h2, -⟩ := hjump t i j h
      rw [h1, h2, add_neg_cancel]
  · rw [hw.unique (hin t), ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine hsum _ (fun i h => ?_) (fun i j h => ?_)
    · simp only [hv, matchedFlow_of_unpaired h, matchedIn_of_unpaired h, drift, sub_self]
    · have h1 := hG.matchedFlow_eq (ε := ε) (t := t) (z := z) h
      have h2 := hG.matchedIn_eq (ε := ε) (t := t) (z := z) h
      have h3 := pairState_energy hε.ne' t (z i) (z j)
      have h4 := pairIn_energy hε.ne' t (z i) (z j)
      simp only [hv, h1.1, h1.2, h2.1, h2.2]
      linarith
  · have h := hpaired t (Ioc_subset_Icc_self ht) i j hc
    have h1 := hsub t i j h
    rw [h1.1, h1.2]
    refine billiard_leaves hε (hA i j h) ht.1.le ?_
    rw [← h1.1, ← radiusSq_eq_dotProduct_self]
    exact hc.2

/-! ## The phase space volume -/

/-- The paired spheres move, the others stay. -/
private noncomputable def pairsFlow (ε : ℝ) (G : Fin N → Fin N → Bool) (t : ℝ) (z : State N) :
    State N := fun i =>
  if G i (mate G i) = true then pairState ε t (z i) (z (mate G i)) else z i

/-- The unpaired spheres move freely, the others stay. -/
private noncomputable def restFlow (G : Fin N → Fin N → Bool) (t : ℝ) (z : State N) :
    State N := fun i =>
  if G i (mate G i) = true then z i else drift t (z i)

/-- The motion of the single pair `i`, `j`. -/
private noncomputable def onePair (ε : ℝ) (i j : Fin N) (t : ℝ) (z : State N) : State N :=
  Function.update (Function.update z i (pairState ε t (z i) (z j))) j (pairState ε t (z j) (z i))

/-- The states in which paired spheres do not touch. -/
def pairDomain (ε : ℝ) (G : Fin N → Fin N → Bool) : Set (State N) :=
  {z | ∀ i j, G i j = true → ε ^ 2 < radiusSq ((z i).1 - (z j).1)}

private theorem measurableSet_apart (ε : ℝ) (i j : Fin N) :
    MeasurableSet {z : State N | ε ^ 2 < radiusSq ((z i).1 - (z j).1)} := by
  refine measurableSet_lt measurable_const (continuous_radiusSq.measurable.comp ?_)
  exact (measurable_fst.comp (measurable_pi_apply i)).sub
    (measurable_fst.comp (measurable_pi_apply j))

theorem measurableSet_pairDomain (ε : ℝ) (G : Fin N → Fin N → Bool) :
    MeasurableSet (pairDomain ε G) := by
  have : pairDomain ε G = ⋂ i, ⋂ j, ⋂ _ : G i j = true,
      {z : State N | ε ^ 2 < radiusSq ((z i).1 - (z j).1)} := by
    ext z
    simp [pairDomain]
  rw [this]
  exact .iInter fun i => .iInter fun j => .iInter fun _ => measurableSet_apart ε i j

private theorem measurable_onePair (ε : ℝ) (i j : Fin N) (t : ℝ) :
    Measurable (onePair ε i j t) := by
  have h : ∀ a b : Fin N, Measurable fun z : State N => pairState ε t (z a) (z b) := by
    intro a b
    have h := (measurable_pairState ε t).comp
      ((measurable_pi_apply (X := fun _ : Fin N => Particle) a).prodMk (measurable_pi_apply b))
    exact h
  refine measurable_pi_iff.2 fun k => ?_
  by_cases hkj : k = j
  · subst hkj
    simp only [onePair, Function.update_self]
    exact h _ _
  by_cases hki : k = i
  · subst hki
    simp only [onePair, Function.update_of_ne hkj, Function.update_self]
    exact h _ _
  simp only [onePair, Function.update_of_ne hkj, Function.update_of_ne hki]
  exact measurable_pi_apply k

private theorem measurePreserving_onePair (hε : 0 < ε) (ht : 0 ≤ t) (hij : i ≠ j) :
    MeasurePreserving (onePair ε i j t)
      (volume.restrict {z : State N | ε ^ 2 < radiusSq ((z i).1 - (z j).1)})
      (volume.restrict {z : State N | ε ^ 2 < radiusSq ((z i).1 - (z j).1)}) := by
  set E : Set (State N) := {z | ε ^ 2 < radiusSq ((z i).1 - (z j).1)} with hE
  have hEm : MeasurableSet E := measurableSet_apart ε i j
  refine ⟨measurable_onePair ε i j t, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF (measurable_onePair ε i j t), ← lintegral_indicator hEm,
    ← lintegral_indicator hEm]
  have hH : Measurable (E.indicator fun z => F (onePair ε i j t z)) :=
    (hF.comp (measurable_onePair ε i j t)).indicator hEm
  have hK : Measurable (E.indicator F) := hF.indicator hEm
  rw [volume_pi]
  refine lintegral_eq_of_lmarginal_eq {i, j} hH hK (funext fun z => ?_)
  -- integrate over the two spheres of the pair
  have hmarg : ∀ f : State N → ℝ≥0∞, Measurable f →
      (∫⋯∫⁻_{i, j}, f ∂fun _ => volume) z
        = ∫⁻ r : Particle × Particle, f (Function.update (Function.update z i r.1) j r.2) := by
    intro f hf
    have hm : Measurable fun r : Particle × Particle =>
        f (Function.update (Function.update z i r.1) j r.2) :=
      hf.comp (measurable_update'.comp ((measurable_update z |>.comp
        measurable_fst).prodMk measurable_snd))
    refine (lmarginal_insert f hf (by simpa using hij) z).trans (Eq.trans
      (lintegral_congr fun a => ?_) (lintegral_prod _ hm.aemeasurable).symm)
    rw [lmarginal_singleton]
  rw [hmarg _ hH, hmarg _ hK]
  set upd : Particle × Particle → State N :=
    fun r => Function.update (Function.update z i r.1) j r.2 with hupd
  have hupdm : Measurable upd :=
    measurable_update'.comp ((measurable_update z |>.comp measurable_fst).prodMk measurable_snd)
  have hi : ∀ r, upd r i = r.1 := fun r => by
    simp only [hupd, Function.update_of_ne hij, Function.update_self]
  have hj : ∀ r, upd r j = r.2 := fun r => by simp only [hupd, Function.update_self]
  set E2 : Set (Particle × Particle) := {r | ε ^ 2 < radiusSq (r.1.1 - r.2.1)} with hE2
  have hE2m : MeasurableSet E2 := by
    refine measurableSet_lt measurable_const (continuous_radiusSq.measurable.comp ?_)
    exact (measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)
  have hmem : ∀ r, upd r ∈ E ↔ r ∈ E2 := fun r => by
    simp only [hE, hE2, mem_ofPred_eq, hi, hj]
  have hone : ∀ r, onePair ε i j t (upd r)
      = upd (pairState ε t r.1 r.2, pairState ε t r.2 r.1) := by
    intro r
    rw [onePair, hi, hj]
    funext k
    by_cases hkj : k = j
    · subst hkj
      simp only [hupd, Function.update_self]
    by_cases hki : k = i
    · subst hki
      simp only [hupd, Function.update_of_ne hkj, Function.update_self]
    simp only [hupd, Function.update_of_ne hkj, Function.update_of_ne hki]
  have h1 : ∀ r, E.indicator (fun z => F (onePair ε i j t z)) (upd r)
      = E2.indicator (fun r => F (upd (pairState ε t r.1 r.2, pairState ε t r.2 r.1))) r := by
    intro r
    by_cases h : r ∈ E2
    · rw [indicator_of_mem h, indicator_of_mem ((hmem r).2 h), hone]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hmem r).1 h)]
  have h2 : ∀ r, E.indicator F (upd r) = E2.indicator (fun r => F (upd r)) r := by
    intro r
    by_cases h : r ∈ E2
    · rw [indicator_of_mem h, indicator_of_mem ((hmem r).2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hmem r).1 h)]
  show ∫⁻ r, E.indicator (fun z => F (onePair ε i j t z)) (upd r)
    = ∫⁻ r, E.indicator F (upd r)
  rw [lintegral_congr h1, lintegral_congr h2, lintegral_indicator hE2m, lintegral_indicator hE2m]
  exact (measurePreserving_pair hε ht).lintegral_comp (hF.comp hupdm)

private theorem measurePreserving_pairsFlow (hε : 0 < ε) (ht : 0 ≤ t) (hG : IsMatching G) :
    MeasurePreserving (pairsFlow ε G t) (volume.restrict (pairDomain ε G))
      (volume.restrict (pairDomain ε G)) := by
  induction hn : (Finset.univ.filter fun p : Fin N × Fin N => G p.1 p.2 = true).card
    using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_cases hne : ∃ i j, G i j = true
    swap
    · have h0 : ∀ i j, G i j = false := fun i j => Bool.eq_false_iff.2 fun h => hne ⟨i, j, h⟩
      have : pairsFlow ε G t = id := by
        funext z k
        rw [pairsFlow, ite_eq_right (by simp [h0]), id_eq]
      rw [this]
      exact .id _
    obtain ⟨i, j, hij⟩ := hne
    have hne' : i ≠ j := fun h => by
      rw [h, hG.irrefl] at hij
      exact Bool.false_ne_true hij
    set G' : Fin N → Fin N → Bool := fun a b => G a b && !(decide (a = i ∨ a = j)) with hG'
    have hG'iff : ∀ a b, G' a b = true ↔ G a b = true ∧ a ≠ i ∧ a ≠ j := by
      intro a b
      simp [hG']
    have hji := hG.symm _ _ hij
    have hout : ∀ a b, G' a b = true → b ≠ i ∧ b ≠ j := by
      intro a b h
      obtain ⟨h1, h2, h3⟩ := (hG'iff a b).1 h
      refine ⟨fun h => h3 ?_, fun h => h2 ?_⟩
      · exact hG.unique i a j (h ▸ hG.symm _ _ h1) hij
      · exact hG.unique j a i (h ▸ hG.symm _ _ h1) hji
    have hG'm : IsMatching G' := by
      refine ⟨fun a b h => ?_, fun a => ?_, fun a b c h h' => ?_⟩
      · have h1 := (hG'iff a b).1 h
        exact (hG'iff b a).2 ⟨hG.symm _ _ h1.1, hout a b h⟩
      · simp [hG', hG.irrefl]
      · exact hG.unique a b c ((hG'iff _ _).1 h).1 ((hG'iff _ _).1 h').1
    have hcard : (Finset.univ.filter fun p : Fin N × Fin N => G' p.1 p.2 = true).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun p hp => ?_, fun h => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ((hG'iff _ _).1 hp).1
      · have := h (show (i, j) ∈ _ by simpa using hij)
        simp [hG'iff] at this
    have hIH := ih _ hcard hG'm rfl
    have hfix : ∀ z k, (k = i ∨ k = j) → pairsFlow ε G' t z k = z k := by
      intro z k hk
      rw [pairsFlow, ite_eq_right]
      rw [hG'iff]
      exact fun h => hk.elim h.2.1 h.2.2
    have hcomp : pairsFlow ε G t = onePair ε i j t ∘ pairsFlow ε G' t := by
      funext z k
      simp only [Function.comp_apply, onePair, hfix z i (Or.inl rfl), hfix z j (Or.inr rfl)]
      by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self, pairsFlow, hG.mate_eq hji, ite_eq_left hji]
      by_cases hki : k = i
      · subst hki
        rw [Function.update_of_ne hkj, Function.update_self, pairsFlow, hG.mate_eq hij,
          ite_eq_left hij]
      rw [Function.update_of_ne hkj, Function.update_of_ne hki]
      have hm : G' k (mate G' k) = G k (mate G k) ∧ (G k (mate G k) = true →
          mate G' k = mate G k ∧ mate G k ≠ i ∧ mate G k ≠ j) := by
        rcases unpaired_or_mate G k with h | h
        · refine ⟨?_, fun h' => by simp [h] at h'⟩
          simp [hG', h]
        · have h' : G' k (mate G k) = true := (hG'iff _ _).2 ⟨h, hki, hkj⟩
          have e := hG'm.mate_eq h'
          exact ⟨by rw [e, h', h], fun _ => ⟨e, hout _ _ h'⟩⟩
      unfold pairsFlow
      rw [hm.1]
      split
      · rename_i h
        obtain ⟨e, hi, hj⟩ := hm.2 h
        rw [e]
      · rfl
    have hapart : pairDomain ε G = {z | ε ^ 2 < radiusSq ((z i).1 - (z j).1)}
        ∩ pairDomain ε G' := by
      ext z
      constructor
      · exact fun h => ⟨h i j hij, fun a b hab => h a b ((hG'iff _ _).1 hab).1⟩
      · rintro ⟨h1, h2⟩ a b hab
        by_cases ha : a = i
        · rw [ha] at hab ⊢
          rw [hG.unique i b j hab hij]
          exact h1
        by_cases ha' : a = j
        · rw [ha'] at hab ⊢
          rw [hG.unique j b i hab hji, ← neg_sub, radiusSq_eq_dotProduct_self,
            neg_dotProduct_neg, ← radiusSq_eq_dotProduct_self]
          exact h1
        exact h2 a b ((hG'iff _ _).2 ⟨hab, ha, ha'⟩)
    -- first the other pairs, then the pair `i`, `j`
    have hEm := measurableSet_apart (N := N) ε i j
    have h1 : MeasurePreserving (pairsFlow ε G' t) (volume.restrict (pairDomain ε G))
        (volume.restrict (pairDomain ε G)) := by
      have h := hIH.restrict_preimage hEm
      have e : pairsFlow ε G' t ⁻¹' {z | ε ^ 2 < radiusSq ((z i).1 - (z j).1)}
          = {z | ε ^ 2 < radiusSq ((z i).1 - (z j).1)} := by
        ext z
        simp only [mem_preimage, mem_ofPred_eq, hfix z i (Or.inl rfl), hfix z j (Or.inr rfl)]
      rw [e, Measure.restrict_restrict hEm] at h
      rwa [← hapart] at h
    have h2 : MeasurePreserving (onePair ε i j t) (volume.restrict (pairDomain ε G))
        (volume.restrict (pairDomain ε G)) := by
      have h := (measurePreserving_onePair hε ht hne').restrict_preimage
        (measurableSet_pairDomain ε G')
      have e : onePair ε i j t ⁻¹' pairDomain ε G' = pairDomain ε G' := by
        have hsame : ∀ (z : State N) a, a ≠ i → a ≠ j → onePair ε i j t z a = z a := by
          intro z a hi hj
          rw [onePair, Function.update_of_ne hj, Function.update_of_ne hi]
        ext z
        refine forall₂_congr fun a b => imp_congr_right fun hab => ?_
        have ha := (hG'iff a b).1 hab
        have hb := hout a b hab
        rw [hsame z a ha.2.1 ha.2.2, hsame z b hb.1 hb.2]
      rw [e, Measure.restrict_restrict (measurableSet_pairDomain ε G'), inter_comm,
        ← hapart] at h
      exact h
    rw [hcomp]
    exact h2.comp h1

/-- **The motion in separate pairs preserves the phase space volume**, on the states in which
paired spheres do not touch. -/
theorem measurePreserving_matchedFlow (hε : 0 < ε) (ht : 0 ≤ t) (hG : IsMatching G) :
    MeasurePreserving (matchedFlow ε G t) (volume.restrict (pairDomain ε G))
      (volume.restrict (pairDomain ε G)) := by
  set f : Fin N → Particle → Particle := fun i =>
    if G i (mate G i) = true then id else drift t with hf
  have hrest : restFlow G t = fun (z : State N) i => f i (z i) := by
    funext z i
    simp only [restFlow, hf]
    split <;> rfl
  have h1 : MeasurePreserving (restFlow G t) (volume : Measure (State N)) volume := by
    rw [hrest, volume_pi]
    refine measurePreserving_pi _ _ fun i => ?_
    simp only [hf]
    split
    · exact .id _
    · exact measurePreserving_drift t
  have e : restFlow G t ⁻¹' pairDomain ε G = pairDomain ε G := by
    have hsame : ∀ (z : State N) a b, G a b = true → restFlow G t z a = z a := by
      intro z a b h
      rw [restFlow, hG.mate_eq h, ite_eq_left h]
    ext z
    refine forall₂_congr fun a b => imp_congr_right fun hab => ?_
    rw [hsame z a b hab, hsame z b a (hG.symm _ _ hab)]
  have h2 := h1.restrict_preimage (measurableSet_pairDomain ε G)
  rw [e] at h2
  have hcomp : matchedFlow ε G t = restFlow G t ∘ pairsFlow ε G t := by
    funext z i
    simp only [Function.comp_apply, matchedFlow, restFlow, pairsFlow]
    split <;> rfl
  rw [hcomp]
  exact h2.comp (measurePreserving_pairsFlow hε ht hG)

end PhysicsMath.StatisticalMechanics.HardSpheres
