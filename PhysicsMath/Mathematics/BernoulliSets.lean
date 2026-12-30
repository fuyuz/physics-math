module

public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import PhysicsMath.Mathematics.CoinEvents

/-!
# Random sets whose elements are chosen independently

Facts about Mathlib's `setBer(u, p)`, the law of the random set that contains each element of `u`
independently with probability `p`. Pure mathematics; no physical assumption is used.

## Main definitions
- `DeterminedBy E A`: whether a set belongs to the event `A` depends only on its part in `E`
- `uniformSample`: the elements of `u` whose independent uniform variable is at most `p`

## Main results
- `setBernoulli_real_inter_of_disjoint`: events determined by disjoint sets are independent
- `setBernoulli_real_biInter`, `setBernoulli_real_forall_mem`,
  `setBernoulli_real_forall_notMem`
- `setBernoulli_map_preimage`: the preimage under an injective map is again such a random set
- `setBernoulli_eq_map_uniform`, `setBernoulli_mono`: the monotone coupling
- `setBernoulli_real_eq_sum_coinWeight`: an event determined by finitely many elements
-/

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Finset unitInterval Set
open scoped symmDiff

namespace PhysicsMath.Mathematics

variable {ι κ : Type*} {u v E F : Set ι} {A B : Set (Set ι)} {p q : I}

/-- Whether `s` belongs to `A` depends only on `s ∩ E`. -/
def DeterminedBy (E : Set ι) (A : Set (Set ι)) : Prop :=
  ∀ ⦃s t : Set ι⦄, s ∩ E = t ∩ E → (s ∈ A ↔ t ∈ A)

theorem DeterminedBy.mono (h : DeterminedBy E A) (hEF : E ⊆ F) : DeterminedBy F A :=
  fun s t hst => h <| by
    rw [← inter_eq_right.2 hEF, ← inter_assoc, ← inter_assoc, hst]

theorem DeterminedBy.inter (hA : DeterminedBy E A) (hB : DeterminedBy E B) :
    DeterminedBy E (A ∩ B) := fun _ _ h => and_congr (hA h) (hB h)

theorem DeterminedBy.union (hA : DeterminedBy E A) (hB : DeterminedBy E B) :
    DeterminedBy E (A ∪ B) := fun _ _ h => or_congr (hA h) (hB h)

theorem DeterminedBy.compl (hA : DeterminedBy E A) : DeterminedBy E Aᶜ :=
  fun _ _ h => not_congr (hA h)

theorem DeterminedBy.sdiff (hA : DeterminedBy E A) (hB : DeterminedBy E B) :
    DeterminedBy E (A \ B) := hA.inter hB.compl

theorem DeterminedBy.mem_iff_inter_mem (hA : DeterminedBy E A) (s : Set ι) :
    s ∈ A ↔ s ∩ E ∈ A := hA <| by rw [inter_assoc, inter_self]

/-- A statement about finitely many memberships is an event. -/
theorem measurableSet_setOf_forall_mem (s : Set ι) (hs : s.Countable) :
    MeasurableSet {t : Set ι | ∀ i ∈ s, i ∈ t} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.biInter hs fun i _ => measurableSet_setOfPred.2 (measurable_set_mem i)

theorem measurableSet_setOf_mem (i : ι) : MeasurableSet {s : Set ι | i ∈ s} :=
  measurableSet_setOfPred.2 (measurable_set_mem i)

theorem determinedBy_setOf_mem (i : ι) : DeterminedBy {i} {s : Set ι | i ∈ s} :=
  fun s t h => by simpa using Set.ext_iff.1 h i

theorem measurable_inter_const (F : Set ι) : Measurable fun s : Set ι => s ∩ F :=
  measurable_set_iff.2 fun i => (measurable_set_mem i).and measurable_const

/-! ### Independence -/

/-- **Events that are determined by disjoint sets of elements are independent.** -/
theorem setBernoulli_real_inter_of_disjoint (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAE : DeterminedBy E A) (hBF : DeterminedBy F B) (h : Disjoint E F) :
    setBer(u, p).real (A ∩ B) = setBer(u, p).real A * setBer(u, p).real B := by
  set m : ι → MeasurableSpace (ι → Prop) := fun i => MeasurableSpace.comap (fun q => q i) ⊤
  have hle : ∀ i, m i ≤ MeasurableSpace.pi := fun i =>
    (measurable_pi_apply (X := fun _ : ι => Prop) i).comap_le
  have hind : iIndep m (infinitePi fun i : ι => Ber(i ∈ u, False, p)) :=
    iIndepFun_infinitePi (P := fun i : ι => Ber(i ∈ u, False, p)) (X := fun _ q => q)
      fun _ => measurable_id
  have hpre : ∀ (E : Set ι) (A : Set (Set ι)), MeasurableSet A → DeterminedBy E A →
      MeasurableSet[⨆ i ∈ E, m i] ((fun q : ι → Prop => {i | q i}) ⁻¹' A) := by
    intro E A hA hAE
    have hm : Measurable[⨆ i ∈ E, m i] fun q : ι → Prop => {i | q i} ∩ E := by
      refine (@measurable_set_iff _ _ (⨆ i ∈ E, m i) _).2 fun i => ?_
      by_cases hi : i ∈ E
      · have : Measurable[m i] fun q : ι → Prop => q i := comap_measurable _
        have h' := this.mono (le_iSup₂ (f := fun i (_ : i ∈ E) => m i) i hi) le_rfl
        simpa [hi] using h'
      · simp [hi]
    have : (fun q : ι → Prop => {i | q i}) ⁻¹' A = (fun q => {i | q i} ∩ E) ⁻¹' A :=
      Set.ext fun q => hAE.mem_iff_inter_mem _
    rw [this]
    exact hm hA
  have key := (Indep_iff _ _ _).1 (indep_iSup_of_disjoint hle hind h) _ _ (hpre E A hA hAE)
    (hpre F B hB hBF)
  rw [← preimage_inter] at key
  simp only [measureReal_def, setBernoulli_apply', key, ENNReal.toReal_mul]

/-- **Finitely many families of events determined by disjoint sets are independent.** -/
theorem setBernoulli_real_biInter {κ : Type*} {E : κ → Set ι} {A : κ → Set (Set ι)}
    (s : Finset κ) (hA : ∀ k ∈ s, MeasurableSet (A k)) (hAE : ∀ k ∈ s, DeterminedBy (E k) (A k))
    (h : (s : Set κ).PairwiseDisjoint E) :
    setBer(u, p).real (⋂ k ∈ s, A k) = ∏ k ∈ s, setBer(u, p).real (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ k ∈ s, k ∈ insert a s := fun k hk => mem_insert_of_mem hk
    have hdet : DeterminedBy (⋃ k ∈ s, E k) (⋂ k ∈ s, A k) := fun x y hxy => by
      simp only [mem_iInter]
      exact forall₂_congr fun k hk => (hAE k (hs k hk)).mono (subset_biUnion_of_mem
        (u := E) (mem_coe.2 hk)) hxy
    rw [set_biInter_insert, prod_insert ha, setBernoulli_real_inter_of_disjoint
      (hA a (mem_insert_self a s)) (s.measurableSet_biInter fun k hk => hA k (hs k hk))
      (hAE a (mem_insert_self a s)) hdet ?_, ih (fun k hk => hA k (hs k hk))
      (fun k hk => hAE k (hs k hk)) (h.subset (coe_subset.2 (subset_insert a s)))]
    refine disjoint_iUnion₂_right.2 fun k hk => ?_
    exact h (mem_coe.2 (mem_insert_self a s)) (mem_coe.2 (hs k hk)) (fun e => ha (e ▸ hk))

/-! ### Images and couplings -/

/-- Taking preimages is a measurable operation on sets. -/
@[fun_prop]
theorem measurable_set_preimage (g : κ → ι) : Measurable fun s : Set ι => g ⁻¹' s :=
  measurable_set_iff.2 fun a => measurable_set_mem (g a)

/-- The preimage of the random set under an injective map is again such a random set. -/
theorem setBernoulli_map_preimage {g : κ → ι} (hg : Function.Injective g) (u : Set ι) (p : I) :
    setBer(u, p).map (fun s => g ⁻¹' s) = setBer(g ⁻¹' u, p) := by
  have hm := measurable_set_preimage g
  have hsι : Measurable fun q : ι → Prop => {i | q i} :=
    measurable_set_iff.2 fun a => measurable_pi_apply a
  have hsκ : Measurable fun q : κ → Prop => {i | q i} :=
    measurable_set_iff.2 fun a => measurable_pi_apply a
  have h := map_infinitePi_infinitePi_of_inj (P := fun i : ι => Ber(i ∈ u, False, p)) hg
  have hr : Measurable fun (q : ι → Prop) a => q (g a) :=
    measurable_pi_iff.2 fun a => measurable_pi_apply (g a)
  have hc : (fun s : Set ι => g ⁻¹' s) ∘ (fun q : ι → Prop => {i | q i})
      = (fun q : κ → Prop => {i | q i}) ∘ fun q a => q (g a) := rfl
  rw [setBernoulli_eq_map, setBernoulli_eq_map, map_map hm hsι, hc, ← map_map hsκ hr, h]
  rfl

/-- An event about the preimage under `g` is determined by the range of `g`. -/
theorem determinedBy_preimage_preimage (g : κ → ι) (A : Set (Set κ)) :
    DeterminedBy (range g) ((fun s => g ⁻¹' s) ⁻¹' A) := fun s t h => by
  have : g ⁻¹' s = g ⁻¹' t := by
    rw [← preimage_inter_range, h, preimage_inter_range]
  simp only [Set.mem_preimage, this]

/-- The elements of `u` whose variable `U i` is at most `p`. -/
def uniformSample (u : Set ι) (p : I) (U : ι → I) : Set ι := {i | i ∈ u ∧ U i ≤ p}

theorem measurable_uniformSample (u : Set ι) (p : I) : Measurable (uniformSample u p) :=
  measurable_set_iff.2 fun i => by
    refine measurableSet_setOfPred.1 ?_
    by_cases hi : i ∈ u
    · simp only [uniformSample, mem_ofPred_eq, hi, true_and]
      exact measurableSet_le (measurable_pi_apply i) measurable_const
    · simp [uniformSample, hi]

private theorem map_volume_eq_bernoulli (P : Prop) (p : I) :
    (volume : Measure I).map (fun x => P ∧ x ≤ p) = Ber(P, False, p) := by
  have hm : Measurable fun x : I => P ∧ x ≤ p := by
    refine measurableSet_setOfPred.1 ?_
    by_cases hP : P
    · simp only [hP, true_and]
      exact measurableSet_Iic
    · simp [hP]
  have : ∀ a : Prop, DecidablePred (· ∈ ({a} : Set Prop)) := fun _ => Classical.decPred _
  by_cases hP : P
  · simp only [hP, true_and] at hm ⊢
    refine Measure.ext_of_singleton fun a => ?_
    rw [map_apply hm (MeasurableSet.singleton a)]
    by_cases ha : a
    · have h1 : (fun x : I => x ≤ p) ⁻¹' {a} = Iic p := by ext; simp [ha]
      rw [h1, unitInterval.volume_Iic, bernoulliMeasure_apply _ (MeasurableSet.singleton a)]
      simp [ha, ENNReal.ofReal]
      exact Real.toNNReal_of_nonneg p.2.1
    · have h1 : (fun x : I => x ≤ p) ⁻¹' {a} = Ioi p := by ext; simp [ha]
      rw [h1, unitInterval.volume_Ioi, bernoulliMeasure_apply _ (MeasurableSet.singleton a)]
      simp [ha, ENNReal.ofReal]
      exact Real.toNNReal_of_nonneg (sub_nonneg.2 p.2.2)
  · simp only [hP, false_and, Measure.map_const, measure_univ, one_smul]
    rw [bernoulliMeasure_def, ← add_smul]
    have : toNNReal p + toNNReal (σ p) = 1 := by
      ext
      simp
    rw [this, one_smul]

/-- **The monotone coupling**: the random set is obtained by comparing independent uniform
variables with `p`. -/
theorem setBernoulli_eq_map_uniform (u : Set ι) (p : I) :
    setBer(u, p) = (infinitePi fun _ : ι => (volume : Measure I)).map (uniformSample u p) := by
  have hm : ∀ i : ι, Measurable fun x : I => i ∈ u ∧ x ≤ p := fun i => by
    refine measurableSet_setOfPred.1 ?_
    by_cases hi : i ∈ u
    · simp only [hi, true_and]
      exact measurableSet_Iic
    · simp [hi]
  have h := infinitePi_map_pi (fun _ : ι => (volume : Measure I)) hm
  simp only [map_volume_eq_bernoulli] at h
  have hU : Measurable fun (x : ι → I) i => i ∈ u ∧ x i ≤ p :=
    measurable_pi_iff.2 fun i => (hm i).comp (measurable_pi_apply i)
  have hs : Measurable fun q : ι → Prop => {i | q i} :=
    measurable_set_iff.2 fun a => measurable_pi_apply a
  rw [setBernoulli_eq_map, ← h, map_map hs hU]
  rfl

/-- **An increasing event is more probable for larger `u` and `p`.** -/
theorem setBernoulli_mono (hA : MeasurableSet A) (hup : IsUpperSet A) (huv : u ⊆ v)
    (hpq : p ≤ q) : setBer(u, p).real A ≤ setBer(v, q).real A := by
  rw [measureReal_def, measureReal_def, setBernoulli_eq_map_uniform,
    setBernoulli_eq_map_uniform, map_apply (measurable_uniformSample _ _) hA,
    map_apply (measurable_uniformSample _ _) hA]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun U hU => ?_)
  have h : uniformSample u p U ⊆ uniformSample v q U := fun i hi => ⟨huv hi.1, hi.2.trans hpq⟩
  exact hup h hU

/-- The probability that finitely many given elements of `u` are all taken. -/
theorem setBernoulli_real_forall_mem {F : Finset ι} (hF : (F : Set ι) ⊆ u) (p : I) :
    setBer(u, p).real {s | ∀ i ∈ F, i ∈ s} = (p : ℝ) ^ F.card := by
  have hm : MeasurableSet {s : Set ι | ∀ i ∈ F, i ∈ s} :=
    measurableSet_setOf_forall_mem (F : Set ι) F.countable_toSet
  have h : uniformSample u p ⁻¹' {s | ∀ i ∈ F, i ∈ s} = (F : Set ι).pi fun _ => Iic p :=
    Set.ext fun U => forall₂_congr fun i hi => by simp [uniformSample, hF (mem_coe.2 hi)]
  rw [measureReal_def, setBernoulli_eq_map_uniform,
    map_apply (measurable_uniformSample _ _) hm, h, infinitePi_pi _ fun _ _ => measurableSet_Iic]
  simp [unitInterval.volume_Iic, p.2.1]

/-- A single element of `u` is taken with probability `p`. -/
theorem setBernoulli_real_setOf_mem {i : ι} (hi : i ∈ u) (p : I) :
    setBer(u, p).real {s | i ∈ s} = p := by
  simpa using setBernoulli_real_forall_mem (F := {i}) (by simpa using hi) p

/-- The probability that none of finitely many given elements of `u` is taken. -/
theorem setBernoulli_real_forall_notMem {F : Finset ι} (hF : (F : Set ι) ⊆ u) (p : I) :
    setBer(u, p).real {s | ∀ i ∈ F, i ∉ s} = (1 - p : ℝ) ^ F.card := by
  have hm : MeasurableSet {s : Set ι | ∀ i ∈ F, i ∉ s} := by
    have : {s : Set ι | ∀ i ∈ F, i ∉ s} = ⋂ i ∈ (F : Set ι), {s | i ∈ s}ᶜ := by
      ext; simp
    rw [this]
    exact MeasurableSet.biInter F.countable_toSet fun i _ => (measurableSet_setOf_mem i).compl
  have h : uniformSample u p ⁻¹' {s | ∀ i ∈ F, i ∉ s} = (F : Set ι).pi fun _ => Ioi p :=
    Set.ext fun U => forall₂_congr fun i hi => by simp [uniformSample, hF (mem_coe.2 hi)]
  rw [measureReal_def, setBernoulli_eq_map_uniform,
    map_apply (measurable_uniformSample _ _) hm, h, infinitePi_pi _ fun _ _ => measurableSet_Ioi]
  simp [unitInterval.volume_Ioi, p.2.2]

/-! ### Events of finitely many elements -/

/-- The part of the random set in `F` is `S`. -/
def patternEvent (F : Finset ι) (S : Finset F) : Set (Set ι) :=
  {s | Subtype.val ⁻¹' s = (S : Set F)}

theorem measurableSet_patternEvent (F : Finset ι) (S : Finset F) :
    MeasurableSet (patternEvent F S) := by
  have hm : Measurable fun s : Set ι => (Subtype.val ⁻¹' s : Set F) :=
    measurable_set_iff.2 fun a => measurable_set_mem a.1
  exact hm (Set.toFinite {(S : Set F)}).measurableSet

theorem determinedBy_patternEvent (F : Finset ι) (S : Finset F) :
    DeterminedBy (F : Set ι) (patternEvent F S) := fun s t h => by
  have : (Subtype.val ⁻¹' s : Set F) = Subtype.val ⁻¹' t :=
    Set.ext fun x => by
      have := Set.ext_iff.1 h x.1
      simpa using this
  simp only [patternEvent, mem_ofPred_eq, this]

/-- The set of the elements of `S`, as a subset of `ι`. -/
abbrev patternSet {F : Finset ι} (S : Finset F) : Set ι := Subtype.val '' (S : Set F)

theorem inter_eq_patternSet {F : Finset ι} {S : Finset F} {s : Set ι}
    (hs : s ∈ patternEvent F S) : s ∩ F = patternSet S := by
  rw [patternSet, ← show Subtype.val ⁻¹' s = (S : Set F) from hs]
  ext i
  simp [and_comm]

theorem patternSet_mem_patternEvent (F : Finset ι) (S : Finset F) :
    patternSet S ∈ patternEvent F S :=
  preimage_image_eq _ Subtype.val_injective

theorem DeterminedBy.mem_iff_patternSet {F : Finset ι} {S : Finset F} {s : Set ι}
    (hA : DeterminedBy (F : Set ι) A) (hs : s ∈ patternEvent F S) :
    s ∈ A ↔ patternSet S ∈ A := by
  refine hA ?_
  rw [inter_eq_patternSet hs, inter_eq_patternSet (patternSet_mem_patternEvent F S)]

open scoped Classical in
/-- The probability of the coins: `p` inside `u`, `0` outside. -/
noncomputable def coinProbability (u : Set ι) (p : I) (F : Finset ι) (i : F) : ℝ :=
  if (i : ι) ∈ u then p else 0

theorem coinProbability_nonneg (u : Set ι) (p : I) (F : Finset ι) (i : F) :
    0 ≤ coinProbability u p F i := by
  unfold coinProbability; split_ifs; exacts [p.2.1, le_rfl]

theorem coinProbability_le_one (u : Set ι) (p : I) (F : Finset ι) (i : F) :
    coinProbability u p F i ≤ 1 := by
  unfold coinProbability; split_ifs; exacts [p.2.2, zero_le_one]

theorem setBernoulli_real_patternEvent [DecidableEq ι] (u : Set ι) (p : I) (F : Finset ι)
    (S : Finset F) :
    setBer(u, p).real (patternEvent F S) = coinWeight (coinProbability u p F) S := by
  classical
  have hm : Measurable fun s : Set ι => (Subtype.val ⁻¹' s : Set F) :=
    measurable_set_iff.2 fun a => measurable_set_mem a.1
  have h1 : setBer(u, p).real (patternEvent F S)
      = setBer((Subtype.val ⁻¹' u : Set F), p).real {(S : Set F)} := by
    rw [← setBernoulli_map_preimage Subtype.val_injective, measureReal_def, measureReal_def,
      map_apply hm (Set.toFinite {(S : Set F)}).measurableSet]
    rfl
  rw [h1, coinWeight_eq_prod_ite]
  by_cases hS : (S : Set F) ⊆ Subtype.val ⁻¹' u
  · have h2 : ∀ i : F, (if i ∈ S then coinProbability u p F i else 1 - coinProbability u p F i)
        = (if i ∈ S then (p : ℝ) else 1) * if (i : ι) ∈ u ∧ i ∉ S then 1 - (p : ℝ) else 1 :=
      fun i => by
        unfold coinProbability
        by_cases hi : i ∈ S
        · have : (i : ι) ∈ u := hS hi
          simp [hi, this]
        · by_cases hu : (i : ι) ∈ u <;> simp [hi, hu]
    have h3 : ((Subtype.val ⁻¹' u : Set F) \ S).ncard
        = (univ.filter fun i : F => (i : ι) ∈ u ∧ i ∉ S).card := by
      rw [← ncard_coe_finset]
      congr 1
      ext i
      simp
    rw [setBernoulli_real_singleton p hS (Set.toFinite _), prod_congr rfl fun i _ => h2 i,
      prod_mul_distrib, ncard_coe_finset, h3, ← prod_filter, ← prod_filter, prod_const,
      prod_const, filter_univ_mem]
  · rw [measureReal_def, setBernoulli_singleton_of_not_subset p hS]
    obtain ⟨i, hiS, hiu⟩ := not_subset.1 hS
    refine (prod_eq_zero (mem_univ i) ?_).symm
    have hiu' : (i : ι) ∉ u := hiu
    rw [ite_eq_left (mem_coe.1 hiS), coinProbability, ite_eq_right hiu']

/-- An event is the disjoint union of its parts with a given pattern on `F`. -/
theorem measureReal_eq_sum_patternEvent [DecidableEq ι] (μ : Measure (Set ι)) [IsFiniteMeasure μ]
    (F : Finset ι) (hA : MeasurableSet A) :
    μ.real A = ∑ S, μ.real (patternEvent F S ∩ A) := by
  classical
  have h : A = ⋃ S ∈ (univ : Finset (Finset F)), patternEvent F S ∩ A := by
    ext s
    simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun hs => ⟨(Set.toFinite (Subtype.val ⁻¹' s : Set F)).toFinset, mem_univ _, ?_, hs⟩,
      fun ⟨_, _, h⟩ => h.2⟩
    exact (Set.Finite.coe_toFinset _).symm
  conv_lhs => rw [h]
  refine measureReal_biUnion_finset (fun S _ T _ hST => ?_)
    fun S _ => (measurableSet_patternEvent F S).inter hA
  refine Set.disjoint_left.2 fun s hS hT => hST ?_
  exact coe_injective (hS.1.symm.trans hT.1)

/-- For an event determined by `F`, a pattern on `F` decides it. -/
theorem DeterminedBy.patternEvent_inter {F : Finset ι} (hA : DeterminedBy (F : Set ι) A)
    (S : Finset F) [Decidable (patternSet S ∈ A)] :
    patternEvent F S ∩ A = if patternSet S ∈ A then patternEvent F S else ∅ := by
  split_ifs with h
  · exact inter_eq_left.2 fun s hs => (hA.mem_iff_patternSet hs).2 h
  · exact eq_empty_of_forall_notMem fun s hs => h ((hA.mem_iff_patternSet hs.1).1 hs.2)

open scoped Classical in
/-- **The probability of an event of finitely many elements** is a finite sum over coin
tosses. -/
theorem setBernoulli_real_eq_sum_coinWeight [DecidableEq ι] (u : Set ι) (p : I) (F : Finset ι)
    (hA : MeasurableSet A) (hAF : DeterminedBy (F : Set ι) A) :
    setBer(u, p).real A
      = ∑ S, coinWeight (coinProbability u p F) S * if patternSet S ∈ A then 1 else 0 := by
  rw [measureReal_eq_sum_patternEvent _ F hA]
  refine sum_congr rfl fun S _ => ?_
  rw [hAF.patternEvent_inter]
  split_ifs
  · rw [setBernoulli_real_patternEvent, mul_one]
  · rw [measureReal_empty, mul_zero]

end PhysicsMath.Mathematics
