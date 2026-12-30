module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import PhysicsMath.Mathematics.BernoulliSets

/-!
# Zero-one law and correlation inequality for random sets

Consequences of the approximation of an event of `setBer(u, p)` by events of finitely many
elements. Pure mathematics; no physical assumption is used.

## Main results
- `exists_determinedBy_measureReal_symmDiff_lt`: approximation by events of finitely many
  elements
- `setBernoulli_real_eq_zero_or_one`: the zero-one law
- `setBernoulli_real_mul_le_inter`: **Harris' inequality** for increasing events

## References
- T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Proc. Camb. Philos. Soc. **56**, 13 (1960)
-/

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Finset unitInterval Set
open scoped symmDiff

namespace PhysicsMath.Mathematics

variable {ι : Type*} {u : Set ι} {A B : Set (Set ι)} {p : I}

/-! ### Approximation and its consequences -/

/-- **Every event can be approximated by events of finitely many elements.** -/
theorem exists_determinedBy_measureReal_symmDiff_lt (μ : Measure (Set ι)) [IsFiniteMeasure μ]
    (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ι) (B : Set (Set ι)),
      MeasurableSet B ∧ DeterminedBy (F : Set ι) B ∧ μ.real (B ∆ A) < ε := by
  classical
  set C : Set (Set (Set ι)) :=
    {B | MeasurableSet B ∧ ∃ F : Finset ι, DeterminedBy (F : Set ι) B} with hC
  have hring : IsSetRing C := by
    refine ⟨⟨MeasurableSet.empty, ∅, fun _ _ _ => Iff.rfl⟩, ?_, ?_⟩
    · rintro s t ⟨hs, F, hF⟩ ⟨ht, G, hG⟩
      refine ⟨hs.union ht, F ∪ G, ?_⟩
      rw [coe_union]
      exact (hF.mono Set.subset_union_left).union (hG.mono Set.subset_union_right)
    · rintro s t ⟨hs, F, hF⟩ ⟨ht, G, hG⟩
      refine ⟨hs.diff ht, F ∪ G, ?_⟩
      rw [coe_union]
      exact (hF.mono Set.subset_union_left).sdiff (hG.mono Set.subset_union_right)
  have hcover : ∃ D : Set (Set (Set ι)), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, countable_singleton _, ?_, by simp⟩
    rintro _ rfl
    exact ⟨MeasurableSet.univ, ∅, fun _ _ _ => Iff.rfl⟩
  have hgen : (inferInstance : MeasurableSpace (Set ι)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm (fun s hs => ?_) (MeasurableSpace.generateFrom_le fun s hs => hs.1)
    have hm : @Measurable _ _ (MeasurableSpace.generateFrom C) _ (id : Set ι → Set ι) := by
      refine (@measurable_set_iff _ _ (MeasurableSpace.generateFrom C) _).2 fun i => ?_
      refine (@measurableSet_setOfPred _ (MeasurableSpace.generateFrom C) _).1 ?_
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨measurableSet_setOfPred.2 (measurable_set_mem i), {i}, fun s t h => ?_⟩
      have := Set.ext_iff.1 h i
      simpa using this
    exact hm hs
  obtain ⟨B, ⟨hB, F, hF⟩, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ) hring hcover hgen hA (ENNReal.ofReal_pos.2 hε)
  refine ⟨F, B, hB, hF, ?_⟩
  rw [measureReal_def]
  exact ENNReal.toReal_lt_of_lt_ofReal hlt

private theorem abs_measureReal_sub_le (μ : Measure (Set ι)) [IsFiniteMeasure μ]
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |μ.real A - μ.real B| ≤ μ.real (A ∆ B) :=
  abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hB.nullMeasurableSet

/-- **The zero-one law**: an event that no finite set of elements can change has probability
`0` or `1`. -/
theorem setBernoulli_real_eq_zero_or_one (hA : MeasurableSet A)
    (h : ∀ F : Finset ι, DeterminedBy (F : Set ι)ᶜ A) :
    setBer(u, p).real A = 0 ∨ setBer(u, p).real A = 1 := by
  set μ := setBer(u, p) with hμ
  have key : |μ.real A - μ.real A * μ.real A| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨F, B, hB, hBF, hlt⟩ :=
      exists_determinedBy_measureReal_symmDiff_lt μ hA (half_pos hε)
    have hind : μ.real (B ∩ A) = μ.real B * μ.real A :=
      setBernoulli_real_inter_of_disjoint hB hA hBF (h F) disjoint_compl_right
    have h1 : |μ.real B - μ.real A| ≤ ε / 2 := (abs_measureReal_sub_le μ hB hA).trans hlt.le
    have h2 : |μ.real (B ∩ A) - μ.real A| ≤ ε / 2 := by
      refine (abs_measureReal_sub_le μ (hB.inter hA) hA).trans (le_trans ?_ hlt.le)
      refine measureReal_mono fun s hs => ?_
      rw [Set.mem_symmDiff] at hs ⊢
      rcases hs with ⟨hs, hs'⟩ | ⟨hs, hs'⟩
      · exact absurd hs.2 hs'
      · exact Or.inr ⟨hs, fun hb => hs' ⟨hb, hs⟩⟩
    have h3 : |(μ.real B - μ.real A) * μ.real A| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg (measureReal_nonneg (μ := μ) (s := A))]
      exact (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one).trans h1
    have h4 : μ.real A - μ.real A * μ.real A
        = (μ.real B - μ.real A) * μ.real A - (μ.real (B ∩ A) - μ.real A) := by
      rw [hind]; ring
    rw [h4, zero_add]
    exact (abs_sub _ _).trans (by linarith)
  have h0 : μ.real A * (1 - μ.real A) = 0 := by
    rw [mul_one_sub]
    exact abs_nonpos_iff.1 key
  rcases mul_eq_zero.1 h0 with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h).symm

/-- **Harris' inequality**: two increasing events are positively correlated. -/
theorem setBernoulli_real_mul_le_inter (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAup : IsUpperSet A) (hBup : IsUpperSet B) :
    setBer(u, p).real A * setBer(u, p).real B ≤ setBer(u, p).real (A ∩ B) := by
  classical
  set μ := setBer(u, p) with hμ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨F₁, A', hA', hAF, hAlt⟩ := exists_determinedBy_measureReal_symmDiff_lt μ hA hε4
  obtain ⟨F₂, B', hB', hBF, hBlt⟩ := exists_determinedBy_measureReal_symmDiff_lt μ hB hε4
  set F := F₁ ∪ F₂ with hF
  replace hAF : DeterminedBy (F : Set ι) A' :=
    hAF.mono (by rw [hF, coe_union]; exact Set.subset_union_left)
  replace hBF : DeterminedBy (F : Set ι) B' :=
    hBF.mono (by rw [hF, coe_union]; exact Set.subset_union_right)
  set w : Finset F → ℝ := coinWeight (coinProbability u p F) with hw
  have hwμ : ∀ S, μ.real (patternEvent F S) = w S := fun S =>
    setBernoulli_real_patternEvent u p F S
  have hw0 : ∀ S, 0 ≤ w S := fun S => (hwμ S) ▸ measureReal_nonneg
  -- The probability of `C` if the part in `F` is `S` and the rest is random.
  set cond : Set (Set ι) → Finset F → ℝ :=
    fun C S => μ.real {t | patternSet S ∪ (t \ F) ∈ C} with hcond
  have hrest : ∀ C : Set (Set ι), MeasurableSet C → ∀ S : Finset F,
      MeasurableSet {t : Set ι | patternSet S ∪ (t \ F) ∈ C} := fun C hC S => by
    have hm : Measurable fun t : Set ι => patternSet S ∪ (t \ F) :=
      measurable_set_iff.2 fun i => measurableSet_setOfPred.1 <| by
        simp only [Set.mem_union, Set.mem_sdiff, Set.ofPred_or, Set.ofPred_and]
        exact (MeasurableSet.const _).union
          ((measurableSet_setOfPred.2 (measurable_set_mem i)).inter (MeasurableSet.const _))
    exact hm hC
  have hsplit : ∀ C : Set (Set ι), MeasurableSet C → ∀ S,
      μ.real (patternEvent F S ∩ C) = w S * cond C S := fun C hC S => by
    have heq : patternEvent F S ∩ C
        = patternEvent F S ∩ {t | patternSet S ∪ (t \ F) ∈ C} := by
      ext s
      refine and_congr_right fun hs => ?_
      change s ∈ C ↔ patternSet S ∪ (s \ F) ∈ C
      rw [← inter_eq_patternSet hs, inter_union_sdiff]
    have hdet : DeterminedBy (F : Set ι)ᶜ {t : Set ι | patternSet S ∪ (t \ F) ∈ C} :=
      fun s t h => by
        have : s \ (F : Set ι) = t \ F := by simpa [Set.sdiff_eq] using h
        simp only [mem_ofPred_eq, this]
    rw [heq, setBernoulli_real_inter_of_disjoint (measurableSet_patternEvent F S)
      (hrest C hC S) (determinedBy_patternEvent F S) hdet disjoint_compl_right, hwμ]
  have htot : ∀ C : Set (Set ι), MeasurableSet C → μ.real C = ∑ S, w S * cond C S :=
    fun C hC => by
      rw [measureReal_eq_sum_patternEvent μ F hC]
      exact sum_congr rfl fun S _ => hsplit C hC S
  have hmono : ∀ C : Set (Set ι), IsUpperSet C → Monotone (cond C) := fun C hC S T hST =>
    measureReal_mono fun t ht => hC (union_subset_union_left _ (image_mono (coe_subset.2 hST))) ht
  have harris := sum_coinWeight_mul_le (coinProbability_nonneg u p F)
    (coinProbability_le_one u p F) (hmono A hAup) (hmono B hBup)
  rw [← hw, ← htot A hA, ← htot B hB] at harris
  -- Compare the conditional probabilities with the indicators of the approximations.
  set ind : Set (Set ι) → Finset F → ℝ := fun C S => if patternSet S ∈ C then 1 else 0 with hind
  have herr : ∀ C C' : Set (Set ι), MeasurableSet C → MeasurableSet C' →
      DeterminedBy (F : Set ι) C' → ∑ S, w S * |cond C S - ind C' S| ≤ μ.real (C' ∆ C) := by
    intro C C' hC hC' hCF
    rw [measureReal_eq_sum_patternEvent μ F (hC'.symmDiff hC)]
    refine sum_le_sum fun S _ => ?_
    have h1 : μ.real (patternEvent F S ∩ C') = w S * ind C' S := by
      rw [hCF.patternEvent_inter, hind]
      dsimp only
      split_ifs
      · rw [hwμ, mul_one]
      · rw [measureReal_empty, mul_zero]
    rw [← abs_of_nonneg (hw0 S), ← abs_mul, mul_sub, ← hsplit C hC, ← h1,
      abs_sub_comm, inter_symmDiff_distrib_left]
    exact abs_measureReal_sub_le μ ((measurableSet_patternEvent F S).inter hC')
      ((measurableSet_patternEvent F S).inter hC)
  have hA1 := (herr A A' hA hA' hAF).trans hAlt.le
  have hB1 := (herr B B' hB hB' hBF).trans hBlt.le
  have h01 : ∀ C S, 0 ≤ cond C S ∧ cond C S ≤ 1 := fun C S =>
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hprod : ∑ S, w S * (cond A S * cond B S)
      ≤ ∑ S, w S * (ind A' S * ind B' S) + (ε / 4 + ε / 4) := by
    refine le_trans ?_ (add_le_add_right (add_le_add hA1 hB1) _)
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 S)
    have h1 : cond A S * cond B S - ind A' S * ind B' S
        = cond A S * (cond B S - ind B' S) + ind B' S * (cond A S - ind A' S) := by ring
    have h2 : cond A S * (cond B S - ind B' S) ≤ |cond B S - ind B' S| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (h01 A S).1).trans
        (mul_le_of_le_one_left (abs_nonneg _) (h01 A S).2)
    have h3 : ind B' S * (cond A S - ind A' S) ≤ |cond A S - ind A' S| := by
      have : 0 ≤ ind B' S ∧ ind B' S ≤ 1 := by
        rw [hind]; dsimp only; split_ifs <;> simp
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) this.1).trans
        (mul_le_of_le_one_left (abs_nonneg _) this.2)
    linarith
  have hAB : ∑ S, w S * (ind A' S * ind B' S) = μ.real (A' ∩ B') := by
    rw [measureReal_eq_sum_patternEvent μ F (hA'.inter hB')]
    refine sum_congr rfl fun S _ => ?_
    rw [(hAF.inter hBF).patternEvent_inter, hind]
    by_cases h1 : patternSet S ∈ A' <;> by_cases h2 : patternSet S ∈ B' <;>
      simp [h1, h2, hwμ]
  have hfin : μ.real (A' ∩ B') ≤ μ.real (A ∩ B) + (ε / 4 + ε / 4) := by
    have hsub : A' ∩ B' ⊆ (A ∩ B) ∪ ((A' ∆ A) ∪ (B' ∆ B)) := fun s hs => by
      simp only [Set.mem_union, mem_inter_iff, Set.mem_symmDiff]
      by_cases h1 : s ∈ A <;> by_cases h2 : s ∈ B <;> simp [h1, h2, hs.1, hs.2]
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    exact add_le_add_right ((measureReal_union_le _ _).trans (add_le_add hAlt.le hBlt.le)) _
  linarith [harris.trans hprod]

end PhysicsMath.Mathematics
