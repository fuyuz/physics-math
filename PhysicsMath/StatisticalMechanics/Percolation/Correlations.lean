module

public import PhysicsMath.Mathematics.BernoulliSetsCorrelation
public import PhysicsMath.StatisticalMechanics.Percolation.Basic

/-!
# Correlations: Harris' inequality and Russo's formula

Increasing events, which opening more bonds can only make true, are positively correlated. For an
increasing event of finitely many bonds the derivative of its probability in `p` is the expected
number of pivotal bonds.

## Physical assumptions
- Bond percolation (`Percolation/Basic.lean`).

## Main definitions
- `pivotalEvent`: the bond decides whether the event occurs

## Main results
- `harris`: `P(A) P(B) ≤ P(A ∩ B)` for increasing events
- `russo`: `d/dp P_p(A) = ∑_e P_p(e is pivotal for A)`
- `bondMeasure_real_pivotalEvent_inter_compl`: whether a bond is pivotal does not depend on its
  state

Not covered: the inequality of van den Berg and Kesten, and Russo's formula for events of
infinitely many bonds.

## References
- T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Proc. Camb. Philos. Soc. **56**, 13 (1960)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph Set unitInterval PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.Percolation

variable {V : Type*} {G : SimpleGraph V} {p : I} {A B : Set (Set (Sym2 V))} {e : Sym2 V}

/-- **Harris' inequality**: increasing events are positively correlated. -/
theorem harris (hA : MeasurableSet A) (hB : MeasurableSet B) (hAup : IsUpperSet A)
    (hBup : IsUpperSet B) :
    (bondMeasure G p).real A * (bondMeasure G p).real B ≤ (bondMeasure G p).real (A ∩ B) :=
  setBernoulli_real_mul_le_inter hA hB hAup hBup

/-- The bond `e` is **pivotal** for `A`: with `e` open `A` occurs, with `e` closed it does not. -/
def pivotalEvent (e : Sym2 V) (A : Set (Set (Sym2 V))) : Set (Set (Sym2 V)) :=
  {ω | insert e ω ∈ A ∧ ω \ {e} ∉ A}

theorem measurableSet_pivotalEvent (hA : MeasurableSet A) (e : Sym2 V) :
    MeasurableSet (pivotalEvent e A) := by
  have h1 : Measurable fun ω : Set (Sym2 V) => insert e ω :=
    measurable_set_iff.2 fun a => by
      simp only [mem_insert_iff]
      exact measurable_const.or (measurable_set_mem a)
  have h2 : Measurable fun ω : Set (Sym2 V) => ω \ {e} :=
    measurable_set_iff.2 fun a => by
      simp only [Set.mem_sdiff, mem_singleton_iff]
      exact (measurable_set_mem a).and measurable_const
  exact (h1 hA).inter (h2 hA).compl

theorem determinedBy_pivotalEvent {E : Set (Sym2 V)} (hA : DeterminedBy E A) (e : Sym2 V) :
    DeterminedBy (E \ {e}) (pivotalEvent e A) := fun s t h => by
  have h' : ∀ a ∈ E, a ≠ e → (a ∈ s ↔ a ∈ t) := fun a ha hae => by
    have := Set.ext_iff.1 h a
    simpa [ha, hae] using this
  have h1 : insert e s ∩ E = insert e t ∩ E := by
    ext a
    by_cases hae : a = e
    · simp [hae]
    · simp only [mem_inter_iff, mem_insert_iff, hae, false_or]
      exact and_congr_left fun ha => h' a ha hae
  have h2 : (s \ {e}) ∩ E = (t \ {e}) ∩ E := by
    ext a
    by_cases hae : a = e
    · simp [hae]
    · simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff, hae, not_false_eq_true,
        and_true]
      exact and_congr_left fun ha => h' a ha hae
  exact and_congr (hA h1) (not_congr (hA h2))

/-- A bond is pivotal and `A` fails iff it is pivotal and closed. -/
theorem pivotalEvent_inter_compl (A : Set (Set (Sym2 V))) (e : Sym2 V) :
    pivotalEvent e A ∩ Aᶜ = pivotalEvent e A ∩ {ω | e ∉ ω} := by
  ext ω
  refine and_congr_right fun h => ⟨fun hω he => hω ?_, fun he hω => h.2 ?_⟩
  · have := h.1
    rwa [insert_eq_of_mem he] at this
  · rwa [sdiff_singleton_eq_self he]

/-- **Whether a bond is pivotal is independent of its state**: `A` fails and `e` is pivotal with
probability `(1 - p) P(e pivotal)`. -/
theorem bondMeasure_real_pivotalEvent_inter_compl {E : Set (Sym2 V)} (hA : MeasurableSet A)
    (hAE : DeterminedBy E A) (he : e ∈ G.edgeSet) :
    (bondMeasure G p).real (pivotalEvent e A ∩ Aᶜ)
      = (1 - p) * (bondMeasure G p).real (pivotalEvent e A) := by
  classical
  have hclosed : MeasurableSet {ω : Set (Sym2 V) | e ∉ ω} :=
    (measurableSet_setOfPred.2 (measurable_set_mem e)).compl
  have hdet : DeterminedBy {e} {ω : Set (Sym2 V) | e ∉ ω} := fun s t h => by
    have := Set.ext_iff.1 h e
    simpa using not_congr this
  have h1 : (bondMeasure G p).real {ω | e ∉ ω} = 1 - p := by
    have := setBernoulli_real_forall_notMem (u := G.edgeSet) (F := {e}) (by simpa using he) p
    unfold bondMeasure
    simpa using this
  rw [pivotalEvent_inter_compl, mul_comm, ← h1]
  exact setBernoulli_real_inter_of_disjoint (measurableSet_pivotalEvent hA e) hclosed
    (determinedBy_pivotalEvent hAE e) hdet disjoint_sdiff_left

/-- **Russo's formula** for an increasing event of finitely many bonds `F`:
`d/dp P_p(A) = ∑_{e ∈ F} P_p(e is pivotal for A)`. -/
theorem russo {F : Finset (Sym2 V)} (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet) (hA : MeasurableSet A)
    (hup : IsUpperSet A) (hAF : DeterminedBy (F : Set (Sym2 V)) A) (p : I) :
    HasDerivWithinAt (fun x => (bondMeasure G (projIcc 0 1 zero_le_one x)).real A)
      (∑ e ∈ F, (bondMeasure G p).real (pivotalEvent e A)) (Icc 0 1) p := by
  classical
  set f : Finset F → ℝ := fun S => if patternSet S ∈ A then 1 else 0 with hf
  have hprob : ∀ q : I, coinProbability G.edgeSet q F = fun _ => (q : ℝ) := fun q => by
    funext i
    exact ite_eq_left (hF i.2)
  have hpoly : ∀ q : I, (bondMeasure G q).real A
      = ∑ S, coinWeight (fun _ : F => (q : ℝ)) S * f S := fun q => by
    rw [bondMeasure, setBernoulli_real_eq_sum_coinWeight _ q F hA hAF, hprob]
  have hd := (hasDerivAt_sum_coinWeight_const f p).hasDerivWithinAt (s := Icc 0 1)
  refine (hd.congr (fun x hx => ?_) ?_).congr_deriv ?_
  · rw [hpoly, projIcc_of_mem _ hx]
  · rw [hpoly, projIcc_val]
  rw [← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpiv : DeterminedBy (F : Set (Sym2 V)) (pivotalEvent (i : Sym2 V) A) :=
    (determinedBy_pivotalEvent hAF _).mono sdiff_subset
  rw [bondMeasure, setBernoulli_real_eq_sum_coinWeight _ p F
    (measurableSet_pivotalEvent hA _) hpiv, hprob]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : patternSet (insert i S) = insert (i : Sym2 V) (patternSet S) := by
    simp only [patternSet, Finset.coe_insert, image_insert_eq]
  have h2 : patternSet (S.erase i) = patternSet S \ {(i : Sym2 V)} := by
    simp only [patternSet, Finset.coe_erase, image_sdiff Subtype.val_injective, image_singleton]
  have hmono : patternSet S \ {(i : Sym2 V)} ∈ A → insert (i : Sym2 V) (patternSet S) ∈ A :=
    hup (sdiff_subset.trans (subset_insert _ _))
  congr 1
  simp only [hf, h1, h2, pivotalEvent, mem_ofPred_eq]
  by_cases ha : insert (i : Sym2 V) (patternSet S) ∈ A <;>
    by_cases hb : patternSet S \ {(i : Sym2 V)} ∈ A
  all_goals simp_all

end PhysicsMath.StatisticalMechanics.Percolation
