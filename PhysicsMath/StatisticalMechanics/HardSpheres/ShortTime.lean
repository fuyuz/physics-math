module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import PhysicsMath.StatisticalMechanics.HardSpheres.MatchedFlow

/-!
# The motion of hard spheres for a short time

For a time step `δ` and a bound `R` of the speeds, spheres that are further apart than
`ε + 2 R δ` cannot meet within `δ`. If no sphere has two others that close, the motion is that of
separate pairs (`stepFlow`). The step is measurable, injective and does not increase the volume.
The states in which it cannot be used have a volume of order `δ²`.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `phaseSpace ε N`: the states in which no spheres overlap; `separated ε N`: none touch
- `closePairs ε R δ z`, `stepFlow ε R δ z`
- `preStep ε R δ`, `goodStep ε R δ`, `goodSteps ε R δ n`: where the step, or `n` steps, can be
  used

## Main results
- `exists_motion_of_goodSteps`: there the spheres have a motion for the time `n δ`
- `volume_goodSteps_inter_preimage_le`: the steps do not increase the volume
- `exists_volume_nearTriples_le`: close triples have a volume of order `δ²`

## References
- R. K. Alexander, *Time evolution for infinitely many hard spheres*, Commun. Math. Phys. **49**
  (1976) 217
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N n : ℕ} {ε R δ T : ℝ} {z : State N} {i j k : Fin N}

/-! ## The phase space -/

/-- The states in which no two spheres overlap. -/
def phaseSpace (ε : ℝ) (N : ℕ) : Set (State N) :=
  {z | ∀ i j, i ≠ j → ε ^ 2 ≤ radiusSq ((z i).1 - (z j).1)}

/-- The states in which no two spheres overlap or touch. -/
def separated (ε : ℝ) (N : ℕ) : Set (State N) :=
  {z | ∀ i j, i ≠ j → ε ^ 2 < radiusSq ((z i).1 - (z j).1)}

theorem separated_subset_phaseSpace : separated ε N ⊆ phaseSpace ε N :=
  fun _ hz i j h => (hz i j h).le

theorem measurable_radiusSq_sub (i j : Fin N) :
    Measurable fun z : State N => radiusSq ((z i).1 - (z j).1) :=
  continuous_radiusSq.measurable.comp
    ((measurable_fst.comp (measurable_pi_apply i)).sub
      (measurable_fst.comp (measurable_pi_apply j)))

private theorem measurableSet_forall_pairs {P : Fin N → Fin N → State N → Prop}
    (h : ∀ i j, MeasurableSet {z | P i j z}) :
    MeasurableSet {z : State N | ∀ i j, i ≠ j → P i j z} := by
  have : {z : State N | ∀ i j, i ≠ j → P i j z} = ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {z | P i j z} := by
    ext z
    simp
  rw [this]
  exact .iInter fun i => .iInter fun j => .iInter fun _ => h i j

theorem measurableSet_phaseSpace (ε : ℝ) (N : ℕ) : MeasurableSet (phaseSpace ε N) :=
  measurableSet_forall_pairs fun i j =>
    measurableSet_le measurable_const (measurable_radiusSq_sub i j)

theorem measurableSet_separated (ε : ℝ) (N : ℕ) : MeasurableSet (separated ε N) :=
  measurableSet_forall_pairs fun i j =>
    measurableSet_lt measurable_const (measurable_radiusSq_sub i j)

private theorem volume_sphere_particle (hε : 0 < ε) (c : Space3) :
    volume {a : Particle | radiusSq (a.1 - c) = ε ^ 2} = 0 := by
  have h : {a : Particle | radiusSq (a.1 - c) = ε ^ 2}
      = ((fun y : Space3 => -c + y) ⁻¹' {r | r ⬝ᵥ r = ε ^ 2}) ×ˢ univ := by
    ext a
    simp [radiusSq_eq_dotProduct_self, neg_add_eq_sub]
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, measure_preimage_add,
    volume_dotProduct_self_eq hε, zero_mul]

/-- **Touching states have no volume.** -/
theorem volume_phaseSpace_diff_separated (hε : 0 < ε) :
    volume (phaseSpace ε N \ separated ε N) = 0 := by
  have h : phaseSpace ε N \ separated ε N ⊆ ⋃ i, ⋃ j, ⋃ _ : i ≠ j,
      {z : State N | radiusSq ((z i).1 - (z j).1) = ε ^ 2} := by
    rintro z ⟨h1, h2⟩
    simp only [separated, mem_ofPred_eq, not_forall, not_lt] at h2
    obtain ⟨i, j, hij, h3⟩ := h2
    simp only [mem_iUnion]
    exact ⟨i, j, hij, le_antisymm h3 (h1 i j hij)⟩
  refine measure_mono_null h (measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => ?_)
  set E : Set (State N) := {z | radiusSq ((z i).1 - (z j).1) = ε ^ 2} with hE
  have hEm : MeasurableSet E := measurableSet_eq_fun (measurable_radiusSq_sub i j)
    measurable_const
  have hm : Measurable (E.indicator (1 : State N → ℝ≥0∞)) := measurable_one.indicator hEm
  rw [← lintegral_indicator_one hEm, ← lintegral_zero (μ := (volume : Measure (State N))),
    volume_pi]
  refine lintegral_eq_of_lmarginal_eq {i} hm measurable_const (funext fun z => ?_)
  rw [lmarginal_singleton, lmarginal_singleton]
  dsimp only
  rw [lintegral_zero]
  have h0 : ∀ᵐ a : Particle, a ∉ {a : Particle | radiusSq (a.1 - (z j).1) = ε ^ 2} :=
    measure_eq_zero_iff_ae_notMem.1 (volume_sphere_particle hε _)
  refine (lintegral_congr_ae (h0.mono fun a ha => ?_)).trans lintegral_zero
  refine indicator_of_notMem (fun h => ha ?_) _
  have h' : radiusSq ((Function.update z i a i).1 - (Function.update z i a j).1) = ε ^ 2 := h
  rwa [Function.update_self, Function.update_of_ne hij.symm] at h'

/-! ## The step -/

/-- The pairs of spheres that are close enough to meet within the time `δ`, if no sphere is
faster than `R`. -/
noncomputable def closePairs (ε R δ : ℝ) (z : State N) : Fin N → Fin N → Bool := fun i j =>
  decide (i ≠ j ∧ radiusSq ((z i).1 - (z j).1) ≤ (ε + 2 * R * δ) ^ 2)

/-- **The step of the time `δ`**: the close pairs move as isolated pairs, the others freely. -/
noncomputable def stepFlow (ε R δ : ℝ) (z : State N) : State N :=
  matchedFlow ε (closePairs ε R δ z) δ z

theorem closePairs_eq_true :
    closePairs ε R δ z i j = true ↔
      i ≠ j ∧ radiusSq ((z i).1 - (z j).1) ≤ (ε + 2 * R * δ) ^ 2 := by
  rw [closePairs, decide_eq_true_eq]

theorem measurable_closePairs (ε R δ : ℝ) :
    Measurable (closePairs (N := N) ε R δ) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  refine measurable_to_countable' fun b => ?_
  have h : MeasurableSet {z : State N | closePairs ε R δ z i j = true} := by
    simp only [closePairs_eq_true]
    exact (MeasurableSet.const (i ≠ j)).inter
      (measurableSet_le (measurable_radiusSq_sub i j) measurable_const)
  cases b
  · have : (fun z : State N => closePairs ε R δ z i j) ⁻¹' {false}
        = {z | closePairs ε R δ z i j = true}ᶜ := by
      ext z
      simp
    rw [this]
    exact h.compl
  · exact h

theorem measurable_matchedFlow (ε : ℝ) (G : Fin N → Fin N → Bool) (t : ℝ) :
    Measurable (matchedFlow ε G t) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold matchedFlow
  split
  · have h := (measurable_pairState ε t).comp ((measurable_pi_apply (X := fun _ : Fin N =>
      Particle) i).prodMk (measurable_pi_apply (mate G i)))
    exact h
  · exact (measurePreserving_drift t).measurable.comp (measurable_pi_apply i)

theorem measurable_stepFlow (ε R δ : ℝ) : Measurable (stepFlow (N := N) ε R δ) := by
  have h : Measurable fun p : State N × (Fin N → Fin N → Bool) => matchedFlow ε p.2 δ p.1 :=
    measurable_from_prod_countable_left fun G => measurable_matchedFlow ε G δ
  exact h.comp (measurable_id.prodMk (measurable_closePairs ε R δ))

noncomputable section

/-- The states with separated spheres, the kinetic energy at most `R²/2`, and no sphere close to
two others. -/
def preStep (ε R δ : ℝ) : Set (State N) :=
  {z | z ∈ separated ε N ∧ ∑ i, radiusSq (z i).2 ≤ R ^ 2 ∧ IsMatching (closePairs ε R δ z)}

/-- The states in which the step is used: moreover, no spheres touch at its end. -/
def goodStep (ε R δ : ℝ) : Set (State N) :=
  preStep ε R δ ∩ stepFlow ε R δ ⁻¹' separated ε N

/-- The states from which `n` steps in a row can be used. -/
def goodSteps (ε R δ : ℝ) (n : ℕ) : Set (State N) :=
  {z | ∀ k < n, (stepFlow ε R δ)^[k] z ∈ goodStep ε R δ}

end

theorem measurableSet_preStep (ε R δ : ℝ) : MeasurableSet (preStep (N := N) ε R δ) := by
  change MeasurableSet (separated ε N ∩ ({z : State N | ∑ i, radiusSq (z i).2 ≤ R ^ 2}
    ∩ closePairs ε R δ ⁻¹' {G | IsMatching G}))
  refine (measurableSet_separated ε N).inter (MeasurableSet.inter ?_ ?_)
  · refine measurableSet_le (Finset.measurable_sum _ fun i _ => ?_) measurable_const
    exact continuous_radiusSq.measurable.comp (measurable_snd.comp (measurable_pi_apply i))
  · exact measurable_closePairs ε R δ
      (Set.toFinite {G : Fin N → Fin N → Bool | IsMatching G}).measurableSet

theorem measurableSet_goodStep (ε R δ : ℝ) : MeasurableSet (goodStep (N := N) ε R δ) :=
  (measurableSet_preStep ε R δ).inter (measurable_stepFlow ε R δ (measurableSet_separated ε N))

theorem measurableSet_goodSteps (ε R δ : ℝ) (n : ℕ) :
    MeasurableSet (goodSteps (N := N) ε R δ n) := by
  have : goodSteps (N := N) ε R δ n
      = ⋂ k, ⋂ _ : k < n, (stepFlow ε R δ)^[k] ⁻¹' goodStep ε R δ := by
    ext z
    simp [goodSteps]
  rw [this]
  exact .iInter fun k => .iInter fun _ =>
    (measurable_stepFlow ε R δ).iterate k (measurableSet_goodStep ε R δ)

/-! ## The motion during a step -/

private theorem admissible_of_separated (hz : z ∈ separated ε N) :
    ∀ i j, closePairs ε R δ z i j = true → Admissible ε (z i - z j) := by
  intro i j h
  refine admissible_of_lt ?_
  rw [← radiusSq_eq_dotProduct_self]
  exact hz i j (closePairs_eq_true.1 h).1

/-- Spheres that are not paired stay apart during the step. -/
private theorem apart_of_not_close (hε : 0 < ε) (hR : 0 ≤ R) (hz : z ∈ preStep ε R δ)
    (hij : i ≠ j) (h : closePairs ε R δ z i j = false) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    ε ^ 2 < radiusSq ((matchedFlow ε (closePairs ε R δ z) t z i).1
      - (matchedFlow ε (closePairs ε R δ z) t z j).1) := by
  obtain ⟨hs, hE, hG⟩ := hz
  set G := closePairs ε R δ z with hGdef
  have h0 := matchedFlow_zero (admissible_of_separated (R := R) (δ := δ) hs)
  have hmove : ∀ k, radius ((matchedFlow ε G t z k).1 - (z k).1) ≤ R * t := by
    intro k
    have := radius_sub_le_of_free (f := fun t => (matchedFlow ε G t z k).1)
      (u := fun t => (matchedFlow ε G t z k).2) (s := 0) (t := t) hR
      (continuous_matchedFlow_fst ε G z k).continuousOn
      (fun r _ => (matchedFlow_after ε G r z k).mono fun q hq => hq.2)
      (fun r _ => radiusSq_matchedFlow_le hG hε.ne' hE r k) ht.1
    rw [h0, sub_zero] at this
    exact this
  have hfar : ε + 2 * R * δ < radius ((z i).1 - (z j).1) := by
    have h1 : ¬radiusSq ((z i).1 - (z j).1) ≤ (ε + 2 * R * δ) ^ 2 := fun h' => by
      rw [hGdef, closePairs_eq_true.2 ⟨hij, h'⟩] at h
      exact Bool.false_ne_true h.symm
    rw [← radius_sq] at h1
    exact lt_of_pow_lt_pow_left₀ 2 (radius_nonneg _) (not_le.1 h1)
  set a := (matchedFlow ε G t z i).1 with ha
  set b := (matchedFlow ε G t z j).1 with hb
  have h1 : radius ((z i).1 - (z j).1)
      ≤ radius (a - b) + radius (a - (z i).1) + radius (b - (z j).1) := by
    have e : (z i).1 - (z j).1 = (a - b) + -(a - (z i).1) + (b - (z j).1) := by abel
    rw [e]
    refine (radius_add_le _ _).trans (add_le_add_left ?_ _)
    exact (radius_add_le _ _).trans_eq (by rw [radius_neg])
  have h2 : ε < radius (a - b) := by
    have h3 := hmove i
    have h4 := hmove j
    have h5 : R * t ≤ R * δ := mul_le_mul_of_nonneg_left ht.2 hR
    rw [← ha] at h3
    rw [← hb] at h4
    linarith
  rw [← radius_sq]
  exact pow_lt_pow_left₀ h2 hε.le two_ne_zero

/-- **The motion during one step**, from a state in `preStep`. Every sphere touches at most one
other one, and there are finitely many times of contact. -/
theorem isHardSphereMotion_step (hε : 0 < ε) (hR : 0 ≤ R) (hz : z ∈ preStep ε R δ) :
    IsHardSphereMotion ε δ (fun t i => (matchedFlow ε (closePairs ε R δ z) t z i).1)
        (fun t i => (matchedFlow ε (closePairs ε R δ z) t z i).2)
      ∧ (∀ t ∈ Icc 0 δ, HasBinaryContacts ε
          fun i => (matchedFlow ε (closePairs ε R δ z) t z i).1)
      ∧ {t ∈ Icc 0 δ | ∃ i j, InContact ε
          (fun i => (matchedFlow ε (closePairs ε R δ z) t z i).1) i j}.Finite := by
  set G := closePairs ε R δ z with hGdef
  have hs := hz.1
  have hG : IsMatching G := hz.2.2
  have hA := admissible_of_separated (R := R) (δ := δ) hs
  have hfree : ∀ i j, i ≠ j → G i j = false → ∀ t ∈ Icc 0 δ,
      ε ^ 2 < radiusSq ((matchedFlow ε G t z i).1 - (matchedFlow ε G t z j).1) :=
    fun i j hij h t ht => apart_of_not_close hε hR hz hij h ht
  have hpaired : ∀ t ∈ Icc 0 δ, ∀ i j,
      InContact ε (fun i => (matchedFlow ε G t z i).1) i j → G i j = true := by
    intro t ht i j hc
    by_contra h
    exact (hfree i j hc.1 (Bool.eq_false_iff.2 h) t ht).ne' hc.2
  refine ⟨isHardSphereMotion_matchedFlow hε hG hA hfree,
    fun t ht i j k h h' => hG.unique i j k (hpaired t ht i j h) (hpaired t ht i k h'), ?_⟩
  refine (finite_range fun p : Fin N × Fin N =>
    hitTime ε ((z p.1).1 - (z p.2).1) ((z p.1).2 - (z p.2).2)).subset ?_
  rintro t ⟨ht, i, j, hc⟩
  have h := hpaired t ht i j hc
  have h1 := hG.matchedFlow_eq (ε := ε) (t := t) (z := z) h
  have h2 : (billiard ε t (z i - z j)).1 ⬝ᵥ (billiard ε t (z i - z j)).1 = ε ^ 2 := by
    rw [← pairState_fst_sub, ← radiusSq_eq_dotProduct_self, ← h1.1, ← h1.2]
    exact hc.2
  have h3 : ε ^ 2 < (z i - z j).1 ⬝ᵥ (z i - z j).1 := by
    rw [← radiusSq_eq_dotProduct_self]
    exact hs i j hc.1
  exact ⟨(i, j), (billiard_contact hε h3 ht.1 h2).2.symm⟩

/-! ## Several steps -/

/-- **The motion during `n` steps**: it ends in the `n`-th iterate of the step. -/
theorem exists_motion_of_goodSteps (hε : 0 < ε) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hz : z ∈ separated ε N) (hn : z ∈ goodSteps ε R δ n) :
    ∃ x v : ℝ → Fin N → Space3, IsHardSphereMotion ε (n * δ) x v
      ∧ (∀ i, (x 0 i, v 0 i) = z i)
      ∧ (∀ i, (x (n * δ) i, v (n * δ) i) = (stepFlow ε R δ)^[n] z i)
      ∧ (stepFlow ε R δ)^[n] z ∈ separated ε N
      ∧ (∀ t ∈ Icc 0 (n * δ), HasBinaryContacts ε (x t))
      ∧ {t ∈ Icc 0 (n * δ) | ∃ i j, InContact ε (x t) i j}.Finite := by
  induction n with
  | zero =>
    have hno : ∀ i j, ¬InContact ε (fun i => (z i).1) i j := fun i j h =>
      (hz i j h.1).ne' h.2
    have h00 : ((0 : ℕ) : ℝ) * δ = 0 := by rw [Nat.cast_zero, zero_mul]
    refine ⟨fun t i => (z i).1 + t • (z i).2, fun _ i => (z i).2, ?_, fun i => by simp,
      fun i => by simp, hz, ?_, ?_⟩
    · rw [h00]
      refine ⟨(by fun_prop : Continuous fun t : ℝ => fun i => (z i).1 + t • (z i).2).continuousOn,
        fun t ht i j hij => ?_, fun t ht => absurd ht (by simp), fun t ht => absurd ht (by simp),
        fun t ht => absurd ht (by simp), fun t ht => absurd ht (by simp),
        fun t ht => absurd ht (by simp), fun t ht => absurd ht (by simp),
        fun t ht => absurd ht (by simp), fun t ht => absurd ht (by simp)⟩
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      simpa using (hz i j hij).le
    · rw [h00]
      intro t ht i j k h
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      simp only [zero_smul, add_zero] at h
      exact absurd h (hno i j)
    · refine (finite_singleton (0 : ℝ)).subset fun t ht => ?_
      rw [h00] at ht
      exact le_antisymm ht.1.2 ht.1.1
  | succ n ih =>
    obtain ⟨x, v, hm, h0, hend, hsep, hbin, hfin⟩ := ih fun k hk => hn k (hk.trans n.lt_succ_self)
    set w := (stepFlow ε R δ)^[n] z with hw
    have hgood : w ∈ goodStep ε R δ := hn n n.lt_succ_self
    obtain ⟨hm', hbin', hfin'⟩ := isHardSphereMotion_step hε hR hgood.1
    have hw0 : matchedFlow ε (closePairs ε R δ w) 0 w = w :=
      matchedFlow_zero (admissible_of_separated hgood.1.1)
    have hnδ : (0 : ℝ) ≤ n * δ := mul_nonneg n.cast_nonneg hδ.le
    have hsucc : ((n + 1 : ℕ) : ℝ) * δ = n * δ + δ := by push_cast; ring
    have hg := hm.glue hm' (funext fun i => by
        rw [hw0]; exact (congrArg Prod.fst (hend i)).symm) (funext fun i => by
        rw [hw0]; exact (congrArg Prod.snd (hend i)).symm) hnδ hδ.le
    rw [← hsucc] at hg
    have hiter : (stepFlow ε R δ)^[n + 1] z = stepFlow ε R δ w := by
      rw [Function.iterate_succ_apply', hw]
    have hlast : ¬((n + 1 : ℕ) : ℝ) * δ ≤ n * δ := by rw [hsucc]; linarith
    refine ⟨_, _, hg, fun i => ?_, fun i => ?_, hiter ▸ hgood.2, fun t ht => ?_, ?_⟩
    · simp only [ite_eq_left hnδ]
      exact h0 i
    · have e : ((n + 1 : ℕ) : ℝ) * δ - n * δ = δ := by rw [hsucc]; ring
      simp only [ite_eq_right hlast, e, hiter]
      rfl
    · by_cases h : t ≤ n * δ
      · simp only [ite_eq_left h]
        exact hbin t ⟨ht.1, h⟩
      · simp only [ite_eq_right h]
        refine hbin' _ ⟨sub_nonneg.2 (not_le.1 h).le, ?_⟩
        linarith [ht.2, hsucc]
    · refine (hfin.union (hfin'.image fun t => t + n * δ)).subset fun t ht => ?_
      obtain ⟨ht, hc⟩ := ht
      by_cases h : t ≤ n * δ
      · simp only [ite_eq_left h] at hc
        exact Or.inl ⟨⟨ht.1, h⟩, hc⟩
      · simp only [ite_eq_right h] at hc
        refine Or.inr ⟨t - n * δ, ⟨⟨sub_nonneg.2 (not_le.1 h).le, ?_⟩, hc⟩, sub_add_cancel _ _⟩
        linarith [ht.2, hsucc]

/-! ## The volume -/

/-- **A step is injective**: its end determines its start, since the motion can be reversed. -/
theorem injOn_stepFlow (hε : 0 < ε) (hR : 0 ≤ R) (hδ : 0 < δ) :
    InjOn (stepFlow (N := N) ε R δ) (goodStep ε R δ) := by
  intro z hz z' hz' heq
  set w := stepFlow ε R δ z with hw
  have hrev : ∀ y ∈ goodStep (N := N) ε R δ, stepFlow ε R δ y = w →
      ∃ x v : ℝ → Fin N → Space3, IsHardSphereMotion ε δ x v
        ∧ (∀ t ∈ Icc 0 δ, HasBinaryContacts ε (x t))
        ∧ x 0 = (fun i => (w i).1) ∧ v 0 = (fun i => -(w i).2)
        ∧ x δ = (fun i => (y i).1) ∧ v δ = (fun i => -(y i).2) := by
    intro y hy hyw
    obtain ⟨hm, hbin, -⟩ := isHardSphereMotion_step hε hR hy.1
    set x := fun t i => (matchedFlow ε (closePairs ε R δ y) t y i).1 with hx
    set v := fun t i => (matchedFlow ε (closePairs ε R δ y) t y i).2 with hv
    have h0 : matchedFlow ε (closePairs ε R δ y) 0 y = y :=
      matchedFlow_zero (admissible_of_separated hy.1.1)
    have hx0 : x 0 = fun i => (y i).1 := by simp only [hx, h0]
    have hv0 : v 0 = fun i => (y i).2 := by simp only [hv, h0]
    have hxd : x δ = fun i => (w i).1 := by rw [← hyw]; rfl
    have hvd : v δ = fun i => (w i).2 := by rw [← hyw]; rfl
    have hsepw : w ∈ separated ε N := hyw ▸ hy.2
    have hno : ∀ i j, ¬InContact ε (x 0) i j := fun i j h => by
      rw [hx0] at h
      exact (hy.1.1 i j h.1).ne' h.2
    have hr := hm.reverse le_rfl (Or.inr hno)
    have hin : incomingVelocity x v δ = v δ := by
      have hmem : δ ∈ Ioc 0 δ := ⟨hδ, le_rfl⟩
      obtain ⟨u, hu⟩ := hm.free_before δ hmem
      rw [incomingVelocity_eq hδ hu]
      refine funext fun i => (hm.velocity_of_no_contact δ hmem u hu i fun j h => ?_).symm
      rw [hxd] at h
      exact (hsepw i j h.1).ne' h.2
    refine ⟨_, _, hr, fun t ht => hbin _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, ?_, ?_, ?_, ?_⟩
    · rw [sub_zero, hxd]
    · simp only [sub_zero, hin, hvd]
      rfl
    · rw [sub_self, hx0]
    · simp only [sub_self, incomingVelocity_zero, hv0]
      rfl
  obtain ⟨x, v, hm, hbin, h1, h2, h3, h4⟩ := hrev z hz rfl
  obtain ⟨x', v', hm', -, h1', h2', h3', h4'⟩ := hrev z' hz' heq.symm
  have h := hm.unique hm' hε hbin (h1'.trans h1.symm) (h2'.trans h2.symm) ⟨hδ.le, le_rfl⟩
  rw [h3, h3', h4, h4'] at h
  funext i
  exact (Prod.ext (congrFun h.1 i) (neg_injective (congrFun h.2 i))).symm

/-- **A step does not increase the volume.** -/
theorem volume_goodStep_inter_preimage_le (hε : 0 < ε) (hR : 0 ≤ R) (hδ : 0 < δ)
    {E : Set (State N)} (hE : MeasurableSet E) :
    volume (goodStep ε R δ ∩ stepFlow ε R δ ⁻¹' E) ≤ volume E := by
  set A : (Fin N → Fin N → Bool) → Set (State N) := fun G =>
    (goodStep ε R δ ∩ stepFlow ε R δ ⁻¹' E) ∩ closePairs ε R δ ⁻¹' {G} with hA
  have hAm : ∀ G, MeasurableSet (A G) := fun G =>
    ((measurableSet_goodStep ε R δ).inter (measurable_stepFlow ε R δ hE)).inter
      (measurable_closePairs ε R δ (measurableSet_singleton G))
  have hsub : ∀ G, A G ⊆ goodStep ε R δ := fun G z hz => hz.1.1
  have hinj := injOn_stepFlow (N := N) hε hR hδ
  have : StandardBorelSpace (State N) := inferInstance
  set B := fun G => stepFlow ε R δ '' A G with hB
  have hBm : ∀ G, MeasurableSet (B G) := fun G =>
    MeasurableSet.image_of_measurable_injOn (hAm G) (measurable_stepFlow ε R δ)
      (hinj.mono (hsub G))
  have hle : ∀ G, volume (A G) ≤ volume (B G) := by
    intro G
    rcases (A G).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [h, measure_empty]
      exact zero_le
    have hG : IsMatching G := hy.2 ▸ hy.1.1.1.2.2
    have h1 : A G ⊆ matchedFlow ε G δ ⁻¹' B G ∩ pairDomain ε G := by
      intro z hz
      have hzG : closePairs ε R δ z = G := hz.2
      refine ⟨⟨z, hz, by rw [stepFlow, hzG]⟩, fun i j h => hz.1.1.1.1 i j fun hij => ?_⟩
      rw [hij, hG.irrefl] at h
      exact Bool.false_ne_true h
    have h2 := measurePreserving_matchedFlow hε hδ.le hG
    calc volume (A G)
        ≤ volume.restrict (pairDomain ε G) (matchedFlow ε G δ ⁻¹' B G) := by
          rw [Measure.restrict_apply' (measurableSet_pairDomain ε G)]
          exact measure_mono h1
      _ = volume.restrict (pairDomain ε G) (B G) :=
          h2.measure_preimage (hBm G).nullMeasurableSet
      _ ≤ volume (B G) := Measure.restrict_le_self _
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro G G' h
    refine disjoint_left.2 fun w hw hw' => h ?_
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨z', hz', he⟩ := hw'
    have := hinj (hsub G' hz') (hsub G hz) he
    rw [this] at hz'
    exact (show closePairs ε R δ z = G from hz.2).symm.trans hz'.2
  have hcover : goodStep ε R δ ∩ stepFlow ε R δ ⁻¹' E = ⋃ G, A G := by
    ext z
    simp [hA]
  have hBE : ⋃ G, B G ⊆ E := iUnion_subset fun G => by
    rintro w ⟨z, hz, rfl⟩
    exact hz.1.2
  calc volume (goodStep ε R δ ∩ stepFlow ε R δ ⁻¹' E) ≤ ∑' G, volume (A G) := by
        rw [hcover]
        exact measure_iUnion_le _
    _ ≤ ∑' G, volume (B G) := tsum_le_tsum hle
    _ = volume (⋃ G, B G) := (measure_iUnion hdisj hBm).symm
    _ ≤ volume E := measure_mono hBE

/-- **Several steps do not increase the volume.** -/
theorem volume_goodSteps_inter_preimage_le (hε : 0 < ε) (hR : 0 ≤ R) (hδ : 0 < δ) (n : ℕ)
    {E : Set (State N)} (hE : MeasurableSet E) :
    volume (goodSteps ε R δ n ∩ (stepFlow ε R δ)^[n] ⁻¹' E) ≤ volume E := by
  induction n generalizing E with
  | zero => exact measure_mono inter_subset_right
  | succ n ih =>
    have h : goodSteps ε R δ (n + 1) ∩ (stepFlow ε R δ)^[n + 1] ⁻¹' E
        ⊆ goodStep ε R δ ∩ stepFlow ε R δ ⁻¹'
          (goodSteps ε R δ n ∩ (stepFlow ε R δ)^[n] ⁻¹' E) := by
      rintro z ⟨h1, h2⟩
      refine ⟨h1 0 n.succ_pos, fun k hk => ?_, h2⟩
      have := h1 (k + 1) (Nat.succ_lt_succ hk)
      rwa [Function.iterate_succ_apply] at this
    refine (measure_mono h).trans ((volume_goodStep_inter_preimage_le hε hR hδ ?_).trans (ih hE))
    exact (measurableSet_goodSteps ε R δ n).inter ((measurable_stepFlow ε R δ).iterate n hE)

/-- At the end of a step no spheres overlap; touching there has volume zero. -/
theorem volume_preStep_diff_goodStep (hε : 0 < ε) (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    volume (preStep (N := N) ε R δ \ goodStep ε R δ) = 0 := by
  have h : preStep (N := N) ε R δ \ goodStep ε R δ
      ⊆ ⋃ G : {G : Fin N → Fin N → Bool // IsMatching G},
        matchedFlow ε G.1 δ ⁻¹' (phaseSpace ε N \ separated ε N) ∩ pairDomain ε G.1 := by
    rintro z ⟨hz, h⟩
    have hG : IsMatching (closePairs ε R δ z) := hz.2.2
    refine mem_iUnion.2 ⟨⟨_, hG⟩, ⟨?_, fun hs => h ⟨hz, hs⟩⟩,
      fun i j hij => hz.1 i j (closePairs_eq_true.1 hij).1⟩
    exact (isHardSphereMotion_step hε hR hz).1.outside δ ⟨hδ, le_rfl⟩
  refine measure_mono_null h (measure_iUnion_null fun G => ?_)
  have h2 := measurePreserving_matchedFlow hε hδ G.2
  rw [← Measure.restrict_apply' (measurableSet_pairDomain ε G.1), h2.measure_preimage
    ((measurableSet_phaseSpace ε N).diff (measurableSet_separated ε N)).nullMeasurableSet]
  exact le_antisymm ((Measure.restrict_le_self _).trans_eq
    (volume_phaseSpace_diff_separated hε)) (zero_le)

/-! ## Close triples -/

/-- The states with coordinates at most `L` in which some sphere is within `ε + h` of two
others. -/
def nearTriples (ε L h : ℝ) : Set (State N) :=
  {z | (∀ i, radius (z i).1 ≤ L ∧ radius (z i).2 ≤ L) ∧ z ∈ phaseSpace ε N ∧
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ radiusSq ((z i).1 - (z j).1) ≤ (ε + h) ^ 2
      ∧ radiusSq ((z i).1 - (z k).1) ≤ (ε + h) ^ 2}

/-- The spherical shell `ε ≤ |y| ≤ ε + h`. -/
private def shell (ε h : ℝ) : Set Space3 :=
  {y | ε ^ 2 ≤ radiusSq y ∧ radiusSq y ≤ (ε + h) ^ 2}

private theorem measurableSet_shell (ε h : ℝ) : MeasurableSet (shell ε h) :=
  (measurableSet_le measurable_const continuous_radiusSq.measurable).inter
    (measurableSet_le continuous_radiusSq.measurable measurable_const)

private theorem volume_shell_le {h : ℝ} (hε : 0 < ε) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    volume (shell ε h)
      ≤ sphereMeasure 3 univ * ENNReal.ofReal ((ε + 1) ^ 2) * ENNReal.ofReal h := by
  have hm := measurableSet_shell ε h
  rw [← lintegral_indicator_one hm, lintegral_eq_lintegral_sphereMeasure
    (measurable_one.indicator hm)]
  have h2 : ∀ᵐ n ∂sphereMeasure 3, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2) * (shell ε h).indicator 1 (r • n)
        ≤ ENNReal.ofReal ((ε + 1) ^ 2) * ENNReal.ofReal h := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have h3 : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * (shell ε h).indicator 1 (r • n)
        ≤ (Icc ε (ε + h)).indicator (fun _ => ENNReal.ofReal ((ε + 1) ^ 2)) r := by
      intro r (hr : 0 < r)
      by_cases hmem : r • n ∈ shell ε h
      swap
      · rw [indicator_of_notMem hmem, mul_zero]
        exact zero_le
      have e : radiusSq (r • n) = r ^ 2 := by
        rw [radiusSq_eq_dotProduct_self, smul_dotProduct, dotProduct_smul, hn, smul_eq_mul,
          smul_eq_mul, mul_one, sq]
      have hmem' : ε ^ 2 ≤ r ^ 2 ∧ r ^ 2 ≤ (ε + h) ^ 2 := e ▸ hmem
      have h4 : ε ≤ r := le_of_pow_le_pow_left₀ two_ne_zero hr.le hmem'.1
      have h5 : r ≤ ε + h := le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hmem'.2
      rw [indicator_of_mem hmem, indicator_of_mem (show r ∈ Icc ε (ε + h) from ⟨h4, h5⟩),
        Pi.one_apply, mul_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le (by linarith) 2)
    refine (setLIntegral_mono' measurableSet_Ioi h3).trans ((setLIntegral_le_lintegral _ _).trans
      (le_of_eq ?_))
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, add_sub_cancel_left]
  refine (lintegral_mono_ae h2).trans_eq ?_
  rw [lintegral_const]
  ring

/-- **Close triples are rare**: their volume is of order `h²`. -/
theorem exists_volume_nearTriples_le (hε : 0 < ε) (L : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      volume (nearTriples (N := N) ε L h) ≤ C * ENNReal.ofReal h ^ 2 := by
  set ball : Set Space3 := {y | radius y ≤ L} with hball
  set box : Set Particle := ball ×ˢ ball with hbox
  have hballm : MeasurableSet ball :=
    measurableSet_le continuous_radius.measurable measurable_const
  have hballfin : volume ball ≠ ⊤ := by
    refine (measure_mono (t := Metric.closedBall 0 L) fun y hy => ?_).trans_lt
      (isCompact_closedBall _ _).measure_lt_top |>.ne
    rw [mem_closedBall_zero_iff]
    exact (norm_le_radius y).trans hy
  have hboxfin : volume box ≠ ⊤ := by
    rw [hbox, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hballfin hballfin
  set a : ℝ≥0∞ := sphereMeasure 3 univ * ENNReal.ofReal ((ε + 1) ^ 2) * volume ball with ha
  have hafin : a ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) hballfin
  set c : Fin N → Fin N → Fin N → ℝ≥0∞ := fun j k l =>
    if l = j ∨ l = k then a else volume box with hc
  refine ⟨∑ _i : Fin N, ∑ j, ∑ k, ∏ l, c j k l, ?_, fun h h0 h1 => ?_⟩
  · refine ENNReal.sum_ne_top.2 fun _ _ => ENNReal.sum_ne_top.2 fun j _ =>
      ENNReal.sum_ne_top.2 fun k _ => ENNReal.prod_ne_top fun l _ => ?_
    simp only [hc]
    split
    exacts [hafin, hboxfin]
  set E : Fin N → Fin N → Fin N → Set (State N) := fun i j k =>
    {z | i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (∀ l, l ≠ j → l ≠ k → z l ∈ box)
      ∧ (z j).1 - (z i).1 ∈ shell ε h ∧ (z j).2 ∈ ball
      ∧ (z k).1 - (z i).1 ∈ shell ε h ∧ (z k).2 ∈ ball} with hE
  have hsub : nearTriples ε L h ⊆ ⋃ i, ⋃ j, ⋃ k, E i j k := by
    rintro z ⟨hL, hD, i, j, k, hij, hik, hjk, h2, h3⟩
    have e : ∀ p q : Fin N, radiusSq ((z q).1 - (z p).1) = radiusSq ((z p).1 - (z q).1) :=
      fun p q => by
        rw [← neg_sub, radiusSq_eq_dotProduct_self, neg_dotProduct_neg,
          ← radiusSq_eq_dotProduct_self]
    simp only [mem_iUnion]
    exact ⟨i, j, k, hij, hik, hjk, fun l _ _ => ⟨(hL l).1, (hL l).2⟩,
      ⟨(e i j).symm ▸ hD i j hij, (e i j).symm ▸ h2⟩, (hL j).2,
      ⟨(e i k).symm ▸ hD i k hik, (e i k).symm ▸ h3⟩, (hL k).2⟩
  have hbound : ∀ i j k, volume (E i j k) ≤ (∏ l, c j k l) * ENNReal.ofReal h ^ 2 := by
    intro i j k
    by_cases hne : i ≠ j ∧ i ≠ k ∧ j ≠ k
    swap
    · have : E i j k = ∅ :=
        eq_empty_of_forall_notMem fun z hz => hne ⟨hz.1, hz.2.1, hz.2.2.1⟩
      rw [this, measure_empty]
      exact zero_le
    obtain ⟨hij, hik, hjk⟩ := hne
    -- the product set with the shells around the origin
    set S : Fin N → Set Particle := fun l =>
      if l = j ∨ l = k then shell ε h ×ˢ ball else box with hS
    have hSm : ∀ l, MeasurableSet (S l) := fun l => by
      simp only [hS]
      split
      exacts [(measurableSet_shell ε h).prod hballm, hballm.prod hballm]
    set F : Set (State N) := univ.pi S with hF
    have hFm : MeasurableSet F := .univ_pi hSm
    have hEm : MeasurableSet (E i j k) := by
      have hpart : ∀ l : Fin N, Measurable fun z : State N => z l := fun l => measurable_pi_apply l
      have hsh : ∀ p : Fin N, MeasurableSet {z : State N | (z p).1 - (z i).1 ∈ shell ε h} :=
        fun p => ((measurable_fst.comp (hpart p)).sub (measurable_fst.comp (hpart i)))
          (measurableSet_shell ε h)
      have hv : ∀ p : Fin N, MeasurableSet {z : State N | (z p).2 ∈ ball} := fun p =>
        (measurable_snd.comp (hpart p)) hballm
      have hb : MeasurableSet {z : State N | ∀ l, l ≠ j → l ≠ k → z l ∈ box} := by
        have : {z : State N | ∀ l, l ≠ j → l ≠ k → z l ∈ box}
            = ⋂ l, ⋂ _ : l ≠ j, ⋂ _ : l ≠ k, {z | z l ∈ box} := by
          ext z
          simp
        rw [this]
        exact .iInter fun l => .iInter fun _ => .iInter fun _ => hpart l (hballm.prod hballm)
      exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter (hb.inter ((hsh j).inter ((hv j).inter
          ((hsh k).inter (hv k)))))))
    have hle : volume (E i j k) ≤ volume F := by
      have hf : Measurable ((E i j k).indicator (1 : State N → ℝ≥0∞)) :=
        measurable_one.indicator hEm
      have hg : Measurable (F.indicator (1 : State N → ℝ≥0∞)) := measurable_one.indicator hFm
      have hmarg : (∫⋯∫⁻_{j, k}, (E i j k).indicator 1 ∂fun _ => (volume : Measure Particle))
          ≤ ∫⋯∫⁻_{j, k}, F.indicator 1 ∂fun _ => (volume : Measure Particle) := by
        intro z
        have htwo : ∀ f : State N → ℝ≥0∞, Measurable f →
            (∫⋯∫⁻_{j, k}, f ∂fun _ => (volume : Measure Particle)) z
              = ∫⁻ p, ∫⁻ q, f (Function.update (Function.update z j p) k q) := by
          intro f hf
          refine (lmarginal_insert f hf (by simpa using hjk) z).trans
            (lintegral_congr fun p => ?_)
          rw [lmarginal_singleton]
        rw [htwo _ hf, htwo _ hg]
        set upd := fun p q : Particle => Function.update (Function.update z j p) k q with hupd
        have huj : ∀ p q, upd p q j = p := fun p q => by
          simp only [hupd, Function.update_of_ne hjk, Function.update_self]
        have huk : ∀ p q, upd p q k = q := fun p q => by simp only [hupd, Function.update_self]
        have hul : ∀ p q l, l ≠ j → l ≠ k → upd p q l = z l := fun p q l h1 h2 => by
          simp only [hupd, Function.update_of_ne h2, Function.update_of_ne h1]
        by_cases hz : ∀ l, l ≠ j → l ≠ k → z l ∈ box
        swap
        · have : ∀ p q, (E i j k).indicator (1 : State N → ℝ≥0∞) (upd p q) = 0 := by
            intro p q
            refine indicator_of_notMem (fun h => hz fun l h1 h2 => ?_) _
            exact hul p q l h1 h2 ▸ h.2.2.2.1 l h1 h2
          show ∫⁻ p, ∫⁻ q, (E i j k).indicator 1 (upd p q) ≤ _
          simp only [this, lintegral_zero]
          exact zero_le
        -- translate the shells to the origin
        set A : Set Particle := shell ε h ×ˢ ball with hA
        have hAm : MeasurableSet A := (measurableSet_shell ε h).prod hballm
        set τ : Particle := ((z i).1, 0) with hτ
        have h1 : ∀ p q, (E i j k).indicator (1 : State N → ℝ≥0∞) (upd p q)
            ≤ A.indicator 1 (-τ + p) * A.indicator 1 (-τ + q) := by
          intro p q
          by_cases h : upd p q ∈ E i j k
          swap
          · rw [indicator_of_notMem h]
            exact zero_le
          have hi := hul p q i hij hik
          obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := h
          rw [huj, hi] at h5
          rw [huj] at h6
          rw [huk, hi] at h7
          rw [huk] at h8
          have hp : -τ + p ∈ A := ⟨by simpa [hτ, neg_add_eq_sub] using h5, by simpa [hτ] using h6⟩
          have hq : -τ + q ∈ A := ⟨by simpa [hτ, neg_add_eq_sub] using h7, by simpa [hτ] using h8⟩
          rw [indicator_of_mem hp, indicator_of_mem hq, Pi.one_apply, Pi.one_apply, mul_one]
          exact indicator_le_self' (fun _ _ => zero_le) _
        have h2 : ∀ p q, F.indicator (1 : State N → ℝ≥0∞) (upd p q)
            = A.indicator 1 p * A.indicator 1 q := by
          intro p q
          have hiff : upd p q ∈ F ↔ p ∈ A ∧ q ∈ A := by
            constructor
            · intro h
              have h3 := h j (mem_univ _)
              have h4 := h k (mem_univ _)
              simp only [hS, huj, true_or, ite_true] at h3
              simp only [hS, huk, or_true, ite_true] at h4
              exact ⟨h3, h4⟩
            · rintro ⟨hp, hq⟩ l -
              by_cases hlj : l = j
              · subst hlj
                simpa only [hS, huj, true_or, ite_true] using hp
              by_cases hlk : l = k
              · subst hlk
                simpa only [hS, huk, or_true, ite_true] using hq
              simp only [hS, hlj, hlk, or_self, ite_false, hul p q l hlj hlk]
              exact hz l hlj hlk
          by_cases hp : p ∈ A
          swap
          · rw [indicator_of_notMem (mt (fun h => (hiff.1 h).1) hp), indicator_of_notMem hp,
              zero_mul]
          by_cases hq : q ∈ A
          swap
          · rw [indicator_of_notMem (mt (fun h => (hiff.1 h).2) hq), indicator_of_notMem hq,
              mul_zero]
          rw [indicator_of_mem (hiff.2 ⟨hp, hq⟩), indicator_of_mem hp, indicator_of_mem hq,
            Pi.one_apply, Pi.one_apply, Pi.one_apply, mul_one]
        show ∫⁻ p, ∫⁻ q, (E i j k).indicator 1 (upd p q)
          ≤ ∫⁻ p, ∫⁻ q, F.indicator 1 (upd p q)
        have htr : (volume : Measure Particle).IsAddLeftInvariant := by
          rw [Measure.volume_eq_prod]
          infer_instance
        have h3 : ∫⁻ p, A.indicator (1 : Particle → ℝ≥0∞) (-τ + p)
            = ∫⁻ p, A.indicator 1 p := lintegral_add_left_eq_self _ _
        have h4 : Measurable (A.indicator (1 : Particle → ℝ≥0∞)) := measurable_one.indicator hAm
        have h5 : Measurable fun p => A.indicator (1 : Particle → ℝ≥0∞) (-τ + p) :=
          h4.comp (measurable_const_add _)
        calc ∫⁻ p, ∫⁻ q, (E i j k).indicator 1 (upd p q)
            ≤ ∫⁻ p, ∫⁻ q, A.indicator 1 (-τ + p) * A.indicator 1 (-τ + q) :=
              lintegral_mono fun p => lintegral_mono fun q => h1 p q
          _ = ∫⁻ p, ∫⁻ q, A.indicator (1 : Particle → ℝ≥0∞) p * A.indicator 1 q := by
              simp only [lintegral_const_mul _ h5, lintegral_const_mul _ h4,
                lintegral_mul_const _ h5, lintegral_mul_const _ h4, h3]
          _ = ∫⁻ p, ∫⁻ q, F.indicator 1 (upd p q) := by simp only [h2]
      have hu : (Finset.univ : Finset (Fin N)) = (Finset.univ \ {j, k}) ∪ {j, k} :=
        (Finset.sdiff_union_of_subset (Finset.subset_univ _)).symm
      rw [← lintegral_indicator_one hEm, ← lintegral_indicator_one hFm, volume_pi]
      rcases isEmpty_or_nonempty (State N) with h | ⟨⟨x⟩⟩
      · simp
      rw [lintegral_eq_lmarginal_univ x, lintegral_eq_lmarginal_univ x, hu,
        lmarginal_union _ _ hf Finset.sdiff_disjoint,
        lmarginal_union _ _ hg Finset.sdiff_disjoint]
      exact lmarginal_mono hmarg x
    refine hle.trans ?_
    have hS1 : ∀ l, volume (S l) ≤ c j k l * (if l = j ∨ l = k then ENNReal.ofReal h else 1) := by
      intro l
      by_cases hl : l = j ∨ l = k
      · simp only [hS, hc, hl, ite_true]
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        refine (mul_le_mul_left (volume_shell_le hε h0 h1) _).trans_eq ?_
        rw [ha]
        ring
      · simp only [hS, hc, hl, ite_false, mul_one, le_refl]
    have htwo : ∏ l : Fin N, (if l = j ∨ l = k then ENNReal.ofReal h else 1)
        = ENNReal.ofReal h ^ 2 := by
      have : (Finset.univ.filter fun l : Fin N => l = j ∨ l = k) = {j, k} := by
        ext l
        simp
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, this,
        Finset.card_pair hjk]
    rw [hF, volume_pi_pi, ← htwo, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun l _ => hS1 l
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (measure_iUnion_fintype_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => (measure_iUnion_fintype_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => hbound i j k

end PhysicsMath.StatisticalMechanics.HardSpheres
