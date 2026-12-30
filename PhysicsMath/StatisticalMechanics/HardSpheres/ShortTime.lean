module

public import PhysicsMath.StatisticalMechanics.HardSpheres.NearTriples
public import PhysicsMath.Mathematics.PiShear
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import PhysicsMath.StatisticalMechanics.HardSpheres.MatchedFlow

/-!
# The motion of hard spheres for a short time

For a time step `δ` and a bound `R` of the speeds, spheres that are further apart than
`ε + 2 R δ` cannot meet within `δ`. If no sphere has two others that close, the motion is that of
separate pairs (`stepFlow`). The step is measurable, injective and does not increase the volume.
The states in which it cannot be used have a volume of order `δ²` (`NearTriples.lean`; the phase
space is defined in `PhaseSpace.lean`).

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `closePairs ε R δ z`, `stepFlow ε R δ z`
- `preStep ε R δ`, `goodStep ε R δ`, `goodSteps ε R δ n`: where the step, or `n` steps, can be
  used

## Main results
- `exists_motion_of_goodSteps`: there the spheres have a motion for the time `n δ`
- `volume_goodSteps_inter_preimage_le`: the steps do not increase the volume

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

theorem admissible_of_separated (hz : z ∈ separated ε N) :
    ∀ i j, closePairs ε R δ z i j = true → Admissible ε (z i - z j) := by
  intro i j h
  refine admissible_of_lt ?_
  rw [← radiusSq_eq_dotProduct_self]
  exact hz i j (closePairs_eq_true.1 h).1

/-- Spheres that are not paired stay apart during the step. -/
theorem apart_of_not_close (hε : 0 < ε) (hR : 0 ≤ R) (hz : z ∈ preStep ε R δ)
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
      refine ⟨fun t ht i j hij => ?_, fun t ht => absurd ht (by simp),
        fun t ht => absurd ht (by simp), fun t ht => absurd ht (by simp),
        fun t ht => absurd ht (by simp), fun t ht => absurd ht (by simp),
        fun t ht => absurd ht (by simp), fun t ht => absurd ht (by simp),
        fun t ht => absurd ht (by simp)⟩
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
        rw [hw0]; exact (congrArg Prod.snd (hend i)).symm)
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

end PhysicsMath.StatisticalMechanics.HardSpheres
