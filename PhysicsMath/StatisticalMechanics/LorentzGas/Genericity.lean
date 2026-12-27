module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import PhysicsMath.StatisticalMechanics.LorentzGas.GoodPaths

/-!
# Almost every collision sequence is free of recollisions

For point spheres (`ε = 0`, the centres are the collision points) a collision sequence is good
unless a collision point lies on a part of the path that does not lead to it or leave it. After a
reflection the direction of the velocity has a density on the sphere
(`ae_reflect_dotProduct_ne_zero`), so this happens with measure zero. A sequence that is good for
point spheres is good for all small radii.

## Physical assumptions
Those of `Postulates.lean`: a particle among fixed hard spheres (`IsBilliardMotion`).

## Main results
- `ae_isGoodPath_zero`, `IsGoodPath.eventually`

## References
- G. Gallavotti, *Divergences and the approach to equilibrium in the Lorentz and the wind-tree
  models*, Phys. Rev. **185** (1969) 308
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped ENNReal Topology Matrix

namespace PhysicsMath.StatisticalMechanics.LorentzGas

variable {T : ℝ} {y w : Space3} {n : ℕ}

/-! ## Small radii -/

theorem continuous_centres (n : ℕ) (p : Collisions n) (y w : Space3) :
    Continuous fun ε => centres ε n p y w := by
  induction n generalizing y w with
  | zero => exact continuous_pi fun i => i.elim0
  | succ n ih =>
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero =>
      simp only [centres, Fin.cons_zero]
      fun_prop
    | succ j =>
      simp only [centres, Fin.cons_succ]
      exact (continuous_apply j).comp (ih _ _ _)

theorem eventually_segmentClear {a b : Space3} {c : ℝ → Space3} (hc : Continuous c)
    (h : SegmentClear 0 a b (c 0)) : ∀ᶠ ε in 𝓝 0, SegmentClear ε a b (c ε) := by
  have hcont : Continuous fun ε : ℝ => (ε, a, b, c ε) := by fun_prop
  exact (isOpen_segmentClear.preimage hcont).mem_nhds h

theorem eventually_avoidsPath (n : ℕ) (p : Collisions n) (y w : Space3) (T : ℝ) {c : ℝ → Space3}
    (hc : Continuous c) (h : AvoidsPath 0 n p y w T (c 0)) :
    ∀ᶠ ε in 𝓝 0, AvoidsPath ε n p y w T (c ε) := by
  induction n generalizing y w T with
  | zero => exact eventually_segmentClear hc h
  | succ n ih => exact (eventually_segmentClear hc h.1).and (ih _ _ _ _ h.2)

theorem eventually_avoidsLater (n : ℕ) (p : Collisions n) (y w : Space3) (T : ℝ) {c : ℝ → Space3}
    (hc : Continuous c) (h : AvoidsLater 0 n p y w T (c 0)) :
    ∀ᶠ ε in 𝓝 0, AvoidsLater ε n p y w T (c ε) := by
  cases n with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ n => exact eventually_avoidsPath n _ _ _ _ hc h

/-- A sequence that is good for point spheres is good for all small radii. -/
theorem IsGoodPath.eventually {p : Collisions n} (h : IsGoodPath 0 n p y w T) :
    ∀ᶠ ε in 𝓝 0, IsGoodPath ε n p y w T := by
  induction n generalizing y w T with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := h
    have hc : ∀ i, Continuous fun ε => centres ε n (Fin.tail p) (y + (p 0).1 • w)
        (reflect (p 0).2 w) i := fun i => (continuous_apply i).comp (continuous_centres _ _ _ _)
    refine (eventually_all.2 fun i => eventually_segmentClear (hc i) (h1 i)).and
      ((eventually_avoidsLater _ _ _ _ _ (c := fun ε => y + (p 0).1 • w - ε • (p 0).2)
        (by fun_prop) h2).and (ih h3))

/-! ## Null sets -/

theorem segmentClear_zero_iff {a b c : Space3} :
    SegmentClear 0 a b c ↔ ∀ τ ∈ Icc (0 : ℝ) 1, a + τ • b ≠ c := by
  refine forall₂_congr fun τ _ => ?_
  rw [sq, mul_zero]
  constructor
  · intro h h'
    rw [h', sub_self] at h
    simp [radiusSq] at h
  · exact fun h => radiusSq_pos (sub_ne_zero.2 h)

theorem exists_ne_zero_dotProduct_eq_zero (a b : Space3) :
    ∃ k : Space3, k ≠ 0 ∧ k ⬝ᵥ a = 0 ∧ k ⬝ᵥ b = 0 := by
  have hdet : (Matrix.of ![a, b, 0]).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 2 fun j => by simp
  obtain ⟨k, hk, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨k, hk, ?_, ?_⟩
  · have := congrFun h 0
    rw [dotProduct_comm]
    exact this
  · have := congrFun h 1
    rw [dotProduct_comm]
    exact this

/-- After a reflection the particle misses any given line, for almost all normals. -/
theorem ae_reflect_miss_line (z a b w : Space3) :
    ∀ᵐ m ∂sphereMeasure 3, w ⬝ᵥ m < 0 → ∀ s τ : ℝ,
      z + s • reflect m w = a + τ • (b - a) → s = 0 := by
  obtain ⟨k, hk, h1, h2⟩ := exists_ne_zero_dotProduct_eq_zero (a - z) (b - z)
  filter_upwards [ae_reflect_dotProduct_ne_zero (w := w) hk] with m hm hwm s τ h
  by_contra hs
  have h3 : s • reflect m w = (1 - τ) • (a - z) + τ • (b - z) := by
    rw [eq_sub_of_add_eq' h]
    module
  have h4 := congrArg (fun v => k ⬝ᵥ v) h3
  simp only [dotProduct_smul, dotProduct_add, h1, h2, smul_eq_mul, mul_zero, add_zero] at h4
  exact hm hwm ((mul_eq_zero.1 h4).resolve_left hs)

theorem ae_collisionMeasure_succ {P : Collisions (n + 1) → Prop} (hP : MeasurableSet {p | P p})
    (h : ∀ᵐ s : ℝ, ∀ᵐ m ∂sphereMeasure 3, ∀ᵐ q ∂collisionMeasure n, P (Fin.cons (s, m) q)) :
    ∀ᵐ p ∂collisionMeasure (n + 1), P p := by
  have hm : Measurable ({p | ¬P p}.indicator (1 : Collisions (n + 1) → ℝ≥0∞)) :=
    measurable_one.indicator hP.compl
  have h0 : ∫⁻ p, {p | ¬P p}.indicator 1 p ∂collisionMeasure (n + 1) = 0 := by
    rw [lintegral_collisionMeasure_succ hm, ← lintegral_zero (μ := (volume : Measure ℝ))]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with s hs
    rw [← lintegral_zero (μ := sphereMeasure 3)]
    refine lintegral_congr_ae ?_
    filter_upwards [hs] with m hm'
    rw [← lintegral_zero (μ := collisionMeasure n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hm'] with q hq
    exact indicator_of_notMem (show Fin.cons (s, m) q ∉ {p | ¬P p} from fun h => h hq) _
  have hPc : MeasurableSet {p | ¬P p} := hP.compl
  rw [lintegral_indicator_one hPc] at h0
  rw [ae_iff]
  exact h0

theorem measurableSet_isAdmissible_imp {n : ℕ} (w : Space3) (T : ℝ) {Q : Collisions n → Prop}
    (hQ : MeasurableSet {q | Q q}) : MeasurableSet {q | IsAdmissible n q w T → Q q} := by
  have ha : MeasurableSet {q : Collisions n | IsAdmissible n q w T} :=
    measurableSet_isAdmissible n measurable_id measurable_const measurable_const
  have : {q | IsAdmissible n q w T → Q q}
      = {q | IsAdmissible n q w T}ᶜ ∪ {q | Q q} := by
    ext q
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [this]
  exact ha.compl.union hQ

theorem measurableSet_forall_segmentClear_centres (n : ℕ) (a b z u : Space3) :
    MeasurableSet {q : Collisions n | ∀ i, SegmentClear 0 a b (centres 0 n q z u i)} := by
  have : {q : Collisions n | ∀ i, SegmentClear 0 a b (centres 0 n q z u i)}
      = ⋂ i, {q | SegmentClear 0 a b (centres 0 n q z u i)} := by
    ext q
    simp
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_segmentClear 0 measurable_const
    measurable_const ((measurable_pi_apply i).comp
      (measurable_centres 0 n measurable_id measurable_const measurable_const))

/-- The collision points after a reflection avoid a given segment. -/
theorem ae_centres_avoid_segment (n : ℕ) (a b z : Space3) (w : Space3) (hw : w ≠ 0) (T : ℝ) :
    ∀ᵐ m ∂sphereMeasure 3, w ⬝ᵥ m < 0 → m ⬝ᵥ m = 1 → ∀ᵐ q ∂collisionMeasure n,
      IsAdmissible n q (reflect m w) T →
        ∀ i, SegmentClear 0 a b (centres 0 n q z (reflect m w) i) := by
  induction n generalizing z w T with
  | zero => exact Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ _ i => i.elim0
  | succ n ih =>
    filter_upwards [ae_reflect_miss_line z a (a + b) w] with m hmiss hwm hm
    have hu : reflect m w ≠ 0 := reflect_ne_zero hm hw
    set u := reflect m w with hudef
    refine ae_collisionMeasure_succ (measurableSet_isAdmissible_imp u T
      (measurableSet_forall_segmentClear_centres (n + 1) a b z u))
      (Eventually.of_forall fun s => ?_)
    filter_upwards [ih (z + s • u) u hu (T - s)] with m' hm'
    by_cases h : u ⬝ᵥ m' < 0 ∧ m' ⬝ᵥ m' = 1
    · filter_upwards [hm' h.1 h.2] with q hq hadm i
      obtain ⟨hs, -, -, hadm'⟩ := hadm
      simp only [Fin.cons_zero, Fin.tail_cons] at hs hadm'
      induction i using Fin.cases with
      | zero =>
        simp only [centres, Fin.cons_zero, zero_smul, sub_zero]
        refine segmentClear_zero_iff.2 fun τ _ h' => ?_
        have := hmiss hwm s τ (by rw [add_sub_cancel_left]; exact h'.symm)
        exact hs.1.ne' this
      | succ j =>
        simp only [centres, Fin.cons_succ, Fin.cons_zero, Fin.tail_cons]
        exact hq hadm' j
    · refine Eventually.of_forall fun q hadm => absurd ⟨?_, ?_⟩ h
      · simpa using hadm.2.2.1
      · simpa using hadm.2.1

/-- The path after a reflection avoids a given point that is none of its collision points and not
its starting point. -/
theorem ae_avoidsPath_point (n : ℕ) (z P : Space3) (hP : P ≠ z) (w : Space3) (hw : w ≠ 0) (T : ℝ) :
    ∀ᵐ m ∂sphereMeasure 3, w ⬝ᵥ m < 0 → m ⬝ᵥ m = 1 → ∀ᵐ q ∂collisionMeasure n,
      IsAdmissible n q (reflect m w) T → (∀ i, centres 0 n q z (reflect m w) i ≠ P) →
        AvoidsPath 0 n q z (reflect m w) T P := by
  have hseg : ∀ (m : Space3), (∀ s τ : ℝ, z + s • reflect m w = P + τ • (P - P) → s = 0) →
      ∀ s : ℝ, SegmentClear 0 z (s • reflect m w) P := by
    intro m h s
    refine segmentClear_zero_iff.2 fun τ _ h' => hP ?_
    rw [smul_smul] at h'
    have := h (τ * s) 0 (by rw [sub_self, smul_zero, add_zero]; exact h')
    rw [this, zero_smul, add_zero] at h'
    exact h'.symm
  induction n generalizing z w T with
  | zero =>
    filter_upwards [ae_reflect_miss_line z P P w] with m hmiss hwm _
    exact Eventually.of_forall fun q _ _ => hseg m (hmiss hwm) T
  | succ n ih =>
    filter_upwards [ae_reflect_miss_line z P P w] with m hmiss hwm hm
    have hu : reflect m w ≠ 0 := reflect_ne_zero hm hw
    have hfirst := hseg m (hmiss hwm)
    clear hseg
    set u := reflect m w with hudef
    have hQ : MeasurableSet {q : Collisions (n + 1) |
        (∀ i, centres 0 (n + 1) q z u i ≠ P) → AvoidsPath 0 (n + 1) q z u T P} := by
      have h1 : MeasurableSet {q : Collisions (n + 1) | ∀ i, centres 0 (n + 1) q z u i ≠ P} := by
        have : {q : Collisions (n + 1) | ∀ i, centres 0 (n + 1) q z u i ≠ P}
            = ⋂ i, {q | centres 0 (n + 1) q z u i = P}ᶜ := by
          ext q
          simp
        rw [this]
        exact MeasurableSet.iInter fun i => (measurableSet_eq_fun ((measurable_pi_apply i).comp
          (measurable_centres 0 _ measurable_id measurable_const measurable_const))
          measurable_const).compl
      have h2 : MeasurableSet {q : Collisions (n + 1) | AvoidsPath 0 (n + 1) q z u T P} :=
        measurableSet_avoidsPath 0 _ measurable_id measurable_const measurable_const
          measurable_const measurable_const
      have : {q : Collisions (n + 1) | (∀ i, centres 0 (n + 1) q z u i ≠ P)
            → AvoidsPath 0 (n + 1) q z u T P}
          = {q | ∀ i, centres 0 (n + 1) q z u i ≠ P}ᶜ ∪ {q | AvoidsPath 0 (n + 1) q z u T P} := by
        ext q
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
      rw [this]
      exact h1.compl.union h2
    refine ae_collisionMeasure_succ (measurableSet_isAdmissible_imp u T hQ)
      (Eventually.of_forall fun s => ?_)
    by_cases hz : P = z + s • u
    · refine Eventually.of_forall fun m' => Eventually.of_forall fun q _ hne => ?_
      exact absurd (by simp [centres, hz]) (hne 0)
    have hseg' : ∀ (m' : Space3), (∀ s' τ : ℝ, (z + s • u) + s' • reflect m' u = P + τ • (P - P)
          → s' = 0) → ∀ s' : ℝ, SegmentClear 0 (z + s • u) (s' • reflect m' u) P := by
      intro m' h s'
      refine segmentClear_zero_iff.2 fun τ _ h' => hz ?_
      rw [smul_smul] at h'
      have := h (τ * s') 0 (by rw [sub_self, smul_zero, add_zero]; exact h')
      rw [this, zero_smul, add_zero] at h'
      exact h'.symm
    filter_upwards [ih (z + s • u) hz u hu (T - s) hseg'] with m' hm'
    by_cases h : u ⬝ᵥ m' < 0 ∧ m' ⬝ᵥ m' = 1
    · filter_upwards [hm' h.1 h.2] with q hq hadm hne
      obtain ⟨-, -, -, hadm'⟩ := hadm
      simp only [Fin.cons_zero, Fin.tail_cons] at hadm'
      refine ⟨by simpa using hfirst s, ?_⟩
      simp only [Fin.cons_zero, Fin.tail_cons]
      refine hq hadm' fun j => ?_
      simpa [centres] using hne j.succ
    · refine Eventually.of_forall fun q hadm => absurd ⟨?_, ?_⟩ h
      · simpa using hadm.2.2.1
      · simpa using hadm.2.1

/-- **For point spheres almost every collision sequence is good**: no collision point lies on a
part of the path that does not lead to it or leave it. -/
theorem ae_isGoodPath_zero (n : ℕ) (y : Space3) {w : Space3} (hw : w ≠ 0) (T : ℝ) :
    ∀ᵐ p ∂collisionMeasure n, IsAdmissible n p w T → IsGoodPath 0 n p y w T := by
  induction n generalizing y w T with
  | zero => exact Eventually.of_forall fun _ _ => trivial
  | succ n ih =>
    refine ae_collisionMeasure_succ (measurableSet_isAdmissible_imp w T
      (measurableSet_isGoodPath 0 _ measurable_id measurable_const measurable_const
        measurable_const)) (Eventually.of_forall fun s => ?_)
    filter_upwards [ae_centres_avoid_segment n y (s • w) (y + s • w) w hw (T - s)] with m hA
    by_cases h : w ⬝ᵥ m < 0 ∧ m ⬝ᵥ m = 1 ∧ 0 < s
    swap
    · refine Eventually.of_forall fun q hadm => absurd ⟨?_, ?_, ?_⟩ h
      · simpa using hadm.2.2.1
      · simpa using hadm.2.1
      · simpa using hadm.1.1
    obtain ⟨hwm, hm, hs⟩ := h
    have hu : reflect m w ≠ 0 := reflect_ne_zero hm hw
    set u := reflect m w with hudef
    set P := y + s • w with hPdef
    -- the path after the first collision does not come back to the first sphere
    have hlater : ∀ᵐ q ∂collisionMeasure n, IsAdmissible n q u (T - s) →
        (∀ i, centres 0 n q P u i ≠ P) → AvoidsLater 0 n q P u (T - s) P := by
      cases n with
      | zero => exact Eventually.of_forall fun _ _ _ => trivial
      | succ k =>
        have hmeas : MeasurableSet {q : Collisions (k + 1) |
            (∀ i, centres 0 (k + 1) q P u i ≠ P) → AvoidsLater 0 (k + 1) q P u (T - s) P} := by
          have h1 : MeasurableSet
              {q : Collisions (k + 1) | ∀ i, centres 0 (k + 1) q P u i ≠ P} := by
            have : {q : Collisions (k + 1) | ∀ i, centres 0 (k + 1) q P u i ≠ P}
                = ⋂ i, {q | centres 0 (k + 1) q P u i = P}ᶜ := by
              ext q
              simp
            rw [this]
            exact MeasurableSet.iInter fun i => (measurableSet_eq_fun ((measurable_pi_apply i).comp
              (measurable_centres 0 _ measurable_id measurable_const measurable_const))
              measurable_const).compl
          have h2 : MeasurableSet {q : Collisions (k + 1) |
              AvoidsLater 0 (k + 1) q P u (T - s) P} :=
            measurableSet_avoidsLater 0 _ measurable_id measurable_const measurable_const
              measurable_const measurable_const
          have : {q : Collisions (k + 1) | (∀ i, centres 0 (k + 1) q P u i ≠ P)
                → AvoidsLater 0 (k + 1) q P u (T - s) P}
              = {q | ∀ i, centres 0 (k + 1) q P u i ≠ P}ᶜ
                ∪ {q | AvoidsLater 0 (k + 1) q P u (T - s) P} := by
            ext q
            simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
          rw [this]
          exact h1.compl.union h2
        refine ae_collisionMeasure_succ (measurableSet_isAdmissible_imp u (T - s) hmeas)
          (Eventually.of_forall fun s' => ?_)
        by_cases hs' : 0 < s'
        swap
        · exact Eventually.of_forall fun m' => Eventually.of_forall fun q hadm =>
            absurd (by simpa using hadm.1.1) hs'
        have hne : P ≠ P + s' • u := fun h =>
          smul_ne_zero hs'.ne' hu (by simpa using h.symm)
        filter_upwards [ae_avoidsPath_point k (P + s' • u) P hne u hu (T - s - s')] with m' hm'
        by_cases h : u ⬝ᵥ m' < 0 ∧ m' ⬝ᵥ m' = 1
        · filter_upwards [hm' h.1 h.2] with q hq hadm hne'
          obtain ⟨-, -, -, hadm'⟩ := hadm
          simp only [Fin.cons_zero, Fin.tail_cons] at hadm'
          simp only [AvoidsLater, Fin.cons_zero, Fin.tail_cons]
          refine hq hadm' fun j => ?_
          simpa [centres] using hne' j.succ
        · refine Eventually.of_forall fun q hadm => absurd ⟨?_, ?_⟩ h
          · simpa using hadm.2.2.1
          · simpa using hadm.2.1
    filter_upwards [hA hwm hm, hlater, ih P hu (T - s)] with q hq1 hq2 hq3 hadm
    obtain ⟨-, -, -, hadm'⟩ := hadm
    simp only [Fin.cons_zero, Fin.tail_cons] at hadm'
    have h1 := hq1 hadm'
    simp only [IsGoodPath, Fin.cons_zero, Fin.tail_cons, zero_smul, sub_zero, ← hPdef, ← hudef]
    refine ⟨h1, hq2 hadm' fun i h => ?_, hq3 hadm'⟩
    exact segmentClear_zero_iff.1 (h1 i) 1 ⟨zero_le_one, le_rfl⟩ (by rw [one_smul, ← hPdef, h])

end PhysicsMath.StatisticalMechanics.LorentzGas
