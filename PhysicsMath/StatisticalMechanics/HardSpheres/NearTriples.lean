module

public import PhysicsMath.Mathematics.PiShear
public import PhysicsMath.StatisticalMechanics.HardSpheres.PhaseSpace

/-!
# Close triples of hard spheres

The states in which some sphere has two others within a distance of order `h` of contact have a
volume of order `h²`.

## Physical assumptions
None beyond the phase space of `PhaseSpace.lean`.

## Main results
- `exists_volume_nearTriples_le`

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

/-! ## Close triples -/

/-- The states with coordinates at most `L` in which some sphere is within `ε + h` of two
others. -/
def nearTriples (ε L h : ℝ) : Set (State N) :=
  {z | (∀ i, radius (z i).1 ≤ L ∧ radius (z i).2 ≤ L) ∧ z ∈ phaseSpace ε N ∧
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ radiusSq ((z i).1 - (z j).1) ≤ (ε + h) ^ 2
      ∧ radiusSq ((z i).1 - (z k).1) ≤ (ε + h) ^ 2}

/-- The spherical shell `ε ≤ |y| ≤ ε + h`. -/
def shell (ε h : ℝ) : Set Space3 :=
  {y | ε ^ 2 ≤ radiusSq y ∧ radiusSq y ≤ (ε + h) ^ 2}

theorem measurableSet_shell (ε h : ℝ) : MeasurableSet (shell ε h) :=
  (measurableSet_le measurable_const continuous_radiusSq.measurable).inter
    (measurableSet_le continuous_radiusSq.measurable measurable_const)

theorem volume_shell_le {h : ℝ} (hε : 0 < ε) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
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
    have hle : volume (E i j k) ≤ volume F := by
      -- translate the positions of `j` and `k` by the position of `i`
      have : (volume : Measure Particle).IsAddRightInvariant := by
        rw [Measure.volume_eq_prod]
        infer_instance
      have hT := measurePreserving_pi_sub_apply (volume : Measure Particle)
        (fun l : Fin N => l = j ∨ l = k) (i := i) (by simp [hij, hik])
        (τ := fun q => (q.1, 0)) (by fun_prop)
      refine (measure_mono (fun z hz => ?_)).trans_eq
        (hT.measure_preimage hFm.nullMeasurableSet)
      obtain ⟨-, -, -, hb, h5, h6, h7, h8⟩ := hz
      intro l _
      by_cases hl : l = j ∨ l = k
      · simp only [hS, hl, ite_true]
        rcases hl with rfl | rfl
        · exact ⟨h5, by simpa using h6⟩
        · exact ⟨h7, by simpa using h8⟩
      · simp only [hS, hl, ite_false]
        exact hb l (fun h => hl (Or.inl h)) fun h => hl (Or.inr h)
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
