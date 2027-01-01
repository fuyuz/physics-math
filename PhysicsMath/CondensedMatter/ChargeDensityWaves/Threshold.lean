module

public import PhysicsMath.CondensedMatter.ChargeDensityWaves.SlidingVelocity

/-!
# The threshold field for sliding

A pinned structure with connected springs has a configuration at rest exactly at the drives at
which its sliding velocity vanishes, and these drives form a closed interval `[F₋, F₊]`: below the
threshold nothing slides, above it the structure does.

That a vanishing velocity implies a state at rest uses that the motion is a gradient flow: the
phases then stay bounded, the energy decreases to a limit, and along a sequence of times the
forces tend to zero.

## Physical assumptions
Those of `PinnedPhases`: overdamped motion of phases at fixed amplitude, an input.

## Main definitions
- `PinnedPhases.IsRest`, `PinnedPhases.energy`
- `PinnedPhases.thresholdUp`, `PinnedPhases.thresholdDown`

## Main results
- `PinnedPhases.velocity_eq_zero_iff`: `v F = 0` exactly if a state at rest exists
- `PinnedPhases.setOf_exists_isRest_eq_Icc`: the drives with a state at rest form `[F₋, F₊]`
- `PinnedPhases.velocity_pos_of_thresholdUp_lt`, `PinnedPhases.velocity_neg_of_lt_thresholdDown`

## References
- D. S. Fisher, *Sliding charge-density waves as a dynamic critical phenomenon*,
  Phys. Rev. B **31**, 1396 (1985), doi 10.1103/PhysRevB.31.1396
- A. A. Middleton, *Asymptotic uniqueness of the sliding state for charge-density waves*,
  Phys. Rev. Lett. **68**, 670 (1992), doi 10.1103/PhysRevLett.68.670
-/

@[expose] public section

open Real Set Finset Filter MeasureTheory
open scoped NNReal Topology

namespace PhysicsMath.CondensedMatter.ChargeDensityWaves

namespace PinnedPhases

variable {ι : Type*} [Fintype ι] (S : PinnedPhases ι) {F : ℝ}

/-- The configuration `y` is **at rest** under the drive `F`: no force acts on any site. -/
def IsRest (F : ℝ) (y : ι → ℝ) : Prop := ∀ i, S.force F y i = 0

/-- The potential energy of the springs, the drive and the impurities. -/
noncomputable def energy (F : ℝ) (y : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, S.coupling i j * (y i - y j) ^ 2) / 4
    - ∑ i, (F * y i + ∫ s in (0 : ℝ)..y i, S.pin i s)

theorem continuous_energy (F : ℝ) : Continuous (S.energy F) := by
  have h : ∀ i, Continuous fun y : ι → ℝ => ∫ s in (0 : ℝ)..y i, S.pin i s := fun i =>
    (intervalIntegral.continuous_primitive
      (fun _ _ => (S.lipschitz_pin i).continuous.intervalIntegrable _ _) 0).comp
      (continuous_apply i)
  unfold energy
  fun_prop

/-- The force of the springs does work equal to the decrease of their energy. -/
private theorem sum_coupling_mul_sub (y v : ι → ℝ) :
    ∑ i, ∑ j, S.coupling i j * ((y i - y j) * (v i - v j)) = -(2 * ∑ i, S.pull y i * v i) := by
  have h1 : ∑ i, ∑ j, S.coupling i j * ((y i - y j) * v i) = -∑ i, S.pull y i * v i := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pull, sum_mul, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, S.coupling i j * ((y i - y j) * v j)
      = -∑ i, ∑ j, S.coupling i j * ((y i - y j) * v i) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [S.coupling_symm]; ring
  simp only [mul_sub, sum_sub_distrib] at h2 h1 ⊢
  linarith

/-- **The motion is a gradient flow**: the energy decreases at the rate `∑ (x i')²`. -/
theorem IsMotion.hasDerivAt_energy {S : PinnedPhases ι} {x : ℝ → ι → ℝ} (hx : S.IsMotion F x)
    (t : ℝ) :
    HasDerivAt (fun t => S.energy F (x t)) (-∑ i, S.force F (x t) i ^ 2) t := by
  have h1 : HasDerivAt (fun t => ∑ i, ∑ j, S.coupling i j * (x t i - x t j) ^ 2)
      (∑ i, ∑ j, 2 * (S.coupling i j *
        ((x t i - x t j) * (S.force F (x t) i - S.force F (x t) j)))) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    refine ((((hx.hasDerivAt_apply t i).fun_sub (hx.hasDerivAt_apply t j)).fun_pow 2).const_mul
      (S.coupling i j)).congr_deriv ?_
    push_cast
    ring
  have h2 : HasDerivAt (fun t => ∑ i, (F * x t i + ∫ s in (0 : ℝ)..x t i, S.pin i s))
      (∑ i, (F * S.force F (x t) i + S.pin i (x t i) * S.force F (x t) i)) t := by
    refine HasDerivAt.fun_sum fun i _ => ((hx.hasDerivAt_apply t i).const_mul F).add ?_
    exact ((S.lipschitz_pin i).continuous.integral_hasStrictDerivAt 0 (x t i)).hasDerivAt.comp t
      (hx.hasDerivAt_apply t i)
  refine ((h1.div_const 4).sub h2).congr_deriv ?_
  simp only [← mul_sum]
  rw [S.sum_coupling_mul_sub]
  have e : ∑ i, S.force F (x t) i ^ 2 = ∑ i, S.pull (x t) i * S.force F (x t) i
      + ∑ i, (F * S.force F (x t) i + S.pin i (x t i) * S.force F (x t) i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [force]
    ring
  rw [e]
  ring

variable {S}

/-- A configuration at rest is a motion. -/
theorem IsRest.isMotion {y : ι → ℝ} (hy : S.IsRest F y) : S.IsMotion F fun _ => y := by
  intro t
  rw [show S.force F y = 0 from funext hy]
  exact hasDerivAt_const t y

variable (S) [Nonempty ι]

/-- A state at rest exists only if the velocity vanishes. -/
theorem velocity_eq_zero_of_isRest {y : ι → ℝ} (hy : S.IsRest F y) : S.velocity F = 0 := by
  -- the motion from zero stays within a bounded distance of the state at rest
  obtain ⟨C, hC⟩ := S.exists_abs_sub_motionFromZero_le hy.isMotion
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h0 (c : ℝ) : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_nhds_unique (S.tendsto_top_div F) (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h0 (y i - C)) (h0 (univ.sup' univ_nonempty y + C)) ?_ ?_)
  · filter_upwards [eventually_gt_atTop 0] with t ht
    refine div_le_div_of_nonneg_right ?_ ht.le
    linarith [(abs_le.1 (hC t ht.le i)).2, S.le_top F t i]
  · filter_upwards [eventually_gt_atTop 0] with t ht
    refine div_le_div_of_nonneg_right (sup'_le _ _ fun j _ => ?_) ht.le
    linarith [(abs_le.1 (hC t ht.le j)).1, le_sup' y (mem_univ j)]

/-- At vanishing velocity the motion from zero stays bounded. -/
theorem exists_abs_motionFromZero_le (hS : S.IsConnected) (hv : S.velocity F = 0) :
    ∃ R, ∀ t, 0 < t → ∀ i, |S.motionFromZero F t i| ≤ R := by
  obtain ⟨R, hR⟩ := S.exists_top_sub_bot_le hS
  refine ⟨R + 2 * π, fun t ht i => ?_⟩
  have h1 := S.velocity_le_of_top F ht
  have h2 := S.le_velocity_of_bot hS F ht
  rw [hv] at h1 h2
  rw [le_div_iff₀ ht, zero_mul] at h1
  rw [div_le_iff₀ ht, zero_mul] at h2
  have h3 := hR F t ht.le
  have h4 := S.le_top F t i
  have h5 := S.bot_le F t i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **A state at rest exists if the velocity vanishes.** -/
theorem exists_isRest_of_velocity_eq_zero (hS : S.IsConnected) (hv : S.velocity F = 0) :
    ∃ y, S.IsRest F y := by
  obtain ⟨R, hR⟩ := S.exists_abs_motionFromZero_le hS hv
  have hm := S.isMotion_motionFromZero F
  set x := S.motionFromZero F with hx
  set K : Set (ι → ℝ) := Metric.closedBall 0 (max R 0) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hmem : ∀ t, 0 < t → x t ∈ K := fun t ht => by
    rw [hK, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    exact fun i => (hR t ht i).trans (le_max_left _ _)
  set E : ℕ → ℝ := fun n => S.energy F (x (n + 1)) with hE
  have hanti : Antitone fun t => S.energy F (x t) :=
    antitone_of_hasDerivAt_nonpos (fun t => hm.hasDerivAt_energy t)
      fun t => neg_nonpos.mpr (sum_nonneg fun _ _ => sq_nonneg _)
  have hEanti : Antitone E := fun n k hnk => hanti (by exact_mod_cast Nat.add_le_add_right hnk 1)
  have hEbdd : BddBelow (range E) := by
    obtain ⟨c, hc⟩ := (hKc.image (S.continuous_energy F)).bddBelow
    refine ⟨c, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hc ⟨_, hmem _ (by positivity), rfl⟩
  have hElim := tendsto_atTop_ciInf hEanti hEbdd
  have hdiff : Tendsto (fun n => E (n + 1) - E n) atTop (𝓝 0) := by
    simpa using (hElim.comp (tendsto_add_atTop_nat 1)).sub hElim
  -- times in `(n + 1, n + 2)` at which the forces are small
  have hmvt : ∀ n : ℕ, ∃ s ∈ Ioo ((n : ℝ) + 1) (n + 2),
      -∑ i, S.force F (x s) i ^ 2 = E (n + 1) - E n := fun n => by
    obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope (fun t => S.energy F (x t))
      (fun t => -∑ i, S.force F (x t) i ^ 2) (a := (n : ℝ) + 1) (b := n + 2) (by linarith)
      ((S.continuous_energy F).comp hm.continuous).continuousOn
      fun t _ => hm.hasDerivAt_energy t
    refine ⟨s, hs, h.trans ?_⟩
    have e1 : (n : ℝ) + 2 - (n + 1) = 1 := by ring
    have e2 : ((n + 1 : ℕ) : ℝ) + 1 = n + 2 := by push_cast; ring
    simp only [hE, e1, e2, div_one]
  choose s hs hsE using hmvt
  obtain ⟨y, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq (x := fun n => x (s n)) fun n =>
    hmem _ ((show (0 : ℝ) < n + 1 by positivity).trans (hs n).1)
  obtain ⟨Λ, hΛ⟩ := S.exists_lipschitzWith_force
  have hc : Continuous fun y => ∑ i, S.force F y i ^ 2 :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (hΛ F).continuous).pow 2
  have h0 : ∑ i, S.force F y i ^ 2 = 0 := by
    refine tendsto_nhds_unique ((hc.tendsto y).comp hlim) ?_
    have h := (hdiff.comp hφ.tendsto_atTop).neg
    rw [neg_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, ← hsE, neg_neg]
  refine ⟨y, fun i => ?_⟩
  exact pow_eq_zero_iff two_ne_zero |>.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 i (Finset.mem_univ i))

/-- **The velocity vanishes exactly if a state at rest exists.** -/
theorem velocity_eq_zero_iff (hS : S.IsConnected) : S.velocity F = 0 ↔ ∃ y, S.IsRest F y :=
  ⟨S.exists_isRest_of_velocity_eq_zero hS, fun ⟨_, hy⟩ => S.velocity_eq_zero_of_isRest hy⟩

/-- The **upper threshold** `F₊`: the largest drive with a state at rest. -/
noncomputable def thresholdUp : ℝ := sSup {F | ∃ y, S.IsRest F y}

/-- The **lower threshold** `F₋`: the smallest drive with a state at rest. -/
noncomputable def thresholdDown : ℝ := sInf {F | ∃ y, S.IsRest F y}

private theorem isCompact_nonempty_setOf_isRest (hS : S.IsConnected) :
    IsCompact {F | ∃ y, S.IsRest F y} ∧ {F | ∃ y, S.IsRest F y}.Nonempty := by
  obtain ⟨B, hB0, hB⟩ := S.exists_pin_bound
  have heq : {F | ∃ y, S.IsRest F y} = S.velocity ⁻¹' {0} := by
    ext F
    exact (S.velocity_eq_zero_iff hS).symm
  have hsub : S.velocity ⁻¹' {0} ⊆ Icc (-B) B := fun F (hF : S.velocity F = 0) => by
    have h := S.velocity_mem_Icc hB F
    rw [hF] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [heq]
  refine ⟨isCompact_Icc.of_isClosed_subset
    (isClosed_singleton.preimage (S.continuous_velocity hS)) hsub, ?_⟩
  have h1 := (S.velocity_mem_Icc hB (-B)).2
  have h2 := (S.velocity_mem_Icc hB B).1
  rw [neg_add_cancel] at h1
  rw [sub_self] at h2
  obtain ⟨F, -, hF⟩ := intermediate_value_Icc (neg_le_self hB0)
    (S.continuous_velocity hS).continuousOn ⟨h1, h2⟩
  exact ⟨F, hF⟩

/-- **The drives with a state at rest form the closed interval `[F₋, F₊]`.** -/
theorem setOf_exists_isRest_eq_Icc (hS : S.IsConnected) :
    {F | ∃ y, S.IsRest F y} = Icc S.thresholdDown S.thresholdUp := by
  obtain ⟨hc, hne⟩ := S.isCompact_nonempty_setOf_isRest hS
  refine Subset.antisymm
    (fun F hF => ⟨csInf_le hc.bddBelow hF, le_csSup hc.bddAbove hF⟩) fun F hF => ?_
  have h1 : S.velocity S.thresholdDown = 0 := (S.velocity_eq_zero_iff hS).mpr (hc.sInf_mem hne)
  have h2 : S.velocity S.thresholdUp = 0 := (S.velocity_eq_zero_iff hS).mpr (hc.sSup_mem hne)
  have h3 := S.monotone_velocity hF.1
  have h4 := S.monotone_velocity hF.2
  rw [h1] at h3
  rw [h2] at h4
  exact (S.velocity_eq_zero_iff hS).mp (le_antisymm h4 h3)

theorem thresholdDown_le_thresholdUp (hS : S.IsConnected) :
    S.thresholdDown ≤ S.thresholdUp := by
  obtain ⟨hc, hne⟩ := S.isCompact_nonempty_setOf_isRest hS
  exact (csInf_le hc.bddBelow hne.some_mem).trans (le_csSup hc.bddAbove hne.some_mem)

/-- **Above the threshold the structure slides forwards.** -/
theorem velocity_pos_of_thresholdUp_lt (hS : S.IsConnected) (hF : S.thresholdUp < F) :
    0 < S.velocity F := by
  have h0 : S.velocity S.thresholdUp = 0 :=
    (S.velocity_eq_zero_iff hS).mpr
      ((S.isCompact_nonempty_setOf_isRest hS).1.sSup_mem
        (S.isCompact_nonempty_setOf_isRest hS).2)
  refine (h0 ▸ S.monotone_velocity hF.le).lt_of_ne fun h => ?_
  exact not_le.mpr hF (le_csSup (S.isCompact_nonempty_setOf_isRest hS).1.bddAbove
    ((S.velocity_eq_zero_iff hS).mp h.symm))

/-- **Below the lower threshold the structure slides backwards.** -/
theorem velocity_neg_of_lt_thresholdDown (hS : S.IsConnected) (hF : F < S.thresholdDown) :
    S.velocity F < 0 := by
  have h0 : S.velocity S.thresholdDown = 0 :=
    (S.velocity_eq_zero_iff hS).mpr
      ((S.isCompact_nonempty_setOf_isRest hS).1.sInf_mem
        (S.isCompact_nonempty_setOf_isRest hS).2)
  refine (h0 ▸ S.monotone_velocity hF.le).lt_of_ne fun h => ?_
  exact not_le.mpr hF (csInf_le (S.isCompact_nonempty_setOf_isRest hS).1.bddBelow
    ((S.velocity_eq_zero_iff hS).mp h))

end PinnedPhases

end PhysicsMath.CondensedMatter.ChargeDensityWaves
