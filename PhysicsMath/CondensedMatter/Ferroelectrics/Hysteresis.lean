module

public import PhysicsMath.CondensedMatter.Ferroelectrics.CoerciveField
public import PhysicsMath.Mathematics.DecayBound
public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.QuasimonotoneComparison

/-!
# Hysteresis of a ferroelectric: switching

In a field larger than the coercive field (`CoerciveField.lean`) the overdamped motion
`P' = -∂F/∂P` of Landau's energy leads from every state to the only equilibrium: the polarization is
switched.

## Physical assumptions
Landau's free energy of `Landau.lean`, an input. The dynamics `P' = -∂F/∂P` is an input, too:
relaxation without inertia and without noise, in units in which the kinetic coefficient is `1`.

## Main definitions
- `IsRelaxation`

## Main results
- `exists_isRelaxation`, `IsRelaxation.tendsto_switched`
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology NNReal

namespace PhysicsMath.CondensedMatter.Ferroelectrics

variable {α b E P : ℝ}

/-! ### Switching -/

/-- The polarization `P` **relaxes** in the field `E`: `P' = -∂F/∂P` for `t ≥ 0`. -/
def IsRelaxation (α b E : ℝ) (P : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt P (E - landauForceField α b (P t)) t

/-- The motion exists from every initial polarization. -/
theorem exists_isRelaxation (α E P₀ : ℝ) (hb : 0 < b) :
    ∃ P : ℝ → ℝ, P 0 = P₀ ∧ IsRelaxation α b E P := by
  -- cut the field off outside an interval into which it points
  obtain ⟨M, hM⟩ : ∃ M : ℝ, |P₀| ≤ M ∧ |E| + |α| + 1 ≤ b * M ^ 2 ∧ 1 ≤ M := by
    refine ⟨|P₀| + (|E| + |α| + 1) / b + 1, ?_, ?_, ?_⟩
    · have : 0 ≤ (|E| + |α| + 1) / b := div_nonneg (by positivity) hb.le
      linarith
    · set M := |P₀| + (|E| + |α| + 1) / b + 1 with hM
      have h1 : (|E| + |α| + 1) / b ≤ M := by linarith [abs_nonneg P₀]
      have h2 : 1 ≤ M := by
        have : 0 ≤ (|E| + |α| + 1) / b := div_nonneg (by positivity) hb.le
        linarith [abs_nonneg P₀]
      rw [div_le_iff₀ hb] at h1
      have h3 : M * b ≤ b * M ^ 2 := by
        rw [mul_comm, sq]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) h2) hb.le
      linarith
    · have : 0 ≤ (|E| + |α| + 1) / b := div_nonneg (by positivity) hb.le
      linarith [abs_nonneg P₀]
  obtain ⟨hP0, hbM, hM1⟩ := hM
  have hMM : -M ≤ M := by linarith
  set clip : ℝ → ℝ := fun x => projIcc (-M) M hMM x with hclip
  set v : ℝ → ℝ := fun x => E - landauForceField α b (clip x) with hv
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K (fun x => E - landauForceField α b x) (Icc (-M) M) := by
    have h : ContDiff ℝ 1 fun x => E - landauForceField α b x := by
      unfold landauForceField
      fun_prop
    exact h.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hvL : LipschitzWith (K * 1) v := by
    have h := (hK.to_restrict).comp (LipschitzWith.projIcc hMM)
    exact h
  obtain ⟨P, h0, hP⟩ := exists_hasDerivAt_of_lipschitzWith hvL P₀
  have hforce : M * (|E| + 1) ≤ landauForceField α b M * M ∧ |E| < landauForceField α b M := by
    have h1 : |E| + 1 ≤ α + b * M ^ 2 := by
      have := neg_abs_le α
      linarith
    have h2 : (|E| + 1) * 1 ≤ (α + b * M ^ 2) * M :=
      mul_le_mul h1 hM1 zero_le_one (le_trans (by positivity) h1)
    have h3 : landauForceField α b M = (α + b * M ^ 2) * M := by
      rw [landauForceField]
      ring
    rw [mul_one] at h2
    refine ⟨?_, by linarith⟩
    rw [h3, mul_comm M]
    exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have hodd : landauForceField α b (-M) = -landauForceField α b M := by
    rw [landauForceField, landauForceField]
    ring
  have hup : ∀ t, 0 ≤ t → P t ≤ M := by
    intro t ht
    have h := nonneg_of_deriv_ge_at_min (ι := Unit) (q := fun t _ => M - P t)
      (q' := fun t _ => -v (P t)) (L := 0) (fun s _ _ => (hP s).const_sub M)
      (fun s _ _ δ hδ h _ => ?_) (fun _ => by rw [h0]; linarith [le_abs_self P₀]) t ht ()
    · exact sub_nonneg.mp h
    have hc : clip (P s) = M := by
      rw [hclip]
      exact congrArg Subtype.val (projIcc_of_right_le hMM (by linarith))
    rw [zero_mul, neg_zero, neg_nonneg, hv]
    simp only [hc]
    linarith [le_abs_self E, hforce.2]
  have hlo : ∀ t, 0 ≤ t → -M ≤ P t := by
    intro t ht
    have h := nonneg_of_deriv_ge_at_min (ι := Unit) (q := fun t _ => P t - -M)
      (q' := fun t _ => v (P t)) (L := 0) (fun s _ _ => (hP s).sub_const (-M))
      (fun s _ _ δ hδ h _ => ?_) (fun _ => by rw [h0]; linarith [neg_abs_le P₀]) t ht ()
    · exact sub_nonneg.mp h
    have hc : clip (P s) = -M := by
      rw [hclip]
      exact congrArg Subtype.val (projIcc_of_le_left hMM (by linarith))
    rw [zero_mul, neg_zero, hv]
    simp only [hc, hodd]
    linarith [neg_abs_le E, hforce.2]
  refine ⟨P, h0, fun t ht => ?_⟩
  have hc : clip (P t) = P t := by
    rw [hclip]
    exact congrArg Subtype.val (projIcc_of_mem hMM ⟨hlo t ht, hup t ht⟩)
  have h := hP t
  simp only [hv, hc] at h
  exact h

/-- Above the coercive field `2 b s³`, `α = -3 b s²`, Landau's force takes the value `E` at a
polarization beyond `±2s`. -/
private theorem exists_equilibrium_beyond {s : ℝ} (hs : 0 < s) (hα : α = -(3 * b * s ^ 2))
    (hb : 0 < b) (hE : 2 * b * s ^ 3 < |E|) :
    ∃ Ps, landauForceField α b Ps = E ∧ (2 * s) ^ 2 < Ps ^ 2 := by
  -- by oddness it suffices to reach `|E|` above `2s`
  obtain ⟨x, hx, hxE⟩ : ∃ x, 2 * s < x ∧ landauForceField α b x = |E| := by
    set M := 2 * s + |E| / (b * s ^ 2) + 1 with hM
    have hq : 0 ≤ |E| / (b * s ^ 2) := div_nonneg (abs_nonneg _) (by positivity)
    have hM2 : 2 * s ≤ M := by linarith
    have hbig : |E| ≤ landauForceField α b M := by
      have h1 : |E| ≤ M * (b * s ^ 2) := by
        rw [← div_le_iff₀ (by positivity)]
        linarith
      have e : landauForceField α b M - M * (b * s ^ 2) = b * M * (M ^ 2 - (2 * s) ^ 2) := by
        rw [landauForceField, hα]
        ring
      have h2 : 0 ≤ b * M * (M ^ 2 - (2 * s) ^ 2) :=
        mul_nonneg (mul_nonneg hb.le (by linarith))
          (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hM2 2))
      linarith
    have h2s : landauForceField α b (2 * s) = 2 * b * s ^ 3 := by rw [landauForceField, hα]; ring
    have hc : Continuous (landauForceField α b) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hasStrictDerivAt_landauForceField α b x).hasDerivAt.continuousAt
    obtain ⟨x, hx, hxE⟩ := intermediate_value_Icc hM2 hc.continuousOn
      (⟨h2s.symm ▸ hE.le, hbig⟩ : |E| ∈ Icc _ _)
    refine ⟨x, lt_of_le_of_ne hx.1 fun e => ?_, hxE⟩
    rw [← e, h2s] at hxE
    exact hE.ne hxE
  have hsq : (2 * s) ^ 2 < x ^ 2 := pow_lt_pow_left₀ hx (by positivity) two_ne_zero
  rcases le_or_gt 0 E with h | h
  · exact ⟨x, hxE.trans (abs_of_nonneg h), hsq⟩
  · refine ⟨-x, ?_, (neg_sq x).symm ▸ hsq⟩
    have hodd : landauForceField α b (-x) = -landauForceField α b x := by
      rw [landauForceField, landauForceField]
      ring
    rw [hodd, hxE, abs_of_neg h, neg_neg]

/-- Seen from an equilibrium `Ps` beyond `±2s` the force is monotone, with at least the slope
`α + 3 b Ps²/4 > 0`. -/
private theorem mul_sq_le_mul_landauForceField_sub {Ps : ℝ} (hb : 0 < b)
    (hPs : landauForceField α b Ps = E) (x : ℝ) :
    (α + 3 / 4 * b * Ps ^ 2) * (x - Ps) ^ 2 ≤ (x - Ps) * (landauForceField α b x - E) := by
  have e : (x - Ps) * (landauForceField α b x - E) - (α + 3 / 4 * b * Ps ^ 2) * (x - Ps) ^ 2
      = b * (x - Ps) ^ 2 * (x + Ps / 2) ^ 2 := by
    rw [← hPs, landauForceField, landauForceField]
    ring
  have h : 0 ≤ b * (x - Ps) ^ 2 * (x + Ps / 2) ^ 2 :=
    mul_nonneg (mul_nonneg hb.le (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- **Switching**: in a field above the coercive field there is a single equilibrium, and every
relaxing polarization tends to it. -/
theorem IsRelaxation.tendsto_switched (hα : α < 0) (hb : 0 < b)
    (hE : coerciveField α b < |E|) :
    ∃ Ps, landauForceField α b Ps = E ∧ (∀ x, landauForceField α b x = E → x = Ps) ∧
      ∀ P, IsRelaxation α b E P → Tendsto P atTop (𝓝 Ps) := by
  obtain ⟨s, hs, hα', hc⟩ := exists_turning_point hα hb
  rw [hc] at hE
  obtain ⟨Ps, hPs, hbig⟩ := exists_equilibrium_beyond hs hα' hb hE
  have hslope := mul_sq_le_mul_landauForceField_sub hb hPs
  set c := α + 3 / 4 * b * Ps ^ 2 with hcdef
  have hc0 : 0 < c := by
    have e : c = 3 / 4 * b * (Ps ^ 2 - (2 * s) ^ 2) := by
      rw [hcdef, hα']
      ring
    rw [e]
    exact mul_pos (by positivity) (sub_pos.mpr hbig)
  refine ⟨Ps, hPs, fun x hx => ?_, fun P hP => ?_⟩
  · have h := hslope x
    rw [hx, sub_self, mul_zero] at h
    have h1 : (x - Ps) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h hc0) (sq_nonneg _)
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)
  -- the squared distance decays exponentially
  have hdecay : ∀ t, 0 ≤ t → (P t - Ps) ^ 2 ≤ (P 0 - Ps) ^ 2 * exp (-(2 * c) * t) := fun t ht =>
    le_mul_exp_neg_of_hasDerivAt (E := fun t => (P t - Ps) ^ 2)
      (E' := fun t => 2 * ((P t - Ps) * (E - landauForceField α b (P t)))) (T := t)
      (fun u hu => (((hP u hu.1).sub_const Ps).fun_pow 2).congr_deriv (by push_cast; ring))
      (fun u _ => by linear_combination 2 * hslope (P u)) (right_mem_Icc.2 ht)
  have h0 : Tendsto (fun t => (P 0 - Ps) ^ 2 * exp (-(2 * c) * t)) atTop (𝓝 0) := by
    have h := tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (mul_pos two_pos hc0)))
    simpa using h.const_mul ((P 0 - Ps) ^ 2)
  have hsq : Tendsto (fun t => (P t - Ps) ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
      ((eventually_ge_atTop 0).mono hdecay) h0
  have h := hsq.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h
  exact tendsto_sub_nhds_zero_iff.mp ((tendsto_zero_iff_abs_tendsto_zero _).mpr h)

end PhysicsMath.CondensedMatter.Ferroelectrics
