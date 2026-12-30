module

public import PhysicsMath.CondensedMatter.Ferroelectrics.CoerciveField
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

/-- **Switching**: in a field above the coercive field there is a single equilibrium, and every
relaxing polarization tends to it. -/
theorem IsRelaxation.tendsto_switched (hα : α < 0) (hb : 0 < b)
    (hE : coerciveField α b < |E|) :
    ∃ Ps, landauForceField α b Ps = E ∧ (∀ x, landauForceField α b x = E → x = Ps) ∧
      ∀ P, IsRelaxation α b E P → Tendsto P atTop (𝓝 Ps) := by
  obtain ⟨s, hs, hα', hc⟩ := exists_turning_point hα hb
  rw [hc] at hE
  -- an equilibrium beyond `±2s`
  have hcont : Continuous (landauForceField α b) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasStrictDerivAt_landauForceField α b x).hasDerivAt.continuousAt
  obtain ⟨Ps, hPs, hbig⟩ : ∃ Ps, landauForceField α b Ps = E ∧ (2 * s) ^ 2 < Ps ^ 2 := by
    set M := 2 * s + |E| / (b * s ^ 2) + 1 with hM
    have hq : 0 ≤ |E| / (b * s ^ 2) := div_nonneg (abs_nonneg _) (by positivity)
    have hM2 : 2 * s ≤ M := by linarith
    have hbig : |E| ≤ landauForceField α b M := by
      have h1 : |E| ≤ M * (b * s ^ 2) := by
        rw [← div_le_iff₀ (by positivity)]
        linarith
      have h2 : M * (b * s ^ 2) ≤ landauForceField α b M := by
        have e : landauForceField α b M - M * (b * s ^ 2) = b * M * (M ^ 2 - (2 * s) ^ 2) := by
          rw [landauForceField, hα']
          ring
        have h3 : 0 ≤ b * M * (M ^ 2 - (2 * s) ^ 2) :=
          mul_nonneg (mul_nonneg hb.le (by linarith))
            (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hM2 2))
        linarith
      exact h1.trans h2
    have h4 : landauForceField α b (2 * s) = 2 * b * s ^ 3 := by rw [landauForceField, hα']; ring
    have h5 : landauForceField α b (-(2 * s)) = -(2 * b * s ^ 3) := by
      rw [landauForceField, hα']; ring
    have hodd : landauForceField α b (-M) = -landauForceField α b M := by
      rw [landauForceField, landauForceField]
      ring
    rcases lt_abs.mp hE with h | h
    · rw [abs_of_pos (lt_trans (by positivity) h)] at hbig
      obtain ⟨x, hx, hxE⟩ := intermediate_value_Icc hM2 hcont.continuousOn
        (⟨h4.symm ▸ h.le, hbig⟩ : E ∈ Icc _ _)
      refine ⟨x, hxE, pow_lt_pow_left₀ (lt_of_le_of_ne hx.1 fun e => ?_) (by positivity)
        two_ne_zero⟩
      rw [← e, h4] at hxE
      exact h.ne hxE
    · have hneg : E < 0 := by
        have : 0 < 2 * b * s ^ 3 := by positivity
        linarith
      rw [abs_of_neg hneg] at hbig
      obtain ⟨x, hx, hxE⟩ := intermediate_value_Icc (neg_le_neg hM2) hcont.continuousOn
        (⟨by rw [hodd]; linarith, h5.symm ▸ (by linarith)⟩ : E ∈ Icc _ _)
      refine ⟨x, hxE, ?_⟩
      have hx2 : x < -(2 * s) := lt_of_le_of_ne hx.2 fun e => by
        rw [e, h5] at hxE
        linarith
      rw [← neg_sq x]
      exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  set c := α + 3 / 4 * b * Ps ^ 2 with hcdef
  have hc0 : 0 < c := by
    have e : c = 3 / 4 * b * (Ps ^ 2 - (2 * s) ^ 2) := by
      rw [hcdef, hα']
      ring
    rw [e]
    exact mul_pos (by positivity) (sub_pos.mpr hbig)
  -- the force is monotone towards this equilibrium, at least with the slope `c`
  have hslope : ∀ x, c * (x - Ps) ^ 2 ≤ (x - Ps) * (landauForceField α b x - E) := fun x => by
    have e : (x - Ps) * (landauForceField α b x - E) - c * (x - Ps) ^ 2
        = b * (x - Ps) ^ 2 * (x + Ps / 2) ^ 2 := by
      rw [← hPs, hcdef, landauForceField, landauForceField]
      ring
    have h : 0 ≤ b * (x - Ps) ^ 2 * (x + Ps / 2) ^ 2 :=
      mul_nonneg (mul_nonneg hb.le (sq_nonneg _)) (sq_nonneg _)
    linarith
  refine ⟨Ps, hPs, fun x hx => ?_, fun P hP => ?_⟩
  · have h := hslope x
    rw [hx, sub_self, mul_zero] at h
    have h1 : (x - Ps) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h hc0) (sq_nonneg _)
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)
  set W : ℝ → ℝ := fun t => (P t - Ps) ^ 2 * exp (2 * c * t) with hW
  have hWd : ∀ t, 0 ≤ t → HasDerivAt W (2 * exp (2 * c * t) *
      (c * (P t - Ps) ^ 2 - (P t - Ps) * (landauForceField α b (P t) - E))) t := fun t ht => by
    have h1 := ((hP t ht).sub_const Ps).fun_pow 2
    have h2 : HasDerivAt (fun t => exp (2 * c * t)) (exp (2 * c * t) * (2 * c)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * c)).exp
    refine (h1.mul h2).congr_deriv ?_
    push_cast
    ring
  have hanti : AntitoneOn W (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hWd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hWd t (interior_subset ht)).hasDerivWithinAt) fun t _ => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hslope _))
  have h0 : Tendsto (fun t => W 0 * exp (-(2 * c * t))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (mul_pos two_pos hc0))
    simpa using h.const_mul (W 0)
  have hsq : Tendsto (fun t => (P t - Ps) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h := hanti self_mem_Ici ht ht
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    exact h
  have h := hsq.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h
  exact tendsto_sub_nhds_zero_iff.mp ((tendsto_zero_iff_abs_tendsto_zero _).mpr h)

end PhysicsMath.CondensedMatter.Ferroelectrics
