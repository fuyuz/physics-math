module

public import PhysicsMath.StatisticalMechanics.MeanField.Conservation

/-!
# Example: harmonic attraction

For `K(x) = -x`, that is `W(x) = |x|²/2`, the mean force is `(K * ρ_t)(x) = m(t) - x` with the mean
position `m(t)`. Momentum is conserved, so `m(t) = m₀ + p₀ t`, and every particle oscillates around
the center of mass:
`x(t) = m(t) + (x - m₀) cos t + (v - p₀) sin t`.

The force is Lipschitz continuous but not bounded. This shows that the definitions of
`MeanField/Basic.lean` are not empty, with an explicit solution.

## Main results
- `harmonicFlow`, `isCharacteristicFlow_harmonicFlow`
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.MeanField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

/-- The flow of the oscillation around a center of mass that starts at `m` with the velocity
`p`. -/
noncomputable def harmonicFlow (m p : E) (t : ℝ) (z : E × E) : E × E :=
  (m + t • p + Real.cos t • (z.1 - m) + Real.sin t • (z.2 - p),
    p - Real.sin t • (z.1 - m) + Real.cos t • (z.2 - p))

/-- **The characteristic flow for harmonic attraction**, for every distribution with finite first
moment: `m` and `p` are its mean position and mean velocity. -/
theorem isCharacteristicFlow_harmonicFlow (μ₀ : Measure (E × E)) [IsProbabilityMeasure μ₀]
    (hμ : Integrable (fun z => ‖z‖) μ₀) :
    IsCharacteristicFlow (fun x : E => -x) μ₀
      (harmonicFlow (∫ z, z.1 ∂μ₀) (∫ z, z.2 ∂μ₀)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set m := ∫ z, z.1 ∂μ₀ with hm
  set p := ∫ z, z.2 ∂μ₀ with hp
  have hid : Integrable (fun z : E × E => z) μ₀ :=
    (integrable_norm_iff aestronglyMeasurable_id).1 hμ
  have h1 : Integrable (fun z : E × E => z.1 - m) μ₀ := hid.fst.sub (integrable_const _)
  have h2 : Integrable (fun z : E × E => z.2 - p) μ₀ := hid.snd.sub (integrable_const _)
  have hc : ∀ t, Continuous (harmonicFlow m p t) := fun t => by
    unfold harmonicFlow
    fun_prop
  have h01 : ∫ z, (z.1 - m) ∂μ₀ = 0 := by
    rw [integral_sub hid.fst (integrable_const _), integral_const, probReal_univ, one_smul, ← hm,
      sub_self]
  have h02 : ∫ z, (z.2 - p) ∂μ₀ = 0 := by
    rw [integral_sub hid.snd (integrable_const _), integral_const, probReal_univ, one_smul, ← hp,
      sub_self]
  have hX : ∀ t, Integrable (fun w => (harmonicFlow m p t w).1) μ₀ := fun t =>
    ((integrable_const _).add (h1.smul _)).add (h2.smul _)
  have hV : ∀ t, Integrable (fun w => (harmonicFlow m p t w).2) μ₀ := fun t =>
    ((integrable_const _).sub (h1.smul _)).add (h2.smul _)
  -- the mean position moves uniformly
  have hmean : ∀ t, ∫ w, (harmonicFlow m p t w).1 ∂μ₀ = m + t • p := by
    intro t
    have e1 : Integrable (fun w : E × E => Real.cos t • (w.1 - m)) μ₀ := h1.smul _
    have e2 : Integrable (fun w : E × E => Real.sin t • (w.2 - p)) μ₀ := h2.smul _
    simp only [harmonicFlow]
    have e3 : Integrable (fun w : E × E => m + t • p + Real.cos t • (w.1 - m)) μ₀ :=
      (integrable_const _).add e1
    rw [integral_add e3 e2, integral_add (integrable_const _) e1, integral_const, probReal_univ,
      one_smul, integral_smul, integral_smul, h01, h02, smul_zero, smul_zero, add_zero, add_zero]
  refine ⟨fun z => ?_, fun t => (hc t).measurable, fun T => ?_, fun z t => ?_⟩
  · simp [harmonicFlow]
  · have hi : ∀ t, Integrable (fun w => ‖harmonicFlow m p t w‖) μ₀ := fun t => by
      have h : Integrable (fun w => harmonicFlow m p t w) μ₀ := (hX t).prodMk (hV t)
      exact h.norm
    set g : E × E → ℝ := fun w => ‖m‖ + |T| * ‖p‖ + ‖w.1 - m‖ + ‖w.2 - p‖
      + (‖p‖ + ‖w.1 - m‖ + ‖w.2 - p‖) with hg
    have hgi : Integrable g μ₀ :=
      (((integrable_const _).add h1.norm).add h2.norm).add
        (((integrable_const _).add h1.norm).add h2.norm)
    refine ⟨∫ w, g w ∂μ₀, fun t ht => ⟨hi t, integral_mono (hi t) hgi fun w => ?_⟩⟩
    have hs : ∀ (a : ℝ) (y : E), |a| ≤ 1 → ‖a • y‖ ≤ ‖y‖ := fun a y ha => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ha
    have hc1 := hs _ (w.1 - m) (Real.abs_cos_le_one t)
    have hs1 := hs _ (w.2 - p) (Real.abs_sin_le_one t)
    have hc2 := hs _ (w.2 - p) (Real.abs_cos_le_one t)
    have hs2 := hs _ (w.1 - m) (Real.abs_sin_le_one t)
    have htp : ‖t • p‖ ≤ |T| * ‖p‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ht.trans (le_abs_self T)) (norm_nonneg _)
    refine (norm_prod_le_iff.2 ⟨?_, ?_⟩)
    · refine (norm_add_le _ _).trans ?_
      refine le_trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl htp)) hc1)) hs1) ?_
      exact le_add_of_nonneg_right (by positivity)
    · refine (norm_add_le _ _).trans ?_
      refine le_trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl hs2)) hc2) ?_
      exact le_add_of_nonneg_left (by positivity)
  · have hforce : meanForce (fun x : E => -x) (μ₀.map (harmonicFlow m p t))
        (harmonicFlow m p t z).1 = m + t • p - (harmonicFlow m p t z).1 := by
      rw [meanForce_map continuous_neg (hc t).measurable]
      simp only [neg_sub]
      rw [integral_sub (hX t) (integrable_const _), integral_const, probReal_univ, one_smul,
        hmean]
    have hd1 : HasDerivAt (fun s => (harmonicFlow m p s z).1) (harmonicFlow m p t z).2 t := by
      have h := ((((hasDerivAt_id t).smul_const p).const_add m).add
        ((Real.hasDerivAt_cos t).smul_const (z.1 - m))).add
        ((Real.hasDerivAt_sin t).smul_const (z.2 - p))
      refine h.congr_deriv ?_
      simp only [harmonicFlow, one_smul, neg_smul, sub_eq_add_neg]
    have hd2 : HasDerivAt (fun s => (harmonicFlow m p s z).2)
        (m + t • p - (harmonicFlow m p t z).1) t := by
      have h := (((Real.hasDerivAt_sin t).smul_const (z.1 - m)).const_sub p).add
        ((Real.hasDerivAt_cos t).smul_const (z.2 - p))
      refine h.congr_deriv ?_
      simp only [harmonicFlow, neg_smul]
      abel
    refine (hd1.prodMk hd2).congr_deriv ?_
    rw [vlasovField, hforce]

/-- The distributions carried by this flow solve the Vlasov equation. -/
theorem isVlasovSolution_harmonicFlow (μ₀ : Measure (E × E)) [IsProbabilityMeasure μ₀]
    (hμ : Integrable (fun z => ‖z‖) μ₀) :
    IsVlasovSolution (fun x : E => -x) fun t =>
      μ₀.map (harmonicFlow (∫ z, z.1 ∂μ₀) (∫ z, z.2 ∂μ₀) t) := by
  have h := isCharacteristicFlow_harmonicFlow μ₀ hμ
  have h0 : μ₀.map (harmonicFlow (∫ z, z.1 ∂μ₀) (∫ z, z.2 ∂μ₀) 0) = μ₀ := by
    have : harmonicFlow (∫ z : E × E, z.1 ∂μ₀) (∫ z : E × E, z.2 ∂μ₀) 0 = id := funext h.initial
    rw [this, Measure.map_id]
  exact ⟨_, by simp only [h0]; exact h, fun t => by simp only [h0]⟩

end PhysicsMath.StatisticalMechanics.MeanField
