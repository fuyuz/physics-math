module

public import PhysicsMath.Mathematics.AngularBallIntegrals

/-!
# The direction of one momentum among three

For integrands of three vectors `p`, `q`, `-p - q` that depend only on their lengths, the integral
with a weight in the angle between `q` and a fixed unit vector `u` factorizes. And the component
of `p` along `u` may be replaced by its component along `q` times the cosine of the angle of `q`.
Pure mathematics; no physical assumption is used.

## Main results
- `lintegral_three_angle`: the weight in the angle factorizes
- `lintegral_inner_projection`: `⟨u, p⟩` averages to `⟨u, q̂⟩⟨q̂, p⟩`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- **The weight in the angle factorizes**: each direction of `q` counts alike. -/
theorem lintegral_three_angle {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) {a : ℝ → ℝ≥0∞}
    (ha : Measurable a) {u : V} (hu : ‖u‖ = 1) :
    ∫⁻ x : V × V, F (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖) * a (⟪u, x.2⟫ / ‖x.2‖)
      = (∫⁻ z in Ioo (-1 : ℝ) 1, a z) * ENNReal.ofReal 2⁻¹
        * ∫⁻ x : V × V, F (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖) := by
  set H : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (2 * π) * ∫⁻ s in Ioi (0 : ℝ),
    ENNReal.ofReal (s ^ 2) * ∫⁻ z in Ioo (-1 : ℝ) 1, F (s, r, thirdSide r s z) with hH
  have hside : Measurable fun w : (ℝ × ℝ) × ℝ => thirdSide w.1.1 w.1.2 w.2 :=
    Continuous.measurable (by unfold thirdSide; fun_prop)
  have hHm : Measurable H := by
    have h1 : Measurable fun w : (ℝ × ℝ) × ℝ => F (w.1.2, w.1.1, thirdSide w.1.1 w.1.2 w.2) :=
      hF.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk hside))
    have h2 : Measurable fun w : ℝ × ℝ => ENNReal.ofReal (w.2 ^ 2)
        * ∫⁻ z in Ioo (-1 : ℝ) 1, F (w.2, w.1, thirdSide w.1 w.2 z) :=
      (by fun_prop : Measurable fun w : ℝ × ℝ => ENNReal.ofReal (w.2 ^ 2)).mul
        h1.lintegral_prod_right'
    exact h2.lintegral_prod_right'.const_mul _
  -- the integral over the first vector depends on the length of the second only
  have inner : ∀ q : V, ∫⁻ p : V, F (‖p‖, ‖q‖, ‖p + q‖) = H ‖q‖ := by
    intro q
    have hg : Measurable (Function.uncurry fun s t : ℝ => F (s, ‖q‖, t)) :=
      hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    simp only [add_comm _ q]
    exact lintegral_norm_norm_add hg q
  have hm : Measurable fun x : V × V => F (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖) :=
    hF.comp (by fun_prop)
  have ham : Measurable fun x : V × V => a (⟪u, x.2⟫ / ‖x.2‖) := ha.comp (by fun_prop)
  have h1 : ∫⁻ x : V × V, F (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖) * a (⟪u, x.2⟫ / ‖x.2‖)
      = ∫⁻ q : V, H ‖q‖ * a (⟪u, q⟫ / ‖q‖) := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ (hm.fun_mul ham).aemeasurable]
    refine lintegral_congr fun q => ?_
    dsimp only
    rw [lintegral_mul_const _ (f := fun p : V => F (‖p‖, ‖q‖, ‖p + q‖))
      (hF.comp (by fun_prop : Measurable fun p : V => (‖p‖, ‖q‖, ‖p + q‖))), inner]
  have h2 : ∫⁻ x : V × V, F (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖) = ∫⁻ q : V, H ‖q‖ := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable]
    exact lintegral_congr inner
  have h3 : Measurable (Function.uncurry fun r z : ℝ => H r * a z) :=
    (hHm.comp measurable_fst).mul (ha.comp measurable_snd)
  have h4 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ∫⁻ z in Ioo (-1 : ℝ) 1, H r * a z
      = (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * H r)
        * ∫⁻ z in Ioo (-1 : ℝ) 1, a z := by
    rw [← lintegral_mul_const _ (f := fun r => ENNReal.ofReal (r ^ 2) * H r)
      ((by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2)).mul hHm)]
    refine lintegral_congr fun r => ?_
    simp only [lintegral_const_mul _ ha, mul_assoc]
  have h5 : ENNReal.ofReal (2 * π) = ENNReal.ofReal 2⁻¹ * ENNReal.ofReal (4 * π) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [h1, h2, lintegral_norm_angle (F := fun r z => H r * a z) h3 hu, h4,
    lintegral_norm_three hHm, h5]
  ring

/-- The reflection in the line of `q`. -/
private theorem lineReflection_apply (q p : V) :
    (ℝ ∙ q).reflection p = (2 * (⟪q, p⟫ / ‖q‖ ^ 2)) • q - p := by
  rw [Submodule.reflection_apply, Submodule.starProjection_singleton, two_smul ℕ, two_mul,
    add_smul, RCLike.ofReal_real_eq_id, id]

/-- **The projection on the line of `q`**: in an integral over `p` that knows only `|p|` and
`|p + q|`, the component `⟨u, p⟩` may be replaced by `(⟨u, q⟩/|q|) (⟨q, p⟩/|q|)`, the latter
written with the lengths. -/
theorem lintegral_inner_projection {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) {u q : V}
    (hu : ‖u‖ = 1) (hq : q ≠ 0) :
    ∫⁻ p : V, Φ (‖p‖, ‖p + q‖) * ENNReal.ofReal (‖p‖ + ⟪u, p⟫)
      = ∫⁻ p : V, Φ (‖p‖, ‖p + q‖) * ENNReal.ofReal (‖p‖ + ⟪u, q⟫ / ‖q‖
          * ((‖p + q‖ ^ 2 - ‖p‖ ^ 2 - ‖q‖ ^ 2) / (2 * ‖q‖))) := by
  set R := (ℝ ∙ q).reflection with hR
  have hq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have hRq : R q = q := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self q)
  have hsum : ∀ p, ‖R p + q‖ = ‖p + q‖ := fun p => by
    conv_lhs => rw [← hRq, ← map_add]
    exact R.norm_map _
  have hm : ∀ f : V → ℝ, Measurable f →
      Measurable fun p : V => Φ (‖p‖, ‖p + q‖) * ENNReal.ofReal (f p) := fun f hf =>
    (hΦ.comp (by fun_prop)).mul hf.ennreal_ofReal
  have hrefl : ∫⁻ p : V, Φ (‖p‖, ‖p + q‖) * ENNReal.ofReal (‖p‖ + ⟪u, p⟫)
      = ∫⁻ p : V, Φ (‖p‖, ‖p + q‖) * ENNReal.ofReal (‖p‖ + ⟪u, R p⟫) := by
    rw [← R.measurePreserving.lintegral_comp (hm (fun p => ‖p‖ + ⟪u, p⟫) (by fun_prop))]
    refine lintegral_congr fun p => ?_
    rw [R.norm_map, hsum]
  set k : V → ℝ := fun p => ⟪u, q⟫ / ‖q‖ * ((‖p + q‖ ^ 2 - ‖p‖ ^ 2 - ‖q‖ ^ 2) / (2 * ‖q‖))
    with hk
  have hbound : ∀ w : V, 0 ≤ ‖w‖ + ⟪u, w⟫ := fun w => by
    have h1 := neg_le_of_abs_le (abs_real_inner_le_norm u w)
    rw [hu, one_mul] at h1
    linarith
  have hsymm : ∀ p, ⟪u, p⟫ + ⟪u, R p⟫ = 2 * k p := by
    intro p
    have h1 : (‖p + q‖ ^ 2 - ‖p‖ ^ 2 - ‖q‖ ^ 2) / 2 = ⟪q, p⟫ := by
      rw [norm_add_sq_real, real_inner_comm q p]
      ring
    have h2 : (‖p + q‖ ^ 2 - ‖p‖ ^ 2 - ‖q‖ ^ 2) / (2 * ‖q‖) = ⟪q, p⟫ / ‖q‖ := by
      rw [← h1]
      ring
    rw [hR, lineReflection_apply, inner_sub_right, real_inner_smul_right, hk]
    simp only [h2]
    field_simp
    ring
  have hpos : ∀ p, 0 ≤ ‖p‖ + k p := fun p => by
    have h1 := hbound p
    have h2 := hbound (R p)
    rw [R.norm_map] at h2
    linarith [hsymm p]
  have htwo : ∀ p, ENNReal.ofReal (‖p‖ + ⟪u, p⟫) + ENNReal.ofReal (‖p‖ + ⟪u, R p⟫)
      = 2 * ENNReal.ofReal (‖p‖ + k p) := by
    intro p
    have h2 := hbound (R p)
    rw [R.norm_map] at h2
    calc _ = ENNReal.ofReal (2 * (‖p‖ + k p)) := by
          rw [← ENNReal.ofReal_add (hbound p) h2]
          congr 1
          linear_combination hsymm p
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hkm : Measurable fun p : V => ‖p‖ + k p :=
    Continuous.measurable (by rw [hk]; fun_prop)
  refine (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  conv_lhs => rw [two_mul]; arg 2; rw [hrefl]
  rw [← lintegral_add_left (hm (fun p => ‖p‖ + ⟪u, p⟫) (by fun_prop)),
    ← lintegral_const_mul _ (hm _ hkm)]
  refine lintegral_congr fun p => ?_
  rw [← mul_add, htwo p]
  ring

end PhysicsMath.Mathematics
