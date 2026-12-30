module

public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.StatisticalMechanics.MeanField.Basic

/-!
# Dobrushin's estimate

Two solutions of the Vlasov equation separate at most exponentially in the transport distance:
`W₁(μ_t, ν_t) ≤ e^{C |t|} W₁(μ_0, ν_0)` with `C = L + max 1 L`, where `L` is the Lipschitz constant
of the force. The constant does not depend on the distributions, and the force need not be bounded.

The estimate is proved for couplings: if `π` couples the initial distributions, then moving the two
points of each pair with their own flows gives a coupling at the time `t`, and its cost
`D(t) = ∫ ‖Z_t z - Y_t z'‖ dπ` satisfies `D(t) ≤ D(0) + ∫₀ᵗ C D`.

## Main definitions
- `dobrushinRate L`

## Main results
- `integral_dist_flow_le`: the estimate for couplings
- `transportDist_vlasov_le`: **Dobrushin's estimate**

## References
- R. L. Dobrushin, *Vlasov equations*, Funct. Anal. Appl. **13** (1979) 115
- F. Golse, *On the dynamics of large particle systems in the mean field limit*, arXiv:1301.5494
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology NNReal ENNReal

namespace PhysicsMath.StatisticalMechanics.MeanField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

/-- The rate `C = L + max 1 L` in Dobrushin's estimate. -/
def dobrushinRate (L : ℝ≥0) : ℝ := L + max 1 L

variable {K : E → E} {L : ℝ≥0} {μ₀ ν₀ : Measure (E × E)} [IsProbabilityMeasure μ₀]
  [IsProbabilityMeasure ν₀] {Z Y : ℝ → E × E → E × E}

omit [CompleteSpace E] in
/-- Along the two flows the distance of the two points of a coupling is dominated, uniformly on a
time interval, by an integrable function. -/
private theorem exists_integrable_bound_dist_flow (hK : LipschitzWith L K)
    (hZ : IsCharacteristicFlow K μ₀ Z) (hY : IsCharacteristicFlow K ν₀ Y)
    (π : Measure ((E × E) × (E × E))) [IsProbabilityMeasure π] (h₁ : π.fst = μ₀)
    (h₂ : π.snd = ν₀) (T : ℝ) :
    ∃ g : (E × E) × (E × E) → ℝ, Integrable g π ∧ ∀ s, |s| ≤ T → ∀ p,
      ‖Z s p.1 - Y s p.2‖ ≤ g p := by
  have hZt := hZ.isTame hK
  have hYt := hY.isTame hK
  -- the norms of the two points are integrable
  have hn₁ : Integrable (fun p : (E × E) × (E × E) => ‖p.1‖) π := by
    have h := hZ.integrable_norm_initial
    rw [← h₁] at h
    exact (integrable_map_measure continuous_norm.aestronglyMeasurable
      measurable_fst.aemeasurable).1 h
  have hn₂ : Integrable (fun p : (E × E) × (E × E) => ‖p.2‖) π := by
    have h := hY.integrable_norm_initial
    rw [← h₂] at h
    exact (integrable_map_measure continuous_norm.aestronglyMeasurable
      measurable_snd.aemeasurable).1 h
  obtain ⟨C, _, hC⟩ := hZt.growth T
  obtain ⟨C', _, hC'⟩ := hYt.growth T
  refine ⟨fun p => C * (1 + ‖p.1‖) + C' * (1 + ‖p.2‖),
    (((integrable_const _).add hn₁).const_mul _).add
      (((integrable_const _).add hn₂).const_mul _), fun s hs p => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hC s hs _) (hC' s hs _))

omit [CompleteSpace E] in
/-- The difference of the mean-field forces at the two points of a coupling is bounded by the
distance of these points and the cost of the coupling. -/
private theorem norm_field_sub_le (hK : LipschitzWith L K)
    (hZ : IsCharacteristicFlow K μ₀ Z) (hY : IsCharacteristicFlow K ν₀ Y)
    (π : Measure ((E × E) × (E × E))) [IsProbabilityMeasure π] (h₁ : π.fst = μ₀)
    (h₂ : π.snd = ν₀) {s : ℝ} (hΔi : Integrable (fun p => ‖Z s p.1 - Y s p.2‖) π)
    (p : (E × E) × (E × E)) :
    ‖vlasovField K (μ₀.map (Z s)) (Z s p.1) - vlasovField K (ν₀.map (Y s)) (Y s p.2)‖
      ≤ max 1 (L : ℝ) * ‖Z s p.1 - Y s p.2‖ + L * ∫ q, ‖Z s q.1 - Y s q.2‖ ∂π := by
  set Δ : ℝ → (E × E) × (E × E) → ℝ := fun s p => ‖Z s p.1 - Y s p.2‖ with hΔ
  set D : ℝ → ℝ := fun s => ∫ p, Δ s p ∂π with hD
  set a : ℝ := max 1 L with ha
  change _ ≤ a * Δ s p + L * D s
  replace hΔi : Integrable (Δ s) π := hΔi
  rw [hZ.vlasovField_map hK.continuous, hY.vlasovField_map hK.continuous, Prod.norm_def]
  have hD0 : 0 ≤ (L : ℝ) * D s :=
    mul_nonneg L.2 (integral_nonneg fun _ => norm_nonneg _)
  refine max_le ?_ ?_
  · have h1 : ‖(Z s p.1).2 - (Y s p.2).2‖ ≤ a * Δ s p :=
      (norm_snd_le (Z s p.1 - Y s p.2)).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    exact h1.trans (le_add_of_nonneg_right hD0)
  · have hi₁ : Integrable (fun w => K ((Z s p.1).1 - (Z s w).1)) μ₀ :=
      integrable_force hK (hZ.measurable s).fst (hZ.integrable_norm_fst s) _
    have hi₂ : Integrable (fun w => K ((Y s p.2).1 - (Y s w).1)) ν₀ :=
      integrable_force hK (hY.measurable s).fst (hY.integrable_norm_fst s) _
    rw [← h₁] at hi₁
    rw [← h₂] at hi₂
    have hc₁ : Measurable fun w => K ((Z s p.1).1 - (Z s w).1) :=
      hK.continuous.measurable.comp (measurable_const.sub (hZ.measurable s).fst)
    have hc₂ : Measurable fun w => K ((Y s p.2).1 - (Y s w).1) :=
      hK.continuous.measurable.comp (measurable_const.sub (hY.measurable s).fst)
    have hj₁ := (integrable_map_measure hc₁.aestronglyMeasurable
      measurable_fst.aemeasurable).1 hi₁
    have hj₂ := (integrable_map_measure hc₂.aestronglyMeasurable
      measurable_snd.aemeasurable).1 hi₂
    have e₁ : ∫ w, K ((Z s p.1).1 - (Z s w).1) ∂μ₀
        = ∫ q, K ((Z s p.1).1 - (Z s q.1).1) ∂π := by
      rw [← h₁, Measure.fst,
        integral_map measurable_fst.aemeasurable hc₁.aestronglyMeasurable]
    have e₂ : ∫ w, K ((Y s p.2).1 - (Y s w).1) ∂ν₀
        = ∫ q, K ((Y s p.2).1 - (Y s q.2).1) ∂π := by
      rw [← h₂, Measure.snd,
        integral_map measurable_snd.aemeasurable hc₂.aestronglyMeasurable]
    rw [Prod.snd_sub]
    dsimp only
    rw [e₁, e₂, ← integral_sub (by exact hj₁) (by exact hj₂)]
    have hle : ∀ q, ‖K ((Z s p.1).1 - (Z s q.1).1) - K ((Y s p.2).1 - (Y s q.2).1)‖
        ≤ L * Δ s p + L * Δ s q := by
      intro q
      refine (hK.norm_sub_le _ _).trans ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ L.2
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (add_le_add (norm_fst_le (Z s p.1 - Y s p.2))
        (norm_fst_le (Z s q.1 - Y s q.2)))
    refine (norm_integral_le_of_norm_le ((integrable_const _).add (hΔi.const_mul _))
      (ae_of_all _ hle)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hΔi.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) le_rfl

/-- The estimate for couplings, forward in time. -/
theorem integral_dist_flow_le_of_nonneg (hK : LipschitzWith L K)
    (hZ : IsCharacteristicFlow K μ₀ Z) (hY : IsCharacteristicFlow K ν₀ Y)
    (π : Measure ((E × E) × (E × E))) (h₁ : π.fst = μ₀) (h₂ : π.snd = ν₀)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p => ‖Z t p.1 - Y t p.2‖) π ∧
      ∫ p, ‖Z t p.1 - Y t p.2‖ ∂π
        ≤ (∫ p, ‖p.1 - p.2‖ ∂π) * Real.exp (dobrushinRate L * t) := by
  have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, h₁, measure_univ]⟩
  have hZt := hZ.isTame hK
  have hYt := hY.isTame hK
  set Δ : ℝ → (E × E) × (E × E) → ℝ := fun s p => ‖Z s p.1 - Y s p.2‖ with hΔ
  have hΔc : ∀ p, Continuous fun s => Δ s p := fun p =>
    ((hZt.continuous_time p.1).sub (hYt.continuous_time p.2)).norm
  have hΔm : ∀ s, Continuous (Δ s) := fun s =>
    (((hZt.continuous_apply s).comp continuous_fst).sub
      ((hYt.continuous_apply s).comp continuous_snd)).norm
  have hbound : ∀ T, ∃ g : (E × E) × (E × E) → ℝ, Integrable g π ∧ ∀ s, |s| ≤ T → ∀ p,
      Δ s p ≤ g p := exists_integrable_bound_dist_flow hK hZ hY π h₁ h₂
  have hΔi : ∀ s, Integrable (Δ s) π := by
    intro s
    obtain ⟨g, hg, h⟩ := hbound |s|
    refine hg.mono' (hΔm s).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact h s le_rfl p
  set D : ℝ → ℝ := fun s => ∫ p, Δ s p ∂π with hD
  have hDc : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨g, hg, h⟩ := hbound (|s| + 1)
    refine continuousAt_of_dominated (bound := g)
      (Eventually.of_forall fun r => (hΔm r).aestronglyMeasurable) ?_ hg
      (ae_of_all _ fun p => (hΔc p).continuousAt)
    have : Ioo (-(|s| + 1)) (|s| + 1) ∈ 𝓝 s :=
      Ioo_mem_nhds (abs_lt.1 (lt_add_one _)).1 (abs_lt.1 (lt_add_one _)).2
    filter_upwards [this] with r hr
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact h r (abs_lt.2 hr).le p
  -- the difference of the forces
  set a : ℝ := max 1 L with ha
  have ha0 : 0 ≤ a := le_trans zero_le_one (le_max_left _ _)
  have hfield : ∀ s p, ‖vlasovField K (μ₀.map (Z s)) (Z s p.1)
      - vlasovField K (ν₀.map (Y s)) (Y s p.2)‖ ≤ a * Δ s p + L * D s := fun s p =>
    norm_field_sub_le hK hZ hY π h₁ h₂ (hΔi s) p
  have hfc : ∀ p : (E × E) × (E × E), Continuous fun s => vlasovField K (μ₀.map (Z s)) (Z s p.1)
      - vlasovField K (ν₀.map (Y s)) (Y s p.2) := fun p =>
    (hZ.continuous_field hK p.1).sub (hY.continuous_field hK p.2)
  have hpoint : ∀ r, 0 ≤ r → ∀ p, Δ r p ≤ Δ 0 p + ∫ s in (0 : ℝ)..r, (a * Δ s p + L * D s) := by
    intro r hr p
    have hftc : ∫ s in (0 : ℝ)..r, (vlasovField K (μ₀.map (Z s)) (Z s p.1)
        - vlasovField K (ν₀.map (Y s)) (Y s p.2))
          = (Z r p.1 - Y r p.2) - (Z 0 p.1 - Y 0 p.2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => Z s p.1 - Y s p.2)
        (fun s _ => (hZ.hasDerivAt p.1 s).sub (hY.hasDerivAt p.2 s))
        ((hfc p).intervalIntegrable _ _)
    have h1 : ‖∫ s in (0 : ℝ)..r, (vlasovField K (μ₀.map (Z s)) (Z s p.1)
        - vlasovField K (ν₀.map (Y s)) (Y s p.2))‖
          ≤ ∫ s in (0 : ℝ)..r, (a * Δ s p + L * D s) :=
      intervalIntegral.norm_integral_le_of_norm_le hr (ae_of_all _ fun s _ => hfield s p)
        (((continuous_const.mul (hΔc p)).add (continuous_const.mul hDc)).intervalIntegrable _ _)
    rw [hftc] at h1
    have h2 := norm_le_norm_add_norm_sub' (Z r p.1 - Y r p.2) (Z 0 p.1 - Y 0 p.2)
    exact h2.trans (add_le_add le_rfl h1)
  have hgron : ∀ r, 0 ≤ r → D r ≤ D 0 + ∫ s in (0 : ℝ)..r, dobrushinRate L * D s := by
    intro r hr
    have hint : Integrable (Function.uncurry fun s p => a * Δ s p + L * D s)
        ((volume.restrict (uIoc 0 r)).prod π) := by
      obtain ⟨g, hg, h⟩ := hbound r
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := r)).exists_bound_of_continuousOn
        hDc.continuousOn
      have hm : Continuous fun q : ℝ × (E × E) × (E × E) => a * Δ q.1 q.2 + L * D q.1 := by
        have h1 : Continuous fun q : ℝ × (E × E) × (E × E) => Z q.1 q.2.1 :=
          hZt.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
        have h2 : Continuous fun q : ℝ × (E × E) × (E × E) => Y q.1 q.2.2 :=
          hYt.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
        exact (continuous_const.mul (h1.sub h2).norm).add
          (continuous_const.mul (hDc.comp continuous_fst))
      have : IsFiniteMeasure (volume.restrict (uIoc 0 r)) := by
        rw [uIoc_of_le hr]
        infer_instance
      refine Integrable.mono' (g := fun q => a * g q.2 + L * M)
        (((Integrable.comp_snd hg _).const_mul _).add (integrable_const _))
        hm.aestronglyMeasurable ?_
      have hmem : ∀ᵐ q ∂(volume.restrict (uIoc 0 r)).prod π, q.1 ∈ uIoc 0 r :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)
      filter_upwards [hmem] with q hq
      rw [uIoc_of_le hr] at hq
      have hD0 : 0 ≤ D q.1 := integral_nonneg fun _ => norm_nonneg _
      change ‖a * Δ q.1 q.2 + L * D q.1‖ ≤ a * g q.2 + L * M
      have hΔ0 : 0 ≤ Δ q.1 q.2 := norm_nonneg _
      refine le_of_eq_of_le (Real.norm_of_nonneg
        (add_nonneg (mul_nonneg ha0 hΔ0) (mul_nonneg L.2 hD0))) ?_
      refine add_le_add (mul_le_mul_of_nonneg_left (h q.1 ?_ q.2) ha0)
        (mul_le_mul_of_nonneg_left ?_ L.2)
      · rw [abs_of_pos hq.1]
        exact hq.2
      · exact (le_abs_self _).trans (hM q.1 ⟨hq.1.le, hq.2⟩)
    have hswap := MeasureTheory.intervalIntegral_integral_swap (a := (0 : ℝ)) (b := r)
      (μ := π) hint
    have hinner : ∀ s, ∫ p, (a * Δ s p + L * D s) ∂π = dobrushinRate L * D s := by
      intro s
      rw [integral_add ((hΔi s).const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul, dobrushinRate]
      change a * D s + L * D s = (L + a) * D s
      ring
    have houter : Integrable (fun p => ∫ s in (0 : ℝ)..r, (a * Δ s p + L * D s)) π := by
      have h := hint.integral_prod_right
      simp only [intervalIntegral.integral_of_le hr]
      rw [uIoc_of_le hr] at h
      exact h
    simp only [hinner] at hswap
    rw [hswap]
    refine (integral_mono (hΔi r) ((hΔi 0).add houter) fun p => hpoint r hr p).trans_eq ?_
    exact integral_add (hΔi 0) houter
  have hrate : 0 ≤ dobrushinRate L := add_nonneg L.2 ha0
  have h := le_mul_exp_of_le_add_integral hDc hrate hgron ht
  have h0 : D 0 = ∫ p, ‖p.1 - p.2‖ ∂π := by
    simp only [hD, hΔ, hZ.initial, hY.initial]
  rw [h0] at h
  exact ⟨hΔi t, h⟩

/-- **The estimate for couplings**: if `π` couples the initial distributions, the cost of the
coupling carried by the two flows grows at most exponentially. -/
theorem integral_dist_flow_le (hK : LipschitzWith L K)
    (hZ : IsCharacteristicFlow K μ₀ Z) (hY : IsCharacteristicFlow K ν₀ Y)
    (π : Measure ((E × E) × (E × E))) (h₁ : π.fst = μ₀) (h₂ : π.snd = ν₀)
    (t : ℝ) :
    Integrable (fun p => ‖Z t p.1 - Y t p.2‖) π ∧
      ∫ p, ‖Z t p.1 - Y t p.2‖ ∂π
        ≤ (∫ p, ‖p.1 - p.2‖ ∂π) * Real.exp (dobrushinRate L * |t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact integral_dist_flow_le_of_nonneg hK hZ hY π h₁ h₂ ht
  -- backwards in time by reversing the velocities
  have hR : Measurable (reverseVelocity : E × E → E × E) := measurable_reverseVelocity
  have hRR : Measurable (Prod.map reverseVelocity reverseVelocity :
      (E × E) × (E × E) → (E × E) × (E × E)) := hR.prodMap hR
  have hZr := hZ.reverse hK.continuous
  have hYr := hY.reverse hK.continuous
  have : IsProbabilityMeasure (μ₀.map reverseVelocity) :=
    ⟨by rw [Measure.map_apply hR MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (ν₀.map reverseVelocity) :=
    ⟨by rw [Measure.map_apply hR MeasurableSet.univ]; simp⟩
  set π' := π.map (Prod.map reverseVelocity reverseVelocity) with hπ'
  have h₁' : π'.fst = μ₀.map reverseVelocity := by
    rw [hπ', ← h₁, Measure.fst, Measure.fst, Measure.map_map measurable_fst hRR,
      Measure.map_map hR measurable_fst]
    rfl
  have h₂' : π'.snd = ν₀.map reverseVelocity := by
    rw [hπ', ← h₂, Measure.snd, Measure.snd, Measure.map_map measurable_snd hRR,
      Measure.map_map hR measurable_snd]
    rfl
  have hsub : ∀ a b : E × E, ‖reverseVelocity a - reverseVelocity b‖ = ‖a - b‖ := by
    intro a b
    have : reverseVelocity a - reverseVelocity b = reverseVelocity (a - b) := by
      simp only [reverseVelocity, Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub]
      congr 1
      abel
    rw [this, norm_reverseVelocity]
  have hcont : Continuous fun p : (E × E) × (E × E) => ‖p.1 - p.2‖ :=
    (continuous_fst.sub continuous_snd).norm
  have h := integral_dist_flow_le_of_nonneg hK hZr hYr π' h₁' h₂' (neg_nonneg.2 ht)
  have hm : Continuous fun p : (E × E) × (E × E) =>
      ‖reverseVelocity (Z t (reverseVelocity p.1))
        - reverseVelocity (Y t (reverseVelocity p.2))‖ := by
    have hr : Continuous (reverseVelocity : E × E → E × E) :=
      lipschitzWith_reverseVelocity.continuous
    exact ((hr.comp (((hZ.isTame hK).continuous_apply t).comp (hr.comp continuous_fst))).sub
      (hr.comp (((hY.isTame hK).continuous_apply t).comp (hr.comp continuous_snd)))).norm
  have hfun : (fun p : (E × E) × (E × E) => ‖reverseVelocity (Z t (reverseVelocity
      (reverseVelocity p.1))) - reverseVelocity (Y t (reverseVelocity (reverseVelocity p.2)))‖)
        = fun p => ‖Z t p.1 - Y t p.2‖ := by
    funext p
    rw [reverseVelocity_reverseVelocity, reverseVelocity_reverseVelocity, hsub]
  have h0 : ∫ p, ‖p.1 - p.2‖ ∂π' = ∫ p, ‖p.1 - p.2‖ ∂π := by
    rw [hπ', integral_map hRR.aemeasurable hcont.aestronglyMeasurable]
    simp only [Prod.map_fst, Prod.map_snd, hsub]
  simp only [neg_neg] at h
  rw [abs_of_nonpos ht, ← h0]
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    rw [hπ', integrable_map_measure hm.aestronglyMeasurable hRR.aemeasurable] at h1
    unfold Function.comp at h1
    simp only [Prod.map_fst, Prod.map_snd] at h1
    rwa [hfun] at h1
  · have h2 := h.2
    conv_lhs at h2 => rw [hπ', integral_map hRR.aemeasurable hm.aestronglyMeasurable]
    simp only [Prod.map_fst, Prod.map_snd] at h2
    rwa [hfun] at h2

/-- **Dobrushin's estimate** for two characteristic flows:
`W₁(μ_t, ν_t) ≤ e^{C |t|} W₁(μ_0, ν_0)` with `C = L + max 1 L`. -/
theorem transportDist_flow_le (hK : LipschitzWith L K)
    (hZ : IsCharacteristicFlow K μ₀ Z) (hY : IsCharacteristicFlow K ν₀ Y) (t : ℝ) :
    transportDist (μ₀.map (Z t)) (ν₀.map (Y t))
      ≤ ENNReal.ofReal (Real.exp (dobrushinRate L * |t|)) * transportDist μ₀ ν₀ := by
  set c := ENNReal.ofReal (Real.exp (dobrushinRate L * |t|)) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop)]
  refine le_transportDist fun π h₁ h₂ => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop), mul_comm]
  have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, h₁, measure_univ]⟩
  have hedist : ∀ a b : E × E, edist a b = ENNReal.ofReal ‖a - b‖ := fun a b => by
    rw [edist_dist, dist_eq_norm]
  rcases eq_or_ne (∫⁻ p, edist p.1 p.2 ∂π) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top hc0]
    exact le_top
  have hcont : Continuous fun p : (E × E) × (E × E) => ‖p.1 - p.2‖ :=
    (continuous_fst.sub continuous_snd).norm
  have hπ : Integrable (fun p => ‖p.1 - p.2‖) π := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => norm_nonneg _)]
    simpa only [hedist] using htop.lt_top
  have h := integral_dist_flow_le hK hZ hY π h₁ h₂ t
  have hZt := (hZ.isTame hK).continuous_apply t
  have hYt := (hY.isTame hK).continuous_apply t
  have hmap : ∀ (ρ : Measure ((E × E) × (E × E))) (f g : E × E → E × E), Measurable f →
      Measurable g → transportDist (ρ.fst.map f) (ρ.snd.map g)
        ≤ ∫⁻ p, edist (f p.1) (g p.2) ∂ρ := by
    intro ρ f g hf hg
    rw [Measure.fst, Measure.snd, Measure.map_map hf measurable_fst,
      Measure.map_map hg measurable_snd]
    exact transportDist_map_le ρ (hf.comp measurable_fst) (hg.comp measurable_snd)
  have h3 := hmap π (Z t) (Y t) hZt.measurable hYt.measurable
  rw [h₁, h₂] at h3
  refine h3.trans ?_
  simp only [hedist]
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun _ => norm_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hπ (ae_of_all _ fun _ => norm_nonneg _), hc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp _)]
  exact ENNReal.ofReal_le_ofReal h.2

/-- **Dobrushin's estimate**: two solutions of the Vlasov equation separate at most exponentially,
`W₁(μ_t, ν_t) ≤ e^{C |t|} W₁(μ_0, ν_0)`. -/
theorem transportDist_vlasov_le (hK : LipschitzWith L K) {μ ν : ℝ → Measure (E × E)}
    [IsProbabilityMeasure (μ 0)] [IsProbabilityMeasure (ν 0)] (hμ : IsVlasovSolution K μ)
    (hν : IsVlasovSolution K ν) (t : ℝ) :
    transportDist (μ t) (ν t)
      ≤ ENNReal.ofReal (Real.exp (dobrushinRate L * |t|)) * transportDist (μ 0) (ν 0) := by
  obtain ⟨Z, hZ, hZμ⟩ := hμ
  obtain ⟨Y, hY, hYν⟩ := hν
  rw [hZμ t, hYν t]
  exact transportDist_flow_le hK hZ hY t

end PhysicsMath.StatisticalMechanics.MeanField
