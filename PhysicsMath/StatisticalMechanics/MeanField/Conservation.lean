module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.StatisticalMechanics.MeanField.ExistenceUniqueness

/-!
# Conserved quantities of the Vlasov equation

Mass is conserved because `μ_t` is the image of `μ₀`. If the force is odd (Newton's third law),
the total momentum `∫ v dμ_t` is conserved. If moreover the force has a potential, the energy
`½ ∫ |v|² dμ + ½ ∫∫ W(x - y) dμ dμ` is conserved, for initial distributions with a finite second
moment. Here `|v|² = g(v, v)` for a symmetric bilinear form `g` on `E`, the metric with which the
kinetic energy is measured (the dot product on `ℝ³`), and `K` is minus the gradient of `W` with
respect to it: `dW(x) = -g(K x, ·)`. All quantities are per total mass.

The invariance under time reversal is in `Basic.lean` (`IsVlasovSolution.reverse`), and the
conservation of `∫ G(f_t)`, in particular of the entropy, in `Density.lean`.

## Main results
- `IsVlasovSolution.mass_eq`, `IsVlasovSolution.momentum_eq`, `IsVlasovSolution.energy_eq`

## References
- F. Golse, *On the dynamics of large particle systems in the mean field limit*, arXiv:1301.5494
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology NNReal ENNReal

namespace PhysicsMath.StatisticalMechanics.MeanField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {K : E → E} {L : ℝ≥0} {μ : ℝ → Measure (E × E)}
  [IsProbabilityMeasure (μ 0)]

omit [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure (μ 0)] in
/-- **Conservation of mass.** -/
theorem IsVlasovSolution.mass_eq (h : IsVlasovSolution K μ) (t : ℝ) : μ t univ = μ 0 univ := by
  obtain ⟨Z, hZ, hZμ⟩ := h
  rw [hZμ t, Measure.map_apply (hZ.measurable t) MeasurableSet.univ, preimage_univ]

section Flow

variable {μ₀ : Measure (E × E)} [IsProbabilityMeasure μ₀] {Z : ℝ → E × E → E × E}

/-- Up to a time `T` the points of the characteristic flow and the mean force on them grow at most
linearly with the initial point. -/
private theorem exists_linear_growth (hZ : IsCharacteristicFlow K μ₀ Z) (hK : LipschitzWith L K)
    (T : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ r, |r| ≤ T → ∀ w, ‖(Z r w).1‖ ≤ A * (1 + ‖w‖)
      ∧ ‖(Z r w).2‖ ≤ A * (1 + ‖w‖)
      ∧ ‖∫ w', K ((Z r w).1 - (Z r w').1) ∂μ₀‖ ≤ A * (1 + ‖w‖) := by
  obtain ⟨C, hC, hb⟩ := (hZ.isTame hK).growth T
  have hgi : Integrable (fun w : E × E => C * (1 + ‖w‖)) μ₀ :=
    ((integrable_const _).add hZ.integrable_norm_initial).const_mul _
  set m : ℝ := ∫ w, C * (1 + ‖w‖) ∂μ₀ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun w => by positivity
  set A : ℝ := ‖K 0‖ + L * C + L * m + C with hA
  have hCA : C ≤ A := le_add_of_nonneg_left (by positivity)
  refine ⟨A, hC.trans hCA, fun r hr w => ?_⟩
  have h1 : ‖(Z r w).1‖ ≤ C * (1 + ‖w‖) := (norm_fst_le _).trans (hb r hr w)
  have h2 : ‖(Z r w).2‖ ≤ C * (1 + ‖w‖) := (norm_snd_le _).trans (hb r hr w)
  have hCw : C * (1 + ‖w‖) ≤ A * (1 + ‖w‖) := mul_le_mul_of_nonneg_right hCA (by positivity)
  refine ⟨h1.trans hCw, h2.trans hCw, ?_⟩
  have hle : ∀ w', ‖K ((Z r w).1 - (Z r w').1)‖
      ≤ (‖K 0‖ + L * (C * (1 + ‖w‖))) + L * (C * (1 + ‖w'‖)) := by
    intro w'
    refine (norm_force_le hK _).trans ?_
    rw [add_assoc, ← mul_add]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add h1 ((norm_fst_le _).trans (hb r hr w')))
  have h3 : ‖∫ w', K ((Z r w).1 - (Z r w').1) ∂μ₀‖
      ≤ ‖K 0‖ + L * (C * (1 + ‖w‖)) + L * m := by
    refine (norm_integral_le_of_norm_le ((integrable_const _).add (hgi.const_mul _))
      (ae_of_all _ hle)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hgi.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul]
  refine h3.trans ?_
  have h4 : (0 : ℝ) ≤ (‖K 0‖ + L * m) * ‖w‖ := by positivity
  have h5 : (0 : ℝ) ≤ C * (1 + ‖w‖) := by positivity
  rw [hA]
  linarith

omit [IsProbabilityMeasure μ₀] in
/-- The characteristic equations, componentwise. -/
private theorem hasDerivAt_components (hZ : IsCharacteristicFlow K μ₀ Z) (hK : Continuous K)
    (w : E × E) (r : ℝ) :
    HasDerivAt (fun s => (Z s w).1) (Z r w).2 r
      ∧ HasDerivAt (fun s => (Z s w).2) (∫ w', K ((Z r w).1 - (Z r w').1) ∂μ₀) r := by
  have h1 := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r (hZ.hasDerivAt w r)
  have h2 := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt r (hZ.hasDerivAt w r)
  rw [hZ.vlasovField_map hK] at h1 h2
  exact ⟨h1, h2⟩

/-- A function of linear growth is square integrable if the second moment is finite. -/
private theorem integrable_one_add_norm_sq (h2 : Integrable (fun z => ‖z‖ ^ 2) μ₀) :
    Integrable (fun w : E × E => (1 + ‖w‖) ^ 2) μ₀ := by
  refine (((integrable_const (2 : ℝ)).add (h2.const_mul 2))).mono'
    (by fun_prop) (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  nlinarith [sq_nonneg (1 - ‖w‖)]

end Flow

/-- **Conservation of momentum**: if the force between two particles is odd, the mean velocity
`∫ v dμ_t` is constant. -/
theorem IsVlasovSolution.momentum_eq (hK : LipschitzWith L K) (hodd : ∀ x, K (-x) = -K x)
    (h : IsVlasovSolution K μ) (t : ℝ) : ∫ z, z.2 ∂μ t = ∫ z, z.2 ∂μ 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨Z, hZ, hZμ⟩ := h
  have hint : ∀ s, ∫ z, z.2 ∂μ s = ∫ w, (Z s w).2 ∂μ 0 := by
    intro s
    rw [hZμ s, integral_map (hZ.measurable s).aemeasurable continuous_snd.aestronglyMeasurable]
  have h0 : ∫ z, z.2 ∂μ 0 = ∫ w, (Z 0 w).2 ∂μ 0 := by simp only [hZ.initial]
  rw [hint, h0]
  have hZt := hZ.isTame hK
  set F : ℝ → E × E → E := fun s w => ∫ w', K ((Z s w).1 - (Z s w').1) ∂μ 0 with hF
  have hn : Integrable (fun w : E × E => ‖w‖) (μ 0) := hZ.integrable_norm_initial
  have hderiv : ∀ s, HasDerivAt (fun s => ∫ w, (Z s w).2 ∂μ 0) (∫ w, F s w ∂μ 0) s := by
    intro s
    obtain ⟨A, -, hA⟩ := exists_linear_growth hZ hK (|s| + 1)
    have hgi : Integrable (fun w : E × E => A * (1 + ‖w‖)) (μ 0) :=
      ((integrable_const _).add hn).const_mul _
    have hFc : ∀ s, Continuous (F s) := fun s =>
      (hZ.continuous_force hK).comp
        (continuous_const.prodMk (hZt.continuous_apply s).fst)
    have hm : ∀ r, AEStronglyMeasurable (fun w => (Z r w).2) (μ 0) := fun r =>
      (hZt.continuous_apply r).snd.aestronglyMeasurable
    have hball : ∀ r ∈ Metric.ball s 1, |r| ≤ |s| + 1 := by
      intro r hr
      rw [Metric.mem_ball, Real.dist_eq] at hr
      linarith [abs_sub_abs_le_abs_sub r s]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun r w => (Z r w).2)
      (F' := F) (bound := fun w => A * (1 + ‖w‖))
      (Metric.ball_mem_nhds s one_pos) (Eventually.of_forall hm)
      (hgi.mono' (hm s) (ae_of_all _ fun w => (hA s (by linarith) w).2.1))
      (hFc s).aestronglyMeasurable
      (ae_of_all _ fun w r hr => (hA r (hball r hr) w).2.2) hgi
      (ae_of_all _ fun w r _ => (hasDerivAt_components hZ hK.continuous w r).2)).2
  -- the mean force vanishes by Newton's third law
  have hzero : ∀ s, ∫ w, F s w ∂μ 0 = 0 := by
    intro s
    obtain ⟨C, hC, hb⟩ := hZt.growth |s|
    have hX : Continuous fun p : (E × E) × (E × E) => (Z s p.1).1 - (Z s p.2).1 :=
      ((hZt.continuous_apply s).comp continuous_fst).fst.sub
        ((hZt.continuous_apply s).comp continuous_snd).fst
    have hi : Integrable (fun p : (E × E) × (E × E) => K ((Z s p.1).1 - (Z s p.2).1))
        ((μ 0).prod (μ 0)) := by
      have hg : Integrable (fun w : E × E => C * (1 + ‖w‖)) (μ 0) :=
        ((integrable_const _).add hn).const_mul _
      refine Integrable.mono' (g := fun p => ‖K 0‖ + L * (C * (1 + ‖p.1‖) + C * (1 + ‖p.2‖)))
        ((integrable_const _).add (((hg.comp_fst _).add (hg.comp_snd _)).const_mul _))
        (hK.continuous.comp hX).aestronglyMeasurable (ae_of_all _ fun p => ?_)
      refine (norm_force_le hK _).trans ?_
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add ((norm_fst_le _).trans (hb s le_rfl _))
        ((norm_fst_le _).trans (hb s le_rfl _)))
    have h1 : ∫ w, F s w ∂μ 0
        = ∫ p, K ((Z s p.1).1 - (Z s p.2).1) ∂(μ 0).prod (μ 0) := (integral_prod _ hi).symm
    have h2 := integral_prod_swap (μ := μ 0) (ν := μ 0)
      fun p => K ((Z s p.1).1 - (Z s p.2).1)
    have h3 : (fun p : (E × E) × (E × E) => K ((Z s p.swap.1).1 - (Z s p.swap.2).1))
        = fun p => -K ((Z s p.1).1 - (Z s p.2).1) := by
      funext p
      rw [← hodd, neg_sub]
      rfl
    rw [h3, integral_neg, ← h1] at h2
    have h4 : (2 : ℝ) • ∫ w, F s w ∂μ 0 = 0 := by
      rw [two_smul]
      nth_rw 1 [← h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  have hd : ∀ s, HasDerivAt (fun s => ∫ w, (Z s w).2 ∂μ 0) 0 s := fun s => hzero s ▸ hderiv s
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- The **energy** per total mass, `½ ∫ g(v, v) dμ + ½ ∫∫ W(x - y) dμ dμ`. -/
noncomputable def energy (g : E →L[ℝ] E →L[ℝ] ℝ) (W : E → ℝ) (μ : Measure (E × E)) : ℝ :=
  2⁻¹ * (∫ z, g z.2 z.2 ∂μ) + 2⁻¹ * ∫ p, W (p.1.1 - p.2.1) ∂μ.prod μ

omit [IsProbabilityMeasure (μ 0)] in
/-- The kinetic energy changes by the power of the mean force. -/
private theorem hasDerivAt_kinetic {μ₀ : Measure (E × E)} [IsProbabilityMeasure μ₀]
    {Z : ℝ → E × E → E × E} (hZ : IsCharacteristicFlow K μ₀ Z) (hK : LipschitzWith L K)
    {g : E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ a b, g a b = g b a)
    (h2 : Integrable (fun z => ‖z‖ ^ 2) μ₀) (s : ℝ) :
    HasDerivAt (fun s => ∫ w, g (Z s w).2 (Z s w).2 ∂μ₀)
      (2 * ∫ w, g (Z s w).2 (∫ w', K ((Z s w).1 - (Z s w').1) ∂μ₀) ∂μ₀) s := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hZt := hZ.isTame hK
  have hZm : ∀ s, Measurable (Z s) := hZ.measurable
  have hgc : Continuous fun p : E × E => g p.1 p.2 :=
    (g.continuous.comp continuous_fst).clm_apply continuous_snd
  have hgb : ∀ a b : E, ‖g a b‖ ≤ ‖g‖ * ‖a‖ * ‖b‖ := fun a b => g.le_opNorm₂ a b
  set F : ℝ → E × E → E := fun s w => ∫ w', K ((Z s w).1 - (Z s w').1) ∂μ₀ with hF
  set P : ℝ → ℝ := fun s => ∫ w, g (Z s w).2 (F s w) ∂μ₀ with hP
  obtain ⟨A, hA0, hgr⟩ := exists_linear_growth hZ hK (|s| + 1)
  have hball : ∀ r ∈ Metric.ball s 1, |r| ≤ |s| + 1 := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    linarith [abs_sub_abs_le_abs_sub r s]
  have hs1 : |s| ≤ |s| + 1 := by linarith
  have hFc : ∀ r, Continuous (F r) := fun r =>
    (hZ.continuous_force hK).comp (continuous_const.prodMk (hZt.continuous_apply r).fst)
  have hZb : ∀ r, |r| ≤ |s| + 1 → ∀ w,
      ‖(Z r w).1‖ ≤ A * (1 + ‖w‖) ∧ ‖(Z r w).2‖ ≤ A * (1 + ‖w‖) := fun r hr w =>
    ⟨(hgr r hr w).1, (hgr r hr w).2.1⟩
  have hFb : ∀ r, |r| ≤ |s| + 1 → ∀ w, ‖F r w‖ ≤ A * (1 + ‖w‖) := fun r hr w => (hgr r hr w).2.2
  have hsq := integrable_one_add_norm_sq h2
  have hderivZ := hasDerivAt_components hZ hK.continuous
  set T : ℝ → ℝ := fun s => ∫ w, g (Z s w).2 (Z s w).2 ∂μ₀ with hT
  have hgZ : ∀ r, Continuous fun w => g (Z r w).2 (Z r w).2 := fun r =>
    hgc.comp ((hZt.continuous_apply r).snd.prodMk (hZt.continuous_apply r).snd)
  have hgF : ∀ r, Continuous fun w => g (Z r w).2 (F r w) := fun r =>
    hgc.comp ((hZt.continuous_apply r).snd.prodMk (hFc r))
  change HasDerivAt T (2 * P s) s
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r w => g (Z r w).2 (Z r w).2) (F' := fun r w => 2 * g (Z r w).2 (F r w))
    (bound := fun w => 2 * (‖g‖ * (A * A)) * (1 + ‖w‖) ^ 2) (x₀ := s) (μ := μ₀)
    (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun r => (hgZ r).aestronglyMeasurable) ?_
    ((hgF s).aestronglyMeasurable.const_mul 2) (ae_of_all _ fun w r hr => ?_)
    (hsq.const_mul _) (ae_of_all _ fun w r _ => ?_)).2
  · rwa [integral_const_mul] at h1
  · refine (hsq.const_mul (‖g‖ * (A * A))).mono' (hgZ s).aestronglyMeasurable
      (ae_of_all _ fun w => (hgb _ _).trans ?_)
    have h1 := (hZb s hs1 w).2
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg g)) h1 (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  · rw [norm_mul, Real.norm_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hgb _ _).trans ?_) zero_le_two
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hZb r (hball r hr) w).2 (norm_nonneg g))
      (hFb r (hball r hr) w) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · have hv := (hderivZ w r).2
    have h1 := (g.hasFDerivAt.comp_hasDerivAt r hv).clm_apply hv
    refine h1.congr_deriv ?_
    rw [Function.comp_apply, hg (F r w), two_mul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A potential of a Lipschitz force grows at most quadratically. -/
private theorem exists_norm_potential_le (hK : LipschitzWith L K) {g : E →L[ℝ] E →L[ℝ] ℝ}
    {W : E → ℝ} (hW : ∀ x, HasFDerivAt W (-(g (K x))) x) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖W x‖ ≤ C * (1 + ‖x‖ ^ 2) := by
  set c : ℝ := ‖g‖ * (‖K 0‖ + L) with hc
  refine ⟨‖W 0‖ + 2 * c, by positivity, fun x => ?_⟩
  have hmv := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := W) (f' := fun y => -(g (K y))) (C := ‖g‖ * (‖K 0‖ + L * ‖x‖))
    (fun y _ => (hW y).hasFDerivWithinAt) (fun y hy => ?_) (x := 0) (y := x) (by simp) (by simp)
  · rw [sub_zero] at hmv
    have h1 : (‖K 0‖ + L * ‖x‖) * ‖x‖ ≤ (‖K 0‖ + L) * (2 * (1 + ‖x‖ ^ 2)) := by
      have h2 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
      have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (K 0))
      have h4 : (0 : ℝ) ≤ ‖K 0‖ * (1 + ‖x‖ ^ 2) + L * (2 + ‖x‖ ^ 2) := by positivity
      linarith
    have h5 := mul_le_mul_of_nonneg_left h1 (norm_nonneg g)
    have h6 : (0 : ℝ) ≤ ‖W 0‖ * ‖x‖ ^ 2 := by positivity
    have h7 := norm_le_norm_add_norm_sub' (W x) (W 0)
    rw [hc]
    linarith
  · rw [norm_neg]
    refine (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg g))
    rw [mem_closedBall_zero_iff] at hy
    exact (norm_force_le hK y).trans (by gcongr)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The power of the force between two particles is bounded by the squares of the bounds `a`, `b`
on the two particles. -/
private theorem norm_power_le (hK : LipschitzWith L K) (g : E →L[ℝ] E →L[ℝ] ℝ) {x v : E}
    {A a b : ℝ} (hA : 0 ≤ A) (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : ‖x‖ ≤ A * (a + b))
    (hv : ‖v‖ ≤ A * (a + b)) :
    ‖g (K x) v‖ ≤ ‖g‖ * (2 * (‖K 0‖ + L * A + A) ^ 2) * (a ^ 2 + b ^ 2) := by
  set B : ℝ := ‖K 0‖ + L * A + A with hB
  have hab : 0 ≤ a + b := by linarith
  have h1 : ‖K x‖ ≤ B * (a + b) := by
    refine (norm_force_le hK _).trans ?_
    have h2 := mul_le_mul_of_nonneg_left hx L.coe_nonneg
    have h3 : (0 : ℝ) ≤ ‖K 0‖ * (a + b - 1) := mul_nonneg (norm_nonneg _) (by linarith)
    have h4 := mul_nonneg hA hab
    rw [hB]
    linarith
  have h2 : ‖v‖ ≤ B * (a + b) :=
    hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hab)
  refine (g.le_opNorm₂ _ _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg g)) h2 (norm_nonneg _)
    (mul_nonneg (norm_nonneg g) ((norm_nonneg _).trans h1))).trans ?_
  have h5 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (norm_nonneg g) (sq_nonneg B))
  linear_combination h6

omit [IsProbabilityMeasure (μ 0)] in
/-- The potential energy of particles at positions `X` of linear growth is finite. -/
private theorem integrable_potential {μ₀ : Measure (E × E)} [IsProbabilityMeasure μ₀]
    (hK : LipschitzWith L K) {g : E →L[ℝ] E →L[ℝ] ℝ} {W : E → ℝ}
    (hW : ∀ x, HasFDerivAt W (-(g (K x))) x) (h2 : Integrable (fun z => ‖z‖ ^ 2) μ₀)
    {X : E × E → E} (hX : Continuous X) {A : ℝ} (hXb : ∀ w, ‖X w‖ ≤ A * (1 + ‖w‖)) :
    Integrable (fun p : (E × E) × (E × E) => W (X p.1 - X p.2)) (μ₀.prod μ₀) := by
  have hsq := integrable_one_add_norm_sq h2
  obtain ⟨C, hC, hWb⟩ := exists_norm_potential_le hK hW
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun x => (hW x).continuousAt
  refine ((integrable_const C).add (((hsq.comp_fst μ₀).add (hsq.comp_snd μ₀)).const_mul
    (C * (2 * A ^ 2)))).mono' (hWc.comp ((hX.comp continuous_fst).sub
      (hX.comp continuous_snd))).aestronglyMeasurable (ae_of_all _ fun p => (hWb _).trans ?_)
  have h1 : ‖X p.1 - X p.2‖ ≤ A * (1 + ‖p.1‖) + A * (1 + ‖p.2‖) :=
    (norm_sub_le _ _).trans (add_le_add (hXb _) (hXb _))
  have h3 : ‖X p.1 - X p.2‖ ^ 2 ≤ 2 * A ^ 2 * ((1 + ‖p.1‖) ^ 2 + (1 + ‖p.2‖) ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg ((1 + ‖p.1‖) - (1 + ‖p.2‖)))]
  have h4 := mul_le_mul_of_nonneg_left h3 hC
  simp only [Pi.add_apply]
  linear_combination h4

omit [IsProbabilityMeasure (μ 0)] in
/-- **The two particles of a pair contribute equally**: for an odd force the power of the forces on
the pairs is twice the power of the mean force. -/
private theorem integral_pair_power {μ₀ : Measure (E × E)} [IsProbabilityMeasure μ₀]
    (hK : LipschitzWith L K) (hodd : ∀ x, K (-x) = -K x) {g : E →L[ℝ] E →L[ℝ] ℝ}
    (hg : ∀ a b, g a b = g b a) (h2 : Integrable (fun z => ‖z‖ ^ 2) μ₀) {X V : E × E → E}
    (hX : Continuous X) (hV : Continuous V) {A : ℝ} (hA : 0 ≤ A)
    (hXb : ∀ w, ‖X w‖ ≤ A * (1 + ‖w‖)) (hVb : ∀ w, ‖V w‖ ≤ A * (1 + ‖w‖)) :
    ∫ p : (E × E) × (E × E), g (K (X p.1 - X p.2)) (V p.1 - V p.2) ∂μ₀.prod μ₀
      = 2 * ∫ w, g (V w) (∫ w', K (X w - X w') ∂μ₀) ∂μ₀ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hsq := integrable_one_add_norm_sq h2
  set Q : (E × E) × (E × E) → ℝ := fun p => g (K (X p.1 - X p.2)) (V p.1) with hQ
  have hQi : Integrable Q (μ₀.prod μ₀) := by
    have hgc : Continuous fun p : E × E => g p.1 p.2 :=
      (g.continuous.comp continuous_fst).clm_apply continuous_snd
    refine (((hsq.comp_fst μ₀).add (hsq.comp_snd μ₀)).const_mul
      (‖g‖ * (2 * (‖K 0‖ + L * A + A) ^ 2))).mono'
      (hgc.comp ((hK.continuous.comp ((hX.comp continuous_fst).sub (hX.comp continuous_snd))).prodMk
        (hV.comp continuous_fst))).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    refine norm_power_le hK g hA (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _)) ?_ ?_
    · rw [mul_add]
      exact (norm_sub_le _ _).trans (add_le_add (hXb _) (hXb _))
    · exact (hVb _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hA)
  have hswap : ∀ p, g (K (X p.1 - X p.2)) (V p.1 - V p.2) = Q p + Q p.swap := by
    intro p
    have hK' : K (X p.2 - X p.1) = -K (X p.1 - X p.2) := by rw [← hodd, neg_sub]
    simp only [hQ, Prod.fst_swap, Prod.snd_swap, hK', map_sub, map_neg, neg_apply]
    ring
  have hXi : Integrable (fun w => ‖X w‖) μ₀ := by
    refine (hsq.const_mul A).mono' hX.norm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_norm]
    refine (hXb w).trans (mul_le_mul_of_nonneg_left ?_ hA)
    exact le_self_pow₀ (le_add_of_nonneg_right (norm_nonneg _)) two_ne_zero
  have hQP : ∫ p, Q p ∂μ₀.prod μ₀ = ∫ w, g (V w) (∫ w', K (X w - X w') ∂μ₀) ∂μ₀ := by
    rw [integral_prod _ hQi]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have hi : Integrable (fun w' => K (X w - X w')) μ₀ :=
      integrable_force hK hX.measurable hXi _
    change ∫ w', g (K (X w - X w')) (V w) ∂μ₀ = g (V w) (∫ w', K (X w - X w') ∂μ₀)
    rw [hg (V w)]
    exact (g.flip (V w)).integral_comp_comm hi
  have hQs : Integrable (fun p => Q p.swap) (μ₀.prod μ₀) := hQi.swap
  rw [integral_congr_ae (ae_of_all _ hswap), integral_add hQi hQs, integral_prod_swap, hQP,
    two_mul]

omit [IsProbabilityMeasure (μ 0)] in
/-- The potential energy changes by minus the power of the mean force. -/
private theorem hasDerivAt_potential {μ₀ : Measure (E × E)} [IsProbabilityMeasure μ₀]
    {Z : ℝ → E × E → E × E} (hZ : IsCharacteristicFlow K μ₀ Z) (hK : LipschitzWith L K)
    (hodd : ∀ x, K (-x) = -K x) {g : E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ a b, g a b = g b a)
    {W : E → ℝ} (hW : ∀ x, HasFDerivAt W (-(g (K x))) x)
    (h2 : Integrable (fun z => ‖z‖ ^ 2) μ₀) (s : ℝ) :
    HasDerivAt (fun s => ∫ p, W ((Z s p.1).1 - (Z s p.2).1) ∂μ₀.prod μ₀)
      (-(2 * ∫ w, g (Z s w).2 (∫ w', K ((Z s w).1 - (Z s w').1) ∂μ₀) ∂μ₀)) s := by
  have hZt := hZ.isTame hK
  have hsq := integrable_one_add_norm_sq h2
  obtain ⟨A, hA0, hgr⟩ := exists_linear_growth hZ hK (|s| + 1)
  have hball : ∀ r ∈ Metric.ball s 1, |r| ≤ |s| + 1 := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    linarith [abs_sub_abs_le_abs_sub r s]
  have hs1 : |s| ≤ |s| + 1 := by linarith
  have hX : ∀ r, Continuous fun w => (Z r w).1 := fun r => (hZt.continuous_apply r).fst
  have hV : ∀ r, Continuous fun w => (Z r w).2 := fun r => (hZt.continuous_apply r).snd
  have hgc : Continuous fun p : E × E => g p.1 p.2 :=
    (g.continuous.comp continuous_fst).clm_apply continuous_snd
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun x => (hW x).continuousAt
  have hXY : ∀ r, Continuous fun p : (E × E) × (E × E) => (Z r p.1).1 - (Z r p.2).1 := fun r =>
    ((hX r).comp continuous_fst).sub ((hX r).comp continuous_snd)
  set D : ℝ → (E × E) × (E × E) → ℝ := fun r p =>
    -(g (K ((Z r p.1).1 - (Z r p.2).1)) ((Z r p.1).2 - (Z r p.2).2)) with hD
  have hDc : Continuous (D s) :=
    (hgc.comp ((hK.continuous.comp (hXY s)).prodMk
      (((hV s).comp continuous_fst).sub ((hV s).comp continuous_snd)))).neg
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r (p : (E × E) × (E × E)) => W ((Z r p.1).1 - (Z r p.2).1)) (F' := D)
    (bound := fun p => ‖g‖ * (2 * (‖K 0‖ + L * A + A) ^ 2)
      * ((1 + ‖p.1‖) ^ 2 + (1 + ‖p.2‖) ^ 2)) (x₀ := s) (μ := μ₀.prod μ₀)
    (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun r => (hWc.comp (hXY r)).aestronglyMeasurable)
    (integrable_potential hK hW h2 (hX s) fun w => (hgr s hs1 w).1)
    hDc.aestronglyMeasurable (ae_of_all _ fun p r hr => ?_)
    (((hsq.comp_fst _).add (hsq.comp_snd _)).const_mul _) (ae_of_all _ fun p r _ => ?_)).2
  · refine h1.congr_deriv ?_
    rw [hD, integral_neg, integral_pair_power hK hodd hg h2 (hX s) (hV s) hA0
      (fun w => (hgr s hs1 w).1) (fun w => (hgr s hs1 w).2.1)]
  · rw [hD]
    simp only [norm_neg]
    have hr' := hball r hr
    refine norm_power_le hK g hA0 (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _)) ?_ ?_
    · rw [mul_add]
      exact (norm_sub_le _ _).trans (add_le_add (hgr r hr' _).1 (hgr r hr' _).1)
    · rw [mul_add]
      exact (norm_sub_le _ _).trans (add_le_add (hgr r hr' _).2.1 (hgr r hr' _).2.1)
  · have hd := hasDerivAt_components hZ hK.continuous
    exact (hW _).comp_hasDerivAt r ((hd p.1 r).1.sub (hd p.2 r).1)

/-- **Conservation of energy**: for a force `K` with `dW = -g(K, ·)`, `K` odd, and an initial
distribution with finite second moment. -/
theorem IsVlasovSolution.energy_eq (hK : LipschitzWith L K) (hodd : ∀ x, K (-x) = -K x)
    {g : E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ a b, g a b = g b a) {W : E → ℝ}
    (hW : ∀ x, HasFDerivAt W (-(g (K x))) x) (h : IsVlasovSolution K μ)
    (h2 : Integrable (fun z => ‖z‖ ^ 2) (μ 0)) (t : ℝ) :
    energy g W (μ t) = energy g W (μ 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨Z, hZ, hZμ⟩ := h
  have hZt := hZ.isTame hK
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun x => (hW x).continuousAt
  have hgc : Continuous fun p : E × E => g p.1 p.2 :=
    (g.continuous.comp continuous_fst).clm_apply continuous_snd
  have hZm : ∀ s, Measurable (Z s) := hZ.measurable
  have hprob : ∀ s, IsProbabilityMeasure (μ s) := fun s => by
    rw [hZμ s]
    exact ⟨by rw [Measure.map_apply (hZm s) MeasurableSet.univ]; simp⟩
  -- the energy expressed by the flow
  set T : ℝ → ℝ := fun s => ∫ w, g (Z s w).2 (Z s w).2 ∂μ 0 with hT
  set U : ℝ → ℝ := fun s => ∫ p, W ((Z s p.1).1 - (Z s p.2).1) ∂(μ 0).prod (μ 0) with hU
  have heq : ∀ s, energy g W (μ s) = 2⁻¹ * T s + 2⁻¹ * U s := by
    intro s
    have h1 : ∫ z, g z.2 z.2 ∂μ s = T s := by
      rw [hZμ s]
      exact integral_map (hZm s).aemeasurable
        (hgc.comp (continuous_snd.prodMk continuous_snd)).aestronglyMeasurable
    have h3 : ∫ p, W (p.1.1 - p.2.1) ∂(μ s).prod (μ s) = U s := by
      have hmap : (μ s).prod (μ s) = ((μ 0).prod (μ 0)).map (Prod.map (Z s) (Z s)) := by
        rw [hZμ s, Measure.map_prod_map _ _ (hZm s) (hZm s)]
      rw [hmap]
      exact integral_map ((hZm s).prodMap (hZm s)).aemeasurable
        (hWc.comp (continuous_fst.fst.sub continuous_snd.fst)).aestronglyMeasurable
    rw [energy, h1, h3]
  have h00 : energy g W (μ 0) = 2⁻¹ * T 0 + 2⁻¹ * U 0 := heq 0
  rw [heq, h00]
  have hd : ∀ s, HasDerivAt (fun s => 2⁻¹ * T s + 2⁻¹ * U s) 0 s := fun s => by
    refine (((hasDerivAt_kinetic hZ hK hg h2 s).const_mul 2⁻¹).add
      ((hasDerivAt_potential hZ hK hodd hg hW h2 s).const_mul 2⁻¹)).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (f := fun s => 2⁻¹ * T s + 2⁻¹ * U s)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

end PhysicsMath.StatisticalMechanics.MeanField
