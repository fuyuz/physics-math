module

public import PhysicsMath.ParticlePhysics.Partons.GluonMoments

/-!
# Quarks and gluons at large scales

All moments `∫ x^m` with `m ≥ 1` of the momentum distributions decrease, at least like `e^{-2τ}`:
the momentum moves to `x = 0`. Since the shares of quarks and gluons in the momentum are fixed
for large `τ`, the distributions tend weakly to

`S → 3 n_f/(16 + 3 n_f) · M δ₀`, `G → 16/(16 + 3 n_f) · M δ₀`,

where `M` is the total momentum.

## Physical assumptions
Those of `QuarksGluons.lean`.

## Main results
- `IsPairEvolution.moments_le`: the moments `m ≥ 1` of quarks plus gluons fall like `e^{-2τ}`
- `IsPairEvolution.tendsto_integral_quarks`, `IsPairEvolution.tendsto_integral_gluons`: **the
  weak limits**

## References
- D. J. Gross, F. Wilczek, *Asymptotically free gauge theories. II*, Phys. Rev. D 9, 980 (1974)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped Topology

variable {nf : ℕ} {S G : ℝ → Measure ℝ} {τ : ℝ}

/-- `1 - z^k - (1-z)^k ≥ 2 z (1-z)` for `k ≥ 2`. -/
private theorem two_mul_le_one_sub_pow {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k) :
    2 * (z * (1 - z)) ≤ 1 - z ^ k - (1 - z) ^ k := by
  have h1 := pow_le_pow_of_le_one hz.1.le hz.2.le hk
  have h2 := pow_le_pow_of_le_one (sub_nonneg.2 hz.2.le) (sub_le_self 1 hz.1.le) hk
  have e : 1 - z ^ 2 - (1 - z) ^ 2 = 2 * (z * (1 - z)) := by ring
  linarith

private theorem integrableOn_unit {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Ioo (0 : ℝ) 1) :=
  (hf.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set Ioo_subset_Icc_self

/-- The loss of the moments of the quarks, net of the gluons they radiate, is at least `2`. -/
private theorem two_le_quark_loss {m : ℕ} (hm : 1 ≤ m) :
    (∫ z in Ioo (0 : ℝ) 1, splittingKernel z * (1 - z) ^ (m + 1)) + 2
      ≤ anomalousDimension (m + 2) := by
  have hγ : ∫ z in Ioo (0 : ℝ) 1, splittingKernel z * (1 - z ^ (m + 1))
      = anomalousDimension (m + 2) := by
    have h := splittingOperator_pow (m + 1) 1
    rw [one_pow, mul_one] at h
    rw [← neg_neg (anomalousDimension (m + 2)), ← h, splittingOperator, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo fun z _ => by
      simp only [mul_one, one_pow]
      ring
  have hk : ∀ k : ℕ, ∀ z ∈ Ioo (0 : ℝ) 1, splittingKernel z * (1 - z) ^ (k + 1)
      = colourFactor * (1 + z ^ 2) * (1 - z) ^ k := fun k z hz => by
    have := (sub_pos.2 hz.2).ne'
    unfold splittingKernel
    field_simp
    ring
  have hd : IntegrableOn (fun z => splittingKernel z * (1 - z) ^ (m + 1)) (Ioo (0 : ℝ) 1) :=
    (integrableOn_unit (f := fun z => colourFactor * (1 + z ^ 2) * (1 - z) ^ m)
      (by fun_prop)).congr_fun (fun z hz => (hk m z hz).symm) measurableSet_Ioo
  have hn : IntegrableOn (fun z => splittingKernel z * (1 - z ^ (m + 1))) (Ioo (0 : ℝ) 1) := by
    refine (integrableOn_unit (f := fun z => colourFactor * (1 + z ^ 2)
      * ∑ j ∈ Finset.range (m + 1), z ^ j) (by fun_prop)).congr_fun (fun z hz => ?_)
      measurableSet_Ioo
    simp only [← one_sub_pow_div_one_sub hz.2.ne]
    unfold splittingKernel
    ring
  have h2 : ∫ z in Ioo (0 : ℝ) 1, colourFactor * (2 * z + 2 * z ^ 3) = 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num [colourFactor]
  have hi : IntegrableOn (fun z : ℝ => colourFactor * (2 * z + 2 * z ^ 3)) (Ioo (0 : ℝ) 1) :=
    integrableOn_unit (by fun_prop)
  rw [← hγ, ← h2, ← integral_add hd hi]
  refine setIntegral_mono_on (hd.add hi) hn measurableSet_Ioo fun z hz => ?_
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have hK : 0 ≤ splittingKernel z := by
    unfold splittingKernel colourFactor
    positivity
  have e : colourFactor * (2 * z + 2 * z ^ 3) = splittingKernel z * (2 * (z * (1 - z))) := by
    unfold splittingKernel
    field_simp
  rw [e, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have := two_mul_le_one_sub_pow hz (k := m + 1) (by lia)
  linarith

/-- The same for the gluons. -/
private theorem two_le_gluon_loss (nf : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (nf : ℝ) * (∫ z in (0 : ℝ)..1, (z ^ 2 + (1 - z) ^ 2) * z ^ (m + 1)) + 2
      ≤ gluonLoss nf (m + 2) := by
  set d : ℝ → ℝ := fun z => 1 - z ^ (m + 1) - (1 - z) ^ (m + 1) with hd
  have hg := (integral_gluonPair_loss m).1
  have hq : IntegrableOn (fun z => (nf : ℝ) * quarkPairRate z) (Ioo (0 : ℝ) 1) :=
    integrableOn_unit (by
      unfold quarkPairRate
      fun_prop)
  have hp : IntegrableOn (fun z => quarkPairRate z * (z ^ (m + 1) + (1 - z) ^ (m + 1)))
      (Ioo (0 : ℝ) 1) := integrableOn_unit (by
    unfold quarkPairRate
    fun_prop)
  have h2 : ∫ z in Ioo (0 : ℝ) 1, (2 : ℝ) = 2 := by simp
  rw [← (integral_quarkPair_pow m).2, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
    ← integral_gluonLoss nf (Nat.le_add_left 2 m), show m + 2 - 1 = m + 1 by lia, ← h2,
    ← integral_add (hp.const_mul _) (integrableOn_unit continuous_const)]
  refine setIntegral_mono_on ((hp.const_mul _).add (integrableOn_unit continuous_const))
    (hg.add hq) measurableSet_Ioo fun z hz => ?_
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have h0 := hz.1
  have hk := two_mul_le_one_sub_pow hz (k := m + 1) (by lia)
  have hdz : 0 ≤ d z := (mul_nonneg zero_le_two (mul_nonneg h0.le h1.le)).trans hk
  have hqp : 0 ≤ (nf : ℝ) * quarkPairRate z * d z := by
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) hdz
    unfold quarkPairRate quarkIndex
    positivity
  have hgg : 2 ≤ gluonPairRate z * d z := by
    have hg0 : 0 ≤ gluonPairRate z := by
      unfold gluonPairRate gluonColour
      positivity
    have e : gluonPairRate z * (2 * (z * (1 - z)))
        = 6 * (z ^ 2 + (1 - z) ^ 2 + (z * (1 - z)) ^ 2) := by
      unfold gluonPairRate gluonColour
      field_simp
      ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hk hg0)
    rw [e]
    nlinarith [sq_nonneg (z - (1 - z)), sq_nonneg (z * (1 - z))]
  have e : gluonPairRate z * d z + nf * quarkPairRate z
      = nf * (quarkPairRate z * (z ^ (m + 1) + (1 - z) ^ (m + 1)))
        + (gluonPairRate z * d z + nf * quarkPairRate z * d z) := by
    simp only [hd]
    ring
  change _ ≤ gluonPairRate z * d z + nf * quarkPairRate z
  rw [e]
  linarith

/-- **The moments `m ≥ 1` of quarks plus gluons fall at least like `e^{-2τ}`.** -/
theorem IsPairEvolution.moments_le (h : IsPairEvolution nf S G) {m : ℕ} (hm : 1 ≤ m)
    (hτ : 0 ≤ τ) :
    (∫ x, x ^ m ∂S τ) + (∫ x, x ^ m ∂G τ)
      ≤ ((∫ x, x ^ m ∂S 0) + ∫ x, x ^ m ∂G 0) * exp (-2 * τ) := by
  set u := fun t => ((∫ x, x ^ m ∂S t) + ∫ x, x ^ m ∂G t) * exp (2 * t) with hu
  have hnn : ∀ (μ : ℝ → Measure ℝ), IsDensityFamily μ → ∀ t, 0 ≤ ∫ x, x ^ m ∂μ t :=
    fun μ hμ t => integral_nonneg_of_ae (by
      filter_upwards [hμ.supported t] with x hx
      exact pow_nonneg hx.1 _)
  have hd : ∀ t ∈ Ici (0 : ℝ), ∃ D ≤ 0, HasDerivWithinAt u D (Ici 0) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := h.hasDerivWithinAt_moments m ht
    have h3 := (h1.add h2).mul
      (((hasDerivAt_id t).const_mul (2 : ℝ)).exp.hasDerivWithinAt (s := Ici 0))
    refine ⟨_, ?_, h3⟩
    have a := mul_le_mul_of_nonneg_right (two_le_quark_loss hm) (hnn S h.quarks t)
    have b := mul_le_mul_of_nonneg_right (two_le_gluon_loss nf hm) (hnn G h.gluons t)
    simp only [id, mul_one, Pi.add_apply]
    nlinarith [exp_pos (2 * t), a, b]
  choose! D hD0 hD using hd
  have hanti : AntitoneOn u (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Ici 0)
      (fun t ht => (hD t ht).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · exact (hD t (interior_subset ht)).mono interior_subset
    · exact hD0 t (interior_subset ht)
  have h1 := hanti self_mem_Ici hτ hτ
  simp only [hu, mul_zero, exp_zero, mul_one] at h1
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact h1

/-- A momentum distribution whose mass tends to `c` and whose moments `m ≥ 1` tend to `0` tends
weakly to `c δ₀`. -/
private theorem tendsto_integral_of_soft {μ : ℝ → Measure ℝ} (hμ : IsDensityFamily μ) {c C : ℝ}
    (hc : 0 ≤ c) (hC : ∀ t, 0 ≤ t → (μ t).real univ ≤ C)
    (h0 : Tendsto (fun t => (μ t).real univ) atTop (𝓝 c))
    (hm : ∀ m : ℕ, 1 ≤ m → Tendsto (fun t => ∫ x, x ^ m ∂μ t) atTop (𝓝 0)) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) :
    Tendsto (fun t => ∫ x, φ x ∂μ t) atTop (𝓝 (c * φ 0)) := by
  have := hμ.finite
  set ρ : Measure ℝ := ENNReal.ofReal c • Measure.dirac (0 : ℝ) with hρ
  have hfin : IsFiniteMeasure ρ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂ρ = c * f 0 := fun f => by
    rw [hρ, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, smul_eq_mul]
  rw [← hint]
  refine tendsto_integral_of_tendsto_moments (C := C) (Eventually.of_forall hμ.supported) ?_
    ((eventually_ge_atTop 0).mono hC) (fun m => ?_) hφ
  · rw [hρ]
    exact Measure.ae_smul_measure (by
      rw [ae_dirac_iff (p := fun x => x ∈ Icc (0 : ℝ) 1) measurableSet_Icc]
      exact left_mem_Icc.2 zero_le_one) _
  rw [hint]
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simpa using h0
  · rw [zero_pow h.ne', mul_zero]
    exact hm m h

/-- The momentum of the gluons and of the quarks tends to the shares of the total. -/
private theorem IsPairEvolution.tendsto_momenta (h : IsPairEvolution nf S G) :
    Tendsto (fun t => (S t).real univ) atTop
        (𝓝 (3 * nf / (16 + 3 * nf) * ((S 0).real univ + (G 0).real univ))) ∧
      Tendsto (fun t => (G t).real univ) atTop
        (𝓝 (16 / (16 + 3 * nf) * ((S 0).real univ + (G 0).real univ))) := by
  set M := (S 0).real univ + (G 0).real univ with hM
  have hn : (16 : ℝ) + 3 * nf ≠ 0 := by positivity
  have h1 : Tendsto (fun t : ℝ => exp (-(16 / 9 + nf / 3) * t)) atTop (𝓝 0) := by
    have : (0 : ℝ) < 16 / 9 + nf / 3 := by positivity
    exact tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos this) tendsto_id)
  have hG : Tendsto (fun t => (G t).real univ) atTop (𝓝 (16 / (16 + 3 * nf) * M)) := by
    have h2 := (h1.const_mul ((G 0).real univ - 16 * M / (16 + 3 * nf))).const_add
      (16 * M / (16 + 3 * nf))
    rw [mul_zero, add_zero, mul_div_right_comm] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [h.gluonMomentum_eq ht, ← hM, mul_div_right_comm]
  refine ⟨?_, hG⟩
  have e : 3 * nf / (16 + 3 * nf) * M = M - 16 / (16 + 3 * nf) * M := by
    field_simp
    ring
  rw [e]
  refine (hG.const_sub M).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (eq_sub_of_add_eq (h.momentum_eq ht)).symm

/-- The moments `m ≥ 1` of quarks and of gluons tend to `0`. -/
private theorem IsPairEvolution.tendsto_moments (h : IsPairEvolution nf S G) {m : ℕ}
    (hm : 1 ≤ m) :
    Tendsto (fun t => ∫ x, x ^ m ∂S t) atTop (𝓝 0) ∧
      Tendsto (fun t => ∫ x, x ^ m ∂G t) atTop (𝓝 0) := by
  have hnn : ∀ (μ : ℝ → Measure ℝ), IsDensityFamily μ → ∀ t, 0 ≤ ∫ x, x ^ m ∂μ t :=
    fun μ hμ t => integral_nonneg_of_ae (by
      filter_upwards [hμ.supported t] with x hx
      exact pow_nonneg hx.1 _)
  have h0 : Tendsto (fun t : ℝ => ((∫ x, x ^ m ∂S 0) + ∫ x, x ^ m ∂G 0) * exp (-2 * t))
      atTop (𝓝 0) := by
    have := (tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (neg_neg_of_pos (two_pos (α := ℝ))) tendsto_id)).const_mul
      ((∫ x, x ^ m ∂S 0) + ∫ x, x ^ m ∂G 0)
    rwa [mul_zero] at this
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall (hnn S h.quarks)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (le_add_of_nonneg_right (hnn G h.gluons t)).trans (h.moments_le hm ht)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall (hnn G h.gluons)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (le_add_of_nonneg_left (hnn S h.quarks t)).trans (h.moments_le hm ht)

/-- **The quarks tend weakly to `3 n_f/(16 + 3 n_f)` of the momentum at `x = 0`.** -/
theorem IsPairEvolution.tendsto_integral_quarks (h : IsPairEvolution nf S G) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) :
    Tendsto (fun τ => ∫ x, φ x ∂S τ) atTop
      (𝓝 (3 * nf / (16 + 3 * nf) * ((S 0).real univ + (G 0).real univ) * φ 0)) := by
  refine tendsto_integral_of_soft h.quarks (C := (S 0).real univ + (G 0).real univ)
    (mul_nonneg (by positivity) (add_nonneg measureReal_nonneg measureReal_nonneg))
    (fun t ht => ?_) h.tendsto_momenta.1 (fun m hm => (h.tendsto_moments hm).1) hφ
  exact (le_add_of_nonneg_right measureReal_nonneg).trans_eq (h.momentum_eq ht)

/-- **The gluons tend weakly to `16/(16 + 3 n_f)` of the momentum at `x = 0`.** -/
theorem IsPairEvolution.tendsto_integral_gluons (h : IsPairEvolution nf S G) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) :
    Tendsto (fun τ => ∫ x, φ x ∂G τ) atTop
      (𝓝 (16 / (16 + 3 * nf) * ((S 0).real univ + (G 0).real univ) * φ 0)) := by
  refine tendsto_integral_of_soft h.gluons (C := (S 0).real univ + (G 0).real univ)
    (mul_nonneg (by positivity) (add_nonneg measureReal_nonneg measureReal_nonneg))
    (fun t ht => ?_) h.tendsto_momenta.2 (fun m hm => (h.tendsto_moments hm).2) hφ
  exact (le_add_of_nonneg_left measureReal_nonneg).trans_eq (h.momentum_eq ht)

end PhysicsMath.ParticlePhysics.Partons
