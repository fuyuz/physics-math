module

public import PhysicsMath.Mathematics.L2Laplacian

/-!
# Dilations of `L²`

For `r ≠ 0` the map `ψ ↦ rᵈ ψ(r² ·)`, `d` the dimension, is a linear isometry of `L²(E)`. It is
continuous in `r` at `r = 1`, and `-c Δ (D ψ) = r⁴ D (-c Δ ψ)`. Pure mathematics; no physical
assumption is used.

## Main definitions
- `dilation hr`: the isometry `ψ ↦ rᵈ ψ(r² ·)`

## Main results
- `tendsto_dilation`: strong continuity at `r = 1`
- `negLaplacian_dilation`: the behaviour of the Laplacian under dilations

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* IV, §XIII.13
-/

@[expose] public section

open MeasureTheory Filter SchwartzMap LineDeriv Laplacian Module
open scoped InnerProductSpace Topology ENNReal

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r : ℝ}

private theorem quasiMeasurePreserving_sq_smul (hr : r ≠ 0) :
    QuasiMeasurePreserving (fun x : E => r ^ 2 • x) volume volume := by
  refine ⟨(measurable_const_smul _).aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul _ (pow_ne_zero 2 hr)]
  exact Measure.smul_absolutelyContinuous

/-- `rᵈ ψ(r² ·)` is square integrable. -/
theorem memLp_comp_sq_smul (hr : r ≠ 0) (ψ : L²(E)) :
    MemLp (fun x => ((r ^ finrank ℝ E : ℝ) : ℂ) * ψ (r ^ 2 • x)) 2 := by
  have h : MemLp ψ 2 (Measure.map (fun x : E => r ^ 2 • x) volume) := by
    rw [Measure.map_addHaar_smul _ (pow_ne_zero 2 hr)]
    exact (Lp.memLp ψ).smul_measure ENNReal.ofReal_ne_top
  exact (h.comp_of_map (measurable_const_smul _).aemeasurable).const_mul _

private theorem norm_sq_eq_integral_norm_sq (F : L²(E)) {u : E → ℂ} (h : F =ᵐ[volume] u) :
    ‖F‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  have h1 := L2.inner_def (𝕜 := ℂ) F F
  rw [inner_self_eq_norm_sq_to_K] at h1
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h1
  rw [integral_ofReal] at h1
  refine (RCLike.ofReal_injective h1).trans (integral_congr_ae ?_)
  filter_upwards [h] with x hx
  rw [hx]

/-- **The dilation** `(D ψ)(x) = rᵈ ψ(r² x)`, a linear isometry of `L²`. -/
noncomputable def dilation (hr : r ≠ 0) : L²(E) →ₗᵢ[ℂ] L²(E) where
  toFun ψ := (memLp_comp_sq_smul hr ψ).toLp _
  map_add' ψ φ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(quasiMeasurePreserving_sq_smul hr).ae_eq_comp (Lp.coeFn_add ψ φ)] with x hx
    simp only [Function.comp_apply] at hx
    rw [hx]
    simp only [Pi.add_apply, mul_add]
  map_smul' a ψ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(quasiMeasurePreserving_sq_smul hr).ae_eq_comp (Lp.coeFn_smul a ψ)] with x hx
    simp only [Function.comp_apply] at hx
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  norm_map' ψ := by
    have h : ‖(memLp_comp_sq_smul hr ψ).toLp _‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [norm_sq_eq_integral_norm_sq _ (memLp_comp_sq_smul hr ψ).coeFn_toLp,
        norm_sq_eq_integral_norm_sq ψ (EventuallyEq.refl _ _)]
      simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg (volume : Measure E)
        (fun x => ‖ψ x‖ ^ 2) (r ^ 2) (hR := sq_nonneg _), smul_eq_mul, ← mul_assoc,
        show (r ^ finrank ℝ E) ^ 2 = (r ^ 2) ^ finrank ℝ E by rw [← pow_mul, ← pow_mul,
          mul_comm],
        mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 hr)), one_mul]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- `(D ψ)(x) = rᵈ ψ(r² x)` almost everywhere. -/
theorem dilation_ae (hr : r ≠ 0) (ψ : L²(E)) :
    dilation hr ψ =ᵐ[volume] fun x => ((r ^ finrank ℝ E : ℝ) : ℂ) * ψ (r ^ 2 • x) :=
  (memLp_comp_sq_smul hr ψ).coeFn_toLp

/-- The dilation of a Schwartz function, as a Schwartz function. -/
noncomputable def dilationSchwartz (hr : r ≠ 0) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  ((r ^ finrank ℝ E : ℝ) : ℂ) • compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (r ^ 2) (pow_ne_zero 2 hr))) f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dilationSchwartz_apply (hr : r ≠ 0) (f : 𝓢(E, ℂ)) (x : E) :
    dilationSchwartz hr f x = ((r ^ finrank ℝ E : ℝ) : ℂ) * f (r ^ 2 • x) := rfl

theorem dilation_toLp (hr : r ≠ 0) (f : 𝓢(E, ℂ)) :
    dilation hr (f.toLp 2 volume) = (dilationSchwartz hr f).toLp 2 volume := by
  refine Lp.ext ?_
  filter_upwards [dilation_ae hr (f.toLp 2 volume),
    (quasiMeasurePreserving_sq_smul hr).ae_eq_comp (f.coeFn_toLp two_ne_zero volume),
    (dilationSchwartz hr f).coeFn_toLp two_ne_zero volume] with x h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, dilationSchwartz_apply]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Δ (D f) = r⁴ D (Δ f)` for a Schwartz function. -/
theorem laplacian_dilationSchwartz (hr : r ≠ 0) (f : 𝓢(E, ℂ)) (x : E) :
    (Δ (dilationSchwartz hr f) : 𝓢(E, ℂ)) x
      = ((r ^ 4 : ℝ) : ℂ) * dilationSchwartz hr (Δ f) x := by
  have hd : ∀ (g : 𝓢(E, ℂ)) (v y : E),
      (∂_{v} (dilationSchwartz hr g) : 𝓢(E, ℂ)) y
        = ((r ^ 2 : ℝ) : ℂ) * dilationSchwartz hr (∂_{v} g) y := by
    intro g v y
    rw [lineDerivOp_apply_eq_fderiv, dilationSchwartz_apply, lineDerivOp_apply_eq_fderiv]
    have e : (dilationSchwartz hr g : E → ℂ)
        = ((r ^ finrank ℝ E : ℝ) : ℂ) • fun z => g (r ^ 2 • z) := rfl
    have hg : DifferentiableAt ℝ (fun z => g (r ^ 2 • z)) y :=
      (g.differentiableAt).comp y (differentiableAt_id.const_smul (r ^ 2))
    rw [e, fderiv_const_smul hg, fderiv_comp_smul, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have hd2 : ∀ v y : E, (∂_{v} (∂_{v} (dilationSchwartz hr f)) : 𝓢(E, ℂ)) y
      = ((r ^ 4 : ℝ) : ℂ) * dilationSchwartz hr (∂_{v} (∂_{v} f)) y := by
    intro v y
    have e : (∂_{v} (dilationSchwartz hr f) : 𝓢(E, ℂ))
        = ((r ^ 2 : ℝ) : ℂ) • dilationSchwartz hr (∂_{v} f) := by
      ext z
      rw [hd, _root_.smul_apply, smul_eq_mul]
    rw [e, lineDerivOp_smul, _root_.smul_apply, hd, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, ← pow_add]
  rw [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ E), sum_apply,
    dilationSchwartz_apply, SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ E), sum_apply,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd2, dilationSchwartz_apply]

/-- **The Laplacian under dilations**: `D` preserves the domain and `-c Δ (D ψ) = r⁴ D (-c Δ ψ)`,
for `c ≥ 0`. -/
theorem negLaplacian_dilation {c : ℝ} (hc : 0 ≤ c) (hr : r ≠ 0)
    (ψ : (negLaplacian (E := E) c).domain) :
    ∃ h : dilation hr (ψ : L²(E)) ∈ (negLaplacian (E := E) c).domain,
      negLaplacian c ⟨_, h⟩ = ((r ^ 4 : ℝ) : ℂ) • dilation hr (negLaplacian c ψ) := by
  obtain ⟨f, h1, h2⟩ := exists_schwartz_tendsto_negLaplacian hc ψ
  have hS : ∀ n, ∃ h : dilation hr ((f n).toLp 2 volume) ∈ (negLaplacian (E := E) c).domain,
      negLaplacian c ⟨_, h⟩
        = ((r ^ 4 : ℝ) : ℂ) • dilation hr (((-c : ℂ) • Δ (f n)).toLp 2 volume) := by
    intro n
    obtain ⟨hm, hv⟩ := negLaplacian_toLp (E := E) c (dilationSchwartz hr (f n))
    have e : (-c : ℂ) • Δ (dilationSchwartz hr (f n))
        = ((r ^ 4 : ℝ) : ℂ) • dilationSchwartz hr ((-c : ℂ) • Δ (f n)) := by
      ext x
      rw [_root_.smul_apply, laplacian_dilationSchwartz, _root_.smul_apply,
        dilationSchwartz_apply, dilationSchwartz_apply, _root_.smul_apply]
      simp only [smul_eq_mul]
      ring
    have h3 : (((r ^ 4 : ℝ) : ℂ) • dilationSchwartz hr ((-c : ℂ) • Δ (f n))).toLp 2 volume
        = ((r ^ 4 : ℝ) : ℂ) • dilation hr (((-c : ℂ) • Δ (f n)).toLp 2 volume) := by
      rw [dilation_toLp]
      exact map_smul (toLpCLM ℂ ℂ 2 (volume : Measure E)) _ _
    have h4 := hv.trans ((congrArg (fun g : 𝓢(E, ℂ) => g.toLp 2 volume) e).trans h3)
    have gen : ∀ (F : L²(E)), F = (dilationSchwartz hr (f n)).toLp 2 volume →
        ∃ h : F ∈ (negLaplacian (E := E) c).domain, negLaplacian c ⟨F, h⟩
          = ((r ^ 4 : ℝ) : ℂ) • dilation hr (((-c : ℂ) • Δ (f n)).toLp 2 volume) := by
      rintro F rfl
      exact ⟨hm, h4⟩
    exact gen _ (dilation_toLp hr (f n))
  choose hm hv using hS
  have hlim1 : Tendsto (fun n => dilation hr ((f n).toLp 2 volume)) atTop
      (𝓝 (dilation hr (ψ : L²(E)))) := ((dilation hr).continuous.tendsto _).comp h1
  have hlim2 : Tendsto (fun n => negLaplacian c ⟨_, hm n⟩) atTop
      (𝓝 (((r ^ 4 : ℝ) : ℂ) • dilation hr (negLaplacian c ψ))) := by
    refine ((((dilation hr).continuous.tendsto _).comp h2).const_smul _).congr fun n => ?_
    exact (hv n).symm
  have hgraph : (dilation hr (ψ : L²(E)), ((r ^ 4 : ℝ) : ℂ) • dilation hr (negLaplacian c ψ))
      ∈ (negLaplacian (E := E) c).graph :=
    (isSelfAdjoint_negLaplacian c).isClosed.mem_of_tendsto (hlim1.prodMk_nhds hlim2)
      (Eventually.of_forall fun n => (negLaplacian c).mem_graph ⟨_, hm n⟩)
  obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).mp hgraph
  have gen : ∀ (F : L²(E)), (x : L²(E)) = F →
      ∃ h : F ∈ (negLaplacian (E := E) c).domain, negLaplacian c ⟨F, h⟩ = negLaplacian c x := by
    rintro F rfl
    exact ⟨x.2, rfl⟩
  obtain ⟨h, e⟩ := gen _ hx1
  exact ⟨h, e.trans hx2⟩

private theorem tendsto_dilation_toLp {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 1))
    (hρ0 : ∀ n, ρ n ≠ 0) (f : 𝓢(E, ℂ)) :
    Tendsto (fun n => dilation (hρ0 n) (f.toLp 2 volume)) atTop (𝓝 (f.toLp 2 volume)) := by
  set d := finrank ℝ E with hd
  set k := d + 1 with hk
  set M : ℝ := 2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) f
    with hM
  have hdecay : ∀ y : E, ‖f y‖ ≤ M * ((1 + ‖y‖) ^ k)⁻¹ := by
    intro y
    have h := one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) (k := k) (n := 0) le_rfl
      le_rfl f y
    rw [norm_iteratedFDeriv_zero] at h
    rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    exact h
  have hM0 : 0 ≤ M := by
    have h := hdecay 0
    rw [norm_zero, add_zero, one_pow, inv_one, mul_one] at h
    exact (norm_nonneg _).trans h
  set B : ℝ := (2 ^ d * 4 ^ k + 1) * M with hB
  have hbound : ∀ (s : ℝ), 1 / 2 ≤ s → s ≤ 2 → ∀ x : E,
      ‖((s ^ d : ℝ) : ℂ) * f (s ^ 2 • x) - f x‖ ≤ B * ((1 + ‖x‖) ^ k)⁻¹ := by
    intro s hs1 hs2 x
    have hs0 : 0 ≤ s := by linarith
    have h1 : ‖f (s ^ 2 • x)‖ ≤ 4 ^ k * M * ((1 + ‖x‖) ^ k)⁻¹ := by
      refine (hdecay _).trans ?_
      have hs4 : 1 / 4 ≤ s ^ 2 := by nlinarith
      have h2 : (1 + ‖x‖) / 4 ≤ 1 + ‖s ^ 2 • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [mul_le_mul_of_nonneg_right hs4 (norm_nonneg x)]
      have h3 : ((1 + ‖s ^ 2 • x‖) ^ k)⁻¹ ≤ 4 ^ k * ((1 + ‖x‖) ^ k)⁻¹ := by
        have h4 := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2 k)
        refine h4.trans_eq ?_
        rw [div_pow, inv_div, div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left h3 hM0).trans_eq ?_
      ring
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hs0 _)]
    refine (add_le_add (mul_le_mul (pow_le_pow_left₀ hs0 hs2 d) h1 (norm_nonneg _)
      (by positivity)) (hdecay x)).trans_eq ?_
    rw [hB]
    ring
  have hint : Integrable fun x : E => (B * ((1 + ‖x‖) ^ k)⁻¹) ^ 2 := by
    have h := integrable_one_add_norm (E := E) (μ := volume) (r := (2 * k : ℕ))
      (by rw [← hd, hk]; exact_mod_cast (by omega : d < 2 * (d + 1)))
    refine (h.const_mul (B ^ 2)).congr (Eventually.of_forall fun x => ?_)
    change B ^ 2 * (1 + ‖x‖) ^ (-((2 * k : ℕ) : ℝ)) = (B * ((1 + ‖x‖) ^ k)⁻¹) ^ 2
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow B, inv_pow, ← pow_mul,
      mul_comm k 2]
  have h0 : Tendsto (fun n => ∫ x, ‖((ρ n ^ d : ℝ) : ℂ) * f (ρ n ^ 2 • x) - f x‖ ^ 2) atTop
      (𝓝 (∫ _ : E, (0 : ℝ))) := by
    have hev : ∀ᶠ n in atTop, 1 / 2 ≤ ρ n ∧ ρ n ≤ 2 := by
      filter_upwards [hρ.eventually (Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)
        one_lt_two)] with n hn
      exact ⟨hn.1.le, hn.2.le⟩
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (B * ((1 + ‖x‖) ^ k)⁻¹) ^ 2) (Eventually.of_forall fun n => ?_) ?_ hint
      (Eventually.of_forall fun x => ?_)
    · exact (((continuous_const.mul (f.continuous.comp (continuous_const_smul _))).sub
        f.continuous).norm.pow 2).aestronglyMeasurable
    · filter_upwards [hev] with n hn
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound _ hn.1 hn.2 x) 2
    · have h1 : Tendsto (fun n => ((ρ n ^ d : ℝ) : ℂ)) atTop (𝓝 1) := by
        have := (Complex.continuous_ofReal.tendsto _).comp (hρ.pow d)
        rwa [one_pow, Complex.ofReal_one] at this
      have h2 : Tendsto (fun n => f (ρ n ^ 2 • x)) atTop (𝓝 (f x)) := by
        have := (hρ.pow 2).smul_const x
        rw [one_pow, one_smul] at this
        exact (f.continuous.tendsto _).comp this
      have h3 := (((h1.mul h2).sub_const (f x)).norm.pow 2)
      rwa [one_mul, sub_self, norm_zero, zero_pow two_ne_zero] at h3
  rw [integral_zero] at h0
  have h1 : Tendsto (fun n => ‖dilation (hρ0 n) (f.toLp 2 volume) - f.toLp 2 volume‖ ^ 2) atTop
      (𝓝 0) := by
    refine h0.congr fun n => (norm_sq_eq_integral_norm_sq _ ?_).symm
    filter_upwards [Lp.coeFn_sub (dilation (hρ0 n) (f.toLp 2 volume)) (f.toLp 2 volume),
      dilation_ae (hρ0 n) (f.toLp 2 volume),
      (quasiMeasurePreserving_sq_smul (hρ0 n)).ae_eq_comp (f.coeFn_toLp two_ne_zero volume),
      f.coeFn_toLp two_ne_zero volume] with x h1 h2 h3 h4
    simp only [Function.comp_apply] at h3
    rw [h1, Pi.sub_apply, h2, h3, h4]
  have h2 := h1.sqrt
  rw [Real.sqrt_zero] at h2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (h2.congr fun n => ?_)
  exact Real.sqrt_sq (norm_nonneg _)

/-- **Strong continuity**: `D_{ρ} ψ → ψ` as `ρ → 1`. -/
theorem tendsto_dilation {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 1)) (hρ0 : ∀ n, ρ n ≠ 0)
    (ψ : L²(E)) : Tendsto (fun n => dilation (hρ0 n) ψ) atTop (𝓝 ψ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp
    ((SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := E) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top) ψ) (ε / 3) (by positivity)
  change dist ψ (f.toLp 2 volume) < ε / 3 at hf
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_dilation_toLp hρ hρ0 f) (ε / 3)
    (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : dist (dilation (hρ0 n) ψ) (dilation (hρ0 n) (f.toLp 2 volume))
      = dist ψ (f.toLp 2 volume) := (dilation (hρ0 n)).isometry.dist_eq _ _
  have h2 := dist_triangle4 (dilation (hρ0 n) ψ) (dilation (hρ0 n) (f.toLp 2 volume))
    (f.toLp 2 volume) ψ
  rw [h1, dist_comm (f.toLp 2 volume) ψ] at h2
  have h3 := hN n hn
  linarith

end PhysicsMath.Mathematics
