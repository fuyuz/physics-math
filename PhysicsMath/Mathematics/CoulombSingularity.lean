module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import PhysicsMath.Mathematics.L2Laplacian

/-!
# The singularity `1/‖x‖` is small compared with the Laplacian in three dimensions

A function `ψ ∈ L²(ℝ³)` in the domain of `-c Δ`, `c > 0`, is bounded, and
`‖ψ‖_∞ ≤ ε ‖-c Δ ψ‖ + b ‖ψ‖` for every `ε > 0` and a suitable `b`. The proof writes
`𝓕ψ = (1 + s‖k‖²)⁻¹ (1 + s‖k‖²) 𝓕ψ` and takes `s` small. Since `1/‖x‖` is square integrable near
`0`, it follows that `‖ψ/‖x‖‖ ≤ a ‖-c Δ ψ‖ + b ‖ψ‖` for every `a > 0`. Pure mathematics; no
physical assumption is used.

## Main results
- `coeFn_fourierUnitary_symm`: the inverse Fourier transform on `L²` of an integrable function is
  given by the integral
- `exists_ae_norm_le_negLaplacian`: the bound on `‖ψ‖_∞`
- `integrable_indicator_inv_norm_sq`: `1/‖x‖²` is integrable near `0`
- `exists_norm_inv_norm_mul_le`: **`1/‖x‖` has the relative bound `0`** with respect to `-c Δ`

## References
- T. Kato, *Fundamental properties of Hamiltonian operators of Schrödinger type*,
  Trans. Amer. Math. Soc. **70**, 195 (1951)
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §X.2
-/

@[expose] public section

open MeasureTheory Filter SchwartzMap FourierTransform Set Module
open scoped InnerProductSpace ComplexConjugate Topology ContDiff Real

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The inverse Fourier transform on `L²` of an integrable function is given by the integral. -/
theorem coeFn_fourierUnitary_symm (u : L²(E)) (hu : Integrable u) :
    (fourierUnitary.symm u : E → ℂ) =ᵐ[volume] 𝓕⁻ (u : E → ℂ) := by
  have he : Continuous fun p : E × E => (-innerₗ E) p.1 p.2 := by
    change Continuous fun p : E × E => -⟪p.1, p.2⟫_ℝ
    fun_prop
  have hinv : ∀ (f : E → ℂ) (w : E),
      VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ E) f w = 𝓕⁻ f w := by
    intro f w
    rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change Real.fourierChar (-(-⟪v, w⟫_ℝ)) • f v = _
    rw [neg_neg]
  have hflip : (-innerₗ E).flip = -innerₗ E := by
    refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    change -⟪w, v⟫_ℝ = -⟪v, w⟫_ℝ
    rw [real_inner_comm]
  have hcont : Continuous (𝓕⁻ (u : E → ℂ)) := by
    rw [← funext (hinv _)]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar he hu
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (fourierUnitary.symm u)).locallyIntegrable one_le_two) hcont.locallyIntegrable
    fun φ hφ hφs => ?_
  have hsupp : HasCompactSupport fun x => (φ x : ℂ) := hφs.comp_left Complex.ofReal_zero
  set h : 𝓢(E, ℂ) := hsupp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  have h1 : ∫ x, h x • fourierUnitary.symm u x = ∫ x, (𝓕⁻ h : 𝓢(E, ℂ)) x • u x := by
    have e := congrArg (fun T => T h) (Lp.fourierInv_toTemperedDistribution_eq u)
    simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at e
    exact e.symm
  have h2 : ∫ x, (𝓕⁻ h : 𝓢(E, ℂ)) x • u x = ∫ x, h x • 𝓕⁻ (u : E → ℂ) x := by
    have e := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := -innerₗ E) (f := (h : E → ℂ)) (g := (u : E → ℂ)) Real.continuous_fourierChar he
      h.integrable hu
    rw [hflip] at e
    simp only [hinv] at e
    rwa [SchwartzMap.fourierInv_coe]
  calc ∫ x, φ x • fourierUnitary.symm u x
      = ∫ x, h x • fourierUnitary.symm u x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact (Complex.coe_smul _ _).symm
    _ = ∫ x, h x • 𝓕⁻ (u : E → ℂ) x := h1.trans h2
    _ = ∫ x, φ x • 𝓕⁻ (u : E → ℂ) x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact Complex.coe_smul _ _

/-- An `L²` function whose Fourier transform is integrable is bounded by the `L¹` norm of the
Fourier transform. -/
theorem ae_norm_le_integral_norm_fourier (ψ : L²(E)) (h : Integrable (fourierUnitary ψ)) :
    ∀ᵐ x, ‖ψ x‖ ≤ ∫ k, ‖fourierUnitary ψ k‖ := by
  have e := coeFn_fourierUnitary_symm (fourierUnitary ψ) h
  rw [LinearIsometryEquiv.symm_apply_apply] at e
  filter_upwards [e] with x hx
  rw [hx, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (Eventually.of_forall fun k => Circle.norm_smul _ _)

/-- `(1 + ‖k‖²)⁻²` is integrable in dimension at most three. -/
private theorem integrable_inv_one_add_norm_sq_sq (hE : finrank ℝ E = 3) :
    Integrable fun k : E => ((1 + ‖k‖ ^ 2)⁻¹) ^ 2 := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) (r := 4)
    (by rw [hE]; norm_num)
  refine h.congr (Eventually.of_forall fun k => ?_)
  change (1 + ‖k‖ ^ 2) ^ (-(4 : ℝ) / 2) = ((1 + ‖k‖ ^ 2)⁻¹) ^ 2
  rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, inv_pow]

/-- **The bound on the supremum**: in three dimensions every `ψ` in the domain of `-c Δ` is bounded,
and `‖ψ‖_∞ ≤ ε ‖-c Δ ψ‖ + b ‖ψ‖` with an arbitrarily small `ε`. -/
theorem exists_ae_norm_le_negLaplacian (hE : finrank ℝ E = 3) {c : ℝ} (hc : 0 < c) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ b, 0 ≤ b ∧ ∀ ψ : (negLaplacian (E := E) c).domain,
      ∀ᵐ x, ‖(ψ : L²(E)) x‖ ≤ ε * ‖negLaplacian c ψ‖ + b * ‖(ψ : L²(E))‖ := by
  set I : ℝ := ∫ k : E, ((1 + ‖k‖ ^ 2)⁻¹) ^ 2 with hI
  set K : ℝ := √I
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  set d : ℝ := 4 * π ^ 2 * c with hd
  have hd0 : 0 < d := by positivity
  set r : ℝ := ε * d / (K + 1) with hr
  have hr0 : 0 < r := by positivity
  refine ⟨K / r ^ 3, by positivity, fun ψ => ?_⟩
  set s : ℝ := r ^ 4 with hs
  -- the weight `w = (1 + s ‖k‖²)⁻¹` and its norm
  set w : E → ℝ := fun k => (1 + s * ‖k‖ ^ 2)⁻¹ with hw
  have hwpos : ∀ k : E, 0 < 1 + s * ‖k‖ ^ 2 := fun k => by positivity
  have hwcont : Continuous w :=
    Continuous.inv₀ (by fun_prop) fun k => (hwpos k).ne'
  have hwsq : ∀ k : E, w k ^ 2 = ((1 + ‖r ^ 2 • k‖ ^ 2)⁻¹) ^ 2 := fun k => by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← pow_mul]
  have hwint : Integrable fun k => w k ^ 2 := by
    refine ((integrable_inv_one_add_norm_sq_sq hE).comp_smul
      (pow_ne_zero 2 hr0.ne')).congr (Eventually.of_forall fun k => (hwsq k).symm)
  have hwI : ∫ k, w k ^ 2 = (K / r ^ 3) ^ 2 := by
    have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun k : E => ((1 + ‖k‖ ^ 2)⁻¹) ^ 2) (r ^ 2) (hR := by positivity)
    rw [← funext hwsq, hE, ← hI, smul_eq_mul] at h
    have hK2 : K ^ 2 = I := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    rw [h, div_pow K, hK2, ← pow_mul, ← pow_mul, inv_mul_eq_div]
  have hwL : MemLp w 2 := (memLp_two_iff_integrable_sq hwcont.aestronglyMeasurable).mpr hwint
  -- the function `χ = (1 + s ‖k‖²) 𝓕ψ`
  set φ := fourierUnitary (ψ : L²(E)) with hφ
  set η := fourierUnitary (negLaplacian c ψ) with hη
  set χ : L²(E) := φ + ((s / d : ℝ) : ℂ) • η with hχ
  have hχn : ‖χ‖ ≤ ‖(ψ : L²(E))‖ + s / d * ‖negLaplacian c ψ‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have hφχ : ∀ᵐ k, ‖φ k‖ = w k * ‖χ k‖ := by
    filter_upwards [fourier_negLaplacian_ae c ψ, Lp.coeFn_add φ (((s / d : ℝ) : ℂ) • η),
      Lp.coeFn_smul (((s / d : ℝ) : ℂ)) η] with k h1 h2 h3
    have h4 : χ k = ((1 + s * ‖k‖ ^ 2 : ℝ) : ℂ) * φ k := by
      rw [hχ, h2, Pi.add_apply, h3, Pi.smul_apply, hη, h1, ← hφ, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul]
      have : s / d * laplacianSymbol c k = s * ‖k‖ ^ 2 := by
        rw [laplacianSymbol, hd]
        field_simp
        ring
      rw [this]
      push_cast
      ring
    rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwpos k).le, hw, ← mul_assoc,
      inv_mul_cancel₀ (hwpos k).ne', one_mul]
  have hχL : MemLp (fun k => ‖χ k‖) 2 := (Lp.memLp χ).norm
  have hint : Integrable φ := by
    have h1 : Integrable fun k => w k * ‖χ k‖ := hwL.integrable_mul hχL
    refine h1.mono' (Lp.aestronglyMeasurable φ) ?_
    filter_upwards [hφχ] with k hk
    exact hk.le
  have hL1 : ∫ k, ‖φ k‖ ≤ K / r ^ 3 * ‖χ‖ := by
    have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
      (f := w) (g := fun k => ‖χ k‖)
      (Eventually.of_forall fun k => (inv_pos.mpr (hwpos k)).le)
      (Eventually.of_forall fun k => norm_nonneg _)
      (by simpa using hwL) (by simpa using hχL)
    have h2 : ∫ k, ‖χ k‖ ^ 2 = ‖χ‖ ^ 2 := by
      have h := L2.inner_def (𝕜 := ℂ) χ χ
      rw [inner_self_eq_norm_sq_to_K] at h
      simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
      rw [integral_ofReal] at h
      exact (RCLike.ofReal_injective h).symm
    simp only [Real.rpow_two] at h1
    rw [h2, hwI, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at h1
    rwa [integral_congr_ae hφχ]
  have hfinal : K / r ^ 3 * ‖χ‖ ≤ ε * ‖negLaplacian c ψ‖ + K / r ^ 3 * ‖(ψ : L²(E))‖ := by
    refine (mul_le_mul_of_nonneg_left hχn (by positivity)).trans ?_
    have h1 : K / r ^ 3 * (s / d) ≤ ε := by
      have h2 : K / r ^ 3 * (s / d) = K * r / d := by
        rw [hs]
        field_simp
      rw [h2, div_le_iff₀ hd0, hr, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hε hd0]
    rw [mul_add, add_comm, ← mul_assoc]
    gcongr
  filter_upwards [ae_norm_le_integral_norm_fourier (ψ : L²(E)) hint] with x hx
  exact hx.trans (hL1.trans hfinal)

/-- In three dimensions `1/‖x‖²` is integrable near the origin. -/
theorem integrable_indicator_inv_norm_sq (hE : finrank ℝ E = 3) :
    Integrable ((Metric.ball (0 : E) 1).indicator fun x => (‖x‖ ^ 2)⁻¹) := by
  have : Nontrivial E := finrank_pos_iff.mp (hE ▸ three_pos)
  have h : Integrable fun x : E => (Iio (1 : ℝ)).indicator (fun r => (r ^ 2)⁻¹) ‖x‖ := by
    rw [integrable_fun_norm_addHaar (volume : Measure E), hE]
    have h1 : IntegrableOn ((Iio (1 : ℝ)).indicator fun _ => (1 : ℝ)) (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
      exact integrableOn_const measure_Ioo_lt_top.ne
    refine h1.congr_fun (fun y (hy : 0 < y) => ?_) measurableSet_Ioi
    by_cases hy1 : y ∈ Iio (1 : ℝ)
    · simp only [indicator_of_mem hy1, smul_eq_mul]
      exact (mul_inv_cancel₀ (pow_ne_zero 2 hy.ne')).symm
    · simp only [indicator_of_notMem hy1, smul_zero]
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : ‖x‖ < 1
  · rw [indicator_of_mem (show ‖x‖ ∈ Iio (1 : ℝ) from hx),
      indicator_of_mem (mem_ball_zero_iff.mpr hx)]
  · rw [indicator_of_notMem (show ‖x‖ ∉ Iio (1 : ℝ) from hx),
      indicator_of_notMem (mt mem_ball_zero_iff.mp hx)]

/-- **`1/‖x‖` has the relative bound `0` with respect to `-c Δ`** in three dimensions: for every
`a > 0` there is `b` with `‖ψ/‖x‖‖ ≤ a ‖-c Δ ψ‖ + b ‖ψ‖` on the domain. -/
theorem exists_norm_inv_norm_mul_le (hE : finrank ℝ E = 3) {c : ℝ} (hc : 0 < c) {a : ℝ}
    (ha : 0 < a) :
    ∃ b, ∀ ψ : (negLaplacian (E := E) c).domain,
      ∃ h : MemLp (fun x : E => ((‖x‖⁻¹ : ℝ) : ℂ) * (ψ : L²(E)) x) 2,
        ‖h.toLp _‖ ≤ a * ‖negLaplacian c ψ‖ + b * ‖(ψ : L²(E))‖ := by
  set J : ℝ := ∫ x : E, (Metric.ball (0 : E) 1).indicator (fun x => (‖x‖ ^ 2)⁻¹) x with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun x => indicator_nonneg (fun _ _ => by positivity) _
  set L : ℝ := √J
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hL1 : 0 < L + 1 := by positivity
  obtain ⟨b, hb0, hb⟩ := exists_ae_norm_le_negLaplacian (E := E) hE hc (div_pos ha hL1)
  refine ⟨b * L + 1, fun ψ => ?_⟩
  set M : ℝ := a / (L + 1) * ‖negLaplacian c ψ‖ + b * ‖(ψ : L²(E))‖ with hM
  have hM0 : 0 ≤ M := by positivity
  set F : E → ℂ := fun x => ((‖x‖⁻¹ : ℝ) : ℂ) * (ψ : L²(E)) x with hF
  have hFm : AEStronglyMeasurable F :=
    (Complex.measurable_ofReal.comp measurable_norm.inv).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  set D : E → ℝ := fun x =>
    M ^ 2 * (Metric.ball (0 : E) 1).indicator (fun x => (‖x‖ ^ 2)⁻¹) x + ‖(ψ : L²(E)) x‖ ^ 2
    with hD
  have hψ2 : Integrable fun x => ‖(ψ : L²(E)) x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hDint : Integrable D := ((integrable_indicator_inv_norm_sq hE).const_mul _).add hψ2
  have hle : ∀ᵐ x, ‖F x‖ ^ 2 ≤ D x := by
    filter_upwards [hb ψ] with x hx
    have hx' : ‖(ψ : L²(E)) x‖ ≤ M := hx
    rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, hD]
    by_cases h : x ∈ Metric.ball (0 : E) 1
    · simp only [indicator_of_mem h]
      have h1 : (‖x‖ ^ 2)⁻¹ * ‖(ψ : L²(E)) x‖ ^ 2 ≤ M ^ 2 * (‖x‖ ^ 2)⁻¹ := by
        rw [mul_comm]
        gcongr
      exact h1.trans (le_add_of_nonneg_right (sq_nonneg _))
    · simp only [indicator_of_notMem h, mul_zero, zero_add]
      rw [Metric.mem_ball, dist_zero_right, not_lt] at h
      exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ h))
  have hFint : Integrable fun x => ‖F x‖ ^ 2 := by
    refine hDint.mono' (hFm.norm.pow 2) ?_
    filter_upwards [hle] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hFL : MemLp F 2 := (memLp_two_iff_integrable_sq_norm hFm).mpr hFint
  refine ⟨hFL, ?_⟩
  have hnorm : ‖hFL.toLp F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
    have h := L2.inner_def (𝕜 := ℂ) (hFL.toLp F) (hFL.toLp F)
    rw [inner_self_eq_norm_sq_to_K] at h
    simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
    rw [integral_ofReal] at h
    refine (RCLike.ofReal_injective h).trans (integral_congr_ae ?_)
    filter_upwards [hFL.coeFn_toLp] with x hx
    rw [hx]
  have hψn : ∫ x, ‖(ψ : L²(E)) x‖ ^ 2 = ‖(ψ : L²(E))‖ ^ 2 := by
    have h := L2.inner_def (𝕜 := ℂ) (ψ : L²(E)) (ψ : L²(E))
    rw [inner_self_eq_norm_sq_to_K] at h
    simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
    rw [integral_ofReal] at h
    exact (RCLike.ofReal_injective h).symm
  have hsq : ‖hFL.toLp F‖ ^ 2 ≤ (M * L + ‖(ψ : L²(E))‖) ^ 2 := by
    have h1 : ∫ x, ‖F x‖ ^ 2 ≤ ∫ x, D x := integral_mono_ae hFint hDint hle
    have h2 : ∫ x, D x = M ^ 2 * J + ‖(ψ : L²(E))‖ ^ 2 := by
      rw [hD, integral_add ((integrable_indicator_inv_norm_sq hE).const_mul _) hψ2,
        integral_const_mul, ← hJ, hψn]
    rw [hnorm]
    refine h1.trans (h2.trans_le ?_)
    have h3 : M ^ 2 * J = (M * L) ^ 2 := by rw [mul_pow, Real.sq_sqrt hJ0]
    rw [h3]
    nlinarith [mul_nonneg (mul_nonneg hM0 hL) (norm_nonneg (ψ : L²(E)))]
  refine (le_of_sq_le_sq hsq (by positivity)).trans ?_
  have h1 : a / (L + 1) * L ≤ a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hL1]
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (negLaplacian c ψ))
  rw [hM]
  nlinarith [h2]

end PhysicsMath.Mathematics
