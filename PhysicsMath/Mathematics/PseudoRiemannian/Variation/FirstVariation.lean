module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.OpenPos
public import PhysicsMath.Mathematics.PseudoRiemannian.Variation.Curvature

/-!
# The first variation of the Einstein–Hilbert integral

The derivative at `ε = 0` of `∫ (L(g + ε h) - L(g)) d^n x`, where
`L(g) = √|det g| (R + 2Λ)`, is `-∫ √|det g| (G^ab - Λ g^ab) h_ab d^n x`. Pure geometry; no
physical assumption is used, and `Λ` is just a constant.

The integral of `L` over the whole chart need not converge, so the change of the integral is used:
its integrand vanishes outside the support of `h`.

## Main definitions
- `ChartMetric.hilbertDensity`: `√|det g| (R + 2Λ)`

## Main results
- `hasDerivAt_hilbertDensity`: the pointwise variation, a multiple of `h` plus a divergence
- `hasDerivAt_hilbertAction`: **the first variation of the integral**
- `hasDerivAt_einsteinHilbert`: the same for `Λ = 0`
- `hasDerivAt_volume`: the variation of the volume
- `hasDerivAt_integral_of_compact_variation`: differentiation under the integral
- `eq_zero_of_integral_trace_mul_variation`: the **fundamental lemma of the calculus of
  variations** for symmetric tensor fields

## Not covered
Boundary terms, such as the Gibbons–Hawking–York term (the variations vanish near the boundary of
the chart); uniqueness of the Einstein–Hilbert integral (Lovelock's theorem); manifolds with
several charts.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §93, §95
- R. M. Wald, *General Relativity*, appendix E.1
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter MeasureTheory

namespace PhysicsMath.Mathematics.PseudoRiemannian

namespace ChartMetric

variable {n : ℕ} (g : ChartMetric n) {x : Fin n → ℝ}

/-- The density `√|det g| (R + 2Λ)`. -/
noncomputable def hilbertDensity (Λ : ℝ) (x : Fin n → ℝ) : ℝ :=
  g.volumeDensity x * (g.scalarCurvature x + 2 * Λ)

theorem smooth_hilbertDensity (Λ : ℝ) (hx : x ∈ g.domain) :
    ContDiffAt ℝ ∞ (g.hilbertDensity Λ) x :=
  (g.smooth_volumeDensity hx).mul ((g.smooth_scalarCurvature hx).add contDiffAt_const)

variable (v : g.Variation) (Λ : ℝ)

/-- **The variation of `√|det g| (R + 2Λ)`** at a point:
`-√|det g| (G^ab - Λ g^ab) h_ab + √|det g| ∇_a W^a`. -/
theorem hasDerivAt_hilbertDensity (hx : x ∈ g.domain) :
    HasDerivAt (fun ε => (g.perturb v ε).hilbertDensity Λ x)
      (-(g.volumeDensity x
          * ((g.einsteinUpper x - Λ • g.inverse x) * v.toFun x).trace)
        + g.volumeDensity x * g.divergenceVec (g.palatiniVector v.toFun) x) 0 := by
  have h := (g.hasDerivAt_volumeDensity v hx).mul
    ((g.hasDerivAt_scalarCurvature v hx).add_const (2 * Λ))
  have h0 : (g.perturb v 0).volumeDensity x = g.volumeDensity x :=
    volumeDensity_congr (Eventually.of_forall fun y => congrFun (g.perturb_zero_toFun v) y)
  have h1 : (g.perturb v 0).scalarCurvature x = g.scalarCurvature x :=
    scalarCurvature_congr (Eventually.of_forall fun y => congrFun (g.perturb_zero_toFun v) y)
  rw [h0, h1] at h
  refine h.congr_deriv ?_
  have hG : g.einsteinUpper x = g.inverse x * g.ricci x * g.inverse x
      - (g.scalarCurvature x / 2) • g.inverse x := by
    rw [einsteinUpper, einstein, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, g.inverse_mul hx, Matrix.one_mul]
  simp only [hG, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- Away from the support of the variation the density does not change. -/
theorem hilbertDensity_perturb_of_notMem (ε : ℝ) (hx : x ∉ tsupport v.toFun) :
    (g.perturb v ε).hilbertDensity Λ x = g.hilbertDensity Λ x := by
  have h := g.perturb_toFun_eventuallyEq v ε hx
  rw [hilbertDensity, hilbertDensity, volumeDensity_congr h, scalarCurvature_congr h]

theorem palatiniVector_of_notMem (hx : x ∉ tsupport v.toFun) :
    g.palatiniVector v.toFun x = 0 := by
  have h0 := v.eventuallyEq_zero hx
  have hd : ∀ c, matrixDeriv c v.toFun x = 0 := fun c => by
    rw [matrixDeriv_congr (M' := fun _ => 0) h0, matrixDeriv_const]
  have hC : ∀ c, g.deltaChristoffel v.toFun x c = 0 := fun c => by
    have hD : ∀ e, g.covDerivLower v.toFun x e = 0 := fun e => by
      simp [covDerivLower, hd, h0.self_of_nhds]
    have hm : (Matrix.of fun d b => (g.covDerivLower v.toFun x c d b
        + g.covDerivLower v.toFun x b d c - g.covDerivLower v.toFun x d c b) / 2) = 0 := by
      ext d b
      simp [hD]
    rw [deltaChristoffel, hm, Matrix.mul_zero]
  funext a
  simp [palatiniVector, hC]

/-- `√|det g| tr(E h)` is integrable for a tensor `E^ab` that is continuous on the chart. -/
theorem integrable_volumeDensity_mul_trace {E : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hE : ∀ a b, ContinuousOn (fun x => E x a b) g.domain) :
    Integrable fun x => g.volumeDensity x * (E x * v.toFun x).trace := by
  have h0 : ∀ x ∉ tsupport v.toFun,
      g.volumeDensity x * (E x * v.toFun x).trace = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
  have hc : Continuous fun x => g.volumeDensity x * (E x * v.toFun x).trace := by
    refine continuous_of_tsupport fun x hx => ?_
    have hxU : x ∈ g.domain := v.tsupport_subset
      (closure_minimal (Function.support_subset_iff'.2 h0) (isClosed_tsupport _) hx)
    refine (g.smooth_volumeDensity hxU).continuousAt.mul ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      ((hE a b).continuousAt (g.isOpen_domain.mem_nhds hxU)).mul
        (v.smooth b a).continuous.continuousAt
  exact hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro v.hasCompactSupport.isCompact h0)

theorem continuousOn_einsteinUpper_sub (a b : Fin n) :
    ContinuousOn (fun x => (g.einsteinUpper x - Λ • g.inverse x) a b) g.domain := by
  intro x hx
  have hi := g.smooth_inverse hx
  have hG : SmoothMatrixAt g.einsteinUpper x := (hi.mul (g.smooth_einstein hx)).mul hi
  have h : ContDiffAt ℝ ∞ (fun x => (g.einsteinUpper x - Λ • g.inverse x) a b) x := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hG a b).sub (contDiffAt_const.mul (hi a b))
  exact h.continuousAt.continuousWithinAt

/-- **Differentiation under the integral** for a change `Φ(ε, x)` of a density that is smooth and
vanishes outside a compact set `K`. -/
theorem hasDerivAt_integral_of_compact_variation {Φ : ℝ × (Fin n → ℝ) → ℝ}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ (0, x))
    (hΦ0 : ∀ ε, ∀ x ∉ K, Φ (ε, x) = 0) :
    Integrable (fun x => deriv (fun ε => Φ (ε, x)) 0) ∧
      HasDerivAt (fun ε => ∫ x, Φ (ε, x)) (∫ x, deriv (fun ε => Φ (ε, x)) 0) 0 := by
  -- joint smoothness for small `ε`
  have hsmooth : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x, ContDiffAt ℝ 1 Φ (ε, x) := by
    have h : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ K, ContDiffAt ℝ 1 Φ (ε, x) := by
      refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
      have h1 : ContDiffAt ℝ 1 Φ (0, x) := (hs x hx).of_le (WithTop.coe_le_coe.2 le_top)
      exact h1.eventually (by simp)
    refine h.mono fun ε hε x => ?_
    by_cases hx : x ∈ K
    · exact hε x hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hopen : IsOpen {p : ℝ × (Fin n → ℝ) | p.2 ∉ K} :=
        hK.isClosed.isOpen_compl.preimage continuous_snd
      exact eventually_of_mem (hopen.mem_nhds (show ((ε, x) : ℝ × (Fin n → ℝ)).2 ∉ K from hx))
        fun p hp => hΦ0 p.1 p.2 hp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsmooth
  set r := δ / 2 with hr
  have hr0 : 0 < r := half_pos hδ
  have hsub : Metric.closedBall (0 : ℝ) r ⊆ Metric.ball 0 δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ)
  set D : ℝ × (Fin n → ℝ) → ℝ := fun p => fderiv ℝ Φ p (1, 0) with hD
  have hderiv : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x,
      HasDerivAt (fun s => Φ (s, x)) (D (ε, x)) ε := fun ε hε x =>
    ((hball ε hε x).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ => (s, x)) ε ((hasDerivAt_id ε).prodMk (hasDerivAt_const ε x))
  -- the bound on the compact set
  have hDc : ContinuousOn D (Metric.closedBall 0 r ×ˢ K) := fun p hp => by
    have h : ContDiffAt ℝ 1 Φ p := hball p.1 (hsub hp.1) p.2
    exact ((h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) r).prod hK).exists_bound_of_continuousOn hDc
  have hD0 : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x ∉ K, D (ε, x) = 0 := fun ε hε x hx => by
    have h : (fun s => Φ (s, x)) = fun _ => 0 := funext fun s => hΦ0 s x hx
    have h' := hderiv ε hε x
    rw [h] at h'
    exact h'.unique (hasDerivAt_const _ _)
  have hcont : ∀ ε ∈ Metric.ball (0 : ℝ) δ, Continuous fun x => Φ (ε, x) := fun ε hε =>
    continuous_iff_continuousAt.2 fun x =>
      (hball ε hε x).continuousAt.comp (f := fun y => (ε, y))
        (continuousAt_const.prodMk continuousAt_id)
  have h0δ : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
  have hDcont : Continuous fun x => D (0, x) := continuous_iff_continuousAt.2 fun x => by
    have h : ContinuousAt D (0, x) :=
      ((hball 0 h0δ x).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    exact h.comp (f := fun y => ((0 : ℝ), y)) (continuousAt_const.prodMk continuousAt_id)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (Fin n → ℝ))) (F := fun ε x => Φ (ε, x))
    (F' := fun ε x => D (ε, x)) (bound := K.indicator fun _ => C) (x₀ := 0)
    (s := Metric.ball 0 r) (Metric.ball_mem_nhds 0 hr0)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε
      exact (hcont ε hε).aestronglyMeasurable)
    ((hcont 0 h0δ).integrable_of_hasCompactSupport (HasCompactSupport.intro hK (hΦ0 0)))
    hDcont.aestronglyMeasurable
    (Eventually.of_forall fun x ε hε => by
      have hεr := Metric.ball_subset_closedBall hε
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        exact hC (ε, x) ⟨hεr, hx⟩
      · rw [hD0 ε (hsub hεr) x hx, norm_zero, Set.indicator_of_notMem hx])
    ((integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne))
    (Eventually.of_forall fun x ε hε =>
      hderiv ε (hsub (Metric.ball_subset_closedBall hε)) x)).2
  have heq : (fun x => deriv (fun ε => Φ (ε, x)) 0) = fun x => D (0, x) :=
    funext fun x => (hderiv 0 h0δ x).deriv
  rw [heq]
  exact ⟨hDcont.integrable_of_hasCompactSupport (HasCompactSupport.intro hK (hD0 0 h0δ)), hmain⟩

/-- **The first variation**: the derivative at `ε = 0` of `∫ (L(g + ε h) - L(g))`, with
`L = √|det g| (R + 2Λ)`, is `-∫ √|det g| (G^ab - Λ g^ab) h_ab`. -/
theorem hasDerivAt_hilbertAction :
    HasDerivAt
      (fun ε => ∫ x, ((g.perturb v ε).hilbertDensity Λ x - g.hilbertDensity Λ x))
      (-∫ x, g.volumeDensity x * ((g.einsteinUpper x - Λ • g.inverse x) * v.toFun x).trace)
      0 := by
  set K := tsupport v.toFun with hKdef
  have hK : IsCompact K := v.hasCompactSupport.isCompact
  have hKU : K ⊆ g.domain := v.tsupport_subset
  set Φ : ℝ × (Fin n → ℝ) → ℝ :=
    fun p => (g.perturb v p.1).hilbertDensity Λ p.2 - g.hilbertDensity Λ p.2 with hΦ
  have hΦ0 : ∀ ε, ∀ x ∉ K, Φ (ε, x) = 0 := fun ε x hx =>
    sub_eq_zero.2 (g.hilbertDensity_perturb_of_notMem v Λ ε hx)
  have hs : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ (0, x) := fun x hx => by
    have hxU := hKU hx
    have hd := g.contDiffAt_perturb_density v hxU
    exact (hd.1.mul (hd.2.add contDiffAt_const)).sub
      ((g.smooth_hilbertDensity Λ hxU).comp (0, x) contDiffAt_snd)
  obtain ⟨hint, hmain⟩ := hasDerivAt_integral_of_compact_variation hK hs hΦ0
  set D : (Fin n → ℝ) → ℝ := fun x => deriv (fun ε => Φ (ε, x)) 0 with hD
  refine hmain.congr_deriv ?_
  -- identify the derivative and drop the divergence
  have hW : ∀ x ∈ g.domain, SmoothVecAt (g.palatiniVector v.toFun) x := fun x hx =>
    g.smooth_palatiniVector hx (v.smoothMatrixAt x)
  have hpt : ∀ x, D x
      = -(g.volumeDensity x * ((g.einsteinUpper x - Λ • g.inverse x) * v.toFun x).trace)
        + g.volumeDensity x * g.divergenceVec (g.palatiniVector v.toFun) x := fun x => by
    by_cases hx : x ∈ g.domain
    · exact ((g.hasDerivAt_hilbertDensity v Λ hx).sub_const (g.hilbertDensity Λ x)).deriv
    · have hxK : x ∉ K := fun h => hx (hKU h)
      have hD0 : D x = 0 := by
        have h : (fun ε => Φ (ε, x)) = fun _ => 0 := funext fun ε => hΦ0 ε x hxK
        change deriv (fun ε => Φ (ε, x)) 0 = 0
        rw [h, deriv_const]
      have hev : ∀ᶠ y in 𝓝 x, g.palatiniVector v.toFun y = 0 :=
        eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy =>
          g.palatiniVector_of_notMem v hy
      have hdW : ∀ a, vecDeriv a (g.palatiniVector v.toFun) x = 0 := fun a => by
        rw [vecDeriv_congr (W := fun _ => 0) hev, vecDeriv_const]
      rw [hD0, image_eq_zero_of_notMem_tsupport hxK]
      simp [divergenceVec, covDerivVec, hdW, g.palatiniVector_of_notMem v hxK]
  have hI1 := g.integrable_volumeDensity_mul_trace v (g.continuousOn_einsteinUpper_sub Λ)
  have hdiv : ∫ x, g.volumeDensity x * g.divergenceVec (g.palatiniVector v.toFun) x = 0 :=
    g.integral_volumeDensity_mul_divergenceVec hW hK hKU fun x hx =>
      g.palatiniVector_of_notMem v hx
  have hI2 : Integrable fun x =>
      g.volumeDensity x * g.divergenceVec (g.palatiniVector v.toFun) x := by
    have h : (fun x => g.volumeDensity x * g.divergenceVec (g.palatiniVector v.toFun) x)
        = fun x => D x
          + g.volumeDensity x * ((g.einsteinUpper x - Λ • g.inverse x) * v.toFun x).trace :=
      funext fun x => by rw [hpt]; ring
    rw [h]
    exact hint.add hI1
  refine (integral_congr_ae (Eventually.of_forall hpt)).trans ?_
  rw [integral_add hI1.fun_neg hI2, hdiv, add_zero, integral_neg]

/-- **The variation of the volume**: the derivative at `ε = 0` of `∫ (√|det g_ε| - √|det g|)` is
`½ ∫ √|det g| g^ab h_ab`. -/
theorem hasDerivAt_volume :
    Integrable (fun x => g.volumeDensity x / 2 * (g.inverse x * v.toFun x).trace) ∧
      HasDerivAt (fun ε => ∫ x, ((g.perturb v ε).volumeDensity x - g.volumeDensity x))
        (∫ x, g.volumeDensity x / 2 * (g.inverse x * v.toFun x).trace) 0 := by
  set K := tsupport v.toFun with hKdef
  have hK : IsCompact K := v.hasCompactSupport.isCompact
  set Φ : ℝ × (Fin n → ℝ) → ℝ :=
    fun p => (g.perturb v p.1).volumeDensity p.2 - g.volumeDensity p.2 with hΦ
  have hΦ0 : ∀ ε, ∀ x ∉ K, Φ (ε, x) = 0 := fun ε x hx =>
    sub_eq_zero.2 (volumeDensity_congr (g.perturb_toFun_eventuallyEq v ε hx))
  have hs : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ (0, x) := fun x hx => by
    have hxU := v.tsupport_subset hx
    have hρ : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => g.volumeDensity p.2) (0, x) :=
      (g.smooth_volumeDensity hxU).comp (f := Prod.snd) ((0 : ℝ), x) contDiffAt_snd
    exact (g.contDiffAt_perturb_density v hxU).1.sub hρ
  have hpt : (fun x => deriv (fun ε => Φ (ε, x)) 0)
      = fun x => g.volumeDensity x / 2 * (g.inverse x * v.toFun x).trace := by
    funext x
    by_cases hx : x ∈ g.domain
    · exact ((g.hasDerivAt_volumeDensity v hx).sub_const (g.volumeDensity x)).deriv
    · have hxK : x ∉ K := fun h => hx (v.tsupport_subset h)
      have h : (fun ε => Φ (ε, x)) = fun _ => 0 := funext fun ε => hΦ0 ε x hxK
      rw [h, deriv_const, image_eq_zero_of_notMem_tsupport hxK, Matrix.mul_zero,
        Matrix.trace_zero, mul_zero]
  have h := hasDerivAt_integral_of_compact_variation hK hs hΦ0
  rw [hpt] at h
  exact h

/-- **The first variation of the Einstein–Hilbert integral**: the derivative at `ε = 0` of
`∫ (√|det g_ε| R_ε - √|det g| R)` is `-∫ √|det g| G^ab h_ab`. -/
theorem hasDerivAt_einsteinHilbert :
    HasDerivAt (fun ε => ∫ x, ((g.perturb v ε).volumeDensity x
          * (g.perturb v ε).scalarCurvature x - g.volumeDensity x * g.scalarCurvature x))
      (-∫ x, g.volumeDensity x * (g.einsteinUpper x * v.toFun x).trace) 0 := by
  have h := g.hasDerivAt_hilbertAction v 0
  simpa only [hilbertDensity, mul_zero, add_zero, zero_smul, sub_zero] using h

/-- **Fundamental lemma** for symmetric tensor fields: if `E^ab` is symmetric and continuous on the
chart and `∫ √|det g| E^ab h_ab = 0` for every variation `h` of the metric, then `E = 0` on the
chart. -/
theorem eq_zero_of_integral_trace_mul_variation
    {E : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hE : ∀ a b, ContinuousOn (fun x => E x a b) g.domain)
    (hsymm : ∀ x ∈ g.domain, (E x).IsSymm)
    (h : ∀ v : g.Variation, ∫ x, g.volumeDensity x * (E x * v.toFun x).trace = 0)
    (hx : x ∈ g.domain) : E x = 0 := by
  ext a b
  set f : (Fin n → ℝ) → ℝ := fun y => g.volumeDensity y * E y a b with hf
  have hfc : ContinuousOn f g.domain := fun y hy =>
    (g.smooth_volumeDensity hy).continuousAt.continuousWithinAt.mul (hE a b y hy)
  have hae : ∀ᵐ y ∂volume, y ∈ g.domain → f y = 0 := by
    refine g.isOpen_domain.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hfc.locallyIntegrableOn g.isOpen_domain.measurableSet) fun φ hφ hφs hφU => ?_
    set M : Matrix (Fin n) (Fin n) ℝ := Matrix.single a b 1 + Matrix.single b a 1 with hM
    have hMs : M.IsSymm := by
      rw [Matrix.IsSymm, hM, Matrix.transpose_add, Matrix.transpose_single,
        Matrix.transpose_single, add_comm]
    have hsupp : tsupport (fun y => φ y • M) ⊆ tsupport φ :=
      closure_mono (Function.support_smul_subset_left φ fun _ => M)
    set v : g.Variation :=
      { toFun := fun y => φ y • M
        smooth := fun i j => hφ.mul contDiff_const
        isSymm := fun y => hMs.smul _
        hasCompactSupport := hφs.of_isClosed_subset (isClosed_tsupport _) hsupp
        tsupport_subset := hsupp.trans hφU }
    have h2 : ∫ y, (2 : ℝ) * (φ y • f y) = 0 := by
      rw [← h v]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change 2 * (φ y * (g.volumeDensity y * E y a b))
        = g.volumeDensity y * (E y * (φ y • M)).trace
      by_cases hy : y ∈ g.domain
      · have htr : (E y * M).trace = 2 * E y a b := by
          rw [hM, Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_single,
            Matrix.trace_mul_single, (hsymm y hy).apply a b]
          simp [two_mul]
        rw [Matrix.mul_smul, Matrix.trace_smul, htr, smul_eq_mul]
        ring
      · have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hφU h)
        simp [h0]
    rw [integral_const_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have heq : Set.EqOn f (fun _ => 0) g.domain :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' g.isOpen_domain.measurableSet).2 hae)
      g.isOpen_domain hfc continuousOn_const
  exact (mul_eq_zero.1 (heq hx)).resolve_left (g.volumeDensity_pos hx).ne'

end ChartMetric

end PhysicsMath.Mathematics.PseudoRiemannian
