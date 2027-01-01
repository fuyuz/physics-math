module

public import PhysicsMath.Mathematics.ConcavePositive
public import PhysicsMath.Mathematics.MaximumPrinciple
public import PhysicsMath.Mathematics.PseudoRiemannian.Coordinates
public import PhysicsMath.Relativity.General.EinsteinEquation

/-!
# The energy of a plane gravitational wave, exactly

The metrics `ds² = 2 du dv - L(u)² (e^{2β(u)} dx² + e^{-2β(u)} dy²)` (Rosen's form of a plane
wave of one polarization) have the single Ricci component `R_uu = -2 (L''/L + β'²)`. So the vacuum
equation is `L'' = -β'² L`: the wave `β` acts on the **background** `L` exactly as null dust with
the energy density `T_uu = 2 β'²/κ` does. With `h_xx = -2β`, `h_yy = 2β` this is
`T_uu = (1/4κ) ((h_xx')² + (h_yy')²)`, Isaacson's energy of the waves.

Consequence (Bondi, Pirani and Robinson): where `L > 0` it is concave, so if the wave is not
absent, `β' ≠ 0` somewhere, `L` is not positive at every `u`: such coordinates do not cover all of
spacetime.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, with `Λ = 0`.

The metric is an input. Isaacson's average over a wavelength for **general** waves is not derived
here.

## Main definitions
- `RosenProfile`, `rosenMetric`

## Main results
- `ricci_rosenMetric`
- `satisfiesEinsteinEquation_rosenMetric_iff`, `vacuum_rosenMetric_iff`
- `vacuum_iff_nullDust`: the wave focuses like null dust
- `exists_L_nonpos_of_wave`: the focusing

## Not covered
Waves of two polarizations in this form, and the continuation of the spacetime beyond the zero of
`L`.

## References
- R. A. Isaacson, *Gravitational radiation in the limit of high frequency. I. The linear
  approximation and geometrical optics*, Phys. Rev. **166**, 1263 (1968) and 1272 (1968)
- H. Bondi, F. A. E. Pirani, I. Robinson, *Gravitational waves in general relativity III. Exact
  plane waves*, Proc. R. Soc. Lond. A **251**, 519 (1959)
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.GravitationalWaves

/-- The two functions of a plane wave in Rosen's form: the scale factor `L` of the transverse plane
and the wave `β`, both smooth functions of the null coordinate `u`. -/
structure RosenProfile where
  /-- The scale factor of the transverse plane. -/
  L : ℝ → ℝ
  /-- The wave: `x` is stretched by `e^β`, `y` by `e^{-β}`. -/
  β : ℝ → ℝ
  smooth_L : ContDiff ℝ ∞ L
  smooth_β : ContDiff ℝ ∞ β

namespace RosenProfile

variable (W : RosenProfile)

/-- `-g_xx = L² e^{2β}`. -/
noncomputable def fx (u : ℝ) : ℝ := W.L u ^ 2 * Real.exp (2 * W.β u)

/-- `-g_yy = L² e^{-2β}`. -/
noncomputable def fy (u : ℝ) : ℝ := W.L u ^ 2 * Real.exp (-(2 * W.β u))

theorem smooth_fx : ContDiff ℝ ∞ W.fx :=
  (W.smooth_L.pow 2).mul (contDiff_const.mul W.smooth_β).exp

theorem smooth_fy : ContDiff ℝ ∞ W.fy :=
  (W.smooth_L.pow 2).mul (contDiff_const.mul W.smooth_β).neg.exp

theorem fx_pos {u : ℝ} (h : 0 < W.L u) : 0 < W.fx u :=
  mul_pos (pow_pos h 2) (Real.exp_pos _)

theorem fy_pos {u : ℝ} (h : 0 < W.L u) : 0 < W.fy u :=
  mul_pos (pow_pos h 2) (Real.exp_pos _)

end RosenProfile

/-- The plane wave `2 du dv - L² (e^{2β} dx² + e^{-2β} dy²)` where `L > 0`, in the coordinates
`(u, v, x, y)`. -/
noncomputable def rosenMetric (W : RosenProfile) : ChartMetric 4 where
  domain := {y | 0 < W.L (y 0)}
  isOpen_domain := isOpen_lt continuous_const (W.smooth_L.continuous.comp (continuous_apply 0))
  toFun y := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, -W.fx (y 0), 0; 0, 0, 0, -W.fy (y 0)]
  isSymm y _ := Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> simp
  det_ne_zero y hy := by
    have hx := (W.fx_pos hy).ne'
    have hy' := (W.fy_pos hy).ne'
    have h : !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, -W.fx (y 0), 0; 0, 0, 0, -W.fy (y 0)]
        * !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, -(W.fx (y 0))⁻¹, 0; 0, 0, 0, -(W.fy (y 0))⁻¹]
          = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, hx, hy']
    exact (Matrix.isUnit_det_of_right_inverse h).ne_zero
  smooth y _ a b := by
    have h0 : ContDiff ℝ ∞ fun y : Fin 4 → ℝ => y 0 := contDiff_apply _ _ 0
    have hx : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ => -W.fx (y 0)) y :=
      (W.smooth_fx.comp h0).neg.contDiffAt
    have hy : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ => -W.fy (y 0)) y :=
      (W.smooth_fy.comp h0).neg.contDiffAt
    fin_cases a <;> fin_cases b <;> first | exact hx | exact hy | exact contDiffAt_const

variable {W : RosenProfile} {y : Fin 4 → ℝ}

private theorem inverse_rosen (hy : 0 < W.L (y 0)) :
    (rosenMetric W).inverse y
      = !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, -(W.fx (y 0))⁻¹, 0; 0, 0, 0, -(W.fy (y 0))⁻¹] := by
  have hx := (W.fx_pos hy).ne'
  have hy' := (W.fy_pos hy).ne'
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rosenMetric, Matrix.mul_apply, Fin.sum_univ_four, hx, hy']

private theorem partialDeriv_comp_zero {F : ℝ → ℝ} {F' : ℝ} (h : HasDerivAt F F' (y 0))
    (c : Fin 4) : partialDeriv c (fun z => F (z 0)) y = if c = 0 then F' else 0 := by
  have h' : HasFDerivAt (fun z : Fin 4 → ℝ => F (z 0))
      (F' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) y :=
    h.comp_hasFDerivAt y (hasFDerivAt_apply 0 y)
  rw [partialDeriv, h'.fderiv]
  fin_cases c <;> simp

/-- The Christoffel symbols `(Γ_c)^a_b` for `p = f_x'/(2 f_x)`, `q = f_y'/(2 f_y)`,
`r = f_x'/2`, `s = f_y'/2`. -/
private noncomputable def symbols (p q r s : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, p, 0; 0, 0, 0, q],
    0,
    !![0, 0, 0, 0; 0, 0, r, 0; p, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, s; 0, 0, 0, 0; q, 0, 0, 0]]

private noncomputable def pf (f : ℝ → ℝ) (u : ℝ) : ℝ := deriv f u / (2 * f u)

private noncomputable def rf (f : ℝ → ℝ) (u : ℝ) : ℝ := deriv f u / 2

private theorem christoffel_rosen (hy : 0 < W.L (y 0)) (c : Fin 4) :
    (rosenMetric W).christoffel y c
      = symbols (pf W.fx (y 0)) (pf W.fy (y 0)) (rf W.fx (y 0)) (rf W.fy (y 0)) c := by
  have hx := (W.fx_pos hy).ne'
  have hy' := (W.fy_pos hy).ne'
  have dx : HasDerivAt (fun u => -W.fx u) (-deriv W.fx (y 0)) (y 0) :=
    ((W.smooth_fx.differentiable (by simp)) _).hasDerivAt.neg
  have dy : HasDerivAt (fun u => -W.fy u) (-deriv W.fy (y 0)) (y 0) :=
    ((W.smooth_fy.differentiable (by simp)) _).hasDerivAt.neg
  have hm : ∀ d : Fin 4, matrixDeriv d (rosenMetric W).toFun y
      = !![0, 0, 0, 0; 0, 0, 0, 0;
          0, 0, if d = 0 then -deriv W.fx (y 0) else 0, 0;
          0, 0, 0, if d = 0 then -deriv W.fy (y 0) else 0] := by
    intro d
    ext a b
    rw [matrixDeriv_apply]
    fin_cases a <;> fin_cases b <;>
      simp [rosenMetric, partialDeriv_comp_zero dx, partialDeriv_comp_zero dy]
  have h : (rosenMetric W).christoffelLower y c
      = (rosenMetric W).toFun y
        * symbols (pf W.fx (y 0)) (pf W.fy (y 0)) (rf W.fx (y 0)) (rf W.fy (y 0)) c := by
    ext a b
    simp only [ChartMetric.christoffelLower, Matrix.of_apply, hm]
    fin_cases c <;> fin_cases a <;> fin_cases b <;>
      simp [symbols, rosenMetric, Matrix.mul_apply, Fin.sum_univ_four, pf, rf] <;>
      field_simp
  rw [ChartMetric.christoffel, h, ← Matrix.mul_assoc,
    (rosenMetric W).inverse_mul (show y ∈ (rosenMetric W).domain from hy), Matrix.one_mul]

/-- **The Ricci tensor** of a plane wave in Rosen's form: `R_uu = -2 (L''/L + β'²)`, all other
components vanish. -/
theorem ricci_rosenMetric (hy : 0 < W.L (y 0)) :
    (rosenMetric W).ricci y
      = Matrix.single 0 0
        (-2 * (deriv (deriv W.L) (y 0) / W.L (y 0) + deriv W.β (y 0) ^ 2)) := by
  set u := y 0 with hu
  have hL1 : Differentiable ℝ W.L := W.smooth_L.differentiable (by simp)
  have hL2 : Differentiable ℝ (deriv W.L) :=
    (contDiff_infty_iff_deriv.1 W.smooth_L).2.differentiable (by simp)
  have hb1 : Differentiable ℝ W.β := W.smooth_β.differentiable (by simp)
  have hb2 : Differentiable ℝ (deriv W.β) :=
    (contDiff_infty_iff_deriv.1 W.smooth_β).2.differentiable (by simp)
  -- `p` and `q` near `u`
  have hpq : ∀ v, 0 < W.L v → pf W.fx v = deriv W.L v / W.L v + deriv W.β v
      ∧ pf W.fy v = deriv W.L v / W.L v - deriv W.β v := by
    intro v hv
    have hx : HasDerivAt W.fx (2 * W.L v * deriv W.L v * Real.exp (2 * W.β v)
        + W.L v ^ 2 * (Real.exp (2 * W.β v) * (2 * deriv W.β v))) v :=
      (((hL1 v).hasDerivAt.fun_pow 2).fun_mul
        (((hb1 v).hasDerivAt.const_mul 2).exp)).congr_deriv (by push_cast; ring)
    have hy : HasDerivAt W.fy (2 * W.L v * deriv W.L v * Real.exp (-(2 * W.β v))
        + W.L v ^ 2 * (Real.exp (-(2 * W.β v)) * (-(2 * deriv W.β v)))) v :=
      (((hL1 v).hasDerivAt.fun_pow 2).fun_mul
        (((hb1 v).hasDerivAt.const_mul 2).fun_neg.exp)).congr_deriv (by push_cast; ring)
    have := hv.ne'
    have := Real.exp_ne_zero (2 * W.β v)
    have := Real.exp_ne_zero (-(2 * W.β v))
    constructor
    · rw [pf, hx.deriv, RosenProfile.fx]
      field_simp
    · rw [pf, hy.deriv, RosenProfile.fy]
      field_simp
      ring
  have hnear : ∀ᶠ v in 𝓝 u, 0 < W.L v :=
    W.smooth_L.continuous.continuousAt.eventually (lt_mem_nhds hy)
  set ℓ := deriv W.L u / W.L u with hℓ
  set ℓ' := deriv (deriv W.L) u / W.L u - ℓ ^ 2 with hℓ'
  have hdℓ : HasDerivAt (fun v => deriv W.L v / W.L v) ℓ' u := by
    refine ((hL2 u).hasDerivAt.fun_div (hL1 u).hasDerivAt hy.ne').congr_deriv ?_
    have := hy.ne'
    rw [hℓ', hℓ]
    field_simp
  have hdp : HasDerivAt (pf W.fx) (ℓ' + deriv (deriv W.β) u) u :=
    (hdℓ.fun_add (hb2 u).hasDerivAt).congr_of_eventuallyEq
      (hnear.mono fun v hv => (hpq v hv).1)
  have hdq : HasDerivAt (pf W.fy) (ℓ' - deriv (deriv W.β) u) u :=
    (hdℓ.fun_sub (hb2 u).hasDerivAt).congr_of_eventuallyEq
      (hnear.mono fun v hv => (hpq v hv).2)
  have hrf : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasDerivAt (rf f) (deriv (rf f) u) u :=
    fun f hf => ((((contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp)) u).div_const
      2).hasDerivAt
  -- derivatives of the Christoffel symbols
  have hd : ∀ c e : Fin 4, matrixDeriv c (fun z => (rosenMetric W).christoffel z e) y
      = if c = 0 then symbols (ℓ' + deriv (deriv W.β) u) (ℓ' - deriv (deriv W.β) u)
          (deriv (rf W.fx) u) (deriv (rf W.fy) u) e else 0 := by
    intro c e
    have h : (fun z => (rosenMetric W).christoffel z e) =ᶠ[𝓝 y]
        fun z => symbols (pf W.fx (z 0)) (pf W.fy (z 0)) (rf W.fx (z 0)) (rf W.fy (z 0)) e := by
      filter_upwards [(rosenMetric W).isOpen_domain.mem_nhds
        (show y ∈ (rosenMetric W).domain from hy)] with z hz
      exact christoffel_rosen hz e
    rw [matrixDeriv_congr h]
    ext a b
    rw [matrixDeriv_apply]
    have t1 := fun c => partialDeriv_comp_zero (y := y) hdp c
    have t2 := fun c => partialDeriv_comp_zero (y := y) hdq c
    have t3 := fun c => partialDeriv_comp_zero (y := y) (hrf _ W.smooth_fx) c
    have t4 := fun c => partialDeriv_comp_zero (y := y) (hrf _ W.smooth_fy) c
    fin_cases e <;> fin_cases a <;> fin_cases b <;> simp [symbols, t1, t2, t3, t4] <;>
      split_ifs <;> simp
  have hp := (hpq u hy).1
  have hq := (hpq u hy).2
  have hR : -2 * (deriv (deriv W.L) u / W.L u + deriv W.β u ^ 2)
      = -((ℓ' + deriv (deriv W.β) u) + (ℓ' - deriv (deriv W.β) u))
        - ((ℓ + deriv W.β u) ^ 2 + (ℓ - deriv W.β u) ^ 2) := by
    rw [hℓ']
    ring
  rw [hR]
  ext b d
  simp only [ChartMetric.ricci, Matrix.of_apply, ChartMetric.riemann, hd, christoffel_rosen hy,
    Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_four, ← hu, hp, ← hℓ, hq]
  fin_cases b <;> fin_cases d <;>
    simp [symbols, Matrix.single, Matrix.mul_apply, Fin.sum_univ_four]
  ring

private theorem scalarCurvature_rosen (hy : 0 < W.L (y 0)) :
    (rosenMetric W).scalarCurvature y = 0 := by
  rw [ChartMetric.scalarCurvature, ricci_rosenMetric hy, inverse_rosen hy]
  rw [Matrix.trace_mul_single]
  simp

/-- **Einstein's equation** for a plane wave with the source `T_uu = t`:
`-2 (L''/L + β'²) = κ t`. -/
theorem satisfiesEinsteinEquation_rosenMetric_iff (W : RosenProfile) (κ : ℝ)
    (t : (Fin 4 → ℝ) → ℝ) :
    SatisfiesEinsteinEquation (rosenMetric W) 0 κ (fun y => Matrix.single 0 0 (t y))
      ↔ ∀ y ∈ (rosenMetric W).domain,
        -2 * (deriv (deriv W.L) (y 0) / W.L (y 0) + deriv W.β (y 0) ^ 2) = κ * t y := by
  refine forall₂_congr fun y hy => ?_
  rw [ChartMetric.einstein, scalarCurvature_rosen hy, zero_div, zero_smul, sub_zero, sub_zero,
    ricci_rosenMetric hy, Matrix.smul_single, smul_eq_mul]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa only [Matrix.single_apply_same] using congrFun (congrFun h 0) 0

/-- **The vacuum equation**: `L'' = -β'² L`. -/
theorem vacuum_rosenMetric_iff (W : RosenProfile) (κ : ℝ) :
    SatisfiesEinsteinEquation (rosenMetric W) 0 κ (fun _ => 0)
      ↔ ∀ u, 0 < W.L u → deriv (deriv W.L) u = -(deriv W.β u ^ 2) * W.L u := by
  have h := satisfiesEinsteinEquation_rosenMetric_iff W κ fun _ => 0
  simp only [Matrix.single_zero, mul_zero] at h
  rw [h]
  have e : ∀ u, 0 < W.L u →
      (-2 * (deriv (deriv W.L) u / W.L u + deriv W.β u ^ 2) = 0
        ↔ deriv (deriv W.L) u = -(deriv W.β u ^ 2) * W.L u) := fun u hu => by
    rw [mul_eq_zero, or_iff_right (by norm_num : (-2 : ℝ) ≠ 0), add_eq_zero_iff_eq_neg,
      div_eq_iff hu.ne']
  constructor
  · intro h u hu
    exact (e u hu).1 (h (fun _ => u) hu)
  · intro h y hy
    exact (e _ hy).2 (h _ hy)

/-- **The wave focuses the background like null dust**: the vacuum equation for `(L, β)` is
Einstein's equation for the background `(L, 0)` with the source
`T_uu = 2 β'²/κ = (1/4κ) ((h_xx')² + (h_yy')²)`, where `h_xx = -2β` and `h_yy = 2β`. -/
theorem vacuum_iff_nullDust (W : RosenProfile) {κ : ℝ} (hκ : κ ≠ 0) :
    SatisfiesEinsteinEquation (rosenMetric W) 0 κ (fun _ => 0) ↔
      SatisfiesEinsteinEquation (rosenMetric { W with β := 0, smooth_β := contDiff_const }) 0 κ
        (fun y => Matrix.single 0 0 (1 / (4 * κ)
          * (deriv (fun u => -2 * W.β u) (y 0) ^ 2 + deriv (fun u => 2 * W.β u) (y 0) ^ 2))) := by
  rw [vacuum_rosenMetric_iff, satisfiesEinsteinEquation_rosenMetric_iff]
  have e : ∀ u, 0 < W.L u →
      (deriv (deriv W.L) u = -(deriv W.β u ^ 2) * W.L u ↔
        -2 * (deriv (deriv W.L) u / W.L u + deriv (0 : ℝ → ℝ) u ^ 2)
          = κ * (1 / (4 * κ)
            * (deriv (fun u => -2 * W.β u) u ^ 2 + deriv (fun u => 2 * W.β u) u ^ 2))) := by
    intro u hu
    have h0 : deriv (0 : ℝ → ℝ) u = 0 := deriv_const u 0
    have h1 : κ * (1 / (4 * κ)
        * (deriv (fun u => -2 * W.β u) u ^ 2 + deriv (fun u => 2 * W.β u) u ^ 2))
          = 2 * deriv W.β u ^ 2 := by
      rw [deriv_const_mul_field, deriv_const_mul_field]
      field_simp
      ring
    have h2 : -2 * (deriv (deriv W.L) u / W.L u + 0 ^ 2)
        = 2 * deriv W.β u ^ 2 ↔ deriv (deriv W.L) u / W.L u = -(deriv W.β u ^ 2) := by
      constructor <;> intro h <;> linarith
    rw [h0, h1, h2, div_eq_iff hu.ne']
  constructor
  · intro h y hy
    exact (e _ hy).1 (h _ hy)
  · intro h u hu
    exact (e u hu).2 (h (fun _ => u) hu)

/-- A vacuum plane wave whose scale factor is positive for all `u` is no wave: `β' = 0`. -/
theorem deriv_β_eq_zero_of_L_pos (W : RosenProfile)
    (h : ∀ u, deriv (deriv W.L) u = -(deriv W.β u ^ 2) * W.L u) (hpos : ∀ u, 0 < W.L u)
    (u : ℝ) : deriv W.β u = 0 := by
  have hL1 : Differentiable ℝ W.L := W.smooth_L.differentiable (by simp)
  have hL2 : Differentiable ℝ (deriv W.L) :=
    (contDiff_infty_iff_deriv.1 W.smooth_L).2.differentiable (by simp)
  have ha : Antitone (deriv W.L) := antitone_of_deriv_nonpos hL2 fun v => by
    rw [h v]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (hpos v).le
  have h0 : deriv W.L = fun _ => 0 :=
    funext fun v => deriv_eq_zero_of_antitone_deriv_of_pos hL1 ha hpos v
  have h1 := h u
  rw [h0, deriv_const] at h1
  have h2 := (mul_eq_zero.1 h1.symm).resolve_right (hpos u).ne'
  exact pow_eq_zero_iff two_ne_zero |>.1 (neg_eq_zero.1 h2)

/-- **Focusing** (Bondi, Pirani, Robinson): if `L'' = -β'² L` holds for all `u` and `β' ≠ 0`
somewhere, then `L` is not positive everywhere: the coordinates end at a finite `u`. -/
theorem exists_L_nonpos_of_wave (W : RosenProfile)
    (h : ∀ u, deriv (deriv W.L) u = -(deriv W.β u ^ 2) * W.L u) {u₁ : ℝ}
    (hw : deriv W.β u₁ ≠ 0) : ∃ u, W.L u ≤ 0 := by
  by_contra hc
  push Not at hc
  exact hw (deriv_β_eq_zero_of_L_pos W h hc u₁)

end PhysicsMath.Relativity.GravitationalWaves
