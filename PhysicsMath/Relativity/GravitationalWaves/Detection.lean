module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Relativity.General.LocalGeodesic
public import PhysicsMath.Relativity.GravitationalWaves.Polarizations

/-!
# The effect of a gravitational wave on matter

In the metric `η + ε h` with `h_0μ = 0`, for instance in transverse traceless gauge, bodies with
constant space coordinates are freely falling, and their coordinate time `x⁰` is their proper time
(times `c`). Both statements are exact, for every `ε`. A wave nevertheless changes their distance:
for a wave along the third axis, `h = f(x⁰ - x³) (h₊ e₊ + h_× e_×)`, the proper length at fixed time
of the coordinate segment from `q` to `q + d`, with `d` in the first two directions, is

`L(ε) = √(d₁² + d₂² - ε f (h₊ (d₁² - d₂²) + 2 h_× d₁ d₂))`,

so that `δL/L = -½ ε h_ij n^i n^j` to first order, with `n` the direction of the segment. An arm
along the first axis shrinks by as much as one along the second axis grows.

## Physical assumptions
- Free fall, `IsFreeFallOn` (from `General/Postulates.lean`).
- The distance of two bodies is the proper length of the straight coordinate segment between them at
  fixed time (`segmentLength`). This is the distance that a ruler or a slowly changing
  interferometer arm measures, for wavelengths much longer than the arm; that approximation is not
  derived here.

## Main results
- `waveAlongZ_isLinearizedVacuum`: the wave solves the linearized vacuum equation
- `isGeodesicOn_restingBody`, `isFreeFallOn_restingBody`, `restingBody_properTime`
- `segmentLength_waveAlongZ`, `hasDerivAt_segmentLength_waveAlongZ`
- `hasDerivAt_length_first_axis`, `hasDerivAt_length_second_axis`: one arm stretches while the
  other one shrinks

## Not covered
The light travel time along an arm (the phase that an interferometer measures), the response of
resonant detectors (geodesic deviation), and the change of the bodies' positions by forces.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §107
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.SpaceTime.Minkowski PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.GravitationalWaves

/-! ### Bodies at rest are freely falling -/

/-- The worldline of a body with the constant space coordinates of `q`: `x^μ(λ) = q^μ + λ δ^μ_0`.
-/
def restingBody (q : Fin 4 → ℝ) (l : ℝ) : Fin 4 → ℝ := q + l • Pi.single 0 1

theorem hasDerivAt_restingBody (q : Fin 4 → ℝ) (l : ℝ) :
    HasDerivAt (restingBody q) (Pi.single 0 1) l :=
  (((hasDerivAt_id l).smul_const (Pi.single 0 1 : Fin 4 → ℝ)).const_add q).congr_deriv
    (one_smul ℝ _)

theorem deriv_restingBody (q : Fin 4 → ℝ) : deriv (restingBody q) = fun _ => Pi.single 0 1 :=
  funext fun l => (hasDerivAt_restingBody q l).deriv

variable {p : FlatPerturbation 4} (hp : p.background = minkowskiMatrix)
  (h0 : ∀ y ∈ p.domain, ∀ μ, p.toFun y 0 μ = 0)
include hp h0

/-- With `h_0μ = 0` the components `g_0μ` are those of Minkowski space. -/
theorem metric_time_components (ε : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ p.domain) (μ : Fin 4) :
    (p.metric ε).toFun y 0 μ = minkowskiMatrix 0 μ
      ∧ (p.metric ε).toFun y μ 0 = minkowskiMatrix 0 μ := by
  have h : p.toFun y μ 0 = 0 := ((p.isSymm y hy).apply 0 μ).trans (h0 y hy μ)
  constructor
  · simp [FlatPerturbation.metric_toFun, hp, h0 y hy μ]
  · simp [FlatPerturbation.metric_toFun, hp, h, minkowskiMatrix_isSymm.apply 0 μ]

/-- `Γ^μ_00 = 0`. -/
private theorem christoffel_time_time (ε : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ (p.metric ε).domain)
    (μ : Fin 4) : (p.metric ε).christoffel y 0 μ 0 = 0 := by
  have hc : ∀ a b : Fin 4, (a = 0 ∨ b = 0) → ∀ c,
      partialDeriv c (fun z => (p.metric ε).toFun z a b) y = 0 := fun a b hab c => by
    have h : (fun z => (p.metric ε).toFun z a b) =ᶠ[𝓝 y] fun _ => minkowskiMatrix a b := by
      filter_upwards [p.isOpen_domain.mem_nhds hy.1] with z hz
      rcases hab with rfl | rfl
      · exact (metric_time_components hp h0 ε hz b).1
      · rw [(metric_time_components hp h0 ε hz a).2, minkowskiMatrix_isSymm.apply a 0]
    rw [partialDeriv_congr h, partialDeriv_const]
  have hlow : ∀ d, (p.metric ε).christoffelLower y 0 d 0 = 0 := fun d => by
    simp only [ChartMetric.christoffelLower, Matrix.of_apply, matrixDeriv_apply,
      hc d 0 (Or.inr rfl), hc 0 0 (Or.inl rfl), add_zero, sub_zero, zero_div]
  rw [ChartMetric.christoffel, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun d _ => by rw [hlow, mul_zero]

/-- **Bodies with constant space coordinates are freely falling**, exactly, in the metric
`η + ε h` with `h_0μ = 0`, as long as their worldline is where the metric is defined. -/
theorem isGeodesicOn_restingBody (ε : ℝ) (q : Fin 4 → ℝ) {s : Set ℝ}
    (hs : ∀ l ∈ s, restingBody q l ∈ (p.metric ε).domain) :
    IsGeodesicOn (p.metric ε) (restingBody q) s where
  mem_domain := hs
  differentiableAt l _ := (hasDerivAt_restingBody q l).differentiableAt
  equation l hl := by
    have h : geodesicTerm (p.metric ε) (restingBody q l) (Pi.single 0 1) = 0 := by
      funext μ
      simp only [geodesicTerm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.mulVec_single_one, Matrix.col_apply]
      rw [Finset.sum_eq_single (0 : Fin 4)
        (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h),
        christoffel_time_time hp h0 ε (hs l hl), mul_zero]
    rw [deriv_restingBody, h, neg_zero]
    exact hasDerivAt_const _ _

/-- The same, as a statement of free fall. -/
theorem isFreeFallOn_restingBody (ε : ℝ) (q : Fin 4 → ℝ) {s : Set ℝ} (hs' : IsOpen s)
    (hs : ∀ l ∈ s, restingBody q l ∈ (p.metric ε).domain) :
    IsFreeFallOn (p.metric ε) s (restingBody q) :=
  (isFreeFallOn_iff_isGeodesicOn hs').2 (isGeodesicOn_restingBody hp h0 ε q hs)

/-- The parameter of `restingBody` is the proper time times `c`: `g_μν u^μ u^ν = 1`. -/
theorem restingBody_properTime (ε : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ p.domain) :
    (Pi.single 0 1 : Fin 4 → ℝ) ⬝ᵥ ((p.metric ε).toFun y *ᵥ Pi.single 0 1) = 1 := by
  rw [single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply,
    (metric_time_components hp h0 ε hy 0).1]
  simp [minkowskiMatrix, metricSign]

omit hp h0

/-! ### Distances -/

/-- The proper length of the straight coordinate segment from `q` to `q + d`, for a spacelike
direction: `∫₀¹ √(-g_μν d^μ d^ν) ds`. -/
noncomputable def segmentLength (g : ChartMetric 4) (q d : Fin 4 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.sqrt (-(d ⬝ᵥ (g.toFun (q + s • d) *ᵥ d)))

/-- The covector `k = (1, 0, 0, -1)` of a wave along the third axis: `k_μ x^μ = x⁰ - x³`. -/
def waveVectorZ : Fin 4 → ℝ := ![1, 0, 0, -1]

/-- The wave `h = f(x⁰ - x³) (a e₊ + b e_×)` in transverse traceless gauge. -/
noncomputable def waveAlongZ (a b : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : FlatPerturbation 4 :=
  planeWave (a • plusPolarization + b • crossPolarization)
    ((Matrix.IsSymm.ext fun i j => by
        fin_cases i <;> fin_cases j <;> simp [plusPolarization]).smul a |>.add
      ((Matrix.IsSymm.ext fun i j => by
        fin_cases i <;> fin_cases j <;> simp [crossPolarization]).smul b))
    waveVectorZ f hf

variable {a b : ℝ} {f : ℝ → ℝ} {hf : ContDiff ℝ ∞ f} {q d : Fin 4 → ℝ}

theorem waveAlongZ_background : (waveAlongZ a b f hf).background = minkowskiMatrix := rfl

theorem waveAlongZ_toFun (y : Fin 4 → ℝ) :
    (waveAlongZ a b f hf).toFun y
      = f (waveVectorZ ⬝ᵥ y) • (a • plusPolarization + b • crossPolarization) := rfl

/-- The wave is transverse to the time axis, so `isGeodesicOn_restingBody` applies to it. -/
theorem waveAlongZ_time (y : Fin 4 → ℝ) (μ : Fin 4) : (waveAlongZ a b f hf).toFun y 0 μ = 0 := by
  rw [waveAlongZ_toFun]
  fin_cases μ <;> simp [plusPolarization, crossPolarization]

/-- **The wave is a solution**: it solves the linearized vacuum equation, for all amplitudes and
every smooth profile. -/
theorem waveAlongZ_isLinearizedVacuum : IsLinearizedVacuum (waveAlongZ a b f hf) := by
  have hnull : waveVectorZ ⬝ᵥ (minkowskiMatrix *ᵥ waveVectorZ) = 0 := by
    rw [← minkowskiMatrix_inv, minkowskiSquare_covector]
    simp [waveVectorZ]
  have hk : waveVectorZ ≠ 0 := fun h => by
    simpa [waveVectorZ] using congrFun h 0
  have hTT : IsTransverseTraceless waveVectorZ
      (a • plusPolarization + b • crossPolarization) := by
    rw [isTransverseTraceless_third_axis_iff hk hnull (by simp [waveVectorZ])
      (by simp [waveVectorZ])]
    simp [plusPolarization, crossPolarization]
  refine planeWave_isLinearizedVacuum _ hf (by rwa [minkowskiMatrix_inv]) ?_
  rw [minkowskiMatrix_inv]
  exact hTT.mem_admissible.2

/-- The distance of two bodies whose separation `d` is in the first two directions. -/
theorem segmentLength_waveAlongZ (ε : ℝ) (hd0 : d 0 = 0) (hd3 : d 3 = 0) :
    segmentLength ((waveAlongZ a b f hf).metric ε) q d
      = Real.sqrt (d 1 ^ 2 + d 2 ^ 2
          - ε * f (waveVectorZ ⬝ᵥ q) * (a * (d 1 ^ 2 - d 2 ^ 2) + 2 * b * d 1 * d 2)) := by
  have hphase : ∀ s : ℝ, waveVectorZ ⬝ᵥ (q + s • d) = waveVectorZ ⬝ᵥ q := fun s => by
    have h : waveVectorZ ⬝ᵥ d = 0 := by
      simp [waveVectorZ, dotProduct, Fin.sum_univ_four, hd0, hd3]
    rw [dotProduct_add, dotProduct_smul, h, smul_zero, add_zero]
  have h : ∀ s : ℝ, -(d ⬝ᵥ (((waveAlongZ a b f hf).metric ε).toFun (q + s • d) *ᵥ d))
      = d 1 ^ 2 + d 2 ^ 2
        - ε * f (waveVectorZ ⬝ᵥ q) * (a * (d 1 ^ 2 - d 2 ^ 2) + 2 * b * d 1 * d 2) := fun s => by
    rw [FlatPerturbation.metric_toFun]
    simp only [waveAlongZ_background, waveAlongZ_toFun, hphase]
    set F := f (waveVectorZ ⬝ᵥ q)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, hd0, hd3, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    simp [minkowskiMatrix, metricSign, plusPolarization, crossPolarization]
    ring
  simp only [segmentLength, h, intervalIntegral.integral_const, sub_zero, one_smul]

/-- **The change of a distance** to first order: `δL = -½ ε h_ij d^i d^j / L`, that is,
`δL/L = -½ ε h_ij n^i n^j`. -/
theorem hasDerivAt_segmentLength_waveAlongZ (hd0 : d 0 = 0) (hd3 : d 3 = 0)
    (hd : d 1 ^ 2 + d 2 ^ 2 ≠ 0) :
    HasDerivAt (fun ε => segmentLength ((waveAlongZ a b f hf).metric ε) q d)
      (-(f (waveVectorZ ⬝ᵥ q) * (a * (d 1 ^ 2 - d 2 ^ 2) + 2 * b * d 1 * d 2))
        / (2 * Real.sqrt (d 1 ^ 2 + d 2 ^ 2))) 0 := by
  simp only [segmentLength_waveAlongZ _ hd0 hd3]
  set F := f (waveVectorZ ⬝ᵥ q) with hF
  set Q := a * (d 1 ^ 2 - d 2 ^ 2) + 2 * b * d 1 * d 2 with hQ
  have h : HasDerivAt (fun ε : ℝ => d 1 ^ 2 + d 2 ^ 2 - ε * F * Q) (-(F * Q)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const F).mul_const Q).const_sub
      (d 1 ^ 2 + d 2 ^ 2)
  have h' := h.sqrt (by simpa using hd)
  simpa using h'

/-- An arm of length `L` along the first axis: `δL = -½ ε h₊ f L`. -/
theorem hasDerivAt_length_first_axis {L : ℝ} (hL : 0 < L) :
    HasDerivAt
      (fun ε => segmentLength ((waveAlongZ a b f hf).metric ε) q (Pi.single 1 L))
      (-(a * f (waveVectorZ ⬝ᵥ q) * L) / 2) 0 := by
  have h := hasDerivAt_segmentLength_waveAlongZ (a := a) (b := b) (f := f) (hf := hf) (q := q)
    (d := Pi.single 1 L) (by simp) (by simp) (by simp [hL.ne'])
  refine h.congr_deriv ?_
  have h1 : (Pi.single 1 L : Fin 4 → ℝ) 1 = L := Pi.single_eq_same _ _
  have h2 : (Pi.single 1 L : Fin 4 → ℝ) 2 = 0 := Pi.single_eq_of_ne (by decide) _
  rw [h1, h2, zero_pow two_ne_zero, add_zero, sub_zero, mul_zero, add_zero, Real.sqrt_sq hL.le]
  field_simp

/-- An arm of length `L` along the second axis: `δL = +½ ε h₊ f L`. -/
theorem hasDerivAt_length_second_axis {L : ℝ} (hL : 0 < L) :
    HasDerivAt
      (fun ε => segmentLength ((waveAlongZ a b f hf).metric ε) q (Pi.single 2 L))
      (a * f (waveVectorZ ⬝ᵥ q) * L / 2) 0 := by
  have h := hasDerivAt_segmentLength_waveAlongZ (a := a) (b := b) (f := f) (hf := hf) (q := q)
    (d := Pi.single 2 L) (by simp) (by simp) (by simp [hL.ne'])
  refine h.congr_deriv ?_
  have h1 : (Pi.single 2 L : Fin 4 → ℝ) 1 = 0 := Pi.single_eq_of_ne (by decide) _
  have h2 : (Pi.single 2 L : Fin 4 → ℝ) 2 = L := Pi.single_eq_same _ _
  rw [h1, h2, zero_pow two_ne_zero, zero_add, zero_sub, mul_zero, zero_mul, add_zero,
    Real.sqrt_sq hL.le]
  field_simp

end PhysicsMath.Relativity.GravitationalWaves
