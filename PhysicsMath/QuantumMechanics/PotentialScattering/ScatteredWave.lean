module

public import PhysicsMath.Mathematics.FarField
public import PhysicsMath.Mathematics.PathSpeed
public import PhysicsMath.QuantumMechanics.PotentialScattering.LippmannSchwinger

/-!
# The scattered wave: the Helmholtz equation and the scattering amplitude

Outside the support of the potential the solution of the equation of Lippmann and Schwinger
solves `Δψ + k²ψ = 0`, and far away

`ψ(x) = e^{ik n·x} + f(x/|x|) e^{ik|x|}/|x| + O(1/|x|²)`

with the **scattering amplitude** `f(m) = -(1/4π) ∫ e^{-ik m·y} U(y) ψ(y) dy`.

## Physical assumptions
Those of `LippmannSchwinger.lean`.

## Main definitions
- `scatteringAmplitude U k ψ m`

## Main results
- `IsScatteringWave.isHelmholtzOn_scattered`, `IsScatteringWave.isHelmholtzOn`
- `IsScatteringWave.far_field`

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §123
- M. Born, *Zur Quantenmechanik der Stoßvorgänge*, Z. Phys. **37**, 863 (1926)
-/

@[expose] public section

open MeasureTheory Set Metric Filter Complex
open scoped Real Topology ContDiff Convolution

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics Optics.Diffraction

local notation "ℝ³" => (Fin 3 → ℝ)

/-- **The scattering amplitude** `f(m) = -(1/4π) ∫ e^{-ik m·y} U(y) ψ(y) dy` in the
direction `m`. -/
noncomputable def scatteringAmplitude (U : ℝ³ → ℝ) (k : ℝ) (ψ : ℝ³ → ℂ) (m : ℝ³) : ℂ :=
  -(1 / (4 * π) : ℝ) * ∫ y, planeWave (-k) m y * ((U y : ℂ) * ψ y)

variable {U : ℝ³ → ℝ} {k : ℝ} {n : ℝ³} {ψ : ℝ³ → ℂ}

/-! ### The Helmholtz equation outside the potential -/

/-- The Green function cut off near the origin and far away. -/
private noncomputable def cutKernel (k ε R : ℝ) (z : ℝ³) : ℂ :=
  ((Real.smoothTransition ((radiusSq z - ε ^ 2) / ε ^ 2)
    * Real.smoothTransition (R ^ 2 + 1 - radiusSq z) : ℝ) : ℂ) * greenKernel k z

private theorem greenKernel_eq_pointWave (k : ℝ) (z : ℝ³) :
    greenKernel k z = ((4 * π)⁻¹ : ℝ) * pointWave k z := by
  rw [greenKernel, pointWave, newtonKernel]
  push_cast
  ring

private theorem contDiff_cutKernel (k : ℝ) {ε R : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (cutKernel k ε R) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hr : ContDiff ℝ 2 fun z : ℝ³ => radiusSq z := contDiff_radiusSq
  by_cases hz : radiusSq z < ε ^ 2
  · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hr.continuous.continuousAt.eventually_lt_const hz] with w hw
    have h0 : Real.smoothTransition ((radiusSq w - ε ^ 2) / ε ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hw.le) (sq_nonneg ε))
    simp [cutKernel, h0]
  have hz0 : z ≠ 0 := fun h => by
    have : radiusSq (0 : ℝ³) = 0 := by simp [radiusSq]
    rw [h, this] at hz
    exact hz (pow_pos hε 2)
  have h1 : ContDiffAt ℝ 2 (fun w => ((Real.smoothTransition ((radiusSq w - ε ^ 2) / ε ^ 2)
      * Real.smoothTransition (R ^ 2 + 1 - radiusSq w) : ℝ) : ℂ)) z :=
    (ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp ((hr.sub contDiff_const).div_const _)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub hr)))).contDiffAt
  have h2 : ContDiffAt ℝ 2 (greenKernel k) z := by
    have e : greenKernel k = fun w => (((4 * π)⁻¹ : ℝ) : ℂ) * pointWave k w :=
      funext (greenKernel_eq_pointWave k)
    rw [e]
    exact contDiffAt_const.mul (contDiffAt_pointWave k hz0)
  exact h1.mul h2

private theorem hasCompactSupport_cutKernel (k ε R : ℝ) : HasCompactSupport (cutKernel k ε R) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ³) (√(R ^ 2 + 1))) fun z hz => ?_
  rw [mem_closedBall_zero_iff, not_le] at hz
  have h1 : R ^ 2 + 1 < radiusSq z := by
    have h2 := hz.trans_le (norm_le_radius z)
    rw [radius] at h2
    exact (Real.sqrt_lt_sqrt_iff (by positivity)).1 h2
  have h0 : Real.smoothTransition (R ^ 2 + 1 - radiusSq z) = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h1.le)
  simp [cutKernel, h0]

/-- The cut kernel is the Green function between the two cuts, and solves the Helmholtz equation
there. -/
private theorem vecLaplacian_cutKernel {ε R : ℝ} (hε : 0 < ε) {z : ℝ³}
    (h1 : 2 * ε ^ 2 < radiusSq z) (h2 : radiusSq z < R ^ 2) :
    cutKernel k ε R z = greenKernel k z
      ∧ vecLaplacian (cutKernel k ε R) z = -(k : ℂ) ^ 2 * greenKernel k z := by
  have hr : ContDiff ℝ 2 fun z : ℝ³ => radiusSq z := contDiff_radiusSq
  have eq : ∀ w : ℝ³, 2 * ε ^ 2 < radiusSq w → radiusSq w < R ^ 2 →
      cutKernel k ε R w = greenKernel k w := fun w w1 w2 => by
    have a1 : Real.smoothTransition ((radiusSq w - ε ^ 2) / ε ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (pow_pos hε 2)).2 (by linarith))
    have a2 : Real.smoothTransition (R ^ 2 + 1 - radiusSq w) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp [cutKernel, a1, a2]
  have hz0 : z ≠ 0 := fun h => by
    have : radiusSq (0 : ℝ³) = 0 := by simp [radiusSq]
    rw [h, this] at h1
    exact not_lt.2 (by positivity) h1
  refine ⟨eq z h1 h2, ?_⟩
  have e : cutKernel k ε R =ᶠ[𝓝 z] fun w => (((4 * π)⁻¹ : ℝ) : ℂ) * pointWave k w := by
    filter_upwards [hr.continuous.continuousAt.eventually_const_lt h1,
      hr.continuous.continuousAt.eventually_lt_const h2] with w w1 w2
    rw [eq w w1 w2, greenKernel_eq_pointWave]
  rw [vecLaplacian_congr_of_eventuallyEq e, greenKernel_eq_pointWave]
  have h := ((isHelmholtzOn_pointWave k).const_mul (((4 * π)⁻¹ : ℝ) : ℂ) z hz0).2
  linear_combination h

private theorem partialDeriv_convolution_left {f h : ℝ³ → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) (hh : LocallyIntegrable h) (i : Fin 3) :
    partialDeriv i (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h)
      = partialDeriv i f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h := by
  funext x
  have d := hfs.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℂ) (μ := volume) hf hh x
  have hex : ConvolutionExistsAt (fderiv ℝ f) h x
      ((ContinuousLinearMap.mul ℝ ℂ).precompL ℝ³) volume :=
    (hfs.fderiv ℝ).convolutionExists_left _ (hf.continuous_fderiv one_ne_zero) hh x
  rw [partialDeriv, d.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex,
    convolution_def]
  rfl

/-- **Outside the potential** the scattered wave solves the Helmholtz equation. -/
theorem IsScatteringWave.isHelmholtzOn_scattered (h : IsScatteringWave U k n ψ)
    (hU : Continuous U) (hs : HasCompactSupport U) :
    IsHelmholtzOn k (fun x => ψ x - planeWave k n x) (tsupport U)ᶜ := by
  intro x₀ hx₀
  set g : ℝ³ → ℂ := fun y => (U y : ℂ) * ψ y with hg
  have hgc : Continuous g := continuous_source hU h.continuous
  have hgs : HasCompactSupport g := hasCompactSupport_source hs ψ
  have hgi : LocallyIntegrable g := hgc.locallyIntegrable
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport U).isOpen_compl x₀ hx₀
  obtain ⟨M, hM⟩ := hs.isCompact.isBounded.subset_closedBall x₀
  set ε := δ / 8 with hε
  set R := 2 * (δ + |M|) + 1 with hR
  have hε0 : 0 < ε := div_pos hδ (by norm_num)
  have near : ∀ x ∈ ball x₀ (δ / 2), ∀ y, g y ≠ 0 →
      2 * ε ^ 2 < radiusSq (x - y) ∧ radiusSq (x - y) < R ^ 2 := by
    intro x hx y hy
    have hyU : y ∈ tsupport U := by
      refine subset_tsupport _ fun h0 => hy ?_
      simp [hg, h0]
    have h1 : δ ≤ ‖y - x₀‖ := by
      by_contra h1
      rw [not_le, ← dist_eq_norm] at h1
      exact hball (mem_ball.2 h1) hyU
    have h2 : ‖y - x₀‖ ≤ |M| := by
      rw [← dist_eq_norm]
      exact (mem_closedBall.1 (hM hyU)).trans (le_abs_self M)
    have h3 : ‖x - x₀‖ < δ / 2 := by
      rw [← dist_eq_norm]
      exact mem_ball.1 hx
    have e : y - x₀ = (x - x₀) - (x - y) := by abel
    have h4 : δ / 2 < ‖x - y‖ := by
      have := norm_sub_le (x - x₀) (x - y)
      rw [← e] at this
      linarith
    have h5 : ‖x - y‖ ≤ δ / 2 + |M| := by
      have e' : x - y = (x - x₀) - (y - x₀) := by abel
      rw [e']
      exact (norm_sub_le _ _).trans (add_le_add h3.le h2)
    rw [← radius_sq]
    have low : δ / 2 < radius (x - y) := h4.trans_le (norm_le_radius _)
    have high : radius (x - y) ≤ 2 * ‖x - y‖ := by
      refine (radius_le_mul_norm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hM0 := abs_nonneg M
    constructor
    · refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) low.le 2)
      rw [hε]
      nlinarith [pow_pos hδ 2]
    · refine pow_lt_pow_left₀ ?_ (radius_nonneg _) two_ne_zero
      rw [hR]
      linarith
  set V := cutKernel k ε R ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g with hV
  have hcut := contDiff_cutKernel k (R := R) hε0
  have hcuts := hasCompactSupport_cutKernel k ε R
  have eV : ∀ x ∈ ball x₀ (δ / 2), ψ x - planeWave k n x = -V x := by
    intro x hx
    rw [h.equation x, sub_sub_cancel_left, hV, convolution_def]
    congr 1
    rw [← integral_sub_left_eq_self (fun t => (ContinuousLinearMap.mul ℝ ℂ) (cutKernel k ε R t)
      (g (x - t))) volume x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.mul_apply', sub_sub_cancel]
    change greenKernel k (x - y) * g y = cutKernel k ε R (x - y) * g y
    by_cases hy : g y = 0
    · rw [hy, mul_zero, mul_zero]
    have m := near x hx y hy
    rw [(vecLaplacian_cutKernel (k := k) hε0 m.1 m.2).1]
  have hVc : ContDiff ℝ 2 V := hcuts.contDiff_convolution_left _ hcut hgi
  have heq : (fun x => ψ x - planeWave k n x) =ᶠ[𝓝 x₀] fun x => -V x := by
    filter_upwards [ball_mem_nhds x₀ (half_pos hδ)] with x hx using eV x hx
  refine ⟨hVc.contDiffAt.neg.congr_of_eventuallyEq heq, ?_⟩
  have lapV : vecLaplacian V x₀ = -(k : ℂ) ^ 2 * V x₀ := by
    have d : ∀ i, partialDeriv i (partialDeriv i V)
        = partialDeriv i (partialDeriv i (cutKernel k ε R))
          ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g := by
      intro i
      rw [hV, partialDeriv_convolution_left (hcut.of_le one_le_two) hcuts hgi,
        partialDeriv_convolution_left (contDiff_partialDeriv (n := 1) hcut)
          (hasCompactSupport_partialDeriv hcuts) hgi]
    have hex : ∀ i : Fin 3, Integrable fun t =>
        partialDeriv i (partialDeriv i (cutKernel k ε R)) t * g (x₀ - t) := fun i =>
      (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hcuts)
        ).convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ)
        (continuous_partialDeriv (contDiff_partialDeriv (n := 1) hcut)) hgi x₀
    rw [vecLaplacian]
    simp only [d, convolution_def, ContinuousLinearMap.mul_apply']
    rw [← integral_finsetSum _ fun i _ => hex i, hV, convolution_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [ContinuousLinearMap.mul_apply']
    rw [← Finset.sum_mul]
    by_cases ht : g (x₀ - t) = 0
    · rw [ht, mul_zero, mul_zero, mul_zero]
    have m := near x₀ (mem_ball_self (half_pos hδ)) (x₀ - t) ht
    rw [sub_sub_cancel] at m
    have e := vecLaplacian_cutKernel (k := k) hε0 m.1 m.2
    rw [← vecLaplacian, e.2, e.1, mul_assoc]
  have e1 : vecLaplacian (fun x => ψ x - planeWave k n x) x₀ = -vecLaplacian V x₀ := by
    rw [vecLaplacian_congr_of_eventuallyEq heq]
    have := vecLaplacian_clm_comp (-ContinuousLinearMap.id ℝ ℂ) (f := V) (x := x₀) hVc.contDiffAt
    simpa using this
  simp only [e1, lapV, eV x₀ (mem_ball_self (half_pos hδ))]
  ring

/-- The plane wave of a unit vector solves the Helmholtz equation. -/
theorem isHelmholtzOn_planeWave (k : ℝ) {n : ℝ³} (hn : n ⬝ᵥ n = 1) :
    IsHelmholtzOn k (planeWave k n) univ := by
  intro x _
  have hc : ContDiff ℝ 2 (planeWave k n) := by
    have h1 : ContDiff ℝ 2 fun x : ℝ³ => n ⬝ᵥ x := by
      unfold dotProduct
      exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply _ _ i)
    exact (contDiff_const.mul (ofRealCLM.contDiff.comp h1)).cexp
  refine ⟨hc.contDiffAt, ?_⟩
  have first : ∀ i : Fin 3, partialDeriv i (planeWave k n)
      = fun x => (I * k * n i) * planeWave k n x := by
    intro i
    funext x
    have h1 := hasDerivAt_line_partialDeriv (f := planeWave k n) (x := x) (i := i) (t := 0)
      (hc.differentiable two_ne_zero _)
    rw [zero_smul, add_zero] at h1
    refine h1.unique ?_
    have e : (fun s : ℝ => planeWave k n (x + s • Pi.single i 1))
        = fun s : ℝ => exp (I * k * ((n ⬝ᵥ x : ℝ) + (s : ℂ) * n i)) := by
      funext s
      rw [planeWave, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul]
      push_cast
      ring_nf
    rw [e]
    have d := (((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (n i : ℂ)).const_add
      ((n ⬝ᵥ x : ℝ) : ℂ)).const_mul (I * k)).cexp
    refine d.congr_deriv ?_
    simp [planeWave]
    ring
  have second : ∀ i : Fin 3, partialDeriv i (partialDeriv i (planeWave k n)) x
      = -(k : ℂ) ^ 2 * planeWave k n x * ((n i * n i : ℝ) : ℂ) := by
    intro i
    have h1 : partialDeriv i (fun x => (I * k * n i) * planeWave k n x) x
        = (I * k * n i) * partialDeriv i (planeWave k n) x := by
      have hd := (hc.differentiable two_ne_zero x).hasFDerivAt.const_mul (I * k * n i)
      rw [partialDeriv, hd.fderiv]
      rfl
    rw [first i, h1, first i]
    push_cast
    linear_combination (k : ℂ) ^ 2 * (n i : ℂ) ^ 2 * planeWave k n x * I_sq
  have hsum : ∑ i, n i * n i = 1 := hn
  rw [vecLaplacian]
  simp only [second, ← Finset.mul_sum, ← ofReal_sum, hsum, ofReal_one, mul_one]
  ring

/-- **The Helmholtz equation** `Δψ + k²ψ = 0` outside the potential. -/
theorem IsScatteringWave.isHelmholtzOn (h : IsScatteringWave U k n ψ) (hU : Continuous U)
    (hs : HasCompactSupport U) (hn : n ⬝ᵥ n = 1) : IsHelmholtzOn k ψ (tsupport U)ᶜ := by
  have h1 := h.isHelmholtzOn_scattered hU hs
  have h2 := (isHelmholtzOn_planeWave k hn).const_mul (-1)
  have e : (fun x => (fun x => ψ x - planeWave k n x) x - -1 * planeWave k n x) = ψ := by
    funext x
    ring
  rw [← e]
  exact h1.sub (h2.mono (subset_univ _))

/-! ### The wave far away -/

private theorem abs_radius_sub_le {s y : ℝ³} (hs : radius s = 1) {R b : ℝ} (hy : radius y ≤ b)
    (hR : 2 * b ≤ R) (hR0 : 0 < R) : |radius (R • s - y) - (R - s ⬝ᵥ y)| ≤ b ^ 2 / R := by
  have hsq := radiusSq_smul_sub hs R y
  have hy0 := radius_nonneg y
  have hsy : |s ⬝ᵥ y| ≤ radius y := by
    have := abs_dotProduct_le_radius_mul s y
    rwa [hs, one_mul] at this
  have hsy' := abs_le.1 hsy
  have hr := abs_le.1 (abs_radius_smul_sub_sub_le hs hR0.le y)
  have hden : R ≤ radius (R • s - y) + (R - s ⬝ᵥ y) := by linarith [hr.1, hsy'.2]
  have key : (radius (R • s - y) - (R - s ⬝ᵥ y)) * (radius (R • s - y) + (R - s ⬝ᵥ y))
      = radius y ^ 2 - (s ⬝ᵥ y) ^ 2 := by
    have h1 : radius y ^ 2 = radiusSq y := radius_sq y
    linear_combination hsq - h1
  have hnum : |radius y ^ 2 - (s ⬝ᵥ y) ^ 2| ≤ b ^ 2 := by
    have h1 : (s ⬝ᵥ y) ^ 2 ≤ radius y ^ 2 := by
      rw [← sq_abs (s ⬝ᵥ y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsy 2
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ hy0 hy 2)
  have hpos : 0 < radius (R • s - y) + (R - s ⬝ᵥ y) := hR0.trans_le hden
  rw [le_div_iff₀ hR0]
  refine le_trans (mul_le_mul_of_nonneg_left hden (abs_nonneg _)) ?_
  rw [← abs_of_pos hpos, ← abs_mul, key]
  exact hnum

/-- The expansion of the Green function far away. -/
private theorem norm_greenKernel_sub_le {s y : ℝ³} (hs : radius s = 1) {R b : ℝ}
    (hy : radius y ≤ b) (hR : 2 * b ≤ R) (hR0 : 0 < R) (k : ℝ) :
    ‖greenKernel k (R • s - y)
        - ((4 * π)⁻¹ : ℝ) * (exp (I * k * R) / R * planeWave (-k) s y)‖
      ≤ (4 * π)⁻¹ * ((2 * b + |k| * b ^ 2) / R ^ 2) := by
  have hy0 := radius_nonneg y
  have hb : 0 ≤ b := hy0.trans hy
  set r := radius (R • s - y) with hr
  have h1 := abs_le.1 (abs_radius_smul_sub_sub_le hs hR0.le y)
  rw [← hr] at h1
  have hrR : R / 2 ≤ r := by linarith [h1.1]
  have hr0 : 0 < r := (half_pos hR0).trans_le hrR
  set t := R - s ⬝ᵥ y with ht
  have e1 : greenKernel k (R • s - y)
      = ((4 * π)⁻¹ : ℝ) * (exp (((k * r : ℝ) : ℂ) * I) * ((r⁻¹ : ℝ) : ℂ)) := by
    rw [greenKernel, newtonKernel, ← hr,
      show I * (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) * I by push_cast; ring]
    push_cast
    ring
  have e2 : exp (I * k * R) / R * planeWave (-k) s y
      = exp (((k * t : ℝ) : ℂ) * I) * ((R⁻¹ : ℝ) : ℂ) := by
    rw [planeWave, div_mul_eq_mul_div, ← exp_add, div_eq_mul_inv, ofReal_inv]
    congr 2
    rw [ht]
    push_cast
    ring
  rw [e1, e2, ← mul_sub, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (4 * π)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have split : exp (((k * r : ℝ) : ℂ) * I) * ((r⁻¹ : ℝ) : ℂ)
        - exp (((k * t : ℝ) : ℂ) * I) * ((R⁻¹ : ℝ) : ℂ)
      = exp (((k * r : ℝ) : ℂ) * I) * ((r⁻¹ - R⁻¹ : ℝ) : ℂ)
        + (exp (((k * r : ℝ) : ℂ) * I) - exp (((k * t : ℝ) : ℂ) * I)) * ((R⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [split]
  have n1 : ‖exp (((k * r : ℝ) : ℂ) * I) * ((r⁻¹ - R⁻¹ : ℝ) : ℂ)‖ ≤ 2 * b / R ^ 2 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      inv_sub_inv hr0.ne' hR0.ne', abs_div, abs_of_pos (mul_pos hr0 hR0),
      div_le_div_iff₀ (mul_pos hr0 hR0) (pow_pos hR0 2)]
    have h2 : |R - r| ≤ b := by
      rw [abs_sub_comm]
      exact (abs_radius_smul_sub_sub_le hs hR0.le y).trans hy
    calc |R - r| * R ^ 2 ≤ b * R ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg R)
      _ = 2 * b * (R / 2 * R) := by ring
      _ ≤ 2 * b * (r * R) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrR hR0.le) (by positivity)
  have n2 : ‖(exp (((k * r : ℝ) : ℂ) * I) - exp (((k * t : ℝ) : ℂ) * I)) * ((R⁻¹ : ℝ) : ℂ)‖
      ≤ |k| * b ^ 2 / R ^ 2 := by
    have h2 : ‖exp (((k * r : ℝ) : ℂ) * I) - exp (((k * t : ℝ) : ℂ) * I)‖ ≤ |k * r - k * t| := by
      have e : exp (((k * r : ℝ) : ℂ) * I) - exp (((k * t : ℝ) : ℂ) * I)
          = exp (((k * t : ℝ) : ℂ) * I) * (exp (I * ((k * r - k * t : ℝ) : ℂ)) - 1) := by
        rw [mul_sub (exp _), mul_one, ← exp_add]
        congr 2
        push_cast
        ring
      rw [e, norm_mul, norm_exp_ofReal_mul_I, one_mul]
      exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := k * r - k * t)).trans_eq
        (Real.norm_eq_abs _)
    have h3 : |r - t| ≤ b ^ 2 / R := abs_radius_sub_le hs hy hR hR0
    rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.2 hR0.le)]
    refine (mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hR0.le)).trans ?_
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (abs_nonneg k))
      (inv_nonneg.2 hR0.le)).trans_eq ?_
    field_simp
  refine (norm_add_le _ _).trans ((add_le_add n1 n2).trans_eq ?_)
  ring

/-- **The wave far away** is the plane wave and an outgoing spherical wave with the amplitude
`f`: `ψ(x) = e^{ik n·x} + f(x/|x|) e^{ik|x|}/|x| + O(1/|x|²)`. -/
theorem IsScatteringWave.far_field (h : IsScatteringWave U k n ψ) (hU : Continuous U)
    (hs : HasCompactSupport U) :
    ∃ C R₀ : ℝ, ∀ x : ℝ³, R₀ ≤ radius x →
      ‖ψ x - planeWave k n x - scatteringAmplitude U k ψ ((radius x)⁻¹ • x)
          * (exp (I * k * radius x) / radius x)‖ ≤ C / radius x ^ 2 := by
  set g : ℝ³ → ℂ := fun y => (U y : ℂ) * ψ y with hg
  have hgc : Continuous g := continuous_source hU h.continuous
  have hgs : HasCompactSupport g := hasCompactSupport_source hs ψ
  have hgn : Integrable fun y => ‖g y‖ := (hgc.integrable_of_hasCompactSupport hgs).norm
  obtain ⟨b, hb⟩ := hs.isCompact.exists_bound_of_continuousOn
    (f := fun y : ℝ³ => radius y) continuous_radius.continuousOn
  refine ⟨(4 * π)⁻¹ * (2 * |b| + |k| * |b| ^ 2) * ∫ y, ‖g y‖, max (2 * |b|) 1,
    fun x hx => ?_⟩
  set R := radius x with hR
  have hR0 : 0 < R := zero_lt_one.trans_le ((le_max_right _ _).trans hx)
  set s := R⁻¹ • x with hsx
  have hs1 : radius s = 1 := by
    rw [hsx, radius_smul, abs_of_pos (inv_pos.2 hR0), ← hR, inv_mul_cancel₀ hR0.ne']
  have ex : R • s = x := by rw [hsx, smul_inv_smul₀ hR0.ne']
  have i1 : Integrable fun y => greenKernel k (x - y) * g y :=
    integrable_greenKernel_mul k hgc hgs x
  have i2 : Integrable fun y => ((4 * π)⁻¹ : ℝ)
      * (exp (I * k * R) / R * planeWave (-k) s y) * g y := by
    have hc : Continuous fun y => ((4 * π)⁻¹ : ℝ)
        * (exp (I * k * R) / R * planeWave (-k) s y) * g y :=
      (continuous_const.mul (continuous_const.mul (continuous_planeWave (-k) s))).mul hgc
    exact hc.integrable_of_hasCompactSupport hgs.mul_left
  have e : ψ x - planeWave k n x - scatteringAmplitude U k ψ s * (exp (I * k * R) / R)
      = -∫ y, (greenKernel k (x - y) - ((4 * π)⁻¹ : ℝ)
          * (exp (I * k * R) / R * planeWave (-k) s y)) * g y := by
    have e2 : ∫ y, ((4 * π)⁻¹ : ℝ) * (exp (I * k * R) / R * planeWave (-k) s y) * g y
        = -(scatteringAmplitude U k ψ s * (exp (I * k * R) / R)) := by
      have : ∀ y, ((4 * π)⁻¹ : ℝ) * (exp (I * k * R) / R * planeWave (-k) s y) * g y
          = (((4 * π)⁻¹ : ℝ) * (exp (I * k * R) / R)) * (planeWave (-k) s y * g y) :=
        fun y => by ring
      simp only [this, integral_const_mul]
      rw [scatteringAmplitude, hg, one_div]
      ring
    simp only [sub_mul]
    rw [integral_sub i1 i2, e2, h.equation x]
    ring
  rw [e, norm_neg]
  have bound : ∀ y, ‖(greenKernel k (x - y) - ((4 * π)⁻¹ : ℝ)
        * (exp (I * k * R) / R * planeWave (-k) s y)) * g y‖
      ≤ (4 * π)⁻¹ * ((2 * |b| + |k| * |b| ^ 2) / R ^ 2) * ‖g y‖ := by
    intro y
    rw [norm_mul]
    by_cases hy : g y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hyU : y ∈ tsupport U := by
      refine subset_tsupport _ fun h0 => hy ?_
      simp [hg, h0]
    have hyb : radius y ≤ |b| := by
      refine le_trans ?_ (le_abs_self b)
      exact (le_abs_self _).trans (hb y hyU)
    rw [← ex]
    exact norm_greenKernel_sub_le hs1 hyb ((le_max_left _ _).trans hx) hR0 k
  refine (norm_integral_le_of_norm_le (hgn.const_mul _) (Eventually.of_forall bound)).trans_eq ?_
  rw [integral_const_mul]
  ring

end PhysicsMath.QuantumMechanics.PotentialScattering
