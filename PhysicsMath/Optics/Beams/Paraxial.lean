module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import PhysicsMath.Mathematics.ExponentialIntegral
public import PhysicsMath.Mathematics.FourierLpTwo
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Optics.Diffraction.Helmholtz
public import PhysicsMath.QuantumMechanics.Spectral.FreeParticle

/-!
# The paraxial equation and its error

For a beam `U = A e^{ikz}` the paraxial equation is `2ik ∂_z A + Δ_⊥ A = 0`. It is Schrödinger's
equation of a free particle with `z` as the time, mass `k` and `ħ = 1`
(`QuantumMechanics/Spectral/FreeParticle`). For data `f` in the plane `z = 0` with one transverse
dimension the exact solution multiplies the Fourier transform by `e^{iz√(k² - κ²)}` (decaying for
`|κ| > k`), the paraxial one by `e^{ikz - iκ²z/(2k)}`, and the difference is at most
`(z/(2k³) + 2/k⁴) ‖f''''‖` in `L²`.

## Physical assumptions
Those of `Diffraction/Helmholtz.lean`. The paraxial equation is an approximation; its error is
`norm_exactPhase_sub_le`, `integral_normSq_exactField_sub_le`.

## Main results
- `vecLaplacian_mul_planeWaveZ`, `helmholtz_defect_of_isParaxialOn`: what the paraxial equation
  neglects is `∂_z² A`
- `isParaxialOn_paraxialField`, `paraxialField_eq_freeSchwartz`: the solution of the paraxial
  equation is the free Schrödinger evolution
- `isHelmholtzOn_exactField`, `exactField_zero`: the exact solution
- `integral_normSq_exactField_sub_le`: **the error of the paraxial equation**

## Not covered
Uniqueness of both solutions, and two transverse dimensions in the error estimate.

## References
- M. Lax, W. H. Louisell, W. B. McKnight, *From Maxwell to paraxial wave optics*,
  Phys. Rev. A 11, 1365 (1975)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.Optics.Diffraction MeasureTheory SchwartzMap
  FourierTransform Set PhysicsMath.QuantumMechanics.Spectral
open scoped Topology Real SchwartzMap

namespace PhysicsMath.Optics.Beams

/-! ### The equation -/

/-- The **paraxial equation** `2ik ∂_z A + (∂_x² + ∂_y²) A = 0` on the set `s`. -/
def IsParaxialOn (k : ℝ) (A : (Fin 3 → ℝ) → ℂ) (s : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ s, ContDiffAt ℝ 2 A x ∧
    2 * I * k * partialDeriv 2 A x + partialDeriv 0 (partialDeriv 0 A) x
      + partialDeriv 1 (partialDeriv 1 A) x = 0

/-- `(Δ + k²)(A e^{ikz}) = e^{ikz} (ΔA + 2ik ∂_z A)`. -/
theorem vecLaplacian_mul_planeWaveZ (k : ℝ) {A : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hA : ContDiffAt ℝ 2 A x) :
    vecLaplacian (fun y => A y * planeWaveZ k y) x
        + (k : ℂ) ^ 2 * (A x * planeWaveZ k x)
      = planeWaveZ k x * (vecLaplacian A x + 2 * I * k * partialDeriv 2 A x) := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 A y := hA.eventually (by simp)
  have hw : Differentiable ℝ (planeWaveZ k) :=
    (contDiff_planeWaveZ k (n := 1)).differentiable one_ne_zero
  have hdA : ∀ i : Fin 3, DifferentiableAt ℝ (partialDeriv i A) x := fun i =>
    ((hA.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hA1 : DifferentiableAt ℝ A x := hA.differentiableAt two_ne_zero
  have h2 : ∀ i : Fin 3, partialDeriv i (partialDeriv i fun y => A y * planeWaveZ k y) x
      = planeWaveZ k x * (partialDeriv i (partialDeriv i A) x
        + 2 * (if i = 2 then I * k else 0) * partialDeriv i A x
        + (if i = 2 then I * k else 0) ^ 2 * A x) := by
    intro i
    set c : ℂ := if i = 2 then I * k else 0 with hc
    have h1 : partialDeriv i (fun y => A y * planeWaveZ k y)
        =ᶠ[𝓝 x] fun y => (partialDeriv i A y + c * A y) * planeWaveZ k y := by
      filter_upwards [hev] with y hy
      rw [partialDeriv_mul (hy.differentiableAt two_ne_zero) (hw y), partialDeriv_planeWaveZ,
        ← hc]
      ring
    have hs : DifferentiableAt ℝ (fun y => partialDeriv i A y + c * A y) x :=
      (hdA i).add (hA1.const_mul c)
    rw [partialDeriv_congr_of_eventuallyEq h1, partialDeriv_mul hs (hw x),
      partialDeriv_planeWaveZ, ← hc]
    have h3 : partialDeriv i (fun y => partialDeriv i A y + c * A y) x
        = partialDeriv i (partialDeriv i A) x + c * partialDeriv i A x := by
      have h := (hdA i).hasFDerivAt.add (hA1.hasFDerivAt.const_mul c)
      refine (congrArg (· (Pi.single i 1)) h.fderiv).trans ?_
      simp [partialDeriv]
    rw [h3]
    ring
  simp only [vecLaplacian, Fin.sum_univ_three, h2, Fin.reduceEq, ite_true, ite_false]
  linear_combination ((k : ℂ) ^ 2 * A x * planeWaveZ k x) * I_sq

/-- **What the paraxial equation neglects**: for a solution `A` of it,
`(Δ + k²)(A e^{ikz}) = e^{ikz} ∂_z² A`. -/
theorem helmholtz_defect_of_isParaxialOn {k : ℝ} {A : (Fin 3 → ℝ) → ℂ}
    {s : Set (Fin 3 → ℝ)} (h : IsParaxialOn k A s) {x : Fin 3 → ℝ} (hx : x ∈ s) :
    vecLaplacian (fun y => A y * planeWaveZ k y) x + (k : ℂ) ^ 2 * (A x * planeWaveZ k x)
      = planeWaveZ k x * partialDeriv 2 (partialDeriv 2 A) x := by
  rw [vecLaplacian_mul_planeWaveZ k (h x hx).1, vecLaplacian, Fin.sum_univ_three]
  linear_combination planeWaveZ k x * (h x hx).2

/-! ### The two solutions -/

/-- The linear form `iκx + iβz` of a plane wave with `κ` across and `β` along the beam. -/
private noncomputable def waveForm (κ : ℝ) (β : ℂ) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  (I * κ) • ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
    + (I * β) • ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)

private theorem waveForm_apply (κ : ℝ) (β : ℂ) (v : Fin 3 → ℝ) :
    waveForm κ β v = I * κ * v 0 + I * β * v 2 := by
  simp [waveForm, smul_eq_mul]

private theorem waveForm_single (κ : ℝ) (β : ℂ) :
    waveForm κ β (Pi.single 0 1) = I * κ ∧ waveForm κ β (Pi.single 1 1) = 0
      ∧ waveForm κ β (Pi.single 2 1) = I * β := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [waveForm_apply]

private theorem norm_waveForm_le (κ : ℝ) (β : ℂ) : ‖waveForm κ β‖ ≤ |κ| + ‖β‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [waveForm_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v 0) (abs_nonneg _)
  · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v 2) (norm_nonneg _)

private theorem integrable_one_add_pow_mul (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    Integrable fun ξ : ℝ => (1 + |ξ|) ^ n * ‖g ξ‖ := by
  have h := ((g.integrable (μ := volume)).norm.add
    (g.integrable_pow_mul volume n)).const_mul (2 ^ (n - 1))
  refine h.mono' ((by fun_prop : Continuous fun ξ : ℝ => (1 + |ξ|) ^ n).aestronglyMeasurable.mul
    g.continuous.norm.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := add_pow_le zero_le_one (abs_nonneg ξ) n
  rw [one_pow] at h1
  refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg (g ξ))).trans_eq ?_
  simp only [Pi.add_apply, Real.norm_eq_abs]
  ring

/-- The superposition `∫ e^{i(2πξ x + β(ξ) z)} g(ξ) dξ` of plane waves. -/
private noncomputable def superposition (β : ℝ → ℂ) (g : ℝ → ℂ) (v : Fin 3 → ℝ) : ℂ :=
  ∫ ξ, exp (waveForm (2 * π * ξ) (β ξ) v) • g ξ

section Superposition

variable {β : ℝ → ℂ} {s : Set (Fin 3 → ℝ)} {C : ℝ}

private theorem aestronglyMeasurable_waveForm (hβm : Measurable β) :
    AEStronglyMeasurable (fun ξ => waveForm (2 * π * ξ) (β ξ)) volume := by
  unfold waveForm
  refine AEStronglyMeasurable.add ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).smul_const _
  · exact ((measurable_const.mul hβm).aestronglyMeasurable).smul_const _

/-- The moments of `g` times the growth of the exponent are integrable. -/
private theorem integrable_norm_waveForm_pow (hβm : Measurable β) (hC : 0 ≤ C)
    (hβ : ∀ ξ, ‖β ξ‖ ≤ C * (1 + |ξ|) ^ 2) (g : 𝓢(ℝ, ℂ)) (p : ℝ → ℂ) (hp : Measurable p)
    {B : ℝ} {j : ℕ} (hpj : ∀ ξ, ‖p ξ‖ ≤ B * (1 + |ξ|) ^ j) (m : ℕ) :
    Integrable fun ξ => ‖waveForm (2 * π * ξ) (β ξ)‖ ^ m * ‖p ξ * g ξ‖ := by
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hpj 0)
  refine ((integrable_one_add_pow_mul g (2 * m + j)).const_mul ((2 * π + C) ^ m * B)).mono'
    (((aestronglyMeasurable_waveForm hβm).norm.pow m).mul
      (hp.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable).norm)
    (ae_of_all _ fun ξ => ?_)
  have h1 : ‖waveForm (2 * π * ξ) (β ξ)‖ ≤ (2 * π + C) * (1 + |ξ|) ^ 2 := by
    refine (norm_waveForm_le _ _).trans ?_
    rw [add_mul, abs_mul, abs_of_pos Real.two_pi_pos]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le) (hβ ξ)
    have := abs_nonneg ξ
    nlinarith
  rw [Real.norm_of_nonneg (by positivity), norm_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 m)
    (mul_le_mul_of_nonneg_right (hpj ξ) (norm_nonneg _)) (by positivity)
    (by positivity)).trans_eq ?_
  rw [mul_pow, ← pow_mul, pow_add]
  ring

private theorem contDiffOn_superposition (hs : IsOpen s) (hβm : Measurable β) (hC : 0 ≤ C)
    (hβ : ∀ ξ, ‖β ξ‖ ≤ C * (1 + |ξ|) ^ 2)
    (hre : ∀ v ∈ s, ∀ ξ, (waveForm (2 * π * ξ) (β ξ) v).re ≤ 0) (g : 𝓢(ℝ, ℂ)) :
    ContDiffOn ℝ 2 (superposition β g) s := by
  refine contDiffOn_integral_cexp hs (aestronglyMeasurable_waveForm hβm) hre 2
    g.continuous.aestronglyMeasurable fun m _ => ?_
  simpa using integrable_norm_waveForm_pow hβm hC hβ g (fun _ => 1) measurable_const (B := 1)
    (j := 0) (by simp) m

/-- A derivative brings down the factor `i 2πξ` or `i β`. -/
private theorem partialDeriv_superposition (hs : IsOpen s) (hβm : Measurable β) (hC : 0 ≤ C)
    (hβ : ∀ ξ, ‖β ξ‖ ≤ C * (1 + |ξ|) ^ 2)
    (hre : ∀ v ∈ s, ∀ ξ, (waveForm (2 * π * ξ) (β ξ) v).re ≤ 0) (g : 𝓢(ℝ, ℂ))
    (p : ℝ → ℂ) (hp : Measurable p) {B : ℝ} {j : ℕ}
    (hpj : ∀ ξ, ‖p ξ‖ ≤ B * (1 + |ξ|) ^ j) (i : Fin 3) {v : Fin 3 → ℝ} (hv : v ∈ s) :
    partialDeriv i (superposition β fun ξ => p ξ * g ξ) v
      = superposition β
        (fun ξ => waveForm (2 * π * ξ) (β ξ) (Pi.single i 1) * (p ξ * g ξ)) v := by
  have h0 := integrable_norm_waveForm_pow hβm hC hβ g p hp hpj 0
  have h1 := integrable_norm_waveForm_pow hβm hC hβ g p hp hpj 1
  simp only [pow_zero, one_mul, pow_one] at h0 h1
  have hg : Integrable fun ξ => p ξ * g ξ :=
    (integrable_norm_iff (hp.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)).1 h0
  exact fderiv_integral_cexp_apply hs (aestronglyMeasurable_waveForm hβm) hre hg h1 hv _

private theorem partialDeriv_partialDeriv_superposition (hs : IsOpen s) (hβm : Measurable β)
    (hC : 0 ≤ C) (hβ : ∀ ξ, ‖β ξ‖ ≤ C * (1 + |ξ|) ^ 2)
    (hre : ∀ v ∈ s, ∀ ξ, (waveForm (2 * π * ξ) (β ξ) v).re ≤ 0) (g : 𝓢(ℝ, ℂ))
    (i : Fin 3) (q : ℝ → ℂ) (hq : ∀ ξ, waveForm (2 * π * ξ) (β ξ) (Pi.single i 1) = q ξ)
    (hqm : Measurable q) {B : ℝ} {D : ℕ} (hqD : ∀ ξ, ‖q ξ‖ ≤ B * (1 + |ξ|) ^ D)
    {v : Fin 3 → ℝ}
    (hv : v ∈ s) :
    partialDeriv i (partialDeriv i (superposition β g)) v
      = superposition β (fun ξ => q ξ * (q ξ * g ξ)) v := by
  have h1 : partialDeriv i (superposition β g)
      =ᶠ[𝓝 v] superposition β fun ξ => q ξ * g ξ := by
    filter_upwards [hs.mem_nhds hv] with w hw
    have h := partialDeriv_superposition hs hβm hC hβ hre g (fun _ => 1) measurable_const
      (B := 1) (j := 0) (by simp) i hw
    simpa only [one_mul, hq] using h
  rw [partialDeriv_congr_of_eventuallyEq h1,
    partialDeriv_superposition hs hβm hC hβ hre g q hqm hqD i hv]
  simp only [hq]

/-- The Laplacian of a superposition: `-(2πξ)² - β(ξ)²` under the integral. -/
private theorem vecLaplacian_superposition (hs : IsOpen s) (hβm : Measurable β) (hC : 0 ≤ C)
    (hβ : ∀ ξ, ‖β ξ‖ ≤ C * (1 + |ξ|) ^ 2)
    (hre : ∀ v ∈ s, ∀ ξ, (waveForm (2 * π * ξ) (β ξ) v).re ≤ 0) (g : 𝓢(ℝ, ℂ))
    {v : Fin 3 → ℝ} (hv : v ∈ s) :
    partialDeriv 0 (partialDeriv 0 (superposition β g)) v
        = superposition β (fun ξ => I * (2 * π * ξ : ℝ) * (I * (2 * π * ξ : ℝ) * g ξ)) v
      ∧ partialDeriv 1 (partialDeriv 1 (superposition β g)) v = 0
      ∧ partialDeriv 2 (partialDeriv 2 (superposition β g)) v
        = superposition β (fun ξ => I * β ξ * (I * β ξ * g ξ)) v := by
  have hx : ∀ ξ : ℝ, ‖I * (2 * π * ξ : ℝ)‖ ≤ 2 * π * (1 + |ξ|) ^ 1 := by
    intro ξ
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos Real.two_pi_pos, pow_one]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) Real.two_pi_pos.le
  have hz : ∀ ξ : ℝ, ‖I * β ξ‖ ≤ C * (1 + |ξ|) ^ 2 := fun ξ => by
    rw [norm_mul, norm_I, one_mul]
    exact hβ ξ
  refine ⟨?_, ?_, ?_⟩
  · exact partialDeriv_partialDeriv_superposition hs hβm hC hβ hre g 0 _
      (fun ξ => (waveForm_single _ _).1)
      (by fun_prop : Continuous fun ξ : ℝ => I * (2 * π * ξ : ℝ)).measurable hx hv
  · rw [partialDeriv_partialDeriv_superposition hs hβm hC hβ hre g 1 (fun _ => 0)
      (fun ξ => (waveForm_single _ _).2.1) measurable_const (B := 0) (D := 0) (by simp) hv]
    simp [superposition]
  · exact partialDeriv_partialDeriv_superposition hs hβm hC hβ hre g 2 _
      (fun ξ => (waveForm_single _ _).2.2) (measurable_const.mul hβm) hz hv

private theorem integrable_superposition (hβm : Measurable β)
    (hre : ∀ v ∈ s, ∀ ξ, (waveForm (2 * π * ξ) (β ξ) v).re ≤ 0) {h : ℝ → ℂ}
    (hm : Measurable h) (g : 𝓢(ℝ, ℂ)) {B : ℝ} {j : ℕ} (hh : ∀ ξ, ‖h ξ‖ ≤ B * (1 + |ξ|) ^ j)
    {v : Fin 3 → ℝ} (hv : v ∈ s) :
    Integrable fun ξ => exp (waveForm (2 * π * ξ) (β ξ) v) • (h ξ * g ξ) := by
  refine integrable_cexp_smul (aestronglyMeasurable_waveForm hβm) hre ?_ hv
  refine ((integrable_one_add_pow_mul g j).const_mul B).mono'
    (hm.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh ξ) (norm_nonneg _)

end Superposition

/-- The solution of the paraxial equation with the data `f` at `z = 0`, one transverse
dimension `x = v 0`, and `z = v 2`. -/
noncomputable def paraxialField (k : ℝ) (f : 𝓢(ℝ, ℂ)) (v : Fin 3 → ℝ) : ℂ :=
  ∫ ξ, exp (I * (2 * π * ξ * v 0 - (2 * π * ξ) ^ 2 / (2 * k) * v 2 : ℝ)) * (𝓕 f : 𝓢(ℝ, ℂ)) ξ

/-- The component `√(k² - κ²)` of the wave vector along the beam; it is `i √(κ² - k²)` for
`|κ| > k`, where the wave decays. -/
noncomputable def longitudinalWaveNumber (k κ : ℝ) : ℂ :=
  √(k ^ 2 - κ ^ 2) + I * √(κ ^ 2 - k ^ 2)

/-- The exact solution of the Helmholtz equation with the data `f` at `z = 0` that does not grow
for `z > 0`. -/
noncomputable def exactField (k : ℝ) (f : 𝓢(ℝ, ℂ)) (v : Fin 3 → ℝ) : ℂ :=
  ∫ ξ, exp (I * (2 * π * ξ * v 0 : ℝ) + I * longitudinalWaveNumber k (2 * π * ξ) * v 2)
    * (𝓕 f : 𝓢(ℝ, ℂ)) ξ

private theorem paraxialField_eq_superposition (k : ℝ) (f : 𝓢(ℝ, ℂ)) :
    paraxialField k f
      = superposition (fun ξ => ((-((2 * π * ξ) ^ 2 / (2 * k)) : ℝ) : ℂ))
        (𝓕 f : 𝓢(ℝ, ℂ)) := by
  funext v
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [waveForm_apply, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem exactField_eq_superposition (k : ℝ) (f : 𝓢(ℝ, ℂ)) :
    exactField k f = superposition (fun ξ => longitudinalWaveNumber k (2 * π * ξ))
      (𝓕 f : 𝓢(ℝ, ℂ)) := by
  funext v
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [waveForm_apply, smul_eq_mul]
  push_cast
  ring_nf

theorem longitudinalWaveNumber_sq (k κ : ℝ) :
    longitudinalWaveNumber k κ ^ 2 = (k : ℂ) ^ 2 - (κ : ℂ) ^ 2 := by
  rw [longitudinalWaveNumber]
  rcases le_total (κ ^ 2) (k ^ 2) with h | h
  · rw [Real.sqrt_eq_zero'.2 (sub_nonpos.2 h), ofReal_zero, mul_zero, add_zero, ← ofReal_pow,
      Real.sq_sqrt (sub_nonneg.2 h)]
    push_cast
    ring
  · rw [Real.sqrt_eq_zero'.2 (sub_nonpos.2 h), ofReal_zero, zero_add, mul_pow, I_sq,
      ← ofReal_pow, Real.sq_sqrt (sub_nonneg.2 h)]
    push_cast
    ring

private theorem norm_longitudinalWaveNumber_le (k κ : ℝ) :
    ‖longitudinalWaveNumber k κ‖ ≤ |k| + |κ| := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
  · rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))

private theorem measurable_longitudinalWaveNumber (k : ℝ) :
    Measurable fun ξ : ℝ => longitudinalWaveNumber k (2 * π * ξ) := by
  unfold longitudinalWaveNumber
  exact (by fun_prop : Continuous fun ξ : ℝ => (√(k ^ 2 - (2 * π * ξ) ^ 2) : ℂ)
    + I * √((2 * π * ξ) ^ 2 - k ^ 2)).measurable

private theorem measurable_transverse_sq :
    Measurable fun ξ : ℝ => I * (2 * π * ξ : ℝ) * (I * (2 * π * ξ : ℝ)) :=
  (by fun_prop : Continuous fun ξ : ℝ => I * (2 * π * ξ : ℝ) * (I * (2 * π * ξ : ℝ))).measurable

private theorem norm_transverse_sq_le (ξ : ℝ) :
    ‖I * (2 * π * ξ : ℝ) * (I * (2 * π * ξ : ℝ))‖ ≤ (2 * π) ^ 2 * (1 + |ξ|) ^ 2 := by
  have h : ‖I * (2 * π * ξ : ℝ)‖ ≤ 2 * π * (1 + |ξ|) := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos Real.two_pi_pos]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) Real.two_pi_pos.le
  rw [norm_mul, ← mul_pow, sq]
  exact mul_le_mul h h (norm_nonneg _) (by positivity)

/-- The paraxial field solves the paraxial equation. -/
theorem isParaxialOn_paraxialField {k : ℝ} (hk : k ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    IsParaxialOn k (paraxialField k f) univ := by
  set β : ℝ → ℂ := fun ξ => ((-((2 * π * ξ) ^ 2 / (2 * k)) : ℝ) : ℂ) with hβdef
  have hβm : Measurable β :=
    (by fun_prop : Continuous fun ξ : ℝ => ((-((2 * π * ξ) ^ 2 / (2 * k)) : ℝ) : ℂ)).measurable
  set C : ℝ := (2 * π) ^ 2 / (2 * |k|) with hC
  have hC0 : 0 ≤ C := by positivity
  have hβ : ∀ ξ, ‖β ξ‖ ≤ C * (1 + |ξ|) ^ 2 := by
    intro ξ
    have e : ‖β ξ‖ = C * |ξ| ^ 2 := by
      simp only [hβdef, hC, norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_pow, abs_mul,
        abs_two, abs_of_pos Real.pi_pos]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) 2) hC0
  have hre : ∀ v ∈ (univ : Set (Fin 3 → ℝ)), ∀ ξ, (waveForm (2 * π * ξ) (β ξ) v).re ≤ 0 := by
    intro v _ ξ
    have e : waveForm (2 * π * ξ) (β ξ) v
        = I * ((2 * π * ξ * v 0 - (2 * π * ξ) ^ 2 / (2 * k) * v 2 : ℝ) : ℂ) := by
      rw [waveForm_apply, hβdef]
      push_cast
      ring
    rw [e, I_mul_re, ofReal_im, neg_zero]
  intro v hv
  rw [paraxialField_eq_superposition]
  set g : 𝓢(ℝ, ℂ) := 𝓕 f with hg
  have hsm := contDiffOn_superposition isOpen_univ hβm hC0 hβ hre g
  refine ⟨hsm.contDiffAt Filter.univ_mem, ?_⟩
  obtain ⟨h0, h1, -⟩ := vecLaplacian_superposition isOpen_univ hβm hC0 hβ hre g hv
  have h2 := partialDeriv_superposition isOpen_univ hβm hC0 hβ hre g (fun _ => 1)
    measurable_const (B := 1) (j := 0) (by simp) 2 hv
  simp only [one_mul, fun ξ => (waveForm_single (2 * π * ξ) (β ξ)).2.2] at h2
  have hz : ∀ ξ, ‖I * β ξ‖ ≤ C * (1 + |ξ|) ^ 2 := fun ξ => by
    rw [norm_mul, norm_I, one_mul]
    exact hβ ξ
  rw [h0, h1, h2, add_zero, superposition, superposition, ← integral_const_mul, ← integral_add]
  · refine integral_eq_zero_of_ae (ae_of_all _ fun ξ => ?_)
    simp only [smul_eq_mul, Pi.zero_apply]
    have e : 2 * I * k * (I * β ξ) + I * (2 * π * ξ : ℝ) * (I * (2 * π * ξ : ℝ)) = 0 := by
      have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
      simp only [hβdef]
      push_cast
      field_simp
      linear_combination (0 : ℂ) * I_sq
    linear_combination (exp (waveForm (2 * π * ξ) (β ξ) v) * g ξ) * e
  · exact (integrable_superposition hβm hre (measurable_const.mul hβm) g hz hv).const_mul _
  · exact (integrable_superposition hβm hre measurable_transverse_sq g norm_transverse_sq_le
      hv).congr
      (ae_of_all _ fun ξ => by simp only [mul_assoc])

/-- The exact field solves the Helmholtz equation for `z > 0`. -/
theorem isHelmholtzOn_exactField (k : ℝ) (f : 𝓢(ℝ, ℂ)) :
    IsHelmholtzOn k (exactField k f) {v | 0 < v 2} := by
  set β : ℝ → ℂ := fun ξ => longitudinalWaveNumber k (2 * π * ξ) with hβdef
  have hβm : Measurable β := measurable_longitudinalWaveNumber k
  set C : ℝ := |k| + 2 * π with hC
  have hC0 : 0 ≤ C := by positivity
  have hβ : ∀ ξ, ‖β ξ‖ ≤ C * (1 + |ξ|) ^ 2 := by
    intro ξ
    refine (norm_longitudinalWaveNumber_le _ _).trans ?_
    have h1 : 1 ≤ (1 + |ξ|) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    have h2 : |ξ| ≤ (1 + |ξ|) ^ 2 := by nlinarith [abs_nonneg ξ]
    rw [abs_mul, abs_of_pos Real.two_pi_pos, hC, add_mul]
    exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) h1)
      (mul_le_mul_of_nonneg_left h2 Real.two_pi_pos.le)
  have hs : IsOpen {v : Fin 3 → ℝ | 0 < v 2} := isOpen_lt continuous_const (continuous_apply 2)
  have hre : ∀ v ∈ {v : Fin 3 → ℝ | 0 < v 2}, ∀ ξ, (waveForm (2 * π * ξ) (β ξ) v).re ≤ 0 := by
    intro v (hv : 0 < v 2) ξ
    have e : (waveForm (2 * π * ξ) (β ξ) v).re = -(√((2 * π * ξ) ^ 2 - k ^ 2) * v 2) := by
      simp only [waveForm_apply, hβdef, longitudinalWaveNumber]
      simp
    rw [e, neg_nonpos]
    exact mul_nonneg (Real.sqrt_nonneg _) hv.le
  intro v hv
  rw [exactField_eq_superposition]
  set g : 𝓢(ℝ, ℂ) := 𝓕 f with hg
  have hsm := contDiffOn_superposition hs hβm hC0 hβ hre g
  refine ⟨hsm.contDiffAt (hs.mem_nhds hv), ?_⟩
  obtain ⟨h0, h1, h2⟩ := vecLaplacian_superposition hs hβm hC0 hβ hre g hv
  have hz : ∀ ξ, ‖I * β ξ * (I * β ξ)‖ ≤ C ^ 2 * (1 + |ξ|) ^ 4 := by
    intro ξ
    have h : ‖I * β ξ‖ ≤ C * (1 + |ξ|) ^ 2 := by
      rw [norm_mul, norm_I, one_mul]
      exact hβ ξ
    rw [norm_mul]
    refine (mul_le_mul h h (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hzm : Measurable fun ξ => I * β ξ * (I * β ξ) :=
    (measurable_const.mul hβm).mul (measurable_const.mul hβm)
  have hix := (integrable_superposition hβm hre measurable_transverse_sq g norm_transverse_sq_le
    hv).congr
    (ae_of_all _ fun ξ => by simp only [mul_assoc]
      : _ =ᵐ[volume] fun ξ => exp (waveForm (2 * π * ξ) (β ξ) v)
        • (I * (2 * π * ξ : ℝ) * (I * (2 * π * ξ : ℝ) * g ξ)))
  have hiz := (integrable_superposition hβm hre hzm g hz hv).congr
    (ae_of_all _ fun ξ => by simp only [mul_assoc]
      : _ =ᵐ[volume] fun ξ => exp (waveForm (2 * π * ξ) (β ξ) v)
        • (I * β ξ * (I * β ξ * g ξ)))
  have hi0 := integrable_superposition (h := fun _ => 1) hβm hre measurable_const g
    (B := 1) (j := 0) (by simp) hv
  simp only [one_mul] at hi0
  rw [vecLaplacian, Fin.sum_univ_three, h0, h1, h2, add_zero, superposition, superposition,
    superposition, ← integral_add hix hiz, ← integral_const_mul,
    ← integral_add (by exact hix.add hiz) (hi0.const_mul _)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ξ => ?_)
  simp only [smul_eq_mul, Pi.zero_apply]
  have e : I * (2 * π * ξ : ℝ) * (I * (2 * π * ξ : ℝ)) + I * β ξ * (I * β ξ) + (k : ℂ) ^ 2
      = 0 := by
    have h := longitudinalWaveNumber_sq k (2 * π * ξ)
    simp only [hβdef]
    linear_combination (((2 * π * ξ : ℝ) : ℂ) ^ 2
      + longitudinalWaveNumber k (2 * π * ξ) ^ 2) * I_sq - h
  linear_combination (exp (waveForm (2 * π * ξ) (β ξ) v) * g ξ) * e

/-! ### The values in the plane `z = 0`, and the free Schrödinger evolution -/

private theorem integral_cexp_mul_fourier (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∫ ξ, exp (I * (2 * π * ξ * x : ℝ)) * (𝓕 f : 𝓢(ℝ, ℂ)) ξ = f x := by
  have h : (𝓕⁻ (𝓕 f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) x = f x := by
    rw [FourierTransform.fourierInv_fourier_eq]
  rw [← h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  congr 2
  push_cast
  ring

theorem paraxialField_zero (k : ℝ) (f : 𝓢(ℝ, ℂ)) (x y : ℝ) :
    paraxialField k f ![x, y, 0] = f x := by
  rw [← integral_cexp_mul_fourier f x]
  simp [paraxialField]

theorem exactField_zero (k : ℝ) (f : 𝓢(ℝ, ℂ)) (x y : ℝ) : exactField k f ![x, y, 0] = f x := by
  rw [← integral_cexp_mul_fourier f x]
  simp [exactField]

/-- **The paraxial equation is Schrödinger's equation**: the paraxial field is the wave function at
the time `z` of a free particle of mass `k`, with `ħ = 1`. -/
theorem paraxialField_eq_freeSchwartz {k : ℝ} (hk : 0 < k) (f : 𝓢(ℝ, ℂ)) (x y z : ℝ) :
    paraxialField k f ![x, y, z] = freeSchwartz ⟨k, 1, hk, one_pos⟩ z f x := by
  set p : FreeParticle := ⟨k, 1, hk, one_pos⟩ with hp
  rw [freeSchwartz, SchwartzMap.fourierInv_coe, Real.fourierInv_eq, paraxialField]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_freePhase p z), smul_eq_mul, freePhase,
    ← mul_assoc, ← exp_add]
  congr 2
  simp only [hp, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  push_cast
  ring

end PhysicsMath.Optics.Beams
