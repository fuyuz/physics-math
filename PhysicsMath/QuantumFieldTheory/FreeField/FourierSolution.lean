module

public import PhysicsMath.Mathematics.PhaseIntegral
public import PhysicsMath.QuantumFieldTheory.FreeField.KleinGordon
public import PhysicsMath.QuantumFieldTheory.FreeField.OneParticle

/-!
# The Fourier solution of the Klein–Gordon equation

The solution with the initial data `u = 0`, `∂ₜu = h` as a superposition of plane waves. With the
finite speed of propagation it gives the locality of the field.

## Physical assumptions
- None beyond the Klein–Gordon equation with a mass `m > 0`.

## Main definitions
- `kgSolution m h`

## Main results
- `solvesKleinGordon_kgSolution`, `kgSolution_zero`, `deriv_kgSolution_zero`
- `ofReal_kgSolution`: `u(t, x) = ∫ sin(ωt)/ω · ĥ(ξ) e^{2πi ξ·x} dξ`

## References
- W. Gordon, *Der Comptoneffekt nach der Schrödingerschen Theorie*, Z. Phys. **40**, 117 (1926)
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric FourierTransform SchwartzMap PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate Real ContDiff Topology Laplacian

namespace PhysicsMath.QuantumFieldTheory.FreeField

variable {d : ℕ} {m : ℝ}

/-! ### The solution with initial data `u = 0`, `∂ₜu = h` -/

/-- The wave covector `(σ ω(ξ), 2π ξ)` of a plane wave. -/
def waveCovector (m σ : ℝ) (ξ : Space d) : (ℝ × Space d) →L[ℝ] ℝ :=
  (σ * freq m ξ) • ContinuousLinearMap.fst ℝ ℝ (Space d)
    + (2 * π) • (innerSL ℝ ξ ∘L ContinuousLinearMap.snd ℝ ℝ (Space d))

theorem waveCovector_apply (m σ : ℝ) (ξ : Space d) (p : ℝ × Space d) :
    waveCovector m σ ξ p = σ * freq m ξ * p.1 + 2 * π * ⟪ξ, p.2⟫_ℝ := by
  simp [waveCovector]

/-- The amplitude `ĥ / ω`. -/
def waveAmplitude (m : ℝ) (h : TestFunction d) (ξ : Space d) : ℂ :=
  testFourier h ξ / (freq m ξ : ℂ)

/-- The superposition of the plane waves with positive (`σ = 1`) or negative (`σ = -1`)
frequency. -/
def planeWaves (m σ : ℝ) (h : TestFunction d) : ℝ × Space d → ℂ :=
  phaseIntegral volume (waveCovector m σ) (waveAmplitude m h)

theorem norm_waveCovector_le (hm : 0 < m) {σ : ℝ} (hσ : |σ| = 1) (ξ : Space d) :
    ‖waveCovector m σ ξ‖ ≤ m + 4 * π * ‖ξ‖ := by
  have h1 : ‖waveCovector m σ ξ‖ ≤ freq m ξ + 2 * π * ‖ξ‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos (freq_pos hm ξ)]
      exact mul_le_of_le_one_right (freq_pos hm ξ).le (ContinuousLinearMap.norm_fst_le _ _ _)
    · rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)
  have h2 := freq_le m ξ
  rw [abs_of_pos hm] at h2
  linarith

theorem continuous_waveCovector (m σ : ℝ) : Continuous (waveCovector (d := d) m σ) := by
  have h1 : Continuous fun ξ : Space d => innerSL ℝ ξ ∘L ContinuousLinearMap.snd ℝ ℝ (Space d) :=
    (innerSL ℝ).continuous.clm_comp continuous_const
  have hc := continuous_freq (d := d) m
  unfold waveCovector
  fun_prop

/-- An amplitude that is bounded by a multiple of a Schwartz function has integrable moments with
respect to the wave covectors. -/
theorem hasIntegrableMoments_waveCovector (hm : 0 < m) {σ : ℝ} (hσ : |σ| = 1) {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Space d → E} (ha : Continuous a) (G : 𝓢(Space d, F)) {C : ℝ}
    (hab : ∀ ξ, ‖a ξ‖ ≤ C * ‖G ξ‖) :
    HasIntegrableMoments volume (waveCovector m σ) a := by
  have hk := continuous_waveCovector (d := d) m σ
  refine ⟨hk.aestronglyMeasurable, ha.aestronglyMeasurable, fun n => ?_⟩
  have hint : Integrable fun ξ : Space d => 2 ^ (n - 1) * |C|
      * (m ^ n * (‖ξ‖ ^ 0 * ‖G ξ‖) + (4 * π) ^ n * (‖ξ‖ ^ n * ‖G ξ‖)) :=
    (((G.integrable_pow_mul volume 0).const_mul _).add
      ((G.integrable_pow_mul volume n).const_mul _)).const_mul _
  refine hint.mono' ((hk.norm.pow n).mul ha.norm).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  have h4π : 0 ≤ 4 * π * ‖ξ‖ := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  have h1 : ‖waveCovector m σ ξ‖ ^ n ≤ 2 ^ (n - 1) * (m ^ n + (4 * π * ‖ξ‖) ^ n) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_waveCovector_le hm hσ ξ) n).trans
      (add_pow_le hm.le h4π n)
  refine (mul_le_mul h1 ((hab ξ).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow (4 * π)]
  ring

theorem hasIntegrableMoments_wave (hm : 0 < m) {σ : ℝ} (hσ : |σ| = 1) (h : TestFunction d) :
    HasIntegrableMoments volume (waveCovector m σ) (waveAmplitude (d := d) m h) := by
  have ha : Continuous (waveAmplitude (d := d) m h) :=
    (testFourier h).continuous.div (Complex.continuous_ofReal.comp (continuous_freq m)) fun ξ =>
      Complex.ofReal_ne_zero.2 (freq_pos hm ξ).ne'
  refine hasIntegrableMoments_waveCovector hm hσ ha (testFourier h) (C := m⁻¹) fun ξ => ?_
  rw [waveAmplitude, norm_div, Complex.norm_real, Real.norm_of_nonneg (freq_pos hm ξ).le,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hm (le_freq m ξ)

/-- The **solution** of the Klein–Gordon equation with `u = 0`, `∂ₜu = h` at `t = 0`. -/
def kgSolution (m : ℝ) (h : TestFunction d) (t : ℝ) (x : Space d) : ℝ :=
  ((planeWaves m 1 h (t, x) - planeWaves m (-1) h (t, x)) / (2 * Complex.I)).re

/-- The real part of `z / 2i`, as a linear map. -/
def halfImag : ℂ →L[ℝ] ℝ := Complex.reCLM ∘L
  ((2 * Complex.I)⁻¹ • ContinuousLinearMap.id ℝ ℂ)

theorem halfImag_apply (z : ℂ) : halfImag z = (z / (2 * Complex.I)).re := by
  simp [halfImag, div_eq_inv_mul]

theorem kgSolution_eq (m : ℝ) (h : TestFunction d) :
    (fun p : ℝ × Space d => kgSolution m h p.1 p.2)
      = fun p => halfImag (planeWaves m 1 h p - planeWaves m (-1) h p) := by
  funext p
  rw [halfImag_apply, kgSolution]

theorem contDiff_kgSolution (hm : 0 < m) (h : TestFunction d) :
    ContDiff ℝ 2 fun p : ℝ × Space d => kgSolution m h p.1 p.2 := by
  rw [kgSolution_eq]
  exact halfImag.contDiff.comp
    ((contDiff_phaseIntegral (hasIntegrableMoments_wave hm abs_one h) 2).sub
      (contDiff_phaseIntegral (hasIntegrableMoments_wave hm (by rw [abs_neg, abs_one]) h) 2))

/-- The amplitude of a directional derivative of a superposition of plane waves. -/
def waveDeriv (m σ : ℝ) (v : ℝ × Space d) (c : Space d → ℂ) (ξ : Space d) : ℂ :=
  (((waveCovector m σ ξ v : ℝ) : ℂ) * Complex.I) • c ξ

theorem dirDeriv_halfImag {c₁ c₂ : Space d → ℂ}
    (h1 : HasIntegrableMoments volume (waveCovector m 1) c₁)
    (h2 : HasIntegrableMoments volume (waveCovector (d := d) m (-1)) c₂) (v : ℝ × Space d) :
    dirDeriv v (fun p => halfImag (phaseIntegral volume (waveCovector m 1) c₁ p
        - phaseIntegral volume (waveCovector m (-1)) c₂ p))
      = fun p => halfImag
        (phaseIntegral volume (waveCovector m 1) (waveDeriv m 1 v c₁) p
          - phaseIntegral volume (waveCovector m (-1)) (waveDeriv m (-1) v c₂) p) := by
  funext p
  have hf : Differentiable ℝ fun p => halfImag (phaseIntegral volume (waveCovector m 1) c₁ p
      - phaseIntegral volume (waveCovector m (-1)) c₂ p) := fun q =>
    halfImag.differentiableAt.comp q ((hasFDerivAt_phaseIntegral h1 q).differentiableAt.sub
      (hasFDerivAt_phaseIntegral h2 q).differentiableAt)
  have h3 : HasDerivAt (fun s : ℝ => halfImag
      (phaseIntegral volume (waveCovector m 1) c₁ (p + s • v)
        - phaseIntegral volume (waveCovector m (-1)) c₂ (p + s • v)))
      (dirDeriv v (fun p => halfImag (phaseIntegral volume (waveCovector m 1) c₁ p
        - phaseIntegral volume (waveCovector m (-1)) c₂ p)) p) 0 :=
    (hf p).hasFDerivAt.hasLineDerivAt v
  have h5 := halfImag.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_phaseIntegral_line h1 p v 0).sub (hasDerivAt_phaseIntegral_line h2 p v 0))
  refine h3.unique (h5.congr_deriv ?_)
  rw [zero_smul, add_zero]
  rfl

/-- The Fourier solution solves the Klein–Gordon equation. -/
theorem solvesKleinGordon_kgSolution (hm : 0 < m) (h : TestFunction d) :
    SolvesKleinGordon m (kgSolution m h) := by
  refine (solvesKleinGordon_iff (contDiff_kgSolution hm h)).2 fun t x => ?_
  have h1 := hasIntegrableMoments_wave hm abs_one h
  have h2 := hasIntegrableMoments_wave hm (by rw [abs_neg, abs_one]) h
  have hd : ∀ v w : ℝ × Space d,
      dirDeriv w (dirDeriv v fun p => kgSolution m h p.1 p.2) (t, x)
        = halfImag (phaseIntegral volume (waveCovector m 1)
              (waveDeriv m 1 w (waveDeriv m 1 v (waveAmplitude m h))) (t, x)
          - phaseIntegral volume (waveCovector m (-1))
              (waveDeriv m (-1) w (waveDeriv m (-1) v (waveAmplitude m h))) (t, x)) := by
    intro v w
    rw [kgSolution_eq, planeWaves, planeWaves, dirDeriv_halfImag h1 h2,
      dirDeriv_halfImag (c₁ := waveDeriv m 1 v (waveAmplitude m h))
        (c₂ := waveDeriv m (-1) v (waveAmplitude m h)) (h1.lineDeriv v) (h2.lineDeriv v)]
  have hu : kgSolution m h t x = halfImag (planeWaves m 1 h (t, x) - planeWaves m (-1) h (t, x)) :=
    congrFun (kgSolution_eq m h) (t, x)
  have key : ∀ σ : ℝ, |σ| = 1 →
      phaseIntegral volume (waveCovector m σ)
          (waveDeriv m σ (1, 0) (waveDeriv m σ (1, 0) (waveAmplitude m h))) (t, x)
        = (∑ i, phaseIntegral volume (waveCovector m σ)
            (waveDeriv m σ (spaceDir i) (waveDeriv m σ (spaceDir i) (waveAmplitude m h))) (t, x))
          - (m ^ 2 : ℝ) • planeWaves m σ h (t, x) := by
    intro σ hσ
    have hi := hasIntegrableMoments_wave (d := d) hm hσ h
    have hint : ∀ v : ℝ × Space d, Integrable fun ξ =>
        Complex.exp (((waveCovector m σ ξ (t, x) : ℝ) : ℂ) * Complex.I)
          • waveDeriv m σ v (waveDeriv m σ v (waveAmplitude m h)) ξ := fun v =>
      ((hi.lineDeriv v).lineDeriv v).integrable (t, x)
    rw [planeWaves, phaseIntegral, phaseIntegral]
    simp only [phaseIntegral]
    rw [← integral_finsetSum _ fun i _ => hint (spaceDir i), ← integral_smul,
      ← integral_sub (integrable_finsetSum _ fun i _ => hint (spaceDir i))
        ((hi.integrable (t, x)).fun_smul (m ^ 2 : ℝ))]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    have hξ : ∑ i, waveCovector m σ ξ (spaceDir i) ^ 2 = freq m ξ ^ 2 - m ^ 2 := by
      have e : ∀ i, waveCovector m σ ξ (spaceDir i)
          = 2 * π * ⟪ξ, EuclideanSpace.basisFun (Fin d) ℝ i⟫_ℝ := by
        intro i
        rw [waveCovector_apply, spaceDir, mul_zero, zero_add]
      simp only [e, mul_pow (2 * π)]
      rw [← Finset.mul_sum, (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_left, freq_sq]
      ring
    have ht : waveCovector m σ ξ (1, 0) = σ * freq m ξ := by
      rw [waveCovector_apply, inner_zero_right, mul_zero, add_zero, mul_one]
    have hw : ∀ v, waveDeriv m σ v (waveDeriv m σ v (waveAmplitude m h)) ξ
        = -((waveCovector m σ ξ v : ℂ) ^ 2 * waveAmplitude m h ξ) := by
      intro v
      simp only [waveDeriv, smul_eq_mul]
      linear_combination ((waveCovector m σ ξ v : ℂ) ^ 2 * waveAmplitude m h ξ) * Complex.I_sq
    simp only [hw, smul_eq_mul, Complex.real_smul]
    rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, ht]
    have hξ' : ∑ i, (waveCovector m σ ξ (spaceDir i) : ℂ) ^ 2
        = (freq m ξ : ℂ) ^ 2 - (m : ℂ) ^ 2 := by
      exact_mod_cast hξ
    have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
    rw [hξ', Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination (-(Complex.exp (((waveCovector m σ ξ (t, x) : ℝ) : ℂ) * Complex.I)
      * (freq m ξ : ℂ) ^ 2 * waveAmplitude m h ξ)) * hσ'
  simp only [hd]
  rw [key 1 abs_one, key (-1) (by rw [abs_neg, abs_one]), hu, ← map_sum, ← smul_eq_mul (m ^ 2),
    ← map_smul, ← map_sub, Finset.sum_sub_distrib, smul_sub]
  congr 1
  abel

/-- The integral `∫ sin(ωt)/ω ĥ(ξ) e^{2πiξ·x} dξ` is real and is the solution. -/
theorem ofReal_kgSolution (hm : 0 < m) (h : TestFunction d) (t : ℝ) (x : Space d) :
    (kgSolution m h t x : ℂ) = ∫ ξ, ((Real.sin (freq m ξ * t) / freq m ξ : ℝ) : ℂ)
      * testFourier h ξ * (𝐞 ⟪ξ, x⟫_ℝ : ℂ) := by
  set I := ∫ ξ, ((Real.sin (freq m ξ * t) / freq m ξ : ℝ) : ℂ)
      * testFourier h ξ * (𝐞 ⟪ξ, x⟫_ℝ : ℂ) with hI
  have h1 := (hasIntegrableMoments_wave hm abs_one h).integrable (t, x)
  have h2 := (hasIntegrableMoments_wave hm (by rw [abs_neg, abs_one]) h).integrable (t, x)
  have he : (planeWaves m 1 h (t, x) - planeWaves m (-1) h (t, x)) / (2 * Complex.I) = I := by
    rw [planeWaves, planeWaves, phaseIntegral, phaseIntegral, ← integral_sub h1 h2,
      ← integral_div, hI]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have hs : Complex.exp ((((freq m ξ * t) : ℝ) : ℂ) * Complex.I)
          - Complex.exp (((-(freq m ξ * t) : ℝ) : ℂ) * Complex.I)
        = 2 * Complex.I * (Real.sin (freq m ξ * t) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, Complex.ofReal_sin]
      ring
    have hw : ∀ σ : ℝ, Complex.exp (((waveCovector m σ ξ (t, x) : ℝ) : ℂ) * Complex.I)
        = Complex.exp (((σ * (freq m ξ * t) : ℝ) : ℂ) * Complex.I) * (𝐞 ⟪ξ, x⟫_ℝ : ℂ) := by
      intro σ
      rw [Real.fourierChar_apply, ← Complex.exp_add, waveCovector_apply]
      congr 1
      push_cast
      ring
    simp only [hw, one_mul, neg_one_mul, smul_eq_mul, waveAmplitude, Complex.ofReal_div]
    have h0 : (freq m ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freq_pos hm ξ).ne'
    rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    linear_combination ((𝐞 ⟪ξ, x⟫_ℝ : ℂ) * testFourier h ξ / (freq m ξ : ℂ)) * hs
  have hr : conj I = I := by
    rw [hI, ← integral_conj, ← integral_neg_eq_self (fun ξ : Space d =>
      ((Real.sin (freq m ξ * t) / freq m ξ : ℝ) : ℂ) * testFourier h ξ * (𝐞 ⟪ξ, x⟫_ℝ : ℂ))]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [map_mul, Complex.conj_ofReal, freq_neg, testFourier_neg, inner_neg_left,
      AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rw [kgSolution, he]
  exact Complex.conj_eq_iff_re.1 hr

/-- The solution vanishes at `t = 0`. -/
theorem kgSolution_zero (m : ℝ) (h : TestFunction d) (x : Space d) : kgSolution m h 0 x = 0 := by
  have e : planeWaves m 1 h (0, x) = planeWaves m (-1) h (0, x) := by
    simp only [planeWaves, phaseIntegral, waveCovector_apply, mul_zero]
  rw [kgSolution, e, sub_self, zero_div, Complex.zero_re]

/-- The time derivative of the solution at `t = 0` is `h`. -/
theorem deriv_kgSolution_zero (hm : 0 < m) (h : TestFunction d) (x : Space d) :
    deriv (fun s => kgSolution m h s x) 0 = h x := by
  have h1 := hasIntegrableMoments_wave hm abs_one h
  have h2 := hasIntegrableMoments_wave hm (by rw [abs_neg, abs_one]) h
  have hd := (hasDerivAt_time ((contDiff_kgSolution hm h).differentiable two_ne_zero) 0 x).deriv
  rw [hd, kgSolution_eq, planeWaves, planeWaves, dirDeriv_halfImag h1 h2]
  beta_reduce
  rw [halfImag_apply]
  have i1 := (h1.lineDeriv (1, 0)).integrable (0, x)
  have i2 := (h2.lineDeriv (1, 0)).integrable (0, x)
  have he : (phaseIntegral volume (waveCovector m 1) (waveDeriv m 1 (1, 0) (waveAmplitude m h))
          (0, x)
        - phaseIntegral volume (waveCovector m (-1)) (waveDeriv m (-1) (1, 0) (waveAmplitude m h))
          (0, x)) / (2 * Complex.I)
      = 𝓕⁻ (testFourier h : Space d → ℂ) x := by
    unfold waveDeriv
    rw [phaseIntegral, phaseIntegral, ← integral_sub i1 i2, ← integral_div, Real.fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have h0 : (freq m ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freq_pos hm ξ).ne'
    have hw : ∀ σ : ℝ, Complex.exp (((waveCovector m σ ξ (0, x) : ℝ) : ℂ) * Complex.I)
        = (𝐞 ⟪ξ, x⟫_ℝ : ℂ) := by
      intro σ
      rw [Real.fourierChar_apply, waveCovector_apply, mul_zero, zero_add]
    have ht : ∀ σ : ℝ, waveCovector m σ ξ (1, 0) = σ * freq m ξ := by
      intro σ
      rw [waveCovector_apply, inner_zero_right, mul_zero, add_zero, mul_one]
    simp only [hw, ht, smul_eq_mul, waveAmplitude, Circle.smul_def]
    rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    push_cast
    field_simp
    ring
  have hinv : 𝓕⁻ (testFourier h : Space d → ℂ) x = (h x : ℂ) := by
    have e : 𝓕⁻ (testFourier h) = toSchwartz h := by
      rw [testFourier]
      exact FourierTransform.fourierInv_fourier_eq _
    rw [← SchwartzMap.fourierInv_coe, e, toSchwartz_apply]
  rw [he, hinv, Complex.ofReal_re]

end PhysicsMath.QuantumFieldTheory.FreeField
