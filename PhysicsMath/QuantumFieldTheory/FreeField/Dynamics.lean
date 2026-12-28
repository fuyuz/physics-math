module

public import PhysicsMath.QuantumFieldTheory.FreeField.OneParticle

/-!
# The equation of motion of the free field

The field solves the Klein–Gordon equation: between exponential vectors, the second time
derivative of `φ(t, g)` is `φ(t, Δg - m²g)`.

## Physical assumptions
- The free field as defined in `OneParticle.lean`.

## Main results
- `hasDerivAt_oneParticleDeriv`: `t ↦ K_t g` is infinitely differentiable in `L²`
- `oneParticleDeriv_two`: `∂ₜ² K_t g = K_t (Δg - m²g)`
- `hasDerivAt_matrixElement_field`: **the Klein–Gordon equation for the field**

## References
- W. Gordon, *Der Comptoneffekt nach der Schrödingerschen Theorie*, Z. Phys. **40**, 117 (1926)
-/

@[expose] public noncomputable section

open MeasureTheory Filter SchwartzMap FourierTransform PhysicsMath.Mathematics
open PhysicsMath.QuantumFieldTheory.FockSpace
open scoped InnerProductSpace ComplexConjugate Real Topology Laplacian ContDiff

namespace PhysicsMath.QuantumFieldTheory.FreeField

variable {d : ℕ} {m : ℝ}

/-- `‖e^{iθ} - 1‖ ≤ |θ|`. -/
private theorem norm_cexp_sub_one_le (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  rwa [mul_comm, Real.norm_eq_abs] at h

/-- `t ↦ K_t g` and its derivatives are differentiable in `L²`. -/
theorem hasDerivAt_oneParticleDeriv (hm : 0 < m) (n : ℕ) (t : ℝ) (g : TestFunction d) :
    HasDerivAt (fun s => oneParticleDeriv hm n s g) (oneParticleDeriv hm (n + 1) t g) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  set F : ℝ → Space d → ℂ := fun h ξ =>
    (h : ℂ)⁻¹ * (amplitude m n (t + h) g ξ - amplitude m n t g ξ) - amplitude m (n + 1) t g ξ
    with hF
  have hFc : ∀ h, Continuous (F h) := fun h =>
    (continuous_const.mul ((continuous_amplitude hm n (t + h) g).sub
      (continuous_amplitude hm n t g))).sub (continuous_amplitude hm (n + 1) t g)
  have hnorm : ∀ h : ℝ, ‖h⁻¹ • (oneParticleDeriv hm n (t + h) g - oneParticleDeriv hm n t g)
      - oneParticleDeriv hm (n + 1) t g‖ = √(∫ ξ, ‖F h ξ‖ ^ 2) := by
    intro h
    rw [@norm_eq_sqrt_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    congr 1
    refine integral_congr_ae ?_
    set A := oneParticleDeriv hm n (t + h) g
    set B := oneParticleDeriv hm n t g
    set C := oneParticleDeriv hm (n + 1) t g
    filter_upwards [Lp.coeFn_sub (h⁻¹ • (A - B)) C, Lp.coeFn_smul h⁻¹ (A - B),
      Lp.coeFn_sub A B, oneParticleDeriv_ae hm n (t + h) g, oneParticleDeriv_ae hm n t g,
      oneParticleDeriv_ae hm (n + 1) t g] with ξ h1 h2 h3 h4 h5 h6
    rw [← norm_sq_eq_re_inner, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6,
      hF, Complex.real_smul, Complex.ofReal_inv]
  simp only [hnorm]
  suffices Tendsto (fun h => ∫ ξ, ‖F h ξ‖ ^ 2) (𝓝[≠] 0) (𝓝 0) by
    simpa using this.sqrt
  have hb : ∀ h : ℝ, h ≠ 0 → ∀ ξ, ‖F h ξ‖ ≤ 2 * ‖amplitude m (n + 1) t g ξ‖ := by
    intro h hh ξ
    set θ := freq m ξ * h with hθ
    have h1 : amplitude m n (t + h) g ξ
        = Complex.exp ((θ : ℂ) * Complex.I) * amplitude m n t g ξ := by
      have e : (((freq m ξ * (t + h) : ℝ)) : ℂ) * Complex.I
          = (θ : ℂ) * Complex.I + ((freq m ξ * t : ℝ) : ℂ) * Complex.I := by
        rw [hθ]
        push_cast
        ring
      rw [amplitude, amplitude, e, Complex.exp_add]
      ring
    have h2 : ‖amplitude m (n + 1) t g ξ‖ = freq m ξ * ‖amplitude m n t g ξ‖ := by
      rw [norm_amplitude hm, norm_amplitude hm, pow_succ]
      ring
    have h3 : ‖(h : ℂ)⁻¹ * (amplitude m n (t + h) g ξ - amplitude m n t g ξ)‖
        ≤ ‖amplitude m (n + 1) t g ξ‖ := by
      rw [h1, ← sub_one_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        h2, inv_mul_le_iff₀ (abs_pos.2 hh), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((norm_cexp_sub_one_le θ).trans_eq ?_) (norm_nonneg _)
      rw [hθ, abs_mul, abs_of_pos (freq_pos hm ξ), mul_comm]
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h3 le_rfl)
  have hl : ∀ ξ, Tendsto (fun h => F h ξ) (𝓝[≠] 0) (𝓝 0) := by
    intro ξ
    have h1 : HasDerivAt (fun s => amplitude m n s g ξ) (amplitude m (n + 1) t g ξ) t := by
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (((freq m ξ * s : ℝ) : ℂ) * Complex.I))
          (Complex.exp (((freq m ξ * t : ℝ) : ℂ) * Complex.I)
            * ((freq m ξ : ℂ) * Complex.I)) t := by
        have h3 := (((hasDerivAt_id' t).const_mul (freq m ξ)).ofReal_comp.mul_const
          Complex.I).cexp
        simpa using h3
      refine (((h2.mul_const (((freq m ξ : ℂ) * Complex.I) ^ n)).mul_const
        (testFourier g ξ)).div_const (√(2 * freq m ξ) : ℂ)).congr_deriv ?_
      rw [amplitude, pow_succ]
      ring
    have h3 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).sub_const (amplitude m (n + 1) t g ξ)
    rw [sub_self] at h3
    refine h3.congr fun h => ?_
    rw [hF, Complex.real_smul, Complex.ofReal_inv]
  have h4 : Tendsto (fun h => ∫ ξ, ‖F h ξ‖ ^ 2) (𝓝[≠] 0) (𝓝 (∫ _ : Space d, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => 4 * ‖amplitude m (n + 1) t g ξ‖ ^ 2)
      (Eventually.of_forall fun h => ((hFc h).norm.pow 2).aestronglyMeasurable) ?_ ?_
      (ae_of_all _ fun ξ => ?_)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      refine ae_of_all _ fun ξ => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hb h hh ξ) 2).trans_eq (by ring)
    · exact ((memLp_amplitude hm (n + 1) t g).integrable_norm_pow two_ne_zero).const_mul 4
    · have h5 := (hl ξ).norm.pow 2
      rwa [norm_zero, zero_pow two_ne_zero] at h5
  rwa [integral_zero] at h4

theorem contDiff_laplacian_test (g : TestFunction d) : ContDiff ℝ ∞ (Δ (g : Space d → ℝ)) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine ContDiff.sum fun i _ => ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space d) ℝ _).contDiff.comp
    (g.contDiff.iteratedFDeriv_right (i := 2) (by simp))

theorem hasCompactSupport_laplacian_test (g : TestFunction d) :
    HasCompactSupport (Δ (g : Space d → ℝ)) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine HasCompactSupport.intro (g.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) 2) fun x hx => ?_
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- The test function `Δg - m²g`. -/
def kleinGordonTest (m : ℝ) (g : TestFunction d) : TestFunction d :=
  ⟨fun x => Δ (g : Space d → ℝ) x - m ^ 2 * g x,
    (contDiff_laplacian_test g).sub (contDiff_const.mul g.contDiff),
    (hasCompactSupport_laplacian_test g).sub (g.hasCompactSupport.mul_left),
    Set.subset_univ _⟩

theorem kleinGordonTest_apply (m : ℝ) (g : TestFunction d) (x : Space d) :
    kleinGordonTest m g x = Δ (g : Space d → ℝ) x - m ^ 2 * g x := by
  simp [kleinGordonTest]

/-- `(Δg - m²g)^ = -ω² ĝ`. -/
theorem testFourier_kleinGordonTest (g : TestFunction d) (ξ : Space d) :
    testFourier (kleinGordonTest m g) ξ = -((freq m ξ : ℂ) ^ 2) * testFourier g ξ := by
  have h1 : toSchwartz (kleinGordonTest m g)
      = -((-1 : ℂ) • Δ (toSchwartz g)) - ((m ^ 2 : ℝ) : ℂ) • toSchwartz g := by
    ext x
    have h2 : Δ (toSchwartz g) x = ((Δ (g : Space d → ℝ) x : ℝ) : ℂ) := by
      rw [SchwartzMap.laplacian_apply]
      have h3 := ((g.contDiff.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt
        (x := x)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
      exact h3
    simp only [neg_smul, one_smul, neg_neg, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, h2,
      toSchwartz_apply]
    rw [kleinGordonTest_apply]
    push_cast
    ring
  have h4 : 𝓕 (toSchwartz (kleinGordonTest m g)) ξ
      = -(𝓕 ((-1 : ℂ) • Δ (toSchwartz g)) ξ) - ((m ^ 2 : ℝ) : ℂ) * testFourier g ξ := by
    rw [h1, sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      FourierTransform.fourier_neg, FourierTransform.fourier_smul _ (toSchwartz g)]
    simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul, testFourier,
      sub_eq_add_neg]
  have h5 := fourier_smul_laplacian 1 (toSchwartz g) ξ
  rw [Complex.ofReal_one] at h5
  rw [testFourier, h4, h5, ← testFourier, laplacianSymbol, one_mul,
    ← Complex.ofReal_pow (freq m ξ), freq_sq]
  push_cast
  ring

/-- `∂ₜ² K_t g = K_t (Δg - m²g)`. -/
theorem oneParticleDeriv_two (hm : 0 < m) (t : ℝ) (g : TestFunction d) :
    oneParticleDeriv hm 2 t g = oneParticle hm t (kleinGordonTest m g) := by
  refine Lp.ext ?_
  filter_upwards [oneParticleDeriv_ae hm 2 t g, oneParticle_ae hm t (kleinGordonTest m g)]
    with ξ h1 h2
  rw [h1, h2, amplitude, amplitude, testFourier_kleinGordonTest, mul_pow, Complex.I_sq]
  ring

/-- The matrix element of the field between exponential vectors. -/
theorem inner_expVec_field (hm : 0 < m) (t : ℝ) (g : TestFunction d) (h k : OneParticle d) :
    ⟪expVec h, (field hm t g).1 ⟨expVec k, expVec_mem_domain_fieldObservable _ _⟩⟫_ℂ
      = (⟪h, oneParticle hm t g⟫_ℂ + ⟪oneParticle hm t g, k⟫_ℂ) * Complex.exp ⟪h, k⟫_ℂ := by
  have e := fieldObservable_expVec (oneParticle hm t g) k
  change ⟪expVec h, (fieldObservable (oneParticle hm t g)).1 ⟨expVec k, _⟩⟫_ℂ = _
  rw [e, fieldExp, annihilationExp, inner_add_right, inner_smul_right, inner_expVec,
    inner_expVec_creationExp]
  ring

/-- **The field solves the Klein–Gordon equation**: between exponential vectors,
`t ↦ φ(t, g)` is twice differentiable and `∂ₜ² φ(t, g) = φ(t, Δg - m²g)`. -/
theorem hasDerivAt_matrixElement_field (hm : 0 < m) (g : TestFunction d) (h k : OneParticle d) :
    ∃ D : ℝ → ℂ,
      (∀ t, HasDerivAt (fun s => ⟪expVec h,
        (field hm s g).1 ⟨expVec k, expVec_mem_domain_fieldObservable _ _⟩⟫_ℂ) (D t) t)
      ∧ ∀ t, HasDerivAt D (⟪expVec h, (field hm t (kleinGordonTest m g)).1
        ⟨expVec k, expVec_mem_domain_fieldObservable _ _⟩⟫_ℂ) t := by
  set M : OneParticle d → ℂ := fun v => (⟪h, v⟫_ℂ + ⟪v, k⟫_ℂ) * Complex.exp ⟪h, k⟫_ℂ with hM
  have hd : ∀ (n : ℕ) (t : ℝ), HasDerivAt (fun s => M (oneParticleDeriv hm n s g))
      (M (oneParticleDeriv hm (n + 1) t g)) t := by
    intro n t
    have h1 := hasDerivAt_oneParticleDeriv hm n t g
    have h2 := (hasDerivAt_const t h).inner ℂ h1
    rw [inner_zero_left, add_zero] at h2
    have h3 := h1.inner ℂ (hasDerivAt_const t k)
    rw [inner_zero_right, zero_add] at h3
    exact (h2.add h3).mul_const _
  refine ⟨fun t => M (oneParticleDeriv hm 1 t g), fun t => ?_, fun t => ?_⟩
  · simp only [inner_expVec_field]
    exact hd 0 t
  · rw [inner_expVec_field, ← oneParticleDeriv_two]
    exact hd 1 t

end PhysicsMath.QuantumFieldTheory.FreeField
