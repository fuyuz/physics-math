module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import PhysicsMath.Mathematics.MultiplicationOperator
public import PhysicsMath.Mathematics.PositiveSpectrum
public import PhysicsMath.QuantumFieldTheory.FockSpace.Clustering
public import PhysicsMath.QuantumFieldTheory.FreeField.OneParticle

/-!
# Spacetime translations of the free field

A translation by `a = (τ, y)` of spacetime multiplies the single-particle wave function by
`e^{i(ωτ - 2π ξ·y)}`. Its second quantization `Γ` moves the field from `φ(t, g)` to
`φ(t + τ, g(· - y))`. The energy is nonnegative, and for `d ≥ 1` the vacuum is the only state that
is invariant under all translations.

## Physical assumptions
- The free field as defined in `OneParticle.lean`.

## Main definitions
- `spacetimeShift m a`: the translation on single-particle states
- `shiftTest y g`: the translated test function `g(· - y)`
- `translation m a`: the unitary operator `Γ` on Fock space

## Main results
- `translation_weyl`: **covariance** of the field
- `isNonnegativeFrequency_translation_time`: **positive energy**
- `eq_smul_vacuum_of_translation_invariant`: **uniqueness of the vacuum**

## Not covered
Lorentz boosts. That the vacuum is also the only state invariant under time translations alone.

## References
- I. E. Segal, *Tensor algebras over Hilbert spaces. I*, Trans. Am. Math. Soc. **81**, 106 (1956)
- R. Haag, D. Kastler, *An algebraic approach to quantum field theory*, J. Math. Phys. **5**,
  848 (1964)
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set SchwartzMap FourierTransform PhysicsMath.Mathematics
open PhysicsMath.QuantumFieldTheory.FockSpace
open scoped InnerProductSpace ComplexConjugate Real Topology ENNReal

namespace PhysicsMath.QuantumFieldTheory.FreeField

variable {d : ℕ} {m : ℝ}

/-! ### Multiplication by a phase -/

theorem isBddMeasurable_cexp {θ : Space d → ℝ} (hθ : Continuous θ) :
    IsBddMeasurable fun ξ => Complex.exp ((θ ξ : ℂ) * Complex.I) :=
  ⟨(Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp hθ).mul continuous_const)).measurable,
    1, fun _ => (Complex.norm_exp_ofReal_mul_I _).le⟩

/-- Multiplication of a wave function by `e^{iθ(ξ)}`. -/
def phaseCLM (θ : Space d → ℝ) : OneParticle d →L[ℂ] OneParticle d :=
  mulCLM fun ξ => Complex.exp ((θ ξ : ℂ) * Complex.I)

theorem phaseCLM_ae {θ : Space d → ℝ} (hθ : Continuous θ) (ψ : OneParticle d) :
    phaseCLM θ ψ =ᵐ[volume] fun ξ => Complex.exp ((θ ξ : ℂ) * Complex.I) * ψ ξ :=
  mulCLM_ae (isBddMeasurable_cexp hθ) ψ

theorem phaseCLM_phaseCLM {θ η : Space d → ℝ} (hθ : Continuous θ) (hη : Continuous η)
    (ψ : OneParticle d) : phaseCLM θ (phaseCLM η ψ) = phaseCLM (θ + η) ψ := by
  refine Lp.ext ?_
  filter_upwards [phaseCLM_ae hθ (phaseCLM η ψ), phaseCLM_ae hη ψ,
    phaseCLM_ae (hθ.add hη) ψ] with ξ h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, ← Complex.exp_add, Pi.add_apply, Complex.ofReal_add, add_mul]

theorem phaseCLM_zero (ψ : OneParticle d) : phaseCLM (0 : Space d → ℝ) ψ = ψ := by
  refine Lp.ext ?_
  filter_upwards [phaseCLM_ae (θ := 0) continuous_const ψ] with ξ h
  simp [h]

theorem norm_phaseCLM {θ : Space d → ℝ} (hθ : Continuous θ) (ψ : OneParticle d) :
    ‖phaseCLM θ ψ‖ = ‖ψ‖ := by
  have h : ∀ᵐ ξ : Space d, ‖phaseCLM θ ψ ξ‖ = ‖ψ ξ‖ := by
    filter_upwards [phaseCLM_ae hθ ψ] with ξ h
    rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.ge))

/-- Multiplication by the phase `e^{iθ}` as a unitary operator. -/
def phaseUnitary (θ : Space d → ℝ) (hθ : Continuous θ) : OneParticle d ≃ₗᵢ[ℂ] OneParticle d where
  toLinearMap := (phaseCLM θ).toLinearMap
  invFun := phaseCLM (-θ)
  left_inv ψ := by
    change phaseCLM (-θ) (phaseCLM θ ψ) = ψ
    rw [phaseCLM_phaseCLM hθ.neg hθ, neg_add_cancel, phaseCLM_zero]
  right_inv ψ := by
    change phaseCLM θ (phaseCLM (-θ) ψ) = ψ
    rw [phaseCLM_phaseCLM hθ hθ.neg, add_neg_cancel, phaseCLM_zero]
  norm_map' := norm_phaseCLM hθ

/-! ### Translations -/

/-- The phase `ω(ξ) τ - 2π ξ·y` of the translation by `(τ, y)`. -/
def shiftPhase (m : ℝ) (a : ℝ × Space d) (ξ : Space d) : ℝ :=
  freq m ξ * a.1 - 2 * π * ⟪ξ, a.2⟫_ℝ

theorem continuous_shiftPhase (m : ℝ) (a : ℝ × Space d) : Continuous (shiftPhase m a) :=
  ((continuous_freq m).mul continuous_const).sub
    (continuous_const.mul (continuous_id.inner continuous_const))

/-- The translation of single-particle states by `a = (τ, y)`. -/
def spacetimeShift (m : ℝ) (a : ℝ × Space d) : OneParticle d ≃ₗᵢ[ℂ] OneParticle d :=
  phaseUnitary (shiftPhase m a) (continuous_shiftPhase m a)

theorem spacetimeShift_ae (m : ℝ) (a : ℝ × Space d) (ψ : OneParticle d) :
    spacetimeShift m a ψ
      =ᵐ[volume] fun ξ => Complex.exp ((shiftPhase m a ξ : ℂ) * Complex.I) * ψ ξ :=
  phaseCLM_ae (continuous_shiftPhase m a) ψ

/-- The translations form a representation of the group of translations of spacetime. -/
theorem spacetimeShift_add (m : ℝ) (a b : ℝ × Space d) :
    spacetimeShift m (a + b) = spacetimeShift m a * spacetimeShift m b := by
  refine LinearIsometryEquiv.ext fun ψ => ?_
  change phaseCLM (shiftPhase m (a + b)) ψ
    = phaseCLM (shiftPhase m a) (phaseCLM (shiftPhase m b) ψ)
  have h : shiftPhase m (a + b) = shiftPhase m a + shiftPhase m b := by
    funext ξ
    simp only [shiftPhase, Prod.fst_add, Prod.snd_add, inner_add_right, Pi.add_apply]
    ring
  rw [phaseCLM_phaseCLM (continuous_shiftPhase m a) (continuous_shiftPhase m b), h]

/-- The translations are strongly continuous. -/
theorem continuous_spacetimeShift (m : ℝ) (ψ : OneParticle d) :
    Continuous fun a : ℝ × Space d => spacetimeShift m a ψ := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  set F : ℝ × Space d → Space d → ℂ := fun a ξ =>
    (Complex.exp ((shiftPhase m a ξ : ℂ) * Complex.I)
      - Complex.exp ((shiftPhase m b ξ : ℂ) * Complex.I)) * ψ ξ with hF
  have hnorm : ∀ a, ‖spacetimeShift m a ψ - spacetimeShift m b ψ‖ = √(∫ ξ, ‖F a ξ‖ ^ 2) := by
    intro a
    rw [@norm_eq_sqrt_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (spacetimeShift m a ψ) (spacetimeShift m b ψ),
      spacetimeShift_ae m a ψ, spacetimeShift_ae m b ψ] with ξ h1 h2 h3
    rw [← norm_sq_eq_re_inner, h1, Pi.sub_apply, h2, h3]
    simp only [hF, sub_mul]
  simp only [hnorm]
  suffices Tendsto (fun a => ∫ ξ, ‖F a ξ‖ ^ 2) (𝓝 b) (𝓝 (∫ _ : Space d, (0 : ℝ))) by
    rw [integral_zero] at this
    simpa using this.sqrt
  have hc : ∀ ξ : Space d, Continuous fun a : ℝ × Space d =>
      Complex.exp ((shiftPhase m a ξ : ℂ) * Complex.I) := fun ξ => by
    unfold shiftPhase
    fun_prop
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => 4 * ‖ψ ξ‖ ^ 2)
    (Eventually.of_forall fun a => ?_) (Eventually.of_forall fun a => ae_of_all _ fun ξ => ?_)
    (((Lp.memLp ψ).integrable_norm_pow two_ne_zero).const_mul 4) (ae_of_all _ fun ξ => ?_)
  · exact ((((isBddMeasurable_cexp (continuous_shiftPhase m a)).1.sub
      (isBddMeasurable_cexp (continuous_shiftPhase m b)).1).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ψ)).norm.pow 2)
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h : ‖F a ξ‖ ≤ 2 * ‖ψ ξ‖ := by
      rw [hF, norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_add_one_eq_two]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
  · have h := ((((hc ξ).tendsto b).sub_const
      (Complex.exp ((shiftPhase m b ξ : ℂ) * Complex.I))).mul_const (ψ ξ)).norm.pow 2
    rwa [sub_self, zero_mul, norm_zero, zero_pow two_ne_zero] at h

/-- The translated test function `g(· - y)`. -/
def shiftTest (y : Space d) (g : TestFunction d) : TestFunction d :=
  ⟨fun x => g (x - y), g.contDiff.comp (contDiff_id.sub contDiff_const),
    g.hasCompactSupport.comp_homeomorph (Homeomorph.subRight y), subset_univ _⟩

@[simp]
theorem shiftTest_apply (y : Space d) (g : TestFunction d) (x : Space d) :
    shiftTest y g x = g (x - y) := rfl

theorem testFourier_shiftTest (y : Space d) (g : TestFunction d) (ξ : Space d) :
    testFourier (shiftTest y g) ξ
      = Complex.exp (((-(2 * π * ⟪ξ, y⟫_ℝ) : ℝ) : ℂ) * Complex.I) * testFourier g ξ := by
  rw [testFourier_apply, testFourier_apply,
    ← integral_add_right_eq_self (fun x => (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) * (shiftTest y g x : ℂ)) y,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [shiftTest_apply, add_sub_cancel_right, Real.fourierChar_apply]
  rw [← mul_assoc, ← Complex.exp_add, inner_add_left, real_inner_comm ξ y]
  congr 2
  push_cast
  ring

/-- `U(τ, y) K_t g = K_{t+τ} g(· - y)`. -/
theorem spacetimeShift_oneParticle (hm : 0 < m) (a : ℝ × Space d) (t : ℝ) (g : TestFunction d) :
    spacetimeShift m a (oneParticle hm t g) = oneParticle hm (t + a.1) (shiftTest a.2 g) := by
  refine Lp.ext ?_
  filter_upwards [spacetimeShift_ae m a (oneParticle hm t g), oneParticle_ae hm t g,
    oneParticle_ae hm (t + a.1) (shiftTest a.2 g)] with ξ h1 h2 h3
  have h4 : Complex.exp ((shiftPhase m a ξ : ℂ) * Complex.I)
        * Complex.exp (((freq m ξ * t : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((freq m ξ * (t + a.1) : ℝ) : ℂ) * Complex.I)
        * Complex.exp (((-(2 * π * ⟪ξ, a.2⟫_ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, shiftPhase]
    congr 1
    push_cast
    ring
  rw [h1, h2, h3, amplitude, amplitude, testFourier_shiftTest]
  simp only [pow_zero, mul_one]
  linear_combination (testFourier g ξ / (√(2 * freq m ξ) : ℂ)) * h4

/-- The translation by `a` on Fock space. -/
def translation (m : ℝ) (a : ℝ × Space d) :
    Fock (OneParticle d) ≃ₗᵢ[ℂ] Fock (OneParticle d) :=
  secondQuant (spacetimeShift m a)

theorem translation_add (m : ℝ) (a b : ℝ × Space d) :
    translation m (a + b) = translation m a * translation m b := by
  rw [translation, translation, translation, spacetimeShift_add, map_mul]

theorem continuous_translation (m : ℝ) (ψ : Fock (OneParticle d)) :
    Continuous fun a : ℝ × Space d => translation m a ψ :=
  continuous_secondQuant (continuous_spacetimeShift m) ψ

@[simp]
theorem translation_vacuum (m : ℝ) (a : ℝ × Space d) :
    translation m a (vacuum (OneParticle d)) = vacuum (OneParticle d) :=
  secondQuant_vacuum _

/-- **Covariance**: `Γ(U_a) W(i K_t g) = W(i K_{t+τ} g(· - y)) Γ(U_a)`. -/
theorem translation_weyl (hm : 0 < m) (a : ℝ × Space d) (t : ℝ) (g : TestFunction d)
    (ψ : Fock (OneParticle d)) :
    translation m a (weyl (Complex.I • oneParticle hm t g) ψ)
      = weyl (Complex.I • oneParticle hm (t + a.1) (shiftTest a.2 g)) (translation m a ψ) := by
  rw [translation, secondQuant_weyl, map_smul, spacetimeShift_oneParticle]

/-! ### Positive energy -/

/-- `⟪f, U(τ, 0) f⟫` is the Fourier transform of the measure of the energies in the state `f`. -/
theorem isNonnegativeFrequency_inner_spacetimeShift (m : ℝ) (f : OneParticle d) :
    IsNonnegativeFrequency fun t => ⟪f, spacetimeShift m (t, 0) f⟫_ℂ := by
  have hf : IsFiniteMeasure (densityMeasure f) := by
    refine ⟨?_⟩
    rw [densityMeasure_univ]
    exact ENNReal.pow_lt_top eNorm_lt_top
  have hω : Measurable (freq (d := d) m) := (continuous_freq m).measurable
  refine ⟨(densityMeasure f).map (freq m), inferInstance, ?_, fun t => ?_⟩
  · have h : freq (d := d) m ⁻¹' Iio 0 = ∅ :=
      eq_empty_of_forall_notMem fun ξ (hξ : freq m ξ < 0) => not_lt.2 (Real.sqrt_nonneg _) hξ
    rw [Measure.map_apply hω measurableSet_Iio, h, measure_empty]
  · have hb : IsBddMeasurable fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) :=
      ⟨by fun_prop, 1, fun x => (Complex.norm_exp_ofReal_mul_I _).le⟩
    have e : (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
        = fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by
      funext x
      rw [Complex.ofReal_mul]
    rw [charFun_apply_real, e, integral_map hω.aemeasurable hb.1.aestronglyMeasurable,
      integral_densityMeasure (h := fun ξ => Complex.exp (((t * freq m ξ : ℝ) : ℂ) * Complex.I))
        ⟨hb.1.comp hω, 1, fun x => (Complex.norm_exp_ofReal_mul_I _).le⟩]
    have h0 : shiftPhase (d := d) m (t, 0) = fun ξ => t * freq m ξ := by
      funext ξ
      rw [shiftPhase, inner_zero_right, mul_zero, sub_zero, mul_comm]
    change _ = ⟪f, mulCLM (fun ξ => Complex.exp ((shiftPhase m (t, 0) ξ : ℂ) * Complex.I)) f⟫_ℂ
    rw [h0]

/-- The time translations of Fock space as a unitary group. -/
def timeGroup (d : ℕ) (m : ℝ) : UnitaryGroup (Fock (OneParticle d)) where
  U t := translation m (t, 0)
  add_apply s t ψ := by
    have h : ((s + t, 0) : ℝ × Space d) = (s, 0) + (t, 0) := by
      rw [Prod.mk_add_mk, add_zero]
    rw [h, translation_add]
    rfl
  continuous_apply ψ := (continuous_translation m ψ).comp (by fun_prop)

/-- **Positive energy**: for every state `ψ` the function `t ↦ ⟪ψ, Γ(e^{iωt}) ψ⟫` is the Fourier
transform of a finite measure on `[0, ∞)`. -/
theorem isNonnegativeFrequency_translation_time (m : ℝ) (ψ : Fock (OneParticle d)) :
    IsNonnegativeFrequency fun t => ⟪ψ, translation m (t, 0) ψ⟫_ℂ := by
  refine isNonnegativeFrequency_inner_of_dense_span (timeGroup d m)
    (dense_span_expVec (OneParticle d)) ?_ ψ
  rintro _ ⟨f, rfl⟩
  have h := (isNonnegativeFrequency_inner_spacetimeShift m f).cexp
  have e : (fun t => ⟪expVec f, (timeGroup d m).U t (expVec f)⟫_ℂ)
      = fun t => Complex.exp ⟪f, spacetimeShift m (t, 0) f⟫_ℂ := by
    funext t
    change ⟪expVec f, secondQuant (spacetimeShift m (t, 0)) (expVec f)⟫_ℂ = _
    rw [secondQuant_expVec, inner_expVec]
  rw [e]
  exact h

/-! ### Uniqueness of the vacuum -/

/-- Single-particle states that are moved far away in space become orthogonal to every state. -/
theorem tendsto_inner_spacetimeShift_space (m : ℝ) (f g : OneParticle d) :
    Tendsto (fun y : Space d => ⟪f, spacetimeShift m (0, y) g⟫_ℂ) (cocompact (Space d))
      (𝓝 0) := by
  refine (tendsto_integral_exp_inner_smul_cocompact fun ξ => conj (f ξ) * g ξ).congr fun y => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [spacetimeShift_ae m (0, y) g] with ξ h
  have h0 : ((shiftPhase m (0, y) ξ : ℝ) : ℂ) = ((2 * π * -⟪ξ, y⟫_ℝ : ℝ) : ℂ) := by
    rw [shiftPhase, mul_zero, zero_sub, mul_neg]
  rw [h, h0, RCLike.inner_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  ring

/-- **The vacuum is the only invariant state**: for `d ≥ 1` a state that is invariant under all
translations of space is a multiple of the vacuum. -/
theorem eq_smul_vacuum_of_translation_invariant [NeZero d] (m : ℝ)
    {ψ : Fock (OneParticle d)} (h : ∀ y : Space d, translation m (0, y) ψ = ψ) :
    ψ = ⟪vacuum (OneParticle d), ψ⟫_ℂ • vacuum (OneParticle d) :=
  eq_smul_vacuum_of_invariant (l := cocompact (Space d))
    (U := fun y => spacetimeShift m (0, y))
    (tendsto_inner_spacetimeShift_space m) h

end PhysicsMath.QuantumFieldTheory.FreeField
