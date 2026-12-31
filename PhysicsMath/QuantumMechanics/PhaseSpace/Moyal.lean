module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.ExponentialDecayFourier
public import PhysicsMath.QuantumMechanics.PhaseSpace.Wigner

/-!
# Moyal's formula, and why Wigner's function is not a probability density

The overlap of the Wigner functions of two states is the transition probability between them,
`∬ W_ψ W_φ dx dp = |⟨ψ, φ⟩|²/(2πħ)`. Hence orthogonal states have Wigner functions with
vanishing overlap, and one of the two must take negative values. The proof of the last statement
does not use Hudson's theorem: if `W ≥ 0` then the wave function in momentum space satisfies
`|ψ̃(p+q) ψ̃(p−q)| ≤ |ψ̃(p)|²` and hence decays exponentially, so that `ψ` vanishes on no
interval.

## Physical input
The particle on the line of `Wigner.lean`.

## Main results
- `moyal`: **Moyal's formula**
- `integral_wigner_sq`: `∬ W² = ‖ψ‖⁴/(2πħ)`
- `continuous_wigner`
- `exists_wigner_neg_of_inner_eq_zero`: **of two orthogonal states at least one has a Wigner
  function with negative values**

## Not covered
Hudson's theorem, that `W ≥ 0` only for Gaussians; Moyal's formula for two pairs of states.

## References
- J. E. Moyal, *Quantum mechanics as a statistical theory*, Math. Proc. Camb. Philos. Soc. 45, 99
  (1949), doi 10.1017/S0305004100000487
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform Filter
open scoped ComplexConjugate SchwartzMap Real InnerProductSpace Topology

namespace PhysicsMath.QuantumMechanics.PhaseSpace

open Mathematics HarmonicOscillator

variable {ħ : ℝ} (ψ φ : 𝓢(ℝ, ℂ))

/-- The cross Wigner function is continuous in position and momentum. -/
theorem continuous_crossWigner (ħ : ℝ) :
    Continuous fun z : ℝ × ℝ => crossWigner ħ ψ φ z.1 z.2 := by
  unfold crossWigner
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun z₀ => ?_)
  obtain ⟨C, hC⟩ := exists_norm_sub_le φ z₀.1
  refine continuousAt_of_dominated (bound := fun y =>
    SchwartzMap.seminorm ℝ 0 0 ψ * (C * (1 + y ^ 2)⁻¹)) (.of_forall fun z => ?_) ?_
    ((integrable_inv_one_add_sq.const_mul C).const_mul _) (ae_of_all _ fun y => ?_)
  · refine ((pairKernel ψ φ z.1).continuous.mul ?_).aestronglyMeasurable
    fun_prop
  · have h : ∀ᶠ z in 𝓝 z₀, |z.1 - z₀.1| ≤ 1 := by
      have := (continuous_fst.tendsto z₀).eventually (Metric.closedBall_mem_nhds z₀.1 one_pos)
      simpa [Metric.mem_closedBall, Real.dist_eq] using this
    filter_upwards [h] with z hz
    refine ae_of_all _ fun y => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, pairKernel_apply, norm_mul,
      RCLike.norm_conj]
    exact mul_le_mul (norm_le_seminorm ℝ ψ _) (hC _ hz y) (norm_nonneg _) (apply_nonneg _ _)
  · simp only [pairKernel_apply]
    exact Continuous.continuousAt (by fun_prop)

/-- Wigner's function is continuous in position and momentum. -/
theorem continuous_wigner (ħ : ℝ) : Continuous fun z : ℝ × ℝ => wigner ħ ψ z.1 z.2 :=
  Complex.continuous_re.comp (continuous_crossWigner ψ ψ ħ)

theorem continuous_wigner_position (ħ p : ℝ) : Continuous fun x => wigner ħ ψ x p :=
  Continuous.comp (g := fun z : ℝ × ℝ => wigner ħ ψ z.1 z.2) (f := fun x : ℝ => (x, p))
    (continuous_wigner ψ ħ) (by fun_prop)

theorem continuous_wigner_momentum (ħ x : ℝ) : Continuous fun p => wigner ħ ψ x p :=
  Continuous.comp (g := fun z : ℝ × ℝ => wigner ħ ψ z.1 z.2) (f := fun p : ℝ => (x, p))
    (continuous_wigner ψ ħ) (by fun_prop)

/-- The product of two Wigner functions is integrable in the momentum. -/
theorem integrable_wigner_mul_wigner (hħ : 0 < ħ) (x : ℝ) :
    Integrable fun p => wigner ħ ψ x p * wigner ħ φ x p := by
  refine (integrable_wigner φ hħ.ne' x).bdd_mul (c := ‖toL2 ψ‖ ^ 2 / (π * ħ)) ?_
    (ae_of_all _ fun p => abs_wigner_le ψ hħ x p)
  exact (continuous_wigner_momentum ψ ħ x).aestronglyMeasurable

/-- Plancherel's theorem in the momentum, at a fixed position. -/
private theorem integral_wigner_mul_wigner_momentum (hħ : 0 < ħ) (x : ℝ) :
    ((∫ p, wigner ħ ψ x p * wigner ħ φ x p : ℝ) : ℂ)
      = ((π * ħ)⁻¹ : ℝ) * ∫ y, (ψ (x + y) * conj (φ (x + y)))
          * (conj (ψ (x - y)) * φ (x - y)) := by
  have ha : 0 < π * ħ := mul_pos Real.pi_pos hħ
  set F : 𝓢(ℝ, ℂ) := 𝓕 (pairKernel ψ ψ x) with hF
  set G : 𝓢(ℝ, ℂ) := 𝓕 (pairKernel φ φ x) with hG
  have hW : ∀ p, ((wigner ħ ψ x p * wigner ħ φ x p : ℝ) : ℂ)
      = (((π * ħ)⁻¹ : ℝ) : ℂ) ^ 2 * inner ℂ (F (-(π * ħ)⁻¹ * p)) (G (-(π * ħ)⁻¹ * p)) := by
    intro p
    have h1 := conj_crossWigner ψ ψ ħ x p
    rw [RCLike.inner_apply, Complex.ofReal_mul, ← crossWigner_self, ← crossWigner_self]
    conv_lhs => rw [← h1]
    rw [crossWigner_eq_fourier, crossWigner_eq_fourier, map_mul, Complex.conj_ofReal]
    ring
  have hP : ∫ ξ, inner ℂ (F ξ) (G ξ)
      = ∫ y, inner ℂ (pairKernel ψ ψ x y) (pairKernel φ φ x y) :=
    SchwartzMap.integral_inner_fourier_fourier _ _
  rw [← integral_complex_ofReal]
  simp only [hW]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun ξ => inner ℂ (F ξ) (G ξ)), inv_neg, inv_inv, abs_neg,
    abs_of_pos ha, hP, Complex.real_smul, ← mul_assoc]
  congr 1
  · have h1 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
    push_cast
    field_simp
  · congr 1
    funext y
    rw [RCLike.inner_apply, pairKernel_apply, pairKernel_apply, map_mul, Complex.conj_conj]
    ring

private theorem integrable_overlap : Integrable fun u => ψ u * conj (φ u) :=
  ((conjSchwartz φ).integrable (μ := volume)).bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 ψ)
    ψ.continuous.aestronglyMeasurable (ae_of_all _ fun u => norm_le_seminorm ℝ ψ u)

private theorem integrable_overlap' : Integrable fun u => conj (ψ u) * φ u :=
  (φ.integrable (μ := volume)).bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 ψ)
    (conjSchwartz ψ).continuous.aestronglyMeasurable
    (ae_of_all _ fun u => by rw [RCLike.norm_conj]; exact norm_le_seminorm ℝ ψ u)

/-- The overlap at a fixed position is integrable in the position. -/
theorem integrable_integral_wigner_mul_wigner (hħ : 0 < ħ) :
    Integrable fun x => ∫ p, wigner ħ ψ x p * wigner ħ φ x p := by
  have h := ((integrable_integral_mul_add_sub (integrable_overlap ψ φ)
    (integrable_overlap' ψ φ)).const_mul ((π * ħ)⁻¹ : ℝ)).re
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← integral_wigner_mul_wigner_momentum ψ φ hħ x]
  exact RCLike.ofReal_re _

/-- **Moyal's formula**: `∬ W_ψ W_φ dx dp = |⟨ψ, φ⟩|²/(2πħ)`. -/
theorem moyal (hħ : 0 < ħ) :
    ∫ x, ∫ p, wigner ħ ψ x p * wigner ħ φ x p
      = ‖⟪toL2 ψ, toL2 φ⟫_ℂ‖ ^ 2 / (2 * π * ħ) := by
  have hb : ∫ u, conj (ψ u) * φ u = ⟪toL2 ψ, toL2 φ⟫_ℂ := (inner_toL2 ψ φ).symm
  have ha : ∫ u, ψ u * conj (φ u) = conj ⟪toL2 ψ, toL2 φ⟫_ℂ := by
    rw [← hb, ← integral_conj]
    congr 1
    funext u
    rw [map_mul, Complex.conj_conj]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [integral_wigner_mul_wigner_momentum ψ φ hħ]
  rw [integral_const_mul, integral_integral_mul_add_sub (integrable_overlap ψ φ)
    (integrable_overlap' ψ φ), ha, hb, Complex.conj_mul']
  push_cast
  ring

/-- **The purity**: `∬ W² = ‖ψ‖⁴/(2πħ)`. -/
theorem integral_wigner_sq (hħ : 0 < ħ) :
    ∫ x, ∫ p, wigner ħ ψ x p ^ 2 = ‖toL2 ψ‖ ^ 4 / (2 * π * ħ) := by
  simp only [pow_two (wigner ħ ψ _ _)]
  rw [moyal ψ ψ hħ, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, ← pow_mul]

/-- If `W ≥ 0`, the wave function in momentum space is midpoint log-concave. -/
theorem norm_momentumWave_mul_le (hħ : 0 < ħ) (h : ∀ x p, 0 ≤ wigner ħ ψ x p) (p q : ℝ) :
    ‖momentumWave ħ ψ (p + q)‖ * ‖momentumWave ħ ψ (p - q)‖ ≤ ‖momentumWave ħ ψ p‖ ^ 2 := by
  have h2 : 0 < (2 * π * ħ)⁻¹ := by positivity
  have hb : ‖∫ x, crossWigner ħ ψ ψ x p * Complex.exp ((2 * q * x / ħ : ℝ) * Complex.I)‖
      ≤ ∫ x, wigner ħ ψ x p := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1
    funext x
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, crossWigner_self, Complex.norm_real,
      Real.norm_of_nonneg (h x p)]
  rw [integral_crossWigner_mul_exp ψ ψ ħ, integral_wigner_position ψ ħ, norm_mul,
    norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg h2.le] at hb
  exact le_of_mul_le_mul_left hb h2

/-- A state with a nonnegative Wigner function vanishes on no interval. -/
theorem dense_ne_zero_of_wigner_nonneg (hħ : 0 < ħ) (hψ : ψ ≠ 0)
    (h : ∀ x p, 0 ≤ wigner ħ ψ x p) : Dense {x : ℝ | ψ x ≠ 0} := by
  set F : 𝓢(ℝ, ℂ) := 𝓕 ψ with hF
  have hF0 : F ≠ 0 := fun h0 => hψ (by
    have := congrArg (fun g : 𝓢(ℝ, ℂ) => (𝓕⁻ g : 𝓢(ℝ, ℂ))) h0
    simpa [hF, FourierTransform.fourierInv_fourier_eq] using this)
  have hmid : ∀ x y : ℝ, ‖F (x + y)‖ * ‖F (x - y)‖ ≤ ‖F x‖ ^ 2 := by
    intro x y
    have ha : (2 * π * ħ) ≠ 0 := by positivity
    have e : ∀ k, F k = momentumWave ħ ψ (2 * π * ħ * k) := fun k => by
      rw [momentumWave_eq_fourier, mul_div_cancel_left₀ k ha]
    rw [e, e, e, mul_add, mul_sub]
    exact norm_momentumWave_mul_le ψ hħ h _ _
  obtain ⟨a, ha⟩ : ∃ a, F a ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hF0 (by ext x; exact hc x)
  have hlim : Tendsto (fun x => ‖F x‖) (cocompact ℝ) (𝓝 0) := by
    simpa using (zero_at_infty F).norm
  obtain ⟨C, c, hc, hb⟩ := exists_exp_bound_of_mul_le_sq (fun x => norm_nonneg (F x))
    (fun x => norm_le_seminorm ℝ F x) hlim hmid (norm_ne_zero_iff.mpr ha)
  have hd := dense_fourier_ne_zero hF0 hc hb
  refine (hd.preimage (Homeomorph.neg ℝ).isOpenMap).mono fun x hx => ?_
  have e : (𝓕 F : 𝓢(ℝ, ℂ)) (-x) = ψ x := by
    have h1 : (𝓕⁻ F : 𝓢(ℝ, ℂ)) x = ψ x := by rw [hF, FourierTransform.fourierInv_fourier_eq]
    rw [← h1, SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq_fourier_neg]
  simpa [e] using hx

/-- If `ψ(x) ≠ 0` and `W_ψ ≥ 0`, then `p ↦ W_ψ(x, p)` is not zero on a dense set. -/
private theorem dense_wigner_ne_zero (hħ : 0 < ħ) (hψ : ψ ≠ 0)
    (h : ∀ x p, 0 ≤ wigner ħ ψ x p) {x : ℝ} (hx : ψ x ≠ 0) :
    Dense {p : ℝ | wigner ħ ψ x p ≠ 0} := by
  set K : 𝓢(ℝ, ℂ) := pairKernel ψ ψ x with hK
  have hK0 : K ≠ 0 := fun h0 => by
    have h1 : K 0 = 0 := by rw [h0, _root_.zero_apply]
    simp [hK, hx] at h1
  obtain ⟨C, c, hc, hb⟩ : ∃ C c : ℝ, 0 < c ∧ ∀ y, ‖K y‖ ≤ C * Real.exp (-c * |y|) := by
    have hd := dense_ne_zero_of_wigner_nonneg ψ hħ hψ h
    have hmid : ∀ x y : ℝ, ‖ψ (x + y)‖ * ‖ψ (x - y)‖ ≤ ‖ψ x‖ ^ 2 := by
      intro x y
      have h𝓕 : ∀ ξ, (𝓕 (pairKernel ψ ψ x) : 𝓢(ℝ, ℂ)) ξ
          = (π * ħ * wigner ħ ψ x (-(π * ħ * ξ)) : ℝ) := by
        intro ξ
        have ha : π * ħ ≠ 0 := mul_ne_zero Real.pi_ne_zero hħ.ne'
        have e := crossWigner_eq_fourier ψ ψ ħ x (-(π * ħ * ξ))
        rw [crossWigner_self, neg_mul_neg, inv_mul_cancel_left₀ ha] at e
        rw [Complex.ofReal_mul, e, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha,
          Complex.ofReal_one, one_mul]
      have := norm_le_norm_zero_of_fourier_nonneg (pairKernel ψ ψ x)
        (fun ξ => mul_nonneg (mul_nonneg Real.pi_pos.le hħ.le) (h x _)) h𝓕 y
      simpa [sq] using this
    have hlim : Tendsto (fun x => ‖ψ x‖) (cocompact ℝ) (𝓝 0) := by
      simpa using (zero_at_infty ψ).norm
    obtain ⟨C, c, hc, hb⟩ := exists_exp_bound_of_mul_le_sq (fun x => norm_nonneg (ψ x))
      (fun x => norm_le_seminorm ℝ ψ x) hlim hmid (norm_ne_zero_iff.mpr hx)
    refine ⟨SchwartzMap.seminorm ℝ 0 0 ψ * (C * Real.exp (c * |x|)), c, hc, fun y => ?_⟩
    rw [hK, pairKernel_apply, norm_mul, RCLike.norm_conj, mul_assoc]
    refine mul_le_mul (norm_le_seminorm ℝ ψ _) ((hb _).trans ?_) (norm_nonneg _)
      (apply_nonneg _ _)
    have hC : 0 ≤ C := by
      have := (norm_nonneg (ψ 0)).trans (hb 0)
      simpa using this
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    have h1 := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
  have ha : -(π * ħ)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hd := (dense_fourier_ne_zero hK0 hc hb).preimage
    (Homeomorph.mulLeft₀ _ ha).isOpenMap
  refine hd.mono fun p hp hW => ?_
  apply hp
  have e := crossWigner_eq_fourier ψ ψ ħ x p
  rw [crossWigner_self, hW, Complex.ofReal_zero] at e
  refine (mul_eq_zero.mp e.symm).resolve_left ?_
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))

/-- **Wigner's function is not a probability density**: of two orthogonal states that are not zero
at least one has a Wigner function with negative values. -/
theorem exists_wigner_neg_of_inner_eq_zero (hħ : 0 < ħ) (hψ : ψ ≠ 0) (hφ : φ ≠ 0)
    (horth : ⟪toL2 ψ, toL2 φ⟫_ℂ = 0) :
    (∃ x p, wigner ħ ψ x p < 0) ∨ (∃ x p, wigner ħ φ x p < 0) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hopen : ∀ f : 𝓢(ℝ, ℂ), IsOpen {x : ℝ | f x ≠ 0} := fun f =>
    isOpen_ne.preimage f.continuous
  obtain ⟨x₀, hx1, hx2⟩ : ∃ x, ψ x ≠ 0 ∧ φ x ≠ 0 :=
    ((dense_ne_zero_of_wigner_nonneg ψ hħ hψ h1).inter_of_isOpen_left
      (dense_ne_zero_of_wigner_nonneg φ hħ hφ h2) (hopen ψ)).nonempty
  obtain ⟨p₀, hp1, hp2⟩ : ∃ p, wigner ħ ψ x₀ p ≠ 0 ∧ wigner ħ φ x₀ p ≠ 0 :=
    ((dense_wigner_ne_zero ψ hħ hψ h1 hx1).inter_of_isOpen_left
      (dense_wigner_ne_zero φ hħ hφ h2 hx2)
      (isOpen_ne.preimage (continuous_wigner_momentum ψ ħ x₀))).nonempty
  have hG0 : (fun x => ∫ p, wigner ħ ψ x p * wigner ħ φ x p) =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun x => integral_nonneg fun p =>
      mul_nonneg (h1 x p) (h2 x p)) (integrable_integral_wigner_mul_wigner ψ φ hħ)).mp ?_
    rw [moyal ψ φ hħ, horth, norm_zero, zero_pow two_ne_zero, zero_div]
  have hUo : IsOpen {x : ℝ | 0 < wigner ħ ψ x p₀ * wigner ħ φ x p₀} :=
    isOpen_lt continuous_const
      ((continuous_wigner_position ψ ħ p₀).mul (continuous_wigner_position φ ħ p₀))
  have hUne : {x : ℝ | 0 < wigner ħ ψ x p₀ * wigner ħ φ x p₀}.Nonempty :=
    ⟨x₀, mul_pos ((h1 _ _).lt_of_ne' hp1) ((h2 _ _).lt_of_ne' hp2)⟩
  obtain ⟨x, hxU, hx0⟩ : ∃ x, 0 < wigner ħ ψ x p₀ * wigner ħ φ x p₀
      ∧ ∫ p, wigner ħ ψ x p * wigner ħ φ x p = 0 := by
    by_contra hcon
    push Not at hcon
    exact hUo.measure_ne_zero volume hUne
      (measure_mono_null (fun x hx => hcon x hx) (ae_iff.mp hG0))
  have h0 := (integral_eq_zero_iff_of_nonneg (fun p => mul_nonneg (h1 x p) (h2 x p))
    (integrable_wigner_mul_wigner ψ φ hħ x)).mp hx0
  have h3 := (((continuous_wigner_momentum ψ ħ x).mul
    (continuous_wigner_momentum φ ħ x)).ae_eq_iff_eq volume continuous_zero).mp h0
  exact hxU.ne' (congrFun h3 p₀)

end PhysicsMath.QuantumMechanics.PhaseSpace
