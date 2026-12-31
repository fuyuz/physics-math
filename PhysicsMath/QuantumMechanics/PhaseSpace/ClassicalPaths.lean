module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Eigenfunctions
public import PhysicsMath.QuantumMechanics.PhaseSpace.Motion

/-!
# Wigner's function along the classical paths

For a potential of degree at most two, `W_t(x(t), p(t))` is constant if `(x, p)` solves the
classical equations of motion: the quantum state moves in phase space as a classical density does.

## Physical input
As in `Motion`: Schrödinger's equation for a particle on the line with the Hamiltonian
`p²/(2m) + U`, which is an input.

## Main results
- `wigner_classical_path`: **`W` is constant along the classical paths**
- `isSchrodingerCurve_oscillator`: a superposition of oscillator states satisfies the hypotheses

## Not covered
The existence of solutions for general states.

## References
- E. Wigner, *On the Quantum Correction For Thermodynamic Equilibrium*, Phys. Rev. 40, 749 (1932),
  doi 10.1103/PhysRev.40.749
-/

@[expose] public section

open MeasureTheory SchwartzMap Polynomial Filter
open scoped ComplexConjugate SchwartzMap Real Topology

namespace PhysicsMath.QuantumMechanics.PhaseSpace

open Mathematics

variable {ħ m : ℝ} {U : ℝ → ℝ} {ψ χ : ℝ → 𝓢(ℝ, ℂ)}

/-! ### Along the classical paths -/

/-- The derivative of `ψ_s(z(s))` for a curve in the Schwartz space and a point that moves. -/
private theorem hasDerivAt_apply_moving (hψ : Continuous ψ) (hχ : Continuous χ)
    (hd : ∀ t x, HasDerivAt (fun s => ψ s x) (χ t x) t) {z : ℝ → ℝ} {z' t : ℝ}
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => ψ s (z s)) (χ t (z t) + z' • deriv (ψ t) (z t)) t := by
  have hψ' : Continuous fun s => derivCLM ℂ ℂ (ψ s) := (derivCLM ℂ ℂ).continuous.comp hψ
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (f := fun s w => ψ s w) (u := (t, z t))
    (f₁ := fun s w => ContinuousLinearMap.toSpanSingleton ℝ (χ s w))
    (f₂ := fun s w => ContinuousLinearMap.toSpanSingleton ℝ (derivCLM ℂ ℂ (ψ s) w))
    (.of_forall fun v => (hd v.1 v.2).hasFDerivAt)
    (.of_forall fun v => ((ψ v.1).hasDerivAt v.2).hasFDerivAt)
    (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ)).continuous.comp
      (continuous_uncurry_schwartz hχ)).continuousAt)
    (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ)).continuous.comp
      (continuous_uncurry_schwartz hψ')).continuousAt)
  have := h.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id t) hz)
  refine this.congr_deriv ?_
  simp [Function.HasUncurry.uncurry, Complex.real_smul]

/-- A uniform bound for a curve in the Schwartz space on both sides of a moving point. -/
private theorem eventually_norm_le {f : ℝ → 𝓢(ℝ, ℂ)} (hf : Continuous f) {a : ℝ → ℝ}
    (ha : Continuous a) (t : ℝ) : ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ∀ y,
      ‖f s (a s + y)‖ ≤ C * (1 + y ^ 2)⁻¹ ∧ ‖f s (a s - y)‖ ≤ C * (1 + y ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := exists_norm_sub_le_of_isCompact hf
    (isCompact_Icc (a := t - 1) (b := t + 1)) (a t)
  refine ⟨C, ?_⟩
  filter_upwards [Icc_mem_nhds (sub_one_lt t) (lt_add_one t),
    ha.continuousAt.eventually (Metric.closedBall_mem_nhds (a t) one_pos)] with s hs has y
  have has' : |a s - a t| ≤ 1 := by simpa [Real.dist_eq] using has
  have h := hC s hs (a s) has' (-y)
  rw [sub_neg_eq_add, neg_sq] at h
  exact ⟨h, hC s hs (a s) has' y⟩

/-- The bound for the derivative of the integrand along a path: all factors decay like
`(1 + y²)⁻¹`, and this pays for the factor `y` from the derivative of the phase. -/
private theorem norm_deriv_integrand_le {P Q P₁ Q₁ P₂ Q₂ : ℂ} {a' b' y ħ θ C C₁ C₂ A B : ℝ}
    (hP : ‖P‖ ≤ C * (1 + y ^ 2)⁻¹) (hQ : ‖Q‖ ≤ C * (1 + y ^ 2)⁻¹)
    (hP1 : ‖P₁‖ ≤ C₁ * (1 + y ^ 2)⁻¹) (hQ1 : ‖Q₁‖ ≤ C₁ * (1 + y ^ 2)⁻¹)
    (hP2 : ‖P₂‖ ≤ C₂ * (1 + y ^ 2)⁻¹) (hQ2 : ‖Q₂‖ ≤ C₂ * (1 + y ^ 2)⁻¹)
    (ha : |a'| ≤ A) (hb : |b'| ≤ B) :
    ‖(conj (P₁ + a' • P₂) * Q + conj P * (Q₁ + a' • Q₂)) * Complex.exp ((θ : ℂ) * Complex.I)
        + conj P * Q * (Complex.exp ((θ : ℂ) * Complex.I)
          * (((2 * b' * y / ħ : ℝ) : ℂ) * Complex.I))‖
      ≤ (2 * ((C₁ + A * C₂) * C) + 2 * B / |ħ| * (C * C)) * (1 + y ^ 2)⁻¹ := by
  set w : ℝ := (1 + y ^ 2)⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg y))
  have hC0 : 0 ≤ C * w := (norm_nonneg _).trans hP
  have hyw : |y| * w ≤ 1 := by
    rw [hw, ← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [sq_abs y, sq_nonneg (|y| - 1), abs_nonneg y]
  have hv : ∀ u u' : ℂ, ‖u‖ ≤ C₁ * w → ‖u'‖ ≤ C₂ * w → ‖u + a' • u'‖ ≤ (C₁ + A * C₂) * w := by
    intro u u' hu hu'
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, add_mul, mul_assoc]
    exact add_le_add hu (mul_le_mul ha hu' (norm_nonneg _) ((abs_nonneg _).trans ha))
  have v1 := hv _ _ hP1 hP2
  have v2 := hv _ _ hQ1 hQ2
  have hE : 0 ≤ (C₁ + A * C₂) * w := (norm_nonneg _).trans v1
  have hC' : 0 ≤ C := nonneg_of_mul_nonneg_left hC0 (by positivity)
  have hE' : 0 ≤ C₁ + A * C₂ := nonneg_of_mul_nonneg_left hE (by positivity)
  have t1 : ‖conj (P₁ + a' • P₂) * Q‖ ≤ (C₁ + A * C₂) * C * w := by
    rw [norm_mul, RCLike.norm_conj, mul_assoc]
    exact mul_le_mul (v1.trans (mul_le_of_le_one_right hE' hw1)) hQ (norm_nonneg _) hE'
  have t2 : ‖conj P * (Q₁ + a' • Q₂)‖ ≤ (C₁ + A * C₂) * C * w := by
    rw [norm_mul, RCLike.norm_conj, mul_comm, mul_assoc]
    exact mul_le_mul (v2.trans (mul_le_of_le_one_right hE' hw1)) hP (norm_nonneg _) hE'
  have t3 : ‖conj P * Q‖ ≤ C * C * w * w := by
    rw [norm_mul, RCLike.norm_conj]
    refine (mul_le_mul hP hQ (norm_nonneg _) hC0).trans_eq ?_
    ring
  have t4 : ‖(((2 * b' * y / ħ : ℝ) : ℂ) * Complex.I)‖ = 2 * |b'| * |y| / |ħ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_mul, abs_mul, abs_two]
  have t5 : C * C * w * w * (2 * |b'| * |y| / |ħ|) ≤ 2 * B / |ħ| * (C * C) * w := by
    have e : C * C * w * w * (2 * |b'| * |y| / |ħ|)
        = 2 * |b'| / |ħ| * (C * C) * w * (|y| * w) := by ring
    rw [e]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hb
    refine le_trans (mul_le_of_le_one_right (by positivity) hyw) ?_
    gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul _ (Complex.exp _), Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_mul _ (Complex.exp _ * _), norm_mul (Complex.exp _), Complex.norm_exp_ofReal_mul_I,
    one_mul, t4]
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2))
    ((mul_le_mul_of_nonneg_right t3 (by positivity)).trans t5)).trans_eq ?_
  ring

/-- The derivative of the cross Wigner function along a path `(a(s), b(s))` in phase space. -/
private theorem hasDerivAt_crossWigner_path (hψ : Continuous ψ) (hχ : Continuous χ)
    (hd : ∀ t x, HasDerivAt (fun s => ψ s x) (χ t x) t) {a b : ℝ → ℝ} {a' b' : ℝ → ℝ}
    (ha : ∀ s, HasDerivAt a (a' s) s) (hb : ∀ s, HasDerivAt b (b' s) s) (ha' : Continuous a')
    (hb' : Continuous b') (ħ t : ℝ) :
    HasDerivAt (fun s => crossWigner ħ (ψ s) (ψ s) (a s) (b s))
      (((π * ħ)⁻¹ : ℝ) * (phaseIntegral ħ (pairKernel (χ t) (ψ t) (a t)
          + pairKernel (ψ t) (χ t) (a t)) (b t)
        + a' t * phaseIntegral ħ (pairKernelDeriv (ψ t) (ψ t) (a t)) (b t)
        + b' t * phaseIntegral ħ (timesPosition ħ (pairKernel (ψ t) (ψ t) (a t))) (b t))) t := by
  have hac : Continuous a := continuous_iff_continuousAt.mpr fun s => (ha s).continuousAt
  have hbc : Continuous b := continuous_iff_continuousAt.mpr fun s => (hb s).continuousAt
  have hψ' : Continuous fun s => derivCLM ℂ ℂ (ψ s) := (derivCLM ℂ ℂ).continuous.comp hψ
  obtain ⟨C, hC⟩ := eventually_norm_le hψ hac t
  obtain ⟨C₁, hC1⟩ := eventually_norm_le hχ hac t
  obtain ⟨C₂, hC2⟩ := eventually_norm_le hψ' hac t
  set A := |a' t| + 1
  set B := |b' t| + 1
  have hA : ∀ᶠ s in 𝓝 t, |a' s| ≤ A :=
    (ha'.abs.tendsto t).eventually (eventually_le_nhds (lt_add_one _))
  have hB : ∀ᶠ s in 𝓝 t, |b' s| ≤ B :=
    (hb'.abs.tendsto t).eventually (eventually_le_nhds (lt_add_one _))
  set S := {s : ℝ | (∀ y, ‖ψ s (a s + y)‖ ≤ C * (1 + y ^ 2)⁻¹
      ∧ ‖ψ s (a s - y)‖ ≤ C * (1 + y ^ 2)⁻¹)
    ∧ (∀ y, ‖χ s (a s + y)‖ ≤ C₁ * (1 + y ^ 2)⁻¹ ∧ ‖χ s (a s - y)‖ ≤ C₁ * (1 + y ^ 2)⁻¹)
    ∧ (∀ y, ‖derivCLM ℂ ℂ (ψ s) (a s + y)‖ ≤ C₂ * (1 + y ^ 2)⁻¹
      ∧ ‖derivCLM ℂ ℂ (ψ s) (a s - y)‖ ≤ C₂ * (1 + y ^ 2)⁻¹)
    ∧ |a' s| ≤ A ∧ |b' s| ≤ B} with hSd
  have hS : S ∈ 𝓝 t := hC.and (hC1.and (hC2.and (hA.and hB)))
  -- the derivative of the integrand
  set F : ℝ → ℝ → ℂ := fun s y => conj (ψ s (a s + y)) * ψ s (a s - y)
    * Complex.exp ((2 * b s * y / ħ : ℝ) * Complex.I) with hF
  set v : ℝ → ℝ → ℝ → ℂ := fun c s y => χ s (c + y) + a' s • derivCLM ℂ ℂ (ψ s) (c + y) with hv
  set F' : ℝ → ℝ → ℂ := fun s y =>
    (conj (χ s (a s + y) + a' s • derivCLM ℂ ℂ (ψ s) (a s + y)) * ψ s (a s - y)
      + conj (ψ s (a s + y)) * (χ s (a s - y) + a' s • derivCLM ℂ ℂ (ψ s) (a s - y)))
      * Complex.exp ((2 * b s * y / ħ : ℝ) * Complex.I)
    + conj (ψ s (a s + y)) * ψ s (a s - y)
      * (Complex.exp ((2 * b s * y / ħ : ℝ) * Complex.I)
        * (((2 * b' s * y / ħ : ℝ) : ℂ) * Complex.I)) with hF'
  have hFd : ∀ s y, HasDerivAt (fun s => F s y) (F' s y) s := by
    intro s y
    have h1 := (hasDerivAt_apply_moving hψ hχ hd ((ha s).add_const y)).star
    have h2 := hasDerivAt_apply_moving hψ hχ hd ((ha s).sub_const y)
    have h3 := ((((hb s).const_mul 2).mul_const y).div_const ħ).ofReal_comp.mul_const
      Complex.I |>.cexp
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    simp only [hF', derivCLM_apply, RCLike.star_def, Pi.mul_apply]
  have hint : Integrable (F t) := by
    refine (integrable_phaseIntegral ħ (pairKernel (ψ t) (ψ t) (a t)) (b t)).congr
      (ae_of_all _ fun y => ?_)
    simp only [hF, pairKernel_apply]
  set D : ℝ := 2 * ((C₁ + A * C₂) * C) + 2 * B / |ħ| * (C * C) with hD
  have hbound : ∀ s ∈ S, ∀ y, ‖F' s y‖ ≤ D * (1 + y ^ 2)⁻¹ := by
    rintro s ⟨h0, h1, h2, h3, h4⟩ y
    exact norm_deriv_integrand_le (h0 y).1 (h0 y).2 (h1 y).1 (h1 y).2 (h2 y).1 (h2 y).2 h3 h4
  have hFm : ∀ s, AEStronglyMeasurable (F s) volume := by
    intro s
    refine Continuous.aestronglyMeasurable ?_
    simp only [hF]
    fun_prop
  have hF'm : AEStronglyMeasurable (F' t) volume := by
    refine Continuous.aestronglyMeasurable ?_
    have h1 : Continuous (derivCLM ℂ ℂ (ψ t)) := (derivCLM ℂ ℂ (ψ t)).continuous
    simp only [hF']
    fun_prop
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun y => D * (1 + y ^ 2)⁻¹) hS (.of_forall hFm) hint hF'm
    (ae_of_all _ fun y s hs => hbound s hs y) (integrable_inv_one_add_sq.const_mul D)
    (ae_of_all _ fun y s _ => hFd s y)
  have eF : (fun s => crossWigner ħ (ψ s) (ψ s) (a s) (b s))
      = fun s => (((π * ħ)⁻¹ : ℝ) : ℂ) * ∫ y, F s y := by
    funext s
    simp only [crossWigner, hF, pairKernel_apply]
  rw [eF]
  refine (H.2.const_mul _).congr_deriv ?_
  congr 1
  rw [phaseIntegral, phaseIntegral, phaseIntegral, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (integrable_phaseIntegral _ _ _)
      ((integrable_phaseIntegral _ _ _).const_mul _),
    ← integral_add]
  · congr 1
    funext y
    simp only [hF', add_apply, pairKernel_apply, pairKernelDeriv_apply, timesPosition_apply,
      derivCLM_apply, map_add, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · exact (integrable_phaseIntegral _ _ _).add ((integrable_phaseIntegral _ _ _).const_mul _)
  · exact (integrable_phaseIntegral _ _ _).const_mul _

/-- **Wigner's function is constant along the classical paths**, for a potential of degree at most
two: if `x' = p/m` and `p' = −U'(x)` then `W_t(x(t), p(t))` does not depend on `t`. -/
theorem wigner_classical_path {P : ℝ[X]} (hP : P.natDegree ≤ 2)
    (h : IsSchrodingerCurve ħ m (fun x => P.eval x) ψ χ) (hħ : ħ ≠ 0) (hm : m ≠ 0) {a b : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (b t / m) t)
    (hb : ∀ t, HasDerivAt b (-(derivative P).eval (a t)) t) (t : ℝ) :
    wigner ħ (ψ t) (a t) (b t) = wigner ħ (ψ 0) (a 0) (b 0) := by
  have hac : Continuous a := continuous_iff_continuousAt.mpr fun s => (ha s).continuousAt
  have hbc : Continuous b := continuous_iff_continuousAt.mpr fun s => (hb s).continuousAt
  have key : ∀ t, HasDerivAt (fun s => crossWigner ħ (ψ s) (ψ s) (a s) (b s)) 0 t := by
    intro t
    refine (hasDerivAt_crossWigner_path h.continuous_state h.continuous_rate h.hasDerivAt ha hb
      (hbc.div_const m) ((derivative P).continuous.comp hac).neg ħ t).congr_deriv ?_
    -- the three terms cancel by the equation of motion
    have h1 := (hasDerivAt_crossWigner_of_curve h.continuous_state h.continuous_rate h.hasDerivAt
      ħ (a t) (b t) t).unique (hasDerivAt_crossWigner_time h hħ hm t (a t) (b t))
    have h3 : derivative (derivative (derivative P)) = 0 :=
      iterate_derivative_eq_zero (x := 3) (Nat.lt_succ_of_le hP)
    rw [potentialTerm_polynomial hħ (hP.trans (by norm_num)), h3, eval_zero, Complex.ofReal_zero,
      mul_zero, zero_mul, sub_zero,
      (hasDerivAt_crossWigner_position ħ (ψ t) (ψ t) (a t) (b t)).deriv,
      (hasDerivAt_crossWigner_momentum ħ (ψ t) (ψ t) (a t) (b t)).deriv] at h1
    push_cast at h1 ⊢
    linear_combination h1
  have hconst := is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt)
    (fun t => (key t).deriv) t 0
  simp only [crossWigner_self] at hconst
  exact_mod_cast hconst

/-! ### An example -/

open HarmonicOscillator in
/-- The superposition `φ₀ + φ₁` of the two lowest states of the oscillator, with their phases. -/
noncomputable def oscillatorSuperposition (o : Oscillator) (t : ℝ) : 𝓢(ℝ, ℂ) :=
  Complex.exp ((-(o.freq / 2 * t) : ℝ) * Complex.I) • eigenfunction o 0
    + Complex.exp ((-(3 * o.freq / 2 * t) : ℝ) * Complex.I) • eigenfunction o 1

open HarmonicOscillator in
/-- Its time derivative. -/
noncomputable def oscillatorSuperpositionRate (o : Oscillator) (t : ℝ) : 𝓢(ℝ, ℂ) :=
  (Complex.exp ((-(o.freq / 2 * t) : ℝ) * Complex.I) * ((-(o.freq / 2) : ℝ) * Complex.I))
      • eigenfunction o 0
    + (Complex.exp ((-(3 * o.freq / 2 * t) : ℝ) * Complex.I)
        * ((-(3 * o.freq / 2) : ℝ) * Complex.I)) • eigenfunction o 1

open HarmonicOscillator in
/-- **The hypotheses are satisfiable**: the superposition solves Schrödinger's equation with the
potential `mω²x²/2`. -/
theorem isSchrodingerCurve_oscillator (o : Oscillator) :
    IsSchrodingerCurve o.hbar o.mass
      (fun x => (C (o.mass * o.freq ^ 2 / 2) * X ^ 2 : ℝ[X]).eval x)
      (oscillatorSuperposition o) (oscillatorSuperpositionRate o) where
  continuous_state := by
    unfold oscillatorSuperposition
    exact ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp ((-(o.freq / 2 * t) : ℝ) * Complex.I)).smul continuous_const).add
      ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp ((-(3 * o.freq / 2 * t) : ℝ) * Complex.I)).smul continuous_const)
  continuous_rate := by
    unfold oscillatorSuperpositionRate
    exact ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp ((-(o.freq / 2 * t) : ℝ) * Complex.I)
          * ((-(o.freq / 2) : ℝ) * Complex.I)).smul continuous_const).add
      ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp ((-(3 * o.freq / 2 * t) : ℝ) * Complex.I)
          * ((-(3 * o.freq / 2) : ℝ) * Complex.I)).smul continuous_const)
  hasDerivAt t x := by
    have h : ∀ (w : ℝ) (c : ℂ), HasDerivAt
        (fun s : ℝ => Complex.exp ((-(w * s) : ℝ) * Complex.I) * c)
        (Complex.exp ((-(w * t) : ℝ) * Complex.I) * ((-w : ℝ) * Complex.I) * c) t := by
      intro w c
      have := (((((hasDerivAt_id t).const_mul w).neg).ofReal_comp).mul_const Complex.I).cexp
      simp only [id_eq, mul_one, Pi.neg_apply] at this
      exact this.mul_const c
    simp only [oscillatorSuperposition, oscillatorSuperpositionRate, add_apply, smul_apply,
      smul_eq_mul]
    exact (h _ _).add (h _ _)
  schrodinger t x := by
    have hH : ∀ n, -((o.hbar : ℂ) ^ 2 / (2 * o.mass)) * deriv (deriv (eigenfunction o n)) x
        + ((o.mass * o.freq ^ 2 / 2 * x ^ 2 : ℝ) : ℂ) * eigenfunction o n x
          = (energy o n : ℂ) * eigenfunction o n x := by
      intro n
      have h := DFunLike.congr_fun (hamiltonianOp_eigenfunction o n) x
      have e : ⇑(derivOp (eigenfunction o n)) = deriv (eigenfunction o n) :=
        funext fun y => derivOp_apply _ y
      simp only [hamiltonianOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        add_apply, smul_apply, derivOp_apply, e, positionOp_apply, smul_eq_mul] at h
      rw [← h]
      push_cast
      ring
    have e2 : deriv (deriv (oscillatorSuperposition o t)) x
        = Complex.exp ((-(o.freq / 2 * t) : ℝ) * Complex.I)
            * deriv (deriv (eigenfunction o 0)) x
          + Complex.exp ((-(3 * o.freq / 2 * t) : ℝ) * Complex.I)
            * deriv (deriv (eigenfunction o 1)) x := by
      have h : ∀ f : 𝓢(ℝ, ℂ), deriv (deriv f) = derivCLM ℂ ℂ (derivCLM ℂ ℂ f) := by
        intro f
        have e : ⇑(derivCLM ℂ ℂ f) = deriv f := funext fun w => derivCLM_apply ℂ f w
        funext y
        rw [derivCLM_apply, e]
      simp only [h, oscillatorSuperposition, map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul]
    have E0 := hH 0
    have E1 := hH 1
    simp only [energy, Nat.cast_zero, Nat.cast_one] at E0 E1
    rw [e2]
    simp only [oscillatorSuperposition, oscillatorSuperpositionRate, add_apply, smul_apply,
      smul_eq_mul, eval_mul, eval_C, eval_pow, eval_X]
    push_cast at E0 E1 ⊢
    linear_combination (-(Complex.exp (-(o.freq / 2 * t : ℂ) * Complex.I))) * E0
      - Complex.exp (-(3 * o.freq / 2 * t : ℂ) * Complex.I) * E1
      + (-(o.hbar * o.freq / 2 * Complex.exp (-(o.freq / 2 * t : ℂ) * Complex.I)
          * eigenfunction o 0 x)
        - 3 * o.hbar * o.freq / 2 * Complex.exp (-(3 * o.freq / 2 * t : ℂ) * Complex.I)
          * eigenfunction o 1 x) * Complex.I_sq

end PhysicsMath.QuantumMechanics.PhaseSpace
