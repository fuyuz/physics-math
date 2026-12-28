module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import PhysicsMath.Mathematics.ConjugationFlow
public import PhysicsMath.StatisticalMechanics.LinearResponse.Evolution

/-!
# The propagator as a function of a parameter of the Hamiltonian

The Hamiltonian `H(x, t)` depends on a parameter `x`, for instance on the crystal momentum. Then the
propagator `U_x(t)` depends on `x` continuously, and differentiably if `H` is continuously
differentiable:

`∂_x U(t) = U(t) ∫₀ᵗ U(s)† (-(i/ħ) ∂_x H(x, s)) U(s) ds`.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian,
`LinearResponse.IsVonNeumannEvolution`; its unitary propagator is used here.

## Main results
- `norm_propagator_sub_le`: `‖U₁(t) - U₂(t)‖ ≤ δ t / ħ` if `‖H₁ - H₂‖ ≤ δ` on `[0, t]`
- `continuousOn_propagator_param`: `(x, t) ↦ U_x(t)` is continuous for `t ≥ 0`
- `hasDerivAt_propagator_param`: the derivative with respect to the parameter

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.1
-/

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ}

theorem norm_generator_sub (hħ : 0 < ħ) (H₁ H₂ : ℝ → Observable H) (s : ℝ) :
    ‖generator ħ H₁ s - generator ħ H₂ s‖
      = ‖(H₁ s : H →L[ℂ] H) - (H₂ s : H →L[ℂ] H)‖ / ħ := by
  rw [generator, generator, ← smul_sub, norm_smul, norm_neg, norm_div, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg hħ.le, one_div_mul_eq_div]

/-- The propagators of two Hamiltonians differ by at most `δ t / ħ` if the Hamiltonians differ by
at most `δ` up to the time `t`. -/
theorem norm_propagator_sub_le (hħ : 0 < ħ) {H₁ H₂ : ℝ → Observable H}
    (h₁ : Continuous fun t => (H₁ t : H →L[ℂ] H))
    (h₂ : Continuous fun t => (H₂ t : H →L[ℂ] H)) {t δ : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ‖(H₁ s : H →L[ℂ] H) - (H₂ s : H →L[ℂ] H)‖ ≤ δ) :
    ‖propagator ħ H₁ t - propagator ħ H₂ t‖ ≤ δ * t / ħ := by
  set U := propagator ħ H₁ with hU
  set V := propagator ħ H₂ with hV
  have hd : ∀ s, HasDerivAt (fun s => star (U s) * V s)
      (star (U s) * (generator ħ H₂ s - generator ħ H₁ s) * V s) s := fun s => by
    refine ((hasDerivAt_star_propagator h₁ s).mul (hasDerivAt_propagator h₂ s)).congr_deriv ?_
    rw [← hU, ← hV]
    noncomm_ring
  have hbound : ∀ s ∈ Ico (0 : ℝ) t,
      ‖star (U s) * (generator ħ H₂ s - generator ħ H₁ s) * V s‖ ≤ δ / ħ := by
    intro s hs
    have hUu : U s ∈ unitary (H →L[ℂ] H) := propagator_mem_unitary h₁ s
    have hVu : V s ∈ unitary (H →L[ℂ] H) := propagator_mem_unitary h₂ s
    rw [← Unitary.coe_star (U := ⟨U s, hUu⟩), CStarRing.norm_mul_mem_unitary _ hVu,
      CStarRing.norm_coe_unitary_mul, norm_generator_sub hħ, norm_sub_rev]
    exact div_le_div_of_nonneg_right (h s (Ico_subset_Icc_self hs)) hħ.le
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (fun s _ => (hd s).hasDerivWithinAt) hbound t (right_mem_Icc.2 ht)
  have h0 : star (U 0) * V 0 = 1 := by
    rw [hU, hV, propagator_zero, propagator_zero, star_one, one_mul]
  have h1 : U t - V t = -(U t * (star (U t) * V t - 1)) := by
    rw [mul_sub, ← mul_assoc, propagator_mul_star_self h₁, one_mul, mul_one, neg_sub]
  rw [h1, norm_neg, CStarRing.norm_mem_unitary_mul _ (propagator_mem_unitary h₁ t), ← h0]
  refine hmv.trans (le_of_eq ?_)
  rw [sub_zero, div_mul_eq_mul_div]

variable {K : ℝ → ℝ → Observable H}

/-- A continuously differentiable family is Lipschitz in the parameter near every point, uniformly
for times in a compact interval. -/
private theorem exists_lipschitz_param
    (hK : ContDiff ℝ 1 fun p : ℝ × ℝ => (K p.1 p.2 : H →L[ℂ] H)) (x₀ T : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc 0 T, ∀ x ∈ closedBall x₀ 1, ∀ y ∈ closedBall x₀ 1,
      ‖(K x s : H →L[ℂ] H) - (K y s : H →L[ℂ] H)‖ ≤ L * ‖x - y‖ := by
  set f : ℝ × ℝ → H →L[ℂ] H := fun p => (K p.1 p.2 : H →L[ℂ] H) with hf
  obtain ⟨L, hL⟩ := ((isCompact_closedBall x₀ 1).prod (isCompact_Icc (a := (0 : ℝ))
    (b := T))).exists_bound_of_continuousOn (hK.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max L 0, le_max_right _ _, fun s hs x hx y hy => ?_⟩
  have hder : ∀ z ∈ closedBall x₀ 1, HasDerivWithinAt (fun z => f (z, s))
      (fderiv ℝ f (z, s) (1, 0)) (closedBall x₀ 1) z := fun z _ => by
    have h1 : HasDerivAt (fun z : ℝ => (z, s)) ((1 : ℝ), (0 : ℝ)) z :=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z s)
    exact ((hK.differentiable one_ne_zero (z, s)).hasFDerivAt.comp_hasDerivAt z
      h1).hasDerivWithinAt
  refine (convex_closedBall x₀ 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (fun z hz => ?_) hy hx
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one, mul_one]
  exact (hL (z, s) ⟨hz, hs⟩).trans (le_max_left _ _)

private theorem continuous_time
    (hK : ContDiff ℝ 1 fun p : ℝ × ℝ => (K p.1 p.2 : H →L[ℂ] H)) (x : ℝ) :
    Continuous fun s => (K x s : H →L[ℂ] H) :=
  hK.continuous.comp (continuous_const.prodMk continuous_id)

/-- **The propagator is continuous** in the parameter and the time, for times `t ≥ 0`. -/
theorem continuousOn_propagator_param (hħ : 0 < ħ)
    (hK : ContDiff ℝ 1 fun p : ℝ × ℝ => (K p.1 p.2 : H →L[ℂ] H)) :
    ContinuousOn (fun p : ℝ × ℝ => propagator ħ (K p.1) p.2) (univ ×ˢ Ici 0) := by
  intro p₀ hp₀
  obtain ⟨x₀, t₀⟩ := p₀
  have ht₀ : 0 ≤ t₀ := hp₀.2
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_param hK x₀ (t₀ + 1)
  have hc : ContinuousAt (propagator ħ (K x₀)) t₀ :=
    (hasDerivAt_propagator (continuous_time hK x₀) t₀).continuousAt
  have hb : Tendsto (fun p : ℝ × ℝ => L * ‖p.1 - x₀‖ * p.2 / ħ
      + ‖propagator ħ (K x₀) p.2 - propagator ħ (K x₀) t₀‖)
      (𝓝[univ ×ˢ Ici 0] (x₀, t₀)) (𝓝 0) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => L * ‖p.1 - x₀‖ * p.2 / ħ
        + ‖propagator ħ (K x₀) p.2 - propagator ħ (K x₀) t₀‖) (x₀, t₀) := by
      refine ContinuousAt.add (by fun_prop) (ContinuousAt.norm (ContinuousAt.sub ?_
        continuousAt_const))
      exact ContinuousAt.comp (x := (x₀, t₀)) (g := propagator ħ (K x₀)) hc continuousAt_snd
    have h2 := h1.tendsto
    simp only [sub_self, norm_zero, mul_zero, zero_mul, zero_div, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb)
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝[univ ×ˢ Ici 0] (x₀, t₀),
      p.1 ∈ closedBall x₀ 1 ∧ p.2 ∈ Icc 0 (t₀ + 1) := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), p.1 ∈ closedBall x₀ 1 ∧ p.2 ≤ t₀ + 1 :=
      ((continuous_fst.tendsto (x₀, t₀)).eventually_mem (closedBall_mem_nhds x₀ one_pos)).and
        ((continuous_snd.tendsto (x₀, t₀)).eventually_mem (Iic_mem_nhds (lt_add_one t₀)))
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with p hp hp'
    exact ⟨hp.1, hp'.2, hp.2⟩
  filter_upwards [hnear] with p hp
  obtain ⟨x, t⟩ := p
  refine (norm_sub_le_norm_sub_add_norm_sub _ (propagator ħ (K x₀) t) _).trans
    (add_le_add ?_ le_rfl)
  refine norm_propagator_sub_le hħ (continuous_time hK x) (continuous_time hK x₀) hp.2.1
    fun s hs => ?_
  exact hL s ⟨hs.1, hs.2.trans hp.2.2⟩ x hp.1 x₀ (mem_closedBall_self zero_le_one)

/-- **The derivative of the propagator with respect to a parameter of the Hamiltonian**:
`∂_x U(t) = U(t) ∫₀ᵗ U(s)† (-(i/ħ) ∂_x H(x, s)) U(s) ds`. -/
theorem hasDerivAt_propagator_param (hħ : 0 < ħ)
    (hK : ContDiff ℝ 1 fun p : ℝ × ℝ => (K p.1 p.2 : H →L[ℂ] H)) {D : ℝ → H →L[ℂ] H}
    (hD : Continuous D) {x₀ t : ℝ} (ht : 0 ≤ t)
    (hKD : ∀ s, HasDerivAt (fun x => (K x s : H →L[ℂ] H)) (D s) x₀) :
    HasDerivAt (fun x => propagator ħ (K x) t)
      (propagator ħ (K x₀) t * ∫ s in (0 : ℝ)..t,
        star (propagator ħ (K x₀) s) * ((-(Complex.I / ħ)) • D s) * propagator ħ (K x₀) s) x₀ := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_param hK x₀ t
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ → H →L[ℂ] H, U = fun x => propagator ħ (K x) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → H →L[ℂ] H, G = fun x s => generator ħ (K x) s := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → H →L[ℂ] H,
      F = fun x s => star (U x₀ s) * (G x s - G x₀ s) * U x s := ⟨_, rfl⟩
  have hUK : ∀ x, propagator ħ (K x) = U x := fun x => by rw [hU]
  simp only [hUK]
  have hUd : ∀ x s, HasDerivAt (U x) (G x s * U x s) s := fun x s => by
    rw [hU, hG]
    exact hasDerivAt_propagator (continuous_time hK x) s
  have hUc : ∀ x, Continuous (U x) := fun x =>
    continuous_iff_continuousAt.2 fun s => (hUd x s).continuousAt
  have hGc : ∀ x, Continuous (G x) := fun x => by
    rw [hG]
    exact continuous_generator (continuous_time hK x)
  have hFc : ∀ x, Continuous (F x) := fun x => by
    rw [hF]
    exact ((hUc x₀).star.mul ((hGc x).sub (hGc x₀))).mul (hUc x)
  have hUu : ∀ x s, U x s ∈ unitary (H →L[ℂ] H) := fun x s => by
    rw [hU]
    exact propagator_mem_unitary (continuous_time hK x) s
  have hFn : ∀ x s, ‖F x s‖ = ‖G x s - G x₀ s‖ := fun x s => by
    simp only [hF]
    rw [← Unitary.coe_star (U := ⟨U x₀ s, hUu x₀ s⟩), CStarRing.norm_mul_mem_unitary _ (hUu x s),
      CStarRing.norm_coe_unitary_mul]
  -- the derivative of the integrand at `x₀`
  have hGd : ∀ s, HasDerivAt (fun x => G x s) ((-(Complex.I / ħ)) • D s) x₀ := fun s => by
    rw [hG]
    exact (hKD s).const_smul (-(Complex.I / ħ))
  have hUx : ∀ s ∈ Icc 0 t, Tendsto (fun x => U x s) (𝓝 x₀) (𝓝 (U x₀ s)) := by
    intro s hs
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
      (g := fun x => L * ‖x - x₀‖ * s / ħ) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
    · filter_upwards [closedBall_mem_nhds x₀ one_pos] with x hx
      rw [hU]
      refine norm_propagator_sub_le hħ (continuous_time hK x) (continuous_time hK x₀) hs.1
        fun r hr => ?_
      exact hL r ⟨hr.1, hr.2.trans hs.2⟩ x hx x₀ (mem_closedBall_self zero_le_one)
    · have : ContinuousAt (fun x => L * ‖x - x₀‖ * s / ħ) x₀ := by fun_prop
      simpa using this.tendsto
  have hFd : ∀ s ∈ Icc 0 t, HasDerivAt (fun x => F x s)
      (star (U x₀ s) * ((-(Complex.I / ħ)) • D s) * U x₀ s) x₀ := by
    intro s hs
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 := hasDerivAt_iff_tendsto_slope.1 (hGd s)
    refine (((tendsto_const_nhds (x := star (U x₀ s))).mul h1).mul
      ((hUx s hs).mono_left nhdsWithin_le_nhds)).congr fun x => ?_
    simp only [slope_def_module, hF, sub_self, mul_zero, zero_mul, sub_zero, mul_smul_comm,
      smul_mul_assoc]
  have hmem : uIoc 0 t ⊆ Icc 0 t := by
    rw [uIoc_of_le ht]
    exact Ioc_subset_Icc_self
  have hmain : HasDerivAt (fun x => ∫ s in (0 : ℝ)..t, F x s)
      (∫ s in (0 : ℝ)..t, star (U x₀ s) * ((-(Complex.I / ħ)) • D s) * U x₀ s) x₀ := by
    have h1 : ∀ᶠ x in 𝓝 x₀, MeasureTheory.AEStronglyMeasurable (F x)
        (MeasureTheory.volume.restrict (uIoc 0 t)) :=
      Eventually.of_forall fun x => (hFc x).aestronglyMeasurable
    have h2 : IntervalIntegrable (F x₀) MeasureTheory.volume 0 t :=
      (hFc x₀).intervalIntegrable _ _
    have h3 : Continuous fun s => star (U x₀ s) * ((-(Complex.I / ħ)) • D s) * U x₀ s :=
      (((hUc x₀).star.mul (hD.const_smul (-(Complex.I / ħ)))).mul (hUc x₀) :)
    have h4 : ∀ s ∈ uIoc 0 t, LipschitzOnWith (Real.nnabs (L / ħ * (1 + L * t / ħ)))
        (fun x => F x s) (closedBall x₀ 1) := ?_
    · exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
        (closedBall_mem_nhds x₀ one_pos) h1 h2 h3.aestronglyMeasurable
        (MeasureTheory.ae_of_all _ h4) intervalIntegrable_const
        (MeasureTheory.ae_of_all _ fun s hs => hFd s (hmem hs))).2
    intro s hs
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hs' := hmem hs
    have hb : 0 ≤ L / ħ * (1 + L * t / ħ) :=
      mul_nonneg (div_nonneg hL0 hħ.le)
        (add_nonneg zero_le_one (div_nonneg (mul_nonneg hL0 ht) hħ.le))
    rw [Real.coe_nnabs, abs_of_nonneg hb, dist_eq_norm, dist_eq_norm]
    have hGl : ∀ a ∈ closedBall x₀ 1, ∀ b ∈ closedBall x₀ 1,
        ‖G a s - G b s‖ ≤ L * ‖a - b‖ / ħ := fun a ha b hb => by
      rw [hG]
      simp only
      rw [norm_generator_sub hħ]
      exact div_le_div_of_nonneg_right (hL s hs' a ha b hb) hħ.le
    have h1 : ‖U x s - U y s‖ ≤ L * ‖x - y‖ * s / ħ := by
      rw [hU]
      exact norm_propagator_sub_le hħ (continuous_time hK x) (continuous_time hK y) hs'.1
        fun r hr => hL r ⟨hr.1, hr.2.trans hs'.2⟩ x hx y hy
    have h2 : ‖U x s - U y s‖ ≤ L * ‖x - y‖ * t / ħ :=
      h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs'.2 (mul_nonneg hL0 (norm_nonneg _))) hħ.le)
    have h3 : ‖G y s - G x₀ s‖ ≤ L / ħ := by
      refine (hGl y hy x₀ (mem_closedBall_self zero_le_one)).trans
        (div_le_div_of_nonneg_right (mul_le_of_le_one_right hL0 ?_) hħ.le)
      rwa [← dist_eq_norm, ← mem_closedBall]
    have hsplit : F x s - F y s = star (U x₀ s)
        * ((G x s - G y s) * U x s + (G y s - G x₀ s) * (U x s - U y s)) := by
      simp only [hF]
      noncomm_ring
    rw [hsplit, ← Unitary.coe_star (U := ⟨U x₀ s, hUu x₀ s⟩), CStarRing.norm_coe_unitary_mul]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mul_mem_unitary _ (hUu x s)]
    refine (add_le_add (hGl x hx y hy) ((norm_mul_le _ _).trans
      (mul_le_mul h3 h2 (norm_nonneg _) (div_nonneg hL0 hħ.le)))).trans (le_of_eq ?_)
    ring
  have hF0 : ∀ x, U x t = U x₀ t * (1 + ∫ s in (0 : ℝ)..t, F x s) := by
    intro x
    have hd : ∀ s, HasDerivAt (fun s => star (U x₀ s) * U x s) (F x s) s := fun s => by
      have h0 : HasDerivAt (fun s => star (U x₀ s)) (-(star (U x₀ s) * G x₀ s)) s := by
        rw [hU, hG]
        exact hasDerivAt_star_propagator (continuous_time hK x₀) s
      refine (h0.mul (hUd x s)).congr_deriv ?_
      simp only [hF]
      noncomm_ring
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => hd s) ((hFc x).intervalIntegrable _ _)
    have h0 : star (U x₀ 0) * U x 0 = 1 := by
      simp only [hU, propagator_zero, star_one, one_mul]
    have h2 : U x₀ t * star (U x₀ t) = 1 := Unitary.mul_star_self_of_mem (hUu x₀ t)
    rw [h1, h0, add_sub_cancel, ← mul_assoc, h2, one_mul]
  have hfun : (fun x => U x t) = fun x => U x₀ t * (1 + ∫ s in (0 : ℝ)..t, F x s) := funext hF0
  rw [hfun]
  exact (hmain.const_add 1).const_mul (U x₀ t)

end PhysicsMath.QuantumMechanics.AdiabaticTheorem
