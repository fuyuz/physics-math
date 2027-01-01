module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.ParametricIntervalContinuity
public import PhysicsMath.Mathematics.TriangleGaugeLimit
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.FromCurve

/-!
# Cheap clocks: diffusions whose mode is close to a triangle

Every strictly convex curve `e^{iθ}/g(θ)` around the origin with `g + g'' > 0` is the amplitude of a
mode of a diffusion on a circle (`FromCurve.lean`). For curves that approach an equilateral
triangle, with the decay rate `λ_R` of the mode, the stationary current `J` and the affinity `A`,

  **`λ_R A/J` comes as close as desired to `(9/2) A coth (A/6)`**, for every affinity `A > 0`,

and the ratio of the frequency and the decay rate comes as close as desired to `tanh (A/6)/√3`. For
constant coefficients `λ_R A/J` is `(2π)²` for the modes that turn once (`Uniform.lean`); this is
larger for weak and smaller for strong driving. What follows for the bounds of the other files is
in `BestConstant.lean`.

For a ring of three states with uniform rates `λ_R = (9/2) J coth (A/6)` holds exactly
(`CoherentOscillations/UnconditionalBound.lean`). The result was not found in the literature in a
search in January 2027.

## Physical assumptions
Those of `Basic.lean`; drift and diffusion coefficient are constructed.

For `(9/2) A coth (A/6) ≤ 4π²` no oscillating mode of a diffusion with the affinity `A` has a
smaller value of `λ_R A/J` (`SharpBound.lean`). Not covered: whether the mode is the slowest one of
its diffusion.

## Main results
- `exists_diffusion_near_triangle`: **diffusions with the affinity `A` and with
  `λ_R A/J ≈ (9/2) A coth (A/6)`**

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle

open ActiveMatter Mathematics

/-- The affinity of the diffusions near the triangle is a continuous function of `ε`. -/
private theorem continuousAt_affinity {n ε : ℝ} (hn : 0 < n) (h0 : 0 < ε) (h1 : √3 * ε < 1) :
    ContinuousAt (fun ε => ε * ∫ x in 0..2 * π, gaugeWeight (triangleGauge n) ε x) ε := by
  have hg := isConvexGauge_triangleGauge hn
  have h3 : 0 < √3 := sqrt_pos.2 (by norm_num)
  refine continuousAt_id.mul (continuousAt_intervalIntegral_of_continuousOn_prod (c := 0)
    (d := 1 / √3) (f := fun p => gaugeWeight (triangleGauge n) p.1 p.2) two_pi_pos.le
    ⟨h0, by rwa [lt_div_iff₀ h3, mul_comm]⟩ ?_)
  have c1 := hg.continuous
  have c2 := hg.continuous_deriv
  have c3 := hg.continuous_deriv_deriv
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
  have hp2 := hp.1.2
  rw [le_div_iff₀ h3, mul_comm] at hp2
  exact (triangleGauge_add_pos hn hp.1.1 hp2 p.2).ne'

/-- There are curves near the triangle and periodic solutions with the affinity `A`, with `ε` close
to `tanh (A/6)/√3` and with `A ∫ v μ` close to `(9/2) A coth (A/6)`. -/
private theorem exists_solution_near_triangle {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ n ε v, 0 < n ∧ 0 < ε ∧ √3 * ε < 1 ∧ IsGaugeSolution (triangleGauge n) ε (2 * π) v
      ∧ ε * ∫ x in 0..2 * π, gaugeWeight (triangleGauge n) ε x = A
      ∧ |ε - tanh (A / 6) / √3| < δ
      ∧ |A * (∫ x in 0..2 * π, v x * gaugeWeight (triangleGauge n) ε x)
        - 9 / 2 * A * coth (A / 6)| < δ := by
  have h3 : 0 < √3 := sqrt_pos.2 (by norm_num)
  have ht1 := tanh_lt_one (A / 6)
  have ht0 : 0 < tanh (A / 6) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.2 (by positivity)) (cosh_pos _)
  set ε := tanh (A / 6) / √3 with hε
  have hsε : √3 * ε = tanh (A / 6) := mul_div_cancel₀ _ h3.ne'
  have hε0 : 0 < ε := div_pos ht0 h3
  have hex : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → √3 * p.2 < 1 →
      ∃ v, IsGaugeSolution (triangleGauge p.1) p.2 (2 * π / 3) v := fun p h1 h2 h4 =>
    (isConvexGauge_triangleGauge h1).exists_isGaugeSolution (triangleGauge_add_pos h1 h2.le h4.le)
      h2 (by positivity) (periodic_triangleGauge p.1)
  choose! v hv using hex
  have hε1 : ∀ᶠ e in 𝓝 ε, 0 < e ∧ √3 * e < 1 :=
    (eventually_gt_nhds hε0).and ((continuous_const_mul √3).continuousAt.eventually_lt_const
      (hsε.trans_lt ht1))
  have hlim := (tendsto_integral_mul_gaugeWeight_triangleGauge (l := atTop ×ˢ 𝓝 ε)
    (N := Prod.fst) (E := Prod.snd) (v := v) tendsto_fst tendsto_snd hε0 (by rwa [hsε]) (by
      filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_mk hε1] with p hp
      exact hv p hp.1 hp.2.1 hp.2.2)).const_mul A
  have hval : A * (3 * √3 / (2 * ε)) = 9 / 2 * A * coth (A / 6) := by
    have h5 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
    rw [coth_eq_inv_tanh, ← hsε]
    field_simp
    linear_combination 3 * h5
  rw [hval] at hlim
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := eventually_prod_iff.1
    (hlim.eventually (Metric.ball_mem_nhds _ hδ))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hp2.and (Metric.ball_mem_nhds ε hδ)).and hε1)
  -- two values of `ε`, one with a smaller and one with a larger affinity
  have hmem : ∀ e, |e - ε| ≤ η / 2 → (p2 e ∧ |e - ε| < δ) ∧ 0 < e ∧ √3 * e < 1 := fun e he =>
    hball e (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
  have hlo := hmem (ε - η / 2) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hη)])
  have hhi := hmem (ε + η / 2) (by rw [add_sub_cancel_left, abs_of_pos (half_pos hη)])
  have hAε : A = 6 * artanh (√3 * ε) := by
    rw [hsε, artanh_tanh]
    ring
  have h6 := (tendsto_integral_gaugeWeight_triangleGauge tendsto_id tendsto_const_nhds
    hlo.2.1 hlo.2.2).eventually_lt_const (u := A) (by
      rw [hAε]
      refine mul_lt_mul_of_pos_left (artanh_lt_artanh ?_ (by rwa [hsε]) ?_) (by norm_num)
      · linarith [mul_pos h3 hlo.2.1]
      · exact mul_lt_mul_of_pos_left (by linarith) h3)
  have h7 := (tendsto_integral_gaugeWeight_triangleGauge tendsto_id tendsto_const_nhds
    hhi.2.1 hhi.2.2).eventually_const_lt (u := A) (by
      rw [hAε]
      refine mul_lt_mul_of_pos_left (artanh_lt_artanh ?_ hhi.2.2 ?_) (by norm_num)
      · linarith [mul_pos h3 hε0]
      · exact mul_lt_mul_of_pos_left (by linarith) h3)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3, hn⟩ :=
    ((h6.and h7).and (hp1.and (eventually_gt_atTop (0 : ℝ)))).exists
  obtain ⟨e, he, hea⟩ := intermediate_value_Icc (by linarith : ε - η / 2 ≤ ε + η / 2)
    (f := fun ε => ε * ∫ x in 0..2 * π, gaugeWeight (triangleGauge n) ε x)
    (fun e he => by
      have h8 := hmem e (abs_le.2 ⟨by linarith [he.1], by linarith [he.2]⟩)
      exact (continuousAt_affinity hn h8.2.1 h8.2.2).continuousWithinAt) ⟨hn1.le, hn2.le⟩
  have h8 := hmem e (abs_le.2 ⟨by linarith [he.1], by linarith [he.2]⟩)
  refine ⟨n, e, v (n, e), hn, h8.2.1, h8.2.2, ?_, hea, h8.1.2, ?_⟩
  · have h9 := (hv (n, e) hn h8.2.1 h8.2.2).nat_mul 3
    have e3 : ((3 : ℕ) : ℝ) * (2 * π / 3) = 2 * π := by
      push_cast
      ring
    rwa [e3] at h9
  · have := hp hn3 h8.1.1
    rwa [Real.dist_eq] at this

/-- **Cheap clocks**: for every affinity `A > 0` there are diffusions on a circle with this
affinity and with an oscillating mode for which `λ_R A/J` is as close as desired to
`(9/2) A coth (A/6)`, and the ratio of the frequency and the decay rate to `tanh (A/6)/√3`. -/
theorem exists_diffusion_near_triangle {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ (f T P : ℝ → ℝ) (ℓ J : ℝ) (lam : ℂ) (q c : ℝ → ℂ), IsRatchetLandscape f T ℓ
      ∧ IsStationaryRatchet f T ℓ P J ∧ ∫ x in 0..ℓ, P x = 1 ∧ IsDiffusionMode f T ℓ lam q c
      ∧ lam.im ≠ 0 ∧ 0 < J ∧ affinity f T ℓ = A
      ∧ |lam.im / lam.re - tanh (A / 6) / √3| < δ
      ∧ |-lam.re * A / J - 9 / 2 * A * coth (A / 6)| < δ := by
  obtain ⟨n, ε, v, hn, hε0, hε1, hv, hA', hε2, hδ'⟩ := exists_solution_near_triangle hA hδ
  obtain ⟨f, T, P, J, c, h1, h2, h3, h4, h5, h6⟩ := exists_diffusion_of_isGaugeSolution
    (isConvexGauge_triangleGauge hn) (triangleGauge_add_pos hn hε0.le hε1.le) hv
  have hJ : 0 < J := (h2.current_pos_iff h1 h3).2 (by rwa [← affinity, h5, hA'])
  have hre : (-(1 + ε * Complex.I)).re = -1 := by simp
  have him : (-(1 + ε * Complex.I)).im = -ε := by simp
  refine ⟨f, T, P, 2 * π, J, _, _, c, h1, h2, h3, h4, ?_, hJ, h5.trans hA', ?_, ?_⟩
  · rw [him]
    exact neg_ne_zero.2 hε0.ne'
  · rwa [hre, him, neg_div_neg_eq, div_one]
  · rwa [hre, neg_neg, one_mul, h6, div_inv_eq_mul]

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle
