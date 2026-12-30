module

public import PhysicsMath.Mathematics.DampedIntegralLimit
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.Basic

/-!
# The limit of strong friction (Smoluchowski, Kramers)

For a fixed friction coefficient `γ`, a fixed strength `σ` of the random force and a fixed
continuous path `w`, the positions of the Langevin equation converge, as the mass tends to `0`, to
the solution of `X(t) = x₀ + (1/γ) ∫₀ᵗ F(X) + (σ/γ) w(t)`, uniformly on bounded time intervals. This
holds for **every** path of the noise. The initial velocity may depend on the mass, as long as the
initial momentum `m v(0)` tends to `0`.

The reason is the balance of momentum, `x = x₀ + (∫F + σ w)/γ - (m v - m v(0))/γ`, together with
`m v(t) → 0` uniformly, because `w` is uniformly continuous on bounded intervals.

## Physical assumptions
The Langevin equation (`Postulates.lean`), with a Lipschitz force field.

Not covered: a rate of convergence, the velocities themselves (which do not converge), and the
correction terms that appear for a friction that depends on the position.

## Main results
- `exists_norm_sub_le_of_mass_le`: the limit, with explicit quantifiers
- `tendstoUniformlyOn_overdamped`: the same for a family of particles

## References
- H. A. Kramers, *Brownian motion in a field of force and the diffusion model of chemical
  reactions*, Physica **7**, 284 (1940)
- E. Nelson, *Dynamical Theories of Brownian Motion*, Princeton University Press (1967), Ch. 10
-/

@[expose] public section

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped NNReal Topology

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {d : ℕ} {S : Particle} {F : (Fin d → ℝ) → Fin d → ℝ} {K : ℝ≥0} {w x v X : ℝ → Fin d → ℝ}
  {x₀ : Fin d → ℝ} {γ σ T : ℝ}

/-- The momentum is the damped initial momentum, plus the damped integrals of the noise and of the
force along the path. -/
theorem IsForceFieldMotion.momentum_eq (h : IsForceFieldMotion S F w x v) (hF : Continuous F)
    (hw : Continuous w) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    S.mass * v t i = S.mass * (exp (-S.rate * t) * v 0 i)
      + S.noise * dampedSolution S.rate (fun s => w s i) t
      + ∫ s in 0..t, exp (-S.rate * (t - s)) * F (x s) i := by
  have hx : ContinuousOn x (Ici 0) := ((isForceFieldMotion_iff hF).1 h).1
  set G : ℝ → ℝ := fun s => F (x (max s 0)) i with hG
  have hGc : Continuous G := (continuous_apply i).comp (hF.comp
    (hx.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0))
  have hGx : ∀ u, 0 ≤ u → ∀ s ∈ uIcc 0 u, G s = F (x s) i := by
    intro u hu s hs
    rw [uIcc_of_le hu] at hs
    simp only [hG, max_eq_left hs.1]
  have hL : IsLangevinMotion S G (fun s => w s i) (fun s => x s i) (fun s => v s i) := by
    refine ⟨(h i).continuous_velocity, fun u hu => ?_, (h i).position⟩
    rw [intervalIntegral.integral_congr (hGx u hu)]
    exact (h i).momentum u hu
  have hwi : Continuous fun s => w s i := (continuous_apply i).comp hw
  have hvel := hL.velocity_eq S hGc hwi ht
  rw [velocity_eq_add S hGc hwi, noiseIntegral_eq] at hvel
  have hconv : expConvolution S.rate G t = ∫ s in 0..t, exp (-S.rate * (t - s)) * F (x s) i := by
    rw [expConvolution]
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [hGx t ht s hs]
  have hm := S.mass_pos.ne'
  rw [hvel, hconv]
  field_simp

/-- A damped integral of a function bounded by `M` is at most `M` over the damping rate. -/
private theorem norm_integral_exp_mul_le {r M u : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hu : 0 ≤ u)
    {f : ℝ → ℝ} (hf : ∀ s ∈ Ioc 0 u, ‖f s‖ ≤ M) :
    ‖∫ s in 0..u, exp (-r * (u - s)) * f s‖ ≤ M / r := by
  have hle : ‖∫ s in 0..u, exp (-r * (u - s)) * f s‖
      ≤ ∫ s in 0..u, M * exp (-r * (u - s)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hu (ae_of_all _ fun s hs => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf s hs) (Real.exp_pos _).le
  have hint : ∫ s in 0..u, exp (-r * (u - s)) = (1 - exp (-r * u)) / r := by
    have h1 : ∀ s, HasDerivAt (fun s => exp (-r * (u - s)) / r) (exp (-r * (u - s))) s := by
      intro s
      have := ((((hasDerivAt_id s).const_sub u).const_mul (-r)).exp).div_const r
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sub_self, mul_zero, exp_zero, sub_zero]
    ring
  rw [intervalIntegral.integral_const_mul, hint] at hle
  refine hle.trans ?_
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hr]
  exact mul_le_of_le_one_right hM (by linarith [Real.exp_pos (-r * u)])

/-- The momentum, for bounds on the initial momentum, on the damped integral of the noise and on
the force along the path. -/
private theorem norm_momentum_le (hmot : IsForceFieldMotion S F w x v) (hF : Continuous F)
    (hw : Continuous w) {P₀ ν M u : ℝ} (hP₀ : 0 ≤ P₀) (hν : 0 ≤ ν) (hM : 0 ≤ M) (hu : 0 ≤ u)
    (h0 : ∀ i, |S.mass * v 0 i| ≤ P₀)
    (hdamp : ∀ i, |dampedSolution S.rate (fun s => w s i) u| ≤ ν)
    (hFx : ∀ s ∈ Icc 0 u, ‖F (x s)‖ ≤ M) :
    ‖S.mass • v u‖ ≤ P₀ + |S.noise| * ν + M / S.rate := by
  have hr := S.rate_pos
  refine (pi_norm_le_iff_of_nonneg
    (add_nonneg (add_nonneg hP₀ (mul_nonneg (abs_nonneg _) hν))
      (div_nonneg hM hr.le))).2 fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, hmot.momentum_eq hF hw i hu]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [mul_left_comm, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (h0 i)
    exact Real.exp_le_one_iff.2 (by have := mul_nonneg hr.le hu; linarith)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hdamp i) (abs_nonneg _)
  · rw [← Real.norm_eq_abs]
    exact norm_integral_exp_mul_le hr hM hu fun s hs =>
      (norm_le_pi_norm (F (x s)) i).trans (hFx s ⟨hs.1.le, hs.2⟩)

/-- **A bound on the positions that does not depend on a small mass**, by Gronwall's inequality:
`P₀` bounds the initial momentum, `P + M/r` the momentum if `M` bounds the force along the path,
and `N` the noise. -/
private theorem norm_position_le (hF : LipschitzWith K F) (hmot : IsForceFieldMotion S F w x v)
    {T P₀ P N : ℝ} (hT : 0 ≤ T) (hP₀ : 0 ≤ P₀) (hP : 0 ≤ P)
    (h0 : ∀ i, |S.mass * v 0 i| ≤ P₀) (hN : ∀ u ∈ Icc 0 T, ‖S.noise • w u‖ ≤ N)
    (hmom : ∀ M, 0 ≤ M → (∀ s ∈ Icc 0 T, ‖F (x s)‖ ≤ M) → ∀ u ∈ Icc 0 T,
      ‖S.mass • v u‖ ≤ P + S.mass / S.friction * M)
    (hm1 : S.mass ≤ 1)
    (hsmall : S.mass * K * Real.exp (K / S.friction * T) ≤ S.friction ^ 2 / 2) :
    ∀ u ∈ Icc 0 T, ‖x u‖ ≤ 2 * (‖x 0‖ + (P₀ + P + N) / S.friction + T * ‖F 0‖ / S.friction
      + ‖F 0‖ / S.friction ^ 2) * Real.exp (K / S.friction * T) := by
  set γ := S.friction with hγdef
  have hγ : 0 < γ := S.friction_pos
  have hm := S.mass_pos
  set F0 := ‖F 0‖ with hF0
  have hF00 : 0 ≤ F0 := norm_nonneg _
  have hFg : ∀ z, ‖F z‖ ≤ F0 + K * ‖z‖ := by
    intro z
    have h1 := hF.norm_sub_le z 0
    rw [sub_zero] at h1
    have h2 := norm_le_norm_add_norm_sub' (F z) (F 0)
    linarith
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 ⟨le_rfl, hT⟩)
  set E := Real.exp (K / γ * T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set B := ‖x 0‖ + (P₀ + P + N) / γ + T * F0 / γ + F0 / γ ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := fun _ hs => hs.1
  have hxc : ContinuousOn x (Ici 0) := ((isForceFieldMotion_iff hF.continuous).1 hmot).1
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT)
    ((hxc.mono hsub).norm)
  set Sx := ‖x u₀‖ with hSx
  have hSx0 : 0 ≤ Sx := norm_nonneg _
  set M := F0 + K * Sx with hM
  have hM0 : 0 ≤ M := by positivity
  have hMb : ∀ s ∈ Icc 0 T, ‖F (x s)‖ ≤ M := fun s hs =>
    (hFg _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmax hs) K.coe_nonneg))
  set A := ‖x 0‖ + (P₀ + P + N + S.mass / γ * M) / γ + T * F0 / γ with hA
  have hineq : ∀ u ∈ Icc 0 T, ‖x u‖ ≤ A + ∫ s in (0 : ℝ)..u, K / γ * ‖x s‖ := by
    intro u hu
    have hxu : ContinuousOn x (uIcc 0 u) := by
      rw [uIcc_of_le hu.1]
      exact hxc.mono Icc_subset_Ici_self
    have hFi : IntervalIntegrable (fun s => ‖F (x s)‖) volume 0 u :=
      ((hF.continuous.comp_continuousOn hxu).norm).intervalIntegrable
    have hxi : IntervalIntegrable (fun s => K * ‖x s‖) volume 0 u :=
      (continuousOn_const.mul hxu.norm).intervalIntegrable
    have hFint : ∫ s in 0..u, ‖F (x s)‖ ≤ T * F0 + ∫ s in 0..u, K * ‖x s‖ := by
      refine (intervalIntegral.integral_mono_on hu.1 hFi (intervalIntegrable_const.add hxi)
        fun s _ => hFg (x s)).trans ?_
      rw [intervalIntegral.integral_add intervalIntegrable_const hxi,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hu.2 hF00) le_rfl
    set I := ∫ s in 0..u, K * ‖x s‖ with hI
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hu.1 fun _ _ => by positivity
    set c := P₀ + P + N + S.mass / γ * M + T * F0 with hc
    have hcomp : ‖x u - x 0‖ ≤ (c + I) / γ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have hp := (hmot i).position u hu.1
      have hmo := (hmot i).momentum u hu.1
      rw [← hγdef] at hmo
      have heq : x u i - x 0 i = (S.mass * v 0 i - S.mass * v u i
          + (∫ s in 0..u, F (x s) i) + S.noise * w u i) / γ := by
        rw [eq_div_iff hγ.ne', hp, add_sub_cancel_left, hmo]
        ring
      have h1 : |S.mass * v u i| ≤ P + S.mass / γ * M := by
        have := (norm_le_pi_norm (S.mass • v u) i).trans (hmom M hM0 hMb u hu)
        rwa [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] at this
      have h2 : |∫ s in 0..u, F (x s) i| ≤ T * F0 + I := by
        rw [← Real.norm_eq_abs]
        refine le_trans ?_ hFint
        refine intervalIntegral.norm_integral_le_of_norm_le hu.1
          (ae_of_all _ fun s _ => norm_le_pi_norm (F (x s)) i) hFi
      have h3 : |S.noise * w u i| ≤ N := by
        have := (norm_le_pi_norm (S.noise • w u) i).trans (hN u hu)
        rwa [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] at this
      rw [Pi.sub_apply, Real.norm_eq_abs, heq, abs_div, abs_of_pos hγ]
      refine div_le_div_of_nonneg_right ?_ hγ.le
      have h4 := abs_add_le (S.mass * v 0 i - S.mass * v u i + ∫ s in 0..u, F (x s) i)
        (S.noise * w u i)
      have h5 := abs_add_le (S.mass * v 0 i - S.mass * v u i) (∫ s in 0..u, F (x s) i)
      have h6 := abs_sub (S.mass * v 0 i) (S.mass * v u i)
      have h7 := h0 i
      rw [hc]
      linarith
    have hint : ∫ s in (0 : ℝ)..u, K / γ * ‖x s‖ = I / γ := by
      rw [hI, ← intervalIntegral.integral_div]
      exact intervalIntegral.integral_congr fun s _ => by ring
    have h1 := norm_le_norm_add_norm_sub' (x u) (x 0)
    have h3 : (c + I) / γ = (P₀ + P + N + S.mass / γ * M) / γ + T * F0 / γ + I / γ := by
      rw [hc, add_div, add_div _ (T * F0)]
    rw [hint, hA]
    linarith
  have hgr := le_mul_exp_of_le_add_integral_Icc (f := fun s => ‖x s‖) (A := A) (c := K / γ)
    (T := T) (hxc.mono hsub).norm (div_nonneg K.coe_nonneg hγ.le)
    (fun _ _ => norm_nonneg _) hineq hu₀
  have hexp : Real.exp (K / γ * u₀) ≤ E :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu₀.2 (div_nonneg K.coe_nonneg hγ.le))
  have hA0 : 0 ≤ A := by positivity
  have hAB : A ≤ B + S.mass * K / γ ^ 2 * Sx := by
    have h1 : S.mass / γ * M / γ ≤ F0 / γ ^ 2 + S.mass * K / γ ^ 2 * Sx := by
      have h2 : S.mass / γ * M / γ = S.mass * F0 / γ ^ 2 + S.mass * K / γ ^ 2 * Sx := by
        rw [hM]
        field_simp
      rw [h2]
      exact add_le_add (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left hF00 hm1) (by positivity)) le_rfl
    rw [hA, hB, add_div _ (S.mass / γ * M)]
    linarith
  have hSxR : Sx ≤ 2 * B * E := by
    have h1 : Sx ≤ (B + S.mass * K / γ ^ 2 * Sx) * E :=
      hgr.trans ((mul_le_mul_of_nonneg_left hexp hA0).trans
        (mul_le_mul_of_nonneg_right hAB hE0.le))
    have h2 : S.mass * K / γ ^ 2 * Sx * E ≤ 1 / 2 * Sx := by
      have h3 : S.mass * K * E / γ ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hSx0
      refine le_of_eq_of_le ?_ h4
      ring
    linear_combination 2 * h1 + 2 * h2
  exact fun u hu => (hmax hu).trans hSxR

/-- The positions of the Langevin equation solve the overdamped equation, with a noise that
differs from `(σ/γ) w` by the change of the momentum. -/
private theorem isDrivenSolution_position (hF : Continuous F)
    (hmot : IsForceFieldMotion S F w x v) :
    IsDrivenSolution (fun z => S.friction⁻¹ • F z)
      (fun s => (S.noise / S.friction) • w s - (S.mass / S.friction) • (v s - v 0)) (x 0) x := by
  have hxc : ContinuousOn x (Ici 0) := ((isForceFieldMotion_iff hF).1 hmot).1
  refine ⟨hxc, fun u hu => funext fun i => ?_⟩
  have hxu : ContinuousOn x (uIcc 0 u) := by
    rw [uIcc_of_le hu]
    exact hxc.mono Icc_subset_Ici_self
  have hFi : IntervalIntegrable (fun s => S.friction⁻¹ • F (x s)) volume 0 u :=
    ((hF.comp_continuousOn hxu).const_smul S.friction⁻¹ :).intervalIntegrable
  have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ)
    i).intervalIntegral_comp_comm hFi
  simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul] at hcomp
  have hp := (hmot i).position u hu
  have hmo := (hmot i).momentum u hu
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hcomp]
  have hγ' := S.friction_pos.ne'
  field_simp
  linear_combination S.friction * hp + hmo

/-- **The limit of strong friction**: for every `ε > 0` the positions of all particles with friction
`γ`, noise strength `σ`, a small enough mass `m` and a small enough initial momentum `m v(0)` stay
within `ε` of the overdamped motion on `[0, T]`, for the same path `w` of the noise. -/
theorem exists_norm_sub_le_of_mass_le (hF : LipschitzWith K F) (hγ : 0 < γ) (hw : Continuous w)
    (hw0 : w 0 = 0) (hX : IsOverdampedMotion γ σ F w x₀ X) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (S : Particle) (x v : ℝ → Fin d → ℝ), S.friction = γ → S.noise = σ → S.mass ≤ η →
      (∀ i, |S.mass * v 0 i| ≤ η) → IsForceFieldMotion S F w x v → x 0 = x₀ →
      ∀ t ∈ Icc 0 T, ‖x t - X t‖ ≤ ε := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨1, one_pos, fun S x v _ _ _ _ _ _ t ht => absurd (ht.1.trans ht.2) (not_le.2 hT)⟩
  obtain ⟨Mw, hMw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hw.continuousOn
  have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans (hMw 0 ⟨le_rfl, hT⟩)
  set F0 := ‖F 0‖ with hF0
  have hF00 : 0 ≤ F0 := norm_nonneg _
  have hFg : ∀ z, ‖F z‖ ≤ F0 + K * ‖z‖ := by
    intro z
    have h1 := hF.norm_sub_le z 0
    rw [sub_zero] at h1
    have h2 := norm_le_norm_add_norm_sub' (F z) (F 0)
    linarith
  set E := Real.exp (K / γ * T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set B := ‖x₀‖ + (2 + |σ| + |σ| * Mw) / γ + T * F0 / γ + F0 / γ ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set R := 2 * B * E with hR
  set G := F0 + K * R with hG
  have hG0 : 0 ≤ G := by positivity
  -- the bound that the momentum has to satisfy
  set θ := ε * γ / (2 * E) with hθ
  have hθ0 : 0 < θ := by positivity
  set ν := min 1 (θ / (2 * (|σ| + 1))) with hν
  have hν0 : 0 < ν := lt_min one_pos (by positivity)
  choose κ₀ hκ₀ hdamp using fun i : Fin d =>
    exists_abs_dampedSolution_le (g := fun s => w s i) ((continuous_apply i).comp hw)
      (by simp [hw0]) T hν0
  set κ := 1 + ∑ i, κ₀ i with hκ
  have hκ0 : 0 < κ := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hκ₀ i).le)
  have hκi : ∀ i, κ₀ i ≤ κ := fun i =>
    (Finset.single_le_sum (fun j _ => (hκ₀ j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  set η := min 1 (min (γ / κ) (min (γ ^ 2 / (2 * (K + 1) * E))
    (min (θ / 8) (γ * θ / (4 * (G + 1)))))) with hη
  have hη0 : 0 < η := by
    refine lt_min one_pos (lt_min (div_pos hγ hκ0) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  refine ⟨η, hη0, fun S x v hSγ hSσ hSm hSv hmot hx0 t ht => ?_⟩
  obtain ⟨hη1, hηκ, hηE, hηθ, hηG⟩ : η ≤ 1 ∧ η ≤ γ / κ ∧ η ≤ γ ^ 2 / (2 * (K + 1) * E) ∧
      η ≤ θ / 8 ∧ η ≤ γ * θ / (4 * (G + 1)) := by
    refine ⟨min_le_left _ _, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hη, min_le_iff, le_refl, true_or, or_true]
  have hm := S.mass_pos
  have hrate : κ ≤ S.rate := by
    rw [Particle.rate, hSγ, le_div_iff₀ hm]
    have := (le_div_iff₀ hκ0).1 (hSm.trans hηκ)
    linarith
  have hr0 : 0 < S.rate := S.rate_pos
  -- the momentum, for a bound `M` on the force along the path
  have hmom : ∀ M, 0 ≤ M → (∀ s ∈ Icc 0 T, ‖F (x s)‖ ≤ M) → ∀ u ∈ Icc 0 T,
      ‖S.mass • v u‖ ≤ η + |σ| * ν + S.mass / γ * M := by
    intro M hM0 hM u hu
    have h := norm_momentum_le hmot hF.continuous hw hη0.le hν0.le hM0 hu.1 hSv
      (fun i => hdamp i _ ((hκi i).trans hrate) u hu)
      fun s hs => hM s ⟨hs.1, hs.2.trans hu.2⟩
    have h' : M / S.rate = S.mass / γ * M := by
      rw [Particle.rate, hSγ]
      field_simp
    rwa [hSσ, h'] at h
  -- a bound on the positions that does not depend on the mass
  have hRb : ∀ u ∈ Icc 0 T, ‖x u‖ ≤ R := by
    have hsmall : S.mass * K * E ≤ γ ^ 2 / 2 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K + 1) * E)).1 (hSm.trans hηE)
      nlinarith [mul_nonneg hm.le hE0.le]
    have hN : ∀ u ∈ Icc 0 T, ‖S.noise • w u‖ ≤ |σ| * Mw := fun u hu => by
      rw [norm_smul, hSσ, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hMw u hu) (abs_nonneg _)
    have hmom' : ∀ M, 0 ≤ M → (∀ s ∈ Icc 0 T, ‖F (x s)‖ ≤ M) → ∀ u ∈ Icc 0 T,
        ‖S.mass • v u‖ ≤ (1 + |σ|) + S.mass / S.friction * M := fun M hM0 hM u hu => by
      have h1 : |σ| * ν ≤ |σ| := mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)
      rw [hSγ]
      exact (hmom M hM0 hM u hu).trans (by linarith)
    intro u hu
    have h := norm_position_le hF hmot hT zero_le_one (by positivity : (0 : ℝ) ≤ 1 + |σ|)
      (fun i => (hSv i).trans hη1) hN hmom' (hSm.trans hη1) (by rw [hSγ]; exact hsmall) u hu
    rw [hSγ, hx0] at h
    have e : 1 + (1 + |σ|) + |σ| * Mw = 2 + |σ| + |σ| * Mw := by ring
    rwa [e] at h
  have hGb : ∀ s ∈ Icc 0 T, ‖F (x s)‖ ≤ G := fun s hs =>
    (hFg _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hRb s hs) K.coe_nonneg))
  -- the positions solve the overdamped equation up to the momentum
  set n' : ℝ → Fin d → ℝ := fun s => (σ / γ) • w s - (S.mass / γ) • (v s - v 0) with hn'
  have hx' : IsDrivenSolution (fun z => γ⁻¹ • F z) n' x₀ x := by
    have h := isDrivenSolution_position hF.continuous hmot
    rwa [hSγ, hSσ, hx0] at h
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ≥0, (K' : ℝ) = K / γ ∧ LipschitzWith K' fun z => γ⁻¹ • F z := by
    refine ⟨NNReal.mk (K / γ) (div_nonneg K.coe_nonneg hγ.le), NNReal.coe_mk _ _,
      LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [NNReal.coe_mk]
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hγ.le), div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF.dist_le_mul a b) (inv_nonneg.2 hγ.le)
  have hn : ∀ s ∈ Icc 0 T, ‖(σ / γ) • w s - n' s‖ ≤ θ / γ := by
    intro s hs
    have h1 : (σ / γ) • w s - n' s = γ⁻¹ • (S.mass • v s - S.mass • v 0) := by
      rw [hn']
      simp only [sub_sub_cancel]
      rw [← smul_sub, smul_smul, inv_mul_eq_div]
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hγ.le
    have h2 := hmom G hG0 hGb s hs
    have h3 : ‖S.mass • v 0‖ ≤ η := by
      refine (pi_norm_le_iff_of_nonneg hη0.le).2 fun i => ?_
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      exact hSv i
    have h4 : |σ| * ν ≤ θ / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h5 : S.mass / γ * G ≤ θ / 4 := by
      have h6 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (G + 1))).1 (hSm.trans hηG)
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hγ (by norm_num)]
      nlinarith
    have h7 := norm_sub_le (S.mass • v s) (S.mass • v 0)
    linarith
  have hfin := IsDrivenSolution.norm_sub_le hX hx' (K := K') (T := T) (δ := θ / γ) hK'.2 hn ht
  rw [sub_self, norm_zero, zero_add, norm_sub_rev, hK'.1] at hfin
  have hexp : Real.exp (K / γ * t) ≤ E :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (div_nonneg K.coe_nonneg hγ.le))
  refine hfin.trans ((mul_le_mul_of_nonneg_left hexp (div_nonneg hθ0.le hγ.le)).trans ?_)
  have h1 : θ / γ * E = ε / 2 := by
    rw [hθ]
    field_simp
  linarith

/-- **The limit of strong friction** for a family of particles with friction `γ` and noise strength
`σ` whose mass and initial momentum tend to `0`: their positions converge to the overdamped motion,
uniformly on `[0, T]`. -/
theorem tendstoUniformlyOn_overdamped {ι : Type*} {l : Filter ι} {S : ι → Particle}
    {x v : ι → ℝ → Fin d → ℝ} (hF : LipschitzWith K F) (hγ : 0 < γ) (hw : Continuous w)
    (hw0 : w 0 = 0) (hX : IsOverdampedMotion γ σ F w x₀ X) (T : ℝ)
    (hfriction : ∀ j, (S j).friction = γ) (hnoise : ∀ j, (S j).noise = σ)
    (hmass : Tendsto (fun j => (S j).mass) l (𝓝 0))
    (hmomentum : Tendsto (fun j => (S j).mass • v j 0) l (𝓝 0))
    (hmot : ∀ j, IsForceFieldMotion (S j) F w (x j) (v j)) (hx0 : ∀ j, x j 0 = x₀) :
    TendstoUniformlyOn x X l (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, h⟩ := exists_norm_sub_le_of_mass_le hF hγ hw hw0 hX T (half_pos hε)
  have h1 : ∀ᶠ j in l, (S j).mass < η := hmass.eventually_lt_const hη
  have h2 : ∀ᶠ j in l, ‖(S j).mass • v j 0‖ < η := by
    have := hmomentum.norm
    rw [norm_zero] at this
    exact this.eventually_lt_const hη
  filter_upwards [h1, h2] with j hj1 hj2 t ht
  rw [dist_comm, dist_eq_norm]
  refine (h (S j) (x j) (v j) (hfriction j) (hnoise j) hj1.le (fun i => ?_) (hmot j) (hx0 j) t
    ht).trans_lt (half_lt_self hε)
  have := (norm_le_pi_norm ((S j).mass • v j 0) i).trans hj2.le
  rwa [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] at this

end PhysicsMath.StatisticalMechanics.BrownianMotion
