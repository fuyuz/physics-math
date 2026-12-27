module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PhysicsMath.ClassicalMechanics.Kepler.EllipticMotion

/-!
# Every bound orbit is elliptic: Kepler's third law

A motion in the potential `-k/‖x‖` with `k > 0`, negative energy and nonzero angular momentum is, on
every open interval of times, one of the elliptic motions of `Kepler/EllipticMotion.lean`: the
position and velocity at one time determine `e`, `P`, `Q` and the time of periapsis, and solutions of
`m x'' = -k x/‖x‖³` are determined by their position and velocity at one time.

Hence such a motion that is defined for all times is periodic, and its smallest period is
`T = 2π √(m a³/k)` with the semi-major axis `a = k/(2|E|)`: **Kepler's third law**.

Collision orbits (`ℓ = 0`) reach the centre in a finite time and are not defined for all times;
they are not covered. Orbits of nonnegative energy are not parametrized here.

## Physical assumptions
- The principle of stationary action on an open set of times, `IsStationaryOn` (from
  `Lagrangian/Postulates.lean`).

The system itself is an input: a particle of mass `m` in the potential `-k/‖x‖`.

## Main results
- `eqOn_of_hasDerivAt`: uniqueness of solutions of a `C¹` differential equation
- `exists_eqOn_ellipsePosition`: every bound orbit is an elliptic motion
- `periodic_of_isStationary`, `eq_int_mul_period`: the period of a bound motion

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §15
-/

@[expose] public section

open Real Set Filter
open scoped InnerProductSpace Topology

namespace PhysicsMath.ClassicalMechanics.Kepler

open Newtonian Lagrangian

/-- Two solutions of `y' = f(y)` with a `C¹` vector field `f` on an open set, during an open
interval of times, that agree at one time agree at all times. -/
theorem eqOn_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → F}
    {U : Set F} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {y z : ℝ → F} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s)
    (hy : ∀ t ∈ s, y t ∈ U ∧ HasDerivAt y (f (y t)) t)
    (hz : ∀ t ∈ s, z t ∈ U ∧ HasDerivAt z (f (z t)) t) {t₀ : ℝ} (h₀ : t₀ ∈ s)
    (h : y t₀ = z t₀) : EqOn y z s := by
  have local_unique : ∀ t ∈ s, y t = z t → y =ᶠ[𝓝 t] z := by
    intro t ht heq
    obtain ⟨K, V, hV, hK⟩ := (hf.contDiffAt (hU.mem_nhds (hy t ht).1)).exists_lipschitzOnWith
    have hmem : ∀ w : ℝ → F, (∀ r ∈ s, w r ∈ U ∧ HasDerivAt w (f (w r)) r) → w t = y t →
        ∀ᶠ r in 𝓝 t, HasDerivAt w (f (w r)) r ∧ w r ∈ V := by
      intro w hw hwt
      have hcont : ContinuousAt w t := (hw t ht).2.continuousAt
      filter_upwards [hs.mem_nhds ht, hcont.preimage_mem_nhds (hwt ▸ hV)] with r hr hr'
      exact ⟨(hw r hr).2, hr'⟩
    exact ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => V) (K := K)
      (Eventually.of_forall fun _ => hK) (hmem y hy rfl) (hmem z hz heq.symm) heq
  have hsub : s ⊆ {t | y =ᶠ[𝓝 t] z} := by
    refine hs'.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨t₀, h₀, local_unique t₀ h₀ h⟩ ?_
    rintro t ⟨htc, ht⟩
    refine local_unique t ht ?_
    have : (𝓝[{t | y =ᶠ[𝓝 t] z}] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 htc
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hy t ht).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hz t ht).2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t | y =ᶠ[𝓝 t] z}))) ?_
    exact eventually_nhdsWithin_of_forall fun r hr => hr.self_of_nhds
  exact fun t ht => (hsub ht).self_of_nhds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector field `(x, v) ↦ (v, -c x/‖x‖³)` of the inverse-square law is `C¹` away from the
centre. -/
theorem contDiffOn_inverseSquare (c : ℝ) :
    ContDiffOn ℝ 1 (fun y : E × E => (y.2, -(c / ‖y.1‖ ^ 3) • y.1)) {y | y.1 ≠ 0} := by
  intro y hy
  have hn : ContDiffAt ℝ 1 (fun y : E × E => ‖y.1‖) y :=
    (contDiffAt_norm ℝ hy).comp y contDiffAt_fst
  refine (contDiffAt_snd.prodMk (ContDiffAt.smul ?_ contDiffAt_fst)).contDiffWithinAt
  exact (contDiffAt_const.div (hn.pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.2 hy))).neg

/-- An orthonormal basis of the plane spanned by `x` and `v`, adapted to a unit vector `P` of the
plane: the second vector `Q` points in the direction of the motion. Also the components of `x` and
`v`. -/
theorem exists_orbit_basis {x v P : E} (hD : 0 < arealSq x v) (hP : ‖P‖ = 1) {c d : ℝ}
    (hPc : P = c • x + d • v) :
    ∃ Q : E, ‖Q‖ = 1 ∧ ⟪P, Q⟫_ℝ = 0
      ∧ x = ⟪x, P⟫_ℝ • P + (-d * √(arealSq x v)) • Q
      ∧ v = ⟪v, P⟫_ℝ • P + (c * √(arealSq x v)) • Q := by
  set D := arealSq x v with hDdef
  set w := wedge x v P with hw
  have hsD : √D ≠ 0 := (sqrt_pos.2 hD).ne'
  have hsq : √D ^ 2 = D := sq_sqrt hD.le
  have hPP : c ^ 2 * ‖x‖ ^ 2 + 2 * c * d * ⟪x, v⟫_ℝ + d ^ 2 * ‖v‖ ^ 2 = 1 := by
    have h : ⟪P, P⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hP, one_pow]
    rw [hPc] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x v] at h
    simp only [real_inner_self_eq_norm_sq] at h
    linear_combination h
  have hxP : ⟪x, P⟫_ℝ = c * ‖x‖ ^ 2 + d * ⟪x, v⟫_ℝ := by
    rw [hPc, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hvP : ⟪v, P⟫_ℝ = c * ⟪x, v⟫_ℝ + d * ‖v‖ ^ 2 := by
    rw [hPc, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm x v]
  have hwx : ⟪x, w⟫_ℝ = -d * D := by
    rw [hw, wedge, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hxP, hvP, hDdef, arealSq]
    ring
  have hwv : ⟪v, w⟫_ℝ = c * D := by
    rw [hw, wedge, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm x v, hxP, hvP, hDdef, arealSq]
    ring
  have hPw : ⟪P, w⟫_ℝ = 0 := by
    rw [hw, wedge, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm x P, real_inner_comm v P]
    ring
  have hww : ⟪w, w⟫_ℝ = D := by
    calc ⟪w, w⟫_ℝ = ⟪⟪x, P⟫_ℝ • v - ⟪v, P⟫_ℝ • x, w⟫_ℝ := rfl
      _ = D := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hwv, hwx, hxP, hvP]
        linear_combination D * hPP
  refine ⟨(√D)⁻¹ • w, ?_, ?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
      real_inner_smul_left, real_inner_smul_right, hww, one_pow]
    field_simp
    exact hsq.symm
  · rw [real_inner_smul_right, hPw, mul_zero]
  · have hQ : (-d * √D) • (√D)⁻¹ • w = (-d) • w := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hsD, mul_one]
    rw [hQ, hw, wedge, hxP, hvP, hPc]
    match_scalars
    · linear_combination -hPP
    · ring
  · have hQ : (c * √D) • (√D)⁻¹ • w = c • w := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hsD, mul_one]
    rw [hQ, hw, wedge, hxP, hvP, hPc]
    match_scalars
    · linear_combination -hPP
    · ring

/-- **Matching an ellipse to initial conditions**: a state of negative energy with nonzero angular
momentum is the state of an elliptic motion at the time `t₁`. -/
theorem exists_ellipse_state {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x v : E} (hx : x ≠ 0)
    (hE : energy m k x v < 0) (hℓ : angularMomentumNorm m x v ≠ 0) (t₁ : ℝ) :
    ∃ (e ω t₀ : ℝ) (P Q : E), IsEllipseData (k / (-2 * energy m k x v)) e ω P Q
      ∧ ω ^ 2 * (k / (-2 * energy m k x v)) ^ 3 = k / m
      ∧ ellipsePosition (k / (-2 * energy m k x v)) e ω t₀ P Q t₁ = x
      ∧ ellipseVelocity (k / (-2 * energy m k x v)) e ω t₀ P Q t₁ = v := by
  set a := k / (-2 * energy m k x v) with ha
  set ev := eccentricityVector m k x v with hev
  set e := ‖ev‖ with he
  set D := arealSq x v with hDdef
  have hD : 0 < D := by
    refine (arealSq_nonneg x v).lt_of_ne fun h => hℓ ?_
    rw [angularMomentumNorm, ← h, sqrt_zero, mul_zero]
  have he1 : e < 1 := norm_eccentricityVector_lt_one hm hk.ne' hx hE hℓ
  have he0 : 0 ≤ e := norm_nonneg _
  have ha0 : 0 < a := div_pos hk (by linarith)
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  -- the direction of the periapsis
  obtain ⟨P, hP, ⟨c, d, hPc⟩, hevP⟩ : ∃ P : E, ‖P‖ = 1 ∧ (∃ c d : ℝ, P = c • x + d • v)
      ∧ ev = e • P := by
    by_cases h : ev = 0
    · refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx, ⟨‖x‖⁻¹, 0, by rw [zero_smul, add_zero]⟩, ?_⟩
      rw [he, h, norm_zero, zero_smul]
    · have hne : e ≠ 0 := by rwa [he, Ne, norm_eq_zero]
      refine ⟨e⁻¹ • ev, norm_smul_inv_norm h,
        ⟨e⁻¹ * (m / k * ‖v‖ ^ 2 - ‖x‖⁻¹), -(e⁻¹ * (m / k * ⟪x, v⟫_ℝ)), ?_⟩,
        (smul_inv_smul₀ hne ev).symm⟩
      rw [hev, eccentricityVector]
      module
  obtain ⟨Q, hQ, hPQ, hxdec, hvdec⟩ := exists_orbit_basis hD hP hPc
  rw [← hDdef] at hxdec hvdec
  set α := ⟪x, P⟫_ℝ with hα
  set β := -d * √D with hβ
  set γ := ⟪v, P⟫_ℝ with hγ
  set δ := c * √D with hδ
  set ω := √(k / (m * a ^ 3)) with hω
  have hω0 : 0 < ω := sqrt_pos.2 (div_pos hk (mul_pos hm (pow_pos ha0 3)))
  have h3 : ω ^ 2 * a ^ 3 = k / m := by
    rw [hω, sq_sqrt (div_pos hk (mul_pos hm (pow_pos ha0 3))).le]
    have := ha0.ne'
    field_simp
  have hdata : IsEllipseData a e ω P Q := ⟨ha0, he0, he1, hω0, hP, hQ, hPQ⟩
  set b := √(1 - e ^ 2) with hb
  have hb2 : b ^ 2 = 1 - e ^ 2 := hdata.sq_sqrt_one_sub
  have hb0 : 0 < b := hdata.sqrt_one_sub_pos
  -- the semi-latus rectum is `a (1 - e²)`
  have hp : m * D / k = a * b ^ 2 := by
    have h := norm_eccentricityVector_sq (v := v) hm hk.ne' hx
    rw [← hev, ← he, angularMomentumNorm_sq, ← hDdef] at h
    rw [hb2, h, ha]
    have hm' := hm.ne'
    have hk' := hk.ne'
    have hE0 := hE.ne
    field_simp
    ring
  have horb : ‖x‖ + e * α = a * b ^ 2 := by
    have h := orbit_eq (v := v) hm hk.ne' hx
    rw [← hev, hevP, real_inner_smul_left, real_inner_comm x P, ← hα, angularMomentumNorm_sq,
      ← hDdef] at h
    rw [h, ← hp]
    have hm' := hm.ne'
    field_simp
  have hαβ : α ^ 2 + β ^ 2 = ‖x‖ ^ 2 := by
    have h := hdata.inner_comb α β α β
    rw [← hxdec, real_inner_self_eq_norm_sq] at h
    linear_combination -h
  -- the point of the unit circle that gives the eccentric anomaly
  set cs := α / a + e with hcs
  set sn := β / (a * b) with hsn
  have hcirc : cs ^ 2 + sn ^ 2 = 1 := by
    have ha' := ha0.ne'
    have hb' := hb0.ne'
    have hrr : ‖x‖ = a * b ^ 2 - e * α := by linear_combination horb
    have hβ2 : β ^ 2 = (a * b ^ 2 - e * α) ^ 2 - α ^ 2 := by
      rw [← hrr]
      linear_combination hαβ
    rw [hcs, hsn, div_pow β, hβ2]
    field_simp
    linear_combination (a ^ 2 * b ^ 2 + α ^ 2) * hb2
  obtain ⟨u, hcu, hsu⟩ : ∃ u : ℝ, cos u = cs ∧ sin u = sn := by
    set z : ℂ := ⟨cs, sn⟩ with hz
    have hz1 : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      change √(cs * cs + sn * sn) = 1
      rw [← sq, ← sq, hcirc, sqrt_one]
    have hz0 : z ≠ 0 := by
      rw [← norm_ne_zero_iff, hz1]
      exact one_ne_zero
    refine ⟨z.arg, ?_, ?_⟩
    · rw [Complex.cos_arg hz0, hz1, div_one]
    · rw [Complex.sin_arg, hz1, div_one]
  set t₀ := t₁ - (u - e * sin u) / ω with ht₀
  have hu : eccentricAnomaly e (ω * (t₁ - t₀)) = u := by
    refine eccentricAnomaly_eq hdata.abs_e_lt_one ?_
    rw [ht₀, sub_sub_cancel, mul_div_cancel₀ _ hω0.ne']
  have hα' : α = a * (cs - e) := by
    have ha' := ha0.ne'
    rw [hcs]
    field_simp
    ring
  have hβ' : β = a * b * sn := by
    have ha' := ha0.ne'
    have hb' := hb0.ne'
    rw [hsn]
    field_simp
  have hrc : ‖x‖ = a * (1 - e * cs) := by
    linear_combination horb - e * hα' + a * hb2
  have hcs1 : 1 - e * cs ≠ 0 := by
    rw [← hcu]
    exact (one_sub_mul_cos_pos hdata.abs_e_lt_one u).ne'
  -- the components of the velocity
  have hsD : √D = b * a ^ 2 * ω := by
    have h : D = (b * a ^ 2 * ω) ^ 2 := by
      have h' : D = a * b ^ 2 * k / m := by
        rw [← hp]
        have hm' := hm.ne'
        have hk' := hk.ne'
        field_simp
      rw [h']
      linear_combination (-(a * b ^ 2)) * h3
    rw [h, sqrt_sq (by positivity)]
  have hevP' : ⟪ev, P⟫_ℝ = e := by
    rw [hevP, real_inner_smul_left, real_inner_self_eq_norm_sq, hP, one_pow, mul_one]
  have hevQ : ⟪ev, Q⟫_ℝ = 0 := by
    rw [hevP, real_inner_smul_left, hPQ, mul_zero]
  have hsD2 : √D ^ 2 = D := sq_sqrt hD.le
  have hsD0 : √D ≠ 0 := (sqrt_pos.2 hD).ne'
  have hcomb : ‖v‖ ^ 2 • x - ⟪x, v⟫_ℝ • v = (√D * δ) • P + (-(√D * γ)) • Q := by
    have hC : ‖v‖ ^ 2 = γ ^ 2 + δ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hvdec]
      rw [hdata.inner_comb]
      ring
    have hB : ⟪x, v⟫_ℝ = α * γ + β * δ := by
      conv_lhs => rw [hxdec, hvdec]
      rw [hdata.inner_comb]
    have hh : √D = α * δ - β * γ := by
      have h1 : c * α + d * γ = 1 := by
        have h : ⟪P, P⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hP, one_pow]
        conv_lhs at h => arg 2; rw [hPc]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h
        exact h
      rw [hδ, hβ]
      linear_combination -(√D) * h1
    rw [hC, hB]
    conv_lhs => rw [hxdec, hvdec]
    rw [hh]
    module
  have hev' : ev = (m / k) • ((√D * δ) • P + (-(√D * γ)) • Q) - ‖x‖⁻¹ • (α • P + β • Q) := by
    rw [← hcomb, ← hxdec]
    rfl
  have hev'' : ev = (m / k * (√D * δ) - ‖x‖⁻¹ * α) • P
      + (m / k * -(√D * γ) - ‖x‖⁻¹ * β) • Q := by
    rw [hev']
    module
  have hδ' : m / k * (√D * δ) - α / ‖x‖ = e := by
    have h := hdata.inner_comb (m / k * (√D * δ) - ‖x‖⁻¹ * α)
      (m / k * -(√D * γ) - ‖x‖⁻¹ * β) 1 0
    rw [one_smul, zero_smul, add_zero, mul_one, mul_zero, add_zero, ← hev'', hevP'] at h
    rw [h]
    ring
  have hγ' : m / k * -(√D * γ) - β / ‖x‖ = 0 := by
    have h := hdata.inner_comb (m / k * (√D * δ) - ‖x‖⁻¹ * α)
      (m / k * -(√D * γ) - ‖x‖⁻¹ * β) 0 1
    rw [one_smul, zero_smul, zero_add, mul_one, mul_zero, zero_add, ← hev'', hevQ] at h
    rw [h]
    ring
  clear_value a ω b α β γ δ cs sn
  have hkm : k = m * (ω ^ 2 * a ^ 3) := by
    rw [h3]
    have hm' := hm.ne'
    field_simp
  have hγ'' : γ = -(a * ω / (1 - e * cs)) * sn := by
    have hm' := hm.ne'
    have hω' := hω0.ne'
    have ha' := ha0.ne'
    have hb' := hb0.ne'
    have h := hγ'
    rw [hsD, hβ', hrc, hkm] at h
    field_simp at h ⊢
    linear_combination (norm := (field_simp; ring)) (-(1 / b)) * h
  have hδ'' : δ = a * ω / (1 - e * cs) * (b * cs) := by
    have hm' := hm.ne'
    have hω' := hω0.ne'
    have ha' := ha0.ne'
    have hb' := hb0.ne'
    have h := hδ'
    rw [hsD, hα', hrc, hkm] at h
    linear_combination (norm := skip) (a * ω / b) * h - a * ω * cs / (b * (1 - e * cs)) * hb2
    field_simp
    ring
  refine ⟨e, ω, t₀, P, Q, hdata, h3, ?_, ?_⟩
  · rw [ellipsePosition, hu, hcu, hsu, ← hb, ← hα', ← hβ', ← hxdec]
  · rw [ellipseVelocity, hu, hcu, hsu, ← hb]
    conv_rhs => rw [hvdec, hγ'', hδ'']
    module

variable [CompleteSpace E] {m k : ℝ} {hm : 0 < m} {x : ℝ → E} {s : Set ℝ} {t₁ : ℝ}

/-- **Every bound orbit is elliptic**: a stationary path with negative energy and nonzero angular
momentum at one time `t₁` of an open interval `s` agrees on `s` with an elliptic motion with the
semi-major axis `a = k/(-2 E)` and `ω² a³ = k/m`. -/
theorem exists_eqOn_ellipsePosition (hk : 0 < k)
    (hx : IsStationaryOn (keplerLagrangian E m k hm) s x) (hs : IsPreconnected s) (h₁ : t₁ ∈ s)
    (hE : energy m k (x t₁) (deriv x t₁) < 0)
    (hℓ : angularMomentumNorm m (x t₁) (deriv x t₁) ≠ 0) :
    ∃ (e ω t₀ : ℝ) (P Q : E),
      IsEllipseData (k / (-2 * energy m k (x t₁) (deriv x t₁))) e ω P Q
      ∧ ω ^ 2 * (k / (-2 * energy m k (x t₁) (deriv x t₁))) ^ 3 = k / m
      ∧ EqOn x (ellipsePosition (k / (-2 * energy m k (x t₁) (deriv x t₁))) e ω t₀ P Q) s := by
  set a := k / (-2 * energy m k (x t₁) (deriv x t₁)) with ha
  obtain ⟨e, ω, t₀, P, Q, hdata, h3, hpos, hvel⟩ :=
    exists_ellipse_state hm hk (newton_kepler hx h₁).1 hE hℓ t₁
  rw [← ha] at hdata h3 hpos hvel
  refine ⟨e, ω, t₀, P, Q, hdata, h3, ?_⟩
  have h := eqOn_of_hasDerivAt (U := {y : E × E | y.1 ≠ 0})
    (f := fun y => (y.2, -((k / m) / ‖y.1‖ ^ 3) • y.1))
    (isOpen_ne.preimage continuous_fst) (contDiffOn_inverseSquare (k / m))
    (y := fun t => (x t, deriv x t))
    (z := fun t => (ellipsePosition a e ω t₀ P Q t, ellipseVelocity a e ω t₀ P Q t))
    hx.isOpen hs (fun t ht => ?_) (fun t _ => ?_) h₁ (by simp only [hpos, hvel])
  · exact fun t ht => congrArg Prod.fst (h ht)
  · obtain ⟨h0, hd, hdd, hacc⟩ := newton_kepler hx ht
    refine ⟨h0, hd.prodMk (hdd.congr_deriv ?_)⟩
    rw [hacc, div_div]
  · refine ⟨hdata.ellipsePosition_ne_zero t, (hdata.hasDerivAt_ellipsePosition t).prodMk
      ((hdata.hasDerivAt_ellipseVelocity t).congr_deriv ?_)⟩
    rw [h3]

/-- **Kepler's third law** for every bound motion: a motion for all times with negative energy `E`
and nonzero angular momentum has the period `T = 2π √(m a³/k)` with `a = k/(-2 E)`. -/
theorem periodic_of_isStationary (hk : 0 < k) (hx : IsStationary (keplerLagrangian E m k hm) x)
    (hE : energy m k (x t₁) (deriv x t₁) < 0)
    (hℓ : angularMomentumNorm m (x t₁) (deriv x t₁) ≠ 0) :
    Function.Periodic x
      (2 * π * √(m * (k / (-2 * energy m k (x t₁) (deriv x t₁))) ^ 3 / k)) := by
  set a := k / (-2 * energy m k (x t₁) (deriv x t₁)) with ha
  obtain ⟨e, ω, t₀, P, Q, hdata, h3, heq⟩ := exists_eqOn_ellipsePosition hk
    (isStationary_iff_isStationaryOn_univ.1 hx) isPreconnected_univ (mem_univ t₁) hE hℓ
  rw [← ha] at hdata h3 heq
  have hxeq : x = ellipsePosition a e ω t₀ P Q := funext fun t => heq (mem_univ t)
  have hT : 2 * π * √(m * a ^ 3 / k) = 2 * π / ω := by
    have hω := hdata.ω_pos
    have h : m * a ^ 3 / k = ω⁻¹ ^ 2 := by
      have hk' : k = ω ^ 2 * a ^ 3 * m := by
        rw [h3]
        field_simp
      have ha' := hdata.a_pos.ne'
      have hω' := hω.ne'
      have hm' := hm.ne'
      rw [hk']
      field_simp
    rw [h, sqrt_sq (inv_nonneg.2 hω.le), div_eq_mul_inv]
  rw [hT, hxeq]
  exact periodic_ellipsePosition hdata t₀

/-- The period of `periodic_of_isStationary` is the smallest one: every period of a bound motion is
an integer multiple of `2π √(m a³/k)`. -/
theorem eq_int_mul_period (hk : 0 < k) (hx : IsStationary (keplerLagrangian E m k hm) x)
    (hE : energy m k (x t₁) (deriv x t₁) < 0)
    (hℓ : angularMomentumNorm m (x t₁) (deriv x t₁) ≠ 0) {τ : ℝ} (hτ : Function.Periodic x τ) :
    ∃ n : ℤ, τ = n * (2 * π * √(m * (k / (-2 * energy m k (x t₁) (deriv x t₁))) ^ 3 / k)) := by
  set a := k / (-2 * energy m k (x t₁) (deriv x t₁)) with ha
  obtain ⟨e, ω, t₀, P, Q, hdata, h3, heq⟩ := exists_eqOn_ellipsePosition hk
    (isStationary_iff_isStationaryOn_univ.1 hx) isPreconnected_univ (mem_univ t₁) hE hℓ
  rw [← ha] at hdata h3 heq
  have hxeq : x = ellipsePosition a e ω t₀ P Q := funext fun t => heq (mem_univ t)
  have hT : 2 * π * √(m * a ^ 3 / k) = 2 * π / ω := by
    have hω := hdata.ω_pos
    have h : m * a ^ 3 / k = ω⁻¹ ^ 2 := by
      have hk' : k = ω ^ 2 * a ^ 3 * m := by
        rw [h3]
        field_simp
      have ha' := hdata.a_pos.ne'
      have hω' := hω.ne'
      have hm' := hm.ne'
      rw [hk']
      field_simp
    rw [h, sqrt_sq (inv_nonneg.2 hω.le), div_eq_mul_inv]
  rw [hT]
  refine (ellipsePosition_eq_iff hdata t₀ τ).1 ?_
  rw [← hxeq]
  exact hτ t₀

end PhysicsMath.ClassicalMechanics.Kepler
