module

public import PhysicsMath.Mathematics.LayerInequalities
public import PhysicsMath.Mathematics.PeriodicBump
public import PhysicsMath.StatisticalMechanics.SelfOrganization.PhaseTurbulence.Equation

/-!
# Odd solutions of the equation of Kuramoto and Sivashinsky stay bounded

For every period `L` there is a bound `R(L)` with `limsup ∫u² ≤ R(L)` for all solutions that are
periodic and odd in `x` (Nicolaenko, Scheurer and Temam). The proof follows `∫(u - φ)²` for a
periodic odd gauge `φ` with `φ' = 4 - 2ψ`, where `ψ` is a narrow bump around the multiples of
`L`: there an odd function is small, `u(x)² ≤ |x| ∫(∂ₓu)²`.

## Physical assumptions
None.

## Main results
- `exists_odd_energy_bound`: `∫u² ≤ R(L) + C e^{-t/2}`
- `exists_odd_limsup_bound`: `limsup ∫u² ≤ R(L)`

## Not covered
The dependence of `R` on `L`; solutions that are not odd; the attractor.

## References
- B. Nicolaenko, B. Scheurer, R. Temam, *Some global dynamical properties of the
  Kuramoto-Sivashinsky equations: Nonlinear stability and attractors*, Physica D **16**, 155
  (1985), doi 10.1016/0167-2789(85)90056-9
-/

@[expose] public section

open Real MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {u : ℝ → ℝ → ℝ} {L t : ℝ}

/-- The **gauge**: a smooth periodic odd `φ` with `φ' = 4 - 2ψ`, where `ψ ≥ 0` has the integral
`2L` over a period and is so narrow that `∫ψv² ≤ (∫v'²)/4` for odd periodic `v`. -/
private theorem exists_gauge (hL : 0 < L) : ∃ φ ψ : ℝ → ℝ, ContDiff ℝ 2 φ ∧
    Function.Periodic φ L ∧ (∀ x, 0 ≤ ψ x) ∧ Continuous ψ ∧
    (∀ x, HasDerivAt φ (4 - 2 * ψ x) x) ∧
    ∀ v : ℝ → ℝ, ContDiff ℝ 1 v → Function.Periodic v L → v 0 = 0 →
      ∫ x in (0 : ℝ)..L, ψ x * v x ^ 2 ≤ (∫ x in (0 : ℝ)..L, deriv v x ^ 2) / 4 := by
  set δ := min (1 / (8 * L)) (L / 2) with hδ
  have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨ψ, ψ1, ψp, ψe, ψ0, ψm, ψz⟩ :=
    exists_periodic_bump (m := 2 * L) hL δ0 (min_le_right _ _) (by positivity)
  have ψc := ψ1.continuous
  set φ : ℝ → ℝ := fun x => 4 * x - 2 * ∫ y in (0 : ℝ)..x, ψ y with hφ
  have dφ : ∀ x, HasDerivAt φ (4 - 2 * ψ x) x := fun x => by
    have h := ((hasDerivAt_id x).const_mul 4).fun_sub
      ((ψc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul 2)
    simpa using h
  refine ⟨φ, ψ, ?_, fun x => ?_, ψ0, ψc, dφ, fun v hv vp v0 => ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x => (dφ x).differentiableAt, by simp, ?_⟩
    rw [funext fun x => (dφ x).deriv]
    exact contDiff_const.sub (contDiff_const.mul ψ1)
  · have add := integral_add_adjacent_intervals (μ := volume) (a := 0) (b := x) (c := x + L)
      (ψc.intervalIntegrable _ _) (ψc.intervalIntegrable _ _)
    have shift := ψp.intervalIntegral_add_eq x 0
    rw [zero_add, ψm] at shift
    simp only [hφ, ← add, shift]
    ring
  · have f : Continuous fun x => ψ x * v x ^ 2 := ψc.mul (hv.continuous.pow 2)
    set X := ∫ x in (0 : ℝ)..L, deriv v x ^ 2 with hX
    have X0 : 0 ≤ X := integral_nonneg hL.le fun _ _ => sq_nonneg _
    have center : ∀ g : ℝ → ℝ, Function.Periodic g L →
        ∫ x in (-(L / 2))..(L / 2), g x = ∫ x in (0 : ℝ)..L, g x := fun g hg => by
      have := hg.intervalIntegral_add_eq (-(L / 2)) 0
      rwa [show -(L / 2) + L = L / 2 by ring, zero_add] at this
    have point : ∀ x ∈ Icc (-(L / 2)) (L / 2), ψ x * v x ^ 2 ≤ ψ x * (δ * X) := by
      intro x hx
      have hx' : |x| ≤ L / 2 := abs_le.2 hx
      rcases le_total δ |x| with h | h
      · rw [ψz x h hx', zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left ((sq_le_abs_mul_integral_sq_deriv hv vp v0 hL hx').trans
          (mul_le_mul_of_nonneg_right h X0)) (ψ0 x)
    have small : δ * (2 * L) ≤ 1 / 4 := by
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq ?_
      field_simp
      ring
    calc ∫ x in (0 : ℝ)..L, ψ x * v x ^ 2
        = ∫ x in (-(L / 2))..(L / 2), ψ x * v x ^ 2 :=
          (center _ fun x => by simp only [ψp x, vp x]).symm
      _ ≤ ∫ x in (-(L / 2))..(L / 2), ψ x * (δ * X) :=
          integral_mono_on (by linarith) (f.intervalIntegrable _ _)
            ((ψc.mul continuous_const).intervalIntegrable _ _) point
      _ = δ * (2 * L) * X := by
          rw [intervalIntegral.integral_mul_const, center ψ ψp, ψm]
          ring
      _ ≤ X / 4 := by
          have := mul_le_mul_of_nonneg_right small X0
          linarith

/-- The inequality for the derivative of `∫(u - φ)²` at one time, for a function `v = u(t, ·)`. -/
private theorem gauge_estimate {v w φ d ψ : ℝ → ℝ} (hv : Continuous v) (hw : Continuous w)
    (hd : Continuous d) (hψ : Continuous ψ) {X : ℝ} (hL : 0 ≤ L)
    (hX : X = -∫ x in (0 : ℝ)..L, v x * w x)
    (hbump : ∫ x in (0 : ℝ)..L, ψ x * v x ^ 2 ≤ X / 4) (hφ : Continuous φ) :
    2 * (X - ∫ x in (0 : ℝ)..L, w x ^ 2) - (∫ x in (0 : ℝ)..L, (4 - 2 * ψ x) * v x ^ 2)
        + 2 * (∫ x in (0 : ℝ)..L, d x * v x) + 2 * (∫ x in (0 : ℝ)..L, d x * w x)
      ≤ -(∫ x in (0 : ℝ)..L, (v x - φ x) ^ 2) / 2 + (∫ x in (0 : ℝ)..L, φ x ^ 2)
        + 2 * ∫ x in (0 : ℝ)..L, d x ^ 2 := by
  have i : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 L := fun hf =>
    hf.intervalIntegrable _ _
  have mono : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → (∀ x, f x ≤ g x) →
      ∫ x in (0 : ℝ)..L, f x ≤ ∫ x in (0 : ℝ)..L, g x := fun hf hg h =>
    integral_mono_on hL (i hf) (i hg) fun x _ => h x
  set E := ∫ x in (0 : ℝ)..L, v x ^ 2 with hE
  set Y := ∫ x in (0 : ℝ)..L, w x ^ 2 with hY
  set Q := ∫ x in (0 : ℝ)..L, d x ^ 2 with hQ
  set P := ∫ x in (0 : ℝ)..L, φ x ^ 2 with hP
  have E0 : 0 ≤ E := integral_nonneg hL fun _ _ => sq_nonneg _
  have cv2 : Continuous fun x => v x ^ 2 := hv.pow 2
  have cw2 : Continuous fun x => w x ^ 2 := hw.pow 2
  have cd2 : Continuous fun x => d x ^ 2 := hd.pow 2
  have cφ2 : Continuous fun x => φ x ^ 2 := hφ.pow 2
  -- `(5/2) X ≤ (25/16) E + Y`
  have interp : 5 / 2 * X ≤ 25 / 16 * E + Y := by
    have h := mono (f := fun x => -(5 / 2) * (v x * w x))
      (g := fun x => 25 / 16 * v x ^ 2 + w x ^ 2) (continuous_const.mul (hv.mul hw))
      ((continuous_const.mul cv2).add cw2)
      fun x => by nlinarith [sq_nonneg (5 / 4 * v x + w x)]
    rw [intervalIntegral.integral_const_mul,
      integral_add (i (f := fun x => 25 / 16 * v x ^ 2) (continuous_const.mul cv2)) (i cw2),
      intervalIntegral.integral_const_mul] at h
    linarith
  have young : ∀ f : ℝ → ℝ, Continuous f →
      2 * (∫ x in (0 : ℝ)..L, d x * f x) ≤ (∫ x in (0 : ℝ)..L, f x ^ 2) + Q := by
    intro f hf
    have cf2 : Continuous fun x => f x ^ 2 := hf.pow 2
    have h := mono (f := fun x => 2 * (d x * f x)) (g := fun x => f x ^ 2 + d x ^ 2)
      (continuous_const.mul (hd.mul hf)) (cf2.add cd2)
      fun x => by nlinarith [sq_nonneg (d x - f x)]
    rwa [intervalIntegral.integral_const_mul, integral_add (i cf2) (i cd2)] at h
  have gauge : ∫ x in (0 : ℝ)..L, (4 - 2 * ψ x) * v x ^ 2
      = 4 * E - 2 * ∫ x in (0 : ℝ)..L, ψ x * v x ^ 2 := by
    have e : (fun x => (4 - 2 * ψ x) * v x ^ 2)
        = fun x => 4 * v x ^ 2 - 2 * (ψ x * v x ^ 2) := by
      funext x
      ring
    have c : Continuous fun x => ψ x * v x ^ 2 := hψ.mul cv2
    rw [e, integral_sub (i (f := fun x => 4 * v x ^ 2) (continuous_const.mul cv2))
      (i (f := fun x => 2 * (ψ x * v x ^ 2)) (continuous_const.mul c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have dist : ∫ x in (0 : ℝ)..L, (v x - φ x) ^ 2 ≤ 2 * E + 2 * P := by
    have c : Continuous fun x => (v x - φ x) ^ 2 := (hv.sub hφ).pow 2
    have h := mono (g := fun x => 2 * v x ^ 2 + 2 * φ x ^ 2) c
      ((continuous_const.mul cv2).add (continuous_const.mul cφ2))
      fun x => by nlinarith [sq_nonneg (v x + φ x)]
    rwa [integral_add (i (f := fun x => 2 * v x ^ 2) (continuous_const.mul cv2))
      (i (f := fun x => 2 * φ x ^ 2) (continuous_const.mul cφ2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  rw [gauge]
  linarith [young v hv, young w hw]

/-- `d/dt ∫u² = 2(∫u_x² - ∫u_xx²)`, in terms of the time derivative of a periodic solution. -/
private theorem integral_two_mul_fstDeriv (h : IsKuramotoSivashinskySolution u)
    (hp : ∀ t, 0 ≤ t → Function.Periodic (u t) L) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in (0 : ℝ)..L, 2 * u s x * fstDeriv (Function.uncurry u) (s, x)
      = 2 * ((∫ x in (0 : ℝ)..L, iteratedDeriv 1 (u s) x ^ 2)
        - ∫ x in (0 : ℝ)..L, iteratedDeriv 2 (u s) x ^ 2) := by
  have d1 := hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := L)
    (F := fun s x => u s x ^ 2)
    (F' := fun s x => 2 * u s x * fstDeriv (Function.uncurry u) (s, x))
    (fun s => (h.contDiff_slice s).continuous.pow 2)
    (by
      have c1 := h.contDiff.continuous
      have c2 := h.continuous_fstDeriv
      unfold Function.uncurry at c1 c2 ⊢
      fun_prop)
    (fun s x => ((h.hasDerivAt_time s x).fun_pow 2).congr_deriv (by push_cast; ring)) s
  rw [iteratedDeriv_one]
  exact d1.unique (h.hasDerivAt_energy hp hs)

/-- The integral of the time derivative of a periodic solution against a periodic `φ` with
`φ' = 4 - 2ψ`: all derivatives are moved onto `φ`. -/
private theorem integral_gauge_mul_fstDeriv (h : IsKuramotoSivashinskySolution u)
    (hp : ∀ t, 0 ≤ t → Function.Periodic (u t) L) {s : ℝ} (hs : 0 ≤ s) {φ ψ : ℝ → ℝ}
    (φ2 : ContDiff ℝ 2 φ) (φp : Function.Periodic φ L) (ψc : Continuous ψ)
    (dφ : ∀ x, HasDerivAt φ (4 - 2 * ψ x) x) :
    ∫ x in (0 : ℝ)..L, φ x * fstDeriv (Function.uncurry u) (s, x)
      = (∫ x in (0 : ℝ)..L, (4 - 2 * ψ x) * u s x ^ 2) / 2
        - (∫ x in (0 : ℝ)..L, deriv (deriv φ) x * u s x)
        - ∫ x in (0 : ℝ)..L, deriv (deriv φ) x * iteratedDeriv 2 (u s) x := by
  have φc : Continuous φ := φ2.continuous
  have φ1c : ContDiff ℝ 1 (deriv φ) := (φ2.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
  set d : ℝ → ℝ := deriv (deriv φ) with hd
  have dc : Continuous d := φ1c.continuous_deriv le_rfl
  have dφ' : ∀ x, HasDerivAt (deriv φ) (d x) x := fun x =>
    (φ1c.differentiable one_ne_zero x).hasDerivAt
  set v : ℕ → ℝ → ℝ := fun j => iteratedDeriv j (u s) with hv
  have dv : ∀ j < 4, ∀ x, HasDerivAt (v j) (v (j + 1) x) x := fun j hj x =>
    h.hasDerivAt_iteratedDeriv s x hj
  have cv : ∀ j ≤ 4, Continuous (v j) := fun j hj => h.continuous_iteratedDeriv s hj
  have per : ∀ j ≤ 4, v j L = v j 0 := fun j hj => by
    simpa using h.periodic_iteratedDeriv (hp s hs) hj 0
  have v0 : v 0 = u s := iteratedDeriv_zero
  have v1 : v 1 = deriv (u s) := iteratedDeriv_one
  have c0 := cv 0 (by norm_num)
  have c1 := cv 1 (by norm_num)
  have c2 := cv 2 (by norm_num)
  have c4 := cv 4 le_rfl
  have i : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 L := fun hf =>
    hf.intervalIntegrable _ _
  have φL : φ L = φ 0 := by simpa using φp 0
  have dφL : deriv φ L = deriv φ 0 := by
    have := periodic_of_hasDerivAt
      (fun x => (φ2.differentiable two_ne_zero x).hasDerivAt) φp 0
    simpa using this
  -- the integrals of `φ` against the three terms of the equation
  have cubic : ∫ x in (0 : ℝ)..L, φ x * (v 0 x * v 1 x)
      = -∫ x in (0 : ℝ)..L, (4 - 2 * ψ x) * (v 0 x ^ 2 / 2) := by
    refine integral_mul_deriv_periodic (g := fun x => v 0 x ^ 2 / 2) dφ
      (fun x => (((dv 0 (by norm_num) x).fun_pow 2).div_const 2).congr_deriv
        (by push_cast; ring))
      (i (continuous_const.sub (continuous_const.mul ψc))) (i (c0.mul c1)) φL ?_
    rw [per 0 (by norm_num)]
  have second : ∫ x in (0 : ℝ)..L, φ x * v 2 x = ∫ x in (0 : ℝ)..L, d x * v 0 x :=
    integral_mul_deriv_deriv_periodic
      (fun x => (φ2.differentiable two_ne_zero x).hasDerivAt) dφ' (dv 0 (by norm_num))
      (dv 1 (by norm_num)) dc c2 φL dφL (per 0 (by norm_num)) (per 1 (by norm_num))
  have fourth : ∫ x in (0 : ℝ)..L, φ x * v 4 x = ∫ x in (0 : ℝ)..L, d x * v 2 x :=
    integral_mul_deriv_deriv_periodic
      (fun x => (φ2.differentiable two_ne_zero x).hasDerivAt) dφ' (dv 2 (by norm_num))
      (dv 3 (by norm_num)) dc c4 φL dφL (per 2 (by norm_num)) (per 3 (by norm_num))
  have ut : ∀ x, fstDeriv (Function.uncurry u) (s, x)
      = -(v 0 x * v 1 x) - v 2 x - v 4 x := fun x => by
    rw [(h.hasDerivAt_time s x).unique (h.equation s hs x), v0, v1]
  have e : (fun x => φ x * fstDeriv (Function.uncurry u) (s, x))
      = fun x => -(φ x * (v 0 x * v 1 x)) - φ x * v 2 x - φ x * v 4 x := by
    funext x
    rw [ut]
    ring
  have j1 : IntervalIntegrable (fun x => -(φ x * (v 0 x * v 1 x))) volume 0 L :=
    i (φc.mul (c0.mul c1)).neg
  have j2 : IntervalIntegrable (fun x => φ x * v 2 x) volume 0 L := i (φc.mul c2)
  have half : (fun x => (4 - 2 * ψ x) * (v 0 x ^ 2 / 2))
      = fun x => (4 - 2 * ψ x) * v 0 x ^ 2 / 2 := funext fun x => by ring
  rw [e, integral_sub (j1.sub j2) (i (f := fun x => φ x * v 4 x) (φc.mul c4)),
    integral_sub j1 j2, intervalIntegral.integral_neg, cubic, neg_neg, second, fourth, half,
    intervalIntegral.integral_div, v0]

/-- **The distance to the gauge decays**: the derivative of `∫(u - φ)²` is at most
`-(∫(u - φ)² - K)/2`, with `K = 2∫φ² + 4∫φ''²`. -/
private theorem integral_deriv_dist_gauge_le (h : IsKuramotoSivashinskySolution u)
    (hp : ∀ t, 0 ≤ t → Function.Periodic (u t) L) {s : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L)
    {φ ψ : ℝ → ℝ} (φ2 : ContDiff ℝ 2 φ) (φp : Function.Periodic φ L) (ψc : Continuous ψ)
    (dφ : ∀ x, HasDerivAt φ (4 - 2 * ψ x) x)
    (bump : ∫ x in (0 : ℝ)..L, ψ x * u s x ^ 2 ≤ (∫ x in (0 : ℝ)..L, deriv (u s) x ^ 2) / 4) :
    ∫ x in (0 : ℝ)..L, 2 * (u s x - φ x) * fstDeriv (Function.uncurry u) (s, x)
      ≤ -(1 / 2) * ((∫ x in (0 : ℝ)..L, (u s x - φ x) ^ 2)
        - (2 * (∫ x in (0 : ℝ)..L, φ x ^ 2) + 4 * ∫ x in (0 : ℝ)..L, deriv (deriv φ) x ^ 2)) := by
  have φc : Continuous φ := φ2.continuous
  have φ1c : ContDiff ℝ 1 (deriv φ) := (φ2.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
  have dc : Continuous (deriv (deriv φ)) := φ1c.continuous_deriv le_rfl
  have cu : Continuous (u s) := (h.contDiff_slice s).continuous
  have c1 := h.continuous_iteratedDeriv s (j := 1) (by norm_num)
  have c2 := h.continuous_iteratedDeriv s (j := 2) (by norm_num)
  have per : ∀ j ≤ 4, iteratedDeriv j (u s) L = iteratedDeriv j (u s) 0 := fun j hj => by
    simpa using h.periodic_iteratedDeriv (hp s hs) hj 0
  have square : ∫ x in (0 : ℝ)..L, u s x * iteratedDeriv 2 (u s) x
      = -∫ x in (0 : ℝ)..L, iteratedDeriv 1 (u s) x ^ 2 := by
    have h0 := integral_mul_deriv_periodic (L := L) (f := iteratedDeriv 0 (u s))
      (g := iteratedDeriv 1 (u s))
      (fun x => h.hasDerivAt_iteratedDeriv s x (j := 0) (by norm_num))
      (fun x => h.hasDerivAt_iteratedDeriv s x (j := 1) (by norm_num))
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)
      (per 0 (by norm_num)) (per 1 (by norm_num))
    simpa only [iteratedDeriv_zero, pow_two] using h0
  have cut : Continuous fun x => fstDeriv (Function.uncurry u) (s, x) :=
    h.continuous_fstDeriv.comp (Continuous.prodMk_right s)
  have split : ∫ x in (0 : ℝ)..L, 2 * (u s x - φ x) * fstDeriv (Function.uncurry u) (s, x)
      = (∫ x in (0 : ℝ)..L, 2 * u s x * fstDeriv (Function.uncurry u) (s, x))
        - 2 * ∫ x in (0 : ℝ)..L, φ x * fstDeriv (Function.uncurry u) (s, x) := by
    have e : (fun x => 2 * (u s x - φ x) * fstDeriv (Function.uncurry u) (s, x))
        = fun x => 2 * u s x * fstDeriv (Function.uncurry u) (s, x)
          - 2 * (φ x * fstDeriv (Function.uncurry u) (s, x)) := by
      funext x
      ring
    have k1 : Continuous fun x => 2 * u s x * fstDeriv (Function.uncurry u) (s, x) :=
      (continuous_const.mul cu).mul cut
    have k2 : Continuous fun x => 2 * (φ x * fstDeriv (Function.uncurry u) (s, x)) :=
      continuous_const.mul (φc.mul cut)
    rw [e, integral_sub (k1.intervalIntegrable _ _) (k2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have main := gauge_estimate (L := L) (φ := φ) cu c2 dc ψc hL
    (X := ∫ x in (0 : ℝ)..L, iteratedDeriv 1 (u s) x ^ 2) (by rw [square, neg_neg])
    (by rwa [iteratedDeriv_one]) φc
  rw [split, integral_two_mul_fstDeriv h hp hs,
    integral_gauge_mul_fstDeriv h hp hs φ2 φp ψc dφ]
  linarith

/-- **Odd solutions stay bounded**: for every period `L` there is `R` such that every periodic
solution that is odd in `x` obeys `∫u² ≤ R + C e^{-t/2}`. -/
theorem exists_odd_energy_bound (hL : 0 < L) : ∃ R : ℝ, ∀ u : ℝ → ℝ → ℝ,
    IsKuramotoSivashinskySolution u → (∀ t, 0 ≤ t → Function.Periodic (u t) L) →
    (∀ t, 0 ≤ t → Function.Odd (u t)) →
    ∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x in (0 : ℝ)..L, u t x ^ 2 ≤ R + C * exp (-t / 2) := by
  obtain ⟨φ, ψ, φ2, φp, ψ0, ψc, dφ, small⟩ := exists_gauge hL
  have φc : Continuous φ := φ2.continuous
  set P := ∫ x in (0 : ℝ)..L, φ x ^ 2 with hP
  set K := 2 * P + 4 * ∫ x in (0 : ℝ)..L, deriv (deriv φ) x ^ 2 with hK
  refine ⟨2 * K + 2 * P, fun u h hp hodd => ?_⟩
  set W : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..L, (u t x - φ x) ^ 2 with hW
  refine ⟨2 * (W 0 - K), fun t ht => ?_⟩
  set F' : ℝ → ℝ → ℝ := fun s x =>
    2 * (u s x - φ x) * fstDeriv (Function.uncurry u) (s, x) with hF'
  have cu : ∀ s, Continuous (u s) := fun s => (h.contDiff_slice s).continuous
  have dW : ∀ s, HasDerivAt W (∫ x in (0 : ℝ)..L, F' s x) s := fun s =>
    hasDerivAt_intervalIntegral_of_continuous (F := fun s x => (u s x - φ x) ^ 2) (F' := F')
      (fun s => ((cu s).sub φc).pow 2)
      (by
        have c1 := h.contDiff.continuous
        have c2 := h.continuous_fstDeriv
        unfold Function.uncurry at c1 c2 ⊢
        simp only [hF']
        fun_prop)
      (fun s x => (((h.hasDerivAt_time s x).sub_const (φ x)).fun_pow 2).congr_deriv
        (by simp only [hF']; push_cast; ring)) s
  have bound : ∀ s, 0 ≤ s → (∫ x in (0 : ℝ)..L, F' s x) ≤ -(1 / 2) * (W s - K) := by
    intro s hs
    refine integral_deriv_dist_gauge_le h hp hs hL.le φ2 φp ψc dφ
      (small (u s) ((h.contDiff_slice s).of_le (by norm_num)) (hp s hs) ?_)
    have := hodd s hs 0
    rw [neg_zero] at this
    linarith
  have decay := le_mul_exp_neg_of_hasDerivAt (E := fun s => W s - K) (c := 1 / 2) (T := t)
    (fun s _ => (dW s).sub_const K) (fun s hs => bound s hs.1) (t := t) ⟨ht, le_rfl⟩
  have le : ∫ x in (0 : ℝ)..L, u t x ^ 2 ≤ 2 * W t + 2 * P := by
    have c1 : Continuous fun x => (u t x - φ x) ^ 2 := ((cu t).sub φc).pow 2
    have c2 : Continuous fun x => φ x ^ 2 := φc.pow 2
    have k1 : IntervalIntegrable (fun x => 2 * (u t x - φ x) ^ 2) volume 0 L :=
      (continuous_const.mul c1).intervalIntegrable _ _
    have k2 : IntervalIntegrable (fun x => 2 * φ x ^ 2) volume 0 L :=
      (continuous_const.mul c2).intervalIntegrable _ _
    have m := integral_mono_on (μ := volume) hL.le
      (((cu t).pow 2).intervalIntegrable 0 L) (k1.add k2)
      fun x _ => by
        change u t x ^ 2 ≤ 2 * (u t x - φ x) ^ 2 + 2 * φ x ^ 2
        nlinarith [sq_nonneg (u t x - 2 * φ x)]
    rwa [integral_add k1 k2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at m
  have e : -(1 / 2) * t = -t / 2 := by ring
  rw [e] at decay
  linarith

/-- **The theorem of Nicolaenko, Scheurer and Temam**: for every period `L` there is `R` with
`limsup ∫u² ≤ R` for all periodic solutions that are odd in `x`. -/
theorem exists_odd_limsup_bound (hL : 0 < L) : ∃ R : ℝ, ∀ u : ℝ → ℝ → ℝ,
    IsKuramotoSivashinskySolution u → (∀ t, 0 ≤ t → Function.Periodic (u t) L) →
    (∀ t, 0 ≤ t → Function.Odd (u t)) →
    limsup (fun t => ∫ x in (0 : ℝ)..L, u t x ^ 2) atTop ≤ R := by
  obtain ⟨R, hR⟩ := exists_odd_energy_bound hL
  refine ⟨R, fun u h hp hodd => ?_⟩
  obtain ⟨C, hC⟩ := hR u h hp hodd
  have lim : Tendsto (fun t => R + C * exp (-t / 2)) atTop (𝓝 R) := by
    have h1 : Tendsto (fun t : ℝ => -t / 2) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_div_const two_pos
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul C).const_add R
  have le : ∀ᶠ t in atTop, ∫ x in (0 : ℝ)..L, u t x ^ 2 ≤ R + C * exp (-t / 2) := by
    filter_upwards [eventually_ge_atTop 0] with t ht using hC t ht
  have low : IsCoboundedUnder (· ≤ ·) atTop fun t => ∫ x in (0 : ℝ)..L, u t x ^ 2 :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun t =>
      integral_nonneg hL.le fun _ _ => sq_nonneg _
  exact (limsup_le_limsup le low lim.isBoundedUnder_le).trans_eq lim.limsup_eq

end PhysicsMath.StatisticalMechanics.SelfOrganization
