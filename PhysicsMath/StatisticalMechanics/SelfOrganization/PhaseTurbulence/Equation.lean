module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.ConstantOfDerivZero
public import PhysicsMath.Mathematics.DecayBound
public import PhysicsMath.Mathematics.PeriodicWirtinger
public import PhysicsMath.Mathematics.PlaneDerivatives

/-!
# The equation of Kuramoto and Sivashinsky

`∂ₜu + u ∂ₓu + ∂ₓ²u + ∂ₓ⁴u = 0` in dimensionless variables, a model of the slow variations of the
phase of an unstable oscillation and of the wrinkles of a flame front. It is a model that
describes the system (an input), not derived here. A solution is a smooth function that satisfies
the equation from the time `0` on; its existence is a hypothesis.

## Physical assumptions
None.

## Main definitions
- `IsKuramotoSivashinskySolution`

## Main results
- `IsKuramotoSivashinskySolution.mean_eq`: the integral over a period is conserved
- `IsKuramotoSivashinskySolution.galilean`: `u(t, x - ct) + c` is again a solution
- `linearKuramotoSivashinsky_mode_iff`, `kuramotoSivashinsky_growth_le`,
  `kuramotoSivashinsky_wave_unstable_iff`: modes grow at the rate `k² - k⁴ ≤ 1/4`, exactly the
  waves longer than `2π`
- `kuramotoSivashinsky_slope_iff`: the equation for `h` with `u = ∂ₓh`
- `IsKuramotoSivashinskySolution.hasDerivAt_energy`: `½ d/dt ∫u² = ∫(∂ₓu)² - ∫(∂ₓ²u)²`
- `IsKuramotoSivashinskySolution.energy_le_exp_of_period_le`: for `L ≤ 2π` and mean zero `∫u²`
  decays like `exp (-2 ((2π/L)⁴ - (2π/L)²) t)`
- `IsKuramotoSivashinskySolution.energy_le_exp_half`: for every `L` it grows at most like
  `e^{t/2}`

## Not covered
Existence and uniqueness of solutions; the chaotic motions.

## References
- Y. Kuramoto, T. Tsuzuki, *Persistent Propagation of Concentration Waves in Dissipative Media
  Far from Thermal Equilibrium*, Prog. Theor. Phys. **55**, 356 (1976), doi 10.1143/PTP.55.356
- G. I. Sivashinsky, *Nonlinear analysis of hydrodynamic instability in laminar flames—I.
  Derivation of basic equations*, Acta Astronaut. **4**, 1177 (1977),
  doi 10.1016/0094-5765(77)90096-0
-/

@[expose] public section

open Real MeasureTheory Set intervalIntegral

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {u : ℝ → ℝ → ℝ} {L t σ k : ℝ}

/-- `u(t, x)` solves the **equation of Kuramoto and Sivashinsky** from the time `0` on. -/
structure IsKuramotoSivashinskySolution (u : ℝ → ℝ → ℝ) : Prop where
  /-- `u` is four times continuously differentiable in time and space. -/
  contDiff : ContDiff ℝ 4 (Function.uncurry u)
  /-- The equation. -/
  equation : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun s => u s x)
    (-(u t x * deriv (u t) x) - iteratedDeriv 2 (u t) x - iteratedDeriv 4 (u t) x) t

namespace IsKuramotoSivashinskySolution

theorem contDiff_slice (h : IsKuramotoSivashinskySolution u) (t : ℝ) : ContDiff ℝ 4 (u t) :=
  h.contDiff.comp (contDiff_prodMk_right t)

/-- The derivatives in space of a solution. -/
theorem hasDerivAt_iteratedDeriv (h : IsKuramotoSivashinskySolution u) (t x : ℝ) {j : ℕ}
    (hj : j < 4) : HasDerivAt (iteratedDeriv j (u t)) (iteratedDeriv (j + 1) (u t) x) x := by
  rw [iteratedDeriv_succ]
  exact ((h.contDiff_slice t).differentiable_iteratedDeriv j (by exact_mod_cast hj) x).hasDerivAt

theorem continuous_iteratedDeriv (h : IsKuramotoSivashinskySolution u) (t : ℝ) {j : ℕ}
    (hj : j ≤ 4) : Continuous (iteratedDeriv j (u t)) :=
  (h.contDiff_slice t).continuous_iteratedDeriv j (by exact_mod_cast hj)

/-- The derivatives in space of a periodic solution are periodic. -/
theorem periodic_iteratedDeriv (h : IsKuramotoSivashinskySolution u)
    (hp : Function.Periodic (u t) L) {j : ℕ} (hj : j ≤ 4) :
    Function.Periodic (iteratedDeriv j (u t)) L := by
  induction j with
  | zero => simpa using hp
  | succ j ih =>
    exact periodic_of_hasDerivAt (fun x => h.hasDerivAt_iteratedDeriv t x (by omega))
      (ih (by omega))

theorem hasDerivAt_time (h : IsKuramotoSivashinskySolution u) (t x : ℝ) :
    HasDerivAt (fun s => u s x) (fstDeriv (Function.uncurry u) (t, x)) t :=
  hasDerivAt_fstDeriv (p := (t, x)) (h.contDiff.differentiable (by norm_num) _)

theorem continuous_fstDeriv (h : IsKuramotoSivashinskySolution u) :
    Continuous (fstDeriv (Function.uncurry u)) :=
  (contDiff_fstDeriv (n := 3) h.contDiff).continuous

/-- The integral of the derivative of a periodic function over a period vanishes. -/
private theorem integral_exact {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hc : Continuous g') (hp : g L = g 0) : ∫ x in (0 : ℝ)..L, g' x = 0 := by
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hg x) (hc.intervalIntegrable _ _), hp, sub_self]

/-! ### The mean -/

/-- **The integral over a period is conserved.** -/
theorem mean_eq (h : IsKuramotoSivashinskySolution u)
    (hp : ∀ t, 0 ≤ t → Function.Periodic (u t) L) (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..L, u t x = ∫ x in (0 : ℝ)..L, u 0 x := by
  have d : ∀ s, HasDerivAt (fun s => ∫ x in (0 : ℝ)..L, u s x)
      (∫ x in (0 : ℝ)..L, fstDeriv (Function.uncurry u) (s, x)) s := fun s =>
    hasDerivAt_intervalIntegral_of_continuous (F := u)
      (F' := fun s x => fstDeriv (Function.uncurry u) (s, x))
      (fun s => (h.contDiff_slice s).continuous) h.continuous_fstDeriv h.hasDerivAt_time s
  have z : ∀ s, 0 ≤ s → ∫ x in (0 : ℝ)..L, fstDeriv (Function.uncurry u) (s, x) = 0 := by
    intro s hs
    have d1 : ∀ x, HasDerivAt (u s) (iteratedDeriv 1 (u s) x) x := fun x => by
      simpa using h.hasDerivAt_iteratedDeriv s x (j := 0) (by norm_num)
    have per : ∀ j ≤ 4, iteratedDeriv j (u s) L = iteratedDeriv j (u s) 0 := fun j hj => by
      simpa using h.periodic_iteratedDeriv (hp s hs) hj 0
    have c0 := (h.contDiff_slice s).continuous
    have c1 := h.continuous_iteratedDeriv s (j := 1) (by norm_num)
    have c2 := h.continuous_iteratedDeriv s (j := 2) (by norm_num)
    have c4 := h.continuous_iteratedDeriv s (j := 4) le_rfl
    have flux : ∀ x, HasDerivAt
        (fun x => -(u s x ^ 2 / 2 + iteratedDeriv 1 (u s) x + iteratedDeriv 3 (u s) x))
        (fstDeriv (Function.uncurry u) (s, x)) x := by
      intro x
      have e := (h.hasDerivAt_time s x).unique (h.equation s hs x)
      refine (((((d1 x).fun_pow 2).div_const 2).fun_add
        (h.hasDerivAt_iteratedDeriv s x (j := 1) (by norm_num))).fun_add
        (h.hasDerivAt_iteratedDeriv s x (j := 3) (by norm_num))).neg.congr_deriv ?_
      rw [e, iteratedDeriv_one]
      push_cast
      ring
    refine integral_exact flux (h.continuous_fstDeriv.comp (Continuous.prodMk_right s)) ?_
    have p0 : u s L = u s 0 := by simpa using per 0 (by norm_num)
    rw [p0, per 1 (by norm_num), per 3 (by norm_num)]
  exact constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s _ => (d s).continuousAt.continuousWithinAt)
    (fun s hs => (d s).hasDerivWithinAt.congr_deriv (z s hs.1)) t ⟨ht, le_rfl⟩

/-! ### The energy -/

/-- **The balance of `∫u²`**: `½ d/dt ∫u² = ∫(∂ₓu)² - ∫(∂ₓ²u)²`. -/
theorem hasDerivAt_energy (h : IsKuramotoSivashinskySolution u)
    (hp : ∀ t, 0 ≤ t → Function.Periodic (u t) L) (ht : 0 ≤ t) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..L, u s x ^ 2)
      (2 * ((∫ x in (0 : ℝ)..L, deriv (u t) x ^ 2)
        - ∫ x in (0 : ℝ)..L, iteratedDeriv 2 (u t) x ^ 2)) t := by
  have d := hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := L)
    (F := fun s x => u s x ^ 2)
    (F' := fun s x => 2 * u s x * fstDeriv (Function.uncurry u) (s, x))
    (fun s => (h.contDiff_slice s).continuous.pow 2)
    (by
      have c1 := h.contDiff.continuous
      have c2 := h.continuous_fstDeriv
      unfold Function.uncurry at c1 ⊢
      fun_prop)
    (fun s x => ((h.hasDerivAt_time s x).fun_pow 2).congr_deriv (by push_cast; ring)) t
  refine d.congr_deriv ?_
  set v : ℕ → ℝ → ℝ := fun j => iteratedDeriv j (u t) with hv
  have dv : ∀ j < 4, ∀ x, HasDerivAt (v j) (v (j + 1) x) x := fun j hj x =>
    h.hasDerivAt_iteratedDeriv t x hj
  have cv : ∀ j ≤ 4, Continuous (v j) := fun j hj => h.continuous_iteratedDeriv t hj
  have per : ∀ j ≤ 4, v j L = v j 0 := fun j hj => by
    simpa using h.periodic_iteratedDeriv (hp t ht) hj 0
  have v0 : v 0 = u t := iteratedDeriv_zero
  have v1 : v 1 = deriv (u t) := iteratedDeriv_one
  have c0 := cv 0 (by norm_num)
  have c1 := cv 1 (by norm_num)
  have c2 := cv 2 (by norm_num)
  have c4 := cv 4 le_rfl
  have cubic : ∫ x in (0 : ℝ)..L, v 0 x ^ 2 * v 1 x = 0 := by
    refine integral_exact (g := fun x => v 0 x ^ 3 / 3)
      (fun x => (((dv 0 (by norm_num) x).fun_pow 3).div_const 3).congr_deriv
        (by push_cast; ring)) ((c0.pow 2).mul c1) ?_
    rw [per 0 (by norm_num)]
  have second : ∫ x in (0 : ℝ)..L, v 0 x * v 2 x = -∫ x in (0 : ℝ)..L, v 1 x * v 1 x :=
    integral_mul_deriv_periodic (dv 0 (by norm_num)) (dv 1 (by norm_num))
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _) (per 0 (by norm_num))
      (per 1 (by norm_num))
  have fourth : ∫ x in (0 : ℝ)..L, v 0 x * v 4 x = ∫ x in (0 : ℝ)..L, v 2 x * v 2 x :=
    integral_mul_deriv_deriv_periodic (dv 0 (by norm_num)) (dv 1 (by norm_num))
      (dv 2 (by norm_num)) (dv 3 (by norm_num)) c2 c4 (per 0 (by norm_num))
      (per 1 (by norm_num)) (per 2 (by norm_num)) (per 3 (by norm_num))
  have split : (fun x => 2 * u t x * fstDeriv (Function.uncurry u) (t, x))
      = fun x => -2 * (v 0 x ^ 2 * v 1 x) - 2 * (v 0 x * v 2 x) - 2 * (v 0 x * v 4 x) := by
    funext x
    rw [(h.hasDerivAt_time t x).unique (h.equation t ht x), v0, v1]
    simp only [hv]
    ring
  have i1 : IntervalIntegrable (fun x => -2 * (v 0 x ^ 2 * v 1 x)) volume 0 L :=
    (continuous_const.mul ((c0.pow 2).mul c1)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => 2 * (v 0 x * v 2 x)) volume 0 L :=
    (continuous_const.mul (c0.mul c2)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x => 2 * (v 0 x * v 4 x)) volume 0 L :=
    (continuous_const.mul (c0.mul c4)).intervalIntegrable _ _
  rw [split, integral_sub (i1.sub i2) i3, integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, cubic, second,
    fourth, ← v1]
  simp only [← pow_two, hv]
  ring

/-- **Short systems are quiet**: for a period `L ≤ 2π` and mean zero, `∫u²` decays at least like
`exp (-2 ((2π/L)⁴ - (2π/L)²) t)`. -/
theorem energy_le_exp_of_period_le (h : IsKuramotoSivashinskySolution u) (hL : 0 < L)
    (hL2 : L ≤ 2 * π) (hp : ∀ t, 0 ≤ t → Function.Periodic (u t) L)
    (h0 : ∫ x in (0 : ℝ)..L, u 0 x = 0) (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..L, u t x ^ 2
      ≤ (∫ x in (0 : ℝ)..L, u 0 x ^ 2)
        * exp (-(2 * ((2 * π / L) ^ 4 - (2 * π / L) ^ 2)) * t) := by
  refine le_mul_exp_neg_of_hasDerivAt (T := t) (fun s hs => h.hasDerivAt_energy hp hs.1)
    (fun s hs => ?_) ⟨ht, le_rfl⟩
  have k1 : 1 ≤ 2 * π / L := (one_le_div hL).2 hL2
  have c := h.contDiff_slice s
  have w0 := wirtinger_periodic (c.of_le (by norm_num)) hL (hp s hs.1)
    ((h.mean_eq hp hs.1).trans h0)
  have c1 : ContDiff ℝ 1 (deriv (u s)) := (c.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 4)).deriv'
  have p1 : Function.Periodic (deriv (u s)) L := by
    simpa only [iteratedDeriv_one] using
      h.periodic_iteratedDeriv (hp s hs.1) (j := 1) (by norm_num)
  have m1 : ∫ x in (0 : ℝ)..L, deriv (u s) x = 0 :=
    integral_exact (fun x => (c.differentiable (by norm_num) x).hasDerivAt)
      c1.continuous (by simpa using hp s hs.1 0)
  have w1 := wirtinger_periodic c1 hL p1 m1
  have e : deriv (deriv (u s)) = iteratedDeriv 2 (u s) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [e] at w1
  set κ := 2 * π / L
  have k2 : 0 ≤ κ ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left w0 k2, mul_le_mul_of_nonneg_left w1
    (show (0 : ℝ) ≤ 1 by norm_num),
    mul_le_mul_of_nonneg_left w1 k2]

/-- **For every period** `∫u²` grows at most like `e^{t/2}`. -/
theorem energy_le_exp_half (h : IsKuramotoSivashinskySolution u) (hL : 0 ≤ L)
    (hp : ∀ t, 0 ≤ t → Function.Periodic (u t) L) (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..L, u t x ^ 2 ≤ (∫ x in (0 : ℝ)..L, u 0 x ^ 2) * exp (t / 2) := by
  have main := le_mul_exp_neg_of_hasDerivAt (T := t) (c := -(1 / 2))
    (fun s hs => h.hasDerivAt_energy hp hs.1) (fun s hs => ?_) (t := t) ⟨ht, le_rfl⟩
  · rwa [neg_neg, one_div_mul_eq_div] at main
  have c0 := (h.contDiff_slice s).continuous
  have c2 := h.continuous_iteratedDeriv s (j := 2) (by norm_num)
  have c1 := h.continuous_iteratedDeriv s (j := 1) (by norm_num)
  rw [iteratedDeriv_one] at c1
  have per : ∀ j ≤ 4, iteratedDeriv j (u s) L = iteratedDeriv j (u s) 0 := fun j hj => by
    simpa using h.periodic_iteratedDeriv (hp s hs.1) hj 0
  have d0 : ∀ x, HasDerivAt (u s) (deriv (u s) x) x := fun x =>
    ((h.contDiff_slice s).differentiable (by norm_num) x).hasDerivAt
  have d1 : ∀ x, HasDerivAt (deriv (u s)) (iteratedDeriv 2 (u s) x) x := fun x => by
    simpa only [iteratedDeriv_one] using
      h.hasDerivAt_iteratedDeriv s x (j := 1) (by norm_num)
  have second : ∫ x in (0 : ℝ)..L, u s x * iteratedDeriv 2 (u s) x
      = -∫ x in (0 : ℝ)..L, deriv (u s) x * deriv (u s) x :=
    integral_mul_deriv_periodic d0 d1 (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)
      (by simpa using per 0 (by norm_num))
      (by simpa only [iteratedDeriv_one] using per 1 (by norm_num))
  simp only [← pow_two] at second
  have pos : 0 ≤ ∫ x in (0 : ℝ)..L, (u s x / 2 + iteratedDeriv 2 (u s) x) ^ 2 :=
    integral_nonneg hL fun _ _ => sq_nonneg _
  have i1 : IntervalIntegrable (fun x => 1 / 4 * u s x ^ 2) volume 0 L :=
    (continuous_const.mul (c0.pow 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => u s x * iteratedDeriv 2 (u s) x) volume 0 L :=
    (c0.mul c2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x => iteratedDeriv 2 (u s) x ^ 2) volume 0 L :=
    (c2.pow 2).intervalIntegrable _ _
  have e : (fun x => (u s x / 2 + iteratedDeriv 2 (u s) x) ^ 2)
      = fun x => 1 / 4 * u s x ^ 2 + u s x * iteratedDeriv 2 (u s) x
        + iteratedDeriv 2 (u s) x ^ 2 := by
    funext x
    ring
  rw [e, integral_add (i1.add i2) i3, integral_add i1 i2, intervalIntegral.integral_const_mul,
    second] at pos
  linarith

/-! ### The change of frame -/

/-- **Galilean symmetry**: `u(t, x - ct) + c` is again a solution. -/
theorem galilean (h : IsKuramotoSivashinskySolution u) (c : ℝ) :
    IsKuramotoSivashinskySolution fun t x => u t (x - c * t) + c := by
  have cd : ContDiff ℝ 4 (Function.uncurry fun t x => u t (x - c * t) + c) :=
    (h.contDiff.comp (contDiff_fst.prodMk
      (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))).add contDiff_const
  refine ⟨cd, fun t ht x => ?_⟩
  have dn : ∀ n, 0 < n → iteratedDeriv n (fun x => u t (x - c * t) + c) x
      = iteratedDeriv n (u t) (x - c * t) := fun n hn => by
    have e : (fun x => u t (x - c * t) + c) = fun x => c + u t (x - c * t) :=
      funext fun _ => add_comm _ _
    rw [e, iteratedDeriv_const_add hn, iteratedDeriv_comp_sub_const]
  have d1 : deriv (fun x => u t (x - c * t) + c) x = deriv (u t) (x - c * t) := by
    simpa only [iteratedDeriv_one] using dn 1 one_pos
  have path : HasDerivAt (fun s => (s, x - c * s)) ((1 : ℝ), -c) t := by
    refine (hasDerivAt_id t).prodMk ?_
    simpa using ((hasDerivAt_id t).const_mul c).const_sub x
  have dt := ((h.contDiff.differentiable (by norm_num) (t, x - c * t)).hasFDerivAt
    |>.comp_hasDerivAt t path).add_const c
  refine dt.congr_deriv ?_
  have s : sndDeriv (Function.uncurry u) (t, x - c * t) = deriv (u t) (x - c * t) :=
    ((hasDerivAt_sndDeriv (p := (t, x - c * t))
      (h.contDiff.differentiable (by norm_num) _)).deriv).symm
  rw [fderiv_apply_eq_partial, s,
    (h.hasDerivAt_time t (x - c * t)).unique (h.equation t ht (x - c * t)), d1,
    dn 2 two_pos, dn 4 (by norm_num)]
  ring

end IsKuramotoSivashinskySolution

/-! ### The linear equation -/

private theorem iteratedDeriv_even_mode (n : ℕ) (a k x : ℝ) :
    iteratedDeriv (2 * n) (fun y => a * cos (k * y)) x
      = (-k ^ 2) ^ n * (a * cos (k * x)) := by
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (contDiff_cos (n := (2 * n : ℕ))), iteratedDeriv_even_cos]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
  rw [pow_mul, neg_pow (k ^ 2)]
  ring

/-- The mode `e^{σt} cos kx` solves the equation linearized around `u = 0` exactly if
`σ = k² - k⁴`. -/
theorem linearKuramotoSivashinsky_mode_iff :
    (∀ t x, HasDerivAt (fun s => exp (σ * s) * cos (k * x))
      (-(iteratedDeriv 2 (fun y => exp (σ * t) * cos (k * y)) x)
        - iteratedDeriv 4 (fun y => exp (σ * t) * cos (k * y)) x) t)
      ↔ σ = k ^ 2 - k ^ 4 := by
  have hd : ∀ t x, HasDerivAt (fun s => exp (σ * s) * cos (k * x))
      (σ * (exp (σ * t) * cos (k * x))) t := fun t x => by
    refine ((((hasDerivAt_id t).const_mul σ).exp).mul_const _).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have hr : ∀ t x : ℝ, -(iteratedDeriv 2 (fun y => exp (σ * t) * cos (k * y)) x)
      - iteratedDeriv 4 (fun y => exp (σ * t) * cos (k * y)) x
      = (k ^ 2 - k ^ 4) * (exp (σ * t) * cos (k * x)) := fun t x => by
    rw [iteratedDeriv_even_mode 1, iteratedDeriv_even_mode 2]
    ring
  simp only [hr]
  constructor
  · intro h
    simpa using (hd 0 0).unique (h 0 0)
  · intro h t x
    rw [← h]
    exact hd t x

/-- **No mode grows faster than `e^{t/4}`.** -/
theorem kuramotoSivashinsky_growth_le (k : ℝ) : k ^ 2 - k ^ 4 ≤ 1 / 4 := by
  nlinarith [sq_nonneg (k ^ 2 - 1 / 2)]

/-- **Waves longer than `2π` grow**, shorter ones do not. -/
theorem kuramotoSivashinsky_wave_unstable_iff {ℓ : ℝ} (hℓ : 0 < ℓ) :
    0 < (2 * π / ℓ) ^ 2 - (2 * π / ℓ) ^ 4 ↔ 2 * π < ℓ := by
  set κ := 2 * π / ℓ with hκ
  have κ0 : 0 < κ := div_pos two_pi_pos hℓ
  have e : κ ^ 2 - κ ^ 4 = κ ^ 2 * (1 - κ ^ 2) := by ring
  rw [e, mul_pos_iff_of_pos_left (pow_pos κ0 2), sub_pos, sq_lt_one_iff₀ κ0.le, hκ,
    div_lt_one hℓ]

/-! ### The equation of the slope -/

/-- **The slope**: for a smooth `h`, `u = ∂ₓh` obeys the equation at the time `t` exactly if
`∂ₜh + (∂ₓh)²/2 + ∂ₓ²h + ∂ₓ⁴h` does not depend on `x`. -/
theorem kuramotoSivashinsky_slope_iff {h : ℝ → ℝ → ℝ} (hh : ContDiff ℝ 5 (Function.uncurry h))
    (t : ℝ) :
    (∀ x, HasDerivAt (fun s => deriv (h s) x)
        (-(deriv (h t) x * iteratedDeriv 2 (h t) x) - iteratedDeriv 3 (h t) x
          - iteratedDeriv 5 (h t) x) t)
      ↔ ∃ C, ∀ x, deriv (fun s => h s x) t + deriv (h t) x ^ 2 / 2 + iteratedDeriv 2 (h t) x
        + iteratedDeriv 4 (h t) x = C := by
  set f := Function.uncurry h with hf
  have d5 : ContDiff ℝ 5 (h t) := hh.comp (contDiff_prodMk_right t)
  have g1 : ContDiff ℝ 4 (sndDeriv f) := contDiff_sndDeriv hh
  have g0 : ContDiff ℝ 4 (fstDeriv f) := contDiff_fstDeriv hh
  have hx : ∀ s x, deriv (h s) x = sndDeriv f (s, x) := fun s x =>
    (hasDerivAt_sndDeriv (p := (s, x)) (hh.differentiable (by norm_num) _)).deriv
  have ht : ∀ x, deriv (fun s => h s x) t = fstDeriv f (t, x) := fun x =>
    (hasDerivAt_fstDeriv (p := (t, x)) (hh.differentiable (by norm_num) _)).deriv
  have mixed : ∀ x, HasDerivAt (fun s => deriv (h s) x)
      (sndDeriv (fstDeriv f) (t, x)) t := fun x => by
    simp only [hx]
    rw [← fstDeriv_sndDeriv_comm (hh.of_le (by norm_num))]
    exact hasDerivAt_fstDeriv (p := (t, x)) (g1.differentiable (by norm_num) _)
  have dn : ∀ j < 5, ∀ x, HasDerivAt (iteratedDeriv j (h t)) (iteratedDeriv (j + 1) (h t) x) x :=
    fun j hj x => by
      rw [iteratedDeriv_succ]
      exact (d5.differentiable_iteratedDeriv j (by exact_mod_cast hj) x).hasDerivAt
  set G : ℝ → ℝ := fun x => fstDeriv f (t, x) + iteratedDeriv 1 (h t) x ^ 2 / 2
    + iteratedDeriv 2 (h t) x + iteratedDeriv 4 (h t) x with hG
  have dG : ∀ x, HasDerivAt G (sndDeriv (fstDeriv f) (t, x)
      + (deriv (h t) x * iteratedDeriv 2 (h t) x + iteratedDeriv 3 (h t) x
        + iteratedDeriv 5 (h t) x)) x := fun x => by
    have a : HasDerivAt (fun x => fstDeriv f (t, x)) (sndDeriv (fstDeriv f) (t, x)) x :=
      hasDerivAt_sndDeriv (p := (t, x)) (g0.differentiable (by norm_num) _)
    refine (((a.fun_add (((dn 1 (by norm_num) x).fun_pow 2).div_const 2)).fun_add
      (dn 2 (by norm_num) x)).fun_add (dn 4 (by norm_num) x)).congr_deriv ?_
    rw [iteratedDeriv_one]
    push_cast
    ring
  have G' : ∀ x, deriv (fun s => h s x) t + deriv (h t) x ^ 2 / 2 + iteratedDeriv 2 (h t) x
      + iteratedDeriv 4 (h t) x = G x := fun x => by
    simp only [hG, iteratedDeriv_one, ht]
  simp only [G']
  constructor
  · intro heq
    have z : ∀ x, HasDerivAt G 0 x := fun x => by
      refine (dG x).congr_deriv ?_
      rw [(mixed x).unique (heq x)]
      ring
    exact ⟨G 0, fun x => is_const_of_deriv_eq_zero (fun y => (z y).differentiableAt)
      (fun y => (z y).deriv) x 0⟩
  · rintro ⟨C, hC⟩ x
    have e : G = fun _ => C := funext hC
    have z := (dG x).unique (e ▸ hasDerivAt_const x C)
    exact (mixed x).congr_deriv (by linear_combination z)

end PhysicsMath.StatisticalMechanics.SelfOrganization
