module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import PhysicsMath.Mathematics.Tanhc

/-!
# The soliton of the infinite Toda chain

Particles of unit mass on a line, labelled by all integers, with the forces of the Toda chain
between neighbours: `qₙ'' = e^{q_{n-1} - qₙ} - e^{qₙ - q_{n+1}}`. The interaction is an input that
describes the system, and everything here is exact: no continuum approximation is made.

For every `κ > 0` there is a **solitary wave**, `e^{-rₙ} = 1 + sinh² κ / cosh² (κn - t sinh κ)`
with the distance `rₙ = q_{n+1} - qₙ` (measured from the rest distance). It travels with the speed
`sinh κ / κ > 1`, faster than the sound of the linearized chain and faster the higher it is, and it
shortens the chain by `2κ`.

## Main definitions
- `IsInfiniteTodaSolution q p`: Newton's equations of the infinite chain
- `todaSolitonPosition κ`, `todaSolitonMomentum κ`

## Main results
- `IsInfiniteTodaSolution.hasDerivAt_distance`: the equation of the distances
- `isInfiniteTodaSolution_soliton`
- `exp_neg_todaSoliton_distance`: the form of the wave
- `hasSum_todaSoliton_distance`: `∑ₙ rₙ = -2κ`
- `strictMonoOn_sinh_div`, `one_lt_sinh_div`: the speed
- `isLinearTodaWave_cos`, `tendsto_todaSound`: the speed of sound `1`

## Not covered
Solutions with many solitons, the periodic waves of the chain (elliptic functions) and the
continuum limit that leads to the equation of Korteweg and de Vries.

## References
- M. Toda, *Vibration of a Chain with Nonlinear Interaction*, J. Phys. Soc. Jpn. **22**, 431 (1967)
-/

@[expose] public section

open Real Filter Finset PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.Integrable

/-- **Newton's equations of the infinite Toda chain**, with `p = q'`. -/
structure IsInfiniteTodaSolution (q p : ℤ → ℝ → ℝ) : Prop where
  /-- `q' = p`. -/
  velocity : ∀ n t, HasDerivAt (q n) (p n t) t
  /-- The force is that of the two neighbours. -/
  force : ∀ n t, HasDerivAt (p n)
    (exp (q (n - 1) t - q n t) - exp (q n t - q (n + 1) t)) t

/-- The distances `rₙ = q_{n+1} - qₙ` obey
`rₙ'' = 2 e^{-rₙ} - e^{-r_{n+1}} - e^{-r_{n-1}}`. -/
theorem IsInfiniteTodaSolution.hasDerivAt_distance {q p : ℤ → ℝ → ℝ}
    (h : IsInfiniteTodaSolution q p) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s => q (n + 1) s - q n s) (p (n + 1) t - p n t) t ∧
      HasDerivAt (fun s => p (n + 1) s - p n s)
        (2 * exp (-(q (n + 1) t - q n t)) - exp (-(q (n + 2) t - q (n + 1) t))
          - exp (-(q n t - q (n - 1) t))) t := by
  refine ⟨(h.velocity (n + 1) t).sub (h.velocity n t),
    ((h.force (n + 1) t).sub (h.force n t)).congr_deriv ?_⟩
  rw [add_sub_cancel_right, show n + 1 + 1 = n + 2 by ring, neg_sub, neg_sub, neg_sub]
  ring

/-! ### The solitary wave -/

/-- The phase `κ n - t sinh κ`. -/
noncomputable def todaPhase (κ : ℝ) (n : ℤ) (t : ℝ) : ℝ := κ * n - sinh κ * t

/-- The position `log cosh (x - κ) - log cosh x` of the particle `n` in the solitary wave. -/
noncomputable def todaSolitonPosition (κ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  log (cosh (todaPhase κ n t - κ)) - log (cosh (todaPhase κ n t))

/-- The velocity of the particle `n` in the solitary wave. -/
noncomputable def todaSolitonMomentum (κ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  sinh κ * (tanh (todaPhase κ n t) - tanh (todaPhase κ n t - κ))

private theorem todaPhase_succ (κ : ℝ) (n : ℤ) (t : ℝ) :
    todaPhase κ (n + 1) t = todaPhase κ n t + κ := by
  simp only [todaPhase]
  push_cast
  ring

private theorem todaPhase_pred (κ : ℝ) (n : ℤ) (t : ℝ) :
    todaPhase κ (n - 1) t = todaPhase κ n t - κ := by
  simp only [todaPhase]
  push_cast
  ring

/-- `cosh (x + κ) cosh (x - κ) = cosh² x + sinh² κ`. -/
private theorem cosh_add_mul_cosh_sub (x κ : ℝ) :
    cosh (x + κ) * cosh (x - κ) = cosh x ^ 2 + sinh κ ^ 2 := by
  rw [cosh_add, cosh_sub]
  have h1 := cosh_sq κ
  have h2 := cosh_sq x
  linear_combination cosh x ^ 2 * h1 + sinh κ ^ 2 * h2

/-- **The form of the solitary wave**: `e^{-rₙ} = 1 + sinh² κ / cosh² (κ n - t sinh κ)`. -/
theorem exp_neg_todaSoliton_distance (κ : ℝ) (n : ℤ) (t : ℝ) :
    exp (-(todaSolitonPosition κ (n + 1) t - todaSolitonPosition κ n t))
      = 1 + sinh κ ^ 2 / cosh (todaPhase κ n t) ^ 2 := by
  set x := todaPhase κ n t with hx
  have e : -(todaSolitonPosition κ (n + 1) t - todaSolitonPosition κ n t)
      = log (cosh (x + κ)) + log (cosh (x - κ)) - (log (cosh x) + log (cosh x)) := by
    simp only [todaSolitonPosition, todaPhase_succ, add_sub_cancel_right, ← hx]
    ring
  have c := (cosh_pos x).ne'
  rw [e, exp_sub, exp_add, exp_add, exp_log (cosh_pos _), exp_log (cosh_pos _),
    exp_log (cosh_pos _), cosh_add_mul_cosh_sub]
  field_simp

/-- **The solitary wave solves the equations of the chain.** -/
theorem isInfiniteTodaSolution_soliton (κ : ℝ) :
    IsInfiniteTodaSolution (todaSolitonPosition κ) (todaSolitonMomentum κ) := by
  have dphase : ∀ (n : ℤ) (t : ℝ), HasDerivAt (todaPhase κ n) (-sinh κ) t := fun n t => by
    have e : todaPhase κ n = fun s => κ * n - sinh κ * s := rfl
    rw [e]
    simpa using ((hasDerivAt_id t).const_mul (sinh κ)).const_sub (κ * n)
  have dlog : ∀ x : ℝ, HasDerivAt (fun y => log (cosh y)) (tanh x) x := fun x => by
    rw [tanh_eq_sinh_div_cosh]
    exact (hasDerivAt_cosh x).log (cosh_pos x).ne'
  -- the force between the neighbours `n` and `n + 1`
  have bond : ∀ (n : ℤ) (t : ℝ),
      exp (todaSolitonPosition κ n t - todaSolitonPosition κ (n + 1) t)
        = 1 + sinh κ ^ 2 / cosh (todaPhase κ n t) ^ 2 := fun n t => by
    rw [← exp_neg_todaSoliton_distance, neg_sub]
  refine ⟨fun n t => ?_, fun n t => ?_⟩
  · have h1 := (dlog _).comp t ((dphase n t).sub_const κ)
    have h2 := (dlog _).comp t (dphase n t)
    refine (h1.sub h2).congr_deriv ?_
    simp only [todaSolitonMomentum]
    ring
  · have h1 := (hasDerivAt_tanh_one_sub_sq _).comp t (dphase n t)
    have h2 := (hasDerivAt_tanh_one_sub_sq _).comp t ((dphase n t).sub_const κ)
    refine ((h1.sub h2).const_mul (sinh κ)).congr_deriv ?_
    have b' := bond (n - 1) t
    rw [sub_add_cancel, todaPhase_pred] at b'
    rw [b', bond, one_sub_tanh_sq, one_sub_tanh_sq]
    ring

private theorem tendsto_position (κ : ℝ) {l : Filter ℝ} {c : ℝ}
    (hc : Tendsto (fun x => cosh (x - κ) / cosh x) l (𝓝 c)) (h0 : c ≠ 0) :
    Tendsto (fun x => log (cosh (x - κ)) - log (cosh x)) l (𝓝 (log c)) :=
  (hc.log h0).congr fun _ => log_div (cosh_pos _).ne' (cosh_pos _).ne'

private theorem tendsto_cosh_ratio (κ : ℝ) :
    Tendsto (fun x => cosh (x - κ) / cosh x) atTop (𝓝 (exp (-κ))) ∧
      Tendsto (fun x => cosh (x - κ) / cosh x) atBot (𝓝 (exp κ)) := by
  have key : ∀ κ : ℝ, Tendsto (fun x => cosh (x - κ) / cosh x) atTop (𝓝 (exp (-κ))) := by
    intro κ
    have h2 : Tendsto (fun x : ℝ => exp (-(2 * x))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    have h := ((h2.const_mul (exp κ)).const_add (exp (-κ))).div (h2.const_add 1)
      (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [mul_zero, add_zero, add_zero, div_one] at h
    refine h.congr fun x => ?_
    have e : exp (-(2 * x)) = exp (-x) / exp x := by
      rw [← exp_sub]
      ring_nf
    have e1 : exp (x - κ) = exp x * exp (-κ) := by
      rw [← exp_add, sub_eq_add_neg]
    have e2 : exp (-(x - κ)) = exp (-x) * exp κ := by
      rw [← exp_add]
      ring_nf
    have p1 := exp_pos x
    have p2 := exp_pos (-x)
    simp only [Pi.div_apply, cosh_eq, e, e1, e2]
    field_simp
  refine ⟨key κ, ?_⟩
  have h := (key (-κ)).comp tendsto_neg_atBot_atTop
  rw [neg_neg] at h
  refine h.congr fun x => ?_
  rw [Function.comp_apply, sub_neg_eq_add, show -x + κ = -(x - κ) by ring, cosh_neg, cosh_neg]

/-- **The chain is shorter by `2κ`**: the changes of all distances add up to `-2κ`. -/
theorem hasSum_todaSoliton_distance {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    HasSum (fun n => todaSolitonPosition κ (n + 1) t - todaSolitonPosition κ n t) (-(2 * κ)) := by
  set r := fun n => todaSolitonPosition κ (n + 1) t - todaSolitonPosition κ n t with hr
  set Q := fun n : ℤ => todaSolitonPosition κ n t with hQ
  have neg : ∀ n, 0 ≤ -r n := by
    intro n
    have h := exp_neg_todaSoliton_distance κ n t
    refine one_le_exp_iff.1 ?_
    rw [hr]
    rw [h]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have phase_top : Tendsto (fun n : ℕ => todaPhase κ n t) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-(sinh κ * t))
      (tendsto_natCast_atTop_atTop.const_mul_atTop hκ)).congr
        fun n => by simp [todaPhase, sub_eq_add_neg]
  have phase_bot : Tendsto (fun n : ℕ => todaPhase κ (-n) t) atTop atBot := by
    have h : Tendsto (fun n : ℕ => -(κ * n) + -(sinh κ * t)) atTop atBot :=
      tendsto_atBot_add_const_right _ _
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hκ))
    exact h.congr fun n => by simp [todaPhase, sub_eq_add_neg]
  have c := tendsto_cosh_ratio κ
  have top : Tendsto (fun n : ℕ => Q n) atTop (𝓝 (-κ)) := by
    have h := (tendsto_position κ c.1 (exp_pos _).ne').comp phase_top
    rwa [log_exp] at h
  have bot : Tendsto (fun n : ℕ => Q (-n)) atTop (𝓝 κ) := by
    have h := (tendsto_position κ c.2 (exp_pos _).ne').comp phase_bot
    rwa [log_exp] at h
  have right : HasSum (fun n : ℕ => -r n) (Q 0 + κ) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => neg n) _).2 ?_
    have e : ∀ m : ℕ, ∑ n ∈ range m, -r n = Q 0 - Q m := fun m => by
      have h := sum_range_sub' (fun n : ℕ => Q n) m
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h
      rw [← h]
      exact sum_congr rfl fun n _ => by rw [hr, neg_sub]
    simp only [e]
    simpa using top.const_sub (Q 0)
  have left : HasSum (fun n : ℕ => -r (-(n + 1 : ℤ))) (κ - Q 0) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => neg _) _).2 ?_
    have e : ∀ m : ℕ, ∑ n ∈ range m, -r (-(n + 1 : ℤ)) = Q (-m) - Q 0 := fun m => by
      have h := sum_range_sub (fun n : ℕ => Q (-n)) m
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, neg_zero] at h
      rw [← h]
      refine sum_congr rfl fun n _ => ?_
      have e' : -(n + 1 : ℤ) + 1 = -n := by ring
      simp only [hr, hQ, e', neg_sub]
    simp only [e]
    exact bot.sub_const (Q 0)
  have h := HasSum.of_nat_of_neg_add_one (f := fun n => -r n) right left
  rw [show Q 0 + κ + (κ - Q 0) = 2 * κ by ring] at h
  simpa only [neg_neg] using h.neg

/-! ### The speed -/

/-- The wave is **faster than sound**: its speed `sinh κ / κ` is larger than `1`. -/
theorem one_lt_sinh_div {κ : ℝ} (hκ : 0 < κ) : 1 < sinh κ / κ :=
  (one_lt_div hκ).2 (self_lt_sinh_iff.2 hκ)

/-- A higher wave is faster: the speed grows with `κ`, and so does the height `sinh² κ`. -/
theorem strictMonoOn_sinh_div : StrictMonoOn (fun κ => sinh κ / κ) (Set.Ioi 0) := by
  have num : ∀ x : ℝ, 0 < x → 0 < cosh x * x - sinh x := by
    have mono : StrictMonoOn (fun x => cosh x * x - sinh x) (Set.Ici 0) := by
      have d : ∀ x : ℝ, HasDerivAt (fun x => cosh x * x - sinh x) (sinh x * x) x := fun x =>
        (((hasDerivAt_cosh x).mul (hasDerivAt_id x)).sub (hasDerivAt_sinh x)).congr_deriv (by
          rw [id_eq]
          ring)
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ => (d x).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(d x).deriv]
      exact mul_pos (sinh_pos_iff.2 hx) hx
    intro x hx
    simpa using mono Set.self_mem_Ici (le_of_lt hx) hx
  have d : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => sinh x / x)
      ((cosh x * x - sinh x * 1) / x ^ 2) x := fun x hx =>
    (hasDerivAt_sinh x).div (hasDerivAt_id x) hx.ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(d x hx).deriv, mul_one]
  exact div_pos (num x hx) (pow_pos hx 2)

/-- The solitary wave moves without change of form: after the time `κ / sinh κ` it has advanced
by one particle. -/
theorem todaSolitonPosition_shift {κ : ℝ} (hκ : κ ≠ 0) (n : ℤ) (t : ℝ) :
    todaSolitonPosition κ (n + 1) (t + κ / sinh κ) = todaSolitonPosition κ n t := by
  have hs : sinh κ ≠ 0 := sinh_ne_zero.2 hκ
  have e : todaPhase κ (n + 1) (t + κ / sinh κ) = todaPhase κ n t := by
    simp only [todaPhase]
    push_cast
    field_simp
    ring
  rw [todaSolitonPosition, e, todaSolitonPosition]

/-- The linearized chain, `rₙ'' = r_{n+1} + r_{n-1} - 2 rₙ`, has the waves `cos (kn - ωt)` with
`ω = 2 sin (k/2)`. -/
theorem isLinearTodaWave_cos (k : ℝ) (n : ℤ) (t : ℝ) :
    deriv (deriv fun s => cos (k * n - 2 * sin (k / 2) * s)) t
      = cos (k * (n + 1 : ℤ) - 2 * sin (k / 2) * t)
        + cos (k * (n - 1 : ℤ) - 2 * sin (k / 2) * t)
        - 2 * cos (k * n - 2 * sin (k / 2) * t) := by
  set w := 2 * sin (k / 2) with hw
  have dp : ∀ s, HasDerivAt (fun s => k * n - w * s) (-w) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul w).const_sub (k * n)
  have d1 : deriv (fun s => cos (k * n - w * s)) = fun s => w * sin (k * n - w * s) :=
    funext fun s => ((dp s).cos.congr_deriv (by ring)).deriv
  have d2 : HasDerivAt (fun s => w * sin (k * n - w * s))
      (-w ^ 2 * cos (k * n - w * t)) t :=
    ((dp t).sin.const_mul w).congr_deriv (by ring)
  have ck : cos k = 1 - 2 * sin (k / 2) ^ 2 := by
    have h := cos_two_mul (k / 2)
    rw [mul_div_cancel₀ k two_ne_zero] at h
    have h' := sin_sq_add_cos_sq (k / 2)
    linear_combination h + 2 * h'
  have e1 : k * ((n + 1 : ℤ) : ℝ) - w * t = (k * n - w * t) + k := by
    push_cast
    ring
  have e2 : k * ((n - 1 : ℤ) : ℝ) - w * t = (k * n - w * t) - k := by
    push_cast
    ring
  rw [d1, d2.deriv, e1, e2, cos_add (k * n - w * t) k, cos_sub (k * n - w * t) k, ck, hw]
  ring

/-- **The speed of sound** of the linearized chain is `1`: `ω/k → 1` for long waves. -/
theorem tendsto_todaSound : Tendsto (fun k => 2 * sin (k / 2) / k) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt (fun k => 2 * sin (k / 2)) 1 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).div_const 2).sin).const_mul 2
    exact this.congr_deriv (by norm_num)
  refine h.tendsto_slope_zero.congr fun k => ?_
  simp [div_eq_inv_mul]

end PhysicsMath.ClassicalMechanics.Integrable
