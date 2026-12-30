module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.ClassicalMechanics.Oscillations.ShakenPendulumStability

/-!
# A Paul trap with a square wave: the exact stability boundary

The force on the ion is `+k²x` during a time `s` and `-k²x` during the next, and so on. These are
the equations of the pendulum with a shaken support (`ShakenPendulum.lean`) without gravity. With
`θ = ks` the map over one period has the trace `2 cos θ cosh θ`. The motion is **stable exactly up
to the first root `θ₁` of `cos θ cosh θ = -1`**, `1.87 < θ₁ < 1.88`: all motions are bounded for
`0 < θ < θ₁`, and some run away for `θ₁ < θ ≤ π`. The other axis of a quadrupole field sees the
same force delayed by `s`, so both axes are stable together.

## Physical assumptions
- Input: Newton's equation for an ion in a quadrupole field switched instantaneously, one
  direction at a time.

## Not covered
The points `θ = θ₁`, further stability windows at `θ > π`.

## Main results
- `trace_squareWave`
- `exists_squareWave_boundary`: **the stability boundary**

## References
- W. Paul, *Electromagnetic traps for charged and neutral particles*, Rev. Mod. Phys. **62**, 531
  (1990)
-/

@[expose] public section

open Set Real

namespace PhysicsMath.AtomicPhysics.IonTraps

open ClassicalMechanics.Oscillations

variable {k s : ℝ}

/-- The trace of the map over one period is `2 cos θ cosh θ` with `θ = ks`. -/
theorem trace_squareWave (hk : 0 < k) (s : ℝ) :
    (periodMatrix 0 k s).trace = 2 * (cos (k * s) * cosh (k * s)) := by
  have h : (0 : ℝ) ^ 2 < k ^ 2 := by
    rw [zero_pow two_ne_zero]
    positivity
  have g : growthRate 0 k = k := by
    rw [growthRate, zero_pow two_ne_zero, add_zero, sqrt_sq hk.le]
  have f : shakenFrequency 0 k = k := by
    rw [shakenFrequency, zero_pow two_ne_zero, sub_zero, sqrt_sq hk.le]
  rw [trace_periodMatrix h, g, f]
  ring

private theorem strictAntiOn_cos_mul_cosh :
    StrictAntiOn (fun x => cos x * cosh x) (Icc 0 π) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun x hx => ?_
  rw [interior_Icc] at hx
  have d : HasDerivAt (fun x => cos x * cosh x) (-sin x * cosh x + cos x * sinh x) x :=
    (hasDerivAt_cos x).mul (hasDerivAt_cosh x)
  rw [d.deriv]
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hc := cosh_pos x
  have hsh : 0 < sinh x := sinh_pos_iff.2 hx.1
  rcases lt_or_ge x (π / 2) with h | h
  · have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], h⟩
    have h1 : x * cos x < sin x := by
      have := lt_tan hx.1 h
      rwa [tan_eq_sin_div_cos, lt_div_iff₀ hcos] at this
    have h2 : sinh x ≤ x * cosh x := by
      have d : ∀ y, HasDerivAt (fun y => y * cosh y - sinh y) (y * sinh y) y := fun y => by
        refine (((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub
          (hasDerivAt_sinh y)).congr_deriv ?_
        simp only [id_eq]
        ring
      have m : MonotoneOn (fun y => y * cosh y - sinh y) (Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun y _ => (d y).continuousAt.continuousWithinAt)
          (fun y _ => (d y).hasDerivWithinAt) fun y hy => ?_
        rw [interior_Ici] at hy
        exact mul_nonneg (le_of_lt hy) (sinh_nonneg_iff.2 (le_of_lt hy))
      have := m self_mem_Ici (mem_Ici.2 hx.1.le) hx.1.le
      simp only [zero_mul, sinh_zero, sub_zero] at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hcos.le, mul_lt_mul_of_pos_right h1 hc]
  · have hcos : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hx.2, pi_pos])
    nlinarith [mul_pos hs hc, mul_nonpos_of_nonpos_of_nonneg hcos hsh.le]

private theorem exp_bounds {x a b : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (ha : a ≤ ∑ m ∈ Finset.range 7, x ^ m / m.factorial)
    (hb : (∑ m ∈ Finset.range 7, x ^ m / m.factorial)
      + x ^ 7 * (7 + 1) / (Nat.factorial 7 * 7) ≤ b) : a ≤ exp x ∧ exp x ≤ b :=
  ⟨ha.trans (sum_le_exp_of_nonneg h0 7), (exp_bound' h0 h1 (n := 7) (by norm_num)).trans
    (by exact_mod_cast hb)⟩

private theorem neg_one_lt_at_187 : -1 < cos 1.87 * cosh 1.87 := by
  have e : exp 1.87 = exp 0.935 ^ 2 := by
    rw [← exp_natCast_mul]
    norm_num
  obtain ⟨low, high⟩ := exp_bounds (x := 0.935) (a := 2.545) (b := 2.549) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have l2 : 6.477 ≤ exp 1.87 := by
    rw [e]
    nlinarith
  have h2 : exp 1.87 ≤ 6.498 := by
    rw [e]
    nlinarith [exp_pos 0.935]
  have m : exp (-1.87) ≤ 0.155 := by
    rw [exp_neg]
    exact (inv_anti₀ (by norm_num) l2).trans (by norm_num)
  have c : cosh 1.87 ≤ 3.33 := by
    rw [cosh_eq]
    linarith
  have y0 : 0 < 1.87 - π / 2 := by linarith [pi_lt_d6]
  have s : -0.2993 ≤ cos 1.87 := by
    have h : cos 1.87 = -sin (1.87 - π / 2) := by
      rw [sin_sub_pi_div_two, neg_neg]
    rw [h]
    have := sin_lt y0
    linarith [pi_gt_d6]
  nlinarith [cosh_pos 1.87]

private theorem lt_neg_one_at_188 : cos 1.88 * cosh 1.88 < -1 := by
  have e : exp 1.88 = exp 0.94 ^ 2 := by
    rw [← exp_natCast_mul]
    norm_num
  obtain ⟨low, high⟩ := exp_bounds (x := 0.94) (a := 2.559) (b := 2.561) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have l2 : 6.548 ≤ exp 1.88 := by
    rw [e]
    nlinarith
  have h2 : exp 1.88 ≤ 6.56 := by
    rw [e]
    nlinarith [exp_pos 0.94]
  have m : 0.152 ≤ exp (-1.88) := by
    rw [exp_neg]
    exact le_trans (by norm_num) (inv_anti₀ (exp_pos _) h2)
  have c : 3.35 ≤ cosh 1.88 := by
    rw [cosh_eq]
    linarith
  set y := 1.88 - π / 2 with hy
  have y0 : 0.3092 ≤ y := by linarith [pi_lt_d6]
  have y1 : y ≤ 0.30921 := by linarith [pi_gt_d6]
  have s : cos 1.88 ≤ -0.3 := by
    have h : cos 1.88 = -sin y := by
      rw [hy, sin_sub_pi_div_two, neg_neg]
    rw [h]
    have h1 := sin_gt_sub_cube (x := y) (by linarith)
    have h3 : y ^ 3 ≤ 0.30921 ^ 3 := pow_le_pow_left₀ (by linarith) y1 3
    have h4 : (0.30921 : ℝ) ^ 3 ≤ 0.03 := by norm_num
    linarith
  nlinarith

/-- **The stability boundary of the square-wave trap**: there is `θ₁` in `(1.87, 1.88)` with
`cos θ₁ cosh θ₁ = -1` such that for `0 < ks < θ₁` all motions are bounded, and for
`θ₁ < ks ≤ π` some motion is not. -/
theorem exists_squareWave_boundary :
    ∃ θ₁ ∈ Ioo (1.87 : ℝ) 1.88, cos θ₁ * cosh θ₁ = -1 ∧
      ∀ k s : ℝ, 0 < k → 0 < s →
        (k * s < θ₁ → ∀ x v, IsShakenPendulumMotion 0 k s x v →
          ∃ C, ∀ t, |x t| ≤ C ∧ |v t| ≤ C) ∧
        (θ₁ < k * s → k * s ≤ π → ∃ x v, IsShakenPendulumMotion 0 k s x v ∧
          ∀ C, ∃ t, 0 ≤ t ∧ C < |x t|) := by
  have cont : ContinuousOn (fun x => cos x * cosh x) (Icc 1.87 1.88) := by fun_prop
  obtain ⟨θ, hθ, h⟩ := intermediate_value_Ioo' (by norm_num : (1.87 : ℝ) ≤ 1.88) cont
    ⟨lt_neg_one_at_188, neg_one_lt_at_187⟩
  have hπ : (1.88 : ℝ) < π := lt_trans (by norm_num) pi_gt_three
  have θm : θ ∈ Icc 0 π := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨θ, hθ, h, fun k s hk hs => ?_⟩
  have hd : (0 : ℝ) ^ 2 < k ^ 2 := by
    rw [zero_pow two_ne_zero]
    positivity
  have pos : 0 < k * s := mul_pos hk hs
  have h' : cos θ * cosh θ = -1 := h
  constructor
  · intro lt x v m
    refine m.bounded_of_abs_trace_lt hd hs ?_
    have mem : k * s ∈ Icc 0 π := ⟨pos.le, by linarith [hθ.2]⟩
    have low := strictAntiOn_cos_mul_cosh mem θm lt
    have high := strictAntiOn_cos_mul_cosh (left_mem_Icc.2 pi_pos.le) mem pos
    simp only [cos_zero, cosh_zero, mul_one] at low high
    rw [h'] at low
    rw [trace_squareWave hk, abs_lt]
    constructor <;> linarith
  · intro lt le
    refine exists_unbounded_of_two_lt_abs_trace hd hs ?_
    have high := strictAntiOn_cos_mul_cosh θm ⟨pos.le, le⟩ lt
    simp only [h'] at high
    rw [trace_squareWave hk, lt_abs]
    right
    linarith

end PhysicsMath.AtomicPhysics.IonTraps
