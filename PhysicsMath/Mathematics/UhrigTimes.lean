module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import PhysicsMath.Mathematics.SwitchingSign

/-!
# Uhrig's times

For the times `t_j = T sin²(π j/(2n + 2))`, `j = 1, …, n`, the integral of a function with the sign
that is flipped at these times vanishes for every polynomial of degree less than `n`. Hence it is
of the order `T^{n+1}` for a smooth function.

## Main definitions
- `uhrigTime T n j`: the time `t_{j+1}`

## Main results
- `sum_alternating_sin_pow`: `∑_{j < 2N} (-1)^j sin^{2m} (πj/2N) = 0` for `m < N`
- `switchedPhase_eq_primitive`
- `switchedPhase_uhrig_polynomial`: **the phase of a polynomial of degree `< n` vanishes**
- `abs_switchedPhase_uhrig_le`: the bound for smooth functions

## References
- G. S. Uhrig, *Keeping a Quantum Bit Alive by Optimized π-Pulse Sequences*,
  Phys. Rev. Lett. **98**, 100504 (2007)
-/

@[expose] public section

open Finset MeasureTheory Set Complex

namespace PhysicsMath.Mathematics

/-- **The alternating sum of the powers of the squared sines** vanishes below the order `N`. -/
theorem sum_alternating_sin_pow {N m : ℕ} (hm : m < N) :
    ∑ j ∈ range (2 * N), (-1 : ℝ) ^ j * (Real.sin (Real.pi * j / (2 * N)) ^ 2) ^ m = 0 := by
  have hN : N ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt m.zero_le hm)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  set ζ : ℂ := cexp (2 * Real.pi * I / ((2 * N : ℕ) : ℂ)) with hζ
  have hprim : IsPrimitiveRoot ζ (2 * N) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hhalf : ζ ^ N = -1 := by
    rw [hζ, ← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]
    refine congrArg cexp ?_
    push_cast
    field_simp
  -- the squared sine in terms of the root of unity
  have hsin : ∀ j : ℕ, ((Real.sin (Real.pi * j / (2 * N)) ^ 2 : ℝ) : ℂ)
      = -(1 - ζ ^ j) ^ 2 / (4 * ζ ^ j) := by
    intro j
    set θ : ℂ := ((Real.pi * j / (2 * N) : ℝ) : ℂ) with hθ
    have hw : ζ ^ j = cexp (θ * I) ^ 2 := by
      rw [hζ, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
      refine congrArg cexp ?_
      rw [hθ]
      push_cast
      field_simp
    have hu : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
    rw [hw, ofReal_pow, ofReal_sin, ← hθ, Complex.sin, neg_mul, Complex.exp_neg]
    field_simp
    linear_combination (4 * (1 - cexp (θ * I) ^ 2) ^ 2) * I_sq
  have hterm : ∀ j : ℕ, (-1 : ℂ) ^ j * (-(1 - ζ ^ j) ^ 2 / (4 * ζ ^ j)) ^ m
      = ∑ i ∈ range (2 * m + 1),
        (-1 / 4) ^ m * (-1) ^ i * ((2 * m).choose i) * (ζ ^ (N - m + i)) ^ j := by
    intro j
    have hw : ζ ^ j ≠ 0 := pow_ne_zero _ (hprim.ne_zero (by omega))
    have h1 : (-1 : ℂ) ^ j = (ζ ^ j) ^ (N - m) * (ζ ^ j) ^ m := by
      rw [← hhalf, ← pow_add, Nat.sub_add_cancel hm.le, ← pow_mul, ← pow_mul, mul_comm]
    have h2 : (1 - ζ ^ j) ^ (2 * m)
        = ∑ i ∈ range (2 * m + 1), (-1) ^ i * (ζ ^ j) ^ i * ((2 * m).choose i) := by
      rw [sub_eq_neg_add, add_pow]
      refine sum_congr rfl fun i _ => ?_
      rw [neg_pow, one_pow, mul_one]
    have h3 : (-(1 - ζ ^ j) ^ 2 / (4 * ζ ^ j)) ^ m
        = (-1 / 4) ^ m * (1 - ζ ^ j) ^ (2 * m) / (ζ ^ j) ^ m := by
      rw [pow_mul, ← mul_pow, ← div_pow]
      refine congrArg (· ^ m) ?_
      field_simp
    rw [h1, h3, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hw), h2, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have e : (ζ ^ (N - m + i)) ^ j = (ζ ^ j) ^ (N - m) * (ζ ^ j) ^ i := by
      rw [← pow_add, ← pow_mul, ← pow_mul, mul_comm]
    rw [e]
    ring
  have hgeom : ∀ i ∈ range (2 * m + 1), ∑ j ∈ range (2 * N), (ζ ^ (N - m + i)) ^ j = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hne : ζ ^ (N - m + i) ≠ 1 := hprim.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self,
      zero_div]
  refine ofReal_injective ?_
  rw [ofReal_sum, ofReal_zero]
  have e : ∀ j : ℕ, (((-1 : ℝ) ^ j * (Real.sin (Real.pi * j / (2 * N)) ^ 2) ^ m : ℝ) : ℂ)
      = (-1 : ℂ) ^ j * (-(1 - ζ ^ j) ^ 2 / (4 * ζ ^ j)) ^ m := fun j => by
    rw [ofReal_mul, ofReal_pow, ofReal_pow, hsin, ofReal_neg, ofReal_one]
  simp only [e, hterm]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  rw [← mul_sum, hgeom i hi, mul_zero]

/-- The switched phase in terms of a primitive of the function. -/
theorem switchedPhase_eq_primitive {a : ℕ → ℝ} {ω P : ℝ → ℝ}
    (hP : ∀ x y, ∫ s in x..y, ω s = P y - P x) (h0 : P 0 = 0) (n : ℕ) (T : ℝ) :
    switchedPhase a ω n T = P T + 2 * ∑ j ∈ range n, (-1) ^ (n - j) * P (a j) := by
  induction n generalizing T with
  | zero => simp [switchedPhase, hP, h0]
  | succ n ih =>
    have h : ∑ j ∈ range n, (-1 : ℝ) ^ (n + 1 - j) * P (a j)
        = -∑ j ∈ range n, (-1) ^ (n - j) * P (a j) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [Nat.sub_add_comm (Finset.mem_range.1 hj).le, pow_succ]
      ring
    rw [switchedPhase, ih, hP, sum_range_succ, h, Nat.add_sub_cancel_left]
    ring

/-- **Uhrig's times** `t_{j+1} = T sin²(π (j+1)/(2n + 2))` of `n` pulses in `[0, T]`; from `j = n`
on the value stays at `T`. -/
noncomputable def uhrigTime (T : ℝ) (n j : ℕ) : ℝ :=
  T * Real.sin (Real.pi * (min (j + 1) (n + 1) : ℕ) / (2 * (n + 1 : ℕ))) ^ 2

private theorem uhrigAngle_mem (n j : ℕ) :
    Real.pi * (min (j + 1) (n + 1) : ℕ) / (2 * (n + 1 : ℕ)) ∈ Icc 0 (Real.pi / 2) := by
  have h : ((min (j + 1) (n + 1) : ℕ) : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_le.2 (min_le_right _ _)
  have hN : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.2 n.succ_pos
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) two_pos]
  have := mul_le_mul_of_nonneg_left h Real.pi_pos.le
  linarith

private theorem sin_uhrigAngle_nonneg (n j : ℕ) :
    0 ≤ Real.sin (Real.pi * (min (j + 1) (n + 1) : ℕ) / (2 * (n + 1 : ℕ))) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (uhrigAngle_mem n j).1
    ((uhrigAngle_mem n j).2.trans (by linarith [Real.pi_pos]))

theorem monotone_uhrigTime {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Monotone (uhrigTime T n) := by
  intro i j hij
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sin_uhrigAngle_nonneg n i) ?_ 2) hT
  have hmem : ∀ k, Real.pi * (min (k + 1) (n + 1) : ℕ) / (2 * (n + 1 : ℕ))
      ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun k =>
    ⟨by linarith [(uhrigAngle_mem n k).1, Real.pi_pos], (uhrigAngle_mem n k).2⟩
  refine Real.strictMonoOn_sin.monotoneOn (hmem i) (hmem j) ?_
  gcongr

theorem uhrigTime_nonneg {T : ℝ} (hT : 0 ≤ T) (n j : ℕ) : 0 ≤ uhrigTime T n j :=
  mul_nonneg hT (sq_nonneg _)

theorem uhrigTime_le {T : ℝ} (hT : 0 ≤ T) (n j : ℕ) : uhrigTime T n j ≤ T :=
  mul_le_of_le_one_right hT (Real.sin_sq_le_one _)

/-- The identity of the times that makes the phase of `s^k`, `k < n`, vanish. -/
private theorem sum_uhrig_eq_zero {n m : ℕ} (hm0 : m ≠ 0) (hm : m ≤ n) :
    1 + 2 * ∑ j ∈ range n, (-1 : ℝ) ^ (n - j)
      * (Real.sin (Real.pi * (j + 1 : ℕ) / (2 * (n + 1 : ℕ))) ^ 2) ^ m = 0 := by
  set N : ℕ := n + 1 with hN
  set y : ℕ → ℝ := fun j => (Real.sin (Real.pi * j / (2 * N)) ^ 2) ^ m with hy
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have h0 : y 0 = 0 := by simp [hy, hm0]
  have htop : y N = 1 := by
    have e : Real.pi * N / (2 * N) = Real.pi / 2 := by field_simp
    simp only [hy, e, Real.sin_pi_div_two, one_pow]
  have hrefl : ∀ j < n, (-1 : ℝ) ^ (N + 1 + j) * y (N + 1 + j)
      = (-1) ^ (n - 1 - j + 1) * y (n - 1 - j + 1) := by
    intro j hj
    have h1 : N + 1 + j + (n - 1 - j + 1) = 2 * N := by omega
    have h2 : ((N + 1 + j : ℕ) : ℝ) = 2 * N - ((n - 1 - j + 1 : ℕ) : ℝ) := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast h1
    have h3 : (-1 : ℝ) ^ (N + 1 + j) = (-1) ^ (n - 1 - j + 1) := by
      exact neg_one_pow_congr (Nat.even_add.1 (h1 ▸ even_two_mul N))
    have e : Real.pi * (2 * N - ((n - 1 - j + 1 : ℕ) : ℝ)) / (2 * N)
        = Real.pi - Real.pi * ((n - 1 - j + 1 : ℕ) : ℝ) / (2 * N) := by
      field_simp
    rw [h3]
    simp only [hy, h2, e, Real.sin_pi_sub]
  have hsum := sum_alternating_sin_pow (N := N) (m := m) (by omega)
  have hsplit : ∑ j ∈ range (2 * N), (-1 : ℝ) ^ j * y j
      = 2 * (∑ j ∈ range n, (-1) ^ (j + 1) * y (j + 1)) + (-1) ^ N := by
    have e : 2 * N = (N + 1) + n := by omega
    have e1 : ∑ j ∈ range (N + 1), (-1 : ℝ) ^ j * y j
        = ∑ j ∈ range n, (-1) ^ (j + 1) * y (j + 1) + (-1) ^ N := by
      rw [sum_range_succ, htop, mul_one, sum_range_succ', h0, mul_zero, add_zero]
    have e2 : ∑ j ∈ range n, (-1 : ℝ) ^ (N + 1 + j) * y (N + 1 + j)
        = ∑ j ∈ range n, (-1) ^ (j + 1) * y (j + 1) := by
      rw [sum_congr rfl fun j hj => hrefl j (Finset.mem_range.1 hj)]
      exact sum_range_reflect (fun j => (-1 : ℝ) ^ (j + 1) * y (j + 1)) n
    rw [e, sum_range_add, e1, e2]
    ring
  have h : 2 * (∑ j ∈ range n, (-1 : ℝ) ^ (j + 1) * y (j + 1)) + (-1) ^ N = 0 := by
    rw [← hsplit]
    exact hsum
  have hsign : ∀ j ∈ range n, (-1 : ℝ) ^ (n - j) * y (j + 1)
      = (-1) ^ N * ((-1) ^ (j + 1) * y (j + 1)) := by
    intro j hj
    rw [← mul_assoc, ← pow_add]
    congr 1
    have h1 : N + (j + 1) = (n - j) + 2 * (j + 1) := by
      have := Finset.mem_range.1 hj
      omega
    rw [h1, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hsq : (-1 : ℝ) ^ N * (-1) ^ N = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  change 1 + 2 * ∑ j ∈ range n, (-1 : ℝ) ^ (n - j) * y (j + 1) = 0
  rw [sum_congr rfl hsign, ← mul_sum]
  linear_combination (-1 : ℝ) ^ N * h - hsq

/-- The phase of a power `s^k`, `k < n`, vanishes. -/
private theorem switchedPhase_uhrig_pow {n k : ℕ} (hk : k < n) (T : ℝ) :
    switchedPhase (uhrigTime T n) (fun s => s ^ k) n T = 0 := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [switchedPhase_eq_primitive (P := fun s => s ^ (k + 1) / (k + 1))
    (fun x y => by rw [integral_pow, sub_div]) (by simp)]
  have h : ∀ j ∈ range n, (-1 : ℝ) ^ (n - j) * (uhrigTime T n j ^ (k + 1) / (k + 1))
      = T ^ (k + 1) / (k + 1) * ((-1) ^ (n - j)
        * (Real.sin (Real.pi * (j + 1 : ℕ) / (2 * (n + 1 : ℕ))) ^ 2) ^ (k + 1)) := by
    intro j hj
    have hmin : min (j + 1) (n + 1) = j + 1 := by
      have := Finset.mem_range.1 hj
      omega
    rw [uhrigTime, hmin, mul_pow]
    ring
  rw [sum_congr rfl h, ← mul_sum]
  linear_combination (T ^ (k + 1) / (k + 1))
    * sum_uhrig_eq_zero (n := n) (m := k + 1) k.succ_ne_zero hk

/-- The phase is linear in the function. -/
private theorem switchedPhase_uhrig_eq_integral {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {ω : ℝ → ℝ}
    (hω : Continuous ω) : switchedPhase (uhrigTime T n) ω n T
      = ∫ s in 0..T, switchSign (uhrigTime T n) n s * ω s :=
  switchedPhase_eq_integral (monotone_uhrigTime hT n) (uhrigTime_nonneg hT n 0)
    (fun x y => hω.intervalIntegrable x y) fun j _ => uhrigTime_le hT n j

/-- **With Uhrig's times the phase of every polynomial of degree less than `n` vanishes.** -/
theorem switchedPhase_uhrig_polynomial {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (c : ℕ → ℝ) :
    switchedPhase (uhrigTime T n) (fun s => ∑ k ∈ range n, c k * s ^ k) n T = 0 := by
  rw [switchedPhase_uhrig_eq_integral hT n (by fun_prop)]
  simp only [mul_sum]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    intervalIntegrable_switchSign_mul (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine sum_eq_zero fun k hk => ?_
  have h := switchedPhase_uhrig_pow (Finset.mem_range.1 hk) T
  rw [switchedPhase_uhrig_eq_integral hT n (by fun_prop)] at h
  simp only [mul_left_comm _ (c k)]
  rw [intervalIntegral.integral_const_mul, h, mul_zero]

/-- **The phase of a smooth function** is of the order `T^{n+1}`: for `n = m + 1` pulses it is at
most `C T^{m+2}/m!`, where `C` bounds the derivative of order `n`. -/
theorem abs_switchedPhase_uhrig_le {T C : ℝ} (hT : 0 < T) {m : ℕ} {ω : ℝ → ℝ}
    (hω : ContDiff ℝ (m + 1) ω) (hC : ∀ s ∈ Icc 0 T, |iteratedDeriv (m + 1) ω s| ≤ C) :
    |switchedPhase (uhrigTime T (m + 1)) ω (m + 1) T| ≤ C * T ^ (m + 2) / m.factorial := by
  set c : ℕ → ℝ := fun k => (k.factorial : ℝ)⁻¹ * iteratedDerivWithin k ω (Icc 0 T) 0 with hc
  set p : ℝ → ℝ := fun s => ∑ k ∈ range (m + 1), c k * s ^ k with hp
  have hpc : Continuous p := by
    rw [hp]
    fun_prop
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (left_mem_Icc.2 hT.le))
  have htaylor : ∀ s ∈ Icc 0 T, |ω s - p s| ≤ C * T ^ (m + 1) / m.factorial := by
    intro s hs
    have hbound : ∀ y ∈ Icc 0 T, ‖iteratedDerivWithin (m + 1) ω (Icc 0 T) y‖ ≤ C := by
      intro y hy
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) hω.contDiffAt hy]
      exact hC y hy
    have h := taylor_mean_remainder_bound hω.contDiffOn hs hbound
    have e : taylorWithinEval ω m (Icc 0 T) 0 s = p s := by
      rw [taylor_within_apply]
      refine sum_congr rfl fun k _ => ?_
      simp only [hc, sub_zero, smul_eq_mul]
      ring
    rw [e, Real.norm_eq_abs, sub_zero] at h
    refine h.trans ?_
    gcongr
    exacts [hs.1, hs.2]
  have h0 : switchedPhase (uhrigTime T (m + 1)) p (m + 1) T = 0 :=
    switchedPhase_uhrig_polynomial hT.le c
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable
      (fun s => switchSign (uhrigTime T (m + 1)) (m + 1) s * f s) volume 0 T := fun f hf =>
    intervalIntegrable_switchSign_mul (hf.intervalIntegrable _ _)
  have h : switchedPhase (uhrigTime T (m + 1)) ω (m + 1) T
      = ∫ s in 0..T, switchSign (uhrigTime T (m + 1)) (m + 1) s * (ω s - p s) := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (hi ω hω.continuous) (hi p hpc),
      ← switchedPhase_uhrig_eq_integral hT.le _ hω.continuous,
      ← switchedPhase_uhrig_eq_integral hT.le _ hpc, h0, sub_zero]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (C := C * T ^ (m + 1) / m.factorial)
    (f := fun s => switchSign (uhrigTime T (m + 1)) (m + 1) s * (ω s - p s)) fun s hs => by
      rw [uIoc_of_le hT.le] at hs
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_switchSign, one_mul]
      exact htaylor s (Ioc_subset_Icc_self hs)
  rw [← h, Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hb
  refine hb.trans_eq ?_
  ring

end PhysicsMath.Mathematics
