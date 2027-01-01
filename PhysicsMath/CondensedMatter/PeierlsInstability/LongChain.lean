module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.CondensedMatter.PeierlsInstability.KennedyLieb
public import PhysicsMath.Mathematics.LipschitzRiemannSum

/-!
# Long chains: the undistorted metal is unstable for every stiffness

The energy per site of the chain `x + (-1)^i δ` of `KennedyLieb.lean` tends to

`e(x, δ) = (κ/2) ((x - b)² + δ²) - (1/π) ∫_0^π 2 √(x² cos² k + δ² sin² k) dk`,

with an error of at most `4π (|x| + |δ|)/N`. A distortion `δ` gains at least
`(δ²/(4π|x|)) log(|x|/|δ|)` of electronic energy and costs `κ δ²/2` of elastic energy. The
logarithm wins for small `δ`, **whatever the stiffness `κ`**: the undistorted chain is never a
minimum, and the hoppings of the ground state of every long ring of even length alternate with an
amplitude that is bounded from below (for `κ, b > 0`): the metal becomes an insulator.

## Physical assumptions
Those of `PeierlsInstability/Ring.lean`; `κ, b > 0`.

## Main results
- `abs_chainEnergy_div_sub_le`: the energy per site of a long chain
- `eventually_longEnergy_lt`: **the undistorted chain is unstable**
- `exists_isLongMinimizer`, `ne_zero_of_isLongMinimizer`
- `exists_distortion_le_of_isMinimizer`: **the distortion of long rings does not vanish**

The equation of the minimum and the exponentially small distortion of a stiff lattice are in
`GapEquation.lean`.

## References
- T. Kennedy, E. H. Lieb, *Proof of the Peierls instability in one dimension*, Phys. Rev. Lett.
  **59**, 1309 (1987)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 26
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.PeierlsInstability

open Finset Filter MeasureTheory intervalIntegral
open PhysicsMath.Mathematics
open scoped Real Topology

/-! ### The band energy -/

private theorem bandEnergy_eq_norm (x δ k : ℝ) :
    bandEnergy x δ k = ‖((x * Real.cos k : ℝ) : ℂ) + (δ * Real.sin k : ℝ) * Complex.I‖ := by
  rw [Complex.norm_add_mul_I, bandEnergy, mul_pow, mul_pow]

private theorem abs_norm_add_mul_I_sub_le (a b c d : ℝ) :
    |‖(a : ℂ) + b * Complex.I‖ - ‖(c : ℂ) + d * Complex.I‖| ≤ |a - c| + |b - d| := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have h : (a : ℂ) + b * Complex.I - (c + d * Complex.I)
      = ((a - c : ℝ) : ℂ) + (b - d : ℝ) * Complex.I := by
    push_cast
    ring
  rw [h]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- The band energy is Lipschitz in the momentum. -/
theorem abs_bandEnergy_sub_momentum_le (x δ s t : ℝ) :
    |bandEnergy x δ s - bandEnergy x δ t| ≤ (|x| + |δ|) * |s - t| := by
  rw [bandEnergy_eq_norm, bandEnergy_eq_norm]
  refine (abs_norm_add_mul_I_sub_le _ _ _ _).trans ?_
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _))

/-- The band energy is Lipschitz in the hoppings, uniformly in the momentum. -/
theorem abs_bandEnergy_sub_le (x δ x' δ' k : ℝ) :
    |bandEnergy x δ k - bandEnergy x' δ' k|
      ≤ |x - x'| * |Real.cos k| + |δ - δ'| * |Real.sin k| := by
  rw [bandEnergy_eq_norm, bandEnergy_eq_norm]
  refine (abs_norm_add_mul_I_sub_le _ _ _ _).trans_eq ?_
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul]

theorem continuous_bandEnergy_momentum (x δ : ℝ) : Continuous (bandEnergy x δ) := by
  unfold bandEnergy
  fun_prop

theorem bandEnergy_add_pi (x δ k : ℝ) : bandEnergy x δ (k + π) = bandEnergy x δ k := by
  simp only [bandEnergy, Real.cos_add_pi, Real.sin_add_pi, neg_sq]

theorem bandEnergy_abs (x δ k : ℝ) : bandEnergy |x| |δ| k = bandEnergy x δ k := by
  simp only [bandEnergy, sq_abs]

/-! ### The energy per site -/

/-- The mean `(1/π) ∫_0^π 2 √(x² cos² k + δ² sin² k) dk` of the electronic levels. -/
noncomputable def bandMean (x δ : ℝ) : ℝ := (∫ k in (0 : ℝ)..π, 2 * bandEnergy x δ k) / π

/-- **The energy per site of a long chain.** -/
noncomputable def longEnergy (κ b x δ : ℝ) : ℝ := κ / 2 * ((x - b) ^ 2 + δ ^ 2) - bandMean x δ

theorem intervalIntegrable_two_mul_bandEnergy (x δ a b : ℝ) :
    IntervalIntegrable (fun k => 2 * bandEnergy x δ k) volume a b :=
  (continuous_const.mul (continuous_bandEnergy_momentum x δ)).intervalIntegrable a b

private theorem sum_zmod_momentum (N : ℕ) [NeZero N] (f : ℝ → ℝ) :
    ∑ k : ZMod N, f (momentum k) = ∑ j ∈ range N, f (j * (2 * π / N)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.sub_add_cancel NeZero.one_le).symm⟩
  rw [← Fin.sum_univ_eq_sum_range fun j => f (j * (2 * π / (n + 1 : ℕ)))]
  refine sum_congr rfl fun k _ => congrArg f ?_
  have h : ((ZMod.val (n := n + 1) k : ℕ) : ℝ) = ((Fin.val (n := n + 1) k : ℕ) : ℝ) :=
    congrArg Nat.cast (rfl : ZMod.val (n := n + 1) k = Fin.val (n := n + 1) k)
  rw [momentum, h]
  ring

/-- **The energy per site of the chain of `N` sites** differs from `e(x, δ)` by at most
`4π (|x| + |δ|)/N`. -/
theorem abs_chainEnergy_div_sub_le (N : ℕ) [NeZero N] (κ b x δ : ℝ) :
    |chainEnergy N κ b x δ / N - longEnergy κ b x δ| ≤ 4 * π * (|x| + |δ|) / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  set h := 2 * π / N with hh
  set f := fun k => 2 * bandEnergy x δ k with hf
  have hlip : ∀ s t, |f s - f t| ≤ 2 * (|x| + |δ|) * |s - t| := fun s t => by
    simp only [hf, ← mul_sub, abs_mul, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_bandEnergy_sub_momentum_le _ _ _ _) two_pos.le
  have herr := abs_riemannSum_sub_integral_le (h := h) (by positivity) (by positivity) hlip N
  have hend : (N : ℝ) * h = 2 * π := by
    rw [hh]
    field_simp
  -- the integral over two periods
  have hint : ∫ k in (0 : ℝ)..2 * π, f k = 2 * π * bandMean x δ := by
    have hper : Function.Periodic f π := fun k => by simp only [hf, bandEnergy_add_pi]
    have h2 : (2 : ℝ) * π = π + π := two_mul π
    rw [h2, ← integral_add_adjacent_intervals (b := π)
      (intervalIntegrable_two_mul_bandEnergy _ _ _ _)
      (intervalIntegrable_two_mul_bandEnergy _ _ _ _)]
    have h3 := hper.intervalIntegral_add_eq π 0
    rw [zero_add] at h3
    rw [h3, bandMean, ← hf]
    field_simp
  rw [hend, hint, ← sum_zmod_momentum N f] at herr
  have e : chainEnergy N κ b x δ / N - longEnergy κ b x δ
      = -(h * ∑ k : ZMod N, f (momentum k) - 2 * π * bandMean x δ) / (2 * π) := by
    rw [chainEnergy, longEnergy, hh]
    field_simp
    ring
  rw [e, abs_div, abs_neg, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
  refine herr.trans_eq ?_
  rw [hh]
  field_simp
  ring

/-! ### The instability -/

theorem bandMean_abs (x δ : ℝ) : bandMean |x| |δ| = bandMean x δ := by
  simp only [bandMean, bandEnergy_abs]

theorem bandMean_mono_distortion (x δ : ℝ) : bandMean x 0 ≤ bandMean x δ := by
  refine div_le_div_of_nonneg_right (integral_mono_on Real.pi_pos.le
    (intervalIntegrable_two_mul_bandEnergy _ _ _ _)
    (intervalIntegrable_two_mul_bandEnergy _ _ _ _) fun k _ =>
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) two_pos.le) Real.pi_pos.le
  have := mul_nonneg (sq_nonneg δ) (sq_nonneg (Real.sin k))
  linarith

/-- The gain of the lower level near `k = π/2`, at the distance `u` from it. -/
private theorem sq_div_le_bandEnergy_sub {X D u : ℝ} (hX : 0 < X) (hD : 0 < D)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    D ^ 2 / 2 * (2 * X * u + D)⁻¹
      ≤ 2 * bandEnergy X D (π / 2 + u) - 2 * bandEnergy X 0 (π / 2 + u) := by
  have hc : Real.cos (π / 2 + u) = -Real.sin u := by
    rw [add_comm, Real.cos_add_pi_div_two]
  have hs : Real.sin (π / 2 + u) = Real.cos u := by
    rw [add_comm, Real.sin_add_pi_div_two]
  have hsin : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, Real.two_le_pi])
  have hsin' : Real.sin u ≤ u := Real.sin_le hu.1
  have hcos : 1 / 2 ≤ Real.cos u := by
    have h := Real.one_sub_sq_div_two_le_cos (x := u)
    have : u ^ 2 ≤ 1 := pow_le_one₀ hu.1 hu.2
    linarith
  set A := bandEnergy X D (π / 2 + u) with hA
  set B := X * Real.sin u with hB
  have hB0 : 0 ≤ B := mul_nonneg hX.le hsin
  have hA2 : A ^ 2 = B ^ 2 + D ^ 2 * Real.cos u ^ 2 := by
    rw [hA, bandEnergy, Real.sq_sqrt (by positivity), hc, hs, hB]
    ring
  have hA0 : 0 ≤ A := bandEnergy_nonneg _ _ _
  have hzero : bandEnergy X 0 (π / 2 + u) = B := by
    rw [bandEnergy, hc, hs, neg_sq, zero_pow two_ne_zero, zero_mul, add_zero, ← mul_pow, ← hB,
      Real.sqrt_sq hB0]
  have hAB : A ≤ B + D := by
    refine (sq_le_sq₀ hA0 (add_nonneg hB0 hD.le)).1 ?_
    rw [hA2, add_sq]
    have h1 := mul_le_of_le_one_right (sq_nonneg D) (Real.cos_sq_le_one u)
    have h2 := mul_nonneg (mul_nonneg two_pos.le hB0) hD.le
    linarith
  have hBA : B ≤ A := by
    refine (sq_le_sq₀ hB0 hA0).1 ?_
    rw [hA2]
    exact le_add_of_nonneg_right (by positivity)
  have hsum : A + B ≤ 2 * X * u + D := by
    have := mul_le_mul_of_nonneg_left hsin' hX.le
    linarith
  have hden : 0 < 2 * X * u + D := by
    have := mul_nonneg (mul_nonneg two_pos.le hX.le) hu.1
    linarith
  rw [hzero, ← mul_sub, ← div_eq_mul_inv, div_le_iff₀ hden]
  have h1 : D ^ 2 / 4 ≤ (A - B) * (A + B) := by
    have e : (A - B) * (A + B) = D ^ 2 * Real.cos u ^ 2 := by linear_combination hA2
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ Real.cos u ^ 2 := pow_le_pow_left₀ (by norm_num) hcos 2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg D)
    linarith
  have h2 := mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hBA)
  linarith
/-- **The gain of a distortion**: at least `(δ²/(4π|x|)) log(|x|/|δ|)`, from the momenta near the
Fermi points `±π/2`. -/
theorem le_bandMean_sub {x δ : ℝ} (hx : x ≠ 0) (hδ : δ ≠ 0) :
    δ ^ 2 / (4 * π * |x|) * Real.log (|x| / |δ|) ≤ bandMean x δ - bandMean x 0 := by
  rw [← bandMean_abs x δ, ← bandMean_abs x 0, abs_zero]
  have hX : 0 < |x| := abs_pos.2 hx
  have hD : 0 < |δ| := abs_pos.2 hδ
  have hδ2 : δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
  rw [hδ2]
  set X := |x|
  set D := |δ|
  have h1π : π / 2 + 1 ≤ π := by
    have := Real.two_le_pi
    linarith
  set g := fun k => 2 * bandEnergy X D k - 2 * bandEnergy X 0 k with hg
  have hg0 : ∀ k, 0 ≤ g k := by
    intro k
    refine sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) two_pos.le)
    have := mul_nonneg (sq_nonneg D) (sq_nonneg (Real.sin k))
    linarith
  have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    (intervalIntegrable_two_mul_bandEnergy _ _ _ _).sub
      (intervalIntegrable_two_mul_bandEnergy _ _ _ _)
  have hlow : ∀ u ∈ Set.Icc (0 : ℝ) 1, D ^ 2 / 2 * (2 * X * u + D)⁻¹ ≤ g (π / 2 + u) := fun u hu =>
    sq_div_le_bandEnergy_sub hX hD hu
  have hlog : ∫ u in (0 : ℝ)..1, D ^ 2 / 2 * (2 * X * u + D)⁻¹
      = D ^ 2 / (4 * X) * Real.log ((2 * X + D) / D) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun t => t⁻¹) (mul_ne_zero two_ne_zero hX.ne') D,
      mul_zero, zero_add, mul_one, integral_inv_of_pos hD (by positivity), smul_eq_mul]
    field_simp
    ring
  have hmono : D ^ 2 / (4 * X) * Real.log (X / D) ≤ ∫ k in (0 : ℝ)..π, g k := by
    have h1 : D ^ 2 / (4 * X) * Real.log (X / D)
        ≤ D ^ 2 / (4 * X) * Real.log ((2 * X + D) / D) := by
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by linarith) hD.le)) (by positivity)
    have h2 : ∫ u in (0 : ℝ)..1, D ^ 2 / 2 * (2 * X * u + D)⁻¹
        ≤ ∫ u in (0 : ℝ)..1, g (π / 2 + u) := by
      refine integral_mono_on zero_le_one ?_ ?_ hlow
      · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
          (ContinuousOn.inv₀ (by fun_prop) fun u hu => ?_))
        rw [Set.uIcc_of_le zero_le_one] at hu
        have := mul_nonneg (mul_nonneg two_pos.le hX.le) hu.1
        exact (by linarith : 0 < 2 * X * u + D).ne'
      · have hc : Continuous fun u => g (π / 2 + u) := by
          have h1 := continuous_bandEnergy_momentum X D
          have h2 := continuous_bandEnergy_momentum X 0
          rw [hg]
          fun_prop
        exact hc.intervalIntegrable _ _
    have h3 : ∫ u in (0 : ℝ)..1, g (π / 2 + u) ≤ ∫ k in (0 : ℝ)..π, g k := by
      rw [intervalIntegral.integral_comp_add_left, add_zero]
      exact integral_mono_interval (by positivity) (by linarith) h1π
        (ae_of_all _ hg0) (hgi _ _)
    exact h1.trans (hlog ▸ h2.trans h3)
  have e : D ^ 2 / (4 * π * X) * Real.log (X / D)
      = D ^ 2 / (4 * X) * Real.log (X / D) / π := by
    ring
  have e' : bandMean X D - bandMean X 0 = (∫ k in (0 : ℝ)..π, g k) / π := by
    rw [bandMean, bandMean, ← sub_div, ← integral_sub
      (intervalIntegrable_two_mul_bandEnergy _ _ _ _)
      (intervalIntegrable_two_mul_bandEnergy _ _ _ _)]
  rw [e, e']
  exact div_le_div_of_nonneg_right hmono Real.pi_pos.le

theorem integral_abs_sin : ∫ k in (0 : ℝ)..π, |Real.sin k| = 2 := by
  have h : Set.EqOn (fun k => |Real.sin k|) Real.sin (Set.uIcc 0 π) := fun k hk => by
    rw [Set.uIcc_of_le Real.pi_pos.le] at hk
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hk.1 hk.2)
  rw [intervalIntegral.integral_congr h, integral_sin, Real.cos_zero, Real.cos_pi]
  ring

/-- Without a mean hopping, `x = 0`, the electrons gain `4|δ|/π`. -/
theorem bandMean_zero_left (δ : ℝ) : bandMean 0 δ = 4 * |δ| / π := by
  have h : ∀ k, 2 * bandEnergy 0 δ k = 2 * |δ| * |Real.sin k| := fun k => by
    rw [bandEnergy, zero_pow two_ne_zero, zero_mul, zero_add, ← mul_pow, Real.sqrt_sq_eq_abs,
      abs_mul, mul_assoc]
  simp only [bandMean, h, intervalIntegral.integral_const_mul, integral_abs_sin]
  ring

variable {κ b : ℝ}

private theorem eventually_longEnergy_lt_of_pos (hκ : 0 < κ) (b x : ℝ) :
    ∀ᶠ δ in 𝓝[≠] 0, longEnergy κ b x δ < longEnergy κ b x 0 := by
  have hdiff : ∀ δ, longEnergy κ b x δ - longEnergy κ b x 0
      = κ / 2 * δ ^ 2 - (bandMean x δ - bandMean x 0) := fun δ => by
    simp only [longEnergy]
    ring
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : (0 : ℝ) < 8 / (π * κ) := by positivity
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) h0)] with δ (hδ : δ ≠ 0) hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_div_iff₀ (by positivity)] at hball
    have hD : 0 < |δ| := abs_pos.2 hδ
    have h := hdiff δ
    rw [bandMean_zero_left, bandMean_zero_left, abs_zero, mul_zero, zero_div, sub_zero,
      ← sq_abs] at h
    refine sub_neg.1 (h ▸ sub_neg.2 ?_)
    rw [lt_div_iff₀ Real.pi_pos]
    nlinarith
  · have hX : 0 < |x| := abs_pos.2 hx
    have h0 : 0 < |x| * Real.exp (-(2 * π * κ * |x|)) := by positivity
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) h0)] with δ (hδ : δ ≠ 0) hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
    have hD : 0 < |δ| := abs_pos.2 hδ
    have hlog : 2 * π * κ * |x| < Real.log (|x| / |δ|) := by
      rw [Real.lt_log_iff_exp_lt (div_pos hX hD), lt_div_iff₀ hD]
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at hball
      rwa [mul_comm]
    have hgain := le_bandMean_sub hx hδ
    have h2 : κ / 2 * δ ^ 2 < δ ^ 2 / (4 * π * |x|) * Real.log (|x| / |δ|) := by
      have hδ2 : 0 < δ ^ 2 := by positivity
      have e : κ / 2 * δ ^ 2 = δ ^ 2 / (4 * π * |x|) * (2 * π * κ * |x|) := by
        field_simp
        ring
      rw [e]
      exact mul_lt_mul_of_pos_left hlog (by positivity)
    exact sub_neg.1 (hdiff δ ▸ sub_neg.2 (h2.trans_le hgain))

/-- **The undistorted chain is unstable for every stiffness `κ`**: a small enough distortion
lowers the energy per site. -/
theorem eventually_longEnergy_lt (κ b x : ℝ) :
    ∀ᶠ δ in 𝓝[≠] 0, longEnergy κ b x δ < longEnergy κ b x 0 := by
  refine (eventually_longEnergy_lt_of_pos (lt_max_of_lt_right one_pos : 0 < max κ 1) b x).mono
    fun δ h => ?_
  have hk := mul_le_mul_of_nonneg_right (le_max_left κ 1) (sq_nonneg δ)
  simp only [longEnergy] at h ⊢
  linarith

/-! ### Minimizers -/

/-- `(x, δ)` minimizes the energy per site. -/
def IsLongMinimizer (κ b x δ : ℝ) : Prop := ∀ x' δ', longEnergy κ b x δ ≤ longEnergy κ b x' δ'

/-- The mean of the levels is Lipschitz in the hoppings. -/
theorem abs_bandMean_sub_le (x δ x' δ' : ℝ) :
    |bandMean x δ - bandMean x' δ'| ≤ 2 * (|x - x'| + |δ - δ'|) := by
  have h : ‖∫ k in (0 : ℝ)..π, (2 * bandEnergy x δ k - 2 * bandEnergy x' δ' k)‖
      ≤ 2 * (|x - x'| + |δ - δ'|) * |π - 0| := by
    refine norm_integral_le_of_norm_le_const fun k _ => ?_
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_bandEnergy_sub_le _ _ _ _ _).trans
      (add_le_add ?_ ?_)) two_pos.le
    · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one k)
    · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one k)
  rw [integral_sub (intervalIntegrable_two_mul_bandEnergy _ _ _ _)
    (intervalIntegrable_two_mul_bandEnergy _ _ _ _), sub_zero, abs_of_pos Real.pi_pos,
    Real.norm_eq_abs] at h
  rwa [bandMean, bandMean, ← sub_div, abs_div, abs_of_pos Real.pi_pos,
    div_le_iff₀ Real.pi_pos]

theorem continuous_bandMean : Continuous fun p : ℝ × ℝ => bandMean p.1 p.2 := by
  have : LipschitzWith 4 fun p : ℝ × ℝ => bandMean p.1 p.2 := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.dist_eq, Prod.dist_eq]
    refine (abs_bandMean_sub_le _ _ _ _).trans ?_
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := le_max_left |p.1 - q.1| |p.2 - q.2|
    have h2 := le_max_right |p.1 - q.1| |p.2 - q.2|
    push_cast
    linarith
  exact this.continuous

theorem bandMean_le (x δ : ℝ) : bandMean x δ ≤ 2 * (|x| + |δ|) := by
  have h := abs_bandMean_sub_le x δ 0 0
  have h0 : bandMean 0 0 = 0 := by rw [bandMean_zero_left, abs_zero, mul_zero, zero_div]
  rw [h0, sub_zero, sub_zero, sub_zero] at h
  exact (le_abs_self _).trans h

theorem bandMean_nonneg (x δ : ℝ) : 0 ≤ bandMean x δ :=
  div_nonneg (integral_nonneg Real.pi_pos.le fun _ _ =>
    mul_nonneg two_pos.le (bandEnergy_nonneg _ _ _)) Real.pi_pos.le

theorem exists_isLongMinimizer (hκ : 0 < κ) : ∃ x δ, IsLongMinimizer κ b x δ := by
  have hc : Continuous fun p : ℝ × ℝ => longEnergy κ b p.1 p.2 := by
    unfold longEnergy
    have := continuous_bandMean
    fun_prop
  have h0 : longEnergy κ b b 0 ≤ 0 := by
    rw [longEnergy, sub_self, zero_pow two_ne_zero, add_zero, mul_zero, zero_sub, neg_nonpos]
    exact bandMean_nonneg _ _
  obtain ⟨p, hp⟩ := hc.exists_forall_le' (b, 0) (by
    filter_upwards [(isCompact_closedBall (0 : ℝ × ℝ) (2 * |b| + 32 / κ)).compl_mem_cocompact]
      with p hp
    by_contra hcon
    rw [not_le] at hcon
    refine hp (mem_closedBall_zero_iff.2 (le_of_elastic_le hκ ?_))
    have h1 := bandMean_le p.1 p.2
    have h2 := hcon.trans_le h0
    rw [longEnergy] at h2
    linarith)
  exact ⟨p.1, p.2, fun x δ => hp (x, δ)⟩

/-- **Every minimizer is distorted.** -/
theorem ne_zero_of_isLongMinimizer {x δ : ℝ} (h : IsLongMinimizer κ b x δ) :
    δ ≠ 0 := by
  rintro rfl
  obtain ⟨d, hd⟩ := (eventually_longEnergy_lt κ b x).exists
  exact (h x d).not_gt hd

/-- Without distortion the energy stays above the minimum by a positive amount. -/
private theorem exists_gap (hκ : 0 < κ) {x δ : ℝ} (h : IsLongMinimizer κ b x δ) :
    ∃ g > 0, ∀ x', longEnergy κ b x δ + g ≤ longEnergy κ b x' 0 := by
  have hc : Continuous fun x => longEnergy κ b x 0 := by
    unfold longEnergy
    have := continuous_bandMean.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
    simp only [Function.comp_def, id_eq] at this
    fun_prop
  have h0 : longEnergy κ b b 0 ≤ 0 := by
    rw [longEnergy, sub_self, zero_pow two_ne_zero, add_zero, mul_zero, zero_sub, neg_nonpos]
    exact bandMean_nonneg _ _
  obtain ⟨x0, hx0⟩ := hc.exists_forall_le' b (by
    filter_upwards [(isCompact_closedBall (0 : ℝ) (2 * |b| + 32 / κ)).compl_mem_cocompact]
      with y hy
    by_contra hcon
    rw [not_le] at hcon
    have h1 := bandMean_le y 0
    have h2 := hcon.trans_le h0
    rw [longEnergy] at h2
    have h3 := le_of_elastic_le hκ (b := b) (x := y) (δ := 0) ((sub_neg.1 h2).le.trans h1)
    rw [abs_zero, max_eq_left (abs_nonneg _)] at h3
    exact hy (mem_closedBall_zero_iff.2 h3))
  have hlt : longEnergy κ b x δ < longEnergy κ b x0 0 := by
    obtain ⟨d, hd⟩ := (eventually_longEnergy_lt κ b x0).exists
    exact (h x0 d).trans_lt hd
  refine ⟨longEnergy κ b x0 0 - longEnergy κ b x δ, sub_pos.2 hlt, fun x' => ?_⟩
  rw [add_sub_cancel]
  exact hx0 x'

/-- **The distortion of long rings does not vanish**: there are `δ₀ > 0` and `N₀` such that for
every even `N ≥ N₀` every minimizer of the energy has `w_i = x + (-1)^i δ` with `|δ| ≥ δ₀`. -/
theorem exists_distortion_le_of_isMinimizer (hκ : 0 < κ) (hb : 0 < b) :
    ∃ δ₀ > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], Even N → N₀ ≤ N → ∀ w : ZMod N → ℝ,
      IsMinimizer κ b w → ∃ x δ, w = alternating x δ ∧ δ₀ ≤ |δ| := by
  obtain ⟨x₁, δ₁, h₁⟩ := exists_isLongMinimizer (b := b) hκ
  obtain ⟨g, hg, hgap⟩ := exists_gap hκ h₁
  set R := 2 * |b| + 32 / κ with hR
  set C := 4 * π * (2 * R + (|x₁| + |δ₁|)) with hC
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / g)
  refine ⟨g / 4, by positivity, N₀, fun N _ hN hle w hw => ?_⟩
  obtain ⟨x, δ, rfl⟩ := eq_alternating_of_isMinimizer hN hκ hb.ne' hw
  refine ⟨x, δ, rfl, ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  -- the minimizer of the ring is bounded, uniformly in `N`
  have hmin : ∀ x' δ', chainEnergy N κ b x δ ≤ chainEnergy N κ b x' δ' := fun x' δ' => by
    have h := hw (alternating x' δ')
    rwa [peierlsEnergy_alternating hN, peierlsEnergy_alternating hN] at h
  have hbound : max |x| |δ| ≤ R := by
    refine le_of_elastic_le hκ ?_
    have h0 : chainEnergy N κ b b 0 ≤ 0 := by
      rw [chainEnergy, sub_self, zero_pow two_ne_zero, add_zero, mul_zero, mul_zero, zero_sub,
        neg_nonpos]
      exact sum_nonneg fun k _ => mul_nonneg two_pos.le (bandEnergy_nonneg _ _ _)
    have h1 : ∑ k : ZMod N, 2 * bandEnergy x δ (momentum k) ≤ N * (2 * (|x| + |δ|)) := by
      refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bandEnergy_le _ _ _)
        two_pos.le).trans_eq ?_
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have h2 := (hmin b 0).trans h0
    rw [chainEnergy] at h2
    exact le_of_mul_le_mul_left (by linarith) hN0
  have hx : |x| ≤ R := (le_max_left _ _).trans hbound
  have hδ : |δ| ≤ R := (le_max_right _ _).trans hbound
  -- compare the energies per site
  have h2 := abs_le.1 (abs_chainEnergy_div_sub_le N κ b x δ)
  have h3 := abs_le.1 (abs_chainEnergy_div_sub_le N κ b x₁ δ₁)
  have h4 : chainEnergy N κ b x δ / N ≤ chainEnergy N κ b x₁ δ₁ / N :=
    div_le_div_of_nonneg_right (hmin _ _) hN0.le
  have h5 : longEnergy κ b x 0 - 2 * |δ| ≤ longEnergy κ b x δ := by
    have h := abs_le.1 (abs_bandMean_sub_le x δ x 0)
    rw [sub_self, abs_zero, zero_add, sub_zero] at h
    have h' := mul_nonneg (half_pos hκ).le (sq_nonneg δ)
    simp only [longEnergy]
    linarith [h.2]
  have h6 : 4 * π * (|x| + |δ|) / N + 4 * π * (|x₁| + |δ₁|) / N ≤ C / N := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hN0.le
    rw [hC, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h7 : C / N < g / 2 := by
    have h : 2 * C / g < N := hN₀.trans_le (Nat.cast_le.2 hle)
    rw [div_lt_iff₀ hg] at h
    rw [div_lt_iff₀ hN0]
    linarith
  linarith [hgap x, h2.1, h3.2]

/-- The band gap of a minimizer with `|δ| ≤ x` is `4 |δ|`. -/
theorem isLeast_bandGap_of_abs_le {x δ : ℝ} (h : |δ| ≤ |x|) :
    IsLeast (Set.range fun k => 2 * (2 * bandEnergy x δ k)) (4 * |δ|) := by
  have := isLeast_bandGap x δ
  rwa [min_eq_right h] at this

end PhysicsMath.CondensedMatter.PeierlsInstability
