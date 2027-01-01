module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SharpCurrentForm

/-!
# Current and frequency in terms of the mean rates

Let `a̅` and `b̅` be the geometric means of the rates of the jumps forward and backward in a ring of
`N` states. Because the geometric mean is superadditive, the stationary current satisfies
`N |J| ≤ |a̅ - b̅|`, and the frequency of a mode that turns `W` times satisfies
`λ_I ≤ |a̅ - b̅| sin (2π|W|/N)`. For uniform rates there is equality in both.

With `a̅ - b̅ = (a̅ + b̅) tanh (A / 2N)` the first inequality becomes
`N J coth (A / 2N) ≤ a̅ + b̅`. For three states the decay rate of an oscillating mode is half of the
sum of all rates, and so the sharp price of a clock of `SharpCurrentForm.lean` holds there without a
condition on the mode.

The bound for the frequency is due to Xu and Meng.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main results
- `SingleCycle.mul_abs_current_le`: **`N |J| ≤ |a̅ - b̅|`**
- `SingleCycle.mul_current_div_tanh_le`: `N J / tanh (A / 2N) ≤ a̅ + b̅`
- `SingleCycle.abs_im_le`: **`λ_I ≤ |a̅ - b̅| sin (2π|W|/N)`**
- `SingleCycle.neg_re_eq_of_three`: for three states `λ_R = ½ ∑ (a i + b i)`
- `SingleCycle.sharp_current_form_three`: **for three states
  `λ_R ≥ 6 sin² (π/3) · J coth (A / 6)` for every oscillating mode**

## References
- R. Xu, C. Meng, *Kinetic heterogeneity tightens thermodynamic bounds on spectra of Markov cycles*,
  arXiv:2608.22934 (2026)
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

section general

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ} {θ : ℝ}

/-- **The mean rates bound the current**: `N |J| ≤ |a̅ - b̅|`. -/
theorem mul_abs_current_le :
    N * |S.current| ≤ |cyclicGeomMean S.a - cyclicGeomMean S.b| := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set p := cyclicGeomMean S.stationary with hp
  have hp1 : p * N ≤ 1 := by
    have h1 := cyclicGeomMean_le_mean S.stationary_pos
    rwa [S.isDistribution_stationary.sum_eq_one, le_div_iff₀ hN] at h1
  have hF := cyclicGeomMean_mul S.stationary_pos S.a_pos
  have hG := cyclicGeomMean_mul (fun i => S.stationary_pos (i + 1)) S.b_pos
  rw [cyclicGeomMean_succ S.stationary] at hG
  have h2 : |S.current| ≤ p * |cyclicGeomMean S.a - cyclicGeomMean S.b| := by
    rcases lt_trichotomy S.current 0 with h | h | h
    · have h3 := cyclicGeomMean_add_const_le (f := fun i => S.stationary (i + 1) * S.b i)
        (fun i => mul_pos (S.stationary_pos i) (S.a_pos i)) (neg_pos.2 h)
        fun i => by linarith [S.stationary_mul_sub i]
      rw [hF, hG] at h3
      rw [abs_of_neg h, abs_sub_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (cyclicGeomMean_pos _).le)
      linarith
    · rw [h, abs_zero]
      exact mul_nonneg (cyclicGeomMean_pos _).le (abs_nonneg _)
    · have h3 := cyclicGeomMean_add_const_le (f := fun i => S.stationary i * S.a i)
        (fun i => mul_pos (S.stationary_pos (i + 1)) (S.b_pos i)) h
        fun i => by linarith [S.stationary_mul_sub i]
      rw [hF, hG] at h3
      rw [abs_of_pos h]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (cyclicGeomMean_pos _).le)
      linarith
  calc N * |S.current| ≤ N * (p * |cyclicGeomMean S.a - cyclicGeomMean S.b|) :=
        mul_le_mul_of_nonneg_left h2 hN.le
    _ = p * N * |cyclicGeomMean S.a - cyclicGeomMean S.b| := by ring
    _ ≤ 1 * |cyclicGeomMean S.a - cyclicGeomMean S.b| :=
        mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
    _ = _ := one_mul _

/-- **The mean rates bound `J coth (A / 2N)`**: `N J / tanh (A / 2N) ≤ a̅ + b̅`. -/
theorem mul_current_div_tanh_le :
    N * (S.current / tanh (S.affinity / (2 * N))) ≤ cyclicGeomMean S.a + cyclicGeomMean S.b := by
  have hs := add_pos (cyclicGeomMean_pos S.a) (cyclicGeomMean_pos S.b)
  have h1 := S.mul_abs_current_le
  rw [sub_cyclicGeomMean S.a_pos S.b_pos, ← affinity, abs_mul, abs_of_pos hs] at h1
  refine (le_abs_self _).trans ?_
  rw [abs_mul, Nat.abs_cast, abs_div, ← mul_div_assoc]
  exact div_le_of_le_mul₀ (abs_nonneg _) hs.le h1

/-- The mean of the sines of `N` angles between `0` and `π`. -/
private theorem cyclicGeomMean_sin_le {φ : ZMod N → ℝ} (h0 : ∀ i, 0 < φ i) (h1 : ∀ i, φ i < π) :
    cyclicGeomMean (fun i => sin (φ i)) ≤ sin ((∑ i, φ i) / N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine (cyclicGeomMean_le_mean fun i => sin_pos_of_pos_of_lt_pi (h0 i) (h1 i)).trans ?_
  have h2 := strictConcaveOn_sin_Icc.concaveOn.le_map_sum (t := univ) (w := fun _ => (N : ℝ)⁻¹)
    (p := φ) (fun _ _ => by positivity) (by simp [ZMod.card, hN]) fun i _ => ⟨(h0 i).le, (h1 i).le⟩
  simp only [smul_eq_mul, ← mul_sum] at h2
  rwa [inv_mul_eq_div, inv_mul_eq_div] at h2

/-- The imaginary part of the equation of a mode, divided by `v (i + 1)`. -/
private theorem im_ratio_eq (h : IsRelaxationMode S.rates lam v) (hv : ∀ i, v i ≠ 0) (i : ZMod N) :
    S.b (i + 1) * (v (i + 1 + 1) / v (i + 1)).im
      - S.a i * ((v (i + 1) / v i).im / Complex.normSq (v (i + 1) / v i)) = lam.im := by
  have h1 : (S.b (i + 1) : ℂ) * (v (i + 1 + 1) / v (i + 1)) + S.a i * (v (i + 1) / v i)⁻¹
      = lam + ((S.a (i + 1) + S.b i : ℝ) : ℂ) := by
    have h2 := S.mode_eq h i
    have h3 := hv i
    have h4 := hv (i + 1)
    push_cast
    field_simp
    linear_combination h2
  have h2 := congrArg Complex.im h1
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, Complex.inv_im]
    at h2
  linear_combination h2

/-- **The mean rates bound the frequency**: `λ_I ≤ |a̅ - b̅| sin 2θ` with `θ = π|W|/N`, for every
oscillating mode. -/
theorem abs_im_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hθ : θ = π * |windingNumber v| / N) :
    |lam.im| ≤ |cyclicGeomMean S.a - cyclicGeomMean S.b| * sin (2 * θ) := by
  have key : ∀ {lam : ℂ} {v : ZMod N → ℂ}, IsRelaxationMode S.rates lam v → 0 < lam.im →
      lam.im ≤ |cyclicGeomMean S.a - cyclicGeomMean S.b| * sin (2 * π * |windingNumber v| / N) := by
    intro lam v h him
    obtain ⟨hv, hturn⟩ := S.mode_turns h him
    have hJ := S.current_ne_zero h him.ne'
    have heq := S.im_ratio_eq h hv
    set r : ZMod N → ℂ := fun i => v (i + 1) / v i with hr
    have hr1 : ∀ i, (r i).im ≠ 0 := fun i h0 => (hturn i).ne (mul_eq_zero_of_right _ h0)
    have hr0 : ∀ i, r i ≠ 0 := fun i => div_ne_zero (hv _) (hv _)
    have hn0 : ∀ i, 0 < ‖r i‖ := fun i => norm_pos_iff.2 (hr0 i)
    have hn1 : ∀ i, 0 < Complex.normSq (r i) := fun i => Complex.normSq_pos.2 (hr0 i)
    have hprod : cyclicGeomMean (fun i => ‖r i‖) = 1 := by
      have h1 : ∀ i, 0 < ‖v i‖ := fun i => norm_pos_iff.2 (hv i)
      simp only [hr, norm_div]
      rw [cyclicGeomMean_div (fun i => h1 (i + 1)) h1, cyclicGeomMean_succ fun i => ‖v i‖,
        div_self (cyclicGeomMean_pos _).ne']
    have hnorm : cyclicGeomMean (fun i => Complex.normSq (r i)) = 1 := by
      rw [funext fun i => (Complex.normSq_eq_norm_sq (r i)).trans (pow_two _),
        cyclicGeomMean_mul hn0 hn0, hprod, one_mul]
    -- the mean of the imaginary parts
    set y : ZMod N → ℝ := fun i => |(r i).im| with hy
    have hy0 : ∀ i, 0 < y i := fun i => abs_pos.2 (hr1 i)
    set g := cyclicGeomMean y with hg
    have hB : cyclicGeomMean (fun i => S.b (i + 1) * y (i + 1)) = cyclicGeomMean S.b * g := by
      rw [cyclicGeomMean_succ fun i => S.b i * y i, cyclicGeomMean_mul S.b_pos hy0]
    have hA : cyclicGeomMean (fun i => S.a i * (y i / Complex.normSq (r i)))
        = cyclicGeomMean S.a * g := by
      rw [cyclicGeomMean_mul S.a_pos fun i => div_pos (hy0 i) (hn1 i),
        cyclicGeomMean_div hy0 hn1, hnorm, div_one]
    have hb0 := fun i => mul_pos (S.b_pos (i + 1)) (hy0 (i + 1))
    have ha0 := fun i => mul_pos (S.a_pos i) (div_pos (hy0 i) (hn1 i))
    have hmain : lam.im ≤ |cyclicGeomMean S.a - cyclicGeomMean S.b| * g
        ∧ ∑ i, |Complex.arg (r i)| = |∑ i, Complex.arg (r i)| := by
      rcases lt_or_gt_of_ne hJ with hJ | hJ
      · have h1 : ∀ i, 0 < (r i).im := fun i => (neg_iff_pos_of_mul_neg (hturn i)).1 hJ
        have h3 : ∀ i, 0 ≤ Complex.arg (r i) := fun i => Complex.arg_nonneg_iff.2 (h1 i).le
        refine ⟨?_, ?_⟩
        · have h2 := cyclicGeomMean_add_const_le ha0 him (f := fun i => S.b (i + 1) * y (i + 1))
            fun i => by
              simp only [hy, abs_of_pos (h1 _)]
              linear_combination heq i
          rw [hA, hB] at h2
          rw [abs_sub_comm]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _)
            (cyclicGeomMean_pos _).le)
          linarith
        · rw [abs_of_nonneg (sum_nonneg fun i _ => h3 i)]
          exact sum_congr rfl fun i _ => abs_of_nonneg (h3 i)
      · have h1 : ∀ i, (r i).im < 0 := fun i => (pos_iff_neg_of_mul_neg (hturn i)).1 hJ
        have h3 : ∀ i, Complex.arg (r i) ≤ 0 := fun i => (Complex.arg_neg_iff.2 (h1 i)).le
        refine ⟨?_, ?_⟩
        · have h2 := cyclicGeomMean_add_const_le hb0 him
            (f := fun i => S.a i * (y i / Complex.normSq (r i))) fun i => by
              simp only [hy, abs_of_neg (h1 _)]
              linear_combination heq i
          rw [hA, hB] at h2
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _)
            (cyclicGeomMean_pos _).le)
          linarith
        · rw [abs_of_nonpos (sum_nonpos fun i _ => h3 i), ← sum_neg_distrib]
          exact sum_congr rfl fun i _ => abs_of_nonpos (h3 i)
    have hg1 : g ≤ sin (2 * π * |windingNumber v| / N) := by
      have h1 : ∀ i, 0 < |Complex.arg (r i)| ∧ |Complex.arg (r i)| < π := fun i =>
        ⟨abs_pos.2 fun h0 => hr1 i (Complex.arg_eq_zero_iff.1 h0).2,
          abs_lt.2 ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne fun h0 =>
            hr1 i (Complex.arg_eq_pi_iff.1 h0).2⟩⟩
      have h2 := cyclicGeomMean_sin_le (fun i => (h1 i).1) fun i => (h1 i).2
      have h3 : ∑ i, |Complex.arg (r i)| = 2 * π * |windingNumber v| := by
        rw [hmain.2, windingNumber, abs_div, abs_of_pos two_pi_pos,
          mul_div_cancel₀ _ two_pi_pos.ne']
      rw [h3] at h2
      refine le_of_eq_of_le ?_ h2
      rw [hg, hy, funext fun i => show |(r i).im| = ‖r i‖ * sin |Complex.arg (r i)| by
        rw [← abs_sin_eq_sin_abs_of_abs_le_pi (h1 i).2.le, ← Complex.norm_mul_sin_arg, abs_mul,
          abs_of_pos (hn0 i)], cyclicGeomMean_mul hn0 fun i =>
        sin_pos_of_pos_of_lt_pi (h1 i).1 (h1 i).2, hprod, one_mul]
    exact hmain.1.trans (mul_le_mul_of_nonneg_left hg1 (abs_nonneg _))
  have e1 : 2 * θ = 2 * π * |windingNumber v| / N := by
    rw [hθ]
    ring
  rw [e1]
  rcases lt_or_gt_of_ne him with h1 | h1
  · have h2 := key h.conj (by rw [Complex.conj_im]; exact neg_pos.2 h1)
    rwa [Complex.conj_im, S.windingNumber_conj h h1, abs_neg, ← abs_of_neg h1] at h2
  · rw [abs_of_pos h1]
    exact key h h1

end general

section three

variable (S : SingleCycle 3) {lam : ℂ} {v : ZMod 3 → ℂ}

/-- **For three states the decay rate is half of the sum of all rates**, for every oscillating
mode. -/
theorem neg_re_eq_of_three (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    -lam.re = (∑ i, S.a i + ∑ i, S.b i) / 2 := by
  have hsum := h.sum_eq_zero fun h0 => him (by rw [h0, Complex.zero_im])
  have e0 := S.mode_eq h 0
  have e2 := S.mode_eq h 2
  have h3 : ∀ f : ZMod 3 → ℂ, ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three
  have h3' : ∀ f : ZMod 3 → ℝ, ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three
  rw [show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide] at e0
  rw [show (2 : ZMod 3) + 1 = 0 by decide, show (0 : ZMod 3) + 1 = 1 by decide] at e2
  rw [h3] at hsum
  rw [h3', h3']
  have hne : ∀ x : ℝ, lam + x ≠ 0 := fun x h0 => him (by
    have := congrArg Complex.im h0
    simpa using this)
  have h1 : v 0 * (S.a 0 - S.b 1) = v 1 * (lam + (S.b 0 + S.a 1 + S.b 1 : ℝ)) := by
    push_cast
    linear_combination e0 - S.b 1 * hsum
  have h2 : v 1 * (S.b 0 - S.a 2) = v 0 * (lam + (S.a 2 + S.b 2 + S.a 0 : ℝ)) := by
    push_cast
    linear_combination e2 - S.a 2 * hsum
  have hv0 : v 0 ≠ 0 := fun h0 => by
    have h4 : v 1 = 0 := by
      rw [h0, zero_mul] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right (hne _)
    have h5 : v 2 = 0 := by rw [h0, h4] at hsum; simpa using hsum
    refine h.ne_zero (funext fun i => ?_)
    fin_cases i
    exacts [h0, h4, h5]
  have hv1 : v 1 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h2
    exact hv0 ((mul_eq_zero.1 h2.symm).resolve_right (hne _))
  have h4 : (lam + (S.b 0 + S.a 1 + S.b 1 : ℝ)) * (lam + (S.a 2 + S.b 2 + S.a 0 : ℝ))
      = (((S.a 0 - S.b 1) * (S.b 0 - S.a 2) : ℝ) : ℂ) := by
    refine mul_left_cancel₀ (mul_ne_zero hv0 hv1) ?_
    push_cast at h1 h2 ⊢
    linear_combination -(v 0 * (lam + (S.a 2 + S.b 2 + S.a 0))) * h1
      - v 0 * (S.a 0 - S.b 1) * h2
  have h5 := congrArg Complex.im h4
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    add_zero] at h5
  have h6 : lam.im * (2 * lam.re + (S.a 0 + S.a 1 + S.a 2 + (S.b 0 + S.b 1 + S.b 2))) = 0 := by
    linear_combination h5
  linarith [(mul_eq_zero.1 h6).resolve_left him]

/-- **The sharp price of a clock with three states**: `λ_R ≥ 6 sin² (π/3) · J coth (A / 6)` for
every oscillating mode, without a condition on `λ_R / λ_I`. -/
theorem sharp_current_form_three (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    2 * 3 * sin (π / 3) ^ 2 * (S.current / tanh (S.affinity / (2 * 3))) ≤ -lam.re := by
  have h1 := S.mul_current_div_tanh_le
  have h2 := cyclicGeomMean_le_mean S.a_pos
  have h3 := cyclicGeomMean_le_mean S.b_pos
  have h4 : sin (π / 3) ^ 2 = 3 / 4 := by
    rw [sin_pi_div_three, div_pow, sq_sqrt (by norm_num)]
    norm_num
  rw [S.neg_re_eq_of_three h him, h4]
  push_cast at h1 h2 h3
  linarith

end three

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
