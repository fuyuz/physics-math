module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.LegendreGenerating

/-!
# The growth of the Legendre polynomials outside the interval

For `z ≥ 1` the Legendre polynomials are at least one and increase in `z` and in the degree, since
`P_l(z) = ∑_k C(l,k) C(l+k,k) ((z - 1)/2)^k` has no negative term. With `a_k = C(2k,k)/4^k`,

`P_l(cosh θ) = ∑_{k ≤ l} a_k a_{l-k} e^{(l - 2k)θ}`,

and therefore `P_l(cosh θ)` grows like `e^{lθ}` up to any loss in the exponent, uniformly in `l`
and `θ ≥ 0`. Pure mathematics; no physical assumption is used.

The formula follows for `cos φ` from `|A(t e^{iφ})|² = (1 - 2t cos φ + t²)^{-1/2}` with
`A(z) = ∑ a_k z^k`, `A(z)² = 1/(1 - z)`, and for `cosh θ` by analytic continuation.

## Main definitions
- `halfBinom k`: `a_k`

## Main results
- `one_le_eval_legendrePoly`, `monotoneOn_eval_legendrePoly`, `monotone_eval_legendrePoly`
- `hasDerivAt_legendrePoly_one`: `P_l'(1) = l(l+1)/2`
- `inv_two_sqrt_le_halfBinom`: `a_k ≥ 1/(2√k)`
- `eval_legendrePoly_cosh`
- `exists_exp_le_eval_legendrePoly_cosh`

-/

@[expose] public section

open Polynomial Finset Complex
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-! ### Values at `z ≥ 1` -/

/-- `P_l(z) = ∑_k C(l,k) C(l+k,k) ((z - 1)/2)^k`: all coefficients are positive. -/
theorem eval_legendrePoly_eq_sum_sub_one (l : ℕ) (z : ℝ) :
    (legendrePoly l).eval z = ∑ k ∈ range (l + 1),
      (l.choose k : ℝ) * ((l + k).choose k) * ((z - 1) / 2) ^ k := by
  rw [eval_legendrePoly_eq_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show (z - 1) / 2 = -1 * ((1 - z) / 2) by ring, mul_pow]
  ring

theorem one_le_eval_legendrePoly (l : ℕ) {z : ℝ} (hz : 1 ≤ z) : 1 ≤ (legendrePoly l).eval z := by
  have hu : 0 ≤ (z - 1) / 2 := by linarith
  rw [eval_legendrePoly_eq_sum_sub_one]
  refine le_of_eq_of_le ?_ (single_le_sum (fun k _ => by positivity)
    (mem_range.2 (Nat.succ_pos l)))
  simp

theorem monotoneOn_eval_legendrePoly (l : ℕ) :
    MonotoneOn (fun z => (legendrePoly l).eval z) (Set.Ici 1) := by
  intro x hx y _ hxy
  have hu : 0 ≤ (x - 1) / 2 := by
    have : (1 : ℝ) ≤ x := hx
    linarith
  simp only [eval_legendrePoly_eq_sum_sub_one]
  gcongr

theorem monotone_eval_legendrePoly {z : ℝ} (hz : 1 ≤ z) :
    Monotone fun l => (legendrePoly l).eval z := by
  intro l m hlm
  have hu : 0 ≤ (z - 1) / 2 := by linarith
  simp only [eval_legendrePoly_eq_sum_sub_one]
  refine le_trans (sum_le_sum fun k _ => ?_)
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => by positivity)
  gcongr

/-- **The slope at the end of the interval**: `P_l'(1) = l(l+1)/2`. -/
theorem hasDerivAt_legendrePoly_one (l : ℕ) :
    HasDerivAt (fun z => (legendrePoly l).eval z) (l * (l + 1) / 2) 1 := by
  simp only [eval_legendrePoly_eq_sum_sub_one]
  have h : ∀ k ∈ range (l + 1), HasDerivAt
      (fun z : ℝ => (l.choose k : ℝ) * ((l + k).choose k) * ((z - 1) / 2) ^ k)
      (if k = 1 then (l : ℝ) * (l + 1) / 2 else 0) 1 := by
    intro k _
    refine (((((hasDerivAt_id' (1 : ℝ)).sub_const 1).div_const 2).fun_pow k).const_mul
      _).congr_deriv ?_
    rcases k with _ | _ | k
    · simp
    · norm_num
      ring
    · simp
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  rw [sum_ite_eq']
  rcases l with _ | l
  · simp
  · rw [ite_eq_left (mem_range.2 (by omega))]

/-- The difference quotient at `1` increases: `(P_l(x) - 1)/(x - 1) ≤ (P_l(z) - 1)/(z - 1)`. -/
theorem eval_legendrePoly_sub_one_mul_le (l : ℕ) {x z : ℝ} (hx : 1 ≤ x) (hxz : x ≤ z) :
    ((legendrePoly l).eval x - 1) * (z - 1) ≤ ((legendrePoly l).eval z - 1) * (x - 1) := by
  have hu : 0 ≤ (x - 1) / 2 := by linarith
  have hv : 0 ≤ (z - 1) / 2 := by linarith
  simp only [eval_legendrePoly_eq_sum_sub_one, sum_range_succ', Nat.choose_zero_right,
    Nat.cast_one, pow_zero, mul_one, add_sub_cancel_right, sum_mul]
  refine sum_le_sum fun k _ => ?_
  have h : ((x - 1) / 2) ^ (k + 1) * (z - 1) ≤ ((z - 1) / 2) ^ (k + 1) * (x - 1) := by
    have h1 : ((x - 1) / 2) ^ k ≤ ((z - 1) / 2) ^ k := pow_le_pow_left₀ hu (by linarith) k
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg hu (show (0 : ℝ) ≤ z - 1 by linarith))
    rw [pow_succ, pow_succ]
    linear_combination h2
  rw [mul_assoc _ _ (z - 1), mul_assoc _ _ (x - 1)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `P_l(z) - 1 ≥ (l(l+1)/2)(z - 1)`: the curve lies above its tangent at `1`. -/
theorem mul_sub_one_le_eval_legendrePoly (l : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (l : ℝ) * (l + 1) / 2 * (z - 1) ≤ (legendrePoly l).eval z - 1 := by
  have hu : 0 ≤ (z - 1) / 2 := by linarith
  rcases l with _ | l
  · simp [legendrePoly_zero]
  rw [eval_legendrePoly_eq_sum_sub_one, sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, add_sub_cancel_right]
  refine le_of_eq_of_le ?_ (single_le_sum (fun k _ => by positivity)
    (mem_range.2 (Nat.succ_pos l)))
  simp only [zero_add, Nat.choose_one_right, pow_one]
  push_cast
  ring

/-! ### The coefficients of `(1 - z)^{-1/2}` -/

/-- `a_k = C(2k,k)/4^k`, the coefficient of `z^k` in `(1 - z)^{-1/2}`. -/
noncomputable def halfBinom (k : ℕ) : ℝ := k.centralBinom / 4 ^ k

theorem halfBinom_pos (k : ℕ) : 0 < halfBinom k :=
  div_pos (Nat.cast_pos.2 k.centralBinom_pos) (by positivity)

@[simp]
theorem halfBinom_zero : halfBinom 0 = 1 := by simp [halfBinom]

private theorem halfBinom_succ (k : ℕ) :
    halfBinom (k + 1) * (2 * k + 2) = halfBinom k * (2 * k + 1) := by
  have h : ((k + 1).centralBinom : ℝ) * (k + 1) = 2 * (2 * k + 1) * k.centralBinom := by
    have := congrArg (Nat.cast (R := ℝ)) (Nat.succ_mul_centralBinom_succ k)
    push_cast at this
    linear_combination this
  simp only [halfBinom, pow_succ]
  field_simp
  linear_combination 2 * h

theorem antitone_halfBinom : Antitone halfBinom := by
  refine antitone_nat_of_succ_le fun k => ?_
  have h := halfBinom_succ k
  have := halfBinom_pos (k + 1)
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 * k + 1)
  nlinarith

theorem halfBinom_le_one (k : ℕ) : halfBinom k ≤ 1 :=
  (antitone_halfBinom (Nat.zero_le k)).trans_eq halfBinom_zero

/-- `a_k ≥ 1/(2√k)`. -/
theorem inv_two_sqrt_le_halfBinom {k : ℕ} (hk : 1 ≤ k) : 1 / (2 * √k) ≤ halfBinom k := by
  have key : ∀ k : ℕ, 1 ≤ k → 1 ≤ 4 * k * halfBinom k ^ 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have : halfBinom 1 = 1 / 2 := by
        have h := halfBinom_succ 0
        norm_num at h
        linarith
      norm_num [this]
    | succ n hn ih =>
      refine ih.trans ?_
      have h := halfBinom_succ n
      have e : halfBinom (n + 1) = halfBinom n * (2 * n + 1) / (2 * n + 2) :=
        (eq_div_iff (by positivity)).2 h
      rw [e, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
      have h2 : (n : ℝ) * (2 * n + 2) ^ 2 ≤ (n + 1) * (2 * n + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (halfBinom n))]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < √k := Real.sqrt_pos.2 hk'
  rw [div_le_iff₀ (by positivity)]
  refine (sq_le_sq₀ zero_le_one (by have := halfBinom_pos k; positivity)).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hk'.le, one_pow]
  linear_combination key k hk

/-- `∑_{i + j = n} a_i a_j = 1`, since `∑ a_k z^k` is the square root of `1/(1 - z)`. -/
theorem sum_halfBinom_mul (n : ℕ) :
    ∑ k ∈ range (n + 1), halfBinom k * halfBinom (n - k) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    set S : ℝ := ∑ k ∈ range (n + 2), halfBinom k * halfBinom (n + 1 - k) with hS
    -- `(n+1) S = 2 ∑ k a_k a_{n+1-k}`
    have h1 : ((n + 1 : ℕ) : ℝ) * S
        = 2 * ∑ k ∈ range (n + 2), (k : ℝ) * (halfBinom k * halfBinom (n + 1 - k)) := by
      have r := sum_range_reflect
        (fun k => (k : ℝ) * (halfBinom k * halfBinom (n + 1 - k))) (n + 2)
      rw [two_mul]
      conv_rhs => arg 2; rw [← r]
      rw [hS, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n + 1 := by
        have := mem_range.1 hk
        omega
      rw [show n + 2 - 1 - k = n + 1 - k by omega, Nat.sub_sub_self hk', Nat.cast_sub hk']
      ring
    have h2 : 2 * ∑ k ∈ range (n + 2), (k : ℝ) * (halfBinom k * halfBinom (n + 1 - k))
        = ∑ j ∈ range (n + 1), (2 * j + 1) * (halfBinom j * halfBinom (n - j)) := by
      rw [sum_range_succ' _ (n + 1), Nat.cast_zero, zero_mul, add_zero, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show n + 1 - (j + 1) = n - j by omega]
      push_cast
      linear_combination halfBinom (n - j) * halfBinom_succ j
    have h3 : ∑ j ∈ range (n + 1), (2 * j + 1) * (halfBinom j * halfBinom (n - j))
        = ((n + 1 : ℕ) : ℝ) * 1 := by
      have r := sum_range_reflect
        (fun j => (2 * (j : ℝ) + 1) * (halfBinom j * halfBinom (n - j))) (n + 1)
      have e : ∑ j ∈ range (n + 1), (2 * j + 1) * (halfBinom j * halfBinom (n - j))
          + ∑ j ∈ range (n + 1), (2 * j + 1) * (halfBinom j * halfBinom (n - j))
          = 2 * (n + 1) * ∑ j ∈ range (n + 1), halfBinom j * halfBinom (n - j) := by
        conv_lhs => arg 2; rw [← r]
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
        rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hj', Nat.cast_sub hj']
        ring
      rw [ih] at e
      push_cast
      linarith
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)) (h1.trans (h2.trans h3))

/-! ### Laurent's form -/

private theorem summable_norm_halfBinom {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n => ‖(halfBinom n : ℂ) * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (halfBinom_pos n).le]
  exact mul_le_of_le_one_left (by positivity) (halfBinom_le_one n)

private theorem tsum_halfBinom_sq {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n, (halfBinom n : ℂ) * z ^ n) ^ 2 = (1 - z)⁻¹ := by
  rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_norm_halfBinom hz)
    (summable_norm_halfBinom hz), ← tsum_geometric_of_norm_lt_one hz]
  refine tsum_congr fun n => ?_
  have e : ∀ k ∈ range (n + 1), (halfBinom k : ℂ) * z ^ k * ((halfBinom (n - k) : ℂ) * z ^ (n - k))
      = ((halfBinom k * halfBinom (n - k) : ℝ) : ℂ) * z ^ n := fun k hk => by
    conv_rhs => rw [← Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk)), pow_add]
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk))]
    push_cast
    ring
  rw [sum_congr rfl e, ← sum_mul, ← ofReal_sum, sum_halfBinom_mul, ofReal_one, one_mul]

private theorem eval_legendrePoly_cos (l : ℕ) (φ : ℝ) :
    (((legendrePoly l).eval (Real.cos φ) : ℝ) : ℂ) = ∑ k ∈ range (l + 1),
      (halfBinom k : ℂ) * (halfBinom (l - k)) * cexp ((2 * k - l) * φ * I) := by
  set w := cexp (φ * I) with hw
  have hw1 : ‖w‖ = 1 := norm_exp_ofReal_mul_I φ
  set c : ℕ → ℂ := fun l => ∑ k ∈ range (l + 1),
    (halfBinom k : ℂ) * w ^ k * ((halfBinom (l - k) : ℂ) * conj w ^ (l - k)) with hc
  have hsum : c l = ∑ k ∈ range (l + 1),
      (halfBinom k : ℂ) * (halfBinom (l - k)) * cexp ((2 * k - l) * φ * I) := by
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ l := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have e : cexp ((2 * k - l) * φ * I) = w ^ k * conj w ^ (l - k) := by
      rw [hw, ← exp_conj, ← exp_natCast_mul, ← exp_natCast_mul, ← Complex.exp_add,
        map_mul, conj_ofReal,
        conj_I, Nat.cast_sub hk']
      congr 1
      ring
    rw [e]
    ring
  rw [← hsum]
  -- the generating function, for `|t| < 1`
  have key : ∀ t : ℝ, |t| < 1 → HasSum (fun n => c n * (t : ℂ) ^ n)
      (((√(1 - 2 * Real.cos φ * t + t ^ 2))⁻¹ : ℝ) : ℂ) := by
    intro t ht
    have h1 : ‖(t : ℂ) * w‖ < 1 := by rwa [norm_mul, hw1, mul_one, norm_real, Real.norm_eq_abs]
    have h2 : ‖(t : ℂ) * conj w‖ < 1 := by
      rwa [norm_mul, RCLike.norm_conj, hw1, mul_one, norm_real, Real.norm_eq_abs]
    set A := ∑' n, (halfBinom n : ℂ) * ((t : ℂ) * w) ^ n with hA
    have hAc : ∑' n, (halfBinom n : ℂ) * ((t : ℂ) * conj w) ^ n = conj A := by
      rw [hA, conj_tsum]
      simp
    have h := hasSum_sum_range_mul_of_summable_norm (summable_norm_halfBinom h1)
      (summable_norm_halfBinom h2)
    rw [hAc, ← hA, mul_conj] at h
    have hN : normSq A = (√(1 - 2 * Real.cos φ * t + t ^ 2))⁻¹ := by
      have e1 : normSq (1 - (t : ℂ) * w) = 1 - 2 * Real.cos φ * t + t ^ 2 := by
        rw [normSq_apply]
        simp only [sub_re, sub_im, one_re, one_im, re_ofReal_mul, im_ofReal_mul, hw,
          exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
        linear_combination t ^ 2 * Real.sin_sq_add_cos_sq φ
      have e2 := congrArg normSq (tsum_halfBinom_sq h1)
      rw [← hA, map_pow, map_inv₀, e1] at e2
      rw [← Real.sqrt_inv, ← e2, Real.sqrt_sq (normSq_nonneg A)]
    rw [hN] at h
    refine h.congr_fun fun n => ?_
    rw [hc, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    conv_lhs => rw [← Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk)), pow_add]
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_pow, mul_pow]
    ring
  have part : ∀ f : ℂ →L[ℝ] ℝ, ∀ t : ℝ, |t| < 1 → HasSum (fun n => f (c n) * t ^ n)
      (f (((√(1 - 2 * Real.cos φ * t + t ^ 2))⁻¹ : ℝ) : ℂ)) := by
    intro f t ht
    refine ((key t ht).mapL f).congr_fun fun n => ?_
    rw [mul_comm (c n), ← ofReal_pow, ← real_smul, map_smul, smul_eq_mul, mul_comm]
  have hre : (fun n => (c n).re - (legendrePoly n).eval (Real.cos φ)) = 0 := by
    refine eq_zero_of_hasSum_mul_pow_zero one_pos fun t ht => ?_
    have h := (part reCLM t ht).sub (hasSum_legendrePoly_mul_pow (Real.abs_cos_le_one φ) ht)
    simpa only [reCLM_apply, ofReal_re, sub_self, sub_mul] using h
  have him : (fun n => (c n).im) = 0 := by
    refine eq_zero_of_hasSum_mul_pow_zero one_pos fun t ht => ?_
    simpa only [imCLM_apply, ofReal_im] using part imCLM t ht
  refine Complex.ext ?_ (by simpa using (congrFun him l).symm)
  rw [ofReal_re]
  exact (sub_eq_zero.1 (congrFun hre l)).symm

/-- **Laurent's form**: `P_l(cosh θ) = ∑_{k ≤ l} a_k a_{l-k} e^{(l - 2k)θ}`. -/
theorem eval_legendrePoly_cosh (l : ℕ) (θ : ℝ) :
    (legendrePoly l).eval (Real.cosh θ)
      = ∑ k ∈ range (l + 1), halfBinom k * halfBinom (l - k) * Real.exp ((l - 2 * k) * θ) := by
  set F : ℂ → ℂ := fun z => ((legendrePoly l).map (algebraMap ℝ ℂ)).eval (Complex.cos z) with hF
  set G : ℂ → ℂ := fun z => ∑ k ∈ range (l + 1),
    (halfBinom k : ℂ) * (halfBinom (l - k)) * cexp ((2 * k - l) * z * I) with hG
  have hmap : ∀ x : ℝ, ((legendrePoly l).map (algebraMap ℝ ℂ)).eval (x : ℂ)
      = (((legendrePoly l).eval x : ℝ) : ℂ) := fun x => by
    rw [eval_map, ← coe_algebraMap, eval₂_at_apply]
  have hFa : AnalyticOnNhd ℂ F Set.univ := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) isOpen_univ
    exact ((Polynomial.differentiable _).comp Complex.differentiable_cos z).differentiableWithinAt
  have hGa : AnalyticOnNhd ℂ G Set.univ := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) isOpen_univ
    exact (by fun_prop : Differentiable ℂ G) z |>.differentiableWithinAt
  have hreal : ∀ x : ℝ, F x = G x := fun x => by
    simp only [hF, hG, ← ofReal_cos, hmap, eval_legendrePoly_cos]
  have h : F = G := by
    refine funext fun z => hFa.eqOn_of_preconnected_of_frequently_eq hGa isPreconnected_univ
      (z₀ := 0) (Set.mem_univ _) ?_ (Set.mem_univ z)
    have ht : Filter.Tendsto ((↑) : ℝ → ℂ) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact ofReal_ne_zero.2 hx
    exact ht.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall hreal))
  have h' := congrFun h (θ * I)
  simp only [hF, hG, cos_mul_I, ← ofReal_cosh, hmap] at h'
  apply ofReal_injective
  rw [h', ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  congr 2
  linear_combination (2 * (k : ℂ) - l) * (θ : ℂ) * I_sq

/-- **Exponential growth**: for every `ε ∈ (0, 1)` there is `c > 0` with
`P_l(cosh θ) ≥ c e^{(1-ε)lθ}` for all `l` and `θ ≥ 0`. -/
theorem exists_exp_le_eval_legendrePoly_cosh {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (l : ℕ) (θ : ℝ), 0 ≤ θ →
      c * Real.exp ((1 - ε) * l * θ) ≤ (legendrePoly l).eval (Real.cosh θ) := by
  have hc1 : √(ε / 2) / 4 ≤ 1 := by
    have : √(ε / 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    linarith
  refine ⟨√(ε / 2) / 4, by have := Real.sqrt_pos.2 (half_pos hε); positivity, fun l θ hθ => ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simpa [legendrePoly_zero] using hc1
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  set m := ⌊ε * l / 2⌋₊ with hm
  have hmle : (m : ℝ) ≤ ε * l / 2 := Nat.floor_le (by positivity)
  have hmlt : ε * l / 2 < m + 1 := Nat.lt_floor_add_one _
  have hml : m ≤ l := by
    have : (m : ℝ) ≤ l := by nlinarith
    exact_mod_cast this
  -- `∑_{k ≤ m} a_k ≥ √(m+1)/2`
  have hsum : √(m + 1) / 2 ≤ ∑ k ∈ range (m + 1), halfBinom k := by
    refine le_trans ?_ (card_nsmul_le_sum (range (m + 1)) halfBinom (halfBinom m) fun k hk =>
      antitone_halfBinom (Nat.lt_succ_iff.1 (mem_range.1 hk)))
    rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]
      norm_num
    have h0' : (0 : ℝ) < m := by exact_mod_cast h0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_two_sqrt_le_halfBinom h0) (by positivity))
    have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 h0'
    have h1 : √(m : ℝ) ≤ √(m + 1) := Real.sqrt_le_sqrt (by linarith)
    rw [mul_one_div, div_le_div_iff₀ two_pos (by positivity)]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ m + 1 by positivity),
      mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (m + 1))]
  have hbound : √(ε / 2) / 4 ≤ halfBinom l * ∑ k ∈ range (m + 1), halfBinom k := by
    refine le_trans ?_ (mul_le_mul (inv_two_sqrt_le_halfBinom hl) hsum (by positivity)
      (halfBinom_pos l).le)
    have hs : 0 < √(l : ℝ) := Real.sqrt_pos.2 hl'
    have h1 : √(ε / 2) * √l ≤ √(m + 1) := by
      rw [← Real.sqrt_mul (half_pos hε).le]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
    linear_combination 4 * h1
  rw [eval_legendrePoly_cosh]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hml))
    fun k _ _ => by have := halfBinom_pos k; have := halfBinom_pos (l - k); positivity)
  refine le_trans (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le) ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun k hk => ?_
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [mul_comm (halfBinom l)]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (antitone_halfBinom (Nat.sub_le l k))
    (halfBinom_pos k).le) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (mul_nonneg (halfBinom_pos _).le (halfBinom_pos _).le)
  exact mul_le_mul_of_nonneg_right (by nlinarith) hθ

end PhysicsMath.Mathematics
