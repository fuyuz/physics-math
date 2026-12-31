module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import PhysicsMath.Mathematics.FermiIntegrals

/-!
# Exponential decay, analytic Fourier transforms and midpoint log-concavity

A function on the line with `g(x+y) g(x−y) ≤ g(x)²` that tends to zero and is not zero decays
exponentially. The Fourier transform of a function that decays exponentially is the restriction of
a function that is analytic in a strip, so it cannot vanish on an interval. A Schwartz function
with a nonnegative Fourier transform is largest at the origin. Pure analysis; no physical
assumption is used.

## Main results
- `exists_exp_bound_of_mul_le_sq`: **midpoint log-concave functions decay exponentially**
- `dense_fourier_ne_zero`: **the Fourier transform of an exponentially decaying Schwartz function
  is not zero on a dense set**
- `norm_le_norm_zero_of_fourier_nonneg`
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform Filter Real
open scoped SchwartzMap Topology

namespace PhysicsMath.Mathematics

/-- A Schwartz function whose Fourier transform is nonnegative is largest at the origin. -/
theorem norm_le_norm_zero_of_fourier_nonneg (g : 𝓢(ℝ, ℂ)) {r : ℝ → ℝ} (hr : ∀ ξ, 0 ≤ r ξ)
    (h : ∀ ξ, (𝓕 g : 𝓢(ℝ, ℂ)) ξ = r ξ) (y : ℝ) : ‖g y‖ ≤ ‖g 0‖ := by
  have inv : ∀ y : ℝ, g y = ∫ ξ, Real.fourierChar (inner ℝ ξ y) • (r ξ : ℂ) := by
    intro y
    have e : (𝓕⁻ (𝓕 g) : 𝓢(ℝ, ℂ)) y = g y := by rw [FourierTransform.fourierInv_fourier_eq]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at e
    simp only [h] at e
    exact e.symm
  have h0 : g 0 = ((∫ ξ, r ξ : ℝ) : ℂ) := by
    rw [inv 0, ← integral_complex_ofReal]
    simp
  have hle : ‖g y‖ ≤ ∫ ξ, r ξ := by
    rw [inv y]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1
    funext ξ
    rw [Circle.norm_smul, Complex.norm_real, Real.norm_of_nonneg (hr ξ)]
  rw [h0, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hr)]
  exact hle

private theorem le_half_pow {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x y, g (x + y) * g (x - y) ≤ g x ^ 2) {a R : ℝ} (ha : 0 < g a)
    (hhalf : ∀ s, R ≤ |s| → g (a + s) ≤ g a * (1 / 2)) (k : ℕ) :
    ∀ s, R * 2 ^ k ≤ |s| → g (a + s) ≤ g a * (1 / 2) ^ 2 ^ k := by
  induction k with
  | zero => simpa using hhalf
  | succ k ih =>
    intro s hs
    have h1 := h (a + s / 2) (s / 2)
    rw [add_assoc, add_halves, add_sub_cancel_right] at h1
    have h2 : g (a + s / 2) ≤ g a * (1 / 2) ^ 2 ^ k := by
      refine ih _ ?_
      rw [abs_div, abs_two, le_div_iff₀ two_pos, mul_assoc, ← pow_succ]
      exact hs
    refine le_of_mul_le_mul_right (h1.trans ((pow_le_pow_left₀ (hg _) h2 2).trans_eq ?_)) ha
    rw [pow_succ 2 k, pow_mul]
    ring

private theorem half_pow_le_exp {k : ℕ} {R t : ℝ} (hR : 0 < R) (h : t < R * 2 ^ (k + 1)) :
    ((1 : ℝ) / 2) ^ 2 ^ k ≤ Real.exp (-(Real.log 2 / (2 * R)) * t) := by
  have e : ((1 : ℝ) / 2) ^ 2 ^ k = Real.exp (-Real.log 2 * 2 ^ k) := by
    rw [show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by rw [Nat.cast_pow, Nat.cast_ofNat], mul_comm,
      Real.exp_natCast_mul,
      Real.exp_neg, Real.exp_log two_pos, one_div]
  have hk : t / (2 * R) ≤ 2 ^ k := by
    rw [div_le_iff₀ (mul_pos two_pos hR)]
    rw [pow_succ] at h
    linarith
  rw [e, Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left hk (Real.log_nonneg one_le_two)
  have e2 : Real.log 2 * (t / (2 * R)) = Real.log 2 / (2 * R) * t := by ring
  linarith

/-- **Midpoint log-concave functions decay exponentially**: if `g ≥ 0` tends to zero at infinity,
is bounded, is not zero and satisfies `g(x+y) g(x−y) ≤ g(x)²`, then `g(x) ≤ C e^{−c|x|}`. -/
theorem exists_exp_bound_of_mul_le_sq {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) {M : ℝ}
    (hM : ∀ x, g x ≤ M) (hlim : Tendsto g (cocompact ℝ) (𝓝 0))
    (h : ∀ x y, g (x + y) * g (x - y) ≤ g x ^ 2) {a : ℝ} (ha : g a ≠ 0) :
    ∃ C c : ℝ, 0 < c ∧ ∀ x, g x ≤ C * Real.exp (-c * |x|) := by
  have ha' : 0 < g a := (hg a).lt_of_ne' ha
  obtain ⟨R, hR, hhalf⟩ : ∃ R : ℝ, 0 < R ∧ ∀ s, R ≤ |s| → g (a + s) ≤ g a * (1 / 2) := by
    have h1 : Tendsto (fun s => g (a + s)) (cocompact ℝ) (𝓝 0) :=
      hlim.comp (Homeomorph.addLeft a).isClosedEmbedding.tendsto_cocompact
    have h2 := h1.eventually (eventually_le_nhds (show 0 < g a * (1 / 2) by positivity))
    rw [← Metric.cobounded_eq_cocompact] at h2
    obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℝ)).eventually_iff.mp h2
    exact ⟨max R 1, lt_max_of_lt_right one_pos, fun s hs => hR ((le_max_left _ _).trans hs)⟩
  set c : ℝ := Real.log 2 / (2 * R) with hc
  have hc0 : 0 < c := div_pos (Real.log_pos one_lt_two) (mul_pos two_pos hR)
  have hM0 : 0 ≤ M := (hg a).trans (hM a)
  have key : ∀ s, g (a + s) ≤ M * Real.exp (c * R) * Real.exp (-c * |s|) := by
    intro s
    rcases lt_or_ge |s| R with hs | hs
    · rw [mul_assoc, ← Real.exp_add]
      refine (hM _).trans (le_mul_of_one_le_right hM0 (Real.one_le_exp ?_))
      nlinarith [mul_le_mul_of_nonneg_left hs.le hc0.le]
    · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := |s| / R)
        ((one_le_div hR).mpr hs) one_lt_two
      rw [le_div_iff₀ hR, mul_comm] at hk1
      rw [div_lt_iff₀ hR, mul_comm] at hk2
      refine (le_half_pow hg h ha' hhalf k s hk1).trans ?_
      refine mul_le_mul ((hM a).trans (le_mul_of_one_le_right hM0 (Real.one_le_exp ?_)))
        (half_pow_le_exp hR hk2) (by positivity) (by positivity)
      positivity
  refine ⟨M * Real.exp (c * R) * Real.exp (c * |a|), c, hc0, fun x => ?_⟩
  have := key (x - a)
  rw [add_sub_cancel] at this
  refine this.trans ?_
  rw [mul_assoc _ (Real.exp (c * |a|)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub x a) hc0.le]

/-- `e^{-b|x|}` is integrable for `b > 0`. -/
theorem integrable_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Integrable fun x : ℝ => Real.exp (-b * |x|) := by
  refine (integrable_exp_neg_abs_half.comp_mul_left' (mul_pos two_pos hb).ne').congr
    (ae_of_all _ fun x => ?_)
  dsimp only
  rw [abs_mul, abs_of_pos (mul_pos two_pos hb)]
  congr 1
  ring

/-- `∫ e^{zx} f(x) dx` is analytic in the strip `|Re z| < c` if `‖f x‖ ≤ C e^{−c|x|}`. -/
theorem differentiableOn_integral_cexp_mul {f : ℝ → ℂ} {C c : ℝ} (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ C * Real.exp (-c * |x|)) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ x : ℝ, Complex.exp (z * x) * f x)
      (Complex.re ⁻¹' Set.Ioo (-c) c) := by
  intro z₀ hz₀
  set δ : ℝ := (c - |z₀.re|) / 2 with hδ
  have hδ0 : 0 < δ := half_pos (sub_pos.mpr (abs_lt.mpr hz₀))
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0)
    simpa using this
  have hexp : ∀ z ∈ Metric.ball z₀ δ, ∀ x : ℝ,
      ‖Complex.exp (z * x) * f x‖ ≤ C * Real.exp (-δ * |x|) := by
    intro z hz x
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
    refine (mul_le_mul_of_nonneg_left (hb x) (Real.exp_nonneg _)).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    have h1 : |z.re| ≤ |z₀.re| + δ := by
      have h2 := (Complex.abs_re_le_norm (z - z₀)).trans (mem_ball_iff_norm.mp hz).le
      rw [Complex.sub_re] at h2
      linarith [abs_sub_abs_le_abs_sub z.re z₀.re]
    have h3 : z.re * x ≤ (|z₀.re| + δ) * |x| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right h1 (abs_nonneg x)))
    have e : c = |z₀.re| + 2 * δ := by
      rw [hδ]
      ring
    rw [e]
    linear_combination h3
  have hbound : Integrable fun x : ℝ => C * (2 / δ) * Real.exp (-(δ / 2) * |x|) :=
    (integrable_exp_neg_mul_abs (half_pos hδ0)).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := fun z x => Complex.exp (z * x) * f x)
    (F' := fun z x => (x : ℂ) * (Complex.exp (z * x) * f x))
    (bound := fun x => C * (2 / δ) * Real.exp (-(δ / 2) * |x|))
    (Metric.ball_mem_nhds z₀ hδ0) (.of_forall fun z => by fun_prop) ?_ (by fun_prop) ?_ hbound
    ?_).2.differentiableAt.differentiableWithinAt
  · exact ((integrable_exp_neg_mul_abs hδ0).const_mul C).mono' (by fun_prop)
      (ae_of_all _ (hexp z₀ (Metric.mem_ball_self hδ0)))
  · refine ae_of_all _ fun x z hz => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |x| ≤ 2 / δ * Real.exp (δ / 2 * |x|) := by
      have h2 := Real.add_one_le_exp (δ / 2 * |x|)
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
      linarith
    refine (mul_le_mul h1 (hexp z hz x) (norm_nonneg _) (by positivity)).trans_eq ?_
    have e : Real.exp (δ / 2 * |x|) * Real.exp (-δ * |x|) = Real.exp (-(δ / 2) * |x|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← e]
    ring
  · refine ae_of_all _ fun x z _ => ?_
    have h := (((hasDerivAt_id z).mul_const (x : ℂ)).cexp).mul_const (f x)
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring

/-- **The Fourier transform of an exponentially decaying Schwartz function cannot vanish on an
interval**: if `f ≠ 0`, the set where `𝓕f ≠ 0` is dense. -/
theorem dense_fourier_ne_zero {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ x, ‖f x‖ ≤ C * Real.exp (-c * |x|)) :
    Dense {ξ : ℝ | (𝓕 f : 𝓢(ℝ, ℂ)) ξ ≠ 0} := by
  refine dense_iff_inter_open.mpr fun U hU ⟨ξ₀, hξ₀⟩ => ?_
  by_contra hne
  have h0 : ∀ ξ ∈ U, (𝓕 f : 𝓢(ℝ, ℂ)) ξ = 0 := fun ξ hξ => by
    by_contra h
    exact hne ⟨ξ, hξ, h⟩
  set F : ℂ → ℂ := fun z => ∫ x : ℝ, Complex.exp (z * x) * f x with hF
  set e : ℝ → ℂ := fun ξ => ((-2 * π * ξ : ℝ) : ℂ) * Complex.I with he
  have hFe : ∀ ξ, (𝓕 f : 𝓢(ℝ, ℂ)) ξ = F (e ξ) := by
    intro ξ
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, hF]
    congr 1
    funext x
    rw [smul_eq_mul, he]
    congr 2
    push_cast
    ring
  have hopen : IsOpen (Complex.re ⁻¹' Set.Ioo (-c) c) := isOpen_Ioo.preimage Complex.continuous_re
  have hre : ∀ ξ, e ξ ∈ Complex.re ⁻¹' Set.Ioo (-c) c := fun ξ => by
    simp [he, hc]
  have han : AnalyticOnNhd ℂ F (Complex.re ⁻¹' Set.Ioo (-c) c) :=
    (differentiableOn_integral_cexp_mul f.continuous hb).analyticOnNhd hopen
  have htend : Tendsto e (𝓝[≠] ξ₀) (𝓝[≠] (e ξ₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by fun_prop : Continuous e).continuousAt.mono_left nhdsWithin_le_nhds) ?_
    refine eventually_nhdsWithin_of_forall fun ξ hξ h => hξ ?_
    have h' := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero) h'
  have hfreq : ∃ᶠ z in 𝓝[≠] (e ξ₀), F z = 0 := by
    refine htend.frequently (Eventually.frequently ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hξ₀)] with ξ hξ
    rw [← hFe]
    exact h0 ξ hξ
  have hz := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    ((convex_Ioo (-c) c).linear_preimage Complex.reLm).isPreconnected (hre ξ₀) hfreq
  refine hf ?_
  have h𝓕 : (𝓕 f : 𝓢(ℝ, ℂ)) = 0 := by
    ext ξ
    rw [hFe]
    exact hz (hre ξ)
  have := congrArg (fun g : 𝓢(ℝ, ℂ) => (𝓕⁻ g : 𝓢(ℝ, ℂ))) h𝓕
  simpa [FourierTransform.fourierInv_fourier_eq] using this

end PhysicsMath.Mathematics
