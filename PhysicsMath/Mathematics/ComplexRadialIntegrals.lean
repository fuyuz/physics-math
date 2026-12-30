module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.ComplexDenominators

/-!
# Integrals over `ℝ³` of complex powers of `|x|² + Δ`

For complex `Δ` off the nonpositive real axis, `∫ (|x|² + Δ)^(-5/2) = 4π/(3Δ)`; the integrals of
the powers `u - ε i` with real `u` are bounded uniformly; moments of radial functions; and, from
these, the integral of `(t² - |x|² - Δ + i ε)⁻³` over `ℝ × ℝ³`. Pure mathematics; no physical
assumption is used.

## Main results
- `integral_Ioi_sq_mul_cpow`: `∫₀^∞ r² (r² + Δ)^(-5/2) dr = 1/(3Δ)`
- `integral_cpow_neg_five_halves`: `∫_ℝ³ (|x|² + Δ)^(-5/2) = 4π/(3Δ)`
- `integral_norm_sq_mul_sub_cpow`: `∫ |x|² [(|x|² + Δ)^(-5/2)] = ∫ (|x|² + Δ)^(-3/2)` for the
  differences of two values of `Δ`
- `integral_quadratic_mul_radial`: a quadratic polynomial times a radial function
- `integral_integral_inv_sq_sub_norm_sq_pow_three`:
  `∫ d³x ∫ dt (t² - |x|² - Δ + i ε)⁻³ = -i π²/(2 (Δ - i ε))`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Filter Complex Metric Set
open scoped Real Topology

/-! ### The radial integral -/

/-- `r³ (r² + Δ)^(-3/2) → 1`. -/
private theorem tendsto_pow_three_mul_sq_add_cpow {Δ : ℂ} (h0 : ∀ r : ℝ, (r : ℂ) ^ 2 + Δ ≠ 0) :
    Tendsto (fun r : ℝ => (r : ℂ) ^ 3 * ((r : ℂ) ^ 2 + Δ) ^ (-(3 / 2) : ℂ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => (1 + Δ * ((r : ℂ) ^ 2)⁻¹) ^ (-(3 / 2) : ℂ)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun r : ℝ => ((r : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop (α := ℝ) two_ne_zero))
      simpa [Function.comp_def, ofReal_inv, ofReal_pow] using this
    have h3 : Tendsto (fun r : ℝ => 1 + Δ * ((r : ℂ) ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using (h2.const_mul Δ).const_add 1
    have h4 := h3.cpow (tendsto_const_nhds (x := (-(3 / 2) : ℂ))) one_mem_slitPlane
    rwa [one_cpow] at h4
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have h2 : (0 : ℝ) < r ^ 2 := pow_pos hr 2
  have h3 : 1 + Δ * ((r : ℂ) ^ 2)⁻¹ ≠ 0 := by
    intro h
    refine h0 r ?_
    have : (r : ℂ) ^ 2 + Δ = (r : ℂ) ^ 2 * (1 + Δ * ((r : ℂ) ^ 2)⁻¹) := by
      field_simp
    rw [this, h, mul_zero]
  have e : ((r : ℂ) ^ 2 + Δ) ^ (-(3 / 2) : ℂ)
      = ((r : ℂ) ^ 3)⁻¹ * (1 + Δ * ((r : ℂ) ^ 2)⁻¹) ^ (-(3 / 2) : ℂ) := by
    have h4 : (r : ℂ) ^ 2 + Δ = ((r ^ 2 : ℝ) : ℂ) * (1 + Δ * ((r : ℂ) ^ 2)⁻¹) := by
      push_cast
      field_simp
    have h5 : ((r ^ 2 : ℝ) : ℂ) ^ (-(3 / 2) : ℂ) = ((r : ℂ) ^ 3)⁻¹ := by
      have h6 : (-(3 / 2) : ℂ) = ((-(3 / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [h6, ← ofReal_cpow h2.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
        ← ofReal_pow, ← ofReal_inv, ← Real.rpow_natCast r 3, ← Real.rpow_neg hr.le]
      norm_num
    rw [h4, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 h2.ne') h3),
      log_ofReal_mul h2 h3, add_mul, exp_add, ← cpow_def_of_ne_zero h3, ofReal_log h2.le,
      ← cpow_def_of_ne_zero (ofReal_ne_zero.2 h2.ne'), h5]
  simp only [e]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hr0), one_mul]

private theorem integrableOn_sq_mul_sq_add_cpow {Δ : ℂ} (hΔ : Δ ∈ slitPlane)
    (hmem : ∀ r : ℝ, (r : ℂ) ^ 2 + Δ ∈ slitPlane) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ 2 * ((r : ℂ) ^ 2 + Δ) ^ (-(5 / 2) : ℂ)) (Ioi 0) := by
  obtain ⟨c, hc, h⟩ := exists_mul_one_add_sq_le_norm_sq_add hΔ
  refine (integrable_inv_one_add_sq.const_mul (c ^ (-(5 / 2) : ℝ))).integrableOn.mono' ?_
    (ae_of_all _ fun r => ?_)
  · refine (Continuous.mul (by fun_prop) ?_).aestronglyMeasurable
    exact Continuous.cpow (by fun_prop) continuous_const hmem
  have h1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have h2 : (-(5 / 2) : ℂ) = ((-(5 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs, h2, norm_cpow_real]
  have h3 : ‖(r : ℂ) ^ 2 + Δ‖ ^ (-(5 / 2) : ℝ) ≤ (c * (1 + r ^ 2)) ^ (-(5 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hc h1) (h r) (by norm_num)
  have h4 : r ^ 2 * (1 + r ^ 2) ^ (-(5 / 2) : ℝ) ≤ (1 + r ^ 2)⁻¹ := by
    have h5 : (1 + r ^ 2) ^ (-(5 / 2) : ℝ) ≤ (1 + r ^ 2) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
    rw [Real.rpow_neg h1.le 2, Real.rpow_two] at h5
    refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg r)).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos h1 2), sq (1 + r ^ 2), inv_mul_cancel_left₀ h1.ne']
    linarith
  calc r ^ 2 * ‖(r : ℂ) ^ 2 + Δ‖ ^ (-(5 / 2) : ℝ)
      ≤ r ^ 2 * (c * (1 + r ^ 2)) ^ (-(5 / 2) : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg r)
    _ = c ^ (-(5 / 2) : ℝ) * (r ^ 2 * (1 + r ^ 2) ^ (-(5 / 2) : ℝ)) := by
        rw [Real.mul_rpow hc.le h1.le]
        ring
    _ ≤ c ^ (-(5 / 2) : ℝ) * (1 + r ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hc.le _)

/-- **`∫₀^∞ r² (r² + Δ)^(-5/2) dr = 1/(3Δ)`** for `Δ` off the nonpositive real axis. -/
theorem integral_Ioi_sq_mul_cpow {Δ : ℂ} (hΔ : Δ ∈ slitPlane) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * ((r : ℂ) ^ 2 + Δ) ^ (-(5 / 2) : ℂ) = (3 * Δ)⁻¹ := by
  have hΔ0 : Δ ≠ 0 := slitPlane_ne_zero hΔ
  have hmem : ∀ r : ℝ, (r : ℂ) ^ 2 + Δ ∈ slitPlane := by
    intro r
    rcases hΔ with h | h
    · refine Or.inl ?_
      rw [add_re, ← ofReal_pow, ofReal_re]
      exact add_pos_of_nonneg_of_pos (sq_nonneg r) h
    · refine Or.inr ?_
      rwa [add_im, ← ofReal_pow, ofReal_im, zero_add]
  have h0 : ∀ r : ℝ, (r : ℂ) ^ 2 + Δ ≠ 0 := fun r => slitPlane_ne_zero (hmem r)
  set F : ℝ → ℂ := fun r => (r : ℂ) ^ 3 * ((r : ℂ) ^ 2 + Δ) ^ (-(3 / 2) : ℂ) / (3 * Δ)
    with hF
  have hderiv : ∀ r : ℝ, HasDerivAt F
      ((r : ℂ) ^ 2 * ((r : ℂ) ^ 2 + Δ) ^ (-(5 / 2) : ℂ)) r := by
    intro r
    have h1 := (hasDerivAt_pow 2 (r : ℂ)).add_const Δ
    have h2 := HasDerivAt.cpow_const (f := fun z : ℂ => z ^ 2 + Δ) (x := (r : ℂ))
      (c := (-(3 / 2) : ℂ)) h1 (hmem r)
    refine ((((hasDerivAt_pow 3 (r : ℂ)).mul h2).div_const (3 * Δ)).comp_ofReal).congr_deriv ?_
    have e : ((r : ℂ) ^ 2 + Δ) ^ (-(3 / 2) : ℂ)
        = ((r : ℂ) ^ 2 + Δ) ^ (-(5 / 2) : ℂ) * ((r : ℂ) ^ 2 + Δ) := by
      nth_rewrite 3 [← cpow_one ((r : ℂ) ^ 2 + Δ)]
      rw [← cpow_add _ _ (h0 r)]
      norm_num
    have e' : (-(3 / 2) - 1 : ℂ) = -(5 / 2) := by norm_num
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [e', e]
    field_simp
    ring
  have hF0 : F 0 = 0 := by simp [hF]
  have hlim : Tendsto F atTop (𝓝 (3 * Δ)⁻¹) := by
    have h := (tendsto_pow_three_mul_sq_add_cpow h0).div_const (3 * Δ)
    rwa [one_div] at h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hderiv r)
    (integrableOn_sq_mul_sq_add_cpow hΔ hmem) hlim, hF0, sub_zero]

/-- The integral of a radial function over `ℝ³`. -/
theorem integral_norm_eq_four_pi_mul (f : ℝ → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖ = 4 * π * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * f r := by
  have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
  rw [integral_fun_norm_addHaar, finrank_euclideanSpace_fin, hvol,
    show (3 - 1 : ℕ) = 2 from rfl]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, real_smul, ofReal_pow, ofReal_mul, ofReal_div,
    ofReal_ofNat]
  ring

/-- **`∫_ℝ³ (|x|² + Δ)^(-5/2) = 4π/(3Δ)`** for `Δ` off the nonpositive real axis. -/
theorem integral_cpow_neg_five_halves {Δ : ℂ} (hΔ : Δ ∈ slitPlane) :
    ∫ x : EuclideanSpace ℝ (Fin 3), ((‖x‖ : ℂ) ^ 2 + Δ) ^ (-(5 / 2) : ℂ)
      = 4 * π / (3 * Δ) := by
  rw [integral_norm_eq_four_pi_mul fun r => ((r : ℂ) ^ 2 + Δ) ^ (-(5 / 2) : ℂ),
    integral_Ioi_sq_mul_cpow hΔ, div_eq_mul_inv]

/-! ### Powers of `u - ε i` -/

theorem ofReal_sub_mul_I_mem_slitPlane (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (u : ℂ) - ε * I ∈ slitPlane :=
  Or.inr (by simpa using hε.ne')

/-- `‖(u - ε i)^c‖ ≤ (κ (1 + u))^c` for `c ≤ 0`, with `κ = min ε 1 / 2`. -/
theorem norm_cpow_sub_mul_I_le {u ε c : ℝ} (hu : 0 ≤ u) (hε : 0 < ε) (hc : c ≤ 0) :
    ‖((u : ℂ) - ε * I) ^ (c : ℂ)‖ ≤ (min ε 1 / 2 * (1 + u)) ^ c := by
  rw [norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos (lt_min hε one_pos)) (by linarith))
    (min_mul_one_add_le_norm_sub_mul_I hu hε) hc

/-- The difference of two such powers decays by one more power. -/
theorem norm_cpow_sub_cpow_le {T u v ε c : ℝ} (hT : 0 ≤ T) (hu : T ≤ u) (hv : T ≤ v)
    (hε : 0 < ε) (hc : c ≤ 0) :
    ‖((u : ℂ) - ε * I) ^ (c : ℂ) - ((v : ℂ) - ε * I) ^ (c : ℂ)‖
      ≤ |c| * (min ε 1 / 2 * (1 + T)) ^ (c - 1) * |u - v| := by
  have hderiv : ∀ r ∈ Ici T, HasDerivWithinAt (fun r : ℝ => ((r : ℂ) - ε * I) ^ (c : ℂ))
      ((c : ℂ) * ((r : ℂ) - ε * I) ^ ((c : ℂ) - 1) * 1) (Ici T) r := by
    intro r _
    have h2 := HasDerivAt.cpow_const (f := fun z : ℂ => z - ε * I) (x := (r : ℂ))
      (c := (c : ℂ)) ((hasDerivAt_id (r : ℂ)).sub_const _) (ofReal_sub_mul_I_mem_slitPlane r hε)
    exact h2.comp_ofReal.hasDerivWithinAt
  have hbound : ∀ r ∈ Ici T, ‖(c : ℂ) * ((r : ℂ) - ε * I) ^ ((c : ℂ) - 1) * 1‖
      ≤ |c| * (min ε 1 / 2 * (1 + T)) ^ (c - 1) := by
    intro r hr
    have hκ : 0 < min ε 1 / 2 := half_pos (lt_min hε one_pos)
    rw [mul_one, norm_mul, norm_real, Real.norm_eq_abs, ← ofReal_one, ← ofReal_sub]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    refine (norm_cpow_sub_mul_I_le (hT.trans hr) hε (by linarith)).trans ?_
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hκ (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith [mem_Ici.1 hr]) hκ.le) (by linarith)
  have := (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (mem_Ici.2 hv) (mem_Ici.2 hu)
  rwa [Real.norm_eq_abs] at this

/-! ### Integrability -/

/-- A continuous function on `ℝ³` that decays like `(1 + |x|²)^(-r/2)` with `r > 3` is
integrable. -/
theorem integrable_of_norm_le_one_add_sq_rpow {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : Continuous f) {C r : ℝ} (hr : 3 < r)
    (h : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (-r / 2)) : Integrable f := by
  refine ((integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 3)) (μ := volume)
    (r := r) (by rwa [finrank_euclideanSpace_fin, Nat.cast_ofNat])).const_mul C).mono'
    hf.aestronglyMeasurable (ae_of_all _ h)

/-- The radial factor `(|x|² + a - ε i)^c`. -/
theorem continuous_cpow_norm_sq_add {a ε : ℝ} (hε : 0 < ε) (c : ℂ) :
    Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
      (((‖x‖ ^ 2 + a : ℝ) : ℂ) - ε * I) ^ c :=
  Continuous.cpow (by fun_prop) continuous_const fun _ => ofReal_sub_mul_I_mem_slitPlane _ hε

private theorem pow_le_one_add_sq_rpow {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    r ^ k ≤ (1 + r ^ 2) ^ ((k : ℝ) / 2) := by
  have h3 : r ≤ (1 + r ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  refine (pow_le_pow_left₀ hr h3 k).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_eq_div]

/-- `|x|^k (|x|² + a - ε i)^(-n/2)` is integrable for `a ≥ 0` if `n - k > 3`. -/
theorem integrable_norm_pow_mul_cpow {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) {n : ℝ} {k : ℕ}
    (h : 3 < n - k) :
    Integrable fun x : EuclideanSpace ℝ (Fin 3) =>
      (‖x‖ : ℂ) ^ k * (((‖x‖ ^ 2 + a : ℝ) : ℂ) - ε * I) ^ ((-n / 2 : ℝ) : ℂ) := by
  have hκ : 0 < min ε 1 / 2 := half_pos (lt_min hε one_pos)
  have hn : -n / 2 ≤ 0 := by
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  refine integrable_of_norm_le_one_add_sq_rpow
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (‖x‖ : ℂ) ^ k).mul
      (continuous_cpow_norm_sq_add hε _)) (C := (min ε 1 / 2) ^ (-n / 2)) h fun x => ?_
  have h1 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have h2 := pow_le_one_add_sq_rpow (norm_nonneg x) k
  have h4 : ‖(((‖x‖ ^ 2 + a : ℝ) : ℂ) - ε * I) ^ ((-n / 2 : ℝ) : ℂ)‖
      ≤ (min ε 1 / 2) ^ (-n / 2) * (1 + ‖x‖ ^ 2) ^ (-n / 2) := by
    refine (norm_cpow_sub_mul_I_le (by positivity) hε hn).trans ?_
    rw [← Real.mul_rpow hκ.le h1.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hκ h1)
      (mul_le_mul_of_nonneg_left (by linarith) hκ.le) hn
  rw [norm_mul, norm_pow, norm_real, norm_norm]
  calc ‖x‖ ^ k * _ ≤ (1 + ‖x‖ ^ 2) ^ ((k : ℝ) / 2)
        * ((min ε 1 / 2) ^ (-n / 2) * (1 + ‖x‖ ^ 2) ^ (-n / 2)) :=
        mul_le_mul h2 h4 (norm_nonneg _) (Real.rpow_nonneg h1.le _)
    _ = (min ε 1 / 2) ^ (-n / 2) * (1 + ‖x‖ ^ 2) ^ (-(n - k) / 2) := by
        rw [mul_left_comm, ← Real.rpow_add h1]
        congr 2
        ring

/-- The difference of the factors for two values of `a` is integrable with two more powers of
`|x|`. -/
theorem integrable_norm_pow_mul_cpow_sub {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε)
    {n : ℝ} {k : ℕ} (h : 1 < n - k) :
    Integrable fun x : EuclideanSpace ℝ (Fin 3) =>
      (‖x‖ : ℂ) ^ k * ((((‖x‖ ^ 2 + a : ℝ) : ℂ) - ε * I) ^ ((-n / 2 : ℝ) : ℂ)
        - (((‖x‖ ^ 2 + b : ℝ) : ℂ) - ε * I) ^ ((-n / 2 : ℝ) : ℂ)) := by
  have hκ : 0 < min ε 1 / 2 := half_pos (lt_min hε one_pos)
  have hn' : -n / 2 ≤ 0 := by
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  refine integrable_of_norm_le_one_add_sq_rpow
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (‖x‖ : ℂ) ^ k).mul
      ((continuous_cpow_norm_sq_add hε _).sub (continuous_cpow_norm_sq_add hε _)))
    (C := |-n / 2| * (min ε 1 / 2) ^ (-n / 2 - 1) * |a - b|) (r := n + 2 - k)
    (by linarith) fun x => ?_
  have h1 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have h2 := pow_le_one_add_sq_rpow (norm_nonneg x) k
  have h4 := norm_cpow_sub_cpow_le (T := ‖x‖ ^ 2) (u := ‖x‖ ^ 2 + a) (v := ‖x‖ ^ 2 + b)
    (sq_nonneg _) (le_add_of_nonneg_right ha) (le_add_of_nonneg_right hb) hε hn'
  rw [add_sub_add_left_eq_sub, Real.mul_rpow hκ.le h1.le] at h4
  rw [norm_mul, norm_pow, norm_real, norm_norm]
  calc ‖x‖ ^ k * _ ≤ (1 + ‖x‖ ^ 2) ^ ((k : ℝ) / 2) * (|-n / 2|
          * ((min ε 1 / 2) ^ (-n / 2 - 1) * (1 + ‖x‖ ^ 2) ^ (-n / 2 - 1)) * |a - b|) :=
        mul_le_mul h2 h4 (norm_nonneg _) (Real.rpow_nonneg h1.le _)
    _ = |-n / 2| * (min ε 1 / 2) ^ (-n / 2 - 1) * |a - b| * (1 + ‖x‖ ^ 2) ^ (-(n + 2 - k) / 2) := by
        have e : (1 + ‖x‖ ^ 2) ^ (-(n + 2 - k) / 2)
            = (1 + ‖x‖ ^ 2) ^ ((k : ℝ) / 2) * (1 + ‖x‖ ^ 2) ^ (-n / 2 - 1) := by
          rw [← Real.rpow_add h1]
          congr 1
          ring
        rw [e]
        ring

/-- `(|x|² + c - ε i)^(-5/2)` is integrable for `c ≥ 0`. -/
theorem integrable_cpow_neg_five_halves_sub_mul_I {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    Integrable fun x : EuclideanSpace ℝ (Fin 3) =>
      (((‖x‖ ^ 2 + c : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ) := by
  have h5 : ((-5 / 2 : ℝ) : ℂ) = -(5 / 2) := by push_cast; ring
  have h := integrable_norm_pow_mul_cpow hc hε (n := 5) (k := 0) (by norm_num)
  simpa only [pow_zero, one_mul, h5] using h

/-- **`∫_ℝ³ (|x|² + c - ε i)^(-5/2) = (4π/3) (c - ε i)⁻¹`** -/
theorem integral_cpow_neg_five_halves_sub_mul_I (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (((‖x‖ ^ 2 + c : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ)
      = 4 * π / 3 * ((c : ℂ) - ε * I)⁻¹ := by
  have hs := ofReal_sub_mul_I_mem_slitPlane c hε
  have e : ∀ x : EuclideanSpace ℝ (Fin 3),
      ((‖x‖ ^ 2 + c : ℝ) : ℂ) - ε * I = (‖x‖ : ℂ) ^ 2 + ((c : ℂ) - ε * I) := by
    intro x
    push_cast
    ring
  simp only [e]
  rw [integral_cpow_neg_five_halves hs]
  have := slitPlane_ne_zero hs
  field_simp

/-! ### Moments of radial functions -/

/-- An odd moment of a radial function vanishes. -/
theorem integral_coord_mul_radial (f : ℝ → ℂ) (i : Fin 3) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (x i : ℂ) * f ‖x‖ = 0 := by
  have h := integral_neg_eq_self (fun x : EuclideanSpace ℝ (Fin 3) => (x i : ℂ) * f ‖x‖) volume
  simp only [PiLp.neg_apply, ofReal_neg, norm_neg, neg_mul, integral_neg] at h
  exact CharZero.neg_eq_self_iff.1 h

private theorem integral_comp_isometry
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → ℂ) : ∫ x, g (e x) = ∫ x, g x :=
  e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding g

/-- The mixed second moments of a radial function vanish. -/
theorem integral_coord_mul_coord_radial_of_ne (f : ℝ → ℂ) {i j : Fin 3} (hij : i ≠ j) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (x i : ℂ) * x j * f ‖x‖ = 0 := by
  set e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ with he
  have hi : ∀ x : EuclideanSpace ℝ (Fin 3), e x i = -x i := fun x => by
    simp [he]
  have hj : ∀ x : EuclideanSpace ℝ (Fin 3), e x j = x j := fun x => by
    simp [he, hij.symm]
  have h := integral_comp_isometry e fun x => (x i : ℂ) * x j * f ‖x‖
  simp only [hi, hj, e.norm_map, ofReal_neg, neg_mul, integral_neg] at h
  exact CharZero.neg_eq_self_iff.1 h

private theorem integrable_coord_mul_coord {f : ℝ → ℂ}
    (hf : Integrable fun x : EuclideanSpace ℝ (Fin 3) => (‖x‖ : ℂ) ^ 2 * f ‖x‖)
    (hf0 : Integrable fun x : EuclideanSpace ℝ (Fin 3) => f ‖x‖) (i j : Fin 3) :
    Integrable fun x : EuclideanSpace ℝ (Fin 3) => (x i : ℂ) * x j * f ‖x‖ := by
  refine hf.norm.mono' ?_ (ae_of_all _ fun x => ?_)
  · have hc : ∀ i : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) => (x i : ℂ) :=
      fun i => continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)
    exact ((hc i).mul (hc j)).aestronglyMeasurable.mul hf0.1
  · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_real, norm_real, norm_real, norm_norm, sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le x j) (norm_nonneg _)
        (norm_nonneg _)) (norm_nonneg _)

/-- A diagonal second moment is a third of the moment of `|x|²`. -/
theorem integral_coord_sq_mul_radial {f : ℝ → ℂ}
    (hf : Integrable fun x : EuclideanSpace ℝ (Fin 3) => (‖x‖ : ℂ) ^ 2 * f ‖x‖)
    (hf0 : Integrable fun x : EuclideanSpace ℝ (Fin 3) => f ‖x‖) (i : Fin 3) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (x i : ℂ) * x i * f ‖x‖
      = (∫ x : EuclideanSpace ℝ (Fin 3), (‖x‖ : ℂ) ^ 2 * f ‖x‖) / 3 := by
  have hsym : ∀ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), (x j : ℂ) * x j * f ‖x‖
      = ∫ x : EuclideanSpace ℝ (Fin 3), (x i : ℂ) * x i * f ‖x‖ := by
    intro j
    set e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) with he
    have h1 : ∀ x : EuclideanSpace ℝ (Fin 3), e x j = x i := fun x => by
      simp [he, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
    have h := integral_comp_isometry e fun x => (x j : ℂ) * x j * f ‖x‖
    simp only [h1, e.norm_map] at h
    exact h.symm
  have hsum : ∫ x : EuclideanSpace ℝ (Fin 3), (‖x‖ : ℂ) ^ 2 * f ‖x‖
      = ∑ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), (x j : ℂ) * x j * f ‖x‖ := by
    rw [← integral_finsetSum _ fun j _ => integrable_coord_mul_coord hf hf0 j j]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have : (‖x‖ : ℂ) ^ 2 = ∑ j : Fin 3, (x j : ℂ) * x j := by
      rw [← ofReal_pow, EuclideanSpace.real_norm_sq_eq]
      push_cast
      simp only [sq]
    simp only [this, Finset.sum_mul]
  rw [hsum, Finset.sum_congr rfl fun j _ => hsym j, Fin.sum_const, nsmul_eq_mul]
  push_cast
  ring

private theorem integrable_coord_mul_radial {f : ℝ → ℂ}
    (hf : Integrable fun x : EuclideanSpace ℝ (Fin 3) => (‖x‖ : ℂ) ^ 2 * f ‖x‖)
    (hf0 : Integrable fun x : EuclideanSpace ℝ (Fin 3) => f ‖x‖) (i : Fin 3) :
    Integrable fun x : EuclideanSpace ℝ (Fin 3) => (x i : ℂ) * f ‖x‖ := by
  refine (hf0.norm.add hf.norm).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).aestronglyMeasurable.mul hf0.1
  · have h : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    rw [Pi.add_apply, norm_mul, norm_mul, norm_pow, norm_real, norm_real, norm_norm]
    refine (mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le x i).trans h)
      (norm_nonneg _)).trans_eq ?_
    ring

/-- A quadratic polynomial times a radial function is integrable, if the function and `|x|²`
times it are. -/
theorem integrable_quadratic_mul_radial {f : ℝ → ℂ}
    (hf : Integrable fun x : EuclideanSpace ℝ (Fin 3) => (‖x‖ : ℂ) ^ 2 * f ‖x‖)
    (hf0 : Integrable fun x : EuclideanSpace ℝ (Fin 3) => f ‖x‖)
    (c : ℂ) (b : Fin 3 → ℂ) (a : Fin 3 → Fin 3 → ℂ) :
    Integrable fun x : EuclideanSpace ℝ (Fin 3) =>
      (c + ∑ i, b i * x i + ∑ i, ∑ j, a i j * x i * x j) * f ‖x‖ := by
  have hL : Integrable fun x : EuclideanSpace ℝ (Fin 3) => ∑ i, b i * ((x i : ℂ) * f ‖x‖) :=
    integrable_finsetSum _ fun i _ => (integrable_coord_mul_radial hf hf0 i).const_mul _
  have hQ : Integrable fun x : EuclideanSpace ℝ (Fin 3) =>
      ∑ i, ∑ j, a i j * ((x i : ℂ) * x j * f ‖x‖) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_coord_mul_coord hf hf0 i j).const_mul _
  refine (((hf0.const_mul c).add hL).add hQ).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, add_mul, Finset.sum_mul, mul_assoc]

/-- **A quadratic polynomial times a radial function**: only the constant and the trace of the
quadratic part contribute. -/
theorem integral_quadratic_mul_radial {f : ℝ → ℂ}
    (hf : Integrable fun x : EuclideanSpace ℝ (Fin 3) => (‖x‖ : ℂ) ^ 2 * f ‖x‖)
    (hf0 : Integrable fun x : EuclideanSpace ℝ (Fin 3) => f ‖x‖)
    (c : ℂ) (b : Fin 3 → ℂ) (a : Fin 3 → Fin 3 → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        (c + ∑ i, b i * x i + ∑ i, ∑ j, a i j * x i * x j) * f ‖x‖
      = c * (∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖)
        + (∑ i, a i i) / 3 * ∫ x : EuclideanSpace ℝ (Fin 3), (‖x‖ : ℂ) ^ 2 * f ‖x‖ := by
  have h1 := integrable_coord_mul_radial hf hf0
  have hL : Integrable fun x : EuclideanSpace ℝ (Fin 3) => ∑ i, b i * ((x i : ℂ) * f ‖x‖) :=
    integrable_finsetSum _ fun i _ => (h1 i).const_mul _
  have hQ : ∀ i : Fin 3, Integrable fun x : EuclideanSpace ℝ (Fin 3) =>
      ∑ j, a i j * ((x i : ℂ) * x j * f ‖x‖) := fun i =>
    integrable_finsetSum _ fun j _ => (integrable_coord_mul_coord hf hf0 i j).const_mul _
  have hQ' : Integrable fun x : EuclideanSpace ℝ (Fin 3) =>
      ∑ i, ∑ j, a i j * ((x i : ℂ) * x j * f ‖x‖) := integrable_finsetSum _ fun i _ => hQ i
  have e : ∀ x : EuclideanSpace ℝ (Fin 3),
      (c + ∑ i, b i * x i + ∑ i, ∑ j, a i j * x i * x j) * f ‖x‖
        = c * f ‖x‖ + ∑ i, b i * ((x i : ℂ) * f ‖x‖)
          + ∑ i, ∑ j, a i j * ((x i : ℂ) * x j * f ‖x‖) := by
    intro x
    simp only [add_mul, Finset.sum_mul, mul_assoc]
  have hlin : ∫ x : EuclideanSpace ℝ (Fin 3), ∑ i, b i * ((x i : ℂ) * f ‖x‖) = 0 := by
    rw [integral_finsetSum _ fun i _ => (h1 i).const_mul _]
    exact Finset.sum_eq_zero fun i _ => by
      rw [integral_const_mul, integral_coord_mul_radial, mul_zero]
  have hquad : ∫ x : EuclideanSpace ℝ (Fin 3), ∑ i, ∑ j, a i j * ((x i : ℂ) * x j * f ‖x‖)
      = ∑ i, a i i * ((∫ x : EuclideanSpace ℝ (Fin 3), (‖x‖ : ℂ) ^ 2 * f ‖x‖) / 3) := by
    rw [integral_finsetSum _ fun i _ => hQ i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (integrable_coord_mul_coord hf hf0 i j).const_mul _,
      Finset.sum_eq_single i (fun j _ hj => by
        rw [integral_const_mul, integral_coord_mul_coord_radial_of_ne f hj.symm, mul_zero])
        (by simp), integral_const_mul, integral_coord_sq_mul_radial hf hf0]
  simp only [e]
  rw [integral_add (Integrable.fun_add (hf0.const_mul c) hL) hQ', integral_add (hf0.const_mul c) hL,
    integral_const_mul, hlin, hquad, add_zero, ← Finset.sum_mul]
  ring

/-! ### The differences of two values of `a` -/

/-- **`∫ |x|² Δ(s^(-5/2)) = ∫ Δ(s^(-3/2))`** with `s = |x|² + a - ε i`, `Δ` the difference of two
values of `a`. The single integrals on the right diverge, their difference converges. -/
theorem integral_norm_sq_mul_sub_cpow {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        (‖x‖ : ℂ) ^ 2 * ((((‖x‖ ^ 2 + a : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ)
          - (((‖x‖ ^ 2 + b : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ))
      = ∫ x : EuclideanSpace ℝ (Fin 3),
        ((((‖x‖ ^ 2 + a : ℝ) : ℂ) - ε * I) ^ (-(3 / 2) : ℂ)
          - (((‖x‖ ^ 2 + b : ℝ) : ℂ) - ε * I) ^ (-(3 / 2) : ℂ)) := by
  have h5 : ((-5 / 2 : ℝ) : ℂ) = -(5 / 2) := by push_cast; ring
  have h3 : ((-3 / 2 : ℝ) : ℂ) = -(3 / 2) := by push_cast; ring
  have hA := integrable_norm_pow_mul_cpow_sub ha hb hε (n := 5) (k := 2) (by norm_num)
  have hB := integrable_norm_pow_mul_cpow_sub ha hb hε (n := 3) (k := 0) (by norm_num)
  simp only [pow_zero, one_mul] at hB
  have hCa := integrable_cpow_neg_five_halves_sub_mul_I ha hε
  have hCb := integrable_cpow_neg_five_halves_sub_mul_I hb hε
  have hC : ∀ c : ℝ, ((c : ℂ) - ε * I) * ∫ x : EuclideanSpace ℝ (Fin 3),
      (((‖x‖ ^ 2 + c : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ) = 4 * π / 3 := by
    intro c
    have := slitPlane_ne_zero (ofReal_sub_mul_I_mem_slitPlane c hε)
    rw [integral_cpow_neg_five_halves_sub_mul_I c hε]
    field_simp
  simp only [h5, h3] at hA hB
  have key : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      (‖x‖ : ℂ) ^ 2 * (((‖x‖ ^ 2 + c : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ)
        = (((‖x‖ ^ 2 + c : ℝ) : ℂ) - ε * I) ^ (-(3 / 2) : ℂ)
          - ((c : ℂ) - ε * I) * (((‖x‖ ^ 2 + c : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ) := by
    intro c x
    have h0 := slitPlane_ne_zero (ofReal_sub_mul_I_mem_slitPlane (‖x‖ ^ 2 + c) hε)
    have e : (((‖x‖ ^ 2 + c : ℝ) : ℂ) - ε * I) ^ (-(3 / 2) : ℂ)
        = (((‖x‖ ^ 2 + c : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ)
          * (((‖x‖ ^ 2 + c : ℝ) : ℂ) - ε * I) := by
      nth_rewrite 3 [← cpow_one (((‖x‖ ^ 2 + c : ℝ) : ℂ) - ε * I)]
      rw [← cpow_add _ _ h0]
      norm_num
    rw [e]
    push_cast
    ring
  have e : ∀ x : EuclideanSpace ℝ (Fin 3),
      (‖x‖ : ℂ) ^ 2 * ((((‖x‖ ^ 2 + a : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ)
          - (((‖x‖ ^ 2 + b : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ))
        = ((((‖x‖ ^ 2 + a : ℝ) : ℂ) - ε * I) ^ (-(3 / 2) : ℂ)
            - (((‖x‖ ^ 2 + b : ℝ) : ℂ) - ε * I) ^ (-(3 / 2) : ℂ))
          - (((a : ℂ) - ε * I) * (((‖x‖ ^ 2 + a : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ)
            - ((b : ℂ) - ε * I) * (((‖x‖ ^ 2 + b : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ)) := by
    intro x
    rw [mul_sub, key a, key b]
    ring
  simp only [e]
  have hD : Integrable fun x : EuclideanSpace ℝ (Fin 3) =>
      ((a : ℂ) - ε * I) * (((‖x‖ ^ 2 + a : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ)
        - ((b : ℂ) - ε * I) * (((‖x‖ ^ 2 + b : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ) :=
    (hCa.const_mul _).sub (hCb.const_mul _)
  rw [integral_sub hB hD,
    integral_sub (hCa.const_mul _) (hCb.const_mul _), integral_const_mul, integral_const_mul,
    hC, hC, sub_self, sub_zero]

/-! ### The integral over `ℝ × ℝ³` -/

/-- **`∫ d³x ∫ dt (t² - |x|² - Δ + i ε)⁻³ = -i π²/(2 (Δ - i ε))`** for all real `Δ` and
`ε > 0`. -/
theorem integral_integral_inv_sq_sub_norm_sq_pow_three (Δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin 3), ∫ t : ℝ,
        ((((t ^ 2 - ‖x‖ ^ 2 - Δ : ℝ) : ℂ) + ε * I)⁻¹) ^ 3
      = -(I * π ^ 2) / (2 * ((Δ : ℂ) - ε * I)) := by
  have inner : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∫ t : ℝ, ((((t ^ 2 - ‖x‖ ^ 2 - Δ : ℝ) : ℂ) + ε * I)⁻¹) ^ 3
        = -(3 * π * I / 8) * ((‖x‖ : ℂ) ^ 2 + ((Δ : ℂ) - ε * I)) ^ (-(5 / 2) : ℂ) := by
    intro x
    have hs : ((‖x‖ : ℂ) ^ 2 + ((Δ : ℂ) - ε * I)).im < 0 := by
      simp [← ofReal_pow, hε]
    rw [← integral_inv_sq_sub_pow_three hs]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    congr 2
    push_cast
    ring
  simp only [inner]
  have hs := ofReal_sub_mul_I_mem_slitPlane Δ hε
  rw [integral_const_mul, integral_cpow_neg_five_halves hs]
  have := slitPlane_ne_zero hs
  field_simp
  ring

end PhysicsMath.Mathematics
