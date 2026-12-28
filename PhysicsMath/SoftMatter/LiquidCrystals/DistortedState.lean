module

public import PhysicsMath.Mathematics.JacobiAmplitude
public import PhysicsMath.SoftMatter.LiquidCrystals.Freedericksz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The distorted state above the field of Fréedericksz

Above the critical field `H_c` the Euler–Lagrange equation `K φ'' + χH² sin φ cos φ = 0` of the
nematic layer has a solution with `φ(0) = φ(d) = 0` that is not zero: with `q = H √(χ/K)`,
`sin φ(x) = k sn(qx, k)`, where `k` is the sine of the angle in the middle of the layer and is fixed
by `2 K(k) = qd`. The angle grows continuously from zero at `H_c`.

## Physical assumptions
Those of `Freedericksz.lean`: the energy of Oseen and Frank with one elastic constant and a
diamagnetic coupling to the field, strong anchoring at both walls.

## Main results
- `exists_distorted_solution`: a positive solution for `H > H_c`
- `exists_distorted_solution_small`: **its largest angle tends to zero as `H → H_c`**

## Not covered
That this solution minimizes the energy and is unique up to the sign, its free energy, solutions
with several half waves, and the dynamics of the switching.

## References
- V. Fréedericksz, V. Zolina, *Forces causing the orientation of an anisotropic liquid*, Trans.
  Faraday Soc. **29**, 919 (1933)
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics

namespace PhysicsMath.SoftMatter.LiquidCrystals

variable {K χ H d k : ℝ}

/-- The angle `arcsin (k sn(qx, k))`. -/
noncomputable def distortedProfile (k q x : ℝ) : ℝ := arcsin (k * sin (jacobiAm k (q * x)))

private theorem abs_mul_sin_lt (hk : k ^ 2 < 1) (u : ℝ) : |k * sin u| < 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one u)).trans_lt
    ((sq_lt_one_iff_abs_lt_one _).1 hk)

private theorem hasDerivAt_distortedProfile (hk : k ^ 2 < 1) (q x : ℝ) :
    HasDerivAt (distortedProfile k q) (k * q * cos (jacobiAm k (q * x))) x := by
  have ha : HasDerivAt (fun y => jacobiAm k (q * y))
      (√(1 - k ^ 2 * sin (jacobiAm k (q * x)) ^ 2) * q) x := by
    have h := (hasDerivAt_jacobiAm hk (q * x)).comp x ((hasDerivAt_id' x).const_mul q)
    rwa [mul_one] at h
  have h1 := abs_lt.1 (abs_mul_sin_lt hk (jacobiAm k (q * x)))
  have h := (hasDerivAt_arcsin h1.1.ne' h1.2.ne).comp x (ha.sin.const_mul k)
  have h2 : 0 < 1 - (k * sin (jacobiAm k (q * x))) ^ 2 :=
    sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (abs_mul_sin_lt hk _))
  have h3 := (sqrt_pos.2 h2).ne'
  refine h.congr_deriv ?_
  have h4 : √(1 - k ^ 2 * sin (jacobiAm k (q * x)) ^ 2) ≠ 0 := by rwa [← mul_pow]
  rw [← mul_pow]
  field_simp

private theorem deriv_distortedProfile (hk : k ^ 2 < 1) (q : ℝ) :
    deriv (distortedProfile k q) = fun x => k * q * cos (jacobiAm k (q * x)) :=
  funext fun x => (hasDerivAt_distortedProfile hk q x).deriv

/-- `φ'' = -q² sin φ cos φ`. -/
private theorem deriv_deriv_distortedProfile (hk : k ^ 2 < 1) (q x : ℝ) :
    deriv (deriv (distortedProfile k q)) x
      = -(q ^ 2 * sin (distortedProfile k q x) * cos (distortedProfile k q x)) := by
  have ha : HasDerivAt (fun y => jacobiAm k (q * y))
      (√(1 - k ^ 2 * sin (jacobiAm k (q * x)) ^ 2) * q) x := by
    have h := (hasDerivAt_jacobiAm hk (q * x)).comp x ((hasDerivAt_id' x).const_mul q)
    rwa [mul_one] at h
  have h1 := abs_lt.1 (abs_mul_sin_lt hk (jacobiAm k (q * x)))
  rw [deriv_distortedProfile hk, (ha.cos.const_mul (k * q)).deriv, distortedProfile,
    sin_arcsin h1.1.le h1.2.le, cos_arcsin, mul_pow]
  ring

private theorem contDiff_distortedProfile (hk : k ^ 2 < 1) (q : ℝ) :
    ContDiff ℝ 1 (distortedProfile k q) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun x => (hasDerivAt_distortedProfile hk q x).differentiableAt, ?_⟩
  have h : Continuous (jacobiAm k) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_jacobiAm hk x).continuousAt
  rw [deriv_distortedProfile hk]
  fun_prop

/-- The solution with a given modulus `k`, for a layer with `qd = 2 F(π/2)`. -/
private theorem distorted_of_modulus (hk0 : 0 < k) (hk : k ^ 2 < 1) {q : ℝ} (hq : 0 < q)
    (h : q * d = 2 * ellipticF k (π / 2)) :
    IsDirectorProfile d (distortedProfile k q) ∧
      (∀ x, deriv (deriv (distortedProfile k q)) x
        = -(q ^ 2 * sin (distortedProfile k q x) * cos (distortedProfile k q x))) ∧
      (∀ x ∈ Ioo 0 d, 0 < distortedProfile k q x) ∧
      ∀ x, |distortedProfile k q x| ≤ arcsin k := by
  have h0 : jacobiAm k 0 = 0 := by
    simpa [ellipticF_zero] using jacobiAm_ellipticF hk 0
  have hd' : jacobiAm k (q * d) = π := by
    rw [h, ← ellipticF_pi hk, jacobiAm_ellipticF hk]
  refine ⟨⟨contDiff_distortedProfile hk q, ?_, ?_⟩, deriv_deriv_distortedProfile hk q,
    fun x hx => ?_, fun x => ?_⟩
  · rw [distortedProfile, mul_zero, h0, sin_zero, mul_zero, arcsin_zero]
  · rw [distortedProfile, hd', sin_pi, mul_zero, arcsin_zero]
  · have h1 := strictMono_jacobiAm hk (mul_pos hq hx.1)
    have h2 := strictMono_jacobiAm hk (mul_lt_mul_of_pos_left hx.2 hq)
    rw [h0] at h1
    rw [hd'] at h2
    exact arcsin_pos.2 (mul_pos hk0 (sin_pos_of_pos_of_lt_pi h1 h2))
  · have h1 : |k * sin (jacobiAm k (q * x))| ≤ k := by
      rw [abs_mul, abs_of_pos hk0]
      exact mul_le_of_le_one_right hk0.le (abs_sin_le_one _)
    rw [distortedProfile, abs_le, ← arcsin_neg]
    exact ⟨monotone_arcsin (abs_le.1 h1).1, monotone_arcsin (abs_le.1 h1).2⟩

/-- `k ↦ F(π/2, k)` is continuous below one. -/
private theorem continuousOn_quarterPeriod {b : ℝ} (hb : b < 1) :
    ContinuousOn (fun k => ellipticF k (π / 2)) (Icc 0 b) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have h : Continuous ↿(fun (k : Icc (0 : ℝ) b) (ψ : ℝ) => (√(1 - (k : ℝ) ^ 2 * sin ψ ^ 2))⁻¹) := by
    refine (by fun_prop : Continuous fun p : Icc (0 : ℝ) b × ℝ =>
      √(1 - (p.1 : ℝ) ^ 2 * sin p.2 ^ 2)).inv₀ fun p => (sqrt_pos.2 (sub_pos.2 ?_)).ne'
    refine (mul_le_of_le_one_right (sq_nonneg _) (sin_sq_le_one _)).trans_lt ?_
    exact pow_lt_one₀ p.1.2.1 (p.1.2.2.trans_lt hb) two_ne_zero
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 (π / 2)

private theorem quarterPeriod_zero : ellipticF 0 (π / 2) = π / 2 := by
  simp [ellipticF]

/-- The quarter period of a modulus `k ≠ 0` exceeds `π/2`. -/
private theorem pi_div_two_lt_quarterPeriod (hk0 : 0 < k) (hk : k ^ 2 < 1) :
    π / 2 < ellipticF k (π / 2) := by
  have hpos : ∀ ψ, 0 < 1 - k ^ 2 * sin ψ ^ 2 := fun ψ =>
    sub_pos.2 ((mul_le_of_le_one_right (sq_nonneg k) (sin_sq_le_one ψ)).trans_lt hk)
  have hc : Continuous fun ψ => (√(1 - k ^ 2 * sin ψ ^ 2))⁻¹ :=
    (by fun_prop : Continuous fun ψ => √(1 - k ^ 2 * sin ψ ^ 2)).inv₀
      fun ψ => (sqrt_pos.2 (hpos ψ)).ne'
  have hπ := pi_div_two_pos
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hπ
    (continuousOn_const (c := (1 : ℝ))) hc.continuousOn
    (fun ψ _ => (one_le_inv₀ (sqrt_pos.2 (hpos ψ))).2
      (sqrt_le_one.2 (sub_le_self _ (mul_nonneg (sq_nonneg k) (sq_nonneg _)))))
    ⟨π / 2, ⟨hπ.le, le_rfl⟩, (one_lt_inv₀ (sqrt_pos.2 (hpos _))).2 (by
      rw [sqrt_lt' one_pos, sin_pi_div_two]
      nlinarith [pow_pos hk0 2])⟩
  simpa [ellipticF] using h

/-- For every `M > π/2` and every `b` with `F(π/2, b) > M` there is a modulus in `(0, b)` with the
quarter period `M`. -/
private theorem exists_modulus {M b : ℝ} (hM : π / 2 < M) (hb0 : 0 ≤ b) (hb : b < 1)
    (h : M < ellipticF b (π / 2)) : ∃ k ∈ Ioo 0 b, ellipticF k (π / 2) = M := by
  have h1 : M ∈ Ioo (ellipticF 0 (π / 2)) (ellipticF b (π / 2)) := by
    rw [quarterPeriod_zero]
    exact ⟨hM, h⟩
  exact intermediate_value_Ioo hb0 (continuousOn_quarterPeriod hb) h1

private theorem criticalField_lt_iff (hK : 0 < K) (hχ : 0 < χ) (hd : 0 < d) :
    criticalField K χ d < H ↔ π < H * √(χ / K) * d := by
  have h1 : 0 < √(χ / K) := sqrt_pos.2 (div_pos hχ hK)
  have h2 : criticalField K χ d = π / (√(χ / K) * d) := by
    rw [criticalField, ← inv_div χ K, sqrt_inv]
    field_simp
  rw [h2, div_lt_iff₀ (mul_pos h1 hd), mul_assoc]

/-- The Euler–Lagrange equation for `q = H √(χ/K)`. -/
private theorem euler_lagrange (hK : 0 < K) (hχ : 0 < χ) {φ : ℝ → ℝ} {x : ℝ}
    (h : deriv (deriv φ) x = -((H * √(χ / K)) ^ 2 * sin (φ x) * cos (φ x))) :
    K * deriv (deriv φ) x + χ * H ^ 2 * sin (φ x) * cos (φ x) = 0 := by
  rw [h, mul_pow, sq_sqrt (div_pos hχ hK).le]
  field_simp
  ring

/-- **Above the critical field there is a distorted state**: a solution of the Euler–Lagrange
equation that is positive inside the layer. -/
theorem exists_distorted_solution (hK : 0 < K) (hχ : 0 < χ) (hd : 0 < d)
    (hH : criticalField K χ d < H) :
    ∃ φ, IsDirectorProfile d φ ∧
      (∀ x, K * deriv (deriv φ) x + χ * H ^ 2 * sin (φ x) * cos (φ x) = 0) ∧
      ∀ x ∈ Ioo 0 d, 0 < φ x := by
  set q := H * √(χ / K) with hq
  have hqd : π < q * d := (criticalField_lt_iff hK hχ hd).1 hH
  have hq0 : 0 < q := pos_of_mul_pos_left (pi_pos.trans hqd) hd.le
  set M := q * d / 2 with hM
  have hMπ : π / 2 < M := by rw [hM]; linarith
  -- a modulus with a larger quarter period
  set ε := π / 2 / exp M with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one (exp_pos _)]
    linarith [add_one_le_exp M, pi_pos]
  set b := √(1 - ε ^ 2) with hb
  have hb2 : b ^ 2 = 1 - ε ^ 2 :=
    sq_sqrt (sub_nonneg.2 (pow_le_one₀ hε0.le hε1.le))
  have hb1 : b ^ 2 < 1 := by rw [hb2]; linarith [pow_pos hε0 2]
  have hbig : M < ellipticF b (π / 2) := by
    refine lt_of_lt_of_le ?_ (log_le_ellipticF hb1)
    have h1 : √(1 - b ^ 2) = ε := by rw [hb2, sub_sub_cancel, sqrt_sq hε0.le]
    have h2 : π / 2 / ε = exp M := by
      rw [hε]
      field_simp
    rw [h1, h2, lt_log_iff_exp_lt (by positivity)]
    linarith
  obtain ⟨k, hk, hkM⟩ := exists_modulus hMπ (sqrt_nonneg _)
    (lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [one_pow])) hbig
  have hk2 : k ^ 2 < 1 := (pow_lt_pow_left₀ hk.2 hk.1.le two_ne_zero).trans hb1
  obtain ⟨h1, h2, h3, -⟩ := distorted_of_modulus (d := d) hk.1 hk2 hq0 (by rw [hkM, hM]; ring)
  exact ⟨_, h1, fun x => euler_lagrange hK hχ (h2 x), h3⟩

/-- **The distortion sets in continuously**: just above the critical field there is a distorted
state with all angles below any given bound. -/
theorem exists_distorted_solution_small (hK : 0 < K) (hχ : 0 < χ) (hd : 0 < d) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ η > 0, ∀ H, criticalField K χ d < H → H < criticalField K χ d + η →
      ∃ φ, IsDirectorProfile d φ ∧
        (∀ x, K * deriv (deriv φ) x + χ * H ^ 2 * sin (φ x) * cos (φ x) = 0) ∧
        (∀ x ∈ Ioo 0 d, 0 < φ x) ∧ ∀ x, |φ x| < δ := by
  set c := √(χ / K) with hc
  have hc0 : 0 < c := sqrt_pos.2 (div_pos hχ hK)
  -- a small modulus and its quarter period
  set b := sin (min δ 1 / 2) with hb
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  have hm1 : min δ 1 ≤ 1 := min_le_right _ _
  have h2π := two_le_pi
  have hb0 : 0 < b := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hbh : b ≤ 1 / 2 := (sin_le (by positivity)).trans (by linarith)
  have hb2 : b ^ 2 < 1 := pow_lt_one₀ hb0.le (by linarith) two_ne_zero
  have hF := pi_div_two_lt_quarterPeriod hb0 hb2
  refine ⟨(2 * ellipticF b (π / 2) - π) / (c * d),
    div_pos (by linarith) (mul_pos hc0 hd), fun H hH hH' => ?_⟩
  set q := H * c with hq
  have hqd : π < q * d := (criticalField_lt_iff hK hχ hd).1 hH
  have hq0 : 0 < q := pos_of_mul_pos_left (pi_pos.trans hqd) hd.le
  have hsmall : q * d / 2 < ellipticF b (π / 2) := by
    have h1 : criticalField K χ d * (c * d) = π := by
      rw [criticalField, hc, ← inv_div χ K, sqrt_inv]
      field_simp
    have h2 := mul_lt_mul_of_pos_right hH' (mul_pos hc0 hd)
    rw [add_mul, h1, div_mul_cancel₀ _ (mul_pos hc0 hd).ne'] at h2
    rw [hq, mul_assoc]
    linarith
  obtain ⟨k, hk, hkM⟩ := exists_modulus (M := q * d / 2) (by linarith) hb0.le (by linarith) hsmall
  have hk2 : k ^ 2 < 1 := (pow_lt_pow_left₀ hk.2 hk.1.le two_ne_zero).trans hb2
  obtain ⟨h1, h2, h3, h4⟩ := distorted_of_modulus (d := d) hk.1 hk2 hq0 (by rw [hkM]; ring)
  refine ⟨_, h1, fun x => euler_lagrange hK hχ (h2 x), h3, fun x => (h4 x).trans_lt ?_⟩
  have h5 : arcsin b = min δ 1 / 2 := arcsin_sin (by linarith) (by linarith)
  have h6 := (strictMonoOn_arcsin ⟨by linarith [hk.1], by linarith [hk.2]⟩
    ⟨by linarith, by linarith⟩ hk.2)
  linarith [min_le_left δ 1]

end PhysicsMath.SoftMatter.LiquidCrystals
