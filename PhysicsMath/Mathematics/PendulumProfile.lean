module

public import PhysicsMath.Mathematics.JacobiAmplitude
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A solution of the pendulum equation by Jacobi's amplitude

For `k² < 1` the function `φ(x) = arcsin (k sin (am(qx, k)))`, that is `sin φ = k sn(qx, k)`,
satisfies `φ'' = -q² sin φ cos φ`. Pure analysis; no physical assumption is used.

## Main results
- `hasDerivAt_pendulumProfile`, `deriv_deriv_pendulumProfile`, `contDiff_pendulumProfile`
- `exists_modulus_ellipticF_eq`: every `M > π/2` is the quarter period of a modulus in `(0, 1)`
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Mathematics

variable {k : ℝ}

/-- The angle `arcsin (k sn(qx, k))`. -/
noncomputable def pendulumProfile (k q x : ℝ) : ℝ := arcsin (k * sin (jacobiAm k (q * x)))

theorem abs_mul_sin_lt_one (hk : k ^ 2 < 1) (u : ℝ) : |k * sin u| < 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one u)).trans_lt
    ((sq_lt_one_iff_abs_lt_one _).1 hk)

private theorem hasDerivAt_jacobiAm_mul (hk : k ^ 2 < 1) (q x : ℝ) :
    HasDerivAt (fun y => jacobiAm k (q * y))
      (√(1 - k ^ 2 * sin (jacobiAm k (q * x)) ^ 2) * q) x := by
  have h := (hasDerivAt_jacobiAm hk (q * x)).comp x ((hasDerivAt_id' x).const_mul q)
  rwa [mul_one] at h

/-- `φ' = k q cos (am(qx))`. -/
theorem hasDerivAt_pendulumProfile (hk : k ^ 2 < 1) (q x : ℝ) :
    HasDerivAt (pendulumProfile k q) (k * q * cos (jacobiAm k (q * x))) x := by
  have h1 := abs_lt.1 (abs_mul_sin_lt_one hk (jacobiAm k (q * x)))
  have h := (hasDerivAt_arcsin h1.1.ne' h1.2.ne).comp x
    ((hasDerivAt_jacobiAm_mul hk q x).sin.const_mul k)
  have h2 : 0 < 1 - (k * sin (jacobiAm k (q * x))) ^ 2 :=
    sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (abs_mul_sin_lt_one hk _))
  have h3 := (sqrt_pos.2 h2).ne'
  refine h.congr_deriv ?_
  have h4 : √(1 - k ^ 2 * sin (jacobiAm k (q * x)) ^ 2) ≠ 0 := by rwa [← mul_pow]
  rw [← mul_pow]
  field_simp

theorem deriv_pendulumProfile (hk : k ^ 2 < 1) (q : ℝ) :
    deriv (pendulumProfile k q) = fun x => k * q * cos (jacobiAm k (q * x)) :=
  funext fun x => (hasDerivAt_pendulumProfile hk q x).deriv

/-- **The pendulum equation** `φ'' = -q² sin φ cos φ`. -/
theorem deriv_deriv_pendulumProfile (hk : k ^ 2 < 1) (q x : ℝ) :
    deriv (deriv (pendulumProfile k q)) x
      = -(q ^ 2 * sin (pendulumProfile k q x) * cos (pendulumProfile k q x)) := by
  have h1 := abs_lt.1 (abs_mul_sin_lt_one hk (jacobiAm k (q * x)))
  rw [deriv_pendulumProfile hk, ((hasDerivAt_jacobiAm_mul hk q x).cos.const_mul (k * q)).deriv,
    pendulumProfile, sin_arcsin h1.1.le h1.2.le, cos_arcsin, mul_pow]
  ring

theorem contDiff_pendulumProfile (hk : k ^ 2 < 1) (q : ℝ) :
    ContDiff ℝ 2 (pendulumProfile k q) := by
  have ha : Differentiable ℝ fun x => jacobiAm k (q * x) := fun x =>
    (hasDerivAt_jacobiAm_mul hk q x).differentiableAt
  have hφ : Differentiable ℝ (pendulumProfile k q) := fun x =>
    (hasDerivAt_pendulumProfile hk q x).differentiableAt
  refine (contDiff_succ_iff_deriv (n := 1)).2 ⟨hφ, by simp, ?_⟩
  refine contDiff_one_iff_deriv.2 ⟨?_, ?_⟩
  · rw [deriv_pendulumProfile hk]
    exact ha.cos.const_mul _
  · rw [funext (deriv_deriv_pendulumProfile hk q)]
    have := hφ.continuous
    fun_prop

/-- For every `M > π/2` and every `b` with `F(π/2, b) > M` there is a modulus in `(0, b)` with the
quarter period `M`. -/
theorem exists_mem_Ioo_ellipticF_eq {M b : ℝ} (hM : π / 2 < M) (hb0 : 0 ≤ b) (hb : b < 1)
    (h : M < ellipticF b (π / 2)) : ∃ k ∈ Ioo 0 b, ellipticF k (π / 2) = M := by
  have h1 : M ∈ Ioo (ellipticF 0 (π / 2)) (ellipticF b (π / 2)) := by
    rw [ellipticF_zero_modulus]
    exact ⟨hM, h⟩
  exact intermediate_value_Ioo hb0 (continuousOn_ellipticF_modulus hb _) h1

/-- Every `M > π/2` is the quarter period of a modulus in `(0, 1)`: the quarter period grows
without bound as the modulus tends to one. -/
theorem exists_modulus_ellipticF_eq {M : ℝ} (hM : π / 2 < M) :
    ∃ k, 0 < k ∧ k ^ 2 < 1 ∧ ellipticF k (π / 2) = M := by
  set ε := π / 2 / exp M with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one (exp_pos _)]
    linarith [add_one_le_exp M, pi_pos]
  set b := √(1 - ε ^ 2) with hb
  have hb2 : b ^ 2 = 1 - ε ^ 2 := sq_sqrt (sub_nonneg.2 (pow_le_one₀ hε0.le hε1.le))
  have hb1 : b ^ 2 < 1 := by rw [hb2]; linarith [pow_pos hε0 2]
  have hb0 : 0 ≤ b := sqrt_nonneg _
  have hbl : b < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [one_pow])
  have hbig : M < ellipticF b (π / 2) := by
    refine lt_of_lt_of_le ?_ (log_le_ellipticF hb1)
    have h1 : √(1 - b ^ 2) = ε := by rw [hb2, sub_sub_cancel, sqrt_sq hε0.le]
    have h2 : π / 2 / ε = exp M := by
      rw [hε]
      field_simp
    rw [h1, h2, lt_log_iff_exp_lt (by positivity)]
    linarith
  obtain ⟨k, hk, hkM⟩ := exists_mem_Ioo_ellipticF_eq hM hb0 hbl hbig
  exact ⟨k, hk.1, (pow_lt_pow_left₀ hk.2 hk.1.le two_ne_zero).trans hb1, hkM⟩

end PhysicsMath.Mathematics
