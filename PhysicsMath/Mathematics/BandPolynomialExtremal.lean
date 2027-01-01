module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import PhysicsMath.Mathematics.BandPolynomialCompact
public import PhysicsMath.Mathematics.BandPolynomialSlowest
public import PhysicsMath.Mathematics.ChebyshevBand

/-!
# An extremal problem for the complex zeros of a band polynomial

Let `p` be a real polynomial of degree at most `n` for which `p - 2` and `p + 2` have only real and
positive zeros, with `p 0 = 2 cosh (A/2)` and `p' 0 = -2 sinh (A/2)`, `A > 0`. How small can the
real part of a zero of `p - p 0` be that is not real? The answer is

  **`Re μ ≥ min_{3 ≤ k ≤ n} 2k sin² (π/k) coth (A/2k)`**,

and each of these values occurs, for the polynomial `2 T_k (cosh a - z sinh a / k)` with `a = A/2k`.

The proof varies the polynomial. For a small `κ > 0` there is a zero `μ` with the smallest value of
`Re μ - κ Im μ` in the whole class (`BandPolynomialCompact.lean`). If one gap of the polynomial is
opened a little, this value changes monotonically, so that all gaps are closed for the extremal
polynomial (`BandPolynomialSlowest.lean`), and then it is a Chebyshev polynomial
(`ChebyshevBand.lean`). In the limit `κ → 0` the theorem follows. The functional with `κ > 0`
excludes zeros on the real axis.

The result was not found in the literature in a search in January 2027.

Pure mathematics; no physical assumption is used.

## Main results
- `IsBandPolynomial.exists_le_re`: **the lower bound**
- `isBandPolynomial_chebyshev`, `exists_zero_chebyshev`: **the values are attained**

## References
- A. Eremenko, P. Yuditskii, *Comb functions*, Contemp. Math. **578**, 99 (2012)
-/

@[expose] public section

open Finset Polynomial
open Polynomial.Chebyshev (T)
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {n : ℕ} {p : ℝ[X]} {A : ℝ}

/-- **The smallest real part of a complex zero.** Let `p` be a band polynomial of degree at most `n`
with `p 0 = 2 cosh (A/2)` and `p' 0 = -2 sinh (A/2)`. For every zero `μ` of `p - p 0` that is not
real there is a number `k` with `3 ≤ k ≤ n` and `Re μ ≥ 2k sin² (π/k) coth (A/2k)`. -/
theorem IsBandPolynomial.exists_le_re (hA : 0 < A)
    (h : IsBandPolynomial n (2 * Real.cosh (A / 2)) (2 * Real.sinh (A / 2)) p) {μ : ℂ}
    (hμ : aeval μ p = ((2 * Real.cosh (A / 2) : ℝ) : ℂ)) (him : μ.im ≠ 0) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ n
      ∧ 2 * k * Real.sin (Real.pi / k) ^ 2 / Real.tanh (A / (2 * k)) ≤ μ.re := by
  have hc : 2 < 2 * Real.cosh (A / 2) := by
    have := Real.one_lt_cosh.2 (by linarith : A / 2 ≠ 0)
    linarith
  have hb : 0 < 2 * Real.sinh (A / 2) := mul_pos two_pos (Real.sinh_pos_iff.2 (by linarith))
  wlog hpos : 0 < μ.im generalizing μ
  · refine this (μ := conj μ) ?_ (by simpa using him) (by
      rw [Complex.conj_im]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) him))
    have h1 := congrArg conj hμ
    rwa [Complex.conj_ofReal, ← Complex.conjAe_coe, ← aeval_algHom_apply] at h1
  obtain ⟨κ₀, hκ₀, hex⟩ := exists_isSlowestZero hc hb h hpos hμ
  by_contra! hlt
  -- a small `κ` for which the bounds still exclude `μ`
  have hsmall : ∀ᶠ κ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ k ∈ Icc 3 n, μ.re
      < 2 * k * Real.sin (Real.pi / k) ^ 2 / Real.tanh (A / (2 * k)) - κ * k := by
    refine (Finset.eventually_all _).2 fun k hk => ?_
    obtain ⟨h3, h4⟩ := mem_Icc.1 hk
    have hφ : Continuous fun κ : ℝ => 2 * k * Real.sin (Real.pi / k) ^ 2
      / Real.tanh (A / (2 * k)) - κ * k := by fun_prop
    exact (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
      (by simpa using hlt k h3 h4)
  obtain ⟨κ, hκ, hκ1, hκ2⟩ := (hsmall.and (eventually_mem_nhdsWithin.and
    ((eventually_le_nhds hκ₀).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨q, z, hz, hG⟩ := hex κ hκ1 hκ2
  have hzim := hz.im_pos hc hb hκ1
  obtain ⟨h3, h4, h5⟩ := hz.isBandPolynomial.le_re_of_closed hA
    (fun x hx => hz.abs_eval_eq_two hc hb one_pos hκ1 hG hx) hz.aeval_eq hzim.ne'
  have h6 := hκ _ (mem_Icc.2 ⟨h3, hz.isBandPolynomial.natDegree_le⟩)
  have h7 := hz.le p μ h hpos hμ
  rw [Complex.mul_re, Complex.mul_re, one_mul, one_mul] at h7
  rw [abs_of_pos hzim] at h4
  have h8 := mul_le_mul_of_nonneg_left h4 (le_of_lt hκ1)
  have h9 := mul_pos hκ1 hpos
  simp only at h7
  linarith

/-- The points `k (cosh a - cos (iπ/k)) / sinh a` at which `2 T_k (cosh a - z sinh a / k)` is
`2` and `-2` in turn. -/
private theorem eval_comp_T (k : ℕ) {a : ℝ} (ha : Real.sinh a ≠ 0) (hk : (k : ℝ) ≠ 0) (y : ℝ) :
    (C 2 * (T ℝ k).comp (C (Real.cosh a) - C (Real.sinh a / k) * X)).eval
      (k * (Real.cosh a - y) / Real.sinh a) = 2 * (T ℝ k).eval y := by
  rw [eval_mul, eval_C, eval_comp]
  congr 2
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  field_simp
  ring

/-- **Chebyshev polynomials are band polynomials.** -/
theorem isBandPolynomial_chebyshev (hA : 0 < A) {k : ℕ} (hk : k ≠ 0) (hkn : k ≤ n) :
    IsBandPolynomial n (2 * Real.cosh (A / 2)) (2 * Real.sinh (A / 2))
      (C 2 * (T ℝ k).comp (C (Real.cosh (A / (2 * k))) - C (Real.sinh (A / (2 * k)) / k) * X)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  set k := m.succ with hkm
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  set a := A / (2 * k) with ha
  have ha0 : 0 < a := by positivity
  have hs := Real.sinh_pos_iff.2 ha0
  have hka : A / 2 = k * a := by rw [ha]; field_simp
  have hc : 2 < 2 * Real.cosh (A / 2) := by
    have := Real.one_lt_cosh.2 (by linarith : A / 2 ≠ 0)
    linarith
  have hcosh := Real.one_lt_cosh.2 ha0.ne'
  have h0 : (C 2 * (T ℝ k).comp (C (Real.cosh a) - C (Real.sinh a / k) * X)).eval 0
      = 2 * Real.cosh (A / 2) := by
    rw [eval_mul, eval_C, eval_comp]
    simp only [eval_sub, eval_mul, eval_C, eval_X, mul_zero, sub_zero]
    rw [Chebyshev.T_real_cosh, hka, Int.cast_natCast]
  refine isBandPolynomial_of_alternating (m := m)
    (t := Fin.cons 0 fun i : Fin (m + 1) =>
      k * (Real.cosh a - Chebyshev.node k (i + 1)) / Real.sinh a) ?_ hkn hc h0 ?_ ?_ rfl fun i => ?_
  · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    refine (Nat.mul_le_mul_left _ (m := 1) ?_).trans (mul_one _).le
    compute_degree
  · simp only [derivative_mul, derivative_C, derivative_comp, derivative_sub, derivative_X,
      eval_mul, eval_sub, eval_C, eval_X, eval_comp, mul_zero, zero_mul, zero_add, mul_one,
      zero_sub, sub_zero, Chebyshev.T_derivative_eq_U, eval_intCast, eval_neg]
    have h1 := Chebyshev.U_real_cosh a ((k : ℤ) - 1)
    push_cast at h1 ⊢
    rw [sub_add_cancel, ← hka] at h1
    field_simp
    linear_combination -h1
  · refine Fin.strictMono_cons.2 ⟨fun i => ?_, fun i j hij => ?_⟩
    · have := (Chebyshev.node_mem_Icc (n := k) (i := i + 1)).2
      exact div_pos (mul_pos hk' (by linarith)) hs
    · have h1 := Chebyshev.node_lt (n := k) (i := i + 1) (j := j + 1) (by omega)
        (Nat.succ_lt_succ hij)
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hk') hs
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, h0]
      simp
    · rw [Fin.cons_succ, eval_comp_T k hs.ne' hk'.ne', Fin.val_succ,
        Chebyshev.eval_T_real_node (mem_Iic.2 (by omega))]
      refine le_of_eq ?_
      rw [mul_left_comm, ← mul_pow]
      norm_num

/-- **The bound is attained**: for `3 ≤ k ≤ n` the polynomial `2 T_k (cosh a - z sinh a / k)` has a
zero `μ` of `p - p 0` with `Re μ = 2k sin² (π/k) coth (A/2k)` that is not real. -/
theorem exists_zero_chebyshev (hA : 0 < A) {k : ℕ} (hk : 3 ≤ k) : ∃ μ : ℂ, μ.im ≠ 0
    ∧ aeval μ (C 2 * (T ℝ k).comp
        (C (Real.cosh (A / (2 * k))) - C (Real.sinh (A / (2 * k)) / k) * X))
      = ((2 * Real.cosh (A / 2) : ℝ) : ℂ)
    ∧ μ.re = 2 * k * Real.sin (Real.pi / k) ^ 2 / Real.tanh (A / (2 * k)) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  set a := A / (2 * k) with ha
  have hs := Real.sinh_pos_iff.2 (by positivity : 0 < a)
  have hka : A / 2 = k * a := by rw [ha]; field_simp
  set φ := 2 * Real.pi / k with hφ
  have hsin : 0 < Real.sin φ := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [hφ, div_lt_iff₀ hk', mul_comm]
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    gcongr
    linarith
  refine ⟨⟨k * (1 - Real.cos φ) * (Real.cosh a / Real.sinh a), k * Real.sin φ⟩,
    (mul_pos hk' hsin).ne', ?_, ?_⟩
  · have e : aeval (⟨k * (1 - Real.cos φ) * (Real.cosh a / Real.sinh a), k * Real.sin φ⟩ : ℂ)
        (C (Real.cosh a) - C (Real.sinh a / k) * X) = Complex.cos (φ + a * Complex.I) := by
      rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      simp only [map_sub, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
      apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
        field_simp <;> ring
    rw [map_mul, aeval_C, aeval_comp, e, Chebyshev.aeval_T, Chebyshev.T_complex_cos, mul_add]
    have e1 : ((k : ℤ) : ℂ) * (φ : ℂ) = ((1 : ℕ) : ℂ) * (2 * Real.pi) := by
      rw [hφ]
      push_cast
      field_simp
    have e2 : ((k : ℤ) : ℂ) * ((a : ℂ) * Complex.I) = ((A / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hka]
      push_cast
      ring
    rw [e1, e2, add_comm, Complex.cos_add_nat_mul_two_pi, Complex.cos_mul_I, ← Complex.ofReal_cosh,
      Complex.coe_algebraMap, ← Complex.ofReal_mul]
  · have h1 : φ = 2 * (Real.pi / k) := by rw [hφ]; ring
    rw [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div, mul_div_assoc, h1, Real.cos_two_mul,
      Real.cos_sq']
    ring

end PhysicsMath.Mathematics
