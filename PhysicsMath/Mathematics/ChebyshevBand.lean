module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.RingTheory.Coprime.Lemmas
public import PhysicsMath.Mathematics.BandPolynomial

/-!
# Band polynomials without gaps are Chebyshev polynomials

If a band polynomial `p` (`BandPolynomial.lean`) has the value `2` or `-2` at every critical point,
then all gaps are closed and there is a single band. Then `p'²` divides `p² - 4`, and the quotient
is quadratic. This is a differential equation, which Chebyshev's polynomial solves. So `p` is
determined by its degree `k`, `p 0 = 2 cosh (A/2)` and `p' 0 = -2 sinh (A/2)`:

  `p z = 2 T_k (cosh a - z sinh a / k)`, `a = A/2k`,

and the zeros of `p - p 0` are `k (1 - cos φ) coth a ± i k sin φ` with `φ = 2πl/k`.

Pure mathematics; no physical assumption is used.

## Main results
- `eq_C_mul_T_of_ode`: the polynomial solutions of Chebyshev's differential equation
- `IsBandPolynomial.exists_sq_sub_eq`: `p² - 4 = p'² (z - e₀) (z - e₁) / k²`
- `IsBandPolynomial.aeval_eq_chebyshev`: **the polynomial without gaps**
- `IsBandPolynomial.exists_zero_eq`: the zeros of `p - p 0`
- `IsBandPolynomial.le_re_of_closed`: **its complex zeros have `Re z ≥ 2k sin² (π/k) coth (A/2k)`**
-/

@[expose] public section

open Finset Polynomial
open Polynomial.Chebyshev (T U)

namespace PhysicsMath.Mathematics

variable {n : ℕ} {c b : ℝ} {p : ℝ[X]}

/-- **Chebyshev's differential equation** `(1 - x²) f'' - x f' + k² f = 0` has up to a factor only
one polynomial solution of degree at most `k`. -/
theorem eq_C_mul_T_of_ode {f : ℝ[X]} {k : ℕ} (hk : f.natDegree ≤ k)
    (h : (1 - X ^ 2) * f.derivative.derivative - X * f.derivative + C ((k : ℝ) ^ 2) * f = 0) :
    ∃ r : ℝ, f = C r * T ℝ k := by
  have hdeg : (T ℝ k).natDegree = k := by
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hlead : (T ℝ k).coeff k ≠ 0 := by
    have h1 := leadingCoeff_ne_zero.2 (Chebyshev.T_ne_zero ℝ (k : ℤ))
    rwa [leadingCoeff, hdeg] at h1
  have hT := Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (k : ℤ)
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply] at hT
  have hC : C ((k : ℝ) ^ 2) = (((k : ℤ) : ℝ[X])) ^ 2 := by simp
  refine ⟨f.coeff k / (T ℝ k).coeff k, ?_⟩
  set r := f.coeff k / (T ℝ k).coeff k with hr
  set d := f - C r * T ℝ k with hd
  have h1 : (1 - X ^ 2) * d.derivative.derivative - X * d.derivative + C ((k : ℝ) ^ 2) * d
      = 0 := by
    rw [hd]
    simp only [derivative_sub, derivative_C_mul, hC] at h ⊢
    linear_combination h - C r * hT
  have h2 : d.coeff k = 0 := by
    rw [hd, coeff_sub, coeff_C_mul, hr, div_mul_cancel₀ _ hlead, sub_self]
  have h3 : d.natDegree ≤ k :=
    (natDegree_sub_le _ _).trans (max_le hk ((natDegree_C_mul_le _ _).trans hdeg.le))
  refine sub_eq_zero.1 (by_contra fun h0 => ?_)
  rw [← hd] at h0
  have hj : d.natDegree < k := lt_of_le_of_ne h3 fun h4 =>
    leadingCoeff_ne_zero.2 h0 (by rw [leadingCoeff, h4, h2])
  have h4 := congrArg (fun q => q.coeff d.natDegree) h1
  have h5 : d.coeff (d.natDegree + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have e1 : (X ^ 2 * d.derivative.derivative).coeff d.natDegree
      = d.natDegree * (d.natDegree - 1) * d.coeff d.natDegree := by
    rcases hj' : d.natDegree with _ | _ | j
    · simp
    · simp [coeff_X_pow_mul']
    · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative]
      push_cast
      ring
  have e2 : (X * d.derivative).coeff d.natDegree = d.natDegree * d.coeff d.natDegree := by
    rcases hj' : d.natDegree with _ | j
    · simp
    · rw [coeff_X_mul, coeff_derivative]
      push_cast
      ring
  have e3 : (1 * d.derivative.derivative).coeff d.natDegree = 0 := by
    rw [one_mul, coeff_derivative, coeff_derivative, h5]
    simp
  simp only [sub_mul, coeff_add, coeff_sub, coeff_C_mul, e1, e2, e3, coeff_zero] at h4
  have h6 : ((k : ℝ) ^ 2 - (d.natDegree : ℝ) ^ 2) * d.coeff d.natDegree = 0 := by
    linear_combination h4
  have h7 : (d.natDegree : ℝ) < k := by exact_mod_cast hj
  have h8 : (d.natDegree : ℝ) ^ 2 < (k : ℝ) ^ 2 :=
    pow_lt_pow_left₀ h7 (Nat.cast_nonneg _) two_ne_zero
  exact leadingCoeff_ne_zero.2 h0 ((mul_eq_zero.1 h6).resolve_left (by linarith))

/-- **Pell's equation for a polynomial without gaps**: `p² - 4 = p'² (z - e₀) (z - e₁) / k²`. -/
theorem IsBandPolynomial.exists_sq_sub_eq (h : IsBandPolynomial n c b p) (hb : 0 < b)
    (hclosed : ∀ x, p.derivative.eval x = 0 → |p.eval x| = 2) :
    ∃ e₀ e₁ : ℝ, p ^ 2 - C 4 = p.derivative ^ 2
      * (C (((p.natDegree : ℝ) ^ 2)⁻¹) * ((X - C e₀) * (X - C e₁))) := by
  obtain ⟨m, ξ, a, t, hξ⟩ := h.exists_critical hb
  have hd : p.natDegree ≠ 0 := h.natDegree_ne_zero hb
  have hFdeg : (p ^ 2 - C 4).natDegree = 2 * p.natDegree := by rw [natDegree_sub_C, natDegree_pow]
  have hF0 : p ^ 2 - C 4 ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at hFdeg
    omega
  have hF : p ^ 2 - C 4 = (p - C 2) * (p + C 2) := by
    have : (C 4 : ℝ[X]) = C 2 * C 2 := by rw [← C_mul]; norm_num
    rw [this]
    ring
  have hdvd : p.derivative ^ 2 ∣ p ^ 2 - C 4 := by
    rw [hξ.derivative_eq, mul_pow, ← prod_pow, ← C_pow]
    refine (C_mul_dvd (pow_ne_zero 2 hξ.ne_zero)).2 (Fintype.prod_dvd_of_coprime
      (fun i j hij => (pairwise_coprime_X_sub_C hξ.strictMono.injective hij).pow) fun i => ?_)
    rw [← le_rootMultiplicity_iff hF0]
    have h1 := hξ.eval_derivative i
    refine (one_lt_rootMultiplicity_iff_isRoot hF0).2 ⟨?_, ?_⟩
    · have h2 := hclosed _ h1
      rw [IsRoot, eval_sub, eval_pow, eval_C, ← sq_abs, h2]
      norm_num
    · rw [IsRoot, derivative_sub, derivative_C, sub_zero, derivative_pow]
      simp [h1]
  obtain ⟨g, hg⟩ := hdvd
  have hg0 : g ≠ 0 := by rintro rfl; exact hF0 (by rw [hg, mul_zero])
  have hp0 : p.derivative ≠ 0 := by rintro h0; exact hF0 (by rw [hg, h0]; simp)
  have hgs : g.Splits := (hF ▸ h.splits_sub.mul h.splits_add).of_dvd hF0
    ⟨_, hg.trans (mul_comm _ _)⟩
  have hgd : g.natDegree = 2 := by
    rw [hg, natDegree_mul (pow_ne_zero 2 hp0) hg0, natDegree_pow, natDegree_derivative] at hFdeg
    omega
  have hlead : g.leadingCoeff = ((p.natDegree : ℝ) ^ 2)⁻¹ := by
    have h1 : (p ^ 2 - C 4).leadingCoeff = p.leadingCoeff ^ 2 := by
      rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_pow]
      refine degree_C_le.trans_lt ?_
      rw [← natDegree_pos_iff_degree_pos, natDegree_pow]
      omega
    have h2 : p.derivative.leadingCoeff = p.leadingCoeff * p.natDegree := by
      rw [leadingCoeff, natDegree_derivative, coeff_derivative, leadingCoeff]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hd
      rw [hj, Nat.succ_sub_one]
      push_cast
      ring
    have h3 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h0 => hd (by rw [h0, natDegree_zero])
    have h4 : (p.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
    rw [hg, leadingCoeff_mul, leadingCoeff_pow, h2] at h1
    field_simp at h1 ⊢
    linear_combination h1
  obtain ⟨e₀, e₁, he⟩ := Multiset.card_eq_two.1 (hgs.natDegree_eq_card_roots.symm.trans hgd)
  refine ⟨e₀, e₁, ?_⟩
  rw [hg, hgs.eq_prod_roots, hlead, he]
  simp

/-- The affine change of the variable that gives Chebyshev's differential equation. -/
private theorem exists_comp_eq_of_ode (h : IsBandPolynomial n c b p) {k : ℕ} (hkp : p.natDegree = k)
    (hk : (k : ℝ) ≠ 0) {e₀ e₁ : ℝ} (hlt : e₀ < e₁) (h0 : |p.eval e₀| = 2)
    (hode : 2 * p = 2 * p.derivative.derivative * (C (((k : ℝ) ^ 2)⁻¹) * ((X - C e₀) * (X - C e₁)))
      + p.derivative * (C (((k : ℝ) ^ 2)⁻¹) * ((X - C e₀) + (X - C e₁)))) :
    ∃ s w r : ℝ, 0 < w ∧ w < s ∧ |r| = 2 ∧ p.comp (C s - C w * X) = C r * T ℝ k := by
  have hpos := h.pos_of_abs_eval_eq _ h0
  obtain ⟨r, hr⟩ := eq_C_mul_T_of_ode (f := p.comp (C ((e₀ + e₁) / 2) - C ((e₁ - e₀) / 2) * X))
    (k := k) (natDegree_comp_le.trans (by
      rw [hkp]
      refine (Nat.mul_le_mul_left _ (m := 1) ?_).trans (mul_one _).le
      compute_degree)) (funext fun x => by
        have h2 := congrArg (eval ((e₀ + e₁) / 2 - (e₁ - e₀) / 2 * x)) hode
        simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_ofNat] at h2
        simp only [derivative_comp, derivative_sub, derivative_C, derivative_mul, derivative_X,
          eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_comp, eval_pow, eval_one,
          zero_mul, mul_one, zero_sub, zero_add, eval_neg, derivative_neg, Polynomial.eval_zero]
        field_simp at h2 ⊢
        linear_combination h2)
  refine ⟨_, _, r, by linarith, by linarith, ?_, hr⟩
  have h3 := congrArg (eval 1) hr
  rw [eval_comp, eval_mul, eval_C, Chebyshev.T_eval_one, mul_one] at h3
  refine Eq.trans ?_ h0
  rw [← h3]
  congr 2
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  ring

/-- **A band polynomial without gaps is a Chebyshev polynomial** in an affine variable. -/
theorem IsBandPolynomial.exists_comp_eq (h : IsBandPolynomial n c b p) (hb : 0 < b)
    (hclosed : ∀ x, p.derivative.eval x = 0 → |p.eval x| = 2) :
    ∃ s w r : ℝ, 0 < w ∧ w < s ∧ |r| = 2
      ∧ p.comp (C s - C w * X) = C r * T ℝ p.natDegree := by
  obtain ⟨e₀, e₁, he⟩ := h.exists_sq_sub_eq hb hclosed
  have hk : (p.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (h.natDegree_ne_zero hb)
  set k := p.natDegree with hkdef
  have hp0 : p.derivative ≠ 0 := by
    intro h0
    have h1 := h.eval_derivative_zero
    rw [h0, Polynomial.eval_zero] at h1
    linarith
  have hode : 2 * p = 2 * p.derivative.derivative
      * (C (((k : ℝ) ^ 2)⁻¹) * ((X - C e₀) * (X - C e₁)))
      + p.derivative * (C (((k : ℝ) ^ 2)⁻¹) * ((X - C e₀) + (X - C e₁))) := by
    have h1 := congrArg derivative he
    simp only [derivative_sub, derivative_C, derivative_mul, derivative_X, derivative_pow,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, sub_zero, zero_mul, zero_add, one_mul,
      mul_one] at h1
    refine mul_left_cancel₀ hp0 ?_
    have h2 : (C 2 : ℝ[X]) = 2 := map_ofNat C 2
    rw [h2] at h1
    linear_combination h1
  have hval : ∀ e, p.derivative.eval e ^ 2 * (((k : ℝ) ^ 2)⁻¹ * ((e - e₀) * (e - e₁))) = 0 →
      |p.eval e| = 2 := fun e h1 => by
    have h2 := congrArg (eval e) he
    simp only [eval_sub, eval_pow, eval_C, eval_mul, eval_X, h1] at h2
    have h3 : |p.eval e| ^ 2 = 2 ^ 2 := by
      rw [sq_abs]
      linarith
    exact (pow_left_inj₀ (abs_nonneg _) zero_le_two two_ne_zero).1 h3
  have h0 : |p.eval e₀| = 2 := hval e₀ (by rw [sub_self, zero_mul, mul_zero, mul_zero])
  have h1 : |p.eval e₁| = 2 := hval e₁ (by rw [sub_self, mul_zero, mul_zero, mul_zero])
  rcases lt_trichotomy e₀ e₁ with hlt | rfl | hlt
  · exact exists_comp_eq_of_ode h rfl hk hlt h0 hode
  · have h2 := congrArg (eval e₀) hode
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, sub_self, mul_zero, add_zero,
      eval_ofNat] at h2
    rw [(mul_eq_zero.1 h2).resolve_left two_ne_zero, abs_zero] at h0
    norm_num at h0
  · exact exists_comp_eq_of_ode h rfl hk hlt h1 (by linear_combination hode)

/-- **The polynomial without gaps** for `p 0 = 2 cosh (A/2)` and `p' 0 = -2 sinh (A/2)`:
`p z = 2 T_k (cosh a - z sinh a / k)` with `a = A/2k`, where `k` is the degree. -/
theorem IsBandPolynomial.aeval_eq_chebyshev {A : ℝ} (hA : 0 < A)
    (h : IsBandPolynomial n (2 * Real.cosh (A / 2)) (2 * Real.sinh (A / 2)) p)
    (hclosed : ∀ x, p.derivative.eval x = 0 → |p.eval x| = 2) {a : ℝ}
    (ha : a = A / (2 * p.natDegree)) (z : ℂ) :
    aeval z p = 2 * (T ℂ p.natDegree).eval
      ((Real.cosh a : ℂ) - z * (Real.sinh a / p.natDegree : ℝ)) := by
  have hb : 0 < 2 * Real.sinh (A / 2) := mul_pos two_pos (Real.sinh_pos_iff.2 (by linarith))
  have hk0 := h.natDegree_ne_zero hb
  obtain ⟨s, w, r, hw, hsw, hr, hcomp⟩ := h.exists_comp_eq hb hclosed
  set k := p.natDegree
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
  have h1 : 1 < s / w := (one_lt_div hw).2 hsw
  have hcosh := Real.cosh_arcosh h1.le
  have hpos := Real.arcosh_pos h1
  set x := Real.arcosh (s / w)
  have hx : s - w * (s / w) = 0 := by field_simp; ring
  -- the value at zero
  have h2 := congrArg (eval (s / w)) hcomp
  rw [eval_comp, eval_sub, eval_mul, eval_C, eval_C, eval_X, hx, h.eval_zero, eval_mul, eval_C,
    ← hcosh, Chebyshev.T_real_cosh, Int.cast_natCast] at h2
  have hr2 : r = 2 := by
    rcases abs_eq zero_le_two |>.1 hr with h3 | h3
    · exact h3
    · rw [h3] at h2
      have := Real.cosh_pos (A / 2)
      have := Real.cosh_pos (k * x)
      linarith
  rw [hr2] at h2 hcomp
  have hkx : A / 2 = k * x := by
    have h3 := congrArg Real.arcosh (mul_left_cancel₀ two_ne_zero h2)
    rwa [Real.arcosh_cosh (by linarith), Real.arcosh_cosh (by positivity)] at h3
  have hxa : x = a := by
    rw [ha]
    field_simp
    linarith
  -- the derivative at zero
  have h3 := congrArg (fun q => eval (s / w) (derivative q)) hcomp
  simp only [derivative_comp, derivative_sub, derivative_C, derivative_mul, derivative_X,
    eval_mul, eval_sub, eval_X, eval_C, eval_comp, zero_mul, zero_add, mul_one, zero_sub, hx,
    h.eval_derivative_zero, Chebyshev.T_derivative_eq_U, eval_intCast, eval_neg] at h3
  have h4 := Chebyshev.U_real_cosh x ((k : ℤ) - 1)
  have hsinh := Real.sinh_pos_iff.2 hpos
  have hsinh' := Real.sinh_pos_iff.2 (mul_pos hk hpos)
  rw [← hcosh] at h3
  push_cast at h3 h4
  rw [sub_add_cancel] at h4
  have hwk : w * Real.sinh x = k := by
    refine mul_right_cancel₀ hsinh'.ne' ?_
    rw [hkx] at h3
    linear_combination (Real.sinh x / 2) * h3 + k * h4
  have hinv : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  have h5 := congrArg (aeval ((s / w : ℝ) - z * (1 / w : ℝ) : ℂ)) hcomp
  rw [aeval_comp, map_mul, aeval_C, Chebyshev.aeval_T] at h5
  have e1 : aeval ((s / w : ℝ) - z * (1 / w : ℝ) : ℂ) (C s - C w * X) = z := by
    simp only [map_sub, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
    push_cast
    field_simp
    ring
  have e2 : 1 / w = Real.sinh a / k := by
    rw [← hxa, ← hwk]
    field_simp
  rw [e1, ← hcosh, e2, hxa] at h5
  rw [h5]
  simp

/-- `sin² (π/k) ≤ sin² (πl/k)` if `k` does not divide `l`. -/
theorem sin_pi_div_sq_le {k : ℕ} (hk : 0 < k) {l : ℤ} (hl : ¬ (k : ℤ) ∣ l) :
    Real.sin (Real.pi / k) ^ 2 ≤ Real.sin (Real.pi * l / k) ^ 2 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hπ := Real.pi_pos
  have h0 : 0 < l % k := (Int.emod_nonneg l (by omega)).lt_of_ne' fun h =>
    hl (Int.dvd_of_emod_eq_zero h)
  have h1 : l % k < k := Int.emod_lt_of_pos l (by omega)
  have h2 : Real.sin (Real.pi * l / k) ^ 2 = Real.sin (Real.pi * (l % k : ℤ) / k) ^ 2 := by
    have h3 : (l : ℝ) = (l % k : ℤ) + k * (l / k : ℤ) := by
      exact_mod_cast (Int.emod_add_mul_ediv l k).symm
    have h4 : Real.pi * l / k = Real.pi * (l % k : ℤ) / k + (l / k : ℤ) * Real.pi := by
      rw [h3]
      field_simp
    rw [h4, Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm (l / k : ℤ),
      zpow_mul]
    norm_num
  rw [h2]
  have h5 : (1 : ℝ) ≤ (l % k : ℤ) := by exact_mod_cast h0
  have h6 : ((l % k : ℤ) : ℝ) ≤ k - 1 := by
    have : l % k ≤ (k : ℤ) - 1 := by omega
    exact_mod_cast this
  have h7 : 0 ≤ Real.sin (Real.pi / k) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_self hπ.le (by linarith))
  refine pow_le_pow_left₀ h7 ?_ 2
  have h8 : Real.pi / k ≤ Real.pi * (l % k : ℤ) / k := by
    gcongr
    exact le_mul_of_one_le_right hπ.le h5
  have h9 : Real.pi * (l % k : ℤ) / k ≤ Real.pi - Real.pi / k := by
    rw [div_le_iff₀ hk', sub_mul, div_mul_cancel₀ _ hk'.ne']
    nlinarith
  rcases le_total (Real.pi * (l % k : ℤ) / k) (Real.pi / 2) with h10 | h10
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [div_pos hπ hk']) h10 h8
  · rw [← Real.sin_pi_sub (Real.pi * _ / k)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [div_pos hπ hk']) (by linarith)
      (by linarith)

/-- **The zeros of `p - p 0`** for a band polynomial without gaps: they are
`k (1 - cos φ) coth a - i k sin φ` with `φ = 2πl/k` and `a = A/2k`. -/
theorem IsBandPolynomial.exists_zero_eq {A : ℝ} (hA : 0 < A)
    (h : IsBandPolynomial n (2 * Real.cosh (A / 2)) (2 * Real.sinh (A / 2)) p)
    (hclosed : ∀ x, p.derivative.eval x = 0 → |p.eval x| = 2) {z : ℂ}
    (hz : aeval z p = ((2 * Real.cosh (A / 2) : ℝ) : ℂ)) :
    ∃ l : ℤ, z.re = p.natDegree * (1 - Real.cos (2 * Real.pi * l / p.natDegree))
        * (Real.cosh (A / (2 * p.natDegree)) / Real.sinh (A / (2 * p.natDegree)))
      ∧ z.im = -(p.natDegree * Real.sin (2 * Real.pi * l / p.natDegree)) := by
  have hb : 0 < 2 * Real.sinh (A / 2) := mul_pos two_pos (Real.sinh_pos_iff.2 (by linarith))
  have hk0 := Nat.pos_of_ne_zero (h.natDegree_ne_zero hb)
  have hval := h.aeval_eq_chebyshev hA hclosed rfl z
  set k := p.natDegree
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  set a := A / (2 * k) with ha
  have hs : 0 < Real.sinh a := Real.sinh_pos_iff.2 (by positivity)
  obtain ⟨θ, hθ⟩ := Complex.cos_surjective
    ((Real.cosh a : ℂ) - z * (Real.sinh a / k : ℝ))
  rw [hz, ← hθ, Chebyshev.T_complex_cos] at hval
  have h1 : Complex.cos ((k : ℤ) * θ) = Complex.cos ((k * a : ℝ) * Complex.I) := by
    have e : A / 2 = k * a := by rw [ha]; field_simp
    rw [Complex.cos_mul_I, ← Complex.ofReal_cosh, ← e]
    push_cast at hval ⊢
    linear_combination -hval / 2
  obtain ⟨l, hl⟩ : ∃ l : ℤ, Complex.cos θ
      = Complex.cos ((2 * Real.pi * l / k : ℝ) - (a : ℂ) * Complex.I) := by
    have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0.ne'
    obtain ⟨l, hl | hl⟩ := Complex.cos_eq_cos_iff.1 h1
    · refine ⟨l, ?_⟩
      rw [← Complex.cos_neg θ]
      congr 1
      refine mul_left_cancel₀ hkc ?_
      push_cast at hl ⊢
      field_simp
      linear_combination hl
    · refine ⟨l, ?_⟩
      congr 1
      refine mul_left_cancel₀ hkc ?_
      push_cast at hl ⊢
      field_simp
      linear_combination hl
  refine ⟨l, ?_⟩
  set φ := 2 * Real.pi * l / k with hφ
  rw [hl, Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh] at hθ
  have hre := congrArg Complex.re hθ
  have him' := congrArg Complex.im hθ
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, sub_zero, add_zero, zero_add, mul_one, zero_sub] at hre him'
  constructor
  · field_simp at hre ⊢
    linear_combination hre
  · field_simp at him'
    linear_combination him'

/-- **The complex zeros of `p - p 0` for a polynomial without gaps**:
`z = k (1 - cos φ) coth a ± i k sin φ` with `φ = 2πl/k`. So there are some only for `k ≥ 3`, and the
smallest real part belongs to `l = 1`. -/
theorem IsBandPolynomial.le_re_of_closed {A : ℝ} (hA : 0 < A)
    (h : IsBandPolynomial n (2 * Real.cosh (A / 2)) (2 * Real.sinh (A / 2)) p)
    (hclosed : ∀ x, p.derivative.eval x = 0 → |p.eval x| = 2) {z : ℂ}
    (hz : aeval z p = ((2 * Real.cosh (A / 2) : ℝ) : ℂ)) (him : z.im ≠ 0) :
    3 ≤ p.natDegree ∧ |z.im| ≤ p.natDegree
      ∧ 2 * p.natDegree * Real.sin (Real.pi / p.natDegree) ^ 2
        / Real.tanh (A / (2 * p.natDegree)) ≤ z.re := by
  have hb : 0 < 2 * Real.sinh (A / 2) := mul_pos two_pos (Real.sinh_pos_iff.2 (by linarith))
  have hk0 := Nat.pos_of_ne_zero (h.natDegree_ne_zero hb)
  obtain ⟨l, e1, e2⟩ := h.exists_zero_eq hA hclosed hz
  set k := p.natDegree
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  set a := A / (2 * k) with ha
  have hs : 0 < Real.sinh a := Real.sinh_pos_iff.2 (by positivity)
  set φ := 2 * Real.pi * l / k with hφ
  have hdvd : ¬ (k : ℤ) ∣ 2 * l := fun ⟨t, ht⟩ => him (by
    have h2 : φ = t * Real.pi := by
      have h3 : (2 * l : ℝ) = k * t := by exact_mod_cast ht
      rw [hφ]
      field_simp
      linear_combination h3
    rw [e2, h2, Real.sin_int_mul_pi, mul_zero, neg_zero])
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h3
    have h4 : k = 1 ∨ k = 2 := by omega
    rcases h4 with h4 | h4 <;> rw [h4] at hdvd <;> exact hdvd (by simp)
  · rw [e2, abs_neg, abs_mul, abs_of_pos hk]
    exact mul_le_of_le_one_right hk.le (Real.abs_sin_le_one _)
  · have h3 := sin_pi_div_sq_le hk0 fun h => hdvd (h.mul_left 2)
    have h4 : 1 - Real.cos φ = 2 * Real.sin (Real.pi * l / k) ^ 2 := by
      have : φ = 2 * (Real.pi * l / k) := by rw [hφ]; ring
      rw [this, Real.cos_two_mul, Real.cos_sq']
      ring
    rw [e1, h4, Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div, mul_div_assoc,
      show (k : ℝ) * (2 * Real.sin (Real.pi * l / k) ^ 2) = 2 * k * Real.sin (Real.pi * l / k) ^ 2
        by ring]
    have := Real.cosh_pos a
    gcongr

end PhysicsMath.Mathematics
