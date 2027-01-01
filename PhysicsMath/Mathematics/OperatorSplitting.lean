module

public import PhysicsMath.Mathematics.DysonSeries
public import PhysicsMath.Mathematics.OneStepMethod

/-!
# A flow as a limit of products of elementary steps

Let `a` and `b` be elements of a Banach algebra and `Y' = (k(x) a + λ m(x) b) Y`, `Y 0 = 1`, on the
interval `[0, ℓ]`. Divide the interval into `N` cells and let `b` and `a` act one after the other on
every cell: the product of the factors `(1 + g a) (1 + λ μ b)`, where `μ` is the integral of `m`
over the cell and `g` is close to the integral of `k`. As `N → ∞` the products converge to the
flow, uniformly for bounded `λ` and uniformly on the interval. Pure mathematics; no physical
assumption is used.

## Main definitions
- `gridIntegral f ℓ N j`: the integral of `f` over the cell `j`
- `splitGenerator a b k m lam`, `splitProduct a b g μ lam j`

## Main results
- `exists_norm_splitProduct_sub_le`: **the distance is at most `C (1/N + |λ - λ'|)`**
- `differentiable_splitProduct`: the products are entire functions of `λ`
-/

@[expose] public section

open MeasureTheory Set

namespace PhysicsMath.Mathematics

/-- The integral of `f` over the cell `j` of a division of `[0, ℓ]` into `N` equal cells. -/
noncomputable def gridIntegral (f : ℝ → ℝ) (ℓ : ℝ) (N j : ℕ) : ℝ :=
  ∫ x in j * (ℓ / N)..(j + 1) * (ℓ / N), f x

/-- The cells fill the interval. -/
theorem sum_gridIntegral {f : ℝ → ℝ} (hf : Continuous f) (ℓ : ℝ) {N : ℕ} (hN : N ≠ 0) :
    ∑ j ∈ Finset.range N, gridIntegral f ℓ N j = ∫ x in 0..ℓ, f x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun j : ℕ => (j : ℝ) * (ℓ / N)) (n := N) fun j _ => hf.intervalIntegrable _ _
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [Nat.cast_zero, zero_mul, mul_div_cancel₀ ℓ hN', Nat.cast_add, Nat.cast_one] at h
  exact h

theorem gridIntegral_pos {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 < f x) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {N : ℕ} (hN : N ≠ 0) (j : ℕ) : 0 < gridIntegral f ℓ N j := by
  have h : 0 < ℓ / N := div_pos hℓ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
  exact intervalIntegral.intervalIntegral_pos_of_pos (hf.intervalIntegrable _ _) h0 (by linarith)

theorem abs_gridIntegral_le {f : ℝ → ℝ} {c : ℝ} (hc : ∀ x, |f x| ≤ c) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (N j : ℕ) : |gridIntegral f ℓ N j| ≤ c * (ℓ / N) := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x _ =>
    (Real.norm_eq_abs _).trans_le (hc x)).trans_eq ?_
  rw [← sub_mul, add_sub_cancel_left, one_mul, abs_of_nonneg (by positivity)]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The coefficient `k(x) a + λ m(x) b`. -/
noncomputable def splitGenerator (a b : 𝔸) (k m : ℝ → ℝ) (lam : ℂ) (x : ℝ) : 𝔸 :=
  (k x : ℂ) • a + (lam * m x) • b

/-- The product of the first `j` factors `(1 + g a) (1 + λ μ b)`. -/
noncomputable def splitProduct (a b : 𝔸) (g μ : ℕ → ℝ) (lam : ℂ) : ℕ → 𝔸
  | 0 => 1
  | j + 1 => (1 + (g j : ℂ) • a) * (1 + (lam * μ j) • b) * splitProduct a b g μ lam j

variable {a b : 𝔸} {k m : ℝ → ℝ}

theorem continuous_splitGenerator (hk : Continuous k) (hm : Continuous m) (lam : ℂ) :
    Continuous (splitGenerator a b k m lam) := by
  unfold splitGenerator
  fun_prop

/-- Every product is a polynomial in `λ`. -/
theorem differentiable_splitProduct (a b : 𝔸) (g μ : ℕ → ℝ) (j : ℕ) :
    Differentiable ℂ fun lam => splitProduct a b g μ lam j := by
  induction j with
  | zero => exact differentiable_const _
  | succ j ih =>
    simp only [splitProduct]
    fun_prop

variable [CompleteSpace 𝔸] [NormOneClass 𝔸]

omit [NormOneClass 𝔸] in
/-- The integral of the coefficient over an interval, applied to a fixed element. -/
private theorem integral_splitGenerator_mul (hk : Continuous k) (hm : Continuous m) (lam : ℂ)
    (T : 𝔸) (x y : ℝ) :
    ∫ t in x..y, ContinuousLinearMap.mul ℝ 𝔸 (splitGenerator a b k m lam t) T
      = (((∫ t in x..y, k t : ℝ) : ℂ) • a + (lam * (∫ t in x..y, m t : ℝ)) • b) * T := by
  have h1 : ∀ r s : ℝ, ((r : ℂ) • a + (lam * s) • b) * T = r • (a * T) + s • (lam • (b * T)) :=
    fun r s => by
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_comm lam, mul_smul, Complex.coe_smul,
        Complex.coe_smul]
  simp only [ContinuousLinearMap.mul_apply', splitGenerator, h1]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const]

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] in
/-- One factor `(1 + g a) (1 + λ' μ b)` differs from one step of Euler with the coefficient
`τ a + λ μ b` by a term of the order `h (h + |λ' - λ|)`. -/
private theorem norm_splitStep_defect_le (a b T : 𝔸) (lam : ℂ) {lam' : ℂ}
    {g τ μ h ℓ c k₀ m₀ R : ℝ} (hh : 0 ≤ h) (hhℓ : h ≤ ℓ) (hc : 0 ≤ c)
    (hg : |g - τ| ≤ c * h ^ 2) (hτ : |τ| ≤ k₀ * h) (hμ : |μ| ≤ m₀ * h) (hlam' : ‖lam'‖ ≤ R) :
    ‖(1 + (g : ℂ) • a) * (1 + (lam' * μ) • b) * T - T - ((τ : ℂ) • a + (lam * μ) • b) * T‖
      ≤ ((c * ‖a‖ + (k₀ + c * ℓ) * ‖a‖ * (R * m₀ * ‖b‖)) * h + m₀ * ‖b‖ * ‖lam' - lam‖) * h
        * ‖T‖ := by
  have h3 : (1 + (g : ℂ) • a) * (1 + (lam' * μ) • b) * T - T - ((τ : ℂ) • a + (lam * μ) • b) * T
      = (((g - τ : ℝ) : ℂ) • a + ((lam' - lam) * μ) • b + ((g : ℂ) * (lam' * μ)) • (a * b))
        * T := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc,
      Complex.ofReal_sub]
    module
  rw [h3]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h6 : |g| ≤ (k₀ + c * ℓ) * h := by
    have h7 := abs_add_le (g - τ) τ
    rw [sub_add_cancel] at h7
    have h8 : c * h ^ 2 ≤ c * ℓ * h := by
      rw [sq, mul_assoc]
      gcongr
    linarith
  have hR : 0 ≤ R := (norm_nonneg _).trans hlam'
  have hμ0 : 0 ≤ m₀ * h := (abs_nonneg _).trans hμ
  have hg0 : 0 ≤ (k₀ + c * ℓ) * h := (abs_nonneg _).trans h6
  calc ‖((g - τ : ℝ) : ℂ) • a + ((lam' - lam) * μ) • b + ((g : ℂ) * (lam' * μ)) • (a * b)‖
      ≤ |g - τ| * ‖a‖ + ‖lam' - lam‖ * |μ| * ‖b‖ + |g| * (‖lam'‖ * |μ|) * (‖a‖ * ‖b‖) := by
        refine (norm_add₃_le).trans ?_
        rw [norm_smul, norm_smul, norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs]
        gcongr
        exact norm_mul_le a b
    _ ≤ c * h ^ 2 * ‖a‖ + ‖lam' - lam‖ * (m₀ * h) * ‖b‖
        + (k₀ + c * ℓ) * h * (R * (m₀ * h)) * (‖a‖ * ‖b‖) := by
        gcongr
    _ = _ := by ring

/-- **The products converge to the flow.** -/
theorem exists_norm_splitProduct_sub_le (a b : 𝔸) (hk : Continuous k) (hm : Continuous m)
    {k₀ m₀ : ℝ} (hk₀ : ∀ x, |k x| ≤ k₀) (hm₀ : ∀ x, |m x| ≤ m₀) {ℓ c R : ℝ} (hℓ : 0 ≤ ℓ)
    (hc : 0 ≤ c) (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ N : ℕ, N ≠ 0 → ∀ g : ℕ → ℝ,
      (∀ j < N, |g j - gridIntegral k ℓ N j| ≤ c * (ℓ / N) ^ 2) →
      ∀ lam lam' : ℂ, ‖lam‖ ≤ R → ‖lam'‖ ≤ R → ∀ j ≤ N,
        ‖splitProduct a b g (gridIntegral m ℓ N) lam' j
          - dysonSeries (splitGenerator a b k m lam) (j * (ℓ / N))‖
            ≤ C * (1 / N + ‖lam' - lam‖) := by
  have hk1 : 0 ≤ k₀ := (abs_nonneg _).trans (hk₀ 0)
  have hm1 : 0 ≤ m₀ := (abs_nonneg _).trans (hm₀ 0)
  set K := k₀ * ‖a‖ + R * m₀ * ‖b‖ with hK
  set c₁ := c * ‖a‖ + (k₀ + c * ℓ) * ‖a‖ * (R * m₀ * ‖b‖) with hc₁
  set E := c₁ * ℓ + 2 * R * m₀ * ‖b‖ with hE
  set M := (c₁ + K ^ 2) * ℓ + m₀ * ‖b‖ with hM
  refine ⟨ℓ * Real.exp (K * ℓ) * M * Real.exp (ℓ * (K + E)), by positivity,
    fun N hN g hg lam lam' hlam hlam' j hj => ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN)
  set h := ℓ / N with hh
  have hh0 : 0 ≤ h := by positivity
  have hhℓ : h ≤ ℓ := div_le_self hℓ hN1
  have hNh : N * h = ℓ := mul_div_cancel₀ _ hN0.ne'
  have hG := continuous_splitGenerator (a := a) (b := b) hk hm lam
  set ε := c₁ * h + m₀ * ‖b‖ * ‖lam' - lam‖ with hε
  have hdiff : ‖lam' - lam‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  have hε0 : 0 ≤ ε := by positivity
  have hεE : ε ≤ E := by
    have h1 := mul_le_mul_of_nonneg_left hhℓ (by positivity : 0 ≤ c₁)
    have h2 := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ m₀ * ‖b‖)
    rw [hε, hE]
    linarith
  have hbound := norm_sub_le_of_one_step (E := 𝔸) (N := N) (h := h) (K := K) (ε := ε)
    (A := fun x => ContinuousLinearMap.mul ℝ 𝔸 (splitGenerator a b k m lam x))
    (Y := dysonSeries (splitGenerator a b k m lam))
    (y := splitProduct a b g (gridIntegral m ℓ N) lam')
    ((ContinuousLinearMap.mul ℝ 𝔸).continuous.comp hG) (hasDerivAt_dysonSeries hG)
    (fun x => (ContinuousLinearMap.opNorm_mul_apply_le ℝ 𝔸 _).trans ?_) hε0 hh0
    (fun i hi => ?_) hj
  · rw [dysonSeries_zero, splitProduct, sub_self, norm_zero, norm_one, zero_add, one_mul, hNh]
      at hbound
    refine hbound.trans ?_
    have h1 : ε + K ^ 2 * h ≤ M * (1 / N + ‖lam' - lam‖) := by
      have h2 : h = ℓ * (1 / N) := by rw [hh, mul_one_div]
      have h3 : 0 ≤ (c₁ + K ^ 2) * ℓ * ‖lam' - lam‖ + m₀ * ‖b‖ * (1 / N) := by positivity
      rw [hε, hM, h2]
      linarith
    calc ℓ * (Real.exp (K * ℓ) * (ε + K ^ 2 * h)) * Real.exp (ℓ * (K + ε))
        ≤ ℓ * (Real.exp (K * ℓ) * (M * (1 / N + ‖lam' - lam‖))) * Real.exp (ℓ * (K + E)) := by
          gcongr
      _ = _ := by ring
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hK]
    gcongr
    exacts [hk₀ x, hm₀ x]
  · rw [splitProduct.eq_2, integral_splitGenerator_mul hk hm, hε, hc₁]
    exact norm_splitStep_defect_le a b _ lam hh0 hhℓ hc (hg i hi)
      (abs_gridIntegral_le hk₀ hℓ N i) (abs_gridIntegral_le hm₀ hℓ N i) hlam'

end PhysicsMath.Mathematics
