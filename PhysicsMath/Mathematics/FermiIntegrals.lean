module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.NumberTheory.ZetaValues
public import PhysicsMath.Mathematics.BoseIntegrals

/-!
# The Fermi function and its integrals

`f(x) = 1/(eˣ + 1)` and `w = -f' = eˣ/(eˣ + 1)²`. Pure analysis; no physical assumption is used.

## Main results
- `integral_mul_fermi`: `∫₀^∞ x/(eˣ + 1) dx = π²/12`
- `integral_fermiWeight`, `integral_id_mul_fermiWeight`, `integral_sq_mul_fermiWeight`: the moments
  `1`, `0` and `π²/3` of `w`
- `integrable_of_abs_le_expWeight`: polynomial times `e^{-|x|}` is integrable
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter
open scoped Topology Nat

/-- The **Fermi function** `1/(eˣ + 1)`. -/
noncomputable def fermi (x : ℝ) : ℝ := (exp x + 1)⁻¹

/-- Minus the derivative of the Fermi function, `eˣ/(eˣ + 1)²`. -/
noncomputable def fermiWeight (x : ℝ) : ℝ := exp x / (exp x + 1) ^ 2

theorem continuous_fermi : Continuous fermi :=
  (continuous_exp.add continuous_const).inv₀ fun x => (add_pos (exp_pos x) one_pos).ne'

theorem continuous_fermiWeight : Continuous fermiWeight :=
  continuous_exp.div₀ ((continuous_exp.add continuous_const).pow 2) fun x =>
    pow_ne_zero 2 (add_pos (exp_pos x) one_pos).ne'

theorem fermi_pos (x : ℝ) : 0 < fermi x := by
  unfold fermi
  positivity

theorem fermiWeight_pos (x : ℝ) : 0 < fermiWeight x := by
  unfold fermiWeight
  positivity

theorem fermi_le_one (x : ℝ) : fermi x ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (exp_pos x).le)

theorem fermi_neg (x : ℝ) : fermi (-x) = 1 - fermi x := by
  have h : exp x + 1 ≠ 0 := by positivity
  unfold fermi
  rw [exp_neg]
  field_simp
  ring

theorem fermiWeight_neg (x : ℝ) : fermiWeight (-x) = fermiWeight x := by
  have h : exp x + 1 ≠ 0 := by positivity
  unfold fermiWeight
  rw [exp_neg]
  field_simp
  ring

theorem fermi_le_exp_neg (x : ℝ) : fermi x ≤ exp (-x) := by
  rw [exp_neg]
  exact inv_anti₀ (exp_pos x) (le_add_of_nonneg_right zero_le_one)

theorem fermiWeight_le_exp_neg_abs (x : ℝ) : fermiWeight x ≤ exp (-|x|) := by
  have h : ∀ y : ℝ, fermiWeight y ≤ exp (-y) := by
    intro y
    rw [fermiWeight, exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (exp_pos y),
      one_mul, ← sq]
    exact pow_le_pow_left₀ (exp_pos y).le (le_add_of_nonneg_right zero_le_one) 2
  rcases abs_cases x with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx]
  · exact h x
  · rw [← fermiWeight_neg]
    exact h (-x)

theorem hasDerivAt_fermi (x : ℝ) : HasDerivAt fermi (-fermiWeight x) x := by
  have h := ((hasDerivAt_exp x).add_const 1).inv (by positivity)
  exact h.congr_deriv (by rw [fermiWeight, neg_div])

/-- `(1 + t)ⁿ` grows more slowly than `e^{t/2}`. -/
theorem one_add_pow_le_exp_half {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (1 + t) ^ n ≤ 2 ^ n * n ! * exp (1 / 2) * exp (t / 2) := by
  have h := pow_div_factorial_le_exp (x := (1 + t) / 2) (by positivity) n
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h
  have e : exp ((1 + t) / 2) = exp (1 / 2) * exp (t / 2) := by
    rw [← exp_add]
    ring_nf
  rw [e] at h
  exact h.trans_eq (by ring)

theorem integrable_exp_neg_abs_half : Integrable fun x : ℝ => exp (-(|x| / 2)) := by
  have h : IntegrableOn (fun x : ℝ => exp (-(|x| / 2))) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
      (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
    ring_nf
  have h' : IntegrableOn (fun x : ℝ => exp (-(|x| / 2))) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 0).congr_fun
      (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]
    ring_nf
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h'.union h

theorem integrable_one_add_abs_pow_mul_exp (n : ℕ) :
    Integrable fun x : ℝ => (1 + |x|) ^ n * exp (-|x|) := by
  refine (integrable_exp_neg_abs_half.const_mul (2 ^ n * n ! * exp (1 / 2))).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (one_add_pow_le_exp_half (abs_nonneg x) n)
    (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← exp_add]
  ring_nf

/-- A function bounded by a polynomial times `e^{-|x|}` is integrable. -/
theorem integrable_of_abs_le_expWeight {h : ℝ → ℝ} (hm : AEStronglyMeasurable h) {K : ℝ} {n : ℕ}
    (hb : ∀ x, |h x| ≤ K * ((1 + |x|) ^ n * exp (-|x|))) : Integrable h :=
  ((integrable_one_add_abs_pow_mul_exp n).const_mul K).mono' hm (ae_of_all _ hb)

theorem abs_pow_mul_fermiWeight_le (j : ℕ) (x : ℝ) :
    |x ^ j * fermiWeight x| ≤ (1 + |x|) ^ j * exp (-|x|) := by
  rw [abs_mul, abs_pow, abs_of_pos (fermiWeight_pos x)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) (le_add_of_nonneg_left zero_le_one) j)
    (fermiWeight_le_exp_neg_abs x) (fermiWeight_pos x).le (by positivity)

theorem integrable_pow_mul_fermiWeight (j : ℕ) :
    Integrable fun x => x ^ j * fermiWeight x := by
  refine integrable_of_abs_le_expWeight (K := 1) (n := j)
    ((continuous_id.pow j).mul continuous_fermiWeight).aestronglyMeasurable fun x => ?_
  rw [one_mul]
  exact abs_pow_mul_fermiWeight_le j x

private theorem integrableOn_mul_exp_neg : IntegrableOn (fun x : ℝ => x * exp (-x)) (Ioi 0) := by
  refine (integrable_one_add_abs_pow_mul_exp 1).integrableOn.mono'
    (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) => ?_))
  rw [norm_of_nonneg (mul_nonneg hx.le (exp_pos _).le), pow_one, abs_of_pos hx]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le

theorem integrableOn_mul_fermi : IntegrableOn (fun x : ℝ => x * fermi x) (Ioi 0) := by
  refine integrableOn_mul_exp_neg.mono' (continuous_id.mul continuous_fermi).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) => ?_))
  rw [norm_of_nonneg (mul_nonneg hx.le (fermi_pos x).le)]
  exact mul_le_mul_of_nonneg_left (fermi_le_exp_neg x) hx.le

/-- `∫₀^∞ x/(eˣ + 1) dx = π²/12`. -/
theorem integral_mul_fermi : ∫ x in Ioi (0 : ℝ), x * fermi x = π ^ 2 / 12 := by
  have bose : ∫ x in Ioi (0 : ℝ), x / (exp x - 1) = π ^ 2 / 6 := by
    have h := integral_rpow_div_exp_sub_one (s := 2) one_lt_two
    have e : (2 : ℝ) - 1 = 1 := by norm_num
    have one : Gamma 2 = 1 := by simp
    simp only [e, rpow_one, one, one_mul, rpow_two] at h
    rw [h, hasSum_zeta_two.tsum_eq]
  have integrable : IntegrableOn (fun x : ℝ => x / (exp x - 1)) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [bose]
    positivity
  have double : IntegrableOn (fun x : ℝ => 2 * x / (exp (2 * x) - 1)) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => x / (exp x - 1)) 0 two_pos).2
    rw [mul_zero] at h
    exact h integrable
  have split : ∀ x ∈ Ioi (0 : ℝ),
      x * fermi x = x / (exp x - 1) - 2 * x / (exp (2 * x) - 1) := by
    intro x (hx : 0 < x)
    have h1 : exp x - 1 ≠ 0 := sub_ne_zero.2 (one_lt_exp_iff.2 hx).ne'
    have h2 : exp x + 1 ≠ 0 := by positivity
    have h3 : exp (2 * x) - 1 = (exp x - 1) * (exp x + 1) := by
      rw [two_mul, exp_add]
      ring
    rw [fermi, h3]
    field_simp
    ring
  have scaled : ∫ x in Ioi (0 : ℝ), 2 * x / (exp (2 * x) - 1) = π ^ 2 / 12 := by
    have h := integral_comp_mul_left_Ioi (fun x : ℝ => x / (exp x - 1)) 0 two_pos
    rw [mul_zero, bose] at h
    rw [h, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi split, integral_sub integrable double, bose, scaled]
  ring

/-- The integral of an even function over the line. -/
private theorem integral_eq_two_mul_of_even {h : ℝ → ℝ} (he : ∀ x, h (-x) = h x) :
    ∫ x, h x = 2 * ∫ x in Ioi (0 : ℝ), h x := by
  rw [← integral_comp_abs]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rcases abs_cases x with ⟨hx, -⟩ | ⟨hx, -⟩ <;> simp only [hx, he]

/-- `∫ w = 1`. -/
theorem integral_fermiWeight : ∫ x, fermiWeight x = 1 := by
  have h : ∫ x in Ioi (0 : ℝ), fermiWeight x = 0 - (-fermi 0) := by
    refine integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun x => -fermi x)
      (fun x _ => (hasDerivAt_fermi x).neg.congr_deriv (neg_neg _)) ?_ ?_
    · simpa using (integrable_pow_mul_fermiWeight 0).integrableOn
    · have : Tendsto fermi atTop (𝓝 0) :=
        squeeze_zero (fun x => (fermi_pos x).le) fermi_le_exp_neg tendsto_exp_neg_atTop_nhds_zero
      simpa using this.neg
  have h0 : fermi 0 = 1 / 2 := by
    rw [fermi, exp_zero]
    norm_num
  rw [integral_eq_two_mul_of_even fermiWeight_neg, h, h0]
  ring

/-- `∫ x w = 0`, since `w` is even. -/
theorem integral_id_mul_fermiWeight : ∫ x, x * fermiWeight x = 0 := by
  have h := integral_neg_eq_self (fun x => x * fermiWeight x) volume
  simp only [fermiWeight_neg, neg_mul, integral_neg] at h
  linarith

/-- `∫ x² w = π²/3`. -/
theorem integral_sq_mul_fermiWeight : ∫ x, x ^ 2 * fermiWeight x = π ^ 2 / 3 := by
  have weight : IntegrableOn (fun x => x ^ 2 * fermiWeight x) (Ioi 0) :=
    (integrable_pow_mul_fermiWeight 2).integrableOn
  have cross : IntegrableOn (fun x => 2 * (x * fermi x)) (Ioi 0) :=
    integrableOn_mul_fermi.const_mul 2
  have h : ∫ x in Ioi (0 : ℝ), (x ^ 2 * fermiWeight x - 2 * (x * fermi x))
      = 0 - (-(0 ^ 2 * fermi 0)) := by
    refine integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun x => -(x ^ 2 * fermi x))
      (fun x _ => ?_) (weight.sub cross) ?_
    · exact ((hasDerivAt_pow 2 x).mul (hasDerivAt_fermi x)).neg.congr_deriv (by push_cast; ring)
    · have : Tendsto (fun x => x ^ 2 * fermi x) atTop (𝓝 0) := by
        refine squeeze_zero (fun x => mul_nonneg (sq_nonneg x) (fermi_pos x).le)
          (fun x => mul_le_mul_of_nonneg_left (fermi_le_exp_neg x) (sq_nonneg x))
          (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
      simpa using this.neg
  rw [integral_sub weight cross, integral_const_mul, integral_mul_fermi] at h
  have even : ∀ x : ℝ, (-x) ^ 2 * fermiWeight (-x) = x ^ 2 * fermiWeight x := fun x => by
    rw [neg_sq, fermiWeight_neg]
  rw [integral_eq_two_mul_of_even even]
  linear_combination 2 * h

end PhysicsMath.Mathematics
