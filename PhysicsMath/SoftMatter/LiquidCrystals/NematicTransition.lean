module

public import PhysicsMath.Mathematics.ExpTaylorBound
public import PhysicsMath.SoftMatter.LiquidCrystals.MaierSaupe

/-!
# The nematic transition of Maier and Saupe is of first order

For weak coupling the only equilibrium state is isotropic: the molecules point in all directions.
Above a critical coupling `J_c` it is not an equilibrium state any more, and at `J_c` it coexists
with an ordered state: the order parameter jumps. The reason is the third moment
`⟨P₂³⟩ = 2/35 > 0`: `log ⟨e^{a P₂}⟩ = a²/10 + a³/105 + ⋯`, a cubic term, which magnets do not have.

## Physical assumptions
The free energy of Maier and Saupe, an input (see `MaierSaupe.lean`).

## Main definitions
- `uniaxial a e`: the order parameter `a (3/2) (e eᵀ - 1/3)` with the axis `e`
- `uniaxialMoment a`: `∫_0^1 e^{a P₂(z)} dz = ⟨e^{a P₂}⟩`
- `criticalCoupling`: `J_c`

## Main results
- `criticalCoupling_pos`, `criticalCoupling_lt`: `0 < J_c < 4.6`
- `criticalCoupling_mul_le`: `J_c ≤ a²/(2 log ⟨e^{a P₂}⟩)` for every `a`
- `isMinimizer_isotropic`, `ae_eq_isotropic_of_isMinimizer`: for `J < J_c` the isotropic state is
  the only equilibrium state
- `not_isMinimizer_isotropic`: for `J > J_c` it is not an equilibrium state
- `exists_ordered_isMinimizer_criticalCoupling`: at `J_c` it coexists with an ordered state

The jump of the order parameter and the local stability of the isotropic state are in
`NematicOrder.lean`.

## Not covered
The value of `J_c` (numerically `4.5415` with a jump of the order parameter to `0.429`), the proof
that all equilibrium states are uniaxial (Fatkullin and Slastikov), positional order and dynamics.

## References
- W. Maier, A. Saupe, *Eine einfache molekulare Theorie des nematischen kristallinflüssigen
  Zustandes*, Z. Naturforsch. A **13**, 564 (1958)
- I. Fatkullin, V. Slastikov, *Critical points of the Onsager functional on a sphere*,
  Nonlinearity **18**, 2565 (2005)
-/

@[expose] public section

open Real MeasureTheory Matrix Finset PhysicsMath.Mathematics
open scoped Nat

namespace PhysicsMath.SoftMatter.LiquidCrystals

variable {J a : ℝ} {ρ : Space3 → ℝ} {B : Matrix (Fin 3) (Fin 3) ℝ} {e : Space3}

/-! ### Small mean fields -/

/-- `⟨e^{n·Bn}⟩ ≥ 1` for a traceless matrix `B` (Jensen). -/
theorem logMoment_nonneg (hB : B.trace = 0) : 0 ≤ logMoment B := by
  have hi : Integrable (fun n => 1 + quadraticForm B n) (sphereMeasure 3) :=
    integrable_sphereMeasure_of_continuous (by fun_prop)
  have h : 4 * π ≤ momentIntegral B := by
    have h1 := integral_mono hi (integrable_exp_quadraticForm B)
      fun n => by simpa only [add_comm] using add_one_le_exp (quadraticForm B n)
    rwa [integral_add (integrable_const _) (integrable_sphereMeasure_of_continuous
      (continuous_quadraticForm B)), integral_quadraticForm, hB, mul_zero, add_zero,
      integral_const, sphereMeasure_three_real_univ, smul_eq_mul, mul_one] at h1
  exact log_nonneg ((one_le_div (by positivity)).2 h)

/-- `log ⟨e^{n·Bn}⟩ ≤ tr B²/15 + (tr B²)^{3/2}` for a small order parameter `B`. -/
theorem logMoment_le_of_small (hB : IsOrderParameter B) (h1 : √(frobeniusSq B) ≤ 1) :
    logMoment B ≤ frobeniusSq B / 15 + √(frobeniusSq B) ^ 3 := by
  set s := √(frobeniusSq B) with hs
  have hf : frobeniusSq B = s ^ 2 := (sq_sqrt (frobeniusSq_nonneg _)).symm
  have hq : Integrable (quadraticForm B) (sphereMeasure 3) :=
    integrable_sphereMeasure_of_continuous (continuous_quadraticForm B)
  have hq2 : Integrable (fun n => quadraticForm B n ^ 2) (sphereMeasure 3) :=
    integrable_sphereMeasure_of_continuous (by fun_prop)
  have h01 : Integrable (fun n => 1 + quadraticForm B n) (sphereMeasure 3) :=
    (integrable_const _).add hq
  have h012 : Integrable (fun n => 1 + quadraticForm B n + quadraticForm B n ^ 2 / 2)
      (sphereMeasure 3) := h01.add (hq2.div_const _)
  have h : momentIntegral B ≤ 4 * π * (1 + s ^ 2 / 15 + s ^ 3) := by
    have hle := integral_mono_ae (integrable_exp_quadraticForm B) (h012.add (integrable_const
      (s ^ 3))) (by
        filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
        have hqs := abs_quadraticForm_le B hn
        rw [← hs] at hqs
        have hb := exp_bound (hqs.trans h1) (n := 3) (by norm_num)
        have hsum : ∑ m ∈ range 3, quadraticForm B n ^ m / (m ! : ℝ)
            = 1 + quadraticForm B n + quadraticForm B n ^ 2 / 2 := by
          simp [sum_range_succ]
        rw [hsum] at hb
        have h2 := (le_abs_self _).trans (hb.trans (mul_le_of_le_one_right (by positivity)
          (by norm_num [Nat.factorial])))
        have h3 := pow_le_pow_left₀ (abs_nonneg _) hqs 3
        simp only [Pi.add_apply]
        linarith)
    simp only [Pi.add_apply] at hle
    rw [integral_add h012 (integrable_const _), integral_add h01 (hq2.div_const _),
      integral_add (integrable_const _) hq, integral_div, integral_quadraticForm,
      integral_quadraticForm_sq hB.isSymm, hB.trace_eq_zero, hf] at hle
    simp only [integral_const, sphereMeasure_three_real_univ, smul_eq_mul] at hle
    exact hle.trans_eq (by ring)
  have h2 : momentIntegral B / (4 * π) ≤ 1 + s ^ 2 / 15 + s ^ 3 := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact h
  have h3 := log_le_sub_one_of_pos (div_pos (momentIntegral_pos B) (by positivity : 0 < 4 * π))
  rw [logMoment, hf]
  linarith

/-- For `J < 5` the function `Φ_J` is positive near `B = 0`. -/
theorem landau_pos_of_small (hB : IsOrderParameter B) (h0 : 0 < frobeniusSq B)
    (h1 : √(frobeniusSq B) ≤ 1) (h2 : √(frobeniusSq B) < 1 / (3 * J) - 1 / 15) :
    0 < landau J B := by
  have h := logMoment_le_of_small hB h1
  have h3 := mul_lt_mul_of_pos_left h2 h0
  have h4 : √(frobeniusSq B) ^ 3 = frobeniusSq B * √(frobeniusSq B) := by
    rw [pow_succ, sq_sqrt h0.le]
  have h5 : frobeniusSq B * (1 / (3 * J) - 1 / 15)
      = frobeniusSq B / (3 * J) - frobeniusSq B / 15 := by ring
  rw [landau]
  linarith

/-! ### Uniaxial states -/

/-- The **uniaxial** order parameter `a (3/2) (e eᵀ - 1/3)` with the axis `e`. -/
noncomputable def uniaxial (a : ℝ) (e : Space3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => a * (3 / 2 * (e i * e j - if i = j then 1 / 3 else 0))

/-- `⟨e^{a P₂}⟩ = ∫_0^1 e^{a P₂(z)} dz`. -/
noncomputable def uniaxialMoment (a : ℝ) : ℝ := ∫ z in (0 : ℝ)..1, exp (a * legendreP2 z)

theorem isOrderParameter_uniaxial (he : e ⬝ᵥ e = 1) (a : ℝ) : IsOrderParameter (uniaxial a e) := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, ?_⟩
  · simp only [uniaxial, mul_comm (e j), eq_comm (a := j)]
  · simp only [dotProduct, Fin.sum_univ_three] at he
    simp only [Matrix.trace, Matrix.diag_apply, uniaxial, ite_true, Fin.sum_univ_three]
    linear_combination (3 * a / 2) * he

theorem frobeniusSq_uniaxial (he : e ⬝ᵥ e = 1) (a : ℝ) :
    frobeniusSq (uniaxial a e) = 3 * a ^ 2 / 2 := by
  simp only [dotProduct, Fin.sum_univ_three] at he
  simp only [frobeniusSq, uniaxial, Fin.sum_univ_three, Fin.reduceEq, ite_true, ite_false]
  linear_combination (9 * a ^ 2 / 4) * (e 0 * e 0 + e 1 * e 1 + e 2 * e 2 + 1 / 3) * he

/-- `log ⟨e^{n·Bn}⟩ = log ⟨e^{a P₂}⟩` for a uniaxial `B`. -/
theorem logMoment_uniaxial (he : e ⬝ᵥ e = 1) (a : ℝ) :
    logMoment (uniaxial a e) = log (uniaxialMoment a) := by
  have hc : Continuous fun z => exp (a * legendreP2 z) := by fun_prop
  have h : momentIntegral (uniaxial a e) = 2 * π * ∫ z in (-1 : ℝ)..1, exp (a * legendreP2 z) := by
    rw [momentIntegral, ← integral_sphere_zonal he hc]
    refine integral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    congr 1
    simp only [dotProduct, Fin.sum_univ_three] at he hn
    simp only [quadraticForm, uniaxial, legendreP2, dotProduct, Fin.sum_univ_three,
      Fin.reduceEq, ite_true, ite_false]
    linear_combination (-a / 2) * hn
  have heven : ∫ z in (-1 : ℝ)..0, exp (a * legendreP2 z) = uniaxialMoment a := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      fun z => exp (a * legendreP2 z)
    rw [neg_zero] at h1
    rw [← h1, uniaxialMoment]
    exact intervalIntegral.integral_congr fun z _ => by simp only [legendreP2, neg_sq]
  rw [logMoment, h, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), heven, ← uniaxialMoment]
  congr 1
  field_simp
  ring

theorem landau_uniaxial (J : ℝ) (he : e ⬝ᵥ e = 1) (a : ℝ) :
    landau J (uniaxial a e) = a ^ 2 / (2 * J) - log (uniaxialMoment a) := by
  rw [landau, frobeniusSq_uniaxial he, logMoment_uniaxial he]
  ring

/-- A polynomial in `x²` of degree at most ten integrated over `[0, 1]`. -/
private theorem integral_even_polynomial (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    ∫ x in (0 : ℝ)..1, (c₀ + c₁ * x ^ 2 + c₂ * x ^ 4 + c₃ * x ^ 6 + c₄ * x ^ 8 + c₅ * x ^ 10)
      = c₀ + c₁ / 3 + c₂ / 5 + c₃ / 7 + c₄ / 9 + c₅ / 11 := by
  have hi : ∀ (c : ℝ) (n : ℕ), IntervalIntegrable (fun x : ℝ => c * x ^ n) volume 0 1 :=
    fun c n => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Lower bounds on `⟨e^{a P₂}⟩` from the Taylor polynomials with an even number of terms. -/
theorem integral_taylor_le_uniaxialMoment {n : ℕ} (hn : Even n) (a : ℝ) :
    ∫ z in (0 : ℝ)..1, ∑ k ∈ range n, (a * legendreP2 z) ^ k / k ! ≤ uniaxialMoment a :=
  intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    fun z _ => sum_range_le_exp_of_even hn _

/-- `⟨e^{a P₂}⟩ ≥ 1 + a²/10 + a³/105`, since `⟨P₂⟩ = 0`, `⟨P₂²⟩ = 1/5` and `⟨P₂³⟩ = 2/35`. -/
theorem cubic_le_uniaxialMoment (a : ℝ) : 1 + a ^ 2 / 10 + a ^ 3 / 105 ≤ uniaxialMoment a := by
  refine le_trans (le_of_eq ?_) (integral_taylor_le_uniaxialMoment (n := 4) (by decide) a)
  have h : ∀ z : ℝ, ∑ k ∈ range 4, (a * legendreP2 z) ^ k / (k ! : ℝ)
      = (1 - a / 2 + a ^ 2 / 8 - a ^ 3 / 48) + (3 * a / 2 - 3 * a ^ 2 / 4 + 3 * a ^ 3 / 16) * z ^ 2
        + (9 * a ^ 2 / 8 - 9 * a ^ 3 / 16) * z ^ 4 + (9 * a ^ 3 / 16) * z ^ 6
        + 0 * z ^ 8 + 0 * z ^ 10 := by
    intro z
    simp only [sum_range_succ, sum_range_zero, legendreP2, Nat.factorial]
    push_cast
    ring
  simp only [h]
  rw [integral_even_polynomial]
  ring

/-- `⟨e^{2 P₂}⟩ ≥ 1.547`, from the Taylor polynomial of degree five. -/
private theorem le_uniaxialMoment_two : (1787/1155 : ℝ) ≤ uniaxialMoment 2 := by
  refine le_trans (le_of_eq ?_) (integral_taylor_le_uniaxialMoment (n := 6) (by decide) 2)
  have h : ∀ z : ℝ, ∑ k ∈ range 6, (2 * legendreP2 z) ^ k / (k ! : ℝ)
      = (11/30) + (9/8) * z ^ 2 + (3/2) * z ^ 4 + (9/4) * z ^ 6 + (0) * z ^ 8
        + (81/40) * z ^ 10 := by
    intro z
    simp only [sum_range_succ, sum_range_zero, legendreP2, Nat.factorial]
    push_cast
    ring
  simp only [h]
  rw [integral_even_polynomial]
  norm_num

/-! ### The critical coupling -/

/-- The **critical coupling** `J_c`: the largest `J` for which `Φ_J` is nowhere negative. -/
noncomputable def criticalCoupling : ℝ :=
  sSup {J | 0 < J ∧ ∀ B, IsOrderParameter B → 0 ≤ landau J B}

/-- The third coordinate axis is a unit vector. -/
theorem dotProduct_axis_self : (![0, 0, 1] : Space3) ⬝ᵥ ![0, 0, 1] = 1 := by
  simp [dotProduct, Fin.sum_univ_three]

private theorem landau_nonneg_iff (hJ : 0 < J) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ landau J B ↔ J * (3 * logMoment B) ≤ frobeniusSq B := by
  rw [landau, sub_nonneg, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * J)]
  constructor <;> intro <;> linarith

/-- `Φ_J` decreases with `J`. -/
theorem landau_anti {J' : ℝ} (hJ : 0 < J) (h : J ≤ J') (B : Matrix (Fin 3) (Fin 3) ℝ) :
    landau J' B ≤ landau J B := by
  refine sub_le_sub_right (div_le_div_of_nonneg_left (frobeniusSq_nonneg _) (by positivity) ?_) _
  linarith

/-- At `J = 4.59` the uniaxial state with `a = 2` has `Φ_J < 0`. -/
private theorem landau_uniaxial_two_neg : landau (459 / 100) (uniaxial 2 ![0, 0, 1]) < 0 := by
  rw [landau_uniaxial _ dotProduct_axis_self, sub_neg]
  have h1 : (2 : ℝ) ^ 2 / (2 * (459 / 100)) = 200 / 459 := by norm_num
  have h2 : exp (200 / 459) < 1787 / 1155 := by
    refine (exp_bound' (x := 200 / 459) (by norm_num) (by norm_num) (n := 7)
      (by norm_num)).trans_lt ?_
    norm_num [sum_range_succ, Nat.factorial]
  rw [h1, lt_log_iff_exp_lt (lt_of_lt_of_le (by norm_num) le_uniaxialMoment_two)]
  exact h2.trans_le le_uniaxialMoment_two

/-- The couplings without a negative value of `Φ_J` are bounded by `4.59`. -/
private theorem le_of_forall_landau_nonneg
    (h : ∀ B, IsOrderParameter B → 0 ≤ landau J B) : J ≤ 459 / 100 := by
  by_contra hlt
  have h1 := h _ (isOrderParameter_uniaxial dotProduct_axis_self 2)
  have h2 := landau_anti (by norm_num : (0 : ℝ) < 459 / 100) (not_le.1 hlt).le
    (uniaxial 2 ![0, 0, 1])
  linarith [landau_uniaxial_two_neg]

/-- `log ⟨e^{n·Bn}⟩ ≤ 2 tr B²` for every order parameter. -/
private theorem logMoment_le_two_mul (hB : IsOrderParameter B) :
    logMoment B ≤ 2 * frobeniusSq B := by
  have hf := sq_sqrt (frobeniusSq_nonneg B)
  have h0 := sqrt_nonneg (frobeniusSq B)
  rcases le_total (√(frobeniusSq B)) (1 / 2) with h | h
  · have h1 := logMoment_le_of_small hB (h.trans (by norm_num))
    have h2 : √(frobeniusSq B) ^ 3 ≤ frobeniusSq B := by
      rw [pow_succ, hf]
      exact mul_le_of_le_one_right (frobeniusSq_nonneg _) (h.trans (by norm_num))
    linarith [frobeniusSq_nonneg B]
  · have h1 : logMoment B ≤ √(frobeniusSq B) := by
      simpa [logMoment_zero] using logMoment_le_add B 0
    nlinarith

private theorem couplings_nonempty :
    {J | 0 < J ∧ ∀ B, IsOrderParameter B → 0 ≤ landau J B}.Nonempty := by
  refine ⟨1 / 6, by norm_num, fun B hB => ?_⟩
  rw [landau_nonneg_iff (by norm_num)]
  linarith [logMoment_le_two_mul hB]

private theorem couplings_bddAbove :
    BddAbove {J | 0 < J ∧ ∀ B, IsOrderParameter B → 0 ≤ landau J B} :=
  ⟨459 / 100, fun _ h => le_of_forall_landau_nonneg h.2⟩

theorem criticalCoupling_pos : 0 < criticalCoupling := by
  obtain ⟨J, hJ⟩ := couplings_nonempty
  exact hJ.1.trans_le (le_csSup couplings_bddAbove hJ)

/-- A coupling without a negative value of `Φ_J` is at most `J_c`. -/
theorem le_criticalCoupling (hJ : 0 < J) (h : ∀ B, IsOrderParameter B → 0 ≤ landau J B) :
    J ≤ criticalCoupling :=
  le_csSup couplings_bddAbove ⟨hJ, h⟩

/-- **An explicit bound below five**: `J_c < 4.6`. -/
theorem criticalCoupling_lt : criticalCoupling < 46 / 10 :=
  (csSup_le couplings_nonempty fun _ h => le_of_forall_landau_nonneg h.2).trans_lt (by norm_num)

/-- At `J_c` the function `Φ_J` is still nowhere negative. -/
theorem landau_criticalCoupling_nonneg (hB : IsOrderParameter B) :
    0 ≤ landau criticalCoupling B := by
  rw [landau_nonneg_iff criticalCoupling_pos]
  have h0 := logMoment_nonneg hB.trace_eq_zero
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    simpa using frobeniusSq_nonneg B
  rw [← le_div_iff₀ (by positivity)]
  refine csSup_le couplings_nonempty fun J hJ => ?_
  rw [le_div_iff₀ (by positivity)]
  exact (landau_nonneg_iff hJ.1 B).1 (hJ.2 B hB)

/-- **`J_c ≤ a²/(2 log ⟨e^{a P₂}⟩)`** for every `a`, hence `J_c` is at most the infimum of the right
side, which belongs to the uniaxial states. -/
theorem criticalCoupling_mul_le (a : ℝ) :
    criticalCoupling * (2 * log (uniaxialMoment a)) ≤ a ^ 2 := by
  have h := landau_criticalCoupling_nonneg (isOrderParameter_uniaxial dotProduct_axis_self a)
  have hJ := criticalCoupling_pos
  rw [landau_uniaxial _ dotProduct_axis_self, sub_nonneg,
    le_div_iff₀ (by positivity : (0 : ℝ) < 2 * criticalCoupling)] at h
  linarith

/-! ### The phases -/

/-- For `0 < J ≤ J_c` the isotropic state is an equilibrium state. -/
theorem isMinimizer_isotropic (hJ : 0 < J) (h : J ≤ criticalCoupling) :
    IsMinimizer J isotropic := by
  refine ⟨isOrientationDensity_isotropic, fun σ hσ => ?_⟩
  have hB := (isOrderParameter_orderMatrix hσ).smul (3 * J / 2)
  rw [maierSaupe_isotropic]
  exact ((landau_criticalCoupling_nonneg hB).trans (landau_anti hJ h _)).trans
    (landau_le_maierSaupe hJ.ne' hσ)

/-- An equilibrium state without order is isotropic. -/
theorem IsMinimizer.ae_eq_isotropic_of_orderMatrix_eq_zero (hJ : 0 < J) (h : IsMinimizer J ρ)
    (h0 : orderMatrix ρ = 0) : ρ =ᵐ[sphereMeasure 3] isotropic := by
  have := (h.ae_eq_boltzmann hJ).1
  rwa [h0, smul_zero, boltzmann_zero] at this

/-- **Below the critical coupling the isotropic state is the only equilibrium state.** -/
theorem ae_eq_isotropic_of_isMinimizer (hJ : 0 < J) (hc : J < criticalCoupling)
    (h : IsMinimizer J ρ) : ρ =ᵐ[sphereMeasure 3] isotropic := by
  refine h.ae_eq_isotropic_of_orderMatrix_eq_zero hJ ?_
  set B := (3 * J / 2) • orderMatrix ρ with hBdef
  have hB : IsOrderParameter B := (isOrderParameter_orderMatrix h.isDensity).smul _
  have hle : landau J B ≤ 0 := by
    rw [← (h.ae_eq_boltzmann hJ).2.2, ← maierSaupe_isotropic J]
    exact h.le _ isOrientationDensity_isotropic
  have h0 : frobeniusSq B = 0 := by
    by_contra hne
    have hpos := (frobeniusSq_nonneg B).lt_of_ne' hne
    have h1 := landau_criticalCoupling_nonneg hB
    have h2 : frobeniusSq B / (3 * criticalCoupling) < frobeniusSq B / (3 * J) :=
      div_lt_div_of_pos_left hpos (by positivity) (by linarith)
    simp only [landau] at h1 hle
    linarith
  have h1 := (frobeniusSq_eq_zero).1 h0
  exact (smul_eq_zero.1 h1).resolve_left (by positivity)

/-- **Above the critical coupling the isotropic state is not an equilibrium state.** -/
theorem not_isMinimizer_isotropic (h : criticalCoupling < J) : ¬IsMinimizer J isotropic := by
  intro hmin
  have hJ : 0 < J := criticalCoupling_pos.trans h
  refine h.not_ge (le_criticalCoupling hJ fun B hB => ?_)
  have h1 := hmin.le _ (isOrientationDensity_boltzmann B)
  rw [maierSaupe_isotropic] at h1
  exact h1.trans (maierSaupe_boltzmann_le hJ hB.trace_eq_zero)

end PhysicsMath.SoftMatter.LiquidCrystals
