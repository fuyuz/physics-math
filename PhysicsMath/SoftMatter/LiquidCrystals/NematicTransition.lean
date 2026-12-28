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
- `exists_order_gap`: the order parameter of an ordered equilibrium state is bounded below by a
  positive constant, uniformly in `J ≥ J_c`
- `nonneg_of_small_order`: for `J < 5` the isotropic state has a lower free energy than all states
  with a small order parameter
- `exists_small_order_neg`: for `J ≥ 5` it is not a local minimum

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
      = (11/30) + (9/8) * z ^ 2 + (3/2) * z ^ 4 + (9/4) * z ^ 6 + (0) * z ^ 8 + (81/40) * z ^ 10 := by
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

private theorem axis_dotProduct : (![0, 0, 1] : Space3) ⬝ᵥ ![0, 0, 1] = 1 := by
  simp [dotProduct, Fin.sum_univ_three]

private theorem landau_nonneg_iff (hJ : 0 < J) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ landau J B ↔ J * (3 * logMoment B) ≤ frobeniusSq B := by
  rw [landau, sub_nonneg, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * J)]
  constructor <;> intro <;> linarith

/-- `Φ_J` decreases with `J`. -/
private theorem landau_anti {J' : ℝ} (hJ : 0 < J) (h : J ≤ J') (B : Matrix (Fin 3) (Fin 3) ℝ) :
    landau J' B ≤ landau J B := by
  refine sub_le_sub_right (div_le_div_of_nonneg_left (frobeniusSq_nonneg _) (by positivity) ?_) _
  linarith

/-- At `J = 4.59` the uniaxial state with `a = 2` has `Φ_J < 0`. -/
private theorem landau_uniaxial_two_neg : landau (459 / 100) (uniaxial 2 ![0, 0, 1]) < 0 := by
  rw [landau_uniaxial _ axis_dotProduct, sub_neg]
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
  have h1 := h _ (isOrderParameter_uniaxial axis_dotProduct 2)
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
  have h := landau_criticalCoupling_nonneg (isOrderParameter_uniaxial axis_dotProduct a)
  have hJ := criticalCoupling_pos
  rw [landau_uniaxial _ axis_dotProduct, sub_nonneg,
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
  refine h.not_ge (le_csSup couplings_bddAbove ⟨hJ, fun B hB => ?_⟩)
  have h1 := hmin.le _ (isOrientationDensity_boltzmann B)
  rw [maierSaupe_isotropic] at h1
  exact h1.trans (maierSaupe_boltzmann_le hJ hB.trace_eq_zero)

/-! ### The jump of the order parameter -/

/-- The smallest norm that a mean field with `Φ_J ≤ 0` can have for `J ≤ J₁ < 5`. -/
private theorem gap_le_sqrt {J₁ : ℝ} (hJ : 0 < J) (h : J ≤ J₁) (hB : IsOrderParameter B)
    (h0 : 0 < frobeniusSq B) (hl : landau J B ≤ 0) :
    min 1 (1 / (3 * J₁) - 1 / 15) ≤ √(frobeniusSq B) := by
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  have h1 : 1 / (3 * J₁) ≤ 1 / (3 * J) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hl.not_gt (landau_pos_of_small hB h0 hlt.1.le (hlt.2.trans_le (by linarith)))

private theorem gap_pos {J₁ : ℝ} (hJ : 0 < J₁) (h : J₁ < 5) :
    0 < min 1 (1 / (3 * J₁) - 1 / 15) := by
  refine lt_min one_pos (sub_pos.2 ?_)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- **At the critical coupling an ordered state coexists with the isotropic one.** -/
theorem exists_ordered_isMinimizer_criticalCoupling :
    ∃ ρ, IsMinimizer criticalCoupling ρ ∧ orderMatrix ρ ≠ 0 := by
  set Jc := criticalCoupling with hJc
  have hc : 0 < Jc := criticalCoupling_pos
  have hc5 : Jc < 46 / 10 := criticalCoupling_lt
  set J₁ : ℝ := 48 / 10 with hJ₁
  set δ := min 1 (1 / (3 * J₁) - 1 / 15) with hδ
  have hδ0 : 0 < δ := gap_pos (by norm_num [hJ₁]) (by norm_num [hJ₁])
  set K := {B | IsOrderParameter B ∧ δ ^ 2 ≤ frobeniusSq B ∧ frobeniusSq B ≤ (3 * J₁) ^ 2}
    with hK
  -- a mean field with `Φ_J < 0` for `J` slightly above `J_c` lies in `K`
  have hneg : ∀ J, Jc < J → J ≤ J₁ → ∃ B ∈ K, landau J B < 0 := by
    intro J h1 h2
    have hJ : 0 < J := hc.trans h1
    have : ¬∀ B, IsOrderParameter B → 0 ≤ landau J B := fun h =>
      h1.not_ge (le_csSup couplings_bddAbove ⟨hJ, h⟩)
    push Not at this
    obtain ⟨B, hB, hl⟩ := this
    have h0 : 0 < frobeniusSq B := by
      refine (frobeniusSq_nonneg B).lt_of_ne fun h => ?_
      rw [(frobeniusSq_eq_zero).1 h.symm, landau, logMoment_zero,
        (frobeniusSq_eq_zero).2 rfl, zero_div, sub_zero] at hl
      exact lt_irrefl 0 hl
    have hsq := sq_sqrt h0.le
    have hgap := gap_le_sqrt hJ h2 hB h0 hl.le
    refine ⟨B, ⟨hB, ?_, ?_⟩, hl⟩
    · rw [← hsq]
      exact pow_le_pow_left₀ hδ0.le hgap 2
    · have h3 : logMoment B ≤ √(frobeniusSq B) := by
        simpa [logMoment_zero] using logMoment_le_add B 0
      rw [landau, sub_neg, div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * J)] at hl
      have h4 : frobeniusSq B < √(frobeniusSq B) * (3 * J₁) :=
        hl.trans_le (mul_le_mul h3 (by linarith) (by positivity) (sqrt_nonneg _))
      have h5 : √(frobeniusSq B) < 3 * J₁ := by
        refine lt_of_mul_lt_mul_left ?_ (sqrt_nonneg (frobeniusSq B))
        rwa [mul_self_sqrt h0.le]
      rw [← hsq]
      exact pow_le_pow_left₀ (sqrt_nonneg _) h5.le 2
  have hJ₁c : Jc < J₁ := by rw [hJ₁]; linarith
  obtain ⟨B₀, hB₀, -⟩ := hneg J₁ hJ₁c le_rfl
  obtain ⟨B, hB, hmin⟩ := (isCompact_orderParameters (δ ^ 2) ((3 * J₁) ^ 2)).exists_isMinOn
    ⟨B₀, hB₀⟩ (continuous_landau Jc).continuousOn
  -- its value at `J_c` is zero
  have hle : landau Jc B ≤ 0 := by
    have hlim : Filter.Tendsto
        (fun J => (3 * J₁) ^ 2 / (3 * Jc) - (3 * J₁) ^ 2 / (3 * J)) (nhdsWithin Jc (Set.Ioi Jc))
        (nhds 0) := by
      have h : ContinuousAt (fun J => (3 * J₁) ^ 2 / (3 * Jc) - (3 * J₁) ^ 2 / (3 * J)) Jc :=
        continuousAt_const.sub (continuousAt_const.div (by fun_prop) (by positivity))
      have h1 := h.tendsto
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hJ₁c] with J hJ
    obtain ⟨C, hC, hl⟩ := hneg J hJ.1 hJ.2.le
    have h1 : landau Jc B ≤ landau Jc C := hmin hC
    have h2 : frobeniusSq C / (3 * Jc) - frobeniusSq C / (3 * J)
        ≤ (3 * J₁) ^ 2 / (3 * Jc) - (3 * J₁) ^ 2 / (3 * J) := by
      have h3 : 1 / (3 * J) ≤ 1 / (3 * Jc) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [hJ.1])
      have h4 := mul_le_mul_of_nonneg_right hC.2.2 (sub_nonneg.2 h3)
      simpa only [mul_sub, mul_one_div] using h4
    simp only [landau] at h1 hl ⊢
    linarith
  have hglob : ∀ C, IsOrderParameter C → landau Jc B ≤ landau Jc C := fun C hC =>
    hle.trans (landau_criticalCoupling_nonneg hC)
  obtain ⟨hρ, -, hself⟩ := isMinimizer_boltzmann hc hB.1 hglob
  refine ⟨_, hρ, fun h0 => ?_⟩
  rw [h0, smul_zero] at hself
  have h1 := hB.2.1
  rw [hself, (frobeniusSq_eq_zero).2 rfl] at h1
  exact (pow_pos hδ0 2).not_ge h1

/-- **The order parameter jumps**: there is `c > 0` such that for every `J ≥ J_c` every equilibrium
state other than the isotropic one has `tr M² ≥ c`. -/
theorem exists_order_gap :
    ∃ c > 0, ∀ J, criticalCoupling ≤ J → ∀ ρ, IsMinimizer J ρ →
      ¬ρ =ᵐ[sphereMeasure 3] isotropic → c ≤ frobeniusSq (orderMatrix ρ) := by
  set Jc := criticalCoupling with hJc
  have hc : 0 < Jc := criticalCoupling_pos
  have hc5 : Jc < 46 / 10 := criticalCoupling_lt
  set J₁ : ℝ := 48 / 10 with hJ₁
  have hJ₁c : Jc < J₁ := by rw [hJ₁]; linarith
  set δ := min 1 (1 / (3 * J₁) - 1 / 15) with hδ
  have hδ0 : 0 < δ := gap_pos (by norm_num [hJ₁]) (by norm_num [hJ₁])
  obtain ⟨ρ₀, hρ₀, hM₀⟩ := exists_ordered_isMinimizer_criticalCoupling
  rw [← hJc] at hρ₀
  have hM₀pos : 0 < frobeniusSq (orderMatrix ρ₀) :=
    (frobeniusSq_nonneg _).lt_of_ne' fun h => hM₀ ((frobeniusSq_eq_zero).1 h)
  set c₁ := 4 * δ ^ 2 / (9 * J₁ ^ 2) with hc₁
  set c₂ := (1 - Jc / J₁) * frobeniusSq (orderMatrix ρ₀) with hc₂
  have h₂ : 0 < c₂ := mul_pos (sub_pos.2 ((div_lt_one (by norm_num [hJ₁])).2 hJ₁c)) hM₀pos
  refine ⟨min c₁ c₂, lt_min (by positivity) h₂, fun J hJ ρ h hiso => ?_⟩
  have hJ0 : 0 < J := hc.trans_le hJ
  rcases le_total J J₁ with hJle | hJle
  · -- close to `J_c` a mean field with `Φ_J ≤ 0` cannot be small
    refine (min_le_left _ _).trans ?_
    set B := (3 * J / 2) • orderMatrix ρ with hBdef
    have hB : IsOrderParameter B := (isOrderParameter_orderMatrix h.isDensity).smul _
    have h0 : 0 < frobeniusSq B := by
      refine (frobeniusSq_nonneg B).lt_of_ne fun h0 => hiso ?_
      refine h.ae_eq_isotropic_of_orderMatrix_eq_zero hJ0 ?_
      exact (smul_eq_zero.1 ((frobeniusSq_eq_zero).1 h0.symm)).resolve_left (by positivity)
    have hl : landau J B ≤ 0 := by
      rw [← (h.ae_eq_boltzmann hJ0).2.2, ← maierSaupe_isotropic J]
      exact h.le _ isOrientationDensity_isotropic
    have h1 := pow_le_pow_left₀ hδ0.le (gap_le_sqrt hJ0 hJle hB h0 hl) 2
    rw [sq_sqrt h0.le, hBdef, frobeniusSq_smul] at h1
    have h2 : (3 * J / 2) ^ 2 ≤ (3 * J₁ / 2) ^ 2 := by gcongr
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (frobeniusSq_nonneg _))
    have h4 : (3 * J₁ / 2) ^ 2 * frobeniusSq (orderMatrix ρ)
        = frobeniusSq (orderMatrix ρ) * (9 * J₁ ^ 2) / 4 := by ring
    rw [h4, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm] at h3
    rw [hc₁, div_le_iff₀ (by norm_num [hJ₁] : (0 : ℝ) < 9 * J₁ ^ 2)]
    exact h3
  · -- far from `J_c` the energy of the ordered state at `J_c` is already too low
    refine (min_le_right _ _).trans ?_
    have h1 := h.le _ hρ₀.isDensity
    rw [maierSaupe_eq_orderMatrix J h.isDensity,
      maierSaupe_eq_orderMatrix J hρ₀.isDensity] at h1
    have h2 : alignmentCost ρ₀ - 3 * Jc / 4 * frobeniusSq (orderMatrix ρ₀) ≤ 0 := by
      rw [← maierSaupe_eq_orderMatrix Jc hρ₀.isDensity, ← maierSaupe_isotropic Jc]
      exact hρ₀.le _ isOrientationDensity_isotropic
    have h3 := alignmentCost_nonneg h.isDensity
    have h4 : (J - Jc) * frobeniusSq (orderMatrix ρ₀) ≤ J * frobeniusSq (orderMatrix ρ) := by
      linarith
    have h5 : J * c₂ ≤ (J - Jc) * frobeniusSq (orderMatrix ρ₀) := by
      have h6 : J * (1 - Jc / J₁) ≤ J - Jc := by
        have h7 : Jc ≤ J * (Jc / J₁) := by
          rw [mul_div_assoc', le_div_iff₀ (by norm_num [hJ₁]), mul_comm J]
          exact mul_le_mul_of_nonneg_left hJle hc.le
        linarith
      rw [hc₂, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h6 hM₀pos.le
    exact le_of_mul_le_mul_left (h5.trans h4) hJ0

/-! ### Local stability of the isotropic state -/

/-- **The isotropic state is a local minimum for `J < 5`**: every state with a small order
parameter has at least its free energy, with equality only for the isotropic state. -/
theorem nonneg_of_small_order (hJ : 0 < J) (h5 : J < 5) :
    ∃ δ > 0, ∀ ρ, IsOrientationDensity ρ → frobeniusSq (orderMatrix ρ) < δ →
      maierSaupe J isotropic ≤ maierSaupe J ρ ∧
        (maierSaupe J ρ = maierSaupe J isotropic → ρ =ᵐ[sphereMeasure 3] isotropic) := by
  have hg := gap_pos hJ h5
  set g := min 1 (1 / (3 * J) - 1 / 15) with hgdef
  refine ⟨(g / (3 * J / 2)) ^ 2, by positivity, fun ρ hρ hsmall => ?_⟩
  rw [maierSaupe_isotropic]
  rcases eq_or_ne (orderMatrix ρ) 0 with h0 | h0
  · rw [maierSaupe_eq_orderMatrix J hρ, h0, (frobeniusSq_eq_zero).2 rfl, mul_zero, sub_zero]
    exact ⟨alignmentCost_nonneg hρ, ae_eq_isotropic_of_alignmentCost_eq_zero hρ⟩
  set B := (3 * J / 2) • orderMatrix ρ with hBdef
  have hB : IsOrderParameter B := (isOrderParameter_orderMatrix hρ).smul _
  have hpos : 0 < frobeniusSq B := by
    refine (frobeniusSq_nonneg B).lt_of_ne fun h => h0 ?_
    exact (smul_eq_zero.1 ((frobeniusSq_eq_zero).1 h.symm)).resolve_left (by positivity)
  have hs : √(frobeniusSq B) < g := by
    rw [sqrt_lt' hg, hBdef, frobeniusSq_smul]
    rw [div_pow, lt_div_iff₀ (by positivity), mul_comm] at hsmall
    exact hsmall
  have hs' := lt_min_iff.1 hs
  have h := (landau_pos_of_small hB hpos hs'.1.le hs'.2).trans_le
    (landau_le_maierSaupe hJ.ne' hρ)
  exact ⟨h.le, fun heq => absurd heq h.ne'⟩

/-- A small order parameter costs little entropy and conversely: `tr M² ≤ 72 ∫ ρ log (4πρ)`. -/
theorem frobeniusSq_orderMatrix_le (h : IsOrientationDensity ρ) :
    frobeniusSq (orderMatrix ρ) ≤ 72 * alignmentCost ρ := by
  set I := ∫ n, |ρ n - isotropic n| ∂sphereMeasure 3 with hI
  have hentry : ∀ i j, |orderMatrix ρ i j| ≤ 2 * I := by
    intro i j
    have hu := isOrientationDensity_isotropic
    have hc : Continuous fun n : Space3 => n i * n j - if i = j then (1 : ℝ) / 3 else 0 := by
      fun_prop
    have h0 : orderMatrix isotropic i j = 0 := by rw [orderMatrix_isotropic, Matrix.zero_apply]
    have hsub : orderMatrix ρ i j = ∫ n, (ρ n - isotropic n)
        * (n i * n j - if i = j then 1 / 3 else 0) ∂sphereMeasure 3 := by
      simp only [sub_mul]
      rw [integral_sub (h.integrable_mul hc) (hu.integrable_mul hc)]
      change _ = orderMatrix ρ i j - orderMatrix isotropic i j
      rw [h0, sub_zero]
    rw [hsub, hI, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((h.integrable.sub hu.integrable).abs.const_mul 2) ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have hsq : ∀ k, |n k| ≤ 1 := by
      intro k
      have h1 : n k ^ 2 ≤ 1 := by
        have h2 : ∑ l, n l ^ 2 = 1 := by simpa only [dotProduct, sq] using hn
        exact h2 ▸ Finset.single_le_sum (f := fun l => n l ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ k)
      exact abs_le_of_sq_le_sq (by rwa [one_pow]) zero_le_one
    have h2 : |n i * n j - if i = j then 1 / 3 else 0| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      have h3 : |n i * n j| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (hsq i) (hsq j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h4 : |if i = j then (1 : ℝ) / 3 else 0| ≤ 1 := by split_ifs <;> norm_num
      linarith
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hI2 := sq_integral_abs_sub_isotropic_le h
  rw [← hI] at hI2
  have h1 : ∀ i j, orderMatrix ρ i j ^ 2 ≤ 8 * alignmentCost ρ := by
    intro i j
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
    rw [sq_abs, mul_pow] at h2
    linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The isotropic state is not a local minimum for `J ≥ 5`**: there are states with an
arbitrarily small order parameter and a lower free energy. -/
theorem exists_small_order_neg (h5 : 5 ≤ J) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ, IsOrientationDensity ρ ∧ frobeniusSq (orderMatrix ρ) < δ ∧
      maierSaupe J ρ < maierSaupe J isotropic := by
  have hJ : 0 < J := by linarith
  -- a small uniaxial mean field
  set a := min (1 / 2) (δ / 200) with ha
  have ha0 : 0 < a := lt_min (by norm_num) (by positivity)
  have ha2 : a ≤ 1 / 2 := min_le_left _ _
  have had : a ≤ δ / 200 := min_le_right _ _
  set B := uniaxial a ![0, 0, 1] with hBdef
  have hB : IsOrderParameter B := isOrderParameter_uniaxial axis_dotProduct a
  have hneg : landau J B < 0 := by
    refine (landau_anti (by norm_num : (0 : ℝ) < 5) h5 B).trans_lt ?_
    rw [hBdef, landau_uniaxial _ axis_dotProduct, sub_neg]
    set y := a ^ 2 / 10 + a ^ 3 / 105 with hy
    have hy0 : 0 < y := by positivity
    have h1 : 1 + y ≤ uniaxialMoment a := by
      rw [hy, ← add_assoc]
      exact cubic_le_uniaxialMoment a
    have h2 : a ^ 2 / (2 * 5) < 1 - (1 + y)⁻¹ := by
      have h3 : 1 - (1 + y)⁻¹ = y / (1 + y) := by
        have : (1 + y) ≠ 0 := by positivity
        field_simp
        ring
      rw [h3, lt_div_iff₀ (by positivity)]
      have h4 : y / 10 < a / 105 := by
        have h5 : a ^ 2 ≤ a / 2 := by nlinarith
        have h6 : a ^ 3 ≤ a / 4 := by nlinarith
        rw [hy]
        linarith
      have h7 := mul_lt_mul_of_pos_left h4 (pow_pos ha0 2)
      have h8 : a ^ 2 * (a / 105) = a ^ 3 / 105 := by ring
      rw [hy] at h7 ⊢
      linarith
    exact h2.trans_le ((one_sub_inv_le_log_of_pos (by positivity)).trans
      (log_le_log (by positivity) h1))
  have hρ := isOrientationDensity_boltzmann B
  refine ⟨_, hρ, ?_, ?_⟩
  swap
  · rw [maierSaupe_isotropic]
    exact (maierSaupe_boltzmann_le hJ hB.trace_eq_zero).trans_lt hneg
  -- its order parameter is small since it costs little entropy
  have hs : √(frobeniusSq B) ≤ 2 * a := by
    rw [sqrt_le_iff, hBdef, frobeniusSq_uniaxial axis_dotProduct]
    exact ⟨by positivity, by nlinarith⟩
  have hcost : alignmentCost (boltzmann B) ≤ √(frobeniusSq B) := by
    have hpt : ∀ᵐ n ∂sphereMeasure 3, boltzmann B n * log (4 * π * boltzmann B n)
        ≤ boltzmann B n * √(frobeniusSq B) := by
      filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
      refine mul_le_mul_of_nonneg_left ?_ (boltzmann_pos B n).le
      have h1 : log (4 * π * boltzmann B n) = quadraticForm B n - logMoment B := by
        have hZ := momentIntegral_pos B
        rw [boltzmann, logMoment, mul_div_assoc', log_div (by positivity) hZ.ne',
          log_mul (by positivity) (exp_ne_zero _), log_exp, log_div hZ.ne' (by positivity)]
        ring
      rw [h1]
      linarith [(le_abs_self _).trans (abs_quadraticForm_le B hn),
        logMoment_nonneg hB.trace_eq_zero]
    have h := integral_mono_ae hρ.integrable_alignmentCost (hρ.integrable.mul_const _) hpt
    rwa [integral_mul_const, hρ.integral_eq_one, one_mul] at h
  have h := frobeniusSq_orderMatrix_le hρ
  linarith

end PhysicsMath.SoftMatter.LiquidCrystals
