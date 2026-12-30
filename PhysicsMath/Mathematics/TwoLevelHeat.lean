module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.PSeriesComplex
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import PhysicsMath.Mathematics.FermiMellin

/-!
# Sums of two-level heat capacities over a geometric sequence of gaps

`g(x) = x² eˣ/(eˣ + 1)²` is the heat capacity of a two-level system with gap `x T`. The sum
`P(β) = ∑_{n ∈ ℤ} g(2β·3ⁿ)` is periodic in `log β` with period `log 3`.

## Main results
- `integral_twoLevelPeriodic`: the mean of `P` over a period is `log 2/log 3`
- `not_const_twoLevelPeriodic`: `P` is not constant. The first Fourier coefficient is, up to a
  nonzero factor, `Γ(w) (1 - 2^{1-w}) ζ(w)` at `w = 1 - 2πi/log 3`, and `ζ` has no zeros on the
  line `Re w = 1`.

The Mellin transform of `1/(eˣ + 1)` that this rests on is in `FermiMellin.lean`.
-/

@[expose] public section

open Real MeasureTheory Set Filter Complex
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The heat capacity `x² eˣ/(eˣ + 1)²` of a two-level system with gap `x T`. -/
noncomputable def twoLevelHeat (x : ℝ) : ℝ := x ^ 2 * rexp x / (rexp x + 1) ^ 2

theorem twoLevelHeat_nonneg (x : ℝ) : 0 ≤ twoLevelHeat x :=
  div_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le) (sq_nonneg _)

theorem continuous_twoLevelHeat : Continuous twoLevelHeat :=
  ((continuous_pow 2).mul Real.continuous_exp).div
    ((Real.continuous_exp.add continuous_const).pow 2)
    fun x => by positivity

theorem twoLevelHeat_le_sq (x : ℝ) : twoLevelHeat x ≤ x ^ 2 / 4 := by
  unfold twoLevelHeat
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (rexp x - 1))]

theorem twoLevelHeat_le_inv {x : ℝ} (hx : 0 < x) : twoLevelHeat x ≤ 6 / x := by
  have h1 : x ^ 3 / 6 ≤ rexp x := by
    have := Real.pow_div_factorial_le_exp x hx.le 3
    simpa [Nat.factorial] using this
  unfold twoLevelHeat
  rw [div_le_div_iff₀ (by positivity) hx]
  have h2 := exp_pos x
  nlinarith [mul_le_mul_of_nonneg_right h1 h2.le, h2]

/-- `P(β) = ∑_{n ∈ ℤ} g(2β·3ⁿ)`. -/
noncomputable def twoLevelPeriodic (β : ℝ) : ℝ := ∑' n : ℤ, twoLevelHeat (2 * β * 3 ^ n)

theorem summable_twoLevelHeat_up {β : ℝ} (hβ : 0 < β) :
    Summable fun n : ℕ => twoLevelHeat (2 * β * 3 ^ n) := by
  refine Summable.of_nonneg_of_le (fun _ => twoLevelHeat_nonneg _)
    (fun n => twoLevelHeat_le_inv (by positivity)) ?_
  have h := (summable_geometric_of_lt_one (r := (1 : ℝ) / 3) (by norm_num) (by norm_num)).mul_left
    (3 / β)
  refine h.congr fun n => ?_
  rw [div_pow, one_pow]
  have := hβ.ne'
  field_simp
  ring

theorem summable_twoLevelHeat_down (β : ℝ) :
    Summable fun n : ℕ => twoLevelHeat (2 * β * 3 ^ (-((n : ℤ) + 1))) := by
  refine Summable.of_nonneg_of_le (fun _ => twoLevelHeat_nonneg _)
    (fun n => twoLevelHeat_le_sq _) ?_
  have h := (summable_geometric_of_lt_one (r := (1 : ℝ) / 9) (by norm_num) (by norm_num)).mul_left
    (β ^ 2 / 9)
  refine h.congr fun n => ?_
  have e : (3 : ℝ) ^ (-((n : ℤ) + 1)) = (3 ^ (n + 1))⁻¹ := by
    rw [zpow_neg, ← Nat.cast_succ, zpow_natCast]
  have e9 : (9 : ℝ) ^ n = (3 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [e, div_pow, one_pow, e9, pow_succ]
  field_simp
  ring

theorem summable_twoLevelPeriodic {β : ℝ} (hβ : 0 < β) :
    Summable fun n : ℤ => twoLevelHeat (2 * β * 3 ^ n) :=
  Summable.of_nat_of_neg_add_one
    (by simpa only [zpow_natCast] using summable_twoLevelHeat_up hβ)
    (summable_twoLevelHeat_down β)

/-- `P` is periodic in `log β` with period `log 3`. -/
theorem twoLevelPeriodic_three_mul (β : ℝ) :
    twoLevelPeriodic (3 * β) = twoLevelPeriodic β := by
  unfold twoLevelPeriodic
  rw [← Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) fun n => twoLevelHeat (2 * β * 3 ^ n)]
  refine tsum_congr fun n => ?_
  rw [Equiv.coe_addRight, zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
  ring_nf

/-! ### Fourier coefficients of `P` -/

/-- `∫ x^(s-1) g(x) dx = (s + 1) ∫ x^s/(eˣ+1) dx`. -/
private theorem mellin_twoLevelHeat {y : ℝ} :
    mellin (fun x => (twoLevelHeat x : ℂ)) (-(y * Complex.I))
      = (1 - y * Complex.I) * mellin (fun x => (fermi x : ℂ)) (1 - y * Complex.I) := by
  set w : ℂ := 1 - y * Complex.I with hw
  have hwre : w.re = 1 := by simp [hw]
  have hw0 : w ≠ 0 := fun h => by simp [h] at hwre
  set u : ℝ → ℂ := fun x => (x : ℂ) ^ w with hu
  set v : ℝ → ℂ := fun x => -(fermi x : ℂ) with hv
  set v' : ℝ → ℂ := fun x => ((rexp x / (rexp x + 1) ^ 2 : ℝ) : ℂ) with hv'
  have hud : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (w * (x : ℂ) ^ (w - 1)) x := fun x hx =>
    hasDerivAt_ofReal_cpow_const (ne_of_gt hx) hw0
  have hvd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (v' x) x := by
    intro x _
    have h : HasDerivAt (fun x => -(rexp x + 1)⁻¹) (rexp x / (rexp x + 1) ^ 2) x := by
      have := (((Real.hasDerivAt_exp x).add_const 1).fun_inv (by positivity)).neg
      exact this.congr_deriv (by ring)
    refine h.ofReal_comp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [hv, fermi]
  have hnu : ∀ x : ℝ, 0 < x → ‖u x‖ = x := fun x hx => by
    rw [hu, Complex.norm_cpow_eq_rpow_re_of_pos hx, hwre, Real.rpow_one]
  have hnw : ∀ x : ℝ, 0 < x → ‖(x : ℂ) ^ (w - 1)‖ = 1 := fun x hx => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, hwre, Complex.one_re, sub_self,
      Real.rpow_zero]
  -- integrability
  have hmeas : ∀ a : ℂ, AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ a)
      (volume.restrict (Ioi 0)) := fun a =>
    (ContinuousOn.aestronglyMeasurable (fun x hx =>
      (Complex.continuousAt_ofReal_cpow_const x a (Or.inr (ne_of_gt hx))).continuousWithinAt)
      measurableSet_Ioi)
  have hexp : IntegrableOn (fun x : ℝ => rexp (-x)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  have hv'le : ∀ x : ℝ, rexp x / (rexp x + 1) ^ 2 ≤ rexp (-x) := fun x => by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (exp_pos x)]
    nlinarith [exp_pos x]
  have hfle : ∀ x : ℝ, (rexp x + 1)⁻¹ ≤ rexp (-x) := fun x => by
    rw [Real.exp_neg]
    exact inv_anti₀ (exp_pos _) (le_add_of_nonneg_right zero_le_one)
  have hint1 : IntegrableOn (u * v') (Ioi 0) := by
    have hdom : IntegrableOn (fun x => x * rexp (-x)) (Ioi 0) := by
      have h := Real.GammaIntegral_convergent (s := 2) two_pos
      refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
      norm_num [mul_comm]
    refine Integrable.mono' hdom ?_ ?_
    · exact (hmeas w).mul (Complex.continuous_ofReal.comp (Real.continuous_exp.div
        ((Real.continuous_exp.add continuous_const).pow 2) fun x =>
          pow_ne_zero 2 (add_pos (exp_pos x) one_pos).ne')).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      rw [Pi.mul_apply, norm_mul, hnu x hx, hv', Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hv'le x) (le_of_lt hx)
  have hint2 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (w - 1) * (fermi x : ℂ)) (Ioi 0) := by
    refine Integrable.mono' hexp ((hmeas _).mul
      (Complex.continuous_ofReal.comp continuous_fermi).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul, hnw x hx, one_mul, norm_ofReal_fermi]
    exact hfle x
  have hint3 : IntegrableOn ((fun x : ℝ => w * (x : ℂ) ^ (w - 1)) * v) (Ioi 0) := by
    have h : IntegrableOn (fun x : ℝ => -w * ((x : ℂ) ^ (w - 1) * (fermi x : ℂ))) (Ioi 0) :=
      hint2.const_mul (-w)
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, hv]
    ring
  -- boundary terms
  have huv : ∀ x : ℝ, 0 < x → ‖(u * v) x‖ = x * (rexp x + 1)⁻¹ := fun x hx => by
    rw [Pi.mul_apply, norm_mul, hnu x hx, hv, norm_neg, norm_ofReal_fermi]
  have h0 : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => x) ?_
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [huv x hx]
    exact mul_le_of_le_one_right hx.le
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (exp_pos _).le))
  have hinf : Tendsto (u * v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => x ^ 1 * rexp (-x)) ?_
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [huv x hx, pow_one]
    exact mul_le_mul_of_nonneg_left (hfle x) hx.le
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hud hvd hint1 hint3 h0 hinf
  have hl : mellin (fun x => (twoLevelHeat x : ℂ)) (-(y * Complex.I))
      = ∫ x in Ioi (0 : ℝ), u x * v' x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have e : (x : ℂ) ^ w = (x : ℂ) ^ (-(y * Complex.I) - 1) * (x : ℂ) ^ 2 := by
      rw [← Complex.cpow_natCast (x : ℂ) 2, ← Complex.cpow_add _ _ hx0, hw]
      congr 1
      push_cast
      ring
    simp only [hu, hv', smul_eq_mul, e, twoLevelHeat]
    push_cast
    ring
  have hr : ∫ x in Ioi (0 : ℝ), w * (x : ℂ) ^ (w - 1) * v x
      = -(w * mellin (fun x => (fermi x : ℂ)) w) := by
    rw [mellin, ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [hv, smul_eq_mul]
    ring
  rw [hl, h, hr]
  ring

/-- Substituting `x = 2·3^τ` turns the Fourier integral into a Mellin transform. -/
private theorem integral_twoLevelHeat_fourier (k : ℤ) :
    Integrable (fun τ : ℝ => (twoLevelHeat (2 * 3 ^ τ) : ℂ)
        * cexp (-(2 * π * k * τ) * Complex.I)) ∧
      ∫ τ : ℝ, (twoLevelHeat (2 * 3 ^ τ) : ℂ) * cexp (-(2 * π * k * τ) * Complex.I)
        = (Real.log 3)⁻¹ * (cexp ((2 * π * k / Real.log 3 * Real.log 2 : ℝ) * Complex.I)
          * mellin (fun x => (twoLevelHeat x : ℂ))
            (-((2 * π * k / Real.log 3 : ℝ) * Complex.I))) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set y : ℝ := 2 * π * k / Real.log 3 with hy
  set G : ℝ → ℂ := fun u => (twoLevelHeat (rexp u) : ℂ) * cexp (-(y * u) * Complex.I) with hG
  have himage : rexp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]
  have hderiv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt rexp (rexp u) univ u :=
    fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt
  set M : ℝ → ℂ := fun x => (x : ℂ) ^ (-(y * Complex.I) - 1) • (twoLevelHeat x : ℂ) with hM
  have hcomp : ∀ u : ℝ, |rexp u| • M (rexp u) = G u := fun u => by
    have hx0 : ((rexp u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (exp_pos u).ne'
    have e : ((rexp u : ℝ) : ℂ) ^ (-(y * Complex.I) - 1)
        = cexp (-(y * u) * Complex.I) * (((rexp u : ℝ)) : ℂ)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log (exp_pos u).le, Real.log_exp,
        Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      ring
    rw [abs_of_pos (exp_pos u), Complex.real_smul, hM, hG]
    simp only [e, smul_eq_mul]
    field_simp
  have hMint : IntegrableOn M (Ioi 0) := by
    have hbot : (fun x => (twoLevelHeat x : ℂ)) =O[𝓝[>] 0] fun t : ℝ => t ^ (-(-1) : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [neg_neg, Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg (twoLevelHeat_nonneg _),
        Real.norm_of_nonneg ht.1.le, one_mul]
      refine (twoLevelHeat_le_sq t).trans ?_
      nlinarith [ht.1, ht.2]
    have htop : (fun x => (twoLevelHeat x : ℂ)) =O[atTop] fun t => rexp (-(1 / 2) * t) := by
      refine Asymptotics.IsBigO.of_bound 16 ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [Complex.norm_real, Real.norm_of_nonneg (twoLevelHeat_nonneg _),
        Real.norm_of_nonneg (exp_pos _).le]
      have h1 : twoLevelHeat t ≤ t ^ 2 * rexp (-t) := by
        unfold twoLevelHeat
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (exp_pos t),
          mul_assoc, ← sq (rexp t)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le
          (le_add_of_nonneg_right zero_le_one) 2) (sq_nonneg _)
      have h2 : t ^ 2 ≤ 16 * rexp (t / 2) := by
        have h := Real.pow_div_factorial_le_exp (t / 2) (by positivity) 2
        simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
          zero_add, mul_one] at h
        nlinarith [exp_pos (t / 2)]
      refine h1.trans ((mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans_eq ?_)
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    have hc : Continuous fun x => (twoLevelHeat x : ℂ) :=
      Complex.continuous_ofReal.comp continuous_twoLevelHeat
    exact mellinConvergent_of_isBigO_rpow_exp (s := -(y * Complex.I))
      (by norm_num : (0 : ℝ) < 1 / 2) (hc.locallyIntegrable.locallyIntegrableOn _)
      htop hbot (by simp)
  have hGint : Integrable G := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv
      Real.exp_injective.injOn M).1 (himage ▸ hMint)
    rw [integrableOn_univ] at h
    exact h.congr (Eventually.of_forall hcomp)
  have hGval : ∫ u, G u = mellin (fun x => (twoLevelHeat x : ℂ)) (-(y * Complex.I)) := by
    have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
      Real.exp_injective.injOn M
    rw [himage, setIntegral_univ] at h
    rw [mellin, h]
    exact integral_congr_ae (Eventually.of_forall fun u => (hcomp u).symm)
  -- the affine change `u = log 2 + τ log 3`
  have haff : ∀ τ : ℝ, (twoLevelHeat (2 * 3 ^ τ) : ℂ) * cexp (-(2 * π * k * τ) * Complex.I)
      = cexp ((y * Real.log 2 : ℝ) * Complex.I) * G (Real.log 3 * τ + Real.log 2) := by
    intro τ
    have h1 : rexp (Real.log 3 * τ + Real.log 2) = 2 * 3 ^ τ := by
      rw [Real.exp_add, Real.exp_log two_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        mul_comm]
    have h2 : y * Real.log 3 = 2 * π * k := by rw [hy, div_mul_cancel₀ _ hl3.ne']
    have h3 : cexp (-(2 * π * k * τ) * Complex.I)
        = cexp ((y * Real.log 2 : ℝ) * Complex.I)
          * cexp (-(y * (Real.log 3 * τ + Real.log 2 : ℝ)) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      have h2' : (y : ℂ) * (Real.log 3 : ℂ) = 2 * π * k := by exact_mod_cast h2
      push_cast
      linear_combination (τ : ℂ) * Complex.I * h2'
    rw [hG]
    simp only [h1, h3]
    ring
  have hi1 : Integrable fun τ => G (Real.log 3 * τ + Real.log 2) :=
    (hGint.comp_add_right (Real.log 2)).comp_mul_left' hl3.ne'
  constructor
  · simp only [haff]
    exact hi1.const_mul _
  · simp only [haff]
    rw [integral_const_mul,
      Measure.integral_comp_mul_left (fun u => G (u + Real.log 2)) (Real.log 3),
      integral_add_right_eq_self G, hGval, abs_of_pos (inv_pos.2 hl3), Complex.real_smul]
    push_cast
    ring

/-- The Fourier coefficients of `P(3^τ)` as integrals over the whole line. -/
private theorem intervalIntegral_twoLevelPeriodic_fourier (k : ℤ) :
    ∫ τ in (0 : ℝ)..1, (twoLevelPeriodic (3 ^ τ) : ℂ) * cexp (-(2 * π * k * τ) * Complex.I)
      = ∫ τ : ℝ, (twoLevelHeat (2 * 3 ^ τ) : ℂ) * cexp (-(2 * π * k * τ) * Complex.I) := by
  set f : ℝ → ℂ := fun τ => (twoLevelHeat (2 * 3 ^ τ) : ℂ)
    * cexp (-(2 * π * k * τ) * Complex.I) with hf
  have hfi : Integrable f := (integral_twoLevelHeat_fourier k).1
  have hterm : ∀ (n : ℤ) (τ : ℝ), f (τ + n)
      = (twoLevelHeat (2 * 3 ^ τ * 3 ^ n) : ℂ) * cexp (-(2 * π * k * τ) * Complex.I) := by
    intro n τ
    have h1 : (3 : ℝ) ^ (τ + n) = 3 ^ τ * 3 ^ n := by
      rw [Real.rpow_add (by norm_num), Real.rpow_intCast]
    have h2 : cexp (-(2 * π * k * (τ + n : ℝ)) * Complex.I)
        = cexp (-(2 * π * k * τ) * Complex.I) := by
      have e : -(2 * π * k * (τ + n : ℝ)) * Complex.I
          = -(2 * π * k * τ) * Complex.I + ((-(k * n) : ℤ) : ℂ) * (2 * π * Complex.I) := by
        push_cast
        ring
      rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hf]
    simp only [h1, h2, ← mul_assoc]
  have h := hfi.hasSum_intervalIntegral_comp_add_int
  have hsum : HasSum (fun n : ℤ => ∫ τ in (0 : ℝ)..1, f (τ + n))
      (∫ τ in (0 : ℝ)..1, (twoLevelPeriodic (3 ^ τ) : ℂ)
        * cexp (-(2 * π * k * τ) * Complex.I)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n τ => twoLevelHeat (2 * 3 ^ τ * 3 ^ n)) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · exact (hfi.comp_add_right _).aestronglyMeasurable.restrict
    · refine Eventually.of_forall fun τ _ => ?_
      rw [hterm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (twoLevelHeat_nonneg _)]
      have : ‖cexp (-(2 * π * k * τ) * Complex.I)‖ = 1 := by
        have := Complex.norm_exp_ofReal_mul_I (-(2 * π * k * τ))
        push_cast at this
        exact this
      rw [this, mul_one]
    · refine Eventually.of_forall fun τ _ => summable_twoLevelPeriodic ?_
      exact Real.rpow_pos_of_pos (by norm_num) _
    · -- the bound is the sum itself, which is integrable
      have hP : ∀ τ : ℝ, ∑' n : ℤ, twoLevelHeat (2 * 3 ^ τ * 3 ^ n)
          = twoLevelPeriodic (3 ^ τ) := fun τ => rfl
      simp only [hP]
      have hg : Integrable fun τ : ℝ => twoLevelHeat (2 * 3 ^ τ) := by
        have h := (integral_twoLevelHeat_fourier 0).1.norm
        refine h.congr (Eventually.of_forall fun τ => ?_)
        simp [Real.norm_of_nonneg (twoLevelHeat_nonneg _)]
      have hgn : ∀ n : ℤ, Continuous fun τ : ℝ => twoLevelHeat (2 * 3 ^ τ * 3 ^ n) := fun n =>
        continuous_twoLevelHeat.comp ((continuous_const.mul
          (Real.continuous_const_rpow (by norm_num))).mul continuous_const)
      have hshift : ∀ (n : ℤ) (τ : ℝ), twoLevelHeat (2 * 3 ^ τ * 3 ^ n)
          = twoLevelHeat (2 * 3 ^ (τ + n)) := fun n τ => by
        rw [Real.rpow_add (by norm_num), Real.rpow_intCast, mul_assoc]
      have hs := hg.hasSum_intervalIntegral_comp_add_int
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
      have hm : AEStronglyMeasurable (fun τ : ℝ => twoLevelPeriodic (3 ^ τ))
          (volume.restrict (Ioc 0 1)) :=
        (Measurable.tsum fun n => (hgn n).measurable).aestronglyMeasurable
      refine ⟨hm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (f := fun τ : ℝ => twoLevelPeriodic (3 ^ τ))
        (Eventually.of_forall fun τ => show 0 ≤ twoLevelPeriodic (3 ^ τ) from
          tsum_nonneg fun n => twoLevelHeat_nonneg _)]
      have e : ∫⁻ τ in Ioc (0 : ℝ) 1, ENNReal.ofReal (twoLevelPeriodic (3 ^ τ))
          = ∑' n : ℤ, ENNReal.ofReal (∫ τ in (0 : ℝ)..1, twoLevelHeat (2 * 3 ^ (τ + n))) := by
        have h1 : ∀ τ : ℝ, ENNReal.ofReal (twoLevelPeriodic (3 ^ τ))
            = ∑' n : ℤ, ENNReal.ofReal (twoLevelHeat (2 * 3 ^ τ * 3 ^ n)) := fun τ =>
          ENNReal.ofReal_tsum_of_nonneg (fun _ => twoLevelHeat_nonneg _)
            (summable_twoLevelPeriodic (Real.rpow_pos_of_pos (by norm_num) _))
        simp only [h1]
        rw [lintegral_tsum fun n => (hgn n).measurable.ennreal_ofReal.aemeasurable]
        refine tsum_congr fun n => ?_
        simp only [hshift]
        rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal]
        · exact (hg.comp_add_right _).integrableOn
        · exact Eventually.of_forall fun _ => twoLevelHeat_nonneg _
      rw [e]
      exact hs.summable.tsum_ofReal_lt_top
    · refine Eventually.of_forall fun τ _ => ?_
      have h := (Complex.hasSum_ofReal.2
        (summable_twoLevelPeriodic (β := 3 ^ τ)
          (Real.rpow_pos_of_pos (by norm_num) _)).hasSum).mul_right
        (cexp (-(2 * π * k * τ) * Complex.I))
      exact h.congr_fun fun n => hterm n τ
  exact hsum.unique h

/-- **The mean of `P` over a period** is `log 2/log 3`. -/
theorem integral_twoLevelPeriodic :
    ∫ τ in (0 : ℝ)..1, twoLevelPeriodic (3 ^ τ) = Real.log 2 / Real.log 3 := by
  have h := (intervalIntegral_twoLevelPeriodic_fourier 0).trans
    (integral_twoLevelHeat_fourier 0).2
  have h0 := mellin_twoLevelHeat (y := 0)
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, sub_zero, one_mul,
    mellin_fermi_one] at h0
  simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, zero_div,
    Complex.ofReal_zero, one_mul, h0] at h
  rw [intervalIntegral.integral_ofReal] at h
  rw [div_eq_inv_mul]
  exact_mod_cast h

/-- **`P` is not constant.** -/
theorem not_const_twoLevelPeriodic :
    ¬ ∃ C : ℝ, ∀ β > 0, twoLevelPeriodic β = C := by
  rintro ⟨C, hC⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h := (intervalIntegral_twoLevelPeriodic_fourier 1).trans
    (integral_twoLevelHeat_fourier 1).2
  -- the left side vanishes for a constant
  have hleft : ∫ τ in (0 : ℝ)..1, (twoLevelPeriodic (3 ^ τ) : ℂ)
      * cexp (-(2 * π * (1 : ℤ) * τ) * Complex.I) = 0 := by
    have e : ∀ τ : ℝ, (twoLevelPeriodic (3 ^ τ) : ℂ) * cexp (-(2 * π * (1 : ℤ) * τ) * Complex.I)
        = (C : ℂ) * cexp ((-(2 * π) * Complex.I) * τ) := fun τ => by
      rw [hC _ (Real.rpow_pos_of_pos (by norm_num) _)]
      congr 2
      push_cast
      ring
    have hne : (-(2 * π) * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    simp only [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hne]
    have h1 : cexp (-(2 * π) * Complex.I * (1 : ℝ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (-1)
      rw [← this]
      congr 1
      push_cast
      ring
    rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero]
  rw [hleft] at h
  -- the right side does not
  set y : ℝ := 2 * π * (1 : ℤ) / Real.log 3 with hy
  have hy0 : 0 < y := by
    rw [hy, Int.cast_one, mul_one]
    exact div_pos (by positivity) hl3
  set w : ℂ := 1 - y * Complex.I with hw
  have hwre : w.re = 1 := by simp [hw]
  have hwim : w.im = -y := by simp [hw]
  have h2 : (1 : ℂ) - 2 ^ (1 - w) ≠ 0 := by
    intro h0
    have h1 : (2 : ℂ) ^ (1 - w) = 1 := (sub_eq_zero.1 h0).symm
    have e : (2 : ℂ) ^ (1 - w) = cexp ((y * Real.log 2 : ℝ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero two_ne_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_log two_pos.le, hw]
      congr 1
      push_cast
      ring
    rw [e, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h3 : y * Real.log 2 = n * (2 * π) := by
      have := congrArg Complex.im hn
      rw [Complex.mul_I_im, Complex.ofReal_re] at this
      simpa using this
    have h4 : (n : ℝ) = Real.log 2 / Real.log 3 := by
      rw [hy, Int.cast_one, mul_one] at h3
      have := Real.pi_ne_zero
      have := hl3.ne'
      field_simp at h3 ⊢
      linear_combination -h3
    have h5 : (0 : ℝ) < n := h4 ▸ div_pos hl2 hl3
    have h6 : (n : ℝ) < 1 := by
      rw [h4, div_lt_one hl3]
      exact Real.log_lt_log two_pos (by norm_num)
    have h7 : 0 < n := by exact_mod_cast h5
    have h8 : n < 1 := by exact_mod_cast h6
    omega
  have h3 : mellin (fun x => (fermi x : ℂ)) w ≠ 0 := by
    rw [mellin_fermi_eq (by rw [hwre]; exact one_pos) (by rw [hwim]; linarith)]
    exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by rw [hwre]; exact one_pos))
      (mul_ne_zero h2 (riemannZeta_ne_zero_of_one_le_re (by rw [hwre])))
  have h4 : w ≠ 0 := fun h0 => by simp [h0] at hwre
  rw [mellin_twoLevelHeat] at h
  exact (mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero hl3.ne'))
    (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero h4 h3))) h.symm

end PhysicsMath.Mathematics
