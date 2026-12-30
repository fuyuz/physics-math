module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.PSeriesComplex
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PhysicsMath.Mathematics.FermiIntegrals

/-!
# The Mellin transform of the Fermi function

`∫₀^∞ x^(w-1)/(eˣ + 1) dx = Γ(w) (1 - 2^{1-w}) ζ(w)`, continued to the line `Re w = 1` below the
real axis. Pure analysis; no physical assumption is used.

## Main results
- `mellin_fermi_eq`
- `mellin_fermi_one`: `∫₀^∞ dx/(eˣ + 1) = log 2`
-/

@[expose] public section

open Real MeasureTheory Set Filter Complex
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The norm of the Fermi function, seen as a complex number. -/
theorem norm_ofReal_fermi (x : ℝ) : ‖(fermi x : ℂ)‖ = (rexp x + 1)⁻¹ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (fermi_pos x).le, fermi]

private theorem fermi_isBigO_top : (fun x => (fermi x : ℂ)) =O[atTop] fun t => rexp (-1 * t) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
  rw [norm_ofReal_fermi, one_mul, Real.norm_of_nonneg (exp_pos _).le, neg_one_mul, Real.exp_neg]
  exact inv_anti₀ (exp_pos _) (le_add_of_nonneg_right zero_le_one)

private theorem fermi_isBigO_bot :
    (fun x => (fermi x : ℂ)) =O[𝓝[>] 0] fun t : ℝ => t ^ (-(0 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
  rw [norm_ofReal_fermi, neg_zero, Real.rpow_zero, norm_one, mul_one]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (exp_pos _).le)

private theorem differentiableAt_mellin_fermi {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (mellin (fun x => (fermi x : ℂ))) w :=
  mellin_differentiableAt_of_isBigO_rpow_exp one_pos
    ((Complex.continuous_ofReal.comp continuous_fermi).locallyIntegrable.locallyIntegrableOn _)
      fermi_isBigO_top fermi_isBigO_bot hw

/-- The alternating zeta function, `∑ (-1)ⁿ/(n+1)^w = (1 - 2^{1-w}) ζ(w)` for `Re w > 1`. -/
private theorem hasSum_alternating {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun n : ℕ => (-1) ^ n / ((n : ℂ) + 1) ^ w)
      ((1 - 2 ^ (1 - w)) * riemannZeta w) := by
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ w with hf
  have hfs : Summable f := by
    have h := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hw)
    exact h.congr fun n => by rw [hf, Nat.cast_add, Nat.cast_one]
  have hz : riemannZeta w = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hw
  have hodd : ∀ k : ℕ, f (2 * k + 1) = (2 : ℂ) ^ (-w) * f k := fun k => by
    have e : ((2 * k + 1 : ℕ) : ℂ) + 1 = ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast
      ring
    have e' : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    simp only [hf]
    rw [e, Complex.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 2), e',
      Complex.cpow_neg, Complex.ofReal_ofNat, one_div, one_div, mul_inv]
  have he : Summable fun k => f (2 * k) :=
    hfs.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun k => f (2 * k + 1) :=
    hfs.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have hsum := tsum_even_add_odd he ho
  have ho' : ∑' k, f (2 * k + 1) = (2 : ℂ) ^ (-w) * ∑' k, f k := by
    rw [tsum_congr hodd, tsum_mul_left]
  have h1 : HasSum (fun k => (-1 : ℂ) ^ (2 * k) / (((2 * k : ℕ) : ℂ) + 1) ^ w)
      (∑' k, f (2 * k)) := by
    refine he.hasSum.congr_fun fun k => ?_
    rw [pow_mul, neg_one_sq, one_pow]
  have h2 : HasSum (fun k => (-1 : ℂ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ w)
      (-∑' k, f (2 * k + 1)) := by
    refine ho.hasSum.neg.congr_fun fun k => ?_
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_div]
  have h := HasSum.even_add_odd (f := fun n : ℕ => (-1) ^ n / ((n : ℂ) + 1) ^ w) h1 h2
  have e : (∑' k, f (2 * k)) + -∑' k, f (2 * k + 1) = (1 - 2 ^ (1 - w)) * riemannZeta w := by
    have h2w : (2 : ℂ) ^ (1 - w) = 2 * 2 ^ (-w) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
    rw [hz, h2w]
    linear_combination hsum - 2 * ho'
  rwa [e] at h

private theorem mellin_fermi_of_one_lt {w : ℂ} (hw : 1 < w.re) :
    mellin (fun x => (fermi x : ℂ)) w = Complex.Gamma w * ((1 - 2 ^ (1 - w)) * riemannZeta w) := by
  have h := hasSum_mellin (a := fun n : ℕ => (-1 : ℂ) ^ n) (p := fun n : ℕ => (n : ℝ) + 1)
    (F := fun x => (fermi x : ℂ)) (s := w) (fun n => Or.inr (by positivity)) (zero_lt_one.trans hw)
    (fun t ht => by
      have hq : ‖(-(rexp (-t)) : ℂ)‖ < 1 := by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
        exact Real.exp_lt_one_iff.2 (neg_neg_of_pos ht)
      have hg := (hasSum_geometric_of_norm_lt_one hq).mul_left ((rexp (-t) : ℝ) : ℂ)
      have e : ((rexp (-t) : ℝ) : ℂ) * (1 - -(rexp (-t) : ℂ))⁻¹ = (fermi t : ℂ) := by
        rw [fermi, sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul]
        congr 1
        rw [Real.exp_neg]
        have := (exp_pos t).ne'
        field_simp
      rw [e] at hg
      refine hg.congr_fun fun n => ?_
      have en : rexp (-((n : ℝ) + 1) * t) = rexp (-t) * rexp (-t) ^ n := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        ring_nf
      rw [en, neg_pow ((rexp (-t) : ℂ))]
      push_cast
      ring) (by
      have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hw)
      refine h.congr fun n => ?_
      rw [norm_pow, norm_neg, norm_one, one_pow, Nat.cast_add, Nat.cast_one])
  refine h.unique (((hasSum_alternating hw).mul_left (Complex.Gamma w)).congr_fun fun n => ?_)
  rw [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, mul_div_assoc]

/-- The identity `∫ x^(w-1)/(eˣ+1) = Γ(w) (1 - 2^{1-w}) ζ(w)` continued to the line `Re w = 1`,
below the real axis. -/
theorem mellin_fermi_eq {w : ℂ} (hw : 0 < w.re) (hi : w.im < 0) :
    mellin (fun x => (fermi x : ℂ)) w = Complex.Gamma w * ((1 - 2 ^ (1 - w)) * riemannZeta w) := by
  set U : Set ℂ := {z | 0 < z.re} ∩ {z | z.im < 0} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have h1 : AnalyticOnNhd ℂ (mellin (fun x => (fermi x : ℂ))) U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_mellin_fermi hz.1).differentiableWithinAt) hUo
  have h2 : AnalyticOnNhd ℂ
      (fun z => Complex.Gamma z * ((1 - 2 ^ (1 - z)) * riemannZeta z)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hzim : z.im < 0 := hz.2
    have hz1 : z ≠ 1 := fun h => by simp [h] at hzim
    have hG : DifferentiableAt ℂ Complex.Gamma z := by
      refine Complex.differentiableAt_Gamma z fun m h => ?_
      simp [h] at hzim
    exact (hG.mul (((differentiableAt_const _).sub
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl two_ne_zero))).mul
      (differentiableAt_riemannZeta hz1))).differentiableWithinAt
  have hz₀ : (2 - Complex.I) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp
  have hev : mellin (fun x => (fermi x : ℂ)) =ᶠ[𝓝 (2 - Complex.I)]
      fun z => Complex.Gamma z * ((1 - 2 ^ (1 - z)) * riemannZeta z) := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 - Complex.I) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    exact mellin_fermi_of_one_lt hz
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hUc hz₀ hev ⟨hw, hi⟩

/-- `∫₀^∞ dx/(eˣ + 1) = log 2`. -/
theorem mellin_fermi_one : mellin (fun x => (fermi x : ℂ)) 1 = (Real.log 2 : ℂ) := by
  have h1 : mellin (fun x => (fermi x : ℂ)) 1 = ((∫ x in Ioi (0 : ℝ), (rexp x + 1)⁻¹ : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [sub_self, Complex.cpow_zero, one_smul, fermi]
  rw [h1]
  congr 1
  set F : ℝ → ℝ := fun x => -Real.log (1 + rexp (-x)) with hF
  have hd : ∀ x : ℝ, HasDerivAt F (rexp x + 1)⁻¹ x := fun x => by
    have h := ((((hasDerivAt_neg x).exp).const_add 1).log (by positivity)).neg
    refine h.congr_deriv ?_
    rw [Real.exp_neg]
    have := (exp_pos x).ne'
    field_simp
  have htop : Tendsto F atTop (𝓝 0) := by
    have h := ((tendsto_exp_neg_atTop_nhds_zero.const_add 1).log (by norm_num)).neg
    simpa using h
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun x _ => hd x)
    (fun x _ => by positivity) htop
  rw [h]
  norm_num [hF]

end PhysicsMath.Mathematics
