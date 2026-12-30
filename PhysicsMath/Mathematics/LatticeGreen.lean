module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import PhysicsMath.Mathematics.LatticeWalk

/-!
# Green's function of the walk on `ℤ^d`, recurrence and transience

With `φ(k) = d⁻¹ ∑_i cos k_i` and `G_λ(x) = (2π)^{-d} ∫ cos(k·x)/(1 - φ(k) + λ) dk` over
`[-π, π]^d`, the Laplace transform of the absorbed walk is `1 - G_λ(x)/G_λ(0)`. Hence the limit of
the absorbed walk at large times: `0` for `d = 1, 2`, where `1/(1 - φ)` is not integrable, and
positive for `d ≥ 3`. Pure analysis; no physical assumption is used.

## Main results
- `latticeGreen_resolvent`: `(1 + λ) G - P G = δ`
- `tendsto_absorbedSolution_of_tendsto_ratio`
- `tendsto_absorbedSolution_recurrent`: `d ≤ 2`
- `integrable_inv_one_sub_latticeSymbol`, `tendsto_absorbedSolution_transient`: `d ≥ 3`
- `tendsto_absorbedSolution_neighbour`: the limit at a neighbour is `1/G_0(0)`
- `integral_inv_one_sub_latticeSymbol_pos`, `latticeGreen_zero_zero`
-/

@[expose] public section

open Finset Set Filter MeasureTheory Real
open scoped Topology ENNReal

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- The cube `[-π, π]^d` of wave vectors. -/
noncomputable def waveCube (d : ℕ) : Set (Fin d → ℝ) := univ.pi fun _ => Icc (-π) π

/-- `φ(k) = d⁻¹ ∑_i cos k_i`, the Fourier transform of one step of the walk. -/
noncomputable def latticeSymbol (k : Fin d → ℝ) : ℝ := (d : ℝ)⁻¹ * ∑ i, cos (k i)

/-- `k · x`. -/
def wavePhase (k : Fin d → ℝ) (x : Fin d → ℤ) : ℝ := ∑ i, k i * x i

/-- Green's function `G_λ(x)` of the walk. -/
noncomputable def latticeGreen (d : ℕ) (lam : ℝ) (x : Fin d → ℤ) : ℝ :=
  (∫ k in waveCube d, cos (wavePhase k x) / (1 - latticeSymbol k + lam)) / (2 * π) ^ d

theorem isCompact_waveCube : IsCompact (waveCube d) := isCompact_univ_pi fun _ => isCompact_Icc

theorem measurableSet_waveCube : MeasurableSet (waveCube d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem volume_restrict_waveCube : volume.restrict (waveCube d)
    = Measure.pi fun _ : Fin d => volume.restrict (Icc (-π) π) := by
  rw [volume_pi, waveCube, Measure.restrict_pi_pi]

theorem volume_real_waveCube : volume.real (waveCube d) = (2 * π) ^ d := by
  have h : volume (waveCube d) = ∏ _i : Fin d, volume (Icc (-π) π) := volume_pi_pi _
  rw [Measure.real, h, prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [pi_pos])]
  ring

@[fun_prop]
theorem continuous_latticeSymbol : Continuous (latticeSymbol (d := d)) := by
  unfold latticeSymbol
  fun_prop

@[fun_prop]
theorem continuous_wavePhase (x : Fin d → ℤ) : Continuous fun k => wavePhase k x := by
  unfold wavePhase
  fun_prop

theorem latticeSymbol_le_one (k : Fin d → ℝ) : latticeSymbol k ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ =>
    cos_le_one _) (inv_nonneg.2 (Nat.cast_nonneg d))).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_le_one

theorem one_sub_latticeSymbol [NeZero d] (k : Fin d → ℝ) :
    1 - latticeSymbol k = (d : ℝ)⁻¹ * ∑ i, (1 - cos (k i)) := by
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [latticeSymbol, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, mul_sub, inv_mul_cancel₀ this]

private theorem denom_pos {lam : ℝ} (hl : 0 < lam) (k : Fin d → ℝ) :
    0 < 1 - latticeSymbol k + lam := by
  linarith [latticeSymbol_le_one k]

theorem integrableOn_cos_div {lam : ℝ} (hl : 0 < lam) (x : Fin d → ℤ) :
    IntegrableOn (fun k => cos (wavePhase k x) / (1 - latticeSymbol k + lam)) (waveCube d) :=
  (Continuous.div (by fun_prop) (by fun_prop) fun k => (denom_pos hl k).ne').continuousOn
    |>.integrableOn_compact (isCompact_waveCube (d := d))

/-- **Orthogonality**: `∫ cos(k·x) dk = (2π)^d δ_{x0}`. -/
theorem integral_cos_wavePhase (x : Fin d → ℤ) :
    ∫ k in waveCube d, cos (wavePhase k x) = if x = 0 then (2 * π) ^ d else 0 := by
  split_ifs with hx
  · subst hx
    simp [wavePhase, volume_real_waveCube]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h1 : ∀ n : ℤ, n ≠ 0 →
      ∫ t in Icc (-π) π, Complex.exp (Complex.I * n * t) = 0 := by
    intro n hn
    have hc : Complex.I * n ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hn)
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
      integral_exp_mul_complex hc, div_eq_zero_iff, sub_eq_zero]
    refine Or.inl (Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩)
    push_cast
    ring
  have hprod : ∫ k in waveCube d, ∏ j, Complex.exp (Complex.I * x j * k j) = 0 := by
    rw [volume_restrict_waveCube,
      integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun j (t : ℝ) => Complex.exp (Complex.I * x j * t))]
    exact prod_eq_zero (Finset.mem_univ i) (h1 _ hi)
  have hint : IntegrableOn (fun k : Fin d → ℝ => ∏ j, Complex.exp (Complex.I * x j * k j))
      (waveCube d) :=
    (by fun_prop : Continuous fun k : Fin d → ℝ => ∏ j, Complex.exp (Complex.I * x j * k j))
      |>.continuousOn.integrableOn_compact (isCompact_waveCube (d := d))
  have hre : ∀ k : Fin d → ℝ, (∏ j, Complex.exp (Complex.I * x j * k j)).re
      = cos (wavePhase k x) := by
    intro k
    have e : ∑ j, Complex.I * x j * k j = (wavePhase k x : ℂ) * Complex.I := by
      rw [wavePhase, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [← Complex.exp_sum, e, Complex.exp_ofReal_mul_I_re]
  have h := integral_re (𝕜 := ℂ) hint
  rw [hprod] at h
  simpa only [RCLike.re_to_complex, hre, Complex.zero_re] using h

private theorem sum_cos_step (k : Fin d → ℝ) (x : Fin d → ℤ) [NeZero d] :
    ∑ e : Fin d × Bool, cos (wavePhase k (x + latticeStep e))
      = 2 * d * latticeSymbol k * cos (wavePhase k x) := by
  have hphase : ∀ e : Fin d × Bool, wavePhase k (x + latticeStep e)
      = wavePhase k x + k e.1 * (if e.2 then 1 else -1) := by
    intro e
    have h : wavePhase k (latticeStep e) = k e.1 * (if e.2 then 1 else -1) := by
      unfold wavePhase latticeStep
      rw [sum_eq_single e.1]
      · cases e.2 <;> simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [← h]
    unfold wavePhase
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      rw [Pi.add_apply, Int.cast_add, mul_add]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [Fintype.sum_prod_type, latticeSymbol, mul_assoc (2 : ℝ), mul_inv_cancel_left₀ hd, mul_sum,
    sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [hphase, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg,
    cos_add, cos_neg, sin_neg]
  ring

/-- **The resolvent equation**: `(1 + λ) G_λ - P G_λ = δ`. -/
theorem latticeGreen_resolvent [NeZero d] {lam : ℝ} (hl : 0 < lam) (x : Fin d → ℤ) :
    (1 + lam) * latticeGreen d lam x
        - (2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool, latticeGreen d lam (x + latticeStep e)
      = if x = 0 then 1 else 0 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hπ : (2 * π) ^ d ≠ 0 := pow_ne_zero _ (by positivity)
  have h : ∫ k in waveCube d, cos (wavePhase k x)
      = (1 + lam) * (∫ k in waveCube d, cos (wavePhase k x) / (1 - latticeSymbol k + lam))
        - (2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool, ∫ k in waveCube d,
          cos (wavePhase k (x + latticeStep e)) / (1 - latticeSymbol k + lam) := by
    rw [← integral_finsetSum _ fun e _ => integrableOn_cos_div hl _, ← integral_const_mul,
      ← integral_const_mul, ← integral_sub ((integrableOn_cos_div hl x).const_mul _)
        ((integrable_finsetSum _ fun e _ => integrableOn_cos_div hl _).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have := (denom_pos hl k).ne'
    simp only [← sum_div, sum_cos_step]
    field_simp
    ring
  unfold latticeGreen
  rw [← sum_div, mul_div_assoc', mul_div_assoc', ← sub_div, ← h, integral_cos_wavePhase]
  split_ifs
  · exact div_self hπ
  · exact zero_div _

theorem latticeGreen_zero_pos {lam : ℝ} (hl : 0 < lam) : 0 < latticeGreen d lam 0 := by
  refine div_pos ?_ (by positivity)
  have h0 : ∀ k : Fin d → ℝ, cos (wavePhase k 0) = 1 := fun k => by simp [wavePhase]
  have hle : ∀ k : Fin d → ℝ, 1 / (2 + lam) ≤ 1 / (1 - latticeSymbol k + lam) := by
    intro k
    refine one_div_le_one_div_of_le (denom_pos hl k) ?_
    have h : -1 ≤ latticeSymbol k := by
      have h := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (f := fun _ : Fin d => (-1 : ℝ))
        (g := fun i => cos (k i)) fun i _ => neg_one_le_cos _) (inv_nonneg.2 (Nat.cast_nonneg d))
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one, mul_neg] at h
      exact (neg_le_neg inv_mul_le_one).trans h
    linarith
  simp only [h0]
  have h := setIntegral_mono_on (integrableOn_const (isCompact_waveCube (d := d)).measure_lt_top.ne)
    (by simpa only [h0] using integrableOn_cos_div hl (0 : Fin d → ℤ))
    measurableSet_waveCube fun k _ => hle k
  rw [setIntegral_const, volume_real_waveCube, smul_eq_mul] at h
  exact lt_of_lt_of_le (by positivity) h

/-! ### The Laplace transform of the absorbed walk -/

variable [NeZero d]

private theorem integrableOn_exp_mul_absorbed {lam : ℝ} (hl : 0 < lam) (x : Fin d → ℤ) :
    IntegrableOn (fun t => exp (-lam * t) * absorbedSolution d (t / 2) x) (Ioi 0) := by
  have hc : Continuous fun t => absorbedSolution d t x :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_absorbedSolution x t).continuousAt
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hl)
    ((by fun_prop : Continuous fun t => exp (-lam * t)).mul
      (hc.comp (by fun_prop))).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht2 : 0 ≤ t / 2 := by
    have := mem_Ioi.1 ht
    linarith
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (absorbedSolution_nonneg ht2 x)]
  exact mul_le_of_le_one_right (exp_pos _).le (absorbedSolution_le_one ht2 x)

private theorem laplace_absorbed_eq {lam : ℝ} (hl : 0 < lam) (x : Fin d → ℤ) :
    lam * ∫ t in Ioi (0 : ℝ), exp (-lam * t) * absorbedSolution d (t / 2) x
      = 1 - latticeGreen d lam x / latticeGreen d lam 0 := by
  set u : (Fin d → ℤ) → ℝ := fun x =>
    lam * ∫ t in Ioi (0 : ℝ), exp (-lam * t) * absorbedSolution d (t / 2) x with hu
  have hu0 : u 0 = 0 := by
    simp only [hu, absorbedSolution_origin, mul_zero, integral_zero]
  have hu1 : ∀ x, |u x| ≤ 1 := by
    intro x
    have h1 : ∫ t in Ioi (0 : ℝ), exp (-lam * t) = lam⁻¹ := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.2 hl), mul_zero, exp_zero, neg_div_neg_eq, one_div]
    have h0 : 0 ≤ ∫ t in Ioi (0 : ℝ), exp (-lam * t) * absorbedSolution d (t / 2) x :=
      setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (exp_pos _).le (absorbedSolution_nonneg (by
          have := mem_Ioi.1 ht
          linarith) x)
    have h2 := setIntegral_mono_on (integrableOn_exp_mul_absorbed hl x)
      (exp_neg_integrableOn_Ioi 0 hl) measurableSet_Ioi fun t ht => by
        have ht2 : 0 ≤ t / 2 := by
          have := mem_Ioi.1 ht
          linarith
        exact mul_le_of_le_one_right (exp_pos _).le (absorbedSolution_le_one ht2 x)
    rw [h1] at h2
    simp only [hu]
    rw [abs_of_nonneg (mul_nonneg hl.le h0)]
    exact (mul_le_mul_of_nonneg_left h2 hl.le).trans_eq (mul_inv_cancel₀ hl.ne')
  -- the equation of the transform
  have hueq : ∀ x ≠ 0, (1 + lam) * u x
      - (2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool, u (x + latticeStep e) = lam := by
    intro x hx
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    set I : (Fin d → ℤ) → ℝ := fun x =>
      ∫ t in Ioi (0 : ℝ), exp (-lam * t) * absorbedSolution d (t / 2) x with hI
    have hder : ∀ t : ℝ, HasDerivAt (fun t => exp (-lam * t) * absorbedSolution d (t / 2) x)
        (-(1 + lam) * (exp (-lam * t) * absorbedSolution d (t / 2) x)
          + (2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool,
            exp (-lam * t) * absorbedSolution d (t / 2) (x + latticeStep e)) t := by
      intro t
      have h1 := ((hasDerivAt_id t).const_mul (-lam)).exp
      have h2 := (hasDerivAt_absorbedSolution x (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
      refine (h1.mul h2).congr_deriv ?_
      simp only [id, Function.comp_apply, absorbedGen, ite_eq_right hx, sum_sub_distrib]
      rw [← mul_sum, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast
      field_simp
      ring
    have hint : IntegrableOn (fun t => -(1 + lam) * (exp (-lam * t)
          * absorbedSolution d (t / 2) x) + (2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool,
          exp (-lam * t) * absorbedSolution d (t / 2) (x + latticeStep e)) (Ioi 0) :=
      ((integrableOn_exp_mul_absorbed hl x).const_mul _).add
        ((integrable_finsetSum _ fun e _ => integrableOn_exp_mul_absorbed hl _).const_mul _)
    have htop : Tendsto (fun t => exp (-lam * t) * absorbedSolution d (t / 2) x) atTop (𝓝 0) := by
      have he : Tendsto (fun t => exp (-lam * t)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hl))
      refine squeeze_zero' ?_ ?_ he
      · filter_upwards [eventually_ge_atTop 0] with t ht
        exact mul_nonneg (exp_pos _).le (absorbedSolution_nonneg (by linarith) x)
      · filter_upwards [eventually_ge_atTop 0] with t ht
        exact mul_le_of_le_one_right (exp_pos _).le (absorbedSolution_le_one (by linarith) x)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hder t) hint htop
    rw [integral_add ((integrableOn_exp_mul_absorbed hl x).const_mul _)
        ((integrable_finsetSum _ fun e _ => integrableOn_exp_mul_absorbed hl _).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun e _ => integrableOn_exp_mul_absorbed hl _, zero_div,
      absorbedSolution_time_zero, ite_eq_right hx, mul_zero, exp_zero, one_mul] at h
    have hux : ∀ y, u y = lam * I y := fun y => rfl
    have h' : -(1 + lam) * I x + (2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool, I (x + latticeStep e)
        = 0 - 1 := h
    simp only [hux, ← mul_sum]
    linear_combination (-lam) * h'
  -- uniqueness of bounded solutions
  set w : (Fin d → ℤ) → ℝ := fun x =>
    u x - (1 - latticeGreen d lam x / latticeGreen d lam 0) with hw
  have hG := (latticeGreen_zero_pos (d := d) hl).ne'
  have hw0 : w 0 = 0 := by
    simp only [hw, hu0, div_self hG, sub_self]
  have hweq : ∀ x ≠ 0, w x
      = (1 + lam)⁻¹ * ((2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool, w (x + latticeStep e)) := by
    intro x hx
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    have h1 := hueq x hx
    have h2 := latticeGreen_resolvent hl x
    rw [ite_eq_right hx] at h2
    have h3 : ∑ e : Fin d × Bool, w (x + latticeStep e)
        = (∑ e : Fin d × Bool, u (x + latticeStep e)) - 2 * d
          + (∑ e : Fin d × Bool, latticeGreen d lam (x + latticeStep e))
            / latticeGreen d lam 0 := by
      simp only [hw, sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      ring
    have hl1 : 1 + lam ≠ 0 := by linarith
    rw [eq_inv_mul_iff_mul_eq₀ hl1, h3]
    simp only [hw]
    field_simp at h1 h2 ⊢
    linear_combination latticeGreen d lam 0 * h1 + h2
  have hbdd : BddAbove (range fun x => |w x|) := by
    refine ⟨1 + (1 + ‖boundedOnLattice (d := d) (fun x => latticeGreen d lam x)
      (∫ k in waveCube d, 1 / (1 - latticeSymbol k + lam)) ?_‖ / latticeGreen d lam 0), ?_⟩
    swap
    · rintro _ ⟨x, rfl⟩
      refine (abs_sub _ _).trans (add_le_add (hu1 x) ((abs_sub _ _).trans ?_))
      rw [abs_one, abs_div, abs_of_pos (latticeGreen_zero_pos hl)]
      exact add_le_add_right (div_le_div_of_nonneg_right (abs_apply_le_norm
        (boundedOnLattice (d := d) (fun x => latticeGreen d lam x) _ _) x)
        (latticeGreen_zero_pos hl).le) _
    · intro x
      have hpos : ∀ k : Fin d → ℝ, 0 ≤ 1 / (1 - latticeSymbol k + lam) := fun k =>
        (one_div_pos.2 (denom_pos hl k)).le
      have h1 : |latticeGreen d lam x|
          ≤ (∫ k in waveCube d, 1 / (1 - latticeSymbol k + lam)) / (2 * π) ^ d := by
        unfold latticeGreen
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 * π) ^ d)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
          (integrableOn_cos_div hl x).abs ?_ measurableSet_waveCube fun k _ => ?_)
        · simpa [wavePhase] using integrableOn_cos_div hl (0 : Fin d → ℤ)
        · rw [abs_div, abs_of_pos (denom_pos hl k)]
          exact div_le_div_of_nonneg_right (abs_cos_le_one _) (denom_pos hl k).le
      refine h1.trans (div_le_self (setIntegral_nonneg measurableSet_waveCube fun k _ => hpos k)
        (one_le_pow₀ ?_))
      linarith [pi_gt_three]
  have hM : ∀ x, |w x| ≤ ⨆ x, |w x| := fun x => le_ciSup hbdd x
  have hM0 : 0 ≤ ⨆ x, |w x| := (abs_nonneg _).trans (hM 0)
  have hstep : ∀ x, |w x| ≤ (1 + lam)⁻¹ * ⨆ x, |w x| := by
    intro x
    have hinv : 0 ≤ (1 + lam)⁻¹ := inv_nonneg.2 (by linarith)
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hw0, abs_zero]
      exact mul_nonneg hinv hM0
    have h2d : (0 : ℝ) ≤ (2 * d : ℝ)⁻¹ := by positivity
    rw [hweq x hx, abs_mul, abs_mul, abs_of_nonneg hinv, abs_of_nonneg h2d]
    refine mul_le_mul_of_nonneg_left ?_ hinv
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun e _ => hM _)) h2d).trans_eq ?_
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast
    field_simp
  have hsup := ciSup_le hstep
  have hzero : ⨆ x, |w x| ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hsup (by linarith : (0 : ℝ) ≤ 1 + lam)
    rw [mul_inv_cancel_left₀ (by linarith : (1 : ℝ) + lam ≠ 0)] at h
    nlinarith
  have h := abs_nonpos_iff.1 ((hM x).trans hzero)
  exact sub_eq_zero.1 h

/-- The absorbed walk has a limit at large times. -/
theorem exists_tendsto_absorbedSolution (x : Fin d → ℤ) :
    ∃ L, Tendsto (fun t => absorbedSolution d t x) atTop (𝓝 L) := by
  set f : ℝ → ℝ := fun t => absorbedSolution d (max t 0) x with hf
  have hanti : Antitone f := fun a b h =>
    antitoneOn_absorbedSolution x (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 h)
  have hbdd : BddBelow (range f) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact absorbedSolution_nonneg (le_max_right _ _) x⟩
  refine ⟨_, (tendsto_atTop_ciInf hanti hbdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hf]
  simp only [max_eq_left ht]

/-- **The limit at large times** is the limit for `λ → 0` of `1 - G_λ(x)/G_λ(0)`. -/
theorem tendsto_absorbedSolution_of_tendsto_ratio (x : Fin d → ℤ) {L : ℝ}
    (hL : Tendsto (fun lam => 1 - latticeGreen d lam x / latticeGreen d lam 0) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t => absorbedSolution d t x) atTop (𝓝 L) := by
  obtain ⟨L', hL'⟩ := exists_tendsto_absorbedSolution x
  have hc : Continuous fun t => absorbedSolution d t x :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_absorbedSolution x t).continuousAt
  have habel : Tendsto (fun lam => ∫ s in Ioi (0 : ℝ),
      exp (-s) * absorbedSolution d (s / lam / 2) x) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), exp (-s) * L')) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => exp (-s))
      (Eventually.of_forall fun lam => ((by fun_prop : Continuous fun s : ℝ => exp (-s)).mul
        (hc.comp (by fun_prop))).aestronglyMeasurable) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with lam hl
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      have h : 0 ≤ s / lam / 2 := by
        have := mem_Ioi.1 hs
        have := mem_Ioi.1 hl
        positivity
      rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le,
        Real.norm_of_nonneg (absorbedSolution_nonneg h x)]
      exact mul_le_of_le_one_right (exp_pos _).le (absorbedSolution_le_one h x)
    · simpa only [neg_one_mul] using (exp_neg_integrableOn_Ioi 0 one_pos).integrable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      refine (hL'.comp ?_).const_mul _
      have h : Tendsto (fun lam : ℝ => s / 2 * lam⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos (mem_Ioi.1 hs))
      exact h.congr fun lam => by ring
  have hI : ∫ s in Ioi (0 : ℝ), exp (-s) * L' = L' := by
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  rw [hI] at habel
  have h : Tendsto (fun lam => 1 - latticeGreen d lam x / latticeGreen d lam 0) (𝓝[>] 0)
      (𝓝 L') := by
    refine habel.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hl
    have hl0 : 0 < lam := hl
    rw [← laplace_absorbed_eq hl0]
    have h := integral_comp_mul_left_Ioi
      (fun s => exp (-s) * absorbedSolution d (s / lam / 2) x) 0 hl0
    rw [mul_zero, smul_eq_mul] at h
    have e : (fun t => exp (-(lam * t)) * absorbedSolution d (lam * t / lam / 2) x)
        = fun t => exp (-lam * t) * absorbedSolution d (t / 2) x := by
      funext t
      rw [mul_div_cancel_left₀ _ hl0.ne', neg_mul]
    rw [e] at h
    rw [h, mul_inv_cancel_left₀ hl0.ne']
  exact tendsto_nhds_unique hL h ▸ hL'

/-! ### Recurrence in one and two dimensions -/

private theorem le_integral_inv_denom (hd : d ≤ 2) (n : ℕ) {lam : ℝ} (hl : 0 < lam)
    (hln : lam ≤ (1 / 4) ^ n) :
    (n : ℝ) / 3 ≤ ∫ k in waveCube d, 1 / (1 - latticeSymbol k + lam) := by
  set C : ℕ → Set (Fin d → ℝ) := fun j => univ.pi fun _ => Icc 0 ((1 / 2) ^ j) with hC
  set S : ℕ → Set (Fin d → ℝ) := fun j => C j \ C (j + 1) with hS
  have hmono : Antitone C := fun a b h => pi_mono fun _ _ => Icc_subset_Icc le_rfl
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
  have hCm : ∀ j, MeasurableSet (C j) := fun j => MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hvol : ∀ j, volume.real (C j) = ((1 / 2 : ℝ) ^ j) ^ d := by
    intro j
    have h : volume (C j) = ∏ _i : Fin d, volume (Icc (0 : ℝ) ((1 / 2) ^ j)) := volume_pi_pi _
    rw [Measure.real, h, prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hsub : ∀ j, S j ⊆ waveCube d := fun j => sdiff_subset.trans (pi_mono fun _ _ =>
    Icc_subset_Icc (by linarith [pi_pos])
      ((pow_le_one₀ (by norm_num) (by norm_num)).trans (by linarith [pi_gt_three])))
  have hdisj : (↑(range n) : Set ℕ).PairwiseDisjoint S := by
    intro a _ b _ hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact disjoint_left.2 fun k hk hk' => hk.2 (hmono (show a + 1 ≤ b by omega) hk'.1)
    · exact disjoint_left.2 fun k hk hk' => hk'.2 (hmono (show b + 1 ≤ a by omega) hk.1)
  have hint : IntegrableOn (fun k : Fin d → ℝ => 1 / (1 - latticeSymbol k + lam)) (waveCube d) := by
    simpa [wavePhase] using integrableOn_cos_div hl (0 : Fin d → ℤ)
  have hpiece : ∀ j ∈ range n, (1 : ℝ) / 3 ≤ ∫ k in S j, 1 / (1 - latticeSymbol k + lam) := by
    intro j hj
    set r : ℝ := (1 / 2) ^ j with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hlr : lam ≤ r ^ 2 := by
      refine hln.trans ?_
      rw [hr, ← pow_mul, mul_comm, pow_mul, show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_range.1 hj).le
    have hlow : ∀ k ∈ S j, 2 / (3 * r ^ 2) ≤ 1 / (1 - latticeSymbol k + lam) := by
      intro k hk
      have h1 : 1 - latticeSymbol k ≤ r ^ 2 / 2 := by
        rw [one_sub_latticeSymbol]
        refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun _ => r ^ 2 / 2) fun i _ => ?_)
          (inv_nonneg.2 (Nat.cast_nonneg d))).trans_eq ?_
        · have hki := hk.1 i (mem_univ i)
          have h2 := one_sub_sq_div_two_le_cos (x := k i)
          have h3 : k i ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hki.1 hki.2 2
          linarith
        · have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ this]
      rw [div_le_div_iff₀ (by positivity) (denom_pos hl k)]
      linarith
    have hSm : MeasurableSet (S j) := (hCm j).diff (hCm _)
    have hfin : volume (S j) ≠ ⊤ :=
      ((measure_mono (hsub j)).trans_lt isCompact_waveCube.measure_lt_top).ne
    have h := setIntegral_mono_on (integrableOn_const hfin) (hint.mono_set (hsub j)) hSm hlow
    rw [setIntegral_const, smul_eq_mul] at h
    refine le_trans ?_ h
    have hv : volume.real (S j) = r ^ d - (r / 2) ^ d := by
      rw [hS]
      dsimp only
      rw [measureReal_sdiff (hmono (Nat.le_succ j)) (hCm _)
        ((measure_mono ((hmono (Nat.zero_le j)))).trans_lt
          (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top).ne, hvol, hvol, pow_succ,
        mul_one_div]
    have hrd : r ^ 2 ≤ r ^ d := pow_le_pow_of_le_one hr0.le hr1 hd
    have hhalf : (r / 2) ^ d ≤ r ^ d / 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) two_pos
        (le_self_pow₀ one_le_two (NeZero.ne d))
    have h2 : r ^ 2 / 2 ≤ volume.real (S j) := by
      rw [hv]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
    have := hr0.ne'
    field_simp
    norm_num
  calc (n : ℝ) / 3 = ∑ _j ∈ range n, (1 : ℝ) / 3 := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ j ∈ range n, ∫ k in S j, 1 / (1 - latticeSymbol k + lam) := sum_le_sum hpiece
    _ = ∫ k in ⋃ j ∈ Finset.range n, S j, 1 / (1 - latticeSymbol k + lam) :=
        (integral_biUnion_finset _ (fun j _ => (hCm j).diff (hCm _)) hdisj
          fun j _ => hint.mono_set (hsub j)).symm
    _ ≤ ∫ k in waveCube d, 1 / (1 - latticeSymbol k + lam) :=
        setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_waveCube).2
          (Eventually.of_forall fun k _ => (one_div_pos.2 (denom_pos hl k)).le))
          (Eventually.of_forall fun k hk => by
            obtain ⟨j, _, hk⟩ := mem_iUnion₂.1 hk
            exact hsub j hk)

private theorem one_sub_cos_wavePhase_le (k : Fin d → ℝ) (hk : k ∈ waveCube d)
    (x : Fin d → ℤ) :
    1 - cos (wavePhase k x) ≤ (π ^ 2 * d / 4 * ∑ i, (x i : ℝ) ^ 2) * (1 - latticeSymbol k) := by
  have h1 : 1 - cos (wavePhase k x) ≤ (∑ i, (x i : ℝ) ^ 2) * (∑ i, k i ^ 2) / 2 := by
    have h := one_sub_sq_div_two_le_cos (x := wavePhase k x)
    have h2 := sum_mul_sq_le_sq_mul_sq univ k fun i => (x i : ℝ)
    rw [mul_comm] at h2
    unfold wavePhase at h ⊢
    linarith
  have h2 : ∑ i, k i ^ 2 ≤ π ^ 2 * d / 2 * (1 - latticeSymbol k) := by
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    have h3 : ∑ i, 2 / π ^ 2 * k i ^ 2 ≤ ∑ i, (1 - cos (k i)) := sum_le_sum fun i _ => by
      have h := cos_le_one_sub_mul_cos_sq (x := k i) (abs_le.2 (hk i (mem_univ i)))
      linarith
    rw [← mul_sum] at h3
    rw [one_sub_latticeSymbol]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ π ^ 2 / 2)
    have e1 : π ^ 2 / 2 * (2 / π ^ 2 * ∑ i, k i ^ 2) = ∑ i, k i ^ 2 := by
      have := pi_pos.ne'
      field_simp
    have e2 : π ^ 2 * d / 2 * ((d : ℝ)⁻¹ * ∑ i, (1 - cos (k i)))
        = π ^ 2 / 2 * ∑ i, (1 - cos (k i)) := by
      field_simp
    rw [e1] at h4
    rwa [e2]
  refine h1.trans ?_
  have h3 := mul_le_mul_of_nonneg_left h2 (sum_nonneg (s := univ) fun i _ => sq_nonneg (x i : ℝ))
  linarith

/-- **In one and two dimensions the absorbed walk tends to `0`**: the walk is recurrent. -/
theorem tendsto_absorbedSolution_recurrent (hd : d ≤ 2) (x : Fin d → ℤ) :
    Tendsto (fun t => absorbedSolution d t x) atTop (𝓝 0) := by
  refine tendsto_absorbedSolution_of_tendsto_ratio x ?_
  set D : ℝ → ℝ := fun lam => ∫ k in waveCube d, 1 / (1 - latticeSymbol k + lam) with hD
  set C := π ^ 2 * d / 4 * ∑ i, (x i : ℝ) ^ 2 with hC
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (sum_nonneg fun i _ => sq_nonneg _)
  have hDtop : Tendsto D (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (3 * M)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (1 / 4) ^ n by positivity)] with lam hl
    have h := le_integral_inv_denom hd n hl.1 hl.2.le
    exact le_trans (by linarith) h
  have hG0 : ∀ lam, latticeGreen d lam 0 = D lam / (2 * π) ^ d := by
    intro lam
    simp [latticeGreen, hD, wavePhase]
  refine squeeze_zero_norm' (a := fun lam => C * (2 * π) ^ d / D lam) ?_
    (hDtop.const_div_atTop _)
  filter_upwards [self_mem_nhdsWithin, hDtop.eventually_gt_atTop 0] with lam hl hDpos
  have hl0 : 0 < lam := hl
  have hint : IntegrableOn (fun k : Fin d → ℝ => 1 / (1 - latticeSymbol k + lam)) (waveCube d) := by
    simpa [wavePhase] using integrableOn_cos_div hl0 (0 : Fin d → ℤ)
  set N := ∫ k in waveCube d, cos (wavePhase k x) / (1 - latticeSymbol k + lam) with hN
  have hdiff : D lam - N = ∫ k in waveCube d,
      (1 - cos (wavePhase k x)) / (1 - latticeSymbol k + lam) := by
    rw [hD, hN, ← integral_sub hint (integrableOn_cos_div hl0 x)]
    simp only [← sub_div]
  have h0 : 0 ≤ D lam - N := by
    rw [hdiff]
    exact setIntegral_nonneg measurableSet_waveCube fun k _ =>
      div_nonneg (sub_nonneg.2 (cos_le_one _)) (denom_pos hl0 k).le
  have h1 : D lam - N ≤ C * (2 * π) ^ d := by
    rw [hdiff]
    have h := setIntegral_mono_on (μ := volume) (s := waveCube d)
      (f := fun k => (1 - cos (wavePhase k x)) / (1 - latticeSymbol k + lam)) (g := fun _ => C)
      (by
        refine (Continuous.div (by fun_prop) (by fun_prop)
          fun k => (denom_pos hl0 k).ne').continuousOn.integrableOn_compact isCompact_waveCube)
      (integrableOn_const (isCompact_waveCube (d := d)).measure_lt_top.ne) measurableSet_waveCube
      fun k hk => by
        rw [div_le_iff₀ (denom_pos hl0 k)]
        refine (one_sub_cos_wavePhase_le k hk x).trans ?_
        exact mul_le_mul_of_nonneg_left (by linarith) hC0
    rwa [setIntegral_const, volume_real_waveCube, smul_eq_mul, mul_comm] at h
  have hratio : 1 - latticeGreen d lam x / latticeGreen d lam 0 = (D lam - N) / D lam := by
    have hπ : (2 * π) ^ d ≠ 0 := pow_ne_zero _ (by positivity)
    rw [hG0, latticeGreen, ← hN, div_div_div_cancel_right₀ hπ, sub_div, div_self hDpos.ne']
  rw [hratio, Real.norm_of_nonneg (div_nonneg h0 hDpos.le)]
  exact div_le_div_of_nonneg_right h1 hDpos.le

/-! ### Transience in three and more dimensions -/

private theorem integrableOn_abs_rpow :
    IntegrableOn (fun t : ℝ => |t| ^ (-(2 / 3) : ℝ)) (Icc (-π) π) := by
  have h1 : IntervalIntegrable (fun t : ℝ => |t| ^ (-(2 / 3) : ℝ)) volume 0 π := by
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π)
      (r := -(2 / 3)) (by norm_num)).congr fun t ht => ?_
    rw [uIoc_of_le pi_pos.le] at ht
    rw [abs_of_pos ht.1]
  have h2 : IntervalIntegrable (fun t : ℝ => |t| ^ (-(2 / 3) : ℝ)) volume (-π) 0 := by
    have h := ((IntervalIntegrable.iff_comp_neg).1 h1).symm
    simpa only [abs_neg, neg_zero] using h
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).1 (h2.trans h1)

private theorem three_mul_le_sum_sq {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    3 * ((|a| ^ (-(2 / 3) : ℝ) * |b| ^ (-(2 / 3) : ℝ) * |c| ^ (-(2 / 3) : ℝ))⁻¹)
      ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have key : ∀ t : ℝ, t ≠ 0 → (|t| ^ (-(2 / 3) : ℝ))⁻¹ = (|t| ^ (2 / 3 : ℝ))
      ∧ (|t| ^ (2 / 3 : ℝ)) ^ 3 = t ^ 2 := by
    intro t _
    refine ⟨by rw [rpow_neg (abs_nonneg t), inv_inv], ?_⟩
    rw [← rpow_natCast, ← rpow_mul (abs_nonneg t),
      show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_abs]
  rw [mul_inv, mul_inv, (key a ha).1, (key b hb).1, (key c hc).1, ← (key a ha).2,
    ← (key b hb).2, ← (key c hc).2]
  set x := |a| ^ (2 / 3 : ℝ)
  set y := |b| ^ (2 / 3 : ℝ)
  set z := |c| ^ (2 / 3 : ℝ)
  have hx : 0 ≤ x := rpow_nonneg (abs_nonneg _) _
  have hy : 0 ≤ y := rpow_nonneg (abs_nonneg _) _
  have hz : 0 ≤ z := rpow_nonneg (abs_nonneg _) _
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
    (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x)))]

omit [NeZero d] in
private theorem ae_ne_zero_waveCube :
    ∀ᵐ k ∂volume.restrict (waveCube d), ∀ i, k i ≠ 0 := by
  refine ae_restrict_of_ae (ae_all_iff.2 fun i => ?_)
  have h : volume {k : Fin d → ℝ | k i = 0} = 0 := by
    rw [volume_pi]
    exact Measure.pi_hyperplane _ i 0
  exact compl_mem_ae_iff.2 h |> fun h => by
    filter_upwards [h] with k hk
    exact hk

/-- **In three and more dimensions `1/(1 - φ)` is integrable.** -/
theorem integrable_inv_one_sub_latticeSymbol (hd : 3 ≤ d) :
    IntegrableOn (fun k : Fin d → ℝ => (1 - latticeSymbol k)⁻¹) (waveCube d) := by
  set i₀ : Fin d := ⟨0, by omega⟩ with h₀
  set i₁ : Fin d := ⟨1, by omega⟩ with h₁
  set i₂ : Fin d := ⟨2, by omega⟩ with h₂
  have h01 : i₀ ≠ i₁ := by simp [h₀, h₁]
  have h02 : i₀ ≠ i₂ := by simp [h₀, h₂]
  have h12 : i₁ ≠ i₂ := by simp [h₁, h₂]
  set s : Finset (Fin d) := {i₀, i₁, i₂} with hs
  set g : Fin d → ℝ → ℝ := fun i t => if i ∈ s then |t| ^ (-(2 / 3) : ℝ) else 1 with hg
  have hgint : Integrable (fun k : Fin d → ℝ => ∏ i, g i (k i)) (volume.restrict (waveCube d)) := by
    rw [volume_restrict_waveCube]
    refine Integrable.fintype_prod fun i => ?_
    simp only [hg]
    split_ifs
    exacts [integrableOn_abs_rpow, integrableOn_const (measure_Icc_lt_top.ne)]
  refine Integrable.mono' (hgint.const_mul (π ^ 2 * d / 6))
    ((by fun_prop : Measurable fun k : Fin d → ℝ => (1 - latticeSymbol k)⁻¹).aestronglyMeasurable)
    ?_
  filter_upwards [ae_ne_zero_waveCube, ae_restrict_mem measurableSet_waveCube] with k hk hkc
  have hprod : ∏ i, g i (k i) = |k i₀| ^ (-(2 / 3) : ℝ) * |k i₁| ^ (-(2 / 3) : ℝ)
      * |k i₂| ^ (-(2 / 3) : ℝ) := by
    simp only [hg]
    rw [Finset.prod_ite_mem, Finset.univ_inter, hs, Finset.prod_insert (by simp [h01, h02]),
      Finset.prod_insert (by simpa using h12)]
    simp [mul_assoc]
  set P := ∏ i, g i (k i) with hP
  have hP0 : 0 < P := by
    rw [hprod]
    have := abs_pos.2 (hk i₀)
    have := abs_pos.2 (hk i₁)
    have := abs_pos.2 (hk i₂)
    positivity
  have h3 : 3 * P⁻¹ ≤ ∑ i, k i ^ 2 := by
    rw [hprod]
    refine (three_mul_le_sum_sq (hk i₀) (hk i₁) (hk i₂)).trans ?_
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => sq_nonneg (k i)
    rwa [hs, sum_insert (by simp [h01, h02]), sum_insert (by simpa using h12), sum_singleton,
      ← add_assoc] at h
  have hd0 : (0 : ℝ) < d := by
    have : 0 < d := by omega
    exact_mod_cast this
  have h4 : 2 / π ^ 2 / d * ∑ i, k i ^ 2 ≤ 1 - latticeSymbol k := by
    have h5 : ∑ i, 2 / π ^ 2 * k i ^ 2 ≤ ∑ i, (1 - cos (k i)) := sum_le_sum fun i _ => by
      have h := cos_le_one_sub_mul_cos_sq (x := k i) (abs_le.2 (hkc i (mem_univ i)))
      linarith
    rw [← mul_sum] at h5
    rw [one_sub_latticeSymbol, div_mul_eq_mul_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hd0.le)
  have h6 : 6 / (π ^ 2 * d) * P⁻¹ ≤ 1 - latticeSymbol k := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4)
    have := pi_pos.ne'
    field_simp
    ring
  have h7 : 0 < 6 / (π ^ 2 * d) * P⁻¹ := by
    have := pi_pos
    positivity
  rw [norm_inv, Real.norm_of_nonneg (h7.le.trans h6)]
  refine (inv_anti₀ h7 h6).trans_eq ?_
  rw [mul_inv, inv_inv, inv_div]

/-- `φ < 1` almost everywhere. -/
theorem ae_one_sub_latticeSymbol_pos :
    ∀ᵐ k ∂volume.restrict (waveCube d), 0 < 1 - latticeSymbol k := by
  filter_upwards [ae_ne_zero_waveCube, ae_restrict_mem measurableSet_waveCube] with k hk hkc
  have hi : 0 < d := Nat.pos_of_neZero d
  rw [one_sub_latticeSymbol]
  refine mul_pos (inv_pos.2 (Nat.cast_pos.2 hi)) (sum_pos' (fun i _ =>
    sub_nonneg.2 (cos_le_one _)) ⟨⟨0, hi⟩, Finset.mem_univ _, ?_⟩)
  have h := cos_le_one_sub_mul_cos_sq (x := k ⟨0, hi⟩) (abs_le.2 (hkc _ (mem_univ _)))
  have hk2 : 0 < 2 / π ^ 2 * k ⟨0, hi⟩ ^ 2 := by
    have := pi_pos
    have := hk ⟨0, hi⟩
    positivity
  linarith

theorem integral_inv_one_sub_latticeSymbol_pos (hd : 3 ≤ d) :
    0 < ∫ k in waveCube d, (1 - latticeSymbol k)⁻¹ := by
  have h := setIntegral_mono_ae_restrict (μ := volume) (s := waveCube d)
    (f := fun _ => (1 / 2 : ℝ))
    (integrableOn_const (isCompact_waveCube (d := d)).measure_lt_top.ne)
    (integrable_inv_one_sub_latticeSymbol hd) (by
      filter_upwards [ae_one_sub_latticeSymbol_pos (d := d)] with k hk
      have h : -1 ≤ latticeSymbol k := by
        have h := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
          (f := fun _ : Fin d => (-1 : ℝ)) (g := fun i => cos (k i))
          fun i _ => neg_one_le_cos _) (inv_nonneg.2 (Nat.cast_nonneg d))
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one, mul_neg] at h
        exact (neg_le_neg inv_mul_le_one).trans h
      rw [one_div]
      exact inv_anti₀ hk (by linarith))
  rw [setIntegral_const, volume_real_waveCube, smul_eq_mul] at h
  exact lt_of_lt_of_le (by positivity) h

omit [NeZero d] in
theorem latticeGreen_zero_zero :
    latticeGreen d 0 0 = (∫ k in waveCube d, (1 - latticeSymbol k)⁻¹) / (2 * π) ^ d := by
  simp [latticeGreen, wavePhase, one_div]

/-- **In three and more dimensions** the limit of the absorbed walk is
`∫ (1 - cos k·x)/(1 - φ) / ∫ 1/(1 - φ)`: the walk is transient. -/
theorem tendsto_absorbedSolution_transient (hd : 3 ≤ d) (x : Fin d → ℤ) :
    Tendsto (fun t => absorbedSolution d t x) atTop
      (𝓝 ((∫ k in waveCube d, (1 - cos (wavePhase k x)) / (1 - latticeSymbol k))
        / ∫ k in waveCube d, (1 - latticeSymbol k)⁻¹)) := by
  have hI := integrable_inv_one_sub_latticeSymbol hd
  have hnull := ae_one_sub_latticeSymbol_pos (d := d)
  have hlim : ∀ f : (Fin d → ℝ) → ℝ, Continuous f → (∀ k, |f k| ≤ 2) →
      Tendsto (fun lam => ∫ k in waveCube d, f k / (1 - latticeSymbol k + lam)) (𝓝[>] 0)
        (𝓝 (∫ k in waveCube d, f k / (1 - latticeSymbol k))) := by
    intro f hf hf2
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k => 2 * (1 - latticeSymbol k)⁻¹)
      (Eventually.of_forall fun lam => (hf.measurable.div
        (by fun_prop : Measurable fun k : Fin d → ℝ =>
          1 - latticeSymbol k + lam)).aestronglyMeasurable) ?_ (hI.const_mul 2) ?_
    · filter_upwards [self_mem_nhdsWithin] with lam hl
      have hl0 : 0 < lam := hl
      filter_upwards [hnull] with k hk
      rw [norm_div, Real.norm_of_nonneg (denom_pos hl0 k).le, ← div_eq_mul_inv]
      exact div_le_div₀ zero_le_two (hf2 k) hk (by linarith)
    · filter_upwards [hnull] with k hk
      have h : Tendsto (fun lam : ℝ => 1 - latticeSymbol k + lam) (𝓝[>] 0)
          (𝓝 (1 - latticeSymbol k + 0)) :=
        (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
      rw [add_zero] at h
      exact tendsto_const_nhds.div h hk.ne'
  have hpos := integral_inv_one_sub_latticeSymbol_pos hd
  refine tendsto_absorbedSolution_of_tendsto_ratio x ?_
  have hden := hlim (fun _ => 1) continuous_const fun _ => by norm_num
  have hnum := hlim (fun k => 1 - cos (wavePhase k x)) (by fun_prop) fun k => by
    rw [abs_of_nonneg (sub_nonneg.2 (cos_le_one _))]
    linarith [neg_one_le_cos (wavePhase k x)]
  simp only [one_div] at hden
  refine (hnum.div hden hpos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hl
  have hl0 : 0 < lam := hl
  have hint : IntegrableOn (fun k : Fin d → ℝ => (1 - latticeSymbol k + lam)⁻¹) (waveCube d) := by
    simpa [wavePhase, one_div] using integrableOn_cos_div hl0 (0 : Fin d → ℤ)
  have hD : latticeGreen d lam 0 = (∫ k in waveCube d, (1 - latticeSymbol k + lam)⁻¹)
      / (2 * π) ^ d := by
    simp [latticeGreen, wavePhase, one_div]
  have hsplit : ∫ k in waveCube d, (1 - cos (wavePhase k x)) / (1 - latticeSymbol k + lam)
      = (∫ k in waveCube d, (1 - latticeSymbol k + lam)⁻¹)
        - ∫ k in waveCube d, cos (wavePhase k x) / (1 - latticeSymbol k + lam) := by
    rw [← integral_sub hint (integrableOn_cos_div hl0 x)]
    simp only [sub_div, one_div]
  have hDne : ∫ k in waveCube d, (1 - latticeSymbol k + lam)⁻¹ ≠ 0 := by
    have h := latticeGreen_zero_pos (d := d) hl0
    rw [hD] at h
    intro h0
    rw [h0, zero_div] at h
    exact lt_irrefl _ h
  have hπ : (2 * π) ^ d ≠ 0 := pow_ne_zero _ (by positivity)
  rw [Pi.div_apply, hsplit, hD, latticeGreen, div_div_div_cancel_right₀ hπ, sub_div,
    div_self hDne]

/-- **At a neighbour of the origin** the limit is `1/G(0)`, with
`G(0) = (2π)^{-d} ∫ dk/(1 - φ(k))`. -/
theorem tendsto_absorbedSolution_neighbour (hd : 3 ≤ d) (e : Fin d × Bool) :
    Tendsto (fun t => absorbedSolution d t (latticeStep e)) atTop
      (𝓝 ((2 * π) ^ d / ∫ k in waveCube d, (1 - latticeSymbol k)⁻¹)) := by
  refine (tendsto_absorbedSolution_transient hd (latticeStep e)).trans_eq ?_
  congr 2
  have hcos : ∀ k : Fin d → ℝ, cos (wavePhase k (latticeStep e)) = cos (k e.1) := by
    intro k
    have h : wavePhase k (latticeStep e) = k e.1 * (if e.2 then 1 else -1) := by
      unfold wavePhase latticeStep
      rw [sum_eq_single e.1]
      · cases e.2 <;> simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [h]
    cases e.2 <;> simp
  set N : Fin d → ℝ := fun i => ∫ k in waveCube d, (1 - cos (k i)) / (1 - latticeSymbol k) with hN
  have hI := integrable_inv_one_sub_latticeSymbol hd
  have hNint : ∀ i, IntegrableOn (fun k : Fin d → ℝ => (1 - cos (k i)) / (1 - latticeSymbol k))
      (waveCube d) := by
    intro i
    refine Integrable.mono' (hI.norm.const_mul 2)
      ((by fun_prop : Measurable fun k : Fin d → ℝ =>
        (1 - cos (k i)) / (1 - latticeSymbol k)).aestronglyMeasurable)
      (Eventually.of_forall fun k => ?_)
    rw [norm_div, norm_inv, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (cos_le_one _))]
    linarith [neg_one_le_cos (k i)]
  have hsym : ∀ i j, N i = N j := by
    intro i j
    set σ := Equiv.swap i j with hσ
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) σ
    have happ : ∀ (k : Fin d → ℝ) (a : Fin d),
        (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ) k a = k (σ a) := by
      intro k a
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin d => ℝ) σ k (σ a)
      rwa [show σ (σ a) = a from Equiv.swap_apply_self _ _ _] at h
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ) ⁻¹' waveCube d
        = waveCube d := by
      ext k
      simp only [waveCube, Set.mem_preimage, Set.mem_univ_pi, happ]
      exact ⟨fun h a => by simpa [σ] using h (σ a), fun h a => h (σ a)⟩
    have hsymm : ∀ k : Fin d → ℝ, latticeSymbol (fun a => k (σ a)) = latticeSymbol k :=
      fun k => congrArg ((d : ℝ)⁻¹ * ·) (Equiv.sum_comp σ fun a => cos (k a))
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
      (fun k => (1 - cos (k i)) / (1 - latticeSymbol k)) (waveCube d)
    rw [hpre] at h
    have e1 : ∀ k : Fin d → ℝ, (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ) k
        = fun a => k (σ a) := fun k => funext (happ k)
    simp only [e1, hsymm] at h
    rw [show σ i = j from Equiv.swap_apply_left _ _] at h
    exact h.symm
  have hsum : ∑ i, N i = d * (2 * π) ^ d := by
    rw [← integral_finsetSum _ fun i _ => hNint i]
    have h : ∀ᵐ k ∂volume.restrict (waveCube d),
        ∑ i, (1 - cos (k i)) / (1 - latticeSymbol k) = (d : ℝ) := by
      filter_upwards [ae_ne_zero_waveCube, ae_restrict_mem measurableSet_waveCube] with k hk hkc
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
      have hne : ∑ i, (1 - cos (k i)) ≠ 0 := by
        have hi : (0 : ℕ) < d := by omega
        refine (sum_pos' (fun i _ => sub_nonneg.2 (cos_le_one _))
          ⟨⟨0, hi⟩, Finset.mem_univ _, ?_⟩).ne'
        have h := cos_le_one_sub_mul_cos_sq (x := k ⟨0, hi⟩) (abs_le.2 (hkc _ (mem_univ _)))
        have hk2 : 0 < 2 / π ^ 2 * k ⟨0, hi⟩ ^ 2 := by
          have := pi_pos
          have := hk ⟨0, hi⟩
          positivity
        linarith
      rw [← sum_div, one_sub_latticeSymbol]
      field_simp
    rw [integral_congr_ae h, setIntegral_const, volume_real_waveCube, smul_eq_mul, mul_comm]
  have hall : ∑ i, N i = d * N e.1 := by
    rw [sum_congr rfl fun i _ => hsym i e.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNe : N e.1 = (2 * π) ^ d :=
    mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d)) (hall.symm.trans hsum)
  simp only [hcos]
  exact hNe

end PhysicsMath.Mathematics
