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
positive for `d ≥ 3`: see `LatticeRecurrence.lean`. Pure analysis; no physical assumption is used.

## Main results
- `latticeGreen_resolvent`: `(1 + λ) G - P G = δ`
- `exists_tendsto_absorbedSolution_and_ratio`, `tendsto_absorbedSolution_of_tendsto_ratio`
- `latticeGreen_zero_pos`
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
def latticePhase (k : Fin d → ℝ) (x : Fin d → ℤ) : ℝ := ∑ i, k i * x i

/-- Green's function `G_λ(x)` of the walk. -/
noncomputable def latticeGreen (d : ℕ) (lam : ℝ) (x : Fin d → ℤ) : ℝ :=
  (∫ k in waveCube d, cos (latticePhase k x) / (1 - latticeSymbol k + lam)) / (2 * π) ^ d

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
theorem continuous_latticePhase (x : Fin d → ℤ) : Continuous fun k => latticePhase k x := by
  unfold latticePhase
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

theorem latticeDenom_pos {lam : ℝ} (hl : 0 < lam) (k : Fin d → ℝ) :
    0 < 1 - latticeSymbol k + lam := by
  linarith [latticeSymbol_le_one k]

theorem integrableOn_cos_div {lam : ℝ} (hl : 0 < lam) (x : Fin d → ℤ) :
    IntegrableOn (fun k => cos (latticePhase k x) / (1 - latticeSymbol k + lam)) (waveCube d) :=
  (Continuous.div (by fun_prop) (by fun_prop) fun k => (latticeDenom_pos hl k).ne').continuousOn
    |>.integrableOn_compact (isCompact_waveCube (d := d))

/-- **Orthogonality**: `∫ cos(k·x) dk = (2π)^d δ_{x0}`. -/
theorem integral_cos_latticePhase (x : Fin d → ℤ) :
    ∫ k in waveCube d, cos (latticePhase k x) = if x = 0 then (2 * π) ^ d else 0 := by
  split_ifs with hx
  · subst hx
    simp [latticePhase, volume_real_waveCube]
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
      = cos (latticePhase k x) := by
    intro k
    have e : ∑ j, Complex.I * x j * k j = (latticePhase k x : ℂ) * Complex.I := by
      rw [latticePhase, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [← Complex.exp_sum, e, Complex.exp_ofReal_mul_I_re]
  have h := integral_re (𝕜 := ℂ) hint
  rw [hprod] at h
  simpa only [RCLike.re_to_complex, hre, Complex.zero_re] using h

private theorem sum_cos_step (k : Fin d → ℝ) (x : Fin d → ℤ) [NeZero d] :
    ∑ e : Fin d × Bool, cos (latticePhase k (x + latticeStep e))
      = 2 * d * latticeSymbol k * cos (latticePhase k x) := by
  have hphase : ∀ e : Fin d × Bool, latticePhase k (x + latticeStep e)
      = latticePhase k x + k e.1 * (if e.2 then 1 else -1) := by
    intro e
    have h : latticePhase k (latticeStep e) = k e.1 * (if e.2 then 1 else -1) := by
      unfold latticePhase latticeStep
      rw [sum_eq_single e.1]
      · cases e.2 <;> simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [← h]
    unfold latticePhase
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
  have h : ∫ k in waveCube d, cos (latticePhase k x)
      = (1 + lam) * (∫ k in waveCube d, cos (latticePhase k x) / (1 - latticeSymbol k + lam))
        - (2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool, ∫ k in waveCube d,
          cos (latticePhase k (x + latticeStep e)) / (1 - latticeSymbol k + lam) := by
    rw [← integral_finsetSum _ fun e _ => integrableOn_cos_div hl _, ← integral_const_mul,
      ← integral_const_mul, ← integral_sub ((integrableOn_cos_div hl x).const_mul _)
        ((integrable_finsetSum _ fun e _ => integrableOn_cos_div hl _).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have := (latticeDenom_pos hl k).ne'
    simp only [← sum_div, sum_cos_step]
    field_simp
    ring
  unfold latticeGreen
  rw [← sum_div, mul_div_assoc', mul_div_assoc', ← sub_div, ← h, integral_cos_latticePhase]
  split_ifs
  · exact div_self hπ
  · exact zero_div _

theorem latticeGreen_zero_pos {lam : ℝ} (hl : 0 < lam) : 0 < latticeGreen d lam 0 := by
  refine div_pos ?_ (by positivity)
  have h0 : ∀ k : Fin d → ℝ, cos (latticePhase k 0) = 1 := fun k => by simp [latticePhase]
  have hle : ∀ k : Fin d → ℝ, 1 / (2 + lam) ≤ 1 / (1 - latticeSymbol k + lam) := by
    intro k
    refine one_div_le_one_div_of_le (latticeDenom_pos hl k) ?_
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
        (one_div_pos.2 (latticeDenom_pos hl k)).le
      have h1 : |latticeGreen d lam x|
          ≤ (∫ k in waveCube d, 1 / (1 - latticeSymbol k + lam)) / (2 * π) ^ d := by
        unfold latticeGreen
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 * π) ^ d)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
          (integrableOn_cos_div hl x).abs ?_ measurableSet_waveCube fun k _ => ?_)
        · simpa [latticePhase] using integrableOn_cos_div hl (0 : Fin d → ℤ)
        · rw [abs_div, abs_of_pos (latticeDenom_pos hl k)]
          exact div_le_div_of_nonneg_right (abs_cos_le_one _) (latticeDenom_pos hl k).le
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

/-- **The limit at large times** exists, and it is the limit for `λ → 0` of
`1 - G_λ(x)/G_λ(0)`. -/
theorem exists_tendsto_absorbedSolution_and_ratio (x : Fin d → ℤ) :
    ∃ L, Tendsto (fun t => absorbedSolution d t x) atTop (𝓝 L) ∧
      Tendsto (fun lam => 1 - latticeGreen d lam x / latticeGreen d lam 0) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨L', hL'⟩ := exists_tendsto_absorbedSolution x
  refine ⟨L', hL', ?_⟩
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
  exact h

/-- If `1 - G_λ(x)/G_λ(0)` tends to `L` for `λ → 0`, the absorbed walk tends to `L`. -/
theorem tendsto_absorbedSolution_of_tendsto_ratio (x : Fin d → ℤ) {L : ℝ}
    (hL : Tendsto (fun lam => 1 - latticeGreen d lam x / latticeGreen d lam 0) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t => absorbedSolution d t x) atTop (𝓝 L) := by
  obtain ⟨L', hL', h⟩ := exists_tendsto_absorbedSolution_and_ratio x
  exact tendsto_nhds_unique h hL ▸ hL'

end PhysicsMath.Mathematics
