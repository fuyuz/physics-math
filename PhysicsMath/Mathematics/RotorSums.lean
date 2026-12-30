module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.PowerExponentialIntegrals

/-!
# Sums over the levels `n(n+1)` with the weights `2n+1`

The sums `M_k(x) = Σ_m (n(n+1))^k (2n+1) e^{-n(n+1)x}` over `n = a m + p`: their derivatives in
`x`, their behaviour `x^{k+1} M_k(x) → k!/a` as `x → 0`, and bounds for large `x`. Pure
mathematics; no physical assumption is used.

## Main results
- `hasDerivAt_rotorMoment`, `tendsto_pow_mul_rotorMoment`, `rotorMoment_le_exp_mul`
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace PhysicsMath.Mathematics

/-- The term `(n(n+1))^k (2n+1) e^{-n(n+1)x}`. -/
noncomputable def rotorTerm (k n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) * (n + 1)) ^ k * (2 * n + 1) * exp (-((n : ℝ) * (n + 1) * x))

/-- `M_k(x) = Σ_m (n(n+1))^k (2n+1) e^{-n(n+1)x}` over `n = a m + p`. -/
noncomputable def rotorMoment (a p k : ℕ) (x : ℝ) : ℝ := ∑' m, rotorTerm k (a * m + p) x

theorem rotorTerm_nonneg (k n : ℕ) (x : ℝ) : 0 ≤ rotorTerm k n x := by
  unfold rotorTerm
  positivity

theorem summable_rotorTerm {x : ℝ} (hx : 0 < x) (k : ℕ) : Summable fun n => rotorTerm k n x := by
  have h := ((summable_nat_add_iff 1).2
    (summable_pow_mul_exp_neg_nat_mul (2 * k + 1) hx)).mul_left (2 * exp x)
  refine Summable.of_nonneg_of_le (fun n => rotorTerm_nonneg k n x) (fun n => ?_) h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ((n : ℝ) * (n + 1)) ^ k * (2 * n + 1) ≤ 2 * ((n : ℝ) + 1) ^ (2 * k + 1) := by
    have h2 : ((n : ℝ) * (n + 1)) ^ k ≤ ((n : ℝ) + 1) ^ (2 * k) := by
      rw [pow_mul, sq]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) k
    rw [pow_succ]
    refine (mul_le_mul h2 (show (2 : ℝ) * n + 1 ≤ 2 * (n + 1) by linarith) (by positivity)
      (by positivity)).trans_eq ?_
    ring
  have h3 : exp (-((n : ℝ) * (n + 1) * x)) ≤ exp x * exp (-x * (n + 1 : ℕ)) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have : (n : ℝ) ≤ n * (n + 1) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · exact le_mul_of_one_le_right hn (by linarith)
    have := mul_le_mul_of_nonneg_right this hx.le
    push_cast
    linear_combination this
  refine (mul_le_mul h1 h3 (exp_pos _).le (by positivity)).trans_eq ?_
  push_cast
  ring

theorem summable_rotorTerm_progression {x : ℝ} (hx : 0 < x) {a : ℕ} (ha : 0 < a) (p k : ℕ) :
    Summable fun m => rotorTerm k (a * m + p) x :=
  (summable_rotorTerm hx k).comp_injective fun m m' h => by
    exact Nat.eq_of_mul_eq_mul_left ha (by omega)

private theorem hasDerivAt_rotorTerm (k n : ℕ) (x : ℝ) :
    HasDerivAt (rotorTerm k n) (-rotorTerm (k + 1) n x) x := by
  have h := ((((hasDerivAt_id x).const_mul ((n : ℝ) * (n + 1))).neg).exp).const_mul
    (((n : ℝ) * (n + 1)) ^ k * (2 * n + 1))
  refine h.congr_deriv ?_
  simp only [rotorTerm, id_eq, Pi.neg_apply]
  ring

/-- `dM_k/dx = -M_{k+1}`. -/
theorem hasDerivAt_rotorMoment {a : ℕ} (ha : 0 < a) (p k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rotorMoment a p k) (-rotorMoment a p (k + 1) x) x := by
  have h2 : 0 < x / 2 := half_pos hx
  have hb : ∀ (m : ℕ) (y : ℝ), y ∈ Ioi (x / 2) →
      ‖-rotorTerm (k + 1) (a * m + p) y‖ ≤ rotorTerm (k + 1) (a * m + p) (x / 2) := by
    intro m y hy
    rw [norm_neg, norm_of_nonneg (rotorTerm_nonneg _ _ _)]
    unfold rotorTerm
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact mul_le_mul_of_nonneg_left (le_of_lt hy) (by positivity)
  have h := hasDerivAt_tsum_of_isPreconnected (summable_rotorTerm_progression h2 ha p (k + 1))
    isOpen_Ioi (convex_Ioi (x / 2)).isPreconnected
    (fun m y _ => hasDerivAt_rotorTerm k (a * m + p) y) hb (half_lt_self hx)
    (summable_rotorTerm_progression hx ha p k) (half_lt_self hx)
  rwa [tsum_neg] at h

/-! ### Small `x` -/

/-- The integral of a step function is the sum. -/
private theorem hasSum_setIntegral_floor {h : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hint : IntegrableOn (fun s : ℝ => h ⌊s * c⌋₊) (Ioi (0 : ℝ))) :
    HasSum h (c * ∫ s : ℝ in Ioi 0, h ⌊s * c⌋₊) := by
  have hint' : IntegrableOn (fun t : ℝ => h ⌊t⌋₊) (Ioi (0 : ℝ)) := by
    have := (integrableOn_Ioi_comp_mul_right_iff (fun t : ℝ => h ⌊t⌋₊) 0 hc).1 hint
    rwa [zero_mul] at this
  have e : c * ∫ s : ℝ in Ioi 0, h ⌊s * c⌋₊ = ∫ t : ℝ in Ioi 0, h ⌊t⌋₊ := by
    rw [integral_comp_mul_right_Ioi (fun t : ℝ => h ⌊t⌋₊) 0 hc, zero_mul, smul_eq_mul,
      mul_inv_cancel_left₀ hc.ne']
  rw [e, ← integral_Ici_eq_integral_Ioi]
  have hU : ⋃ m : ℕ, Ico (m : ℝ) (m + 1) = Ici 0 := by
    ext t
    simp only [mem_iUnion, mem_Ico, mem_Ici]
    constructor
    · rintro ⟨m, hm, -⟩
      exact (Nat.cast_nonneg m).trans hm
    · intro ht
      exact ⟨⌊t⌋₊, Nat.floor_le ht, Nat.lt_floor_add_one t⟩
  have hd : Pairwise (Function.onFun Disjoint fun m : ℕ => Ico (m : ℝ) (m + 1)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun t h1 h2 => hij ?_
    rw [← Nat.floor_eq_on_Ico i t h1, ← Nat.floor_eq_on_Ico j t h2]
  have hi : IntegrableOn (fun t : ℝ => h ⌊t⌋₊) (⋃ m : ℕ, Ico (m : ℝ) (m + 1)) := by
    rw [hU]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).2 hint'
  have hs := hasSum_integral_iUnion (fun m => measurableSet_Ico) hd hi
  rw [hU] at hs
  have e' : ∀ m : ℕ, ∫ t in Ico (m : ℝ) (m + 1), h ⌊t⌋₊ = h m := by
    intro m
    have : EqOn (fun t : ℝ => h ⌊t⌋₊) (fun _ => h m) (Ico (m : ℝ) (m + 1)) := fun t ht => by
      simp only
      rw [Nat.floor_eq_on_Ico m t ht]
    rw [setIntegral_congr_fun measurableSet_Ico this, setIntegral_const, Real.volume_real_Ico,
      add_sub_cancel_left, max_eq_left zero_le_one, one_smul]
  simpa only [e'] using hs

private theorem integrableOn_polynomial_mul_exp_neg (q : Polynomial ℝ) :
    IntegrableOn (fun s => q.eval s * exp (-s)) (Ioi 0) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_mul]
    exact hp.add hq
  | monomial n c =>
    have h := (integrableOn_pow_mul_exp_neg one_pos n).const_mul c
    simp only [one_mul] at h
    simp only [Polynomial.eval_monomial, mul_assoc]
    exact h

/-- `∫₀^∞ 2 s^{2k+1} e^{-s²} ds = k!`. -/
private theorem integral_two_mul_pow_mul_exp_neg_sq (k : ℕ) :
    ∫ s in Ioi (0 : ℝ), 2 * s ^ (2 * k + 1) * exp (-s ^ 2) = k.factorial := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * k + 1 : ℕ)) two_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)])
  simp only [rpow_natCast, rpow_two] at h
  have e : (((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = k + 1 := by
    push_cast
    ring
  rw [e, Gamma_nat_eq_factorial] at h
  simp only [mul_assoc]
  rw [integral_const_mul, h]
  ring

/-- The position of `n √x`, where `n = a ⌊s / (a √x)⌋ + p`: it is within `a √x` of `s` from
below and within `p √x` from above. -/
private theorem index_mul_sqrt_bounds {a p : ℕ} (ha : 0 < a) {x s : ℝ} (hx : 0 < x)
    (hs : 0 ≤ s) :
    s - a * √x ≤ (a * ⌊s * (a * √x)⁻¹⌋₊ + p : ℕ) * √x ∧
      ((a * ⌊s * (a * √x)⁻¹⌋₊ + p : ℕ) : ℝ) * √x ≤ s + p * √x := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have hy0 : 0 < √x := sqrt_pos.2 hx
  set t := s * (a * √x)⁻¹ with ht
  have ht0 : 0 ≤ t := by positivity
  have e : t * (a * √x) = s := by
    rw [ht]
    field_simp
  have hay : 0 ≤ a * √x := by positivity
  have h3 := mul_le_mul_of_nonneg_right (Nat.floor_le ht0) hay
  have h4 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one t).le hay
  have h7 : 0 ≤ (p : ℝ) * √x := by positivity
  have en : ((a * ⌊t⌋₊ + p : ℕ) : ℝ) * √x = (⌊t⌋₊ : ℝ) * (a * √x) + p * √x := by
    push_cast
    ring
  constructor <;> rw [en] <;> linarith

/-- A bound that does not depend on `x ∈ (0, 1)` for the term of the sum with `n √x` near `s`. -/
private theorem rotor_term_le_dominating {a p k : ℕ} {x s m : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hm0 : 0 ≤ m) (h1 : s - a ≤ m * √x) (h2 : m * √x ≤ s + p) :
    (x * (m * (m + 1))) ^ k * (√x * (2 * m + 1)) * exp (-(m * (m + 1) * x))
      ≤ ((s + p) * (s + p + 1)) ^ k * (2 * (s + p) + 1) * (exp (a + 1) * exp (-s)) := by
  have hy1 : √x ≤ 1 := by
    rw [sqrt_le_left zero_le_one]
    linarith
  have hy2 : √x ^ 2 = x := sq_sqrt hx.le
  have hu0 : 0 ≤ m * √x := by positivity
  have hxm : x * (m * (m + 1)) = (m * √x) * (m * √x + √x) := by
    linear_combination (-(m * (m + 1))) * hy2
  have hA : x * (m * (m + 1)) ≤ (s + p) * (s + p + 1) := by
    rw [hxm]
    exact mul_le_mul h2 (add_le_add h2 hy1) (by positivity) (hu0.trans h2)
  have hB : √x * (2 * m + 1) ≤ 2 * (s + p) + 1 := by linear_combination 2 * h2 + hy1
  have hE : exp (-(m * (m + 1) * x)) ≤ exp (a + 1) * exp (-s) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have h3 : (m * √x) ^ 2 ≤ m * (m + 1) * x := by
      have : m ^ 2 ≤ m * (m + 1) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by linarith) hm0
      have := mul_le_mul_of_nonneg_right this hx.le
      rwa [mul_pow, hy2]
    have h4 : s - a - 1 ≤ (m * √x) ^ 2 := by
      rcases le_or_gt (s - a) 0 with h | h
      · linarith [sq_nonneg (m * √x)]
      · have := pow_le_pow_left₀ h.le h1 2
        have : s - a - 1 ≤ (s - a) ^ 2 := by nlinarith [sq_nonneg (s - a - 1 / 2)]
        linarith
    linarith
  have h0 : 0 ≤ x * (m * (m + 1)) := by positivity
  have hsp : 0 ≤ (s + p) * (s + p + 1) := h0.trans hA
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ h0 hA k) hB (by positivity)
    (pow_nonneg hsp k)) hE (exp_pos _).le
    (mul_nonneg (pow_nonneg hsp k)
      ((mul_nonneg (sqrt_nonneg x) (by linarith : (0 : ℝ) ≤ 2 * m + 1)).trans hB))

/-- The term of the sum with `n √x → s` tends to the integrand `2 s^{2k+1} e^{-s²}`. -/
private theorem tendsto_rotor_term {l : Filter ℝ} {m : ℝ → ℝ} {s : ℝ} (k : ℕ)
    (hl : ∀ᶠ x in l, 0 < x) (hy : Tendsto (fun x => √x) l (𝓝 0))
    (hu : Tendsto (fun x => m x * √x) l (𝓝 s)) :
    Tendsto (fun x => (x * (m x * (m x + 1))) ^ k * (√x * (2 * m x + 1))
        * exp (-(m x * (m x + 1) * x))) l (𝓝 (2 * s ^ (2 * k + 1) * exp (-s ^ 2))) := by
  have h1 := (((hu.mul (hu.add hy)).pow k).mul ((hu.const_mul 2).add hy)).mul
    (hu.mul (hu.add hy)).neg.rexp
  have e : (s * (s + 0)) ^ k * (2 * s + 0) * exp (-(s * (s + 0)))
      = 2 * s ^ (2 * k + 1) * exp (-s ^ 2) := by
    rw [add_zero, add_zero, ← sq, ← pow_mul, pow_succ]
    ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [hl] with x hx
  have hy2 : √x ^ 2 = x := sq_sqrt hx.le
  have e1 : m x * √x * (m x * √x + √x) = x * (m x * (m x + 1)) := by
    linear_combination (m x * (m x + 1)) * hy2
  have e2 : 2 * (m x * √x) + √x = √x * (2 * m x + 1) := by ring
  have e3 : x * (m x * (m x + 1)) = m x * (m x + 1) * x := by ring
  simp only [e1, e2]
  rw [e3]

/-- **The behaviour for small `x`**: `x^{k+1} M_k(x) → k!/a`. -/
theorem tendsto_pow_mul_rotorMoment {a : ℕ} (ha : 0 < a) (p k : ℕ) :
    Tendsto (fun x => x ^ (k + 1) * rotorMoment a p k x) (𝓝[>] 0)
      (𝓝 (k.factorial / a)) := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.2 ha
  set n : ℝ → ℝ → ℕ := fun x s => a * ⌊s * (a * √x)⁻¹⌋₊ + p with hn
  set F : ℝ → ℝ → ℝ := fun x s => (x * ((n x s : ℝ) * (n x s + 1))) ^ k
    * (√x * (2 * n x s + 1)) * exp (-((n x s : ℝ) * (n x s + 1) * x)) / a with hF
  set D : ℝ → ℝ := fun s => ((s + p) * (s + p + 1)) ^ k * (2 * (s + p) + 1)
    * (exp (a + 1) * exp (-s)) / a with hD
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with x h1 h2
    exact ⟨h1, h2⟩
  have hFm : ∀ x, Measurable (F x) := by
    intro x
    have h0 : Measurable fun s : ℝ => ⌊s * (a * √x)⁻¹⌋₊ :=
      Nat.measurable_floor.comp (by fun_prop)
    have h : Measurable fun s => (n x s : ℝ) :=
      (Measurable.of_discrete (f := fun m : ℕ => ((a * m + p : ℕ) : ℝ))).comp h0
    simp only [hF]
    fun_prop
  have hFD : ∀ x s : ℝ, 0 < x → x < 1 → 0 < s → ‖F x s‖ ≤ D s := by
    intro x s hx hx1 hs
    have hy1 : √x ≤ 1 := by
      rw [sqrt_le_left zero_le_one]
      linarith
    obtain ⟨h1, h2⟩ := index_mul_sqrt_bounds (p := p) ha hx hs.le
    have h := rotor_term_le_dominating (a := a) (p := p) (k := k) (s := s) (m := n x s) hx hx1
      (Nat.cast_nonneg _)
      ((sub_le_sub_left (mul_le_of_le_one_right ha'.le hy1) s).trans h1)
      (h2.trans (add_le_add_right (mul_le_of_le_one_right (Nat.cast_nonneg p) hy1) s))
    rw [hF, hD]
    rw [norm_of_nonneg (div_nonneg (by positivity) ha'.le)]
    exact div_le_div_of_nonneg_right h ha'.le
  have hDint : IntegrableOn D (Ioi 0) := by
    have h := (integrableOn_polynomial_mul_exp_neg
      (((Polynomial.X + Polynomial.C (p : ℝ)) * (Polynomial.X + Polynomial.C (p : ℝ) + 1)) ^ k
        * (2 * (Polynomial.X + Polynomial.C (p : ℝ)) + 1))).const_mul (exp (a + 1) / a)
    refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
    simp only [hD, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
    ring
  have hlim : ∀ s ∈ Ioi (0 : ℝ),
      Tendsto (fun x => F x s) (𝓝[>] 0) (𝓝 (2 * s ^ (2 * k + 1) * exp (-s ^ 2) / a)) := by
    intro s hs
    have hy : Tendsto (fun x : ℝ => √x) (𝓝[>] 0) (𝓝 0) := by
      have h := (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [sqrt_zero] at h
    have hu : Tendsto (fun x => (n x s : ℝ) * √x) (𝓝[>] 0) (𝓝 s) := by
      have hlo : Tendsto (fun x : ℝ => s - a * √x) (𝓝[>] 0) (𝓝 s) := by
        have h := (hy.const_mul (a : ℝ)).const_sub s
        rwa [mul_zero, sub_zero] at h
      have hhi : Tendsto (fun x : ℝ => s + p * √x) (𝓝[>] 0) (𝓝 s) := by
        have h := (hy.const_mul (p : ℝ)).const_add s
        rwa [mul_zero, add_zero] at h
      have hb : ∀ᶠ x : ℝ in 𝓝[>] 0, s - a * √x ≤ n x s * √x ∧
          (n x s : ℝ) * √x ≤ s + p * √x := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact index_mul_sqrt_bounds ha hx (le_of_lt hs)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hb.mono fun _ h => h.1)
        (hb.mono fun _ h => h.2)
    exact (tendsto_rotor_term k self_mem_nhdsWithin hy hu).div_const _
  have hdct : Tendsto (fun x => ∫ s in Ioi (0 : ℝ), F x s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), 2 * s ^ (2 * k + 1) * exp (-s ^ 2) / a)) := by
    refine tendsto_integral_filter_of_dominated_convergence D
      (Eventually.of_forall fun x => (hFm x).aestronglyMeasurable) ?_ hDint
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hlim))
    filter_upwards [hsmall] with x hx
    exact (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => hFD x s hx.1 hx.2 hs)
  rw [integral_div, integral_two_mul_pow_mul_exp_neg_sq] at hdct
  refine hdct.congr' ?_
  filter_upwards [hsmall] with x hx
  have hy : 0 < √x := sqrt_pos.2 hx.1
  have hy2 : √x ^ 2 = x := sq_sqrt hx.1.le
  set c := (a * √x)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  set h : ℕ → ℝ := fun m => x ^ k * √x / a * rotorTerm k (a * m + p) x with hh
  have eF : ∀ s, F x s = h ⌊s * c⌋₊ := by
    intro s
    simp only [hF, hh, hn, ← hc, rotorTerm]
    rw [mul_pow x]
    ring
  have hFi : IntegrableOn (fun s => h ⌊s * c⌋₊) (Ioi 0) := by
    refine hDint.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => ?_))
    · simp only [← eF]
      exact (hFm x).aestronglyMeasurable
    · rw [← eF]
      exact hFD x s hx.1 hx.2 hs
  have hsum := (hasSum_setIntegral_floor hc0 hFi).tsum_eq
  simp only [hh, tsum_mul_left] at hsum
  simp only [eF, rotorMoment]
  have hI : ∫ s in Ioi (0 : ℝ), h ⌊s * c⌋₊
      = c⁻¹ * (x ^ k * √x / a * ∑' m, rotorTerm k (a * m + p) x) := by
    rw [hsum, inv_mul_cancel_left₀ hc0.ne']
  simp only [hh] at hI ⊢
  rw [hI, hc, inv_inv, pow_succ]
  have := ha'.ne'
  field_simp
  linear_combination (x ^ k * ∑' m, rotorTerm k (a * m + p) x) * hy2

/-! ### Large `x` -/

/-- For `k ≥ 1` the sum decays: `M_k(x) ≤ e^{-2(x-1)} M_k(1)` for `x ≥ 1`. -/
theorem rotorMoment_le_exp_mul {a : ℕ} (ha : 0 < a) (p : ℕ) {k : ℕ} (hk : k ≠ 0) {x : ℝ}
    (hx : 1 ≤ x) : rotorMoment a p k x ≤ exp (-(2 * (x - 1))) * rotorMoment a p k 1 := by
  rw [rotorMoment, rotorMoment, ← tsum_mul_left]
  refine (summable_rotorTerm_progression (one_pos.trans_le hx) ha p k).tsum_le_tsum (fun m => ?_)
    ((summable_rotorTerm_progression one_pos ha p k).mul_left _)
  set n := a * m + p
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [rotorTerm, h, zero_pow hk]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
  have h2 : (2 : ℝ) ≤ n * (n + 1) := by
    nlinarith
  unfold rotorTerm
  rw [mul_left_comm, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  have := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hx)
  linear_combination this

end PhysicsMath.Mathematics
