module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# A linear system as a sum over the number of jumps

The system `g' i = c i g i + ∑ j, r i j g j` with `g i 0 = 1` on a finite index set is solved by the
series whose `n`-th term is the integral over the paths with `n` jumps: the first jump, from `i` to
`j`, happens at the time `s` with the weight `e^{c i s} r i j`. Pure mathematics; no physical
assumption is used.

## Main definitions
- `jumpTerm c r n i t`: the term with `n` jumps

## Main results
- `exists_linearSystem`: the system has a solution
- `hasSum_jumpTerm`: for `(c i).re ≤ 0` the series converges to every solution
-/

@[expose] public section

open Set MeasureTheory Filter intervalIntegral Complex
open scoped Nat

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι]

/-- The term with `n` jumps: the first jump happens at the time `s`. -/
noncomputable def jumpTerm (c : ι → ℂ) (r : ι → ι → ℂ) : ℕ → ι → ℝ → ℂ
  | 0, i, t => Complex.exp (c i * t)
  | n + 1, i, t => ∫ s in 0..t, Complex.exp (c i * s) * ∑ j, r i j * jumpTerm c r n j (t - s)

variable {c : ι → ℂ} {r : ι → ι → ℂ}

theorem continuous_jumpTerm (n : ℕ) (i : ι) : Continuous (jumpTerm c r n i) := by
  induction n generalizing i with
  | zero =>
    have h : jumpTerm c r 0 i = fun t : ℝ => Complex.exp (c i * t) := funext fun t => by
      rw [jumpTerm]
    rw [h]
    fun_prop
  | succ n ih =>
    have h : jumpTerm c r (n + 1) i = fun t => ∫ s in 0..t,
        Complex.exp (c i * s) * ∑ j, r i j * jumpTerm c r n j (t - s) := funext fun t => by
      rw [jumpTerm]
    rw [h]
    refine continuous_parametric_intervalIntegral_of_continuous (μ := volume) ?_ continuous_id
    refine Continuous.mul (by fun_prop) (continuous_finsetSum _ fun j _ => ?_)
    exact continuous_const.mul ((ih j).comp (continuous_fst.sub continuous_snd))

/-- **The linear system has a solution.** -/
theorem exists_linearSystem (c : ι → ℂ) (r : ι → ι → ℂ) : ∃ g : ι → ℝ → ℂ, (∀ i, g i 0 = 1) ∧
    ∀ i t, HasDerivAt (g i) (c i * g i t + ∑ j, r i j * g j t) t := by
  classical
  set A : (ι → ℂ) →L[ℂ] (ι → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun v i => c i * v i + ∑ j, r i j * v j
      map_add' := fun v w => funext fun i => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun a v => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
        refine congr_arg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ => by ring) } with hA
  set G : ℝ → ι → ℂ := fun t => NormedSpace.exp ((t : ℂ) • A) 1 with hG
  refine ⟨fun i t => G t i, fun i => ?_, fun i t => ?_⟩
  · have h : G 0 = 1 := by
      simp only [hG, Complex.ofReal_zero, zero_smul ℂ A, NormedSpace.exp_zero, one_apply_eq_self]
    dsimp only
    rw [h, Pi.one_apply]
  · have h := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) A (t : ℂ)).clm_apply
      (hasDerivAt_const (t : ℂ) (1 : ι → ℂ))
    rw [map_zero, add_zero] at h
    exact (hasDerivAt_pi.1 h i).comp_ofReal

/-- A solution satisfies the integral equation of the first jump. -/
private theorem solution_eq_integral {g : ι → ℝ → ℂ} (h0 : ∀ i, g i 0 = 1)
    (hg : ∀ i t, HasDerivAt (g i) (c i * g i t + ∑ j, r i j * g j t) t) (i : ι) (t : ℝ) :
    g i t = Complex.exp (c i * t)
      + ∫ s in 0..t, Complex.exp (c i * s) * ∑ j, r i j * g j (t - s) := by
  have hgc : ∀ j, Continuous (g j) := fun j =>
    continuous_iff_continuousAt.2 fun s => (hg j s).continuousAt
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (c i * s) * g i (t - s))
      (-(Complex.exp (c i * s) * ∑ j, r i j * g j (t - s))) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp (c i * s)) (Complex.exp (c i * s) * c i) s := by
      simpa using (((hasDerivAt_id (s : ℂ)).const_mul (c i)).cexp).comp_ofReal
    have h2 := (hg i (t - s)).comp_const_sub t s
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hc : Continuous fun s : ℝ => Complex.exp (c i * s) * ∑ j, r i j * g j (t - s) := by
    refine Continuous.mul (by fun_prop) (continuous_finsetSum _ fun j _ => ?_)
    exact continuous_const.mul ((hgc j).comp (continuous_const.sub continuous_id))
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hd s)
    (hc.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, sub_self, h0, mul_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, sub_zero] at h
  linear_combination h

/-- **The sum over the number of jumps** converges to every solution of the system with
`g i 0 = 1`. -/
theorem hasSum_jumpTerm (hc : ∀ i, (c i).re ≤ 0) {g : ι → ℝ → ℂ} (h0 : ∀ i, g i 0 = 1)
    (hg : ∀ i t, HasDerivAt (g i) (c i * g i t + ∑ j, r i j * g j t) t) (i : ι) {t : ℝ}
    (ht : 0 ≤ t) : HasSum (fun n => jumpTerm c r n i t) (g i t) := by
  have hgc : ∀ j, Continuous (g j) := fun j =>
    continuous_iff_continuousAt.2 fun s => (hg j s).continuousAt
  set R : ℕ → ι → ℝ → ℂ := fun N i t => g i t - ∑ n ∈ Finset.range N, jumpTerm c r n i t with hR
  have hRc : ∀ N j, Continuous (R N j) := fun N j =>
    (hgc j).sub (continuous_finsetSum _ fun n _ => continuous_jumpTerm n j)
  have hint : ∀ (i : ι) (h : ι → ℝ → ℂ), (∀ j, Continuous (h j)) → ∀ t : ℝ,
      IntervalIntegrable (fun s : ℝ => Complex.exp (c i * s) * ∑ j, r i j * h j (t - s))
        volume 0 t := fun i h hh t => by
    refine (Continuous.mul (by fun_prop) (continuous_finsetSum _ fun j _ => ?_)).intervalIntegrable
      _ _
    exact continuous_const.mul ((hh j).comp (continuous_const.sub continuous_id))
  have hrec : ∀ N i t, R (N + 1) i t
      = ∫ s in 0..t, Complex.exp (c i * s) * ∑ j, r i j * R N j (t - s) := by
    intro N i t
    have h1 : ∑ n ∈ Finset.range N, jumpTerm c r (n + 1) i t = ∫ s in 0..t,
        Complex.exp (c i * s) * ∑ j, r i j * ∑ n ∈ Finset.range N, jumpTerm c r n j (t - s) := by
      have e : ∀ n, jumpTerm c r (n + 1) i t = ∫ s in 0..t,
          Complex.exp (c i * s) * ∑ j, r i j * jumpTerm c r n j (t - s) := fun n => by
        rw [jumpTerm]
      simp only [e]
      rw [← intervalIntegral.integral_finsetSum fun n _ =>
        hint i (fun j => jumpTerm c r n j) (fun j => continuous_jumpTerm n j) t]
      refine integral_congr fun s _ => ?_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    have h2 : R (N + 1) i t = g i t - Complex.exp (c i * t)
        - ∑ n ∈ Finset.range N, jumpTerm c r (n + 1) i t := by
      simp only [hR, Finset.sum_range_succ']
      rw [show jumpTerm c r 0 i t = Complex.exp (c i * t) from by rw [jumpTerm]]
      ring
    rw [h2, h1, solution_eq_integral h0 hg i t, add_sub_cancel_left,
      ← intervalIntegral.integral_sub (hint i g hgc t)
        (hint i (fun j s => ∑ n ∈ Finset.range N, jumpTerm c r n j s)
          (fun j => continuous_finsetSum _ fun n _ => continuous_jumpTerm n j) t)]
    refine integral_congr fun s _ => ?_
    simp only [hR, mul_sub, Finset.sum_sub_distrib]
  set K : ℝ := ∑ i, ∑ j, ‖r i j‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbdd : ∀ j, ∃ M, ∀ s ∈ Icc 0 t, ‖g j s‖ ≤ M := fun j =>
    isCompact_Icc.exists_bound_of_continuousOn (hgc j).continuousOn
  choose M hM using hbdd
  set B : ℝ := ∑ j, |M j| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound : ∀ N i, ∀ s ∈ Icc 0 t, ‖R N i s‖ ≤ B * (K * s) ^ N / N ! := by
    intro N
    induction N with
    | zero =>
      intro i s hs
      simp only [hR, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one]
      exact (hM i s hs).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i)))
    | succ N ih =>
      intro i s hs
      rw [hrec]
      have hle : ∀ u ∈ Ioc 0 s, ‖Complex.exp (c i * u) * ∑ j, r i j * R N j (s - u)‖
          ≤ K * (B * (K * (s - u)) ^ N / N !) := by
        intro u hu
        have hsu : s - u ∈ Icc 0 t := ⟨sub_nonneg.2 hu.2, by linarith [hs.2, hu.1]⟩
        have he : ‖Complex.exp (c i * u)‖ ≤ 1 := by
          rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.re_mul_ofReal]
          exact mul_nonpos_of_nonpos_of_nonneg (hc i) hu.1.le
        have hS : ‖∑ j, r i j * R N j (s - u)‖ ≤ K * (B * (K * (s - u)) ^ N / N !) := by
          refine (norm_sum_le _ _).trans ?_
          have h1 : ∑ j, ‖r i j‖ ≤ K := Finset.single_le_sum
            (f := fun i => ∑ j, ‖r i j‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
          refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (div_nonneg
            (mul_nonneg hB0 (pow_nonneg (mul_nonneg hK0 hsu.1) _)) (Nat.cast_nonneg _)))
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (ih j _ hsu) (norm_nonneg _)
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) he).trans hS
      refine (norm_integral_le_of_norm_le hs.1 (ae_of_all _ hle)
        (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
      have e : (fun u => K * (B * (K * (s - u)) ^ N / N !))
          = fun u => K ^ (N + 1) * B / N ! * (s - u) ^ N := by
        funext u
        rw [mul_pow, pow_succ]
        ring
      rw [e, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u => u ^ N), sub_self, sub_zero, integral_pow,
        Nat.factorial_succ]
      push_cast
      have : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
      have : (N : ℝ) + 1 ≠ 0 := by positivity
      rw [zero_pow (Nat.succ_ne_zero N), sub_zero, mul_pow]
      field_simp
  have hlim : Tendsto (fun N => R N i t) Filter.atTop (nhds 0) := by
    have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (K * t)).const_mul B
    rw [mul_zero] at h
    refine squeeze_zero_norm (fun N => ?_) h
    rw [← mul_div_assoc]
    exact hbound N i t ⟨ht, le_rfl⟩
  have hsum : Summable fun n => ‖jumpTerm c r n i t‖ := by
    have hstep : ∀ n, jumpTerm c r n i t = R n i t - R (n + 1) i t := fun n => by
      simp only [hR, Finset.sum_range_succ]
      ring
    have hs : Summable fun n => B * ((K * t) ^ n / n !) + B * ((K * t) ^ (n + 1) / (n + 1)!) := by
      have h := (Real.summable_pow_div_factorial (K * t)).mul_left B
      exact h.add ((summable_nat_add_iff 1).2 h)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
    rw [hstep, ← mul_div_assoc, ← mul_div_assoc]
    exact (norm_sub_le _ _).trans
      (add_le_add (hbound n i t ⟨ht, le_rfl⟩) (hbound (n + 1) i t ⟨ht, le_rfl⟩))
  refine (hsum.of_norm.hasSum_iff_tendsto_nat).2 ?_
  have h := (tendsto_const_nhds (x := g i t)).sub hlim
  rw [sub_zero] at h
  refine h.congr fun N => ?_
  simp only [hR, sub_sub_cancel]

end PhysicsMath.Mathematics
