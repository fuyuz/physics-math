module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
public import PhysicsMath.Mathematics.ScalarLinearODE

/-!
# The mean of a birth and death chain with linear rates

The chain on `ℕ` with the rates `A (n+1)` for `n → n+1` and `C n` for `n → n-1`. For solutions of
the master equation whose second moment converges uniformly on bounded times the total probability
is conserved and the mean obeys `m' = A (m + 1) - C m`, so it tends to `A/(C - A)` if `A < C`.
Pure analysis; no physical assumption is used.

## Main results
- `IsBirthDeathMotion.mean`, `IsBirthDeathMotion.tendsto_mean`
- `isBirthDeathMotion_const`
-/

@[expose] public section

open Set Filter Real MeasureTheory intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The right side of the master equation of the chain on `ℕ` with the rates `A (n+1)` upwards
and `C n` downwards. -/
def birthDeathRHS (A C : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => C * p 1 - A * p 0
  | n + 1 => C * (n + 2) * p (n + 2) + A * (n + 1) * p n
      - (A * (n + 2) + C * (n + 1)) * p (n + 1)

/-- A **solution of the master equation** `p_n' = ` gains minus losses for `t ≥ 0`, whose second
moment converges uniformly on bounded times. -/
structure IsBirthDeathMotion (A C : ℝ) (p : ℝ → ℕ → ℝ) : Prop where
  /-- The master equation of every level. -/
  deriv : ∀ n, ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun t => p t n) (birthDeathRHS A C (p t) n) (Ici 0) t
  /-- The terms of the second moment have a summable bound on bounded times. -/
  tail : ∀ T : ℝ, ∃ M : ℕ → ℝ, Summable M ∧ ∀ t ∈ Icc 0 T, ∀ n : ℕ,
    ((n : ℝ) + 1) ^ 2 * |p t n| ≤ M n

/-- A time independent solution of the balance equations is a solution. -/
theorem isBirthDeathMotion_const {A C : ℝ} {q : ℕ → ℝ} (h : ∀ n, birthDeathRHS A C q n = 0)
    (hq : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |q n|) :
    IsBirthDeathMotion A C fun _ => q :=
  ⟨fun n _ _ => (hasDerivWithinAt_const _ _ _).congr_deriv (h n).symm,
    fun _ => ⟨_, hq, fun _ _ _ => le_rfl⟩⟩

/-- The net flux from the level `n` to `n+1`. -/
private def flux (A C : ℝ) (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  A * (n + 1) * q n - C * (n + 1) * q (n + 1)

private theorem birthDeathRHS_zero (A C : ℝ) (q : ℕ → ℝ) :
    birthDeathRHS A C q 0 = -flux A C q 0 := by
  simp only [birthDeathRHS, flux, Nat.cast_zero]
  ring

private theorem birthDeathRHS_succ (A C : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    birthDeathRHS A C q (n + 1) = flux A C q n - flux A C q (n + 1) := by
  simp only [birthDeathRHS, flux]
  push_cast
  ring

private theorem moments_le {q M : ℕ → ℝ} (hq : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * |q n| ≤ M n)
    (n : ℕ) : |q n| ≤ M n ∧ (n : ℝ) * |q n| ≤ M n ∧ ((n : ℝ) + 1) * |q n| ≤ M n := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ((n : ℝ) + 1) * |q n| ≤ M n := le_trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by linarith) two_ne_zero) (abs_nonneg _)) (hq n)
  have h2 : (n : ℝ) * |q n| ≤ M n :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) h1
  refine ⟨le_trans ?_ h1, h2, h1⟩
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)

/-- The sums over the levels of the right side: the total probability does not change, and the
mean changes by `A (m + S) - C m`. -/
private theorem hasSum_birthDeathRHS {A C : ℝ} {q M : ℕ → ℝ} (hM : Summable M)
    (hq : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * |q n| ≤ M n) :
    HasSum (birthDeathRHS A C q) 0 ∧ HasSum (fun n : ℕ => (n : ℝ) * birthDeathRHS A C q n)
      (A * ((∑' n : ℕ, (n : ℝ) * q n) + ∑' n, q n) - C * ∑' n : ℕ, (n : ℝ) * q n) := by
  have m := moments_le hq
  have s0 : Summable q := Summable.of_norm_bounded hM fun n => (m n).1
  have s1 : Summable fun n : ℕ => (n : ℝ) * q n := Summable.of_norm_bounded hM fun n => by
    rw [norm_mul, Real.norm_natCast]
    exact (m n).2.1
  have s2 : Summable fun n : ℕ => ((n : ℝ) + 1) * q n := by
    simpa only [add_mul, one_mul] using s1.add s0
  have s3 : Summable fun n : ℕ => (n : ℝ) * ((n : ℝ) + 1) * q n :=
    Summable.of_norm_bounded hM fun n => by
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg h0 (by linarith)), Real.norm_eq_abs]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (hq n)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hshift : ∀ {f : ℕ → ℝ}, Summable f → HasSum (fun n => f (n + 1)) ((∑' n, f n) - f 0) :=
    fun hf => by
    have := (hasSum_nat_add_iff' 1).2 hf.hasSum
    simpa using this
  -- the flux and its first moment
  have e1 : HasSum (fun n : ℕ => ((n : ℝ) + 1) * q (n + 1)) (∑' n : ℕ, (n : ℝ) * q n) := by
    simpa using hshift s1
  have hJ : HasSum (flux A C q)
      (A * ((∑' n : ℕ, (n : ℝ) * q n) + ∑' n, q n) - C * ∑' n : ℕ, (n : ℝ) * q n) := by
    have hA : HasSum (fun n : ℕ => ((n : ℝ) + 1) * q n)
        ((∑' n : ℕ, (n : ℝ) * q n) + ∑' n, q n) := by
      simpa only [add_mul, one_mul] using s1.hasSum.add s0.hasSum
    refine ((hA.mul_left A).sub (e1.mul_left C)).congr_fun fun n => ?_
    simp only [flux]
    ring
  have hnJ : Summable fun n : ℕ => (n : ℝ) * flux A C q n := by
    have h1 : Summable fun n : ℕ => (n : ℝ) * ((n : ℝ) + 1) * q (n + 1) := by
      have t : Summable fun n : ℕ => ((n : ℝ) - 1) * n * q n := by
        refine (s3.sub (s1.mul_left 2)).congr fun n => ?_
        ring
      refine (hshift t).summable.congr fun n => ?_
      push_cast
      ring
    refine ((s3.mul_left A).sub (h1.mul_left C)).congr fun n => ?_
    simp only [flux]
    ring
  set J := flux A C q with hJdef
  set F := ∑' n, J n with hF
  have hFv : F = A * ((∑' n : ℕ, (n : ℝ) * q n) + ∑' n, q n) - C * ∑' n : ℕ, (n : ℝ) * q n :=
    hJ.tsum_eq
  have hJs : HasSum (fun n => J (n + 1)) (F - J 0) := hshift hJ.summable
  constructor
  · have h : HasSum (fun n => birthDeathRHS A C q (n + 1)) (F - (F - J 0)) := by
      refine (hJ.summable.hasSum.sub hJs).congr_fun fun n => ?_
      rw [birthDeathRHS_succ]
    have := (hasSum_nat_add_iff (f := birthDeathRHS A C q) 1).1 h
    simpa only [Finset.sum_range_one, birthDeathRHS_zero, sub_sub_cancel, ← hJdef, add_neg_cancel]
      using this
  · set G := ∑' n : ℕ, (n : ℝ) * J n with hG
    have hG1 : HasSum (fun n : ℕ => ((n : ℝ) + 1) * J (n + 1)) G := by
      simpa using hshift hnJ
    have hG0 : HasSum (fun n : ℕ => ((n : ℝ) + 1) * J n) (G + F) := by
      simpa only [add_mul, one_mul] using hnJ.hasSum.add hJ.summable.hasSum
    have h : HasSum (fun n => ((n + 1 : ℕ) : ℝ) * birthDeathRHS A C q (n + 1)) F := by
      have := hG0.sub hG1
      rw [add_sub_cancel_left] at this
      refine this.congr_fun fun n => ?_
      rw [birthDeathRHS_succ, ← hJdef]
      push_cast
      ring
    have := (hasSum_nat_add_iff (f := fun n : ℕ => (n : ℝ) * birthDeathRHS A C q n) 1).1 h
    rw [← hFv]
    simpa using this

/-- A summable bound of the terms of the right side and of its first moment. -/
private def rhsBound (A C : ℝ) (M : ℕ → ℝ) : ℕ → ℝ
  | 0 => (A + C) * (M 0 + M 1)
  | n + 1 => (A + C) * (M n + M (n + 1) + M (n + 2))

private theorem summable_rhsBound {A C : ℝ} {M : ℕ → ℝ} (hM : Summable M) :
    Summable (rhsBound A C M) := by
  rw [← summable_nat_add_iff 1]
  exact ((hM.add ((summable_nat_add_iff 1).2 hM)).add
    ((summable_nat_add_iff 2).2 hM)).mul_left (A + C)

private theorem abs_birthDeathRHS_le {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {q M : ℕ → ℝ}
    (hq : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * |q n| ≤ M n) (n : ℕ) :
    |birthDeathRHS A C q n| ≤ rhsBound A C M n
      ∧ (n : ℝ) * |birthDeathRHS A C q n| ≤ rhsBound A C M n := by
  have hM : ∀ n, 0 ≤ M n := fun n => (abs_nonneg _).trans (moments_le hq n).1
  -- a single term of a flux, with a weight below the square
  have term : ∀ (c w : ℝ) (k : ℕ), 0 ≤ c → 0 ≤ w → w ≤ ((k : ℝ) + 1) ^ 2 →
      w * |c * q k| ≤ c * M k := fun c w k hc _ hw => by
    rw [abs_mul, abs_of_nonneg hc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (le_trans (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) (hq k)) hc
  have hflux : ∀ (w : ℝ) (k : ℕ), 0 ≤ w → w * (k + 1) ≤ ((k : ℝ) + 1) ^ 2 →
      w * (k + 1) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 →
      w * |flux A C q k| ≤ A * M k + C * M (k + 1) := fun w k hw h1 h2 => by
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    have t1 := term A (w * (k + 1)) k hA (mul_nonneg hw hk) h1
    have t2 := term C (w * (k + 1)) (k + 1) hC (mul_nonneg hw hk) h2
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) hw) ?_
    have e1 : w * |A * (k + 1) * q k| = w * (k + 1) * |A * q k| := by
      rw [mul_right_comm A, abs_mul (A * q k), abs_of_nonneg hk]
      ring
    have e2 : w * |C * (k + 1) * q (k + 1)| = w * (k + 1) * |C * q (k + 1)| := by
      rw [mul_right_comm C, abs_mul (C * q (k + 1)), abs_of_nonneg hk]
      ring
    rw [mul_add, e1, e2]
    exact add_le_add t1 t2
  cases n with
  | zero =>
    have h := hflux 1 0 zero_le_one (by norm_num) (by norm_num)
    rw [one_mul, zero_add] at h
    rw [birthDeathRHS_zero, abs_neg, Nat.cast_zero, zero_mul]
    refine ⟨h.trans ?_, mul_nonneg (add_nonneg hA hC) (add_nonneg (hM 0) (hM 1))⟩
    simp only [rhsBound]
    linear_combination mul_nonneg hC (hM 0) + mul_nonneg hA (hM 1)
  | succ n =>
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hw : (0 : ℝ) ≤ n + 1 := by positivity
    have b1 : ((n : ℝ) + 1) * (n + 1) ≤ ((n : ℝ) + 1) ^ 2 := (sq _).ge
    have t1 := hflux (n + 1) n hw b1 (by
      push_cast
      linear_combination 2 * h0)
    have t2 := hflux (n + 1) (n + 1) hw (by
      push_cast
      linear_combination h0) (by
      push_cast
      linear_combination 3 * h0)
    have hw1 : ((n + 1 : ℕ) : ℝ) * |birthDeathRHS A C q (n + 1)| ≤ rhsBound A C M (n + 1) := by
      rw [birthDeathRHS_succ, Nat.cast_succ]
      refine le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) hw) ?_
      rw [mul_add]
      refine (add_le_add t1 t2).trans ?_
      simp only [rhsBound, add_assoc, Nat.reduceAdd]
      linear_combination mul_nonneg hC (hM n) + mul_nonneg hA (hM (n + 2))
    refine ⟨le_trans (le_mul_of_one_le_left (abs_nonneg _) ?_) hw1, hw1⟩
    rw [Nat.cast_succ]
    linarith

/-- **The total probability is conserved and the mean number obeys a linear equation**,
`m' = A (m + S) - C m`. -/
theorem IsBirthDeathMotion.mean {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {p : ℝ → ℕ → ℝ}
    (h : IsBirthDeathMotion A C p) :
    (∀ t ∈ Ici (0 : ℝ), ∑' n, p t n = ∑' n, p 0 n)
      ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => ∑' n : ℕ, (n : ℝ) * p t n)
        (A * ((∑' n : ℕ, (n : ℝ) * p t n) + ∑' n, p 0 n) - C * ∑' n : ℕ, (n : ℝ) * p t n)
        (Ici 0) t := by
  set S : ℝ → ℝ := fun t => ∑' n, p t n with hS
  set m : ℝ → ℝ := fun t => ∑' n : ℕ, (n : ℝ) * p t n with hm
  have hpc : ∀ (T : ℝ) (n : ℕ), ContinuousOn (fun t => p t n) (Icc 0 T) := fun T n t ht =>
    (h.deriv n t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hrc : ∀ (T : ℝ) (n : ℕ), ContinuousOn (fun t => birthDeathRHS A C (p t) n) (Icc 0 T) := by
    intro T n
    have := hpc T
    cases n with
    | zero => exact ((this 1).const_mul _).sub ((this 0).const_mul _)
    | succ n =>
      exact (((this (n + 2)).const_mul _).add ((this n).const_mul _)).sub
        ((this (n + 1)).const_mul _)
  -- the integrals of the sums
  have key : ∀ T : ℝ, 0 ≤ T → ContinuousOn m (Icc 0 T) ∧ ∀ t ∈ Icc (0 : ℝ) T,
      S t = S 0 ∧ m t = m 0 + ∫ s in (0 : ℝ)..t, (A * (m s + S s) - C * m s) := by
    intro T hT
    obtain ⟨M, hM, hb⟩ := h.tail T
    have hmom : ∀ t ∈ Icc (0 : ℝ) T, Summable (fun n => p t n)
        ∧ Summable (fun n : ℕ => (n : ℝ) * p t n) := fun t ht => by
      have mm := moments_le (hb t ht)
      refine ⟨Summable.of_norm_bounded hM fun n => (mm n).1,
        Summable.of_norm_bounded hM fun n => ?_⟩
      rw [norm_mul, Real.norm_natCast]
      exact (mm n).2.1
    have hmc : ContinuousOn m (Icc 0 T) := by
      refine continuousOn_tsum (fun n => (hpc T n).const_mul _) hM fun n t ht => ?_
      rw [norm_mul, Real.norm_natCast]
      exact (moments_le (hb t ht) n).2.1
    refine ⟨hmc, fun t ht => ?_⟩
    have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hFTC : ∀ n, ∫ s in (0 : ℝ)..t, birthDeathRHS A C (p s) n = p t n - p 0 n := fun n => by
      refine integral_eq_sub_of_hasDerivAt_of_le ht.1
        ((hpc T n).mono (Icc_subset_Icc_right ht.2)) (fun s hs => ?_)
        ((hrc T n).mono hsub).intervalIntegrable
      exact (h.deriv n s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    have swap : ∀ (w : ℕ → ℝ) (g : ℝ → ℝ), (∀ n, 0 ≤ w n) →
        (∀ s ∈ Icc (0 : ℝ) T, ∀ n, w n * |birthDeathRHS A C (p s) n| ≤ rhsBound A C M n) →
        (∀ s ∈ Icc (0 : ℝ) T, HasSum (fun n => w n * birthDeathRHS A C (p s) n) (g s)) →
        HasSum (fun n => w n * (p t n - p 0 n)) (∫ s in (0 : ℝ)..t, g s) := by
      intro w g hw hbound hsum
      have hmem : ∀ s ∈ uIoc 0 t, s ∈ Icc 0 T := fun s hs => hsub (uIoc_subset_uIcc hs)
      have := hasSum_integral_of_dominated_convergence (a := 0) (b := t) (μ := volume)
        (F := fun n s => w n * birthDeathRHS A C (p s) n) (f := g)
        (fun n _ => rhsBound A C M n)
        (fun n => ((((hrc T n).mono hsub).const_smul (w n)).mono
          uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
        (fun n => Eventually.of_forall fun s hs => by
          rw [norm_mul, Real.norm_of_nonneg (hw n)]
          exact hbound s (hmem s hs) n)
        (Eventually.of_forall fun _ _ => summable_rhsBound hM)
        intervalIntegrable_const
        (Eventually.of_forall fun s hs => hsum s (hmem s hs))
      simpa only [intervalIntegral.integral_const_mul, hFTC] using this
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    constructor
    · have h1 := swap (fun _ => 1) (fun _ => 0) (fun _ => zero_le_one)
        (fun s hs n => by rw [one_mul]; exact (abs_birthDeathRHS_le hA hC (hb s hs) n).1)
        (fun s hs => by simpa only [one_mul] using (hasSum_birthDeathRHS hM (hb s hs)).1)
      simp only [one_mul, intervalIntegral.integral_zero] at h1
      exact sub_eq_zero.1 ((((hmom t ht).1.hasSum.sub (hmom 0 h0T).1.hasSum)).unique h1)
    · have h1 := swap (fun n => (n : ℝ)) (fun s => A * (m s + S s) - C * m s)
        (fun n => Nat.cast_nonneg n) (fun s hs n => (abs_birthDeathRHS_le hA hC (hb s hs) n).2)
        (fun s hs => (hasSum_birthDeathRHS hM (hb s hs)).2)
      simp only [mul_sub] at h1
      have := ((hmom t ht).2.hasSum.sub (hmom 0 h0T).2.hasSum).unique h1
      rw [← this]
      simp only [hm]
      ring
  have hcons : ∀ t ∈ Ici (0 : ℝ), S t = S 0 := fun t ht => ((key t ht).2 t ⟨ht, le_rfl⟩).1
  refine ⟨hcons, fun t ht => ?_⟩
  rw [mem_Ici] at ht
  have hT : (0 : ℝ) ≤ t + 1 := by linarith
  obtain ⟨hmc, hk⟩ := key (t + 1) hT
  set g : ℝ → ℝ := fun s => A * (m s + S 0) - C * m s with hg
  have hgc : ContinuousOn g (Icc 0 (t + 1)) :=
    ((hmc.add continuousOn_const).const_mul A).sub (hmc.const_mul C)
  set G : ℝ → ℝ := IccExtend hT ((Icc 0 (t + 1)).domRestrict g) with hG
  have hGc : Continuous G := hgc.domRestrict.Icc_extend'
  have hGe : ∀ s ∈ Icc (0 : ℝ) (t + 1), G s = g s := fun s hs => IccExtend_of_mem _ _ hs
  have htm : t ∈ Icc (0 : ℝ) (t + 1) := ⟨ht, by linarith⟩
  have hrep : ∀ s ∈ Icc (0 : ℝ) (t + 1), m s = m 0 + ∫ u in (0 : ℝ)..s, G u := by
    intro s hs
    rw [(hk s hs).2]
    congr 1
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le hs.1] at hu
    have hu' : u ∈ Icc (0 : ℝ) (t + 1) := ⟨hu.1, hu.2.trans hs.2⟩
    rw [hGe u hu', hg]
    simp only
    rw [hcons u hu'.1]
  have hd : HasDerivAt (fun s => m 0 + ∫ u in (0 : ℝ)..s, G u) (G t) t :=
    (hGc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  rw [hGe t htm] at hd
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hrep t htm)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))] with s hs hs'
  exact hrep s ⟨hs, le_of_lt hs'⟩

/-- **From every initial distribution the mean number converges** to the stationary one,
`A/(C - A)`, if the losses win. -/
theorem IsBirthDeathMotion.tendsto_mean {A C : ℝ} (hA : 0 ≤ A) (hAC : A < C) {p : ℝ → ℕ → ℝ}
    (h : IsBirthDeathMotion A C p) (h1 : ∑' n, p 0 n = 1) :
    Tendsto (fun t => ∑' n : ℕ, (n : ℝ) * p t n) atTop (𝓝 (A / (C - A))) := by
  refine tendsto_of_hasDerivWithinAt_affine (sub_pos.2 hAC) fun t ht => ?_
  refine ((h.mean hA (hA.trans hAC.le)).2 t ht).congr_deriv ?_
  rw [h1]
  ring

end PhysicsMath.Mathematics
