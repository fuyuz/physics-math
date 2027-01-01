module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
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

open Set Filter Real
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
  | 0 => (|A| + |C|) * (M 0 + M 1)
  | n + 1 => (|A| + |C|) * (M n + M (n + 1) + M (n + 2))

private theorem summable_rhsBound {A C : ℝ} {M : ℕ → ℝ} (hM : Summable M) :
    Summable (rhsBound A C M) := by
  rw [← summable_nat_add_iff 1]
  exact ((hM.add ((summable_nat_add_iff 1).2 hM)).add
    ((summable_nat_add_iff 2).2 hM)).mul_left (|A| + |C|)

private theorem abs_birthDeathRHS_le {A C : ℝ} {q M : ℕ → ℝ}
    (hq : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * |q n| ≤ M n) (n : ℕ) :
    |birthDeathRHS A C q n| ≤ rhsBound A C M n
      ∧ (n : ℝ) * |birthDeathRHS A C q n| ≤ rhsBound A C M n := by
  have hM : ∀ n, 0 ≤ M n := fun n => (abs_nonneg _).trans (moments_le hq n).1
  -- a single term of a flux, with a weight below the square
  have term : ∀ (c w : ℝ) (k : ℕ), w ≤ ((k : ℝ) + 1) ^ 2 → w * |c * q k| ≤ |c| * M k :=
    fun c w k hw => by
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (le_trans (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) (hq k)) (abs_nonneg c)
  have hflux : ∀ (w : ℝ) (k : ℕ), 0 ≤ w → w * (k + 1) ≤ ((k : ℝ) + 1) ^ 2 →
      w * (k + 1) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 →
      w * |flux A C q k| ≤ |A| * M k + |C| * M (k + 1) := fun w k hw h1 h2 => by
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    have t1 := term A (w * (k + 1)) k h1
    have t2 := term C (w * (k + 1)) (k + 1) h2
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
    refine ⟨h.trans ?_,
      mul_nonneg (add_nonneg (abs_nonneg A) (abs_nonneg C)) (add_nonneg (hM 0) (hM 1))⟩
    simp only [rhsBound]
    linear_combination mul_nonneg (abs_nonneg C) (hM 0) + mul_nonneg (abs_nonneg A) (hM 1)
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
      linear_combination mul_nonneg (abs_nonneg C) (hM n) + mul_nonneg (abs_nonneg A) (hM (n + 2))
    refine ⟨le_trans (le_mul_of_one_le_left (abs_nonneg _) ?_) hw1, hw1⟩
    rw [Nat.cast_succ]
    linarith

/-- A function on `[0, T]` that has the derivative `g` inside, with `g` continuous up to the
endpoint, has the right derivative `g t` at every `t ∈ [0, T)`. -/
private theorem hasDerivWithinAt_Ici_of_interior {f g : ℝ → ℝ} {T t : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f (g s) s) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt f (g t) (Ici t) t := by
  rcases ht.1.eq_or_lt with rfl | h0
  swap
  · exact (hd t ⟨h0, ht.2⟩).hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.2.le⟩
  have hI : Ioo 0 T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT ht.2
  refine hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    ((hf 0 h0).mono Ioo_subset_Icc_self) hI ?_
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    (hg 0 h0).mono_of_mem_nhdsWithin (mem_of_superset hI Ioo_subset_Icc_self)
  refine hlim.congr' ?_
  filter_upwards [hI] with s hs
  exact (hd s hs).deriv.symm

/-- **The total probability is conserved and the mean number obeys a linear equation**,
`m' = A (m + S) - C m`. -/
theorem IsBirthDeathMotion.mean {A C : ℝ} {p : ℝ → ℕ → ℝ}
    (h : IsBirthDeathMotion A C p) :
    (∀ t ∈ Ici (0 : ℝ), ∑' n, p t n = ∑' n, p 0 n)
      ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => ∑' n : ℕ, (n : ℝ) * p t n)
        (A * ((∑' n : ℕ, (n : ℝ) * p t n) + ∑' n, p 0 n) - C * ∑' n : ℕ, (n : ℝ) * p t n)
        (Ici 0) t := by
  set S : ℝ → ℝ := fun t => ∑' n, p t n with hS
  set m : ℝ → ℝ := fun t => ∑' n : ℕ, (n : ℝ) * p t n with hm
  -- both sums may be differentiated term by term
  have key : ∀ T : ℝ, 0 < T → ContinuousOn S (Icc 0 T) ∧ ContinuousOn m (Icc 0 T)
      ∧ ∀ t ∈ Ioo 0 T, HasDerivAt S 0 t ∧ HasDerivAt m (A * (m t + S t) - C * m t) t := by
    intro T hT
    obtain ⟨M, hM, hb⟩ := h.tail T
    have series : ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) →
        (∀ s ∈ Icc (0 : ℝ) T, ∀ n, w n * |p s n| ≤ M n) →
        (∀ s ∈ Icc (0 : ℝ) T, ∀ n, w n * |birthDeathRHS A C (p s) n| ≤ rhsBound A C M n) →
        ContinuousOn (fun t => ∑' n, w n * p t n) (Icc 0 T) ∧ ∀ t ∈ Ioo 0 T,
          HasDerivAt (fun t => ∑' n, w n * p t n)
            (∑' n, w n * birthDeathRHS A C (p t) n) t := by
      intro w hw h1 h2
      have hnorm : ∀ (x : ℝ) (n : ℕ), ‖w n * x‖ = w n * |x| := fun x n => by
        rw [norm_mul, Real.norm_of_nonneg (hw n), Real.norm_eq_abs]
      refine ⟨continuousOn_tsum (fun n => ?_) hM fun n s hs => (hnorm _ n).trans_le (h1 s hs n),
        fun t ht => ?_⟩
      · have hc : ContinuousOn (fun s => p s n) (Icc 0 T) := fun s hs =>
          (h.deriv n s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
        exact continuousOn_const.mul hc
      refine hasDerivAt_tsum_of_isPreconnected (summable_rhsBound hM) isOpen_Ioo
        isPreconnected_Ioo (fun n s hs => ?_)
        (fun n s hs => (hnorm _ n).trans_le (h2 s (Ioo_subset_Icc_self hs) n)) ht ?_ ht
      · exact ((h.deriv n s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).const_mul _
      exact Summable.of_norm_bounded hM fun n =>
        (hnorm _ n).trans_le (h1 t (Ioo_subset_Icc_self ht) n)
    obtain ⟨hSc, hSd⟩ := series (fun _ => 1) (fun _ => zero_le_one)
      (fun s hs n => by rw [one_mul]; exact (moments_le (hb s hs) n).1)
      (fun s hs n => by rw [one_mul]; exact (abs_birthDeathRHS_le (hb s hs) n).1)
    obtain ⟨hmc, hmd⟩ := series (fun n => (n : ℝ)) (fun n => Nat.cast_nonneg n)
      (fun s hs n => (moments_le (hb s hs) n).2.1)
      (fun s hs n => (abs_birthDeathRHS_le (hb s hs) n).2)
    simp only [one_mul] at hSc hSd
    refine ⟨hSc, hmc, fun t ht => ?_⟩
    have hsum := hasSum_birthDeathRHS (A := A) (C := C) hM (hb t (Ioo_subset_Icc_self ht))
    exact ⟨(hSd t ht).congr_deriv hsum.1.tsum_eq, (hmd t ht).congr_deriv hsum.2.tsum_eq⟩
  have hcons : ∀ t, 0 ≤ t → S t = S 0 := fun t ht => by
    have hT : 0 < t + 1 := by linarith
    obtain ⟨hSc, -, hd⟩ := key (t + 1) hT
    exact constant_of_has_deriv_right_zero hSc (fun s hs => hasDerivWithinAt_Ici_of_interior hSc
      continuousOn_const (fun u hu => (hd u hu).1) hs) t ⟨ht, by linarith⟩
  refine ⟨hcons, fun t ht => ?_⟩
  rw [mem_Ici] at ht
  have hT : 0 < t + 1 := by linarith
  obtain ⟨hSc, hmc, hd⟩ := key (t + 1) hT
  change HasDerivWithinAt m (A * (m t + S 0) - C * m t) (Ici 0) t
  rw [← hcons t ht]
  have hmt := hasDerivWithinAt_Ici_of_interior (t := t) hmc
    ((continuousOn_const.mul (hmc.add hSc)).sub (continuousOn_const.mul hmc))
    (fun u hu => (hd u hu).2)
    ⟨ht, by linarith⟩
  rcases ht.eq_or_lt with rfl | ht0
  · exact hmt
  exact (hd t ⟨ht0, by linarith⟩).2.hasDerivWithinAt

/-- **From every initial distribution the mean number converges** to the stationary one,
`A/(C - A)`, if the losses win. -/
theorem IsBirthDeathMotion.tendsto_mean {A C : ℝ} (hAC : A < C) {p : ℝ → ℕ → ℝ}
    (h : IsBirthDeathMotion A C p) (h1 : ∑' n, p 0 n = 1) :
    Tendsto (fun t => ∑' n : ℕ, (n : ℝ) * p t n) atTop (𝓝 (A / (C - A))) := by
  refine tendsto_of_hasDerivWithinAt_affine (sub_pos.2 hAC) fun t ht => ?_
  refine (h.mean.2 t ht).congr_deriv ?_
  rw [h1]
  ring

end PhysicsMath.Mathematics
