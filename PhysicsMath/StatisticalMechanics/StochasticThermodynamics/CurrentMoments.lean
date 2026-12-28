module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# The moments of a counted current

Every jump `i → j` adds `d i j` to a counter `J`. From the probability of the trajectories
(`counterExpectation` in `Postulates.lean`) it follows that the expectation values
`E[g(J_t) 1_{X_t = i}]` obey the forward equation

`∂ₜ E[g(J) 1_i] = ∑ j, r j i E[g(J + d j i) 1_j] - (∑ j, r i j) E[g(J) 1_i]`,

sums over `j ≠ i`. For `g = 1` this is the master equation, and for `g(J) = J` and `g(J) = J²` it
is a pair of linear equations for the first two moments. They do not depend on the rate `Λ` of the
clock, and their solutions are unique.

## Physical assumptions
Those of `Postulates`: a Markov jump process with rates that do not depend on time.

## Main definitions
- `HasExpGrowth g`: `|g y| ≤ C e^{c ‖y‖}`
- `clockRate r`: a rate of the clock that is large enough for `r`
- `currentMoment r d p k t i`: `E[J_t^k 1_{X_t = i}]`
- `IsCurrentMoments`: the linear equations for the first two moments in a stationary state

## Main results
- `hasDerivAt_counterExpectation`: the forward equation
- `counterExpectation_eq_of_clock`: independence of the clock
- `solvesMasterEquation_counterExpectation`: **the distribution obeys the master equation**
- `hasDerivAt_currentMoment_one`, `hasDerivAt_currentMoment_two`: the moment equations
- `isCurrentMoments_currentMoment`: in a stationary state the moments satisfy `IsCurrentMoments`
- `IsCurrentMoments.eq_currentMoment`: and every solution consists of these expectation values

## References
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Rev. Mod. Phys. **48**, 571 (1976)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical FluctuationTheorems Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The clock -/

/-- A rate of the clock that is large enough for the rates `r`. -/
noncomputable def clockRate (r : ι → ι → ℝ) : ℝ := 1 + ∑ i, ∑ k, |r i k|

omit [DecidableEq ι] in
theorem clockRate_pos (r : ι → ι → ℝ) : 0 < clockRate r :=
  add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem isClockRate_clockRate (r : ι → ι → ℝ) : IsClockRate r (clockRate r) := by
  refine ⟨clockRate_pos r, fun i => ?_⟩
  have h1 : ∑ k, (if i = k then 0 else r i k) ≤ ∑ k, |r i k| := Finset.sum_le_sum fun k _ => by
    split_ifs
    exacts [abs_nonneg _, le_abs_self _]
  have h2 : ∑ k, |r i k| ≤ ∑ j, ∑ k, |r j k| :=
    Finset.single_le_sum (f := fun j => ∑ k, |r j k|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  unfold clockRate
  linarith

/-- With a possible rate of the clock, a tick is a jump with a transition matrix. -/
theorem isTransitionMatrix_stepMatrix {r : ι → ι → ℝ} {Λ : ℝ} (hr : IsRateMatrix r)
    (hΛ : IsClockRate r Λ) : IsTransitionMatrix (stepMatrix r Λ) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · unfold stepMatrix
    split_ifs with h
    · exact sub_nonneg.mpr ((div_le_one hΛ.1).mpr (hΛ.2 i))
    · exact div_nonneg (hr i j h) hΛ.1.le
  · have h : ∀ j, stepMatrix r Λ i j
        = (if i = j then 1 - (∑ k, if i = k then 0 else r i k) / Λ else 0)
          + (if i = j then 0 else r i j) / Λ := fun j => by
      unfold stepMatrix
      split_ifs <;> ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_div]
    ring

/-! ### Ticks -/

variable {M : Type*} {r : ι → ι → ℝ} {d : ι → ι → M} {p : ι → ℝ} {g : M → ℝ} {Λ : ℝ}

/-- The increment of the counter in one tick from `i` to `j`. -/
private def increment [Zero M] (d : ι → ι → M) (i j : ι) : M := if i = j then 0 else d i j

omit [Fintype ι] in
private theorem jumpCount_snoc [AddCommMonoid M] (d : ι → ι → M) {n : ℕ} (y : Fin (n + 1) → ι)
    (b : ι) : jumpCount d (Fin.snoc (α := fun _ => ι) y b)
      = jumpCount d y + increment d (y (Fin.last n)) b := by
  simp only [jumpCount, increment, Fin.sum_univ_castSucc (n := n), Fin.succ_castSucc,
    Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

omit [Fintype ι] [DecidableEq ι] in
private theorem pathProb_snoc (p : ι → ℝ) (K : ι → ι → ℝ) {n : ℕ} (y : Fin (n + 1) → ι) (b : ι) :
    pathProb p (fun _ : Fin (n + 1) => K) (Fin.snoc (α := fun _ => ι) y b)
      = pathProb p (fun _ : Fin n => K) y * K (y (Fin.last n)) b := by
  have h0 : Fin.snoc (α := fun _ => ι) y b 0 = y 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  simp only [pathProb, h0, Fin.prod_univ_castSucc (n := n), Fin.succ_castSucc,
    Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, mul_assoc]

theorem stepExpectation_zero [AddCommMonoid M] (r : ι → ι → ℝ) (Λ : ℝ) (d : ι → ι → M)
    (p : ι → ℝ) (g : M → ℝ) (i : ι) : stepExpectation r Λ d p g 0 i = p i * g 0 := by
  rw [stepExpectation, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  simp [pathProb, jumpCount]

/-- **One more tick.** -/
theorem stepExpectation_succ [AddCommMonoid M] (r : ι → ι → ℝ) (Λ : ℝ) (d : ι → ι → M)
    (p : ι → ℝ) (g : M → ℝ) (n : ℕ) (i : ι) :
    stepExpectation r Λ d p g (n + 1) i
      = ∑ j, stepMatrix r Λ j i
          * stepExpectation r Λ d p (fun y => g (y + if j = i then 0 else d j i)) n j := by
  have h : stepExpectation r Λ d p g (n + 1) i = ∑ y : Fin (n + 1) → ι,
      pathProb p (fun _ : Fin n => stepMatrix r Λ) y * stepMatrix r Λ (y (Fin.last n)) i
        * g (jumpCount d y + increment d (y (Fin.last n)) i) := by
    rw [stepExpectation, ← (Fin.snocEquiv fun _ : Fin (n + 2) => ι).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, Fin.snoc_last, pathProb_snoc, jumpCount_snoc,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h]
  simp only [stepExpectation, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, increment]
  ring

/-- `g` grows at most exponentially. -/
def HasExpGrowth [Norm M] (g : M → ℝ) : Prop := ∃ C c : ℝ, ∀ y, |g y| ≤ C * exp (c * ‖y‖)

variable [NormedAddCommGroup M]

omit [Fintype ι] [DecidableEq ι] in
theorem HasExpGrowth.comp_add (hg : HasExpGrowth g) (a : M) :
    HasExpGrowth fun y => g (y + a) := by
  obtain ⟨C, c, h⟩ := hg
  refine ⟨|C| * exp (|c| * ‖a‖), |c|, fun y => (h (y + a)).trans ?_⟩
  rw [mul_assoc, ← exp_add, ← mul_add, add_comm ‖a‖]
  refine mul_le_mul (le_abs_self C) (exp_le_exp.mpr ?_) (exp_pos _).le (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _))

private theorem abs_stepExpectation_le (r : ι → ι → ℝ) (Λ : ℝ) (d : ι → ι → M) (p : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : ∀ (g : M → ℝ) (C : ℝ), (∀ y, |g y| ≤ C * exp (c * ‖y‖)) →
      ∀ i, |stepExpectation r Λ d p g n i| ≤ C * (∑ j, |p j|)
        * ((∑ j, ∑ k, |stepMatrix r Λ j k|) * exp (c * ∑ j, ∑ k, ‖d j k‖)) ^ n := by
  set A := ∑ j, ∑ k, |stepMatrix r Λ j k| with hA
  set D := ∑ j, ∑ k, ‖d j k‖ with hD
  induction n with
  | zero =>
    intro g C h i
    have h0 : |g 0| ≤ C := by simpa using h 0
    rw [stepExpectation_zero, abs_mul, pow_zero, mul_one, mul_comm C]
    exact mul_le_mul (Finset.single_le_sum (f := fun j => |p j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)) h0 (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  | succ n ih =>
    intro g C h i
    have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
    set B := C * exp (c * D) * (∑ j, |p j|) * (A * exp (c * D)) ^ n with hB
    have hB0 : 0 ≤ B := by
      have : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have : 0 ≤ ∑ j, |p j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity
    have hbound : ∀ j, |stepExpectation r Λ d p
        (fun y => g (y + if j = i then 0 else d j i)) n j| ≤ B := fun j => by
      refine ih _ _ (fun y => ?_) j
      have hinc : ‖(if j = i then 0 else d j i)‖ ≤ D := by
        have h1 : ‖d j i‖ ≤ D :=
          (Finset.single_le_sum (f := fun k => ‖d j k‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun j => ∑ k, ‖d j k‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j))
        split_ifs
        exacts [norm_zero.le.trans ((norm_nonneg _).trans h1), h1]
      refine (h _).trans ?_
      rw [mul_assoc, ← exp_add, ← mul_add, add_comm D]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add_right hinc _)) hc)) hC
    rw [stepExpectation_succ]
    have hsum : ∑ j, |stepMatrix r Λ j i| ≤ A := Finset.sum_le_sum fun j _ =>
      Finset.single_le_sum (f := fun k => |stepMatrix r Λ j k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    calc |∑ j, stepMatrix r Λ j i * stepExpectation r Λ d p
            (fun y => g (y + if j = i then 0 else d j i)) n j|
        ≤ ∑ j, |stepMatrix r Λ j i| * B := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbound j) (abs_nonneg _)
      _ ≤ A * B := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hsum hB0
      _ = C * (∑ j, |p j|) * (A * exp (c * D)) ^ (n + 1) := by
          rw [hB, pow_succ]
          ring

/-- The contributions of `n` ticks grow at most geometrically with `n`. -/
theorem isGeometricBound_stepExpectation (r : ι → ι → ℝ) (Λ : ℝ) (d : ι → ι → M) (p : ι → ℝ)
    (hg : HasExpGrowth g) (i : ι) : IsGeometricBound fun n => stepExpectation r Λ d p g n i := by
  obtain ⟨C, c, h⟩ := hg
  have h' : ∀ y, |g y| ≤ |C| * exp (|c| * ‖y‖) := fun y => (h y).trans
    (mul_le_mul (le_abs_self C)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)))
      (exp_pos _).le (abs_nonneg _))
  exact ⟨_, _, fun n => abs_stepExpectation_le r Λ d p (abs_nonneg c) n g _ h' i⟩

/-! ### The forward equation -/

/-- **The forward equation** of the jump process with its counter. The clock may have any rate. -/
theorem hasDerivAt_counterExpectation (r : ι → ι → ℝ) (d : ι → ι → M) (p : ι → ℝ) (hΛ : Λ ≠ 0)
    (hg : HasExpGrowth g) (t : ℝ) (i : ι) :
    HasDerivAt (fun u => counterExpectation r Λ d p g u i)
      (∑ j, (if j = i then 0 else r j i) * counterExpectation r Λ d p (fun y => g (y + d j i)) t j
        - (∑ j, if i = j then 0 else r i j) * counterExpectation r Λ d p g t i) t := by
  have hb := isGeometricBound_stepExpectation r Λ d p hg i
  have h := (hasDerivAt_poissonAverage hb (Λ * t)).comp t ((hasDerivAt_id t).const_mul Λ)
  refine h.congr_deriv ?_
  set e : ι → ℝ := fun j =>
    counterExpectation r Λ d p (fun y => g (y + if j = i then 0 else d j i)) t j with he
  have hsucc : poissonAverage (fun n => stepExpectation r Λ d p g (n + 1) i) (Λ * t)
      = ∑ j, stepMatrix r Λ j i * e j := by
    simp only [stepExpectation_succ r Λ d p g _ i]
    rw [poissonAverage_sum]
    · exact Finset.sum_congr rfl fun j _ => poissonAverage_const_mul _ _ _
    · exact fun j _ => (isGeometricBound_stepExpectation r Λ d p (hg.comp_add _) j).const_mul _
  have hei : e i = counterExpectation r Λ d p g t i := by simp [he]
  have hsplit : ∀ j, Λ * (stepMatrix r Λ j i * e j)
      = (if j = i then (Λ - ∑ k, if i = k then 0 else r i k) * e i else 0)
        + (if j = i then 0 else r j i)
          * counterExpectation r Λ d p (fun y => g (y + d j i)) t j := fun j => by
    by_cases hj : j = i
    · subst hj
      simp only [stepMatrix, ite_true, zero_mul, add_zero]
      field_simp
    · simp only [stepMatrix, hj, ite_false, zero_add, he]
      field_simp
  rw [hsucc, mul_one, mul_comm _ Λ, mul_sub, Finset.mul_sum]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hei]
  unfold counterExpectation
  ring

theorem counterExpectation_zero (r : ι → ι → ℝ) (Λ : ℝ) (d : ι → ι → M) (p : ι → ℝ) (g : M → ℝ)
    (i : ι) : counterExpectation r Λ d p g 0 i = p i * g 0 := by
  rw [counterExpectation, mul_zero, poissonAverage_zero, stepExpectation_zero]

/-! ### Independence of the clock -/

private theorem stepExpectation_of_clock (r : ι → ι → ℝ) (d : ι → ι → M) (p : ι → ℝ) {Λ Λ' : ℝ}
    (hΛ : Λ ≠ 0) (hΛ' : Λ' ≠ 0) (n : ℕ) : ∀ (g : M → ℝ) (i : ι),
      stepExpectation r Λ' d p g n i
        = binomialMix (Λ / Λ') (fun k => stepExpectation r Λ d p g k i) n := by
  set q := Λ / Λ' with hq
  induction n with
  | zero =>
    intro g i
    simp [binomialMix, stepExpectation_zero]
  | succ n ih =>
    intro g i
    have hP : ∀ j, stepMatrix r Λ' j i
        = (if j = i then 1 - q else 0) + q * stepMatrix r Λ j i := fun j => by
      unfold stepMatrix
      split_ifs <;> rw [hq] <;> field_simp <;> ring
    have hsum : ∑ j, stepMatrix r Λ j i * binomialMix q (fun k => stepExpectation r Λ d p
          (fun y => g (y + if j = i then 0 else d j i)) k j) n
        = binomialMix q (fun k => stepExpectation r Λ d p g (k + 1) i) n := by
      simp only [binomialMix, stepExpectation_succ r Λ d p g _ i, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [binomialMix_succ, ← hsum, stepExpectation_succ]
    simp only [ih, hP, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, add_zero, mul_assoc, ← Finset.mul_sum]

/-- **The expectation values do not depend on the rate of the clock.** -/
theorem counterExpectation_eq_of_clock (r : ι → ι → ℝ) (d : ι → ι → M) (p : ι → ℝ) {Λ Λ' : ℝ}
    (hΛ : Λ ≠ 0) (hΛ' : Λ' ≠ 0) (hg : HasExpGrowth g) (t : ℝ) (i : ι) :
    counterExpectation r Λ d p g t i = counterExpectation r Λ' d p g t i := by
  have h : (fun n => stepExpectation r Λ' d p g n i)
      = binomialMix (Λ / Λ') fun k => stepExpectation r Λ d p g k i :=
    funext fun n => stepExpectation_of_clock r d p hΛ hΛ' n g i
  rw [counterExpectation, counterExpectation, h,
    poissonAverage_binomialMix (isGeometricBound_stepExpectation r Λ d p hg i), ← mul_assoc,
    div_mul_cancel₀ _ hΛ']

/-! ### The distribution and the first two moments -/

omit [Fintype ι] [DecidableEq ι] in
theorem hasExpGrowth_one : HasExpGrowth fun _ : ℝ => (1 : ℝ) := ⟨1, 0, fun y => by simp⟩

omit [Fintype ι] [DecidableEq ι] in
theorem hasExpGrowth_id : HasExpGrowth fun y : ℝ => y :=
  ⟨1, 1, fun y => by
    rw [one_mul, one_mul, Real.norm_eq_abs]
    linarith [add_one_le_exp |y|]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem hasExpGrowth_sq : HasExpGrowth fun y : ℝ => y ^ 2 :=
  ⟨2, 1, fun y => by
    rw [one_mul, Real.norm_eq_abs, abs_pow]
    have h := quadratic_le_exp_of_nonneg (abs_nonneg y)
    linarith [abs_nonneg y]⟩

omit [NormedAddCommGroup M] in
/-- **The distribution of the jump process obeys the master equation.** -/
theorem solvesMasterEquation_counterExpectation (r d : ι → ι → ℝ) (p : ι → ℝ) (hΛ : Λ ≠ 0)
    (s : Set ℝ) : SolvesMasterEquation (fun _ => r)
      (fun t i => counterExpectation r Λ d p (fun _ => 1) t i) s := fun t _ i => by
  have h := hasDerivAt_counterExpectation r d p hΛ hasExpGrowth_one t i
  refine h.hasDerivWithinAt.congr_deriv ?_
  rw [masterRHS, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold flux
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold flux
    split_ifs <;> ring

/-- **The moments of the counter**, `E[J_t^k 1_{X_t = i}]`, for the initial distribution `p`. -/
noncomputable def currentMoment (r d : ι → ι → ℝ) (p : ι → ℝ) (k : ℕ) (t : ℝ) (i : ι) : ℝ :=
  counterExpectation r (clockRate r) d p (fun y => y ^ k) t i

private theorem currentMoment_eq_zero (r d : ι → ι → ℝ) (p : ι → ℝ) :
    currentMoment r d p 0 = counterExpectation r (clockRate r) d p (fun _ => 1) := by
  funext t i
  simp only [currentMoment, pow_zero]

private theorem currentMoment_eq_one (r d : ι → ι → ℝ) (p : ι → ℝ) :
    currentMoment r d p 1 = counterExpectation r (clockRate r) d p (fun y => y) := by
  funext t i
  simp only [currentMoment, pow_one]

/-- The distribution `P(X_t = i)` obeys the master equation. -/
theorem hasDerivAt_currentMoment_zero (r d : ι → ι → ℝ) (p : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun u => currentMoment r d p 0 u i)
      (masterRHS r (currentMoment r d p 0 t) i) t := by
  have h := (solvesMasterEquation_counterExpectation r d p (clockRate_pos r).ne' univ) t
    (mem_univ t) i
  rw [hasDerivWithinAt_univ, ← currentMoment_eq_zero] at h
  exact h

@[simp]
theorem currentMoment_zero_time (r d : ι → ι → ℝ) (p : ι → ℝ) (k : ℕ) (i : ι) :
    currentMoment r d p k 0 i = p i * 0 ^ k := counterExpectation_zero ..

/-- **The equation of the first moment.** -/
theorem hasDerivAt_currentMoment_one (r d : ι → ι → ℝ) (p : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun u => currentMoment r d p 1 u i)
      (masterRHS r (currentMoment r d p 1 t) i
        + ∑ j, flux r (currentMoment r d p 0 t) j i * d j i) t := by
  have hΛ := (clockRate_pos r).ne'
  have h := hasDerivAt_counterExpectation r d p hΛ hasExpGrowth_id t i
  rw [currentMoment_eq_one, currentMoment_eq_zero]
  refine h.congr_deriv ?_
  have hshift : ∀ j, counterExpectation r (clockRate r) d p (fun y => y + d j i) t j
      = counterExpectation r (clockRate r) d p (fun y => y) t j
        + d j i * counterExpectation r (clockRate r) d p (fun _ => 1) t j := fun j => by
    have h1 := isGeometricBound_stepExpectation r (clockRate r) d p hasExpGrowth_id j
    have h2 := isGeometricBound_stepExpectation r (clockRate r) d p hasExpGrowth_one j
    have e : ∀ n, stepExpectation r (clockRate r) d p (fun y => y + d j i) n j
        = stepExpectation r (clockRate r) d p (fun y => y) n j
          + d j i * stepExpectation r (clockRate r) d p (fun _ => 1) n j := fun n => by
      simp only [stepExpectation, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    simp only [counterExpectation, e]
    rw [poissonAverage_add h1 (h2.const_mul _), poissonAverage_const_mul]
  simp only [hshift, masterRHS, Finset.sum_sub_distrib]
  rw [Finset.sum_mul, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold flux
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold flux
    split_ifs <;> ring

/-- **The equation of the second moment.** -/
theorem hasDerivAt_currentMoment_two (r d : ι → ι → ℝ) (p : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun u => currentMoment r d p 2 u i)
      (masterRHS r (currentMoment r d p 2 t) i
        + 2 * ∑ j, flux r (currentMoment r d p 1 t) j i * d j i
        + ∑ j, flux r (currentMoment r d p 0 t) j i * d j i ^ 2) t := by
  have hΛ := (clockRate_pos r).ne'
  have h := hasDerivAt_counterExpectation r d p hΛ hasExpGrowth_sq t i
  have h2 : currentMoment r d p 2 = counterExpectation r (clockRate r) d p (fun y => y ^ 2) := by
    funext t i
    simp only [currentMoment]
  rw [h2, currentMoment_eq_one, currentMoment_eq_zero]
  refine h.congr_deriv ?_
  have hshift : ∀ j, counterExpectation r (clockRate r) d p (fun y => (y + d j i) ^ 2) t j
      = counterExpectation r (clockRate r) d p (fun y => y ^ 2) t j
        + 2 * d j i * counterExpectation r (clockRate r) d p (fun y => y) t j
        + d j i ^ 2 * counterExpectation r (clockRate r) d p (fun _ => 1) t j := fun j => by
    have h0 := isGeometricBound_stepExpectation r (clockRate r) d p hasExpGrowth_one j
    have h1 := isGeometricBound_stepExpectation r (clockRate r) d p hasExpGrowth_id j
    have h2 := isGeometricBound_stepExpectation r (clockRate r) d p hasExpGrowth_sq j
    have e : ∀ n, stepExpectation r (clockRate r) d p (fun y => (y + d j i) ^ 2) n j
        = stepExpectation r (clockRate r) d p (fun y => y ^ 2) n j
          + 2 * d j i * stepExpectation r (clockRate r) d p (fun y => y) n j
          + d j i ^ 2 * stepExpectation r (clockRate r) d p (fun _ => 1) n j := fun n => by
      simp only [stepExpectation, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    simp only [counterExpectation, e]
    rw [poissonAverage_add (h2.add (h1.const_mul _)) (h0.const_mul _),
      poissonAverage_add h2 (h1.const_mul _), poissonAverage_const_mul,
      poissonAverage_const_mul]
  simp only [hshift, masterRHS, Finset.sum_sub_distrib]
  rw [Finset.sum_mul, Finset.mul_sum, sub_add_eq_add_sub, sub_add_eq_add_sub,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold flux
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold flux
    split_ifs <;> ring

/-! ### The stationary state -/

/-- **The first two moments of a counted current** `J` in the stationary state `p`: every jump
`i → j` adds `d i j`. `m1 t i = E[J_t 1_{X_t = i}]` and `m2 t i = E[J_t² 1_{X_t = i}]`, with
`J_0 = 0`. These are not assumptions: `isCurrentMoments_currentMoment` and
`IsCurrentMoments.eq_currentMoment` show that, for a stationary `p`, the expectation values of the
jump process satisfy them and are the only functions that do. -/
structure IsCurrentMoments (r d : ι → ι → ℝ) (p : ι → ℝ) (m1 m2 : ℝ → ι → ℝ) : Prop where
  initial_first : ∀ i, m1 0 i = 0
  initial_second : ∀ i, m2 0 i = 0
  first : ∀ t i, HasDerivAt (fun u => m1 u i)
    (masterRHS r (m1 t) i + ∑ j, flux r p j i * d j i) t
  second : ∀ t i, HasDerivAt (fun u => m2 u i)
    (masterRHS r (m2 t) i + 2 * ∑ j, flux r (m1 t) j i * d j i
      + ∑ j, flux r p j i * d j i ^ 2) t

/-- A stationary distribution stays the distribution of the process. -/
theorem currentMoment_zero_of_stationary {r : ι → ι → ℝ} {q : ι → ℝ}
    (hq : IsStationaryDistribution r q) (d : ι → ι → ℝ) (t : ℝ) :
    currentMoment r d q 0 t = q := by
  have h := eq_of_hasDerivAt_masterRHS_add (r := r) (g := 0)
    (y := currentMoment r d q 0) (z := fun _ => q)
    (fun t i => by simpa using hasDerivAt_currentMoment_zero r d q t i)
    (fun t i => by simpa [hq i] using hasDerivAt_const t (q i))
    (funext fun i => by simp)
  exact congrFun h t

/-- **In a stationary state the moments of the counter obey `IsCurrentMoments`.** -/
theorem isCurrentMoments_currentMoment {r : ι → ι → ℝ} {q : ι → ℝ}
    (hq : IsStationaryDistribution r q) (d : ι → ι → ℝ) :
    IsCurrentMoments r d q (currentMoment r d q 1) (currentMoment r d q 2) where
  initial_first i := by simp
  initial_second i := by simp
  first t i := by
    have h := hasDerivAt_currentMoment_one r d q t i
    rwa [currentMoment_zero_of_stationary hq] at h
  second t i := by
    have h := hasDerivAt_currentMoment_two r d q t i
    rwa [currentMoment_zero_of_stationary hq] at h

/-- **Every solution of the moment equations consists of the expectation values** of the jump
process. -/
theorem IsCurrentMoments.eq_currentMoment {r d : ι → ι → ℝ} {q : ι → ℝ} {m1 m2 : ℝ → ι → ℝ}
    (hm : IsCurrentMoments r d q m1 m2) (hq : IsStationaryDistribution r q) :
    m1 = currentMoment r d q 1 ∧ m2 = currentMoment r d q 2 := by
  have h := isCurrentMoments_currentMoment hq d
  have h1 : m1 = currentMoment r d q 1 :=
    eq_of_hasDerivAt_masterRHS_add (r := r) (g := fun _ i => ∑ j, flux r q j i * d j i)
      hm.first h.first (funext fun i => by rw [hm.initial_first, h.initial_first])
  refine ⟨h1, ?_⟩
  refine eq_of_hasDerivAt_masterRHS_add (r := r)
    (g := fun t i => 2 * (∑ j, flux r (m1 t) j i * d j i) + ∑ j, flux r q j i * d j i ^ 2)
    (fun t i => ?_) (fun t i => ?_)
    (funext fun i => by rw [hm.initial_second, h.initial_second])
  · rw [← add_assoc]
    exact hm.second t i
  · rw [← add_assoc, h1]
    exact h.second t i

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
