module

public import PhysicsMath.StatisticalMechanics.CurrentFluctuations.GeneratingFunction
public import PhysicsMath.StatisticalMechanics.CurrentFluctuations.Symmetry

/-!
# The upper large deviation bound for a counted current

The probability that the current `J_t / t` exceeds `a`, where `a` is at least the stationary current
`J̄`, decays at least as fast as `e^{-t I(a)}` with the rate function `I` (Chernoff's bound).

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process with rates that do not depend
on time.

## Main definitions
- `probabilityAtLeast r d p x t`: `P(J_t ≥ x)`

## Main results
- `probabilityAtLeast_le_exp_generatingFunction`: `P(J_t ≥ a t) ≤ e^{-λ a t} E[e^{λ J_t}]`
- `exists_probabilityAtLeast_le`: `P(J_t ≥ a t) ≤ C e^{t (e(λ) - λ a)}` for `λ ≥ 0`
- `eventually_probabilityAtLeast_le`: **`limsup (1/t) log P(J_t/t ≥ a) ≤ -I(a)`**, stated as: for
  every `c < I(a)` eventually `P(J_t ≥ a t) ≤ e^{-c t}`

## Not covered
The matching lower bound of the large deviation principle.

## References
- J. L. Lebowitz, H. Spohn, *A Gallavotti–Cohen-type symmetry in the large deviation functional for
  stochastic dynamics*, J. Stat. Phys. **95**, 333 (1999)
-/

@[expose] public section

open Real Finset Filter
open PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.FluctuationTheorems
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.CurrentFluctuations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r d : ι → ι → ℝ} {p : ι → ℝ}

/-- The probability `P(J_t ≥ x)` that the counter with the increments `d` has reached `x`. -/
noncomputable def probabilityAtLeast (r d : ι → ι → ℝ) (p : ι → ℝ) (x t : ℝ) : ℝ :=
  ∑ i, counterExpectation r (clockRate r) d p (fun y => if x ≤ y then 1 else 0) t i

omit [Fintype ι] in
private theorem jumpCount_smul (l : ℝ) (d : ι → ι → ℝ) {n : ℕ} (x : Fin (n + 1) → ι) :
    jumpCount (l • d) x = l * jumpCount d x := by
  rw [jumpCount, jumpCount, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [mul_zero]
  · rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]

/-- The expectation values are monotone in the observable. -/
private theorem counterExpectation_mono (hr : IsRateMatrix r) (hp : ∀ i, 0 ≤ p i) {f g : ℝ → ℝ}
    (hf : HasExpGrowth f) (hg : HasExpGrowth g) (hfg : ∀ y, f y ≤ g y) {t : ℝ} (ht : 0 ≤ t)
    (i : ι) :
    counterExpectation r (clockRate r) d p f t i
      ≤ counterExpectation r (clockRate r) d p g t i := by
  have hstep : ∀ n, stepExpectation r (clockRate r) d p f n i
      ≤ stepExpectation r (clockRate r) d p g n i := fun n => by
    refine sum_le_sum fun x _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hfg _) (pathProb_nonneg hp
        (fun _ => (isTransitionMatrix_stepMatrix hr (isClockRate_clockRate r)).nonneg) x)
    · exact le_rfl
  have hx : 0 ≤ clockRate r * t := mul_nonneg (clockRate_pos r).le ht
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  refine Summable.tsum_le_tsum (fun n => ?_)
    ((isGeometricBound_stepExpectation r (clockRate r) d p hf i).summable _)
    ((isGeometricBound_stepExpectation r (clockRate r) d p hg i).summable _)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hstep n) (pow_nonneg hx n)) (Nat.cast_nonneg _)

/-- Multiplying the increments by `λ` is the same as rescaling the observable. -/
private theorem counterExpectation_exp_smul (r d : ι → ι → ℝ) (p : ι → ℝ) (l c t : ℝ) (i : ι) :
    counterExpectation r (clockRate r) d p (fun y => c * exp (l * y)) t i
      = c * tiltedExpectation r (l • d) p t i := by
  have hstep : (fun n => stepExpectation r (clockRate r) d p (fun y => c * exp (l * y)) n i)
      = fun n => c * stepExpectation r (clockRate r) (l • d) p exp n i := by
    funext n
    simp only [stepExpectation, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [jumpCount_smul]; ring
    · rw [mul_zero]
  rw [tiltedExpectation, counterExpectation, counterExpectation, hstep,
    poissonAverage_const_mul]

/-- **Chernoff's bound**: `P(J_t ≥ a t) ≤ e^{-λ a t} E[e^{λ J_t}]` for `λ ≥ 0`. -/
theorem probabilityAtLeast_le_exp_generatingFunction (hr : IsRateMatrix r) (hp : ∀ i, 0 ≤ p i)
    (a : ℝ) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) :
    probabilityAtLeast r d p (a * t) t
      ≤ exp (-(l * a * t)) * generatingFunction r (l • d) p t := by
  rw [probabilityAtLeast, generatingFunction, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← counterExpectation_exp_smul r d p l (exp (-(l * a * t)))]
  refine counterExpectation_mono hr hp ?_ ?_ (fun y => ?_) ht i
  · refine ⟨1, 0, fun y => ?_⟩
    rw [zero_mul, exp_zero, mul_one]
    dsimp only
    split_ifs <;> simp
  · refine ⟨exp (-(l * a * t)), l, fun y => ?_⟩
    rw [abs_of_pos (mul_pos (exp_pos _) (exp_pos _)), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self y) hl)) (exp_pos _).le
  · split_ifs with hy
    · rw [← exp_add]
      refine one_le_exp ?_
      have := mul_le_mul_of_nonneg_left hy hl
      linarith
    · exact (mul_pos (exp_pos _) (exp_pos _)).le

/-- `P(J_t ≥ a t) ≤ C e^{t (e(λ) - λ a)}` for all times and `λ ≥ 0`. -/
theorem exists_probabilityAtLeast_le [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hp : IsDistribution p) (d : ι → ι → ℝ) (a : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 ≤ t →
      probabilityAtLeast r d p (a * t) t ≤ C * exp (-((l * a - scgf r (l • d)) * t)) := by
  obtain ⟨_, C, -, hC, hb⟩ := generatingFunction_bounds hr hirr hp (l • d)
  refine ⟨C, hC, fun t ht => ?_⟩
  refine (probabilityAtLeast_le_exp_generatingFunction hr hp.nonneg a hl ht).trans ?_
  refine (mul_le_mul_of_nonneg_left (hb t ht).2 (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

/-- **The upper large deviation bound**: for `a` at least the stationary current and every
`c < I(a)`, eventually `P(J_t ≥ a t) ≤ e^{-c t}`. -/
theorem eventually_probabilityAtLeast_le [Nonempty ι] (hr : IsRateMatrix r)
    (hirr : IsIrreducible r) (hp : IsDistribution p) {q : ι → ℝ} (hq : IsDistribution q)
    (hstat : IsStationaryDistribution r q) {a : ℝ} (ha : meanIncrement r q d ≤ a) {c : ℝ}
    (hc : (c : EReal) < rateFunction r d a) :
    ∀ᶠ t in atTop, probabilityAtLeast r d p (a * t) t ≤ exp (-(c * t)) := by
  obtain ⟨l, hl⟩ := lt_iSup_iff.1 hc
  rw [EReal.coe_lt_coe_iff] at hl
  obtain ⟨l', hl', hcl⟩ : ∃ l' : ℝ, 0 ≤ l' ∧ c < l' * a - scgf r (l' • d) := by
    rcases le_or_gt 0 l with h0 | hneg
    · exact ⟨l, h0, hl⟩
    refine ⟨0, le_rfl, ?_⟩
    rw [zero_smul, scgf_zero hr hirr, zero_mul, sub_zero]
    have h1 := mul_meanIncrement_le_scgf hr hirr hq hstat d l
    have h2 := mul_le_mul_of_nonpos_left ha hneg.le
    linarith
  obtain ⟨C, hC, hb⟩ := exists_probabilityAtLeast_le hr hirr hp d a hl'
  set e := l' * a - scgf r (l' • d) with he
  have hgap : 0 < e - c := sub_pos.2 hcl
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (log C / (e - c))] with t ht htC
  refine (hb t ht).trans ?_
  have hlog : log C ≤ t * (e - c) := (div_le_iff₀ hgap).1 htC
  calc C * exp (-(e * t)) = exp (log C + -(e * t)) := by rw [exp_add, exp_log hC]
    _ ≤ exp (-(c * t)) := exp_le_exp.2 (by linarith)

end PhysicsMath.StatisticalMechanics.CurrentFluctuations
