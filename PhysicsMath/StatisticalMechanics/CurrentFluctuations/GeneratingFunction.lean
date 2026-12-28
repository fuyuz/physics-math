module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.Mathematics.CooperativeSystem
public import PhysicsMath.StatisticalMechanics.CurrentFluctuations.TiltedGenerator
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CurrentMoments

/-!
# The generating function of a counted current and its large-time limit

Every jump `i → j` adds `h i j` to a counter `J`. From the probability of the trajectories
(`counterExpectation`) the expectation values `Z t i = E[e^{J_t} 1_{X_t = i}]` obey
`Z' = Z T` with the tilted generator `T`, so `Z t = p e^{tT}`. For irreducible rates
`(1/t) log E[e^{J_t}] → e(h)`, the Perron root of `T`, for every initial distribution. For a current
with increments `d` take `h = λ d`.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process with rates that do not depend
on time.

## Main definitions
- `tiltedExpectation r h p t i`, `generatingFunction r h p t = E[e^{J_t}]`

## Main results
- `hasDerivAt_tiltedExpectation`: `Z' = Z T`
- `tiltedExpectation_eq_vecMul_exp`: `Z t = p e^{tT}`
- `generatingFunction_bounds`: `c e^{t e(h)} ≤ E[e^{J_t}] ≤ C e^{t e(h)}`
- `tendsto_log_generatingFunction_div`: **`(1/t) log E[e^{J_t}] → e(h)`**

## References
- J. L. Lebowitz, H. Spohn, *A Gallavotti–Cohen-type symmetry in the large deviation functional for
  stochastic dynamics*, J. Stat. Phys. **95**, 333 (1999)
-/

@[expose] public section

open Real Finset Matrix Filter
open scoped Topology
open PhysicsMath.Mathematics PhysicsMath.Mathematics.PerronFrobenius
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.CurrentFluctuations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r h : ι → ι → ℝ} {p : ι → ℝ}

/-- `E[e^{J_t} 1_{X_t = i}]` for the counter `J` with the increments `h` and the initial
distribution `p`. -/
noncomputable def tiltedExpectation (r h : ι → ι → ℝ) (p : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  counterExpectation r (clockRate r) h p exp t i

/-- The **generating function** `E[e^{J_t}]`. -/
noncomputable def generatingFunction (r h : ι → ι → ℝ) (p : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, tiltedExpectation r h p t i

theorem hasExpGrowth_exp : HasExpGrowth fun y : ℝ => exp y := by
  refine ⟨1, 1, fun y => ?_⟩
  rw [abs_of_pos (exp_pos y), one_mul, one_mul, Real.norm_eq_abs]
  exact exp_le_exp.2 (le_abs_self y)

@[simp]
theorem tiltedExpectation_zero (r h : ι → ι → ℝ) (p : ι → ℝ) : tiltedExpectation r h p 0 = p := by
  funext i
  rw [tiltedExpectation, counterExpectation_zero, exp_zero, mul_one]

private theorem counterExpectation_exp_add (r h : ι → ι → ℝ) (p : ι → ℝ) (a t : ℝ) (i : ι) :
    counterExpectation r (clockRate r) h p (fun y => exp (y + a)) t i
      = exp a * tiltedExpectation r h p t i := by
  have hstep : (fun n => stepExpectation r (clockRate r) h p (fun y => exp (y + a)) n i)
      = fun n => exp a * stepExpectation r (clockRate r) h p exp n i := by
    funext n
    simp only [stepExpectation, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [exp_add]; ring
    · rw [mul_zero]
  rw [tiltedExpectation, counterExpectation, counterExpectation, hstep,
    poissonAverage_const_mul]

/-- **The forward equation** `Z' = Z T` with the tilted generator `T`. -/
theorem hasDerivAt_tiltedExpectation (r h : ι → ι → ℝ) (p : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun u => tiltedExpectation r h p u i)
      ((tiltedExpectation r h p t ᵥ* tiltedGenerator r h) i) t := by
  have hd := hasDerivAt_counterExpectation (Λ := clockRate r) r h p (clockRate_pos r).ne'
    hasExpGrowth_exp t i
  refine hd.congr_deriv ?_
  have hentry : ∀ j, tiltedExpectation r h p t j * tiltedGenerator r h j i
      = (if j = i then 0 else r j i)
          * counterExpectation r (clockRate r) h p (fun y => exp (y + h j i)) t j
        - if j = i then (∑ k, if i = k then 0 else r i k) * tiltedExpectation r h p t i
          else 0 := by
    intro j
    rw [counterExpectation_exp_add]
    rcases eq_or_ne j i with rfl | hji
    · rw [tiltedGenerator_self, ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [tiltedGenerator_of_ne hji, ite_eq_right hji, ite_eq_right hji]
      ring
  simp only [vecMul, dotProduct, hentry, sum_sub_distrib, sum_ite_eq']
  rw [ite_eq_left (Finset.mem_univ i)]
  simp only [tiltedExpectation]

private theorem hasDerivAt_tiltedExpectation_pi (r h : ι → ι → ℝ) (p : ι → ℝ) (t : ℝ) :
    HasDerivAt (tiltedExpectation r h p) (tiltedExpectation r h p t ᵥ* tiltedGenerator r h) t :=
  hasDerivAt_pi.2 (hasDerivAt_tiltedExpectation r h p t)

/-- **The generating function is given by the semigroup** of the tilted generator:
`E[e^{J_t} 1_{X_t = i}] = (p e^{tT}) i`. -/
theorem tiltedExpectation_eq_vecMul_exp (r h : ι → ι → ℝ) (p : ι → ℝ) (t : ℝ) :
    tiltedExpectation r h p t = p ᵥ* NormedSpace.exp (t • tiltedGenerator r h) := by
  let : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  set T := tiltedGenerator r h with hT
  let V : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.vecMulLinear T)
  have hV : LipschitzWith ‖V‖₊ V := V.lipschitzWith
  have hexp : ∀ s : ℝ, HasDerivAt (fun u : ℝ => p ᵥ* NormedSpace.exp (u • T))
      (V (p ᵥ* NormedSpace.exp (s • T))) s := by
    intro s
    let W : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun M => p ᵥ* M
        map_add' := fun M N => vecMul_add M N p
        map_smul' := fun c M => vecMul_smul p c M }
    have h1 := W.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const (𝕂 := ℝ) T s)
    have h2 : W (NormedSpace.exp (s • T) * T) = V (p ᵥ* NormedSpace.exp (s • T)) :=
      (vecMul_vecMul p (NormedSpace.exp (s • T)) T).symm
    exact h1.congr_deriv h2
  have heq := ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => Set.univ) (t₀ := 0)
    (f := tiltedExpectation r h p) (g := fun u : ℝ => p ᵥ* NormedSpace.exp (u • T))
    (fun _ => hV.lipschitzOnWith)
    (fun s => ⟨hasDerivAt_tiltedExpectation_pi r h p s, Set.mem_univ _⟩)
    (fun s => ⟨hexp s, Set.mem_univ _⟩)
    (by rw [tiltedExpectation_zero, zero_smul, NormedSpace.exp_zero, vecMul_one])
  exact congrFun heq t

/-- The expectation values are nonnegative. -/
theorem tiltedExpectation_nonneg (hr : IsRateMatrix r) (hp : ∀ i, 0 ≤ p i) {t : ℝ} (ht : 0 ≤ t)
    (i : ι) : 0 ≤ tiltedExpectation r h p t i := by
  refine nonneg_of_cooperative (K := fun _ i j => tiltedGenerator r h j i)
    (q := tiltedExpectation r h p) (τ := t) (fun _ _ => continuousOn_const)
    (fun _ _ i j hij => ?_) (fun s _ i => ?_) (fun i => ?_) t ⟨ht, le_rfl⟩ i
  · rw [tiltedGenerator_of_ne hij.symm]
    exact mul_nonneg (hr j i hij.symm) (exp_pos _).le
  · refine ((hasDerivAt_tiltedExpectation r h p s i).congr_deriv ?_).hasDerivWithinAt
    exact sum_congr rfl fun j _ => mul_comm _ _
  · rw [tiltedExpectation_zero]
    exact hp i

/-- Paired with an eigenvector of the tilted generator the expectation values grow exactly
exponentially. -/
theorem sum_tiltedExpectation_mul_eigenvector {e : ℝ} {v : ι → ℝ}
    (hv : tiltedGenerator r h *ᵥ v = e • v) (p : ι → ℝ) (t : ℝ) :
    ∑ i, tiltedExpectation r h p t i * v i = exp (e * t) * ∑ i, p i * v i := by
  set F : ℝ → ℝ := fun s => exp (-(e * s)) * ∑ i, tiltedExpectation r h p s i * v i with hF
  have hderiv : ∀ s, HasDerivAt F 0 s := fun s => by
    have h1 := HasDerivAt.fun_sum (u := univ) fun i (_ : i ∈ univ) =>
      (hasDerivAt_tiltedExpectation r h p s i).mul_const (v i)
    have h2 : ∑ i, (tiltedExpectation r h p s ᵥ* tiltedGenerator r h) i * v i
        = e * ∑ i, tiltedExpectation r h p s i * v i := by
      change (tiltedExpectation r h p s ᵥ* tiltedGenerator r h) ⬝ᵥ v
        = e * (tiltedExpectation r h p s ⬝ᵥ v)
      rw [← dotProduct_mulVec, hv, dotProduct_smul, smul_eq_mul]
    rw [h2] at h1
    have h3 := (((hasDerivAt_id s).const_mul e).neg.exp).mul h1
    refine h3.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    ring
  have hconst : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
  simp only [hF, mul_zero, neg_zero, exp_zero, one_mul, tiltedExpectation_zero] at hconst
  rw [← hconst, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- **The generating function grows like `e^{t e(h)}`**, up to two constant factors. -/
theorem generatingFunction_bounds [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hp : IsDistribution p) (h : ι → ι → ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t, 0 ≤ t →
      c * exp (scgf r h * t) ≤ generatingFunction r h p t ∧
        generatingFunction r h p t ≤ C * exp (scgf r h * t) := by
  obtain ⟨v, hv, hev⟩ := exists_pos_eigenvector_tiltedGenerator hr hirr h
  obtain ⟨m, -, hm⟩ := exists_min_image univ v univ_nonempty
  obtain ⟨M, -, hM⟩ := exists_max_image univ v univ_nonempty
  have hpv : 0 < ∑ i, p i * v i := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
      by_contra hcon
      have : ∑ i, p i ≤ 0 := sum_nonpos fun i _ => not_lt.1 fun hi => hcon ⟨i, hi⟩
      linarith [hp.sum_eq_one]
    exact sum_pos' (fun j _ => mul_nonneg (hp.nonneg j) (hv j).le)
      ⟨i, mem_univ i, mul_pos hi (hv i)⟩
  refine ⟨(∑ i, p i * v i) / v M, (∑ i, p i * v i) / v m, div_pos hpv (hv M),
    div_pos hpv (hv m), fun t ht => ?_⟩
  have hsum := sum_tiltedExpectation_mul_eigenvector hev p t
  have h0 : ∀ i, 0 ≤ tiltedExpectation r h p t i :=
    tiltedExpectation_nonneg hr hp.nonneg ht
  have hupper : ∑ i, tiltedExpectation r h p t i * v i ≤ generatingFunction r h p t * v M := by
    rw [generatingFunction, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i (mem_univ i)) (h0 i)
  have hlower : generatingFunction r h p t * v m ≤ ∑ i, tiltedExpectation r h p t i * v i := by
    rw [generatingFunction, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i (mem_univ i)) (h0 i)
  rw [hsum] at hupper hlower
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (hv M), mul_comm (∑ i, p i * v i)]
    exact hupper
  · rw [div_mul_eq_mul_div, le_div_iff₀ (hv m), mul_comm (∑ i, p i * v i)]
    exact hlower

theorem generatingFunction_pos [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hp : IsDistribution p) (h : ι → ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < generatingFunction r h p t := by
  obtain ⟨c, _, hc, -, hb⟩ := generatingFunction_bounds hr hirr hp h
  exact lt_of_lt_of_le (mul_pos hc (exp_pos _)) (hb t ht).1

/-- **The scaled cumulant generating function**: `(1/t) log E[e^{J_t}] → e(h)` for every initial
distribution. -/
theorem tendsto_log_generatingFunction_div [Nonempty ι] (hr : IsRateMatrix r)
    (hirr : IsIrreducible r) (hp : IsDistribution p) (h : ι → ι → ℝ) :
    Tendsto (fun t => log (generatingFunction r h p t) / t) atTop (𝓝 (scgf r h)) := by
  obtain ⟨c, C, hc, hC, hb⟩ := generatingFunction_bounds hr hirr hp h
  have hlim : ∀ a : ℝ, Tendsto (fun t => a / t + scgf r h) atTop (𝓝 (scgf r h)) := fun a => by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add_const (scgf r h)
  have hlog : ∀ a t : ℝ, 0 < a → 0 < t →
      log (a * exp (scgf r h * t)) / t = log a / t + scgf r h := fun a t ha ht => by
    rw [log_mul ha.ne' (exp_pos _).ne', log_exp, add_div, mul_div_cancel_right₀ _ ht.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (log c)) (hlim (log C)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← hlog c t hc ht]
    exact div_le_div_of_nonneg_right
      (log_le_log (mul_pos hc (exp_pos _)) (hb t ht.le).1) ht.le
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← hlog C t hC ht]
    exact div_le_div_of_nonneg_right
      (log_le_log (generatingFunction_pos hr hirr hp h ht.le) (hb t ht.le).2) ht.le

end PhysicsMath.StatisticalMechanics.CurrentFluctuations
