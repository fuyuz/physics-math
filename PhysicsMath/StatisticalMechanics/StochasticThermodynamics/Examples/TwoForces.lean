module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Covariance

/-!
# A ring of three states with two forces

A particle jumps around three sites. All rates are `1` except the forward rates of two edges:
`k e^{F 0}` from site `0` to `1`, and `e^{F 1}` from `1` to `2`. The counter `a` counts the net
number of jumps across the edge of the force `F a`.

For `k = 1` the rates satisfy detailed balance without forces, and Onsager's relations hold with
`L 0 1 = L 1 0 = 1/9 ≠ 0`: a force on one edge drives a current through the other one. For `k = 2` a
current flows without forces, and the linear responses are **not** reciprocal: `∂J 0/∂F 1 = 5/36`
but `∂J 1/∂F 0 = 1/8`. So Onsager's relations need detailed balance in the unperturbed state.

## Main results
- `isNearEquilibrium_twoForceRates`: for `k = 1` the assumptions of `NearEquilibrium.lean` hold
- `onsagerCoefficient_twoForceRates_01`, `onsagerCoefficient_twoForceRates_10`
- `onsager_twoForceRates`: `L 0 1 = L 1 0 = 1/9`
- `not_reciprocal_twoForceRates`: without detailed balance the relation fails
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical

variable (k : ℝ)

/-- The rates of the ring: `k e^{F 0}` from `0` to `1`, `e^{F 1}` from `1` to `2`, and `1` for the
other jumps. -/
noncomputable def twoForceRates (F : Fin 2 → ℝ) (i j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 1 then k * exp (F 0) else if i = 1 ∧ j = 2 then exp (F 1) else
    if i = j then 0 else 1

/-- The counters of the net number of jumps across the edges `0 → 1` and `1 → 2`. -/
def twoForceIncrement (a : Fin 2) (i j : Fin 3) : ℝ :=
  if i = a.castSucc ∧ j = a.succ then 1 else if i = a.succ ∧ j = a.castSucc then -1 else 0

/-- The stationary distribution of the ring. -/
noncomputable def twoForceStationary (F : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let a := k * exp (F 0)
  let b := exp (F 1)
  fun i => ![2 + b, 1 + 2 * a, 1 + b + a * b] i / (4 + 2 * a + 2 * b + a * b)

/-- The stationary current around the ring. -/
noncomputable def twoForceFlow (F : Fin 2 → ℝ) : ℝ :=
  (k * exp (F 0) * exp (F 1) - 1)
    / (4 + 2 * (k * exp (F 0)) + 2 * exp (F 1) + k * exp (F 0) * exp (F 1))

variable {k}

theorem twoForceRates_pos (hk : 0 < k) (F : Fin 2 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    0 < twoForceRates k F i j := by
  unfold twoForceRates
  split_ifs
  exacts [mul_pos hk (exp_pos _), exp_pos _, one_pos]

theorem isRateMatrix_twoForceRates (hk : 0 < k) (F : Fin 2 → ℝ) :
    IsRateMatrix (twoForceRates k F) := fun _ _ hij => (twoForceRates_pos hk F hij).le

theorem isIrreducible_twoForceRates (hk : 0 < k) (F : Fin 2 → ℝ) :
    IsIrreducible (twoForceRates k F) := fun i j => by
  by_cases h : i = j
  · rw [h]
  · exact Relation.ReflTransGen.single ⟨h, twoForceRates_pos hk F h⟩

/-- The stationary distribution of the ring is `twoForceStationary`. -/
theorem stationaryDistribution_twoForceRates (hk : 0 < k) (F : Fin 2 → ℝ) :
    stationaryDistribution (twoForceRates k F) = twoForceStationary k F := by
  have ha : 0 < k * exp (F 0) := mul_pos hk (exp_pos _)
  have hb : 0 < exp (F 1) := exp_pos _
  have hZ : 0 < 4 + 2 * (k * exp (F 0)) + 2 * exp (F 1) + k * exp (F 0) * exp (F 1) := by
    positivity
  refine (eq_stationaryDistribution (isRateMatrix_twoForceRates hk F)
    (isIrreducible_twoForceRates hk F) ⟨fun i => ?_, ?_⟩ fun i => ?_).symm
  · unfold twoForceStationary
    refine div_nonneg ?_ hZ.le
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      positivity
  · simp only [twoForceStationary, Fin.sum_univ_three, Matrix.cons_val, ← add_div]
    rw [div_eq_one_iff_eq hZ.ne']
    ring
  · fin_cases i <;>
      simp [masterRHS, flux, twoForceRates, twoForceStationary, Fin.sum_univ_three] <;> ring

/-- Both counters carry the same current, the one around the ring. -/
theorem forceCurrent_twoForceRates (hk : 0 < k) (a : Fin 2) :
    forceCurrent (twoForceRates k) twoForceIncrement a = twoForceFlow k := by
  funext F
  have hZ : 4 + 2 * (k * exp (F 0)) + 2 * exp (F 1) + k * exp (F 0) * exp (F 1) ≠ 0 := by
    have := mul_pos hk (exp_pos (F 0))
    positivity
  rw [forceCurrent, stationaryDistribution_twoForceRates hk, meanCurrent_eq]
  · fin_cases a <;>
      simp [flux, twoForceRates, twoForceStationary, twoForceIncrement, twoForceFlow,
        Fin.sum_univ_three] <;> field_simp <;> ring
  · intro i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [twoForceIncrement]

private theorem differentiableAt_twoForceFlow (hk : 0 < k) (F : Fin 2 → ℝ) :
    DifferentiableAt ℝ (twoForceFlow k) F := by
  have hZ : 4 + 2 * (k * exp (F 0)) + 2 * exp (F 1) + k * exp (F 0) * exp (F 1) ≠ 0 := by
    have := mul_pos hk (exp_pos (F 0))
    positivity
  unfold twoForceFlow
  fun_prop (disch := exact hZ)

/-- A derivative of the current in the direction of one force is computed along a line. -/
private theorem onsagerCoefficient_eq_of_line (hk : 0 < k) (a b : Fin 2) {f : ℝ → ℝ} {f' : ℝ}
    (hf : ∀ s, twoForceFlow k (Pi.single b s) = f s) (hf' : HasDerivAt f f' 0) :
    onsagerCoefficient (twoForceRates k) twoForceIncrement a b = f' := by
  have hline : HasDerivAt (fun s : ℝ => (Pi.single b s : Fin 2 → ℝ)) (Pi.single b 1) 0 := by
    refine hasDerivAt_pi.mpr fun c => ?_
    by_cases h : c = b
    · subst h
      simpa using hasDerivAt_id' (0 : ℝ)
    · simpa [h] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hd := (differentiableAt_twoForceFlow hk (Pi.single b 0)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hline
  rw [Pi.single_zero] at hd
  rw [onsagerCoefficient, forceCurrent_twoForceRates hk]
  exact hd.unique (hf'.congr_of_eventuallyEq (Eventually.of_forall hf))

/-- `∂J 1/∂F 0 = 9 k / (6 + 3 k)²`. -/
theorem onsagerCoefficient_twoForceRates_10 (hk : 0 < k) :
    onsagerCoefficient (twoForceRates k) twoForceIncrement 1 0 = 9 * k / (6 + 3 * k) ^ 2 := by
  have h6 : (6 : ℝ) + 3 * k ≠ 0 := by positivity
  refine onsagerCoefficient_eq_of_line hk 1 0
    (f := fun s => (k * exp s - 1) / (6 + 3 * (k * exp s))) (fun s => ?_) ?_
  · simp only [twoForceFlow, Pi.single_eq_same, Pi.single_eq_of_ne (one_ne_zero (α := Fin 2)),
      exp_zero]
    congr 1 <;> ring
  have ha := (hasDerivAt_exp (0 : ℝ)).const_mul k
  have h := (ha.sub_const 1).fun_div ((ha.const_mul 3).const_add 6) (by simpa using h6)
  refine h.congr_deriv ?_
  rw [exp_zero]
  ring

/-- `∂J 0/∂F 1 = (k (6 + 3 k) - (k - 1) (k + 2)) / (6 + 3 k)²`. -/
theorem onsagerCoefficient_twoForceRates_01 (hk : 0 < k) :
    onsagerCoefficient (twoForceRates k) twoForceIncrement 0 1
      = (k * (6 + 3 * k) - (k - 1) * (k + 2)) / (6 + 3 * k) ^ 2 := by
  have h6 : (6 : ℝ) + 3 * k ≠ 0 := by positivity
  refine onsagerCoefficient_eq_of_line hk 0 1
    (f := fun s => (k * exp s - 1) / (4 + 2 * k + (2 + k) * exp s)) (fun s => ?_) ?_
  · simp only [twoForceFlow, Pi.single_eq_same, Pi.single_eq_of_ne (zero_ne_one (α := Fin 2)),
      exp_zero]
    congr 1 <;> ring
  have h := (((hasDerivAt_exp (0 : ℝ)).const_mul k).sub_const 1).fun_div
    (((hasDerivAt_exp (0 : ℝ)).const_mul (2 + k)).const_add (4 + 2 * k))
    (by rw [exp_zero]; exact ne_of_gt (by linarith))
  refine h.congr_deriv ?_
  rw [exp_zero]
  ring

/-- **For `k = 1` the ring satisfies all assumptions near equilibrium.** -/
theorem isNearEquilibrium_twoForceRates :
    IsNearEquilibrium 1 (fun _ => 0) twoForceIncrement (twoForceRates 1) where
  antisymm a i j := by
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [twoForceIncrement]
  differentiable i j _ := by
    have h : ∀ a : Fin 2, DifferentiableAt ℝ (fun F : Fin 2 → ℝ => exp (F a)) 0 := fun a =>
      (differentiableAt_apply (𝕜 := ℝ) a 0).exp
    unfold twoForceRates
    split_ifs
    exacts [(h 0).const_mul 1, h 1, differentiableAt_const _]
  rate := Eventually.of_forall fun F => isRateMatrix_twoForceRates one_pos F
  reversible := Eventually.of_forall fun F i j hij =>
    ⟨fun _ => twoForceRates_pos one_pos F hij.symm, fun _ => twoForceRates_pos one_pos F hij⟩
  irreducible := isIrreducible_twoForceRates one_pos 0
  detailedBalance := Eventually.of_forall fun F i j hij _ => by
    fin_cases i <;> fin_cases j <;>
      simp [twoForceRates, twoForceIncrement, affinity, Fin.sum_univ_two, log_inv] at hij ⊢

/-- **Onsager's relation in the ring**: `L 0 1 = L 1 0 = 1/9`. -/
theorem onsager_twoForceRates :
    onsagerCoefficient (twoForceRates 1) twoForceIncrement 0 1 = 1 / 9 ∧
      onsagerCoefficient (twoForceRates 1) twoForceIncrement 1 0 = 1 / 9 := by
  rw [onsagerCoefficient_twoForceRates_01 one_pos, onsagerCoefficient_twoForceRates_10 one_pos]
  norm_num

/-- **Without detailed balance the relation fails**: for `k = 2` a current flows without forces and
`L 0 1 ≠ L 1 0`. -/
theorem not_reciprocal_twoForceRates :
    onsagerCoefficient (twoForceRates 2) twoForceIncrement 0 1
        ≠ onsagerCoefficient (twoForceRates 2) twoForceIncrement 1 0 ∧
      forceCurrent (twoForceRates 2) twoForceIncrement 0 0 = 1 / 12 := by
  rw [onsagerCoefficient_twoForceRates_01 two_pos, onsagerCoefficient_twoForceRates_10 two_pos,
    forceCurrent_twoForceRates two_pos]
  norm_num [twoForceFlow]

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
