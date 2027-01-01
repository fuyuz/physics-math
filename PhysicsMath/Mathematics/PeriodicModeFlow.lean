module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.LinearODEUnique
public import PhysicsMath.Mathematics.OperatorSplitting
public import PhysicsMath.Mathematics.PlaneFixedVector
public import PhysicsMath.Mathematics.TurningMode

/-!
# Periodic solutions as fixed vectors of the flow

The equations `u' = k v`, `v' = J k v + λ m u` of `TurningMode.lean` become, for `u` and the current
`c = J u - v`, the linear system `u' = k (J u - c)`, `c' = -λ m u`. Its flow over one period is a
linear map of `ℂ²`, and the periodic solutions belong to the fixed vectors of this map. So the
exponents `λ` are the zeros of a determinant. Pure mathematics; no physical assumption is used.

## Main definitions
- `amplitudeStep J`, `currentStep`: the linear maps `(u, c) ↦ (J u - c, 0)` and `(u, c) ↦ (0, -u)`
- `modeFlow J k m lam x`: the flow of the system

## Main results
- `IsPeriodicMode.exists_fixedVector`, `isPeriodicMode_of_fixedVector`: **the periodic solutions
  belong to the fixed vectors of the flow over one period**
-/

@[expose] public section

open Function

namespace PhysicsMath.Mathematics

/-- The linear map `(u, c) ↦ (J u - c, 0)`. -/
noncomputable def amplitudeStep (J : ℝ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  ((J : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0

/-- The linear map `(u, c) ↦ (0, -u)`. -/
noncomputable def currentStep : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (0 : ℂ × ℂ →L[ℂ] ℂ).prod (-ContinuousLinearMap.fst ℂ ℂ ℂ)

@[simp] theorem amplitudeStep_apply (J : ℝ) (y : ℂ × ℂ) :
    amplitudeStep J y = (J * y.1 - y.2, 0) := by
  simp [amplitudeStep]

@[simp] theorem currentStep_apply (y : ℂ × ℂ) : currentStep y = (0, -y.1) := by
  simp [currentStep]

/-- The flow of the system `u' = k (J u - c)`, `c' = -λ m u` from `0` to `x`. -/
noncomputable def modeFlow (J : ℝ) (k m : ℝ → ℝ) (lam : ℂ) (x : ℝ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  dysonSeries (splitGenerator (amplitudeStep J) currentStep k m lam) x

variable {ℓ J : ℝ} {k m : ℝ → ℝ} {lam : ℂ} {u v : ℝ → ℂ} {y : ℂ × ℂ}

@[simp] theorem modeFlow_zero : modeFlow J k m lam 0 = 1 := dysonSeries_zero _

/-- The coefficient of the system. -/
theorem splitGenerator_step_apply (x : ℝ) (y : ℂ × ℂ) :
    splitGenerator (amplitudeStep J) currentStep k m lam x y
      = (k x * (J * y.1 - y.2), -(lam * (m x * y.1))) := by
  ext
  · simp [splitGenerator]
  · simp [splitGenerator, mul_assoc]

theorem hasDerivAt_modeFlow_apply (hk : Continuous k) (hm : Continuous m) (y : ℂ × ℂ) (x : ℝ) :
    HasDerivAt (fun x => modeFlow J k m lam x y)
      (splitGenerator (amplitudeStep J) currentStep k m lam x (modeFlow J k m lam x y)) x :=
  ((ContinuousLinearMap.apply ℂ (ℂ × ℂ) y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_dysonSeries (continuous_splitGenerator hk hm lam) x)

/-- **Uniqueness**: a solution of the system is the flow applied to its initial value. -/
theorem eq_modeFlow_apply (hk : Continuous k) (hm : Continuous m) {Y : ℝ → ℂ × ℂ}
    (hY : ∀ x, HasDerivAt Y (splitGenerator (amplitudeStep J) currentStep k m lam x (Y x)) x) :
    Y = fun x => modeFlow J k m lam x (Y 0) :=
  eq_of_hasDerivAt_linear
    (A := fun x => (splitGenerator (amplitudeStep J) currentStep k m lam x).restrictScalars ℝ)
    ((ContinuousLinearMap.restrictScalarsL ℂ (ℂ × ℂ) (ℂ × ℂ) ℝ ℝ).continuous.comp
      (continuous_splitGenerator hk hm lam)) hY (hasDerivAt_modeFlow_apply hk hm (Y 0)) (by simp)

/-- **A periodic solution belongs to a fixed vector of the flow over one period.** -/
theorem IsPeriodicMode.exists_fixedVector (h : IsPeriodicMode ℓ (-J) k m lam u v) :
    ∃ y, y ≠ 0 ∧ modeFlow J k m lam ℓ y = y
      ∧ ∀ x, modeFlow J k m lam x y = (u x, J * u x - v x) := by
  have h1 := eq_modeFlow_apply (J := J) (lam := lam) (Y := fun x => (u x, J * u x - v x))
    h.continuous_speed h.continuous_weight fun x => by
      rw [splitGenerator_step_apply]
      refine ((h.hasDerivAt_u x).prodMk (((h.hasDerivAt_u x).const_mul (J : ℂ)).sub
        (h.hasDerivAt_v x))).congr_deriv ?_
      ext
      · simp
      · push_cast
        ring
  have h2 : ∀ x, modeFlow J k m lam x (u 0, J * u 0 - v 0) = (u x, J * u x - v x) :=
    fun x => (congrFun h1 x).symm
  refine ⟨(u 0, J * u 0 - v 0), fun h0 => h.ne_zero (funext fun x => ?_), ?_, h2⟩
  · have h3 := h2 x
    rw [h0, map_zero] at h3
    exact (congrArg Prod.fst h3).symm
  · rw [h2, h.periodic.eq, h.periodic_velocity.eq]

/-- **A fixed vector of the flow over one period belongs to a periodic solution.** -/
theorem isPeriodicMode_of_fixedVector (hℓ : 0 < ℓ) (hk : Continuous k) (hm : Continuous m)
    (hkℓ : Periodic k ℓ) (hmℓ : Periodic m ℓ) (hk0 : ∀ x, 0 < k x) (hm0 : ∀ x, 0 < m x)
    (hy : y ≠ 0) (hfix : modeFlow J k m lam ℓ y = y) :
    IsPeriodicMode ℓ (-J) k m lam (fun x => (modeFlow J k m lam x y).1)
      fun x => J * (modeFlow J k m lam x y).1 - (modeFlow J k m lam x y).2 := by
  have hd := hasDerivAt_modeFlow_apply (J := J) (lam := lam) hk hm y
  simp only [splitGenerator_step_apply] at hd
  have hd1 := fun x => (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (hd x)
  have hd2 := fun x => (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (hd x)
  simp only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    at hd1 hd2
  have hper : ∀ x, modeFlow J k m lam (x + ℓ) y = modeFlow J k m lam x y := fun x => by
    have h1 := eq_modeFlow_apply (J := J) (lam := lam) (Y := fun x => modeFlow J k m lam (x + ℓ) y)
      hk hm fun x => by
        have h2 := (hasDerivAt_modeFlow_apply (J := J) (lam := lam) hk hm y (x + ℓ)).comp_add_const
          x ℓ
        rwa [splitGenerator, hkℓ, hmℓ] at h2
    have h3 := congrFun h1 x
    simp only [zero_add, hfix] at h3
    exact h3
  have hv : ∀ x, HasDerivAt (fun x => J * (modeFlow J k m lam x y).1 - (modeFlow J k m lam x y).2)
      (-(((-J : ℝ) : ℂ) * (k x * (J * (modeFlow J k m lam x y).1 - (modeFlow J k m lam x y).2)))
        + lam * (m x * (modeFlow J k m lam x y).1)) x := fun x =>
    (((hd1 x).const_mul (J : ℂ)).sub (hd2 x)).congr_deriv (by
      push_cast
      ring)
  refine ⟨hℓ, hk, hm, hkℓ, hmℓ, hk0, hm0, fun h0 => hy ?_, fun x => by rw [hper], fun x => by
    rw [hper], hd1, hv⟩
  have h1 : (modeFlow J k m lam 0 y).1 = 0 := congrFun h0 0
  have h2 := (hd1 0).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
    (.of_forall fun x => congrFun h0 x))
  rw [h1, mul_zero, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero] at h2
  have h3 := h2.resolve_left (hk0 0).ne'
  rw [modeFlow_zero] at h1 h3
  exact Prod.ext h1 h3

end PhysicsMath.Mathematics
