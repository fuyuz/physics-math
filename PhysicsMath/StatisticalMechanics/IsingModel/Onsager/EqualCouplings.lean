module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.AlgebraicIntegrals
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Duality

/-!
# The energies of the fermions for equal couplings

For equal couplings `K` the energies of `Dispersion` obey `cosh ε(q) = h(K) - cos q` with
`h(K) = sinh 2K + 1/sinh 2K`, and `h = 2` only at the critical coupling. This file collects the
first and second derivatives of `h` and of `ε(q)` with respect to `K`, which `Regularity.lean`
integrates over `q`.

## Physical assumptions
Those of `FreeEnergy`.

## Main definitions
- `isingHopping`: `h`; `isingHoppingSlope`, `isingHoppingCurvature`
- `isingEnergySlope`, `isingEnergyCurvature`: `∂ε/∂K`, `∂²ε/∂K²`

## Main results
- `dispersionArg_self`, `hasDerivAt_arcosh_isingHopping`, `hasDerivAt_isingEnergySlope`
- `abs_isingEnergySlope_le`: the derivative of the energies stays bounded at the critical point

## References
- L. Onsager, Phys. Rev. **65**, 117 (1944)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Real MeasureTheory intervalIntegral Filter Set PhysicsMath.Mathematics
open scoped Topology ContDiff

variable {K q : ℝ}

/-- `h(K) = sinh 2K + 1 / sinh 2K`, so that `cosh ε(q) = h(K) - cos q` for equal couplings. -/
noncomputable def isingHopping (K : ℝ) : ℝ := sinh (2 * K) + (sinh (2 * K))⁻¹

/-- The derivative `h'(K)`. -/
noncomputable def isingHoppingSlope (K : ℝ) : ℝ :=
  2 * cosh (2 * K) * (1 - (sinh (2 * K))⁻¹ ^ 2)

/-- The derivative `h''(K)`. -/
noncomputable def isingHoppingCurvature (K : ℝ) : ℝ :=
  4 * sinh (2 * K) * (1 - (sinh (2 * K))⁻¹ ^ 2)
    + 8 * cosh (2 * K) ^ 2 * (sinh (2 * K))⁻¹ ^ 3

/-- The derivative of `ε(q)` with respect to `K`. -/
noncomputable def isingEnergySlope (K q : ℝ) : ℝ :=
  isingHoppingSlope K / √((isingHopping K - cos q) ^ 2 - 1)

/-- The second derivative of `ε(q)` with respect to `K`. -/
noncomputable def isingEnergyCurvature (K q : ℝ) : ℝ :=
  isingHoppingCurvature K / √((isingHopping K - cos q) ^ 2 - 1)
    - isingHoppingSlope K ^ 2 * (isingHopping K - cos q)
      / √((isingHopping K - cos q) ^ 2 - 1) ^ 3

/-- `sinh 2K > 0` for `K > 0`. -/
theorem sinh_two_mul_pos (hK : 0 < K) : 0 < sinh (2 * K) :=
  sinh_pos_iff.mpr (mul_pos two_pos hK)

/-- `h(K) - 2 = (s - 1)² / s` with `s = sinh 2K`. -/
theorem isingHopping_sub_two (hK : 0 < K) :
    isingHopping K - 2 = (sinh (2 * K) - 1) ^ 2 / sinh (2 * K) := by
  have := (sinh_two_mul_pos hK).ne'
  rw [isingHopping]
  field_simp
  ring

theorem two_le_isingHopping (hK : 0 < K) : 2 ≤ isingHopping K := by
  have h : 0 ≤ (sinh (2 * K) - 1) ^ 2 / sinh (2 * K) :=
    div_nonneg (sq_nonneg _) (sinh_two_mul_pos hK).le
  linarith [isingHopping_sub_two hK]

theorem two_lt_isingHopping (hK : 0 < K) (hc : K ≠ isingCriticalCoupling) :
    2 < isingHopping K := by
  have hs : sinh (2 * K) - 1 ≠ 0 := sub_ne_zero.mpr (mt sinh_two_mul_eq_one_iff.mp hc)
  have h : 0 < (sinh (2 * K) - 1) ^ 2 / sinh (2 * K) :=
    div_pos (by positivity) (sinh_two_mul_pos hK)
  linarith [isingHopping_sub_two hK]

theorem isingHopping_criticalCoupling : isingHopping isingCriticalCoupling = 2 := by
  rw [isingHopping, sinh_two_mul_isingCriticalCoupling, inv_one, one_add_one_eq_two]

theorem isingHoppingSlope_criticalCoupling : isingHoppingSlope isingCriticalCoupling = 0 := by
  rw [isingHoppingSlope, sinh_two_mul_isingCriticalCoupling, inv_one, one_pow, sub_self,
    mul_zero]

theorem isingHoppingCurvature_criticalCoupling :
    isingHoppingCurvature isingCriticalCoupling = 16 := by
  have hc : cosh (2 * isingCriticalCoupling) ^ 2 = 2 := by
    rw [cosh_sq, sinh_two_mul_isingCriticalCoupling, one_pow, one_add_one_eq_two]
  rw [isingHoppingCurvature, sinh_two_mul_isingCriticalCoupling, hc]
  norm_num

/-- For equal couplings, `cosh ε(q) = h(K) - cos q`. -/
theorem dispersionArg_self (hK : 0 < K) (q : ℝ) : dispersionArg K K q = isingHopping K - cos q := by
  have hs := (sinh_two_mul_pos hK).ne'
  rw [dispersionArg, cosh_two_dualCoupling hK, sinh_two_dualCoupling hK, isingHopping]
  field_simp
  rw [cosh_sq]

theorem onsagerEnergy_self (hK : 0 < K) (q : ℝ) :
    onsagerEnergy K K q = arcosh (isingHopping K - cos q) := by
  rw [onsagerEnergy, dispersionArg_self hK]

theorem hasDerivAt_isingHopping (hK : 0 < K) :
    HasDerivAt isingHopping (isingHoppingSlope K) K := by
  have hs := (sinh_two_mul_pos hK).ne'
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 K := by
    simpa using (hasDerivAt_id K).const_mul 2
  refine (h2.sinh.add (h2.sinh.inv hs)).congr_deriv ?_
  rw [isingHoppingSlope]
  field_simp
  ring

theorem hasDerivAt_isingHoppingSlope (hK : 0 < K) :
    HasDerivAt isingHoppingSlope (isingHoppingCurvature K) K := by
  have hs := (sinh_two_mul_pos hK).ne'
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 K := by
    simpa using (hasDerivAt_id K).const_mul 2
  refine ((h2.cosh.const_mul 2).mul (((h2.sinh.inv hs).pow 2).const_sub 1)).congr_deriv ?_
  rw [isingHoppingCurvature]
  simp only [Pi.inv_apply, Pi.pow_apply]
  field_simp
  rw [cosh_sq]
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  field_simp
  ring

theorem continuousAt_isingHopping (hK : 0 < K) : ContinuousAt isingHopping K :=
  (hasDerivAt_isingHopping hK).continuousAt

theorem continuousAt_isingHoppingSlope (hK : 0 < K) : ContinuousAt isingHoppingSlope K :=
  (hasDerivAt_isingHoppingSlope hK).continuousAt

/-- Away from `q = 0`, and at every coupling, `cosh ε(q) > 1`. -/
theorem one_lt_isingHopping_sub_cos (hK : 0 < K) (hq : cos q ≠ 1) :
    1 < isingHopping K - cos q := by
  linarith [two_le_isingHopping hK, (cos_le_one q).lt_of_ne hq]

/-- Away from the critical coupling `cosh ε(q) > 1` for every `q`. -/
theorem one_lt_isingHopping_sub_cos' (hK : 0 < K) (hc : K ≠ isingCriticalCoupling)
    (q : ℝ) : 1 < isingHopping K - cos q := by
  linarith [two_lt_isingHopping hK hc, cos_le_one q]

/-- `a² - 1 > 0` for `a > 1`. -/
theorem sq_sub_one_pos {a : ℝ} (ha : 1 < a) : 0 < a ^ 2 - 1 :=
  sub_pos.mpr (one_lt_pow₀ ha two_ne_zero)

/-- `cos q ≠ 1` for `q ∈ (0, π]`. -/
theorem cos_ne_one_of_mem (hq : q ∈ Ioc 0 π) : cos q ≠ 1 := by
  rw [Ne, cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos, hq.1])
    (by linarith [pi_pos, hq.2])]
  exact hq.1.ne'

theorem hasDerivAt_arcosh_isingHopping (hK : 0 < K) (ha : 1 < isingHopping K - cos q) :
    HasDerivAt (fun x => arcosh (isingHopping x - cos q)) (isingEnergySlope K q) K := by
  refine ((hasDerivAt_arcosh ha).comp K
    ((hasDerivAt_isingHopping hK).sub_const (cos q))).congr_deriv ?_
  rw [isingEnergySlope, inv_mul_eq_div]

theorem hasDerivAt_isingEnergySlope (hK : 0 < K) (ha : 1 < isingHopping K - cos q) :
    HasDerivAt (fun x => isingEnergySlope x q) (isingEnergyCurvature K q) K := by
  have hpos := sq_sub_one_pos ha
  have hr : √((isingHopping K - cos q) ^ 2 - 1) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have h := (((hasDerivAt_isingHopping hK).sub_const (cos q)).pow 2).sub_const 1
  refine ((hasDerivAt_isingHoppingSlope hK).div (h.sqrt hpos.ne') hr).congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [isingEnergyCurvature]
  push_cast
  rw [pow_one]
  field_simp

/-- The derivative of the energies stays bounded at the critical point:
`ε'(q)² ≤ 2 cosh² 2K (sinh 2K + 1)² / sinh³ 2K`. -/
theorem abs_isingEnergySlope_le (hK : 0 < K) (hq : cos q ≠ 1) :
    |isingEnergySlope K q|
      ≤ √(2 * cosh (2 * K) ^ 2 * (sinh (2 * K) + 1) ^ 2 / sinh (2 * K) ^ 3) := by
  set s := sinh (2 * K) with hs
  set c := cosh (2 * K) with hc
  have hspos : 0 < s := sinh_two_mul_pos hK
  set a := isingHopping K - cos q with haa
  have ha : 1 < a := one_lt_isingHopping_sub_cos hK hq
  have hpos := sq_sub_one_pos ha
  refine abs_le_sqrt ?_
  rw [isingEnergySlope, ← haa, div_pow, sq_sqrt hpos.le, div_le_iff₀ hpos]
  have hslope : isingHoppingSlope K = 2 * c * ((s - 1) * (s + 1)) / s ^ 2 := by
    rw [isingHoppingSlope, ← hs, ← hc]
    field_simp
    ring
  have hlow : 2 * ((s - 1) ^ 2 / s) ≤ a ^ 2 - 1 := by
    rw [hs, ← isingHopping_sub_two hK]
    have h2 := two_le_isingHopping hK
    have h3 : isingHopping K - 1 ≤ a := by
      rw [haa]
      linarith [cos_le_one q]
    nlinarith
  have hid : (2 * c * ((s - 1) * (s + 1)) / s ^ 2) ^ 2
      = 2 * c ^ 2 * (s + 1) ^ 2 / s ^ 3 * (2 * ((s - 1) ^ 2 / s)) := by
    field_simp
  rw [hslope, hid]
  exact mul_le_mul_of_nonneg_left hlow (by positivity)

/-- The energies `ε(q)` for equal couplings are continuous in `q`. -/
theorem continuous_arcosh_isingHopping (hK : 0 < K) :
    Continuous fun q => arcosh (isingHopping K - cos q) := by
  refine continuousOn_arcosh.comp_continuous (by fun_prop) fun q => ?_
  exact mem_Ici.mpr (by linarith [two_le_isingHopping hK, cos_le_one q])

end PhysicsMath.StatisticalMechanics.IsingModel
