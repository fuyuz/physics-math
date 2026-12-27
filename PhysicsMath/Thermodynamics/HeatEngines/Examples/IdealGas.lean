module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Thermodynamics.HeatEngines.Carnot

/-!
# The Carnot cycle of an ideal gas

A gas with `p V = n R T` and constant heat capacity `Cv` runs through quasi-static paths
`(T t, V t)`, `t ∈ [0, 1]`. The work and heat along a path are `∫ p V' dt` and
`∫ (Cv T' + p V') dt`. These expressions describe this particular system and are not postulates.
Two isothermal and two adiabatic strokes form a Carnot cycle with efficiency `1 - Tc / Th`. If it
runs reversibly between two reservoirs, their absolute temperatures have the ratio `Tc / Th`: the
ideal-gas temperature is the absolute temperature up to a factor.

## Main results
- `Path.work_of_isothermal`, `Path.heat_of_isothermal`
- `Path.work_of_adiabatic`, `Path.heat_of_adiabatic`, `Path.adiabat`
- `CarnotCycle.efficiency_eq`: `W / Q = 1 - Tc / Th`
- `CarnotCycle.nonempty`: such cycles exist
- `CarnotCycle.temperature_ratio`: `T θc / T θh = Tc / Th`

## Not covered
- How the gas exchanges heat with the reservoirs. That the cycle is a reversible cycle of `P` is a
  hypothesis of `CarnotCycle.temperature_ratio`.

## References
- E. Fermi, *Thermodynamics*, §7–§9
-/

@[expose] public section

open MeasureTheory Set

namespace PhysicsMath.Thermodynamics.HeatEngines.IdealGas

/-- An amount of ideal gas: `nR` is the product `n R` in `p V = n R T`, and `Cv` the constant heat
capacity at constant volume. -/
structure Gas where
  nR : ℝ
  Cv : ℝ
  nR_pos : 0 < nR

/-- The pressure from the equation of state `p V = n R T`. -/
noncomputable def Gas.pressure (g : Gas) (T V : ℝ) : ℝ := g.nR * T / V

/-- A quasi-static path of the gas: temperature and volume as differentiable functions of a
parameter in `[0, 1]`, with continuous derivatives. -/
structure Path where
  T : ℝ → ℝ
  V : ℝ → ℝ
  T' : ℝ → ℝ
  V' : ℝ → ℝ
  hasDerivAt_T : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt T (T' t) t
  hasDerivAt_V : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt V (V' t) t
  continuousOn_T' : ContinuousOn T' (Icc 0 1)
  continuousOn_V' : ContinuousOn V' (Icc 0 1)
  T_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < T t
  V_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < V t

namespace Path

variable (g : Gas) (γ : Path)

/-- The work `∫ p V' dt` done by the gas along the path. -/
noncomputable def work : ℝ := ∫ t in (0 : ℝ)..1, g.pressure (γ.T t) (γ.V t) * γ.V' t

/-- The heat `∫ (Cv T' + p V') dt` absorbed by the gas along the path. -/
noncomputable def heat : ℝ :=
  ∫ t in (0 : ℝ)..1, (g.Cv * γ.T' t + g.pressure (γ.T t) (γ.V t) * γ.V' t)

/-- The temperature is constant along the path. -/
def IsIsothermal (T₀ : ℝ) : Prop := ∀ t ∈ Icc (0 : ℝ) 1, γ.T t = T₀

/-- No heat is exchanged at any point of the path. -/
def IsAdiabatic : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, g.Cv * γ.T' t + g.pressure (γ.T t) (γ.V t) * γ.V' t = 0

private theorem uIcc_zero_one : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one

variable {g γ} {T₀ : ℝ}

/-- The work along an isotherm. -/
theorem work_of_isothermal (h : γ.IsIsothermal T₀) :
    γ.work g = g.nR * T₀ * (Real.log (γ.V 1) - Real.log (γ.V 0)) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => g.nR * T₀ * Real.log (γ.V s))
      (g.pressure (γ.T t) (γ.V t) * γ.V' t) t := by
    intro t ht
    rw [uIcc_zero_one] at ht
    have hV := (γ.V_pos t ht).ne'
    refine (((γ.hasDerivAt_V t ht).log hV).const_mul (g.nR * T₀)).congr_deriv ?_
    rw [Gas.pressure, h t ht]
    ring
  have hcont : ContinuousOn (fun t => g.pressure (γ.T t) (γ.V t) * γ.V' t) (uIcc 0 1) := by
    rw [uIcc_zero_one]
    have hT : ContinuousOn γ.T (Icc 0 1) := HasDerivAt.continuousOn γ.hasDerivAt_T
    have hV : ContinuousOn γ.V (Icc 0 1) := HasDerivAt.continuousOn γ.hasDerivAt_V
    exact ((continuousOn_const.mul hT).div hV fun t ht => (γ.V_pos t ht).ne').mul
      γ.continuousOn_V'
  rw [work, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-- Along an isotherm the gas absorbs as much heat as it does work. -/
theorem heat_of_isothermal (h : γ.IsIsothermal T₀) : γ.heat g = γ.work g := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_zero_one] at ht
  have hT' : γ.T' t = 0 :=
    (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ (γ.hasDerivAt_T t ht).hasDerivWithinAt
      ((hasDerivWithinAt_const t (Icc (0 : ℝ) 1) T₀).congr h (h t ht))
  simp [hT']

/-- No heat is absorbed along an adiabat. -/
theorem heat_of_adiabatic (h : γ.IsAdiabatic g) : γ.heat g = 0 := by
  have : γ.heat g = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => h t (uIcc_zero_one ▸ ht)
  simpa using this

/-- The work along an adiabat is taken from the internal energy `Cv T`. -/
theorem work_of_adiabatic (h : γ.IsAdiabatic g) : γ.work g = -(g.Cv * (γ.T 1 - γ.T 0)) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => -(g.Cv * γ.T s))
      (g.pressure (γ.T t) (γ.V t) * γ.V' t) t := by
    intro t ht
    rw [uIcc_zero_one] at ht
    refine ((γ.hasDerivAt_T t ht).const_mul g.Cv).neg.congr_deriv ?_
    linear_combination -h t ht
  have hcont : ContinuousOn (fun t => g.pressure (γ.T t) (γ.V t) * γ.V' t) (uIcc 0 1) := by
    rw [uIcc_zero_one]
    have hT : ContinuousOn γ.T (Icc 0 1) := HasDerivAt.continuousOn γ.hasDerivAt_T
    have hV : ContinuousOn γ.V (Icc 0 1) := HasDerivAt.continuousOn γ.hasDerivAt_V
    exact ((continuousOn_const.mul hT).div hV fun t ht => (γ.V_pos t ht).ne').mul
      γ.continuousOn_V'
  rw [work, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-- The equation of an adiabat: `Cv log T + n R log V` is the same at both ends. -/
theorem adiabat (h : γ.IsAdiabatic g) :
    g.Cv * Real.log (γ.T 1) + g.nR * Real.log (γ.V 1)
      = g.Cv * Real.log (γ.T 0) + g.nR * Real.log (γ.V 0) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => g.Cv * Real.log (γ.T s) + g.nR * Real.log (γ.V s)) 0 t := by
    intro t ht
    rw [uIcc_zero_one] at ht
    have hT := (γ.T_pos t ht).ne'
    have hV := (γ.V_pos t ht).ne'
    refine ((((γ.hasDerivAt_T t ht).log hT).const_mul g.Cv).add
      (((γ.hasDerivAt_V t ht).log hV).const_mul g.nR)).congr_deriv ?_
    have h' := h t ht
    rw [Gas.pressure] at h'
    field_simp at h' ⊢
    linear_combination h'
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at this
  linarith

/-- The isotherm at temperature `T₀` from volume `V₀` to volume `V₁`. -/
def isotherm (T₀ V₀ V₁ : ℝ) (hT : 0 < T₀) (h₀ : 0 < V₀) (h₁ : 0 < V₁) : Path where
  T _ := T₀
  V t := (1 - t) * V₀ + t * V₁
  T' _ := 0
  V' _ := V₁ - V₀
  hasDerivAt_T t _ := hasDerivAt_const t T₀
  hasDerivAt_V t _ :=
    ((((hasDerivAt_id t).const_sub 1).mul_const V₀).add
      ((hasDerivAt_id t).mul_const V₁)).congr_deriv (by ring)
  continuousOn_T' := continuousOn_const
  continuousOn_V' := continuousOn_const
  T_pos _ _ := hT
  V_pos t ht := (convex_Ioi (0 : ℝ)) h₀ h₁ (sub_nonneg.2 ht.2) ht.1 (by ring)

/-- The adiabat that starts at `(T₀, V₀)` and ends at temperature `T₁`. -/
noncomputable def adiabaticPath (g : Gas) (T₀ T₁ V₀ : ℝ) (h₀ : 0 < T₀) (h₁ : 0 < T₁)
    (hV : 0 < V₀) : Path where
  T t := (1 - t) * T₀ + t * T₁
  V t := V₀ * Real.exp (g.Cv / g.nR * (Real.log T₀ - Real.log ((1 - t) * T₀ + t * T₁)))
  T' _ := T₁ - T₀
  V' t := V₀ * Real.exp (g.Cv / g.nR * (Real.log T₀ - Real.log ((1 - t) * T₀ + t * T₁)))
    * (g.Cv / g.nR * -((T₁ - T₀) / ((1 - t) * T₀ + t * T₁)))
  hasDerivAt_T t _ :=
    ((((hasDerivAt_id t).const_sub 1).mul_const T₀).add
      ((hasDerivAt_id t).mul_const T₁)).congr_deriv (by ring)
  hasDerivAt_V t ht := by
    have hpos : 0 < (1 - t) * T₀ + t * T₁ :=
      (convex_Ioi (0 : ℝ)) h₀ h₁ (sub_nonneg.2 ht.2) ht.1 (by ring)
    have hT : HasDerivAt (fun s => (1 - s) * T₀ + s * T₁) (T₁ - T₀) t :=
      ((((hasDerivAt_id t).const_sub 1).mul_const T₀).add
        ((hasDerivAt_id t).mul_const T₁)).congr_deriv (by ring)
    refine ((((hT.log hpos.ne').const_sub (Real.log T₀)).const_mul
      (g.Cv / g.nR)).exp.const_mul V₀).congr_deriv ?_
    ring
  continuousOn_T' := continuousOn_const
  continuousOn_V' := by
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * T₀ + t * T₁ ≠ 0 := fun t ht =>
      ((convex_Ioi (0 : ℝ)) h₀ h₁ (sub_nonneg.2 ht.2) ht.1 (by ring) :
        (1 - t) * T₀ + t * T₁ ∈ Ioi 0).ne'
    have hT : ContinuousOn (fun t : ℝ => (1 - t) * T₀ + t * T₁) (Icc 0 1) :=
      Continuous.continuousOn (by fun_prop)
    exact (continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_const.sub (hT.log hpos))).rexp).mul
      (continuousOn_const.mul (continuousOn_const.div hT hpos).neg)
  T_pos t ht := (convex_Ioi (0 : ℝ)) h₀ h₁ (sub_nonneg.2 ht.2) ht.1 (by ring)
  V_pos _ _ := mul_pos hV (Real.exp_pos _)

theorem isAdiabatic_adiabaticPath (g : Gas) {T₀ T₁ V₀ : ℝ} (h₀ : 0 < T₀) (h₁ : 0 < T₁)
    (hV : 0 < V₀) : (adiabaticPath g T₀ T₁ V₀ h₀ h₁ hV).IsAdiabatic g := by
  intro t ht
  have hT := ((adiabaticPath g T₀ T₁ V₀ h₀ h₁ hV).T_pos t ht).ne'
  have hV := ((adiabaticPath g T₀ T₁ V₀ h₀ h₁ hV).V_pos t ht).ne'
  have hR := g.nR_pos.ne'
  simp only [adiabaticPath, Gas.pressure] at hT hV ⊢
  generalize (1 - t) * T₀ + t * T₁ = s at hT hV ⊢
  generalize V₀ * Real.exp (g.Cv / g.nR * (Real.log T₀ - Real.log s)) = v at hV ⊢
  field_simp
  ring

end Path

/-- A **Carnot cycle** of the gas between the temperatures `Th` and `Tc`: an isotherm at `Th`, an
adiabat, an isotherm at `Tc` and an adiabat, each starting where the previous one ends. -/
structure CarnotCycle (g : Gas) (Th Tc : ℝ) where
  hot : Path
  expansion : Path
  cold : Path
  compression : Path
  hot_isothermal : hot.IsIsothermal Th
  expansion_adiabatic : expansion.IsAdiabatic g
  cold_isothermal : cold.IsIsothermal Tc
  compression_adiabatic : compression.IsAdiabatic g
  T_hot_expansion : expansion.T 0 = Th
  T_expansion_cold : expansion.T 1 = Tc
  T_cold_compression : compression.T 0 = Tc
  T_compression_hot : compression.T 1 = Th
  V_hot_expansion : hot.V 1 = expansion.V 0
  V_expansion_cold : expansion.V 1 = cold.V 0
  V_cold_compression : cold.V 1 = compression.V 0
  V_compression_hot : compression.V 1 = hot.V 0

namespace CarnotCycle

variable {g : Gas} {Th Tc : ℝ} (C : CarnotCycle g Th Tc)

/-- The logarithm of the expansion ratio `V₂ / V₁` of the hot isotherm. -/
noncomputable def logRatio : ℝ := Real.log (C.hot.V 1) - Real.log (C.hot.V 0)

/-- The work delivered in the four strokes. -/
noncomputable def work : ℝ :=
  C.hot.work g + C.expansion.work g + C.cold.work g + C.compression.work g

/-- The cold isotherm has the inverse of the volume ratio of the hot one. -/
theorem cold_logRatio : Real.log (C.cold.V 1) - Real.log (C.cold.V 0) = -C.logRatio := by
  have h1 := Path.adiabat C.expansion_adiabatic
  have h2 := Path.adiabat C.compression_adiabatic
  rw [C.T_hot_expansion, C.T_expansion_cold, ← C.V_hot_expansion, C.V_expansion_cold] at h1
  rw [C.T_cold_compression, C.T_compression_hot, ← C.V_cold_compression,
    C.V_compression_hot] at h2
  apply mul_left_cancel₀ g.nR_pos.ne'
  rw [logRatio]
  linear_combination -h2 - h1

/-- The heat absorbed from the hot side. -/
theorem heat_hot : C.hot.heat g = g.nR * Th * C.logRatio := by
  rw [Path.heat_of_isothermal C.hot_isothermal, Path.work_of_isothermal C.hot_isothermal,
    logRatio]

/-- The heat absorbed from the cold side, which is negative for an expanding hot stroke. -/
theorem heat_cold : C.cold.heat g = -(g.nR * Tc * C.logRatio) := by
  rw [Path.heat_of_isothermal C.cold_isothermal, Path.work_of_isothermal C.cold_isothermal,
    C.cold_logRatio]
  ring

/-- The work of the whole cycle. -/
theorem work_eq : C.work = g.nR * (Th - Tc) * C.logRatio := by
  rw [work, Path.work_of_isothermal C.hot_isothermal,
    Path.work_of_isothermal C.cold_isothermal, C.cold_logRatio,
    Path.work_of_adiabatic C.expansion_adiabatic,
    Path.work_of_adiabatic C.compression_adiabatic, C.T_hot_expansion, C.T_expansion_cold,
    C.T_cold_compression, C.T_compression_hot, logRatio]
  ring

/-- The work of the cycle is the heat that it absorbs: the first law holds. -/
theorem work_eq_heat : C.work = C.hot.heat g + C.cold.heat g := by
  rw [work_eq, heat_hot, heat_cold]
  ring

private theorem pos_of_isothermal {γ : Path} {T : ℝ} (h : γ.IsIsothermal T) : 0 < T := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact h 0 h0 ▸ γ.T_pos 0 h0

/-- **The efficiency of the Carnot cycle of an ideal gas** is `1 - Tc / Th`. -/
theorem efficiency_eq (h : C.hot.V 0 ≠ C.hot.V 1) :
    efficiency C.work (C.hot.heat g) = 1 - Tc / Th := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hL : C.logRatio ≠ 0 := fun hL =>
    h (Real.log_injOn_pos (C.hot.V_pos 0 h0) (C.hot.V_pos 1 h1) (sub_eq_zero.1 hL).symm)
  have hR := g.nR_pos.ne'
  have hTh := (pos_of_isothermal C.hot_isothermal).ne'
  rw [efficiency, work_eq, heat_hot]
  field_simp

/-- **Carnot cycles exist** for all positive temperatures and volumes of the hot isotherm. -/
theorem nonempty (g : Gas) {Th Tc V₁ V₂ : ℝ} (hh : 0 < Th) (hc : 0 < Tc) (h₁ : 0 < V₁)
    (h₂ : 0 < V₂) : ∃ C : CarnotCycle g Th Tc, C.hot.V 0 = V₁ ∧ C.hot.V 1 = V₂ := by
  let r := Real.exp (g.Cv / g.nR * (Real.log Th - Real.log Tc))
  have hr : 0 < r := Real.exp_pos _
  refine ⟨{
    hot := Path.isotherm Th V₁ V₂ hh h₁ h₂
    expansion := Path.adiabaticPath g Th Tc V₂ hh hc h₂
    cold := Path.isotherm Tc (V₂ * r) (V₁ * r) hc (mul_pos h₂ hr) (mul_pos h₁ hr)
    compression := Path.adiabaticPath g Tc Th (V₁ * r) hc hh (mul_pos h₁ hr)
    hot_isothermal := fun _ _ => rfl
    expansion_adiabatic := Path.isAdiabatic_adiabaticPath g hh hc h₂
    cold_isothermal := fun _ _ => rfl
    compression_adiabatic := Path.isAdiabatic_adiabaticPath g hc hh (mul_pos h₁ hr)
    T_hot_expansion := by simp [Path.adiabaticPath]
    T_expansion_cold := by simp [Path.adiabaticPath]
    T_cold_compression := by simp [Path.adiabaticPath]
    T_compression_hot := by simp [Path.adiabaticPath]
    V_hot_expansion := by simp [Path.adiabaticPath, Path.isotherm]
    V_expansion_cold := by simp [Path.adiabaticPath, Path.isotherm, r]
    V_cold_compression := by simp [Path.adiabaticPath, Path.isotherm]
    V_compression_hot := ?_ }, ?_, ?_⟩
  · simp only [Path.adiabaticPath, Path.isotherm, r, sub_self, zero_mul, zero_add, one_mul,
      sub_zero, add_zero]
    rw [mul_assoc, ← Real.exp_add, ← mul_add, sub_add_sub_cancel, sub_self, mul_zero,
      Real.exp_zero, mul_one]
  · simp [Path.isotherm]
  · simp [Path.isotherm]

/-- **The ideal-gas temperature is the absolute temperature up to a factor**: if the Carnot cycle is
a reversible cycle between the reservoirs `θh` and `θc`, their absolute temperatures have the ratio
`Tc / Th`. -/
theorem temperature_ratio {Θ : Type*} {P : Set (Record Θ)} {T : Θ → ℝ} {θh θc : Θ}
    (hT : IsAbsoluteTemperature P T) (h1 : SatisfiesFirstLaw P)
    (h : C.hot.V 0 ≠ C.hot.V 1)
    (hrev : IsReversible P
      (Finsupp.single θh (C.hot.heat g) + Finsupp.single θc (C.cold.heat g), C.work)) :
    T θc / T θh = Tc / Th := by
  have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hQ : C.hot.heat g ≠ 0 := by
    rw [heat_hot]
    refine mul_ne_zero (mul_ne_zero g.nR_pos.ne' (pos_of_isothermal C.hot_isothermal).ne')
      fun hL => ?_
    exact h (Real.log_injOn_pos (C.hot.V_pos 0 h0') (C.hot.V_pos 1 h1') (sub_eq_zero.1 hL).symm)
  have e := (hT.efficiency_eq h1 hrev hQ).symm.trans (C.efficiency_eq h)
  linarith

end CarnotCycle

end PhysicsMath.Thermodynamics.HeatEngines.IdealGas
