module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Thermodynamics.StateFunctions.JouleThomson

/-!
# The ideal gas

Everything here follows from the equation of state `p V = n R T` and the fundamental relation: the
internal energy and the heat capacities depend on the temperature only, `C_p - C_V = n R`, and the
Joule–Thomson coefficient vanishes. Nothing else about the gas is assumed; `n R` is a constant.

## Physical assumptions
- The fundamental relation (`IsFundamentalRelation`).
- The equation of state `p V = n R T`, which describes the system and is an input.

## Main results
- `derivAtConst_energy_volume`: `(∂U/∂V)_T = 0`
- `heatCapacity_sub_idealGas`: `C_p - C_V = n R`
- `exists_energy_eq_of_idealGas`: `U = u(T)`, `C_V = c(T)` and `C_p = c(T) + n R`
- `jouleThomson_idealGas`: `(∂T/∂p)_H = 0`

## References
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., §3.4
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Thermodynamics.StateFunctions.IsFundamentalRelation

open Mathematics

variable {Ω : Set (ℝ × ℝ)} {T p V S U : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {n R : ℝ}

/-- The equation of state of an ideal gas, differentiated: `V dp + p dV = n R dT`, wedged with
`df`. -/
theorem jacobian_idealGas (h : IsFundamentalRelation Ω T p V S U)
    (hgas : ∀ y ∈ Ω, p y * V y = n * R * T y) (hx : x ∈ Ω) (f : ℝ × ℝ → ℝ) :
    V x * jacobian p f x + p x * jacobian V f x = n * R * jacobian T f x := by
  have h1 : HasFDerivAt (fun y => p y * V y)
      (p x • fderiv ℝ V x + V x • fderiv ℝ p x) x :=
    (h.differentiableAt_pressure hx).hasFDerivAt.mul (h.differentiableAt_volume hx).hasFDerivAt
  have h2 : HasFDerivAt (fun y => p y * V y) ((n * R) • fderiv ℝ T x) x :=
    ((h.differentiableAt_temperature hx).hasFDerivAt.const_mul (n * R)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hx) hgas)
  have key : ∀ v, p x * fderiv ℝ V x v + V x * fderiv ℝ p x v = n * R * fderiv ℝ T x v :=
    fun v => by simpa using DFunLike.congr_fun (h1.unique h2) v
  simp only [jacobian, fstDeriv, sndDeriv]
  linear_combination fderiv ℝ f x (0, 1) * key (1, 0) - fderiv ℝ f x (1, 0) * key (0, 1)

/-- The internal energy of an ideal gas does not change at constant temperature:
`∂(U, T) = 0`. -/
theorem jacobian_energy_temperature (h : IsFundamentalRelation Ω T p V S U)
    (hgas : ∀ y ∈ Ω, p y * V y = n * R * T y) (hx : x ∈ Ω) :
    jacobian U T x = 0 := by
  have hUT : jacobian U T x = -(T x * jacobian p V x) - p x * jacobian V T x := by
    have h1 := h.fstDeriv_energy hx
    have h2 := h.sndDeriv_energy hx
    have h3 := h.jacobian_temperature_entropy hx
    simp only [jacobian] at h3 ⊢
    rw [h1, h2]
    linear_combination (-(T x)) * h3
  by_cases hnR : n * R = 0
  · -- the equation of state is `p V = 0`
    have h0 : ∀ y ∈ Ω, p y * V y = 0 := fun y hy => by rw [hgas y hy, hnR, zero_mul]
    have hpV : jacobian p V x = 0 := jacobian_eq_zero_of_mul_eq_zero h.isOpen
      h.contDiffOn_pressure h.contDiffOn_volume h0 hx
    have hVT : p x * jacobian V T x = 0 := by
      refine or_iff_not_imp_left.2 (fun hp => ?_) |> mul_eq_zero.2
      have hV0 : V =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(h.differentiableAt_pressure hx).continuousAt.eventually_ne hp,
          h.isOpen.mem_nhds hx] with y hy hyΩ
        exact (mul_eq_zero.1 (h0 y hyΩ)).resolve_left hy
      simp [jacobian, fstDeriv, sndDeriv, hV0.fderiv_eq]
    rw [hUT, hpV, hVT, mul_zero, neg_zero, sub_zero]
  · have h1 := h.jacobian_idealGas hgas hx V
    rw [jacobian_self, mul_zero, add_zero] at h1
    refine (mul_eq_zero.1 (?_ : n * R * jacobian U T x = 0)).resolve_left hnR
    rw [hUT, jacobian_swap T V]
    linear_combination (-(p x)) * h1 + jacobian p V x * hgas x hx

/-- **The internal energy of an ideal gas does not depend on the volume**: `(∂U/∂V)_T = 0`. -/
theorem derivAtConst_energy_volume (h : IsFundamentalRelation Ω T p V S U)
    (hgas : ∀ y ∈ Ω, p y * V y = n * R * T y) (hx : x ∈ Ω) :
    derivAtConst U V T x = 0 := by
  rw [derivAtConst, h.jacobian_energy_temperature hgas hx, zero_div]

/-- For an ideal gas, `C_p - C_V = n R`. -/
theorem heatCapacity_sub_idealGas (h : IsFundamentalRelation Ω T p V S U)
    (hgas : ∀ y ∈ Ω, p y * V y = n * R * T y) (hx : x ∈ Ω) (hTV : jacobian T V x ≠ 0)
    (hnR : n * R ≠ 0) (hT : T x ≠ 0) :
    heatCapacity T S p x - heatCapacity T S V x = n * R := by
  have hpV : p x * V x ≠ 0 := by rw [hgas x hx]; exact mul_ne_zero hnR hT
  have hp := left_ne_zero_of_mul hpV
  have hV := right_ne_zero_of_mul hpV
  -- `V (∂p/∂T)_V = n R`
  have h1 := h.jacobian_idealGas hgas hx V
  rw [jacobian_self, mul_zero, add_zero] at h1
  -- `V ∂(p, T) + p ∂(V, T) = 0` and `p ∂(V, p) = n R ∂(T, p)`
  have h2 := h.jacobian_idealGas hgas hx T
  rw [jacobian_self, mul_zero] at h2
  have h3 := h.jacobian_idealGas hgas hx p
  rw [jacobian_self, mul_zero, zero_add] at h3
  have hTp : jacobian T p x ≠ 0 := by
    intro h0
    rw [h0, mul_zero, jacobian_swap p V, mul_neg, neg_eq_zero] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left hp
    rw [h4, mul_zero] at h1
    exact mul_ne_zero hnR hTV h1.symm
  have e1 : derivAtConst p T V x = n * R / V x := by
    rw [derivAtConst, div_eq_div_iff hTV hV, mul_comm]
    exact h1
  have e2 : derivAtConst p V T x = -p x / V x := by
    have hVT : jacobian V T x ≠ 0 := by
      rw [jacobian_swap T V]; exact neg_ne_zero.2 hTV
    rw [derivAtConst, div_eq_div_iff hVT hV]
    linear_combination h2
  rw [h.heatCapacity_sub hx hTV hTp, e1, e2]
  have hgx := hgas x hx
  field_simp
  linear_combination (-(n * R)) * hgx

/-- The Joule–Thomson coefficient of an ideal gas is zero: its enthalpy `U + n R T` depends on the
temperature only. -/
theorem jouleThomson_idealGas (h : IsFundamentalRelation Ω T p V S U)
    (hgas : ∀ y ∈ Ω, p y * V y = n * R * T y) (hx : x ∈ Ω) :
    derivAtConst T p (enthalpy U p V) x = 0 := by
  have hH : HasFDerivAt (enthalpy U p V) (fderiv ℝ U x + (n * R) • fderiv ℝ T x) x := by
    refine ((h.differentiableAt_energy hx).hasFDerivAt.add
      ((h.differentiableAt_temperature hx).hasFDerivAt.const_mul (n * R))).congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    simp only [enthalpy, Pi.add_apply, hgas y hy]
  have h2 : jacobian T (enthalpy U p V) x = -jacobian U T x := by
    simp only [jacobian, fstDeriv, sndDeriv, hH.fderiv, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul]
    ring
  rw [derivAtConst, h2, h.jacobian_energy_temperature hgas hx, neg_zero, zero_div]

/-- On a rectangle `I × J` of coordinates `(T, V)`, the internal energy of an ideal gas is a
function `u` of the temperature alone, and so are its heat capacities: `C_V = c(T)` and
`C_p = c(T) + n R`. -/
theorem exists_energy_eq_of_idealGas {I J : Set ℝ} (hJ : IsOpen J)
    (hJc : IsPreconnected J) (h : IsFundamentalRelation (I ×ˢ J) T p V S U)
    (hT : Set.EqOn T Prod.fst (I ×ˢ J)) (hV : Set.EqOn V Prod.snd (I ×ˢ J))
    (hgas : ∀ y ∈ I ×ˢ J, p y * V y = n * R * T y)
    (hI0 : (0 : ℝ) ∉ I) (hnR : n * R ≠ 0) :
    ∃ u c : ℝ → ℝ, ∀ x ∈ I ×ˢ J, U x = u x.1 ∧ heatCapacity T S V x = c x.1 ∧
      heatCapacity T S p x = c x.1 + n * R := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, 0, fun x hx => absurd hx.2 (Set.notMem_empty _)⟩
  refine ⟨fun t => U (t, v₀), deriv fun t => U (t, v₀), ?_⟩
  -- `∂U/∂V = 0`
  have hslice : ∀ t ∈ I, ∀ v ∈ J, U (t, v) = U (t, v₀) := by
    intro t ht v hv
    have hd : ∀ w ∈ J, HasDerivAt (fun w => U (t, w)) 0 w := by
      intro w hw
      have hy : (t, w) ∈ I ×ˢ J := ⟨ht, hw⟩
      have h0 := h.jacobian_energy_temperature hgas hy
      simp only [jacobian, (partial_of_eqOn_fst h.isOpen hT hy), mul_zero, mul_one,
        zero_sub, neg_eq_zero] at h0
      have := (h.differentiableAt_energy hy).hasFDerivAt.comp_hasDerivAt w
        ((hasDerivAt_const w t).prodMk (hasDerivAt_id w))
      exact this.congr_deriv h0
    exact hJ.is_const_of_deriv_eq_zero hJc
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hv hv₀
  intro x hx
  have hU : U =ᶠ[𝓝 x] fun y => U (y.1, v₀) := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    exact hslice _ hy.1 _ hy.2
  have hCV : heatCapacity T S V x = deriv (fun t => U (t, v₀)) x.1 := by
    have hy : (x.1, v₀) ∈ I ×ˢ J := ⟨hx.1, hv₀⟩
    have hu : DifferentiableAt ℝ (fun t => U (t, v₀)) x.1 :=
      (h.differentiableAt_energy hy).comp x.1
        (differentiableAt_id.prodMk (differentiableAt_const v₀))
    have hcomp := (hu.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x)))
    rw [(h.heatCapacity_of_coords_TV hT hV hx).2, fstDeriv,
      (hcomp.congr_of_eventuallyEq hU).fderiv]
    simp
  refine ⟨hslice _ hx.1 _ hx.2, hCV, ?_⟩
  have hTV : jacobian T V x = 1 := by
    simp [jacobian, partial_of_eqOn_fst h.isOpen hT hx, partial_of_eqOn_snd h.isOpen hV hx]
  have hTx : T x ≠ 0 := by
    rw [hT hx]; exact fun h0 => hI0 (h0 ▸ hx.1)
  rw [← hCV, ← h.heatCapacity_sub_idealGas hgas hx (by simp [hTV]) hnR hTx]
  ring

end PhysicsMath.Thermodynamics.StateFunctions.IsFundamentalRelation
