module

public import PhysicsMath.Thermodynamics.StateFunctions.HeatCapacity
public import PhysicsMath.Thermodynamics.StateFunctions.Potentials

/-!
# The Joule–Thomson coefficient

In a throttling process the enthalpy of the gas is the same before and after. The Joule–Thomson
coefficient `μ = (∂T/∂p)_H` says how the temperature changes with the pressure.

## Physical assumptions
- The fundamental relation (`IsFundamentalRelation`). That throttling conserves the enthalpy is not
  part of this file; it concerns an irreversible process.

## Main results
- `jouleThomson`: `(∂T/∂p)_H = (T (∂V/∂T)_p - V) / C_p`
- `jouleThomson_of_coords_Tp`: the same in coordinates `(T, p)`

## References
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., §6.3, §7.3
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.StateFunctions.IsFundamentalRelation

open Mathematics

variable {Ω : Set (ℝ × ℝ)} {T p V S U : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

/-- `∂(f, H) = T ∂(f, S) + V ∂(f, p)`. -/
theorem jacobian_enthalpy (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω)
    (f : ℝ × ℝ → ℝ) :
    jacobian f (enthalpy U p V) x = T x * jacobian f S x + V x * jacobian f p x := by
  simp only [jacobian, fstDeriv, sndDeriv, (h.hasFDerivAt_enthalpy hx).fderiv,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- **Joule–Thomson coefficient**: `(∂T/∂p)_H = (T (∂V/∂T)_p - V) / C_p`, where `(T, p)` are
independent. -/
theorem jouleThomson (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω)
    (hTp : jacobian T p x ≠ 0) :
    derivAtConst T p (enthalpy U p V) x
      = (T x * derivAtConst V T p x - V x) / heatCapacity T S p x := by
  simp only [heatCapacity, derivAtConst]
  rw [h.jacobian_enthalpy hx, h.jacobian_enthalpy hx, jacobian_self, mul_zero, add_zero,
    h.jacobian_temperature_entropy hx, jacobian_swap V p, jacobian_swap S p]
  have e : T x * (jacobian V p x / jacobian T p x) - V x
      = (T x * jacobian V p x - V x * jacobian T p x) / jacobian T p x := by
    field_simp
  rw [e, mul_div_assoc', div_div_div_cancel_right₀ hTp, ← neg_div_neg_eq]
  congr 1 <;> ring

/-- In coordinates `(T, p)`: `∂T/∂p|_H = (T ∂V/∂T - V) / C_p`. -/
theorem jouleThomson_of_coords_Tp (h : IsFundamentalRelation Ω T p V S U)
    (hT : Set.EqOn T Prod.fst Ω) (hp : Set.EqOn p Prod.snd Ω) (hx : x ∈ Ω) :
    derivAtConst T p (enthalpy U p V) x
      = (x.1 * fstDeriv V x - V x) / heatCapacity T S p x := by
  have hTp : jacobian T p x = 1 := by
    simp [jacobian, partial_of_eqOn_fst h.isOpen hT hx, partial_of_eqOn_snd h.isOpen hp hx]
  rw [h.jouleThomson hx (by simp [hTp]), derivAtConst_fst h.isOpen hT hp hx, hT hx]

end PhysicsMath.Thermodynamics.StateFunctions.IsFundamentalRelation
