module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.QuadraticRoots

/-!
# A circuit with a negative differential resistance is unstable

A diode with the slope `dI_d/dV = -g` at its working point, in parallel with the capacitance `C`,
fed through the inductance `L` and the resistance `R` from a source. The deviations `v` of the
voltage and `i` of the current from the working point obey, to first order,

`C v' = i + g v`, `L i' = -R i - v`.

A solution proportional to `e^{λt}` with `Re λ > 0` exists exactly if `g > RC/L` or `Rg > 1`. Then
the working point is unstable; with `g > 0` such a circuit can drive oscillations.

## Physical assumptions
- Kirchhoff's laws with ideal elements `R`, `L`, `C`, and a diode whose current follows the voltage
  instantly: inputs.
- Only the linearized equations are treated. Which oscillation the circuit ends up in depends on
  the whole characteristic and is not treated.

## Main definitions
- `IsCircuitMode`

## Main results
- `IsCircuitMode.hasDerivAt`: a mode solves the equations
- `exists_growing_circuitMode_iff`: **the criterion of instability**

## References
- L. Esaki, *New Phenomenon in Narrow Germanium p-n Junctions*, Phys. Rev. **109**, 603 (1958),
  doi 10.1103/PhysRev.109.603
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TunnelJunctions

open Complex PhysicsMath.Mathematics

/-- Amplitudes `v`, `i` of a solution proportional to `e^{λt}` of the linearized circuit. -/
structure IsCircuitMode (g C L R : ℝ) (l v i : ℂ) : Prop where
  /-- The current into the capacitance. -/
  capacitor : (C : ℂ) * (l * v) = i + g * v
  /-- The voltage across the inductance. -/
  inductor : (L : ℂ) * (l * i) = -(R * i) - v

variable {g C L R : ℝ} {l v i : ℂ}

/-- A mode gives a solution of `C v' = i + g v`, `L i' = -R i - v`. -/
theorem IsCircuitMode.hasDerivAt (h : IsCircuitMode g C L R l v i) (t : ℝ) :
    ∃ dv di : ℂ, HasDerivAt (fun s : ℝ => v * exp (l * s)) dv t
      ∧ HasDerivAt (fun s : ℝ => i * exp (l * s)) di t
      ∧ (C : ℂ) * dv = i * exp (l * t) + g * (v * exp (l * t))
      ∧ (L : ℂ) * di = -(R * (i * exp (l * t))) - v * exp (l * t) := by
  have d : ∀ a : ℂ, HasDerivAt (fun s : ℝ => a * exp (l * s)) (a * (exp (l * t) * l)) t := by
    intro a
    have h1 : HasDerivAt (fun s : ℝ => l * (s : ℂ)) l t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul l
    exact h1.cexp.const_mul a
  refine ⟨_, _, d v, d i, ?_, ?_⟩
  · linear_combination exp (l * t) * h.capacitor
  · linear_combination exp (l * t) * h.inductor

/-- **The working point is unstable exactly if `g > RC/L` or `Rg > 1`.** -/
theorem exists_growing_circuitMode_iff (hC : 0 < C) (hL : 0 < L) :
    (∃ l v i : ℂ, IsCircuitMode g C L R l v i ∧ (v ≠ 0 ∨ i ≠ 0) ∧ 0 < l.re)
      ↔ R * C / L < g ∨ 1 < R * g := by
  have C0 : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 hC.ne'
  have L0 : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
  -- the characteristic equation
  have poly : ∀ z : ℂ, z ^ 2 - ((g / C - R / L : ℝ) : ℂ) * z
        + (((1 - R * g) / (L * C) : ℝ) : ℂ)
      = ((C * z - g) * (L * z + R) + 1) / (L * C) := fun z => by
    push_cast
    field_simp
    ring
  have trace : 0 < g / C - R / L ↔ R * C / L < g := by
    rw [sub_pos, lt_div_iff₀ hC, div_mul_eq_mul_div]
  have det : (1 - R * g) / (L * C) < 0 ↔ 1 < R * g := by
    rw [div_lt_iff₀ (mul_pos hL hC), zero_mul, sub_neg]
  rw [← trace, ← det, ← exists_root_re_pos_iff]
  constructor
  · rintro ⟨l, v, i, h, ne, re⟩
    refine ⟨l, ?_, re⟩
    have i_eq : i = (C * l - g) * v := by linear_combination -h.capacitor
    have v0 : v ≠ 0 := fun h0 => by
      rcases ne with ne | ne
      · exact ne h0
      · exact ne (by rw [i_eq, h0, mul_zero])
    have zero : ((C * l - g) * (L * l + R) + 1) * v = 0 := by
      linear_combination h.inductor + (L * l + R) * h.capacitor
    rw [poly, (mul_eq_zero.1 zero).resolve_right v0, zero_div]
  · rintro ⟨l, root, re⟩
    rw [poly, div_eq_zero_iff] at root
    have zero := root.resolve_right (mul_ne_zero L0 C0)
    refine ⟨l, 1, C * l - g, ⟨by ring, ?_⟩, Or.inl one_ne_zero, re⟩
    linear_combination zero

end PhysicsMath.CondensedMatter.TunnelJunctions
