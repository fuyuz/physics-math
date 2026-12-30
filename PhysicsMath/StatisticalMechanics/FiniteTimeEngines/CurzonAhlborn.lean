module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The efficiency of Curzon and Ahlborn

A reversible engine works between the temperatures `x` and `y`. It is coupled to a hot reservoir
`T_h` and a cold one `T_c` by heat conductors, both at all times: the heat `κ_h (T_h - x)` flows
into the engine per time and `κ_c (y - T_c)` out of it. Reversibility of the engine means that it
takes and gives the same entropy, `κ_h (T_h - x)/x = κ_c (y - T_c)/y`. The greatest power is

`κ_h κ_c (√T_h - √T_c)²/(κ_h + κ_c)`,

and the efficiency there is `1 - √(T_c/T_h)`, whatever the conductances.

## Physical assumptions
Newton's law of heat conduction for the two contacts and a reversible engine between them (inputs
that describe the model). The efficiency `1 - √(T_c/T_h)` is a property of this model, not a bound
for all engines.

Not covered: contacts that are used one after the other, other laws of heat transfer.

## Main definitions
- `IsEndoreversible κh κc Th Tc x y`, `endoreversiblePower`

## Main results
- `endoreversiblePower_le`, `exists_greatest_endoreversiblePower`
- `efficiency_at_greatest_power_curzonAhlborn`

## References
- F. L. Curzon, B. Ahlborn, *Efficiency of a Carnot engine at maximum power output*, Am. J. Phys.
  **43**, 22 (1975)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.FiniteTimeEngines

/-- A state of the **endoreversible engine**: the working temperatures `x` and `y` at which the
reversible engine takes and gives the same entropy per time. -/
structure IsEndoreversible (κh κc Th Tc x y : ℝ) : Prop where
  /-- The upper working temperature is positive. -/
  hot_pos : 0 < x
  /-- The lower working temperature is positive. -/
  cold_pos : 0 < y
  /-- The engine is reversible. -/
  reversible : κh * (Th - x) / x = κc * (y - Tc) / y

/-- The **power**: the heat that flows in per time minus the heat that flows out. -/
def endoreversiblePower (κh κc Th Tc x y : ℝ) : ℝ := κh * (Th - x) - κc * (y - Tc)

variable {κh κc Th Tc x y : ℝ}

/-- The heat current and the power as functions of the ratio `r = y/x` of the working
temperatures. -/
private theorem heat_eq (hh : 0 < κh) (hc : 0 < κc) (h : IsEndoreversible κh κc Th Tc x y) :
    κh * (Th - x) = κh * κc / (κh + κc) * (Th - Tc / (y / x)) ∧
      endoreversiblePower κh κc Th Tc x y = κh * (Th - x) * (1 - y / x) := by
  have hx := h.hot_pos.ne'
  have hy := h.cold_pos.ne'
  have rev := h.reversible
  rw [div_eq_div_iff hx hy] at rev
  have out : κc * (y - Tc) = κh * (Th - x) * (y / x) := by
    rw [mul_div_assoc', eq_div_iff hx, rev]
  constructor
  · have hs : κh + κc ≠ 0 := (add_pos hh hc).ne'
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hs]
    field_simp
    linear_combination rev
  · rw [endoreversiblePower, out]
    ring

private theorem deficit (hTh : 0 < Th) (hTc : 0 < Tc) {r : ℝ} (hr : r ≠ 0) :
    (√Th - √Tc) ^ 2 - (Th - Tc / r) * (1 - r) = (√Th * r - √Tc) ^ 2 / r := by
  have h1 := sq_sqrt hTh.le
  have h2 := sq_sqrt hTc.le
  set s := √Th
  set t := √Tc
  rw [← h1, ← h2]
  field_simp
  ring

/-- **The power is at most** `κ_h κ_c (√T_h - √T_c)²/(κ_h + κ_c)`, and it reaches this value
exactly if the working temperatures have the ratio `y/x = √(T_c/T_h)`. -/
theorem endoreversiblePower_le (hh : 0 < κh) (hc : 0 < κc) (hTh : 0 < Th) (hTc : 0 < Tc)
    (h : IsEndoreversible κh κc Th Tc x y) :
    endoreversiblePower κh κc Th Tc x y ≤ κh * κc / (κh + κc) * (√Th - √Tc) ^ 2 ∧
      (endoreversiblePower κh κc Th Tc x y = κh * κc / (κh + κc) * (√Th - √Tc) ^ 2
        ↔ y / x = √(Tc / Th)) := by
  have r0 : 0 < y / x := div_pos h.cold_pos h.hot_pos
  have κ0 : 0 < κh * κc / (κh + κc) := div_pos (mul_pos hh hc) (add_pos hh hc)
  have e : κh * κc / (κh + κc) * (√Th - √Tc) ^ 2 - endoreversiblePower κh κc Th Tc x y
      = κh * κc / (κh + κc) * ((√Th * (y / x) - √Tc) ^ 2 / (y / x)) := by
    obtain ⟨q, P⟩ := heat_eq hh hc h
    rw [P, q, mul_assoc, ← mul_sub, deficit hTh hTc r0.ne']
  refine ⟨sub_nonneg.1 (e ▸ mul_nonneg κ0.le (div_nonneg (sq_nonneg _) r0.le)), ?_⟩
  rw [eq_comm, ← sub_eq_zero, e, mul_eq_zero, or_iff_right κ0.ne', div_eq_zero_iff,
    or_iff_left r0.ne', pow_eq_zero_iff two_ne_zero, sub_eq_zero, sqrt_div hTc.le,
    eq_div_iff (sqrt_pos.2 hTh).ne', mul_comm]

/-- **The greatest power of the endoreversible engine** is attained. -/
theorem exists_greatest_endoreversiblePower (hh : 0 < κh) (hc : 0 < κc) (hTh : 0 < Th)
    (hTc : 0 < Tc) :
    ∃ x y, IsEndoreversible κh κc Th Tc x y ∧ endoreversiblePower κh κc Th Tc x y
      = κh * κc / (κh + κc) * (√Th - √Tc) ^ 2 := by
  set r := √(Tc / Th) with hr
  have r0 : 0 < r := sqrt_pos.2 (div_pos hTc hTh)
  set x := (κh * Th + κc * (Tc / r)) / (κh + κc) with hx
  have x0 : 0 < x := div_pos (add_pos (mul_pos hh hTh) (mul_pos hc (div_pos hTc r0)))
    (add_pos hh hc)
  have state : IsEndoreversible κh κc Th Tc x (r * x) := by
    refine ⟨x0, mul_pos r0 x0, ?_⟩
    have key : κh * (Th - x) * r = κc * (r * x - Tc) := by
      have hs := (add_pos hh hc).ne'
      have hr0 := r0.ne'
      rw [hx]
      field_simp
      ring
    rw [div_eq_div_iff x0.ne' (mul_pos r0 x0).ne']
    linear_combination x * key
  exact ⟨x, r * x, state,
    (endoreversiblePower_le hh hc hTh hTc state).2.2 (mul_div_cancel_right₀ _ x0.ne')⟩

/-- **The efficiency at the greatest power** is `1 - √(T_c/T_h)`, the efficiency of Curzon and
Ahlborn. -/
theorem efficiency_at_greatest_power_curzonAhlborn (hh : 0 < κh) (hc : 0 < κc) (hTh : 0 < Th)
    (hTc : 0 < Tc) (h : IsEndoreversible κh κc Th Tc x y)
    (hmax : endoreversiblePower κh κc Th Tc x y
      = κh * κc / (κh + κc) * (√Th - √Tc) ^ 2) :
    endoreversiblePower κh κc Th Tc x y / (κh * (Th - x)) = 1 - √(Tc / Th) := by
  have r := (endoreversiblePower_le hh hc hTh hTc h).2.1 hmax
  obtain ⟨q, P⟩ := heat_eq hh hc h
  rw [P, ← r]
  by_cases q0 : κh * (Th - x) = 0
  · -- no heat flows only for equal temperatures, where the ratio is one
    have κ0 : κh * κc / (κh + κc) ≠ 0 := (div_pos (mul_pos hh hc) (add_pos hh hc)).ne'
    have r0 : 0 < y / x := div_pos h.cold_pos h.hot_pos
    have e : Th = Tc / (y / x) := by
      rw [q0, eq_comm, mul_eq_zero, sub_eq_zero] at q
      exact q.resolve_left κ0
    have hsq : (y / x) ^ 2 = Tc / Th := by
      rw [r, sq_sqrt (div_pos hTc hTh).le]
    have r1 : y / x = 1 := by
      have e' : Tc / Th = y / x := by
        rw [div_eq_iff hTh.ne']
        rw [eq_div_iff r0.ne'] at e
        linear_combination -e
      rw [e', pow_two] at hsq
      exact mul_right_cancel₀ r0.ne' (hsq.trans (one_mul _).symm)
    rw [q0, zero_mul, zero_div, r1, sub_self]
  · rw [mul_div_cancel_left₀ _ q0]

end PhysicsMath.StatisticalMechanics.FiniteTimeEngines
