module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# A thin ferroelectric layer between metal plates: the depolarizing field

A ferroelectric layer of the thickness `d` lies between two metal plates at the same voltage, with
insulating layers of the total thickness `d₁` and permittivity `ε₁` in the rest of the gap. The
field in the crystal is then opposite to its polarization, and `α` is replaced by
`α + d₁/(ε₁ d + d₁)`: for `-1 < α < 0` and `d₁ > 0` there is no polarization below a certain
thickness (for `α ≤ -1` there is one at every thickness).

## Physical assumptions
- Uniform fields normal to the plates (a layer wide compared with its thickness), one domain.
- `D = E + P` in the crystal and `D = ε₁ E₁` in the insulator; `D` continuous (no free charge at
  the interface); no voltage between the plates.
- Landau's equation of state `α P + b P³ = E` in the crystal, an input that describes it.

## Main definitions
- `IsShortedLayer α b ε₁ d d₁ P E E₁`, `effectiveStiffness α ε₁ d d₁`,
  `criticalThickness α ε₁ d₁`

## Main results
- `isShortedLayer_iff`: the depolarizing field
- `exists_polarized_iff`, `exists_polarized_iff_criticalThickness`

## Not covered
Domains, which lower the depolarizing energy, and the screening length of the metal.

## References
- V. L. Ginzburg, *Phase transitions in ferroelectrics: some historical remarks*,
  Phys. Usp. **44**, 1037 (2001), doi 10.1070/PU2001v044n10ABEH001021
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Ferroelectrics

variable {α b ε₁ d d₁ P E E₁ : ℝ}

/-- The uniform state of the layer: polarization `P` and field `E` in the crystal, field `E₁` in
the insulating layers. -/
structure IsShortedLayer (α b ε₁ d d₁ P E E₁ : ℝ) : Prop where
  /-- The normal component of `D` is continuous. -/
  continuity : E + P = ε₁ * E₁
  /-- The plates are at the same voltage. -/
  voltage : E * d + E₁ * d₁ = 0
  /-- The equation of state of the crystal. -/
  state : α * P + b * P ^ 3 = E

/-- `α + d₁/(ε₁ d + d₁)`. -/
noncomputable def effectiveStiffness (α ε₁ d d₁ : ℝ) : ℝ := α + d₁ / (ε₁ * d + d₁)

/-- **The depolarizing field** `E = -P d₁/(ε₁ d + d₁)`, and the equation for `P`. -/
theorem isShortedLayer_iff (hε : 0 < ε₁) (hd : 0 < d) (hd₁ : 0 ≤ d₁) :
    IsShortedLayer α b ε₁ d d₁ P E E₁ ↔
      E = -(d₁ / (ε₁ * d + d₁)) * P ∧ E₁ = d / (ε₁ * d + d₁) * P ∧
        effectiveStiffness α ε₁ d d₁ * P + b * P ^ 3 = 0 := by
  have hD : 0 < ε₁ * d + d₁ := add_pos_of_pos_of_nonneg (mul_pos hε hd) hd₁
  set D := ε₁ * d + d₁ with hDdef
  have hD0 := hD.ne'
  unfold effectiveStiffness
  rw [← hDdef]
  constructor
  · intro h
    have h1 : E * D = -d₁ * P := by
      rw [hDdef]
      linear_combination ε₁ * h.voltage + d₁ * h.continuity
    have h2 : E₁ * D = d * P := by
      rw [hDdef]
      linear_combination h.voltage - d * h.continuity
    have hE : E = -(d₁ / D) * P := by
      field_simp
      linear_combination h1
    refine ⟨hE, ?_, ?_⟩
    · field_simp
      linear_combination h2
    · linear_combination h.state + hE
  · rintro ⟨hE, hE₁, hs⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hE, hE₁]
      field_simp
      rw [hDdef]
      ring
    · rw [hE, hE₁]
      ring
    · rw [hE]
      linear_combination hs

/-- **A polarization without voltage** exists exactly if `α + d₁/(ε₁ d + d₁) < 0`. -/
theorem exists_polarized_iff (hb : 0 < b) (hε : 0 < ε₁) (hd : 0 < d) (hd₁ : 0 ≤ d₁) :
    (∃ P E E₁, IsShortedLayer α b ε₁ d d₁ P E E₁ ∧ P ≠ 0) ↔
      effectiveStiffness α ε₁ d d₁ < 0 := by
  constructor
  · rintro ⟨P, E, E₁, h, hP⟩
    have hs := ((isShortedLayer_iff hε hd hd₁).mp h).2.2
    have h1 : effectiveStiffness α ε₁ d d₁ + b * P ^ 2 = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_right hP
      linear_combination hs
    have h2 := mul_pos hb (sq_pos_of_ne_zero hP)
    linarith
  · intro h
    set k := effectiveStiffness α ε₁ d d₁ with hk
    have hq : 0 < -k / b := div_pos (neg_pos.mpr h) hb
    set P := √(-k / b) with hP
    have hP2 : P ^ 2 = -k / b := Real.sq_sqrt hq.le
    refine ⟨P, -(d₁ / (ε₁ * d + d₁)) * P, d / (ε₁ * d + d₁) * P,
      (isShortedLayer_iff hε hd hd₁).mpr ⟨rfl, rfl, ?_⟩, (Real.sqrt_pos.mpr hq).ne'⟩
    have e : b * P ^ 3 = -k * P := by
      rw [pow_succ, hP2]
      field_simp
    rw [← hk, e]
    ring

/-- The thickness `d_c = d₁ (1 + α)/(-α ε₁)`. -/
noncomputable def criticalThickness (α ε₁ d₁ : ℝ) : ℝ := d₁ * (1 + α) / (-α * ε₁)

/-- **The critical thickness**: for `α < 0` there is a polarization exactly for `d > d_c`. -/
theorem exists_polarized_iff_criticalThickness (hα : α < 0) (hb : 0 < b) (hε : 0 < ε₁)
    (hd : 0 < d) (hd₁ : 0 ≤ d₁) :
    (∃ P E E₁, IsShortedLayer α b ε₁ d d₁ P E E₁ ∧ P ≠ 0) ↔ criticalThickness α ε₁ d₁ < d := by
  have hD : 0 < ε₁ * d + d₁ := add_pos_of_pos_of_nonneg (mul_pos hε hd) hd₁
  have hα' : 0 < -α * ε₁ := mul_pos (neg_pos.mpr hα) hε
  rw [exists_polarized_iff hb hε hd hd₁, effectiveStiffness, criticalThickness,
    ← lt_neg_iff_add_neg', div_lt_iff₀ hD, div_lt_iff₀ hα']
  constructor <;> intro h <;> linarith

end PhysicsMath.CondensedMatter.Ferroelectrics
