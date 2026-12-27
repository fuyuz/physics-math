module

public import PhysicsMath.Relativity.Cosmology.Friedmann

/-!
# Einstein's static universe

A universe with a constant scale factor `a₀`, constant energy density and constant pressure. It
exists exactly when `k = a₀² κ (ε + p)/2` and `Λ = κ (ε + 3 p)/2`. For dust with `κ, ε > 0` this
means `Λ = κ ε/2 = k/a₀² > 0`, so space has positive curvature. Its instability is not treated here.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`).

## Main results
- `satisfiesEinsteinEquation_static_iff`, `satisfiesEinsteinEquation_static_dust_iff`
- `pos_of_static_dust`

## References
- R. M. Wald, *General Relativity*, §5.2
-/

@[expose] public section

open Set PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

/-- The constant scale factor `a₀ > 0`. -/
def staticScaleFactor (a₀ : ℝ) (h : 0 < a₀) : ScaleFactor where
  times := univ
  isOpen_times := isOpen_univ
  toFun _ := a₀
  smooth := contDiffOn_const
  pos _ _ := h

variable {a₀ k Λ κ ε₀ p₀ : ℝ}

/-- **Einstein's static universe**: the values of `k` and `Λ` that it needs. -/
theorem satisfiesEinsteinEquation_static_iff (ha : 0 < a₀) :
    SatisfiesEinsteinEquation (flrwMetric (staticScaleFactor a₀ ha) k) Λ κ
        (comovingFluid (staticScaleFactor a₀ ha) k (fun _ => ε₀) fun _ => p₀)
      ↔ k = a₀ ^ 2 * κ * (ε₀ + p₀) / 2 ∧ Λ = κ * (ε₀ + 3 * p₀) / 2 := by
  have h1 : deriv (staticScaleFactor a₀ ha).toFun = fun _ => 0 := deriv_const' a₀
  have h2 : deriv (deriv (staticScaleFactor a₀ ha).toFun) = fun _ => 0 := by
    rw [h1]
    exact deriv_const' 0
  have h3 : ∀ t, (staticScaleFactor a₀ ha).toFun t = a₀ := fun _ => rfl
  have ha' := ha.ne'
  have hX : k / a₀ ^ 2 = κ * (ε₀ + p₀) / 2 ↔ k = a₀ ^ 2 * κ * (ε₀ + p₀) / 2 := by
    rw [div_eq_iff (pow_ne_zero 2 ha')]
    constructor <;> intro h <;> linear_combination h
  have key : ∀ t, FriedmannEquations (staticScaleFactor a₀ ha) k Λ κ (fun _ => ε₀) (fun _ => p₀) t
      ↔ k = a₀ ^ 2 * κ * (ε₀ + p₀) / 2 ∧ Λ = κ * (ε₀ + 3 * p₀) / 2 := fun t => by
    have e1 : 3 * ((0 : ℝ) ^ 2 + k) / a₀ ^ 2 = 3 * (k / a₀ ^ 2) := by ring
    have e2 : 2 * (0 : ℝ) / a₀ + ((0 : ℝ) ^ 2 + k) / a₀ ^ 2 = k / a₀ ^ 2 := by ring
    rw [← hX]
    constructor
    · intro h
      have f := h.first
      have s := h.second
      simp only [h1, deriv_const, h3, e1, e2] at f s
      constructor
      · linear_combination (1 / 2 : ℝ) * f - (1 / 2 : ℝ) * s
      · linear_combination (1 / 2 : ℝ) * f - (3 / 2 : ℝ) * s
    · rintro ⟨hk, hΛ⟩
      constructor
      · simp only [h1, h3, e1]
        linear_combination 3 * hk - hΛ
      · simp only [h1, deriv_const, h3, e2]
        linear_combination hk - hΛ
  rw [satisfiesEinsteinEquation_flrwMetric_iff]
  exact ⟨fun h => (key 0).1 (h 0 (mem_univ _)), fun h t _ => (key t).2 h⟩

/-- The static universe filled with dust: `Λ = κ ε/2` and `k = a₀² Λ`. -/
theorem satisfiesEinsteinEquation_static_dust_iff (ha : 0 < a₀) :
    SatisfiesEinsteinEquation (flrwMetric (staticScaleFactor a₀ ha) k) Λ κ
        (comovingFluid (staticScaleFactor a₀ ha) k (fun _ => ε₀) fun _ => 0)
      ↔ Λ = κ * ε₀ / 2 ∧ k = a₀ ^ 2 * Λ := by
  rw [satisfiesEinsteinEquation_static_iff ha]
  constructor
  · rintro ⟨hk, hΛ⟩
    exact ⟨by linear_combination hΛ, by linear_combination hk - a₀ ^ 2 * hΛ⟩
  · rintro ⟨hΛ, hk⟩
    exact ⟨by linear_combination hk + a₀ ^ 2 * hΛ, by linear_combination hΛ⟩

/-- A static universe with dust of positive density has `Λ > 0` and `k > 0`. -/
theorem pos_of_static_dust (ha : 0 < a₀) (hκ : 0 < κ) (hε : 0 < ε₀)
    (h : SatisfiesEinsteinEquation (flrwMetric (staticScaleFactor a₀ ha) k) Λ κ
      (comovingFluid (staticScaleFactor a₀ ha) k (fun _ => ε₀) fun _ => 0)) :
    0 < Λ ∧ 0 < k := by
  obtain ⟨hΛ, hk⟩ := (satisfiesEinsteinEquation_static_dust_iff ha).1 h
  have hpos : 0 < Λ := hΛ ▸ div_pos (mul_pos hκ hε) two_pos
  exact ⟨hpos, hk ▸ mul_pos (pow_pos ha 2) hpos⟩

end PhysicsMath.Relativity.Cosmology
