module

public import PhysicsMath.FluidDynamics.Interfaces.Disturbance
public import PhysicsMath.Mathematics.UpperHalfPlaneRoots

/-!
# The instabilities of Rayleigh–Taylor and of Kelvin–Helmholtz

A mode on the interface of two streaming fluids grows if the dispersion relation has a root with
`Im ω > 0`.

* **Rayleigh–Taylor**, fluids at rest with the heavier one on top: the modes with
  `k² < g (ρ₂ − ρ₁)/γ` grow. Without surface tension all modes grow, at the rate
  `√(gk (ρ₂ − ρ₁)/(ρ₂ + ρ₁))`.
* **Kelvin–Helmholtz**, two streams: a mode grows iff
  `ρ₁ρ₂ (V₁ − V₂)² k/(ρ₁ + ρ₂) > g (ρ₁ − ρ₂) + γ k²`. With the light fluid on top no mode grows
  iff `(V₁ − V₂)² ≤ 2 (ρ₁ + ρ₂) √(gγ(ρ₁ − ρ₂))/(ρ₁ρ₂)`.

For wind over water (`γ = 0.0728 N/m`, `ρ₁ = 998 kg/m³`, `ρ₂ = 1.2 kg/m³`, `g = 9.81 m/s²`) the
threshold lies between `6` and `7 m/s`. Real wind raises waves at lower speeds by another
mechanism, not covered here.

## Physical assumptions
Those of `IsInterfaceDisturbance`.

## Main definitions
- `ModeGrows`

## Main results
- `modeGrows_iff_exists_disturbance`
- `modeGrows_rayleighTaylor`, `exists_growth_rate_rayleighTaylor`
- `modeGrows_iff`, `forall_not_modeGrows_iff`
- `wind_over_water`

## References
- Lord Rayleigh, *Investigation of the Character of the Equilibrium of an Incompressible Heavy
  Fluid of Variable Density*, Proc. Lond. Math. Soc. **s1-14**, 170 (1882)
- G. I. Taylor, *The instability of liquid surfaces when accelerated in a direction perpendicular
  to their planes. I*, Proc. R. Soc. Lond. A **201**, 192 (1950)
- W. Thomson (Lord Kelvin), *Hydrokinetic solutions and observations*, Philos. Mag. **42**, 362
  (1871)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Interfaces

/-- The mode with the wave number `k` grows: the dispersion relation has a root `ω` with
`Im ω > 0`. -/
def ModeGrows (ρ₁ ρ₂ V₁ V₂ g γ k : ℝ) : Prop :=
  ∃ ω : ℂ, 0 < ω.im ∧ InterfaceDispersion ρ₁ ρ₂ V₁ V₂ g γ k ω

variable {ρ₁ ρ₂ V₁ V₂ g γ k : ℝ}

/-- A mode grows iff there is a disturbance of the form of a mode, with a nonzero height, that
grows in time. -/
theorem modeGrows_iff_exists_disturbance (hk : 0 < k) :
    ModeGrows ρ₁ ρ₂ V₁ V₂ g γ k ↔ ∃ ω A₁ A₂ η₀ : ℂ, 0 < ω.im ∧ η₀ ≠ 0
      ∧ IsInterfaceDisturbance ρ₁ ρ₂ V₁ V₂ g γ
        (interfaceWave k ω A₁ fun z => Complex.exp (k * z))
        (interfaceWave k ω A₂ fun z => Complex.exp ((-k : ℝ) * z))
        (interfaceWave k ω η₀ fun _ => 1) := by
  constructor
  · rintro ⟨ω, hω, h⟩
    exact ⟨ω, _, _, 1, hω, one_ne_zero,
      (isInterfaceDisturbance_mode_iff hk ω _ _ 1).2 ⟨rfl, rfl, Or.inr h⟩⟩
  · rintro ⟨ω, A₁, A₂, η₀, hω, hη, H⟩
    obtain ⟨-, -, h⟩ := (isInterfaceDisturbance_mode_iff hk ω A₁ A₂ η₀).1 H
    exact ⟨ω, hω, h.resolve_left hη⟩

/-- **The criterion of Kelvin and Helmholtz**: a mode grows iff
`ρ₁ρ₂ (V₁ − V₂)² k/(ρ₁ + ρ₂) > g (ρ₁ − ρ₂) + γ k²`. -/
theorem modeGrows_iff (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (hk : 0 < k) :
    ModeGrows ρ₁ ρ₂ V₁ V₂ g γ k
      ↔ g * (ρ₁ - ρ₂) + γ * k ^ 2 < ρ₁ * ρ₂ * (V₁ - V₂) ^ 2 * k / (ρ₁ + ρ₂) := by
  have s : 0 < ρ₁ + ρ₂ := add_pos h1 h2
  have e : ∀ ω : ℂ, InterfaceDispersion ρ₁ ρ₂ V₁ V₂ g γ k ω
      ↔ ((ρ₁ + ρ₂ : ℝ) : ℂ) * ω ^ 2 + ((-2 * k * (ρ₁ * V₁ + ρ₂ * V₂) : ℝ) : ℂ) * ω
        + ((k ^ 2 * (ρ₁ * V₁ ^ 2 + ρ₂ * V₂ ^ 2) - (g * k * (ρ₁ - ρ₂) + γ * k ^ 3) : ℝ) : ℂ)
          = 0 := by
    intro ω
    rw [InterfaceDispersion, ← sub_eq_zero]
    refine Eq.congr_left ?_
    push_cast
    ring
  unfold ModeGrows
  simp only [e]
  rw [exists_im_pos_root_iff s, lt_div_iff₀ s]
  have key : (-2 * k * (ρ₁ * V₁ + ρ₂ * V₂)) ^ 2
      - 4 * (ρ₁ + ρ₂) * (k ^ 2 * (ρ₁ * V₁ ^ 2 + ρ₂ * V₂ ^ 2)
        - (g * k * (ρ₁ - ρ₂) + γ * k ^ 3))
      = 4 * k * ((g * (ρ₁ - ρ₂) + γ * k ^ 2) * (ρ₁ + ρ₂)
        - ρ₁ * ρ₂ * (V₁ - V₂) ^ 2 * k) := by ring
  rw [← sub_neg, key, ← sub_neg (b := ρ₁ * ρ₂ * (V₁ - V₂) ^ 2 * k)]
  exact ⟨fun h => neg_of_mul_neg_right h (by positivity),
    fun h => mul_neg_of_pos_of_neg (by positivity) h⟩

/-- **Rayleigh–Taylor**: with the fluids at rest the mode with the wave number `k` grows iff
`γ k² < g (ρ₂ − ρ₁)`. So it is unstable to have the heavier fluid on top, for long waves. -/
theorem modeGrows_rayleighTaylor (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (hk : 0 < k) :
    ModeGrows ρ₁ ρ₂ 0 0 g γ k ↔ γ * k ^ 2 < g * (ρ₂ - ρ₁) := by
  rw [modeGrows_iff h1 h2 hk, sub_self, zero_pow two_ne_zero, mul_zero, zero_mul, zero_div]
  constructor <;> intro h <;> linear_combination h

/-- **The growth rate of Rayleigh–Taylor** without surface tension: every mode grows, at the rate
`√(gk (ρ₂ − ρ₁)/(ρ₂ + ρ₁))`. -/
theorem exists_growth_rate_rayleighTaylor (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (hρ : ρ₁ < ρ₂)
    (hg : 0 < g) (hk : 0 < k) :
    0 < √(g * k * (ρ₂ - ρ₁) / (ρ₂ + ρ₁))
      ∧ InterfaceDispersion ρ₁ ρ₂ 0 0 g 0 k (√(g * k * (ρ₂ - ρ₁) / (ρ₂ + ρ₁)) * I) := by
  have pos : 0 < g * k * (ρ₂ - ρ₁) / (ρ₂ + ρ₁) :=
    div_pos (mul_pos (mul_pos hg hk) (sub_pos.2 hρ)) (add_pos h2 h1)
  refine ⟨Real.sqrt_pos.2 pos, ?_⟩
  have s : ((√(g * k * (ρ₂ - ρ₁) / (ρ₂ + ρ₁)) : ℝ) : ℂ) ^ 2
      = ((g * k * (ρ₂ - ρ₁) / (ρ₂ + ρ₁) : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt pos.le
  have s' : (ρ₂ : ℂ) + ρ₁ ≠ 0 := by exact_mod_cast (add_pos h2 h1).ne'
  unfold InterfaceDispersion
  simp only [ofReal_zero, mul_zero, sub_zero, zero_mul, add_zero, mul_pow, I_sq, s]
  push_cast
  field_simp
  ring

/-- **No mode grows** between two streams with the light fluid on top iff
`(V₁ − V₂)² ≤ 2 (ρ₁ + ρ₂) √(gγ(ρ₁ − ρ₂))/(ρ₁ρ₂)`. -/
theorem forall_not_modeGrows_iff (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (hρ : ρ₂ ≤ ρ₁) (hg : 0 ≤ g)
    (hγ : 0 < γ) :
    (∀ k, 0 < k → ¬ ModeGrows ρ₁ ρ₂ V₁ V₂ g γ k)
      ↔ (V₁ - V₂) ^ 2 ≤ 2 * (ρ₁ + ρ₂) * √(g * γ * (ρ₁ - ρ₂)) / (ρ₁ * ρ₂) := by
  set G := g * (ρ₁ - ρ₂) with hG
  have G0 : 0 ≤ G := mul_nonneg hg (sub_nonneg.2 hρ)
  set S := ρ₁ * ρ₂ * (V₁ - V₂) ^ 2 / (ρ₁ + ρ₂) with hS
  have S0 : 0 ≤ S := div_nonneg (mul_nonneg (mul_pos h1 h2).le (sq_nonneg _)) (add_pos h1 h2).le
  have crit : ∀ k, 0 < k → (¬ ModeGrows ρ₁ ρ₂ V₁ V₂ g γ k ↔ S * k ≤ G + γ * k ^ 2) := by
    intro k hk
    rw [modeGrows_iff h1 h2 hk, not_lt, hS, hG, div_mul_eq_mul_div]
  have rhs : (V₁ - V₂) ^ 2 ≤ 2 * (ρ₁ + ρ₂) * √(g * γ * (ρ₁ - ρ₂)) / (ρ₁ * ρ₂)
      ↔ S ≤ 2 * √(G * γ) := by
    have e : g * γ * (ρ₁ - ρ₂) = G * γ := by
      rw [hG]
      ring
    rw [e, hS, le_div_iff₀ (mul_pos h1 h2), div_le_iff₀ (add_pos h1 h2)]
    constructor <;> intro h <;> linear_combination h
  rw [rhs]
  have sG := Real.sq_sqrt G0
  have sγ := Real.sq_sqrt hγ.le
  have am : 2 * √(G * γ) = 2 * √G * √γ := by
    rw [Real.sqrt_mul G0, mul_assoc]
  constructor
  · intro h
    by_contra hS'
    rw [not_le] at hS'
    have Spos : 0 < S := lt_of_le_of_lt (by positivity) hS'
    rcases eq_or_lt_of_le G0 with hG0 | hGpos
    · have k0 : 0 < S / (2 * γ) := div_pos Spos (by positivity)
      have := (crit _ k0).1 (h _ k0)
      have e1 : S * (S / (2 * γ)) = 2 * (S ^ 2 / (4 * γ)) := by
        field_simp
        ring
      have e2 : γ * (S / (2 * γ)) ^ 2 = S ^ 2 / (4 * γ) := by
        field_simp
        ring
      rw [← hG0, zero_add, e1, e2] at this
      have : 0 < S ^ 2 / (4 * γ) := div_pos (pow_pos Spos 2) (by positivity)
      linarith
    · have k0 : 0 < √(G / γ) := Real.sqrt_pos.2 (div_pos hGpos hγ)
      have := (crit _ k0).1 (h _ k0)
      have e : γ * √(G / γ) ^ 2 = G := by
        rw [Real.sq_sqrt (div_nonneg G0 hγ.le), mul_div_cancel₀ _ hγ.ne']
      have e2 : 2 * √(G * γ) * √(G / γ) = G + G := by
        rw [mul_assoc, ← Real.sqrt_mul (mul_nonneg G0 hγ.le), mul_assoc,
          mul_div_cancel₀ _ hγ.ne', Real.sqrt_mul_self G0]
        ring
      rw [e, ← e2] at this
      exact absurd this (not_le.2 (mul_lt_mul_of_pos_right hS' k0))
  · intro h k hk
    rw [crit k hk]
    refine (mul_le_mul_of_nonneg_right (h.trans_eq am) hk.le).trans ?_
    nlinarith [sq_nonneg (√G - √γ * k)]

/-- **Wind over water**: for `ρ₁ = 998`, `ρ₂ = 1.2`, `g = 9.81`, `γ = 0.0728` (SI units) no mode
grows at a wind of `6 m/s`, and some mode grows at `7 m/s`. -/
theorem wind_over_water :
    (∀ k, 0 < k → ¬ ModeGrows 998 1.2 0 6 9.81 0.0728 k)
      ∧ ∃ k, 0 < k ∧ ModeGrows 998 1.2 0 7 9.81 0.0728 k := by
  have iff := fun V : ℝ => forall_not_modeGrows_iff (ρ₁ := 998) (ρ₂ := 1.2) (V₁ := 0) (V₂ := V)
    (g := 9.81) (γ := 0.0728) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  constructor
  · rw [iff, le_div_iff₀ (by norm_num), ← div_le_iff₀' (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  · by_contra h
    have h' : ∀ k : ℝ, 0 < k → ¬ ModeGrows 998 1.2 0 7 9.81 0.0728 k :=
      fun k hk hg => h ⟨k, hk, hg⟩
    rw [iff, le_div_iff₀ (by norm_num), ← div_le_iff₀' (by norm_num)] at h'
    refine absurd h' (not_le.2 ?_)
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num

end PhysicsMath.FluidDynamics.Interfaces
