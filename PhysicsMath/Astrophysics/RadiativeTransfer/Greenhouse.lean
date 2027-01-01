module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The greenhouse effect of a stack of layers

A planet receives the fraction `(1 - A)` of the sunlight, `S = (1 - A) F/4` per area of its
surface on average, where `F` is the solar constant and `A` the albedo. Above the ground are `n`
layers that let the light of the sun pass and absorb all heat radiation. With `x_i = σT_i⁴`, the
layers numbered from the top and the ground as `n + 1`: every layer emits `x_i` up and down,
so `2 x_i = x_{i-1} + x_{i+1}` with `x_0 = 0` (nothing comes from space), and the ground receives
the sun and the radiation of the lowest layer, `x_{n+1} = S + x_n`.

The only solution is `x_i = i S`: the outermost layer has the temperature `T_e` with
`T_e⁴ = (1 - A)F/(4σ)`, and the ground `T_s⁴ = (n + 1) T_e⁴`. For the earth `T_e` is between
`254 K` and `255 K`, and already one layer raises the ground above `302 K`.

## Physical assumptions
- Layers that are transparent to sunlight and black to heat radiation, a balance of energy in each
  layer and the law of Stefan and Boltzmann are inputs that describe the system.

## Main definitions
- `IsLayerBalance n S x`

## Main results
- `isLayerBalance_iff`
- `greenhouse_temperatures`, `earth_effective_temperature`, `earth_surface_temperature`

## References
- G. Kopp, J. L. Lean, *A new, lower value of total solar irradiance: Evidence and climate
  significance*, Geophys. Res. Lett. 38, L01706 (2011): the solar constant
- G. L. Stephens et al., *The albedo of Earth*, Rev. Geophys. 53, 141 (2015): the albedo, about 0.3
- E. Tiesinga et al., *CODATA recommended values of the fundamental physical constants: 2018*,
  Rev. Mod. Phys. 93, 025010 (2021): the constant of Stefan and Boltzmann
-/

@[expose] public section

open Set
open scoped Real

namespace PhysicsMath.Astrophysics.RadiativeTransfer

/-- The balance of energy of `n` layers (`x 1`, the outermost, to `x n`) and the ground
(`x (n + 1)`), which absorbs the sunlight `S`; `x 0` is space, `x i = σT_i⁴`. -/
structure IsLayerBalance (n : ℕ) (S : ℝ) (x : ℕ → ℝ) : Prop where
  space : x 0 = 0
  layer : ∀ i, 1 ≤ i → i ≤ n → 2 * x i = x (i - 1) + x (i + 1)
  ground : x (n + 1) = S + x n

variable {n : ℕ} {S : ℝ} {x : ℕ → ℝ}

/-- **The balance has exactly one solution**: `x_i = i S`. -/
theorem isLayerBalance_iff : IsLayerBalance n S x ↔ ∀ i ≤ n + 1, x i = i * S := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key : ∀ i ≤ n + 1, x i = i * x 1 := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        match i, ih, hi with
        | 0, _, _ => simp [h.space]
        | 1, _, _ => simp
        | j + 2, ih, hi =>
          have h1 := h.layer (j + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel, ih j (by omega) (by omega),
            ih (j + 1) (by omega) (by omega)] at h1
          push_cast at h1 ⊢
          linear_combination -h1
    have h1 : x 1 = S := by
      have := h.ground
      rw [key (n + 1) le_rfl, key n (Nat.le_succ n)] at this
      push_cast at this
      linear_combination this
    intro i hi
    rw [key i hi, h1]
  · refine ⟨?_, fun i hi hin => ?_, ?_⟩
    · rw [h 0 (Nat.zero_le _), Nat.cast_zero, zero_mul]
    · rw [h i (by omega), h (i - 1) (by omega), h (i + 1) (by omega), Nat.cast_sub hi]
      push_cast
      ring
    · rw [h (n + 1) le_rfl, h n (Nat.le_succ n)]
      push_cast
      ring

/-- **The temperatures**: the outermost layer has `T_e⁴ = (1 - A)F/(4σ)` and the ground
`(n + 1) T_e⁴`. -/
theorem greenhouse_temperatures {σ F A : ℝ} (hσ : 0 < σ) (hn : 1 ≤ n) {T : ℕ → ℝ}
    (h : IsLayerBalance n ((1 - A) * F / 4) (fun i => σ * T i ^ 4)) :
    T 1 ^ 4 = (1 - A) * F / (4 * σ) ∧ T (n + 1) ^ 4 = (n + 1) * T 1 ^ 4 := by
  have h1 := isLayerBalance_iff.1 h 1 (by omega)
  have h2 := isLayerBalance_iff.1 h (n + 1) le_rfl
  push_cast at h1 h2
  rw [one_mul] at h1
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff (by positivity)]
    linear_combination 4 * h1
  · refine mul_left_cancel₀ hσ.ne' ?_
    linear_combination h2 - ((n : ℝ) + 1) * h1

/-- The effective temperature of the earth, `F = 1361 W/m²`, `A = 0.3`,
`σ = 5.670374419·10⁻⁸ W/(m² K⁴)`, lies between `254 K` and `255 K`. -/
theorem earth_effective_temperature {T : ℝ} (hT : 0 ≤ T)
    (h : T ^ 4 = (1 - 0.3) * 1361 / (4 * 5.670374419e-8)) : 254 < T ∧ T < 255 := by
  constructor
  · refine lt_of_pow_lt_pow_left₀ 4 hT ?_
    rw [h]
    norm_num
  · refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [h]
    norm_num

/-- With one layer the ground of the earth is warmer than `302 K`. -/
theorem earth_surface_temperature {T : ℕ → ℝ} (hT : 0 ≤ T 2)
    (h : IsLayerBalance 1 ((1 - 0.3) * 1361 / 4) (fun i => 5.670374419e-8 * T i ^ 4)) :
    302 < T 2 := by
  obtain ⟨h1, h2⟩ := greenhouse_temperatures (σ := 5.670374419e-8) (by norm_num) le_rfl h
  refine lt_of_pow_lt_pow_left₀ 4 hT ?_
  rw [show (2 : ℕ) = 1 + 1 from rfl, h2, h1]
  norm_num

end PhysicsMath.Astrophysics.RadiativeTransfer
