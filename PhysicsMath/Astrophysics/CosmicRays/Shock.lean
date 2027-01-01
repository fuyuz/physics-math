module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The jump at a plane shock in an ideal gas

Gas streams with the speed `u₁` into a plane stationary shock and leaves it with `u₂`. The
conservation of mass, momentum and energy fixes the ratio of compression by the Mach number `M` of
the incoming gas: `u₁/u₂ = (γ+1) M²/((γ-1) M² + 2)`. It stays below `(γ+1)/(γ-1)`, which is `4`
for `γ = 5/3`.

## Physical assumptions
- The jump conditions of an ideal gas with the constant ratio of specific heats `γ > 1` (inputs,
  `IsGasShock`): the fluxes of mass, momentum and energy are the same on the two sides. The
  particles that are accelerated carry no energy or momentum worth counting.

## Main definitions
- `IsGasShock γ ρ₁ u₁ p₁ ρ₂ u₂ p₂`, `machSq γ ρ₁ u₁ p₁`

## Main results
- `IsGasShock.compression`: **`u₁/u₂ = (γ+1) M²/((γ-1) M² + 2)`** if the gas jumps
- `IsGasShock.compression_lt`: `u₁/u₂ < (γ+1)/(γ-1)`
- `IsGasShock.one_lt_compression_iff`: compression iff `M > 1`
- `isGasShock_of_one_lt_machSq`: for `M > 1` there is such a shock
- `IsGasShock.tendsto_compression`: the limit `(γ+1)/(γ-1)` for strong shocks

That only compressions occur in nature follows from the entropy, which is not treated here.

## References
- R. D. Blandford, J. P. Ostriker, *Particle acceleration by astrophysical shocks*, Astrophys. J.
  **221**, L29 (1978)
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Astrophysics.CosmicRays

/-- A **plane stationary shock** in an ideal gas with the ratio of specific heats `γ`: the densities
`ρ`, speeds `u` across the front and pressures `p` before (`1`) and behind (`2`) it. -/
structure IsGasShock (γ ρ₁ u₁ p₁ ρ₂ u₂ p₂ : ℝ) : Prop where
  density₁_pos : 0 < ρ₁
  speed₁_pos : 0 < u₁
  pressure₁_pos : 0 < p₁
  density₂_pos : 0 < ρ₂
  /-- The flux of mass. -/
  mass : ρ₁ * u₁ = ρ₂ * u₂
  /-- The flux of momentum. -/
  momentum : p₁ + ρ₁ * u₁ ^ 2 = p₂ + ρ₂ * u₂ ^ 2
  /-- The flux of energy per mass flux: kinetic energy and enthalpy. -/
  energy : u₁ ^ 2 / 2 + γ / (γ - 1) * (p₁ / ρ₁) = u₂ ^ 2 / 2 + γ / (γ - 1) * (p₂ / ρ₂)

/-- The square of the **Mach number** `M² = u₁²/(γ p₁/ρ₁)` of the incoming gas. -/
noncomputable def machSq (γ ρ₁ u₁ p₁ : ℝ) : ℝ := ρ₁ * u₁ ^ 2 / (γ * p₁)

variable {γ ρ₁ u₁ p₁ ρ₂ u₂ p₂ : ℝ}

theorem IsGasShock.speed₂_pos (h : IsGasShock γ ρ₁ u₁ p₁ ρ₂ u₂ p₂) : 0 < u₂ :=
  pos_of_mul_pos_right (h.mass ▸ mul_pos h.density₁_pos h.speed₁_pos) h.density₂_pos.le

theorem IsGasShock.machSq_pos (h : IsGasShock γ ρ₁ u₁ p₁ ρ₂ u₂ p₂) (hγ : 1 < γ) :
    0 < machSq γ ρ₁ u₁ p₁ :=
  div_pos (mul_pos h.density₁_pos (pow_pos h.speed₁_pos 2))
    (mul_pos (zero_lt_one.trans hγ) h.pressure₁_pos)

/-- **The compression of a shock**: `u₁/u₂ = (γ+1) M²/((γ-1) M² + 2)`, unless nothing jumps. -/
theorem IsGasShock.compression (h : IsGasShock γ ρ₁ u₁ p₁ ρ₂ u₂ p₂) (hγ : 1 < γ)
    (hne : u₂ ≠ u₁) :
    u₁ / u₂ = (γ + 1) * machSq γ ρ₁ u₁ p₁ / ((γ - 1) * machSq γ ρ₁ u₁ p₁ + 2) := by
  have hM := h.machSq_pos hγ
  have hu₂ := h.speed₂_pos
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.2 hγ).ne'
  have hρ₁ := h.density₁_pos.ne'
  have hρ₂ := h.density₂_pos.ne'
  have hp : p₂ = p₁ + ρ₁ * u₁ * (u₁ - u₂) := by
    linear_combination (-1 : ℝ) * h.momentum + u₂ * h.mass
  have hρ : ρ₂ = ρ₁ * u₁ / u₂ := by
    rw [h.mass]
    field_simp
  -- the energy flux is a quadratic equation for `u₂`, with the root `u₂ = u₁`
  have he := h.energy
  rw [hp, hρ] at he
  have hu₁ := h.speed₁_pos.ne'
  have hu₂' := hu₂.ne'
  field_simp at he
  have key : (u₁ - u₂) * ((γ + 1) * (ρ₁ * u₁ ^ 2) * u₂
      - ((γ - 1) * (ρ₁ * u₁ ^ 2) + 2 * γ * p₁) * u₁) = 0 := by
    linear_combination (-u₁) * he
  have hq := (mul_eq_zero.1 key).resolve_left (sub_ne_zero.2 hne.symm)
  have hd : 0 < (γ - 1) * machSq γ ρ₁ u₁ p₁ + 2 := by
    have : 0 < γ - 1 := sub_pos.2 hγ
    positivity
  rw [div_eq_div_iff hu₂' hd.ne']
  have hγ0 := (zero_lt_one.trans hγ).ne'
  have hp₁ := h.pressure₁_pos.ne'
  have hm : machSq γ ρ₁ u₁ p₁ * (γ * p₁) = ρ₁ * u₁ ^ 2 := by
    rw [machSq]
    field_simp
  refine mul_right_cancel₀ (mul_ne_zero hγ0 hp₁) ?_
  linear_combination (-1 : ℝ) * hq + (u₁ * (γ - 1) - (γ + 1) * u₂) * hm

/-- **No shock compresses more than `(γ+1)/(γ-1)`**, which is `4` for `γ = 5/3`. -/
theorem IsGasShock.compression_lt (h : IsGasShock γ ρ₁ u₁ p₁ ρ₂ u₂ p₂) (hγ : 1 < γ) :
    u₁ / u₂ < (γ + 1) / (γ - 1) := by
  have hγ1 : 0 < γ - 1 := sub_pos.2 hγ
  rcases eq_or_ne u₂ u₁ with rfl | hne
  · rw [div_self h.speed₁_pos.ne', one_lt_div hγ1]
    linarith
  have hM := h.machSq_pos hγ
  rw [h.compression hγ hne, div_lt_div_iff₀ (by positivity) hγ1]
  nlinarith

/-- A shock that jumps compresses the gas iff the incoming flow is supersonic. -/
theorem IsGasShock.one_lt_compression_iff (h : IsGasShock γ ρ₁ u₁ p₁ ρ₂ u₂ p₂) (hγ : 1 < γ)
    (hne : u₂ ≠ u₁) : 1 < u₁ / u₂ ↔ 1 < machSq γ ρ₁ u₁ p₁ := by
  have hM := h.machSq_pos hγ
  have hγ1 : 0 < γ - 1 := sub_pos.2 hγ
  rw [h.compression hγ hne, one_lt_div (by positivity)]
  constructor <;> intro <;> nlinarith

/-- **For every supersonic flow there is a shock** that compresses it. -/
theorem isGasShock_of_one_lt_machSq (hγ : 1 < γ) (hρ : 0 < ρ₁) (hu : 0 < u₁) (hp : 0 < p₁)
    (hM : 1 < machSq γ ρ₁ u₁ p₁) :
    ∃ ρ₂ u₂ p₂, IsGasShock γ ρ₁ u₁ p₁ ρ₂ u₂ p₂ ∧ u₂ < u₁ ∧ p₁ < p₂ := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.2 hγ
  have hm : γ * p₁ < ρ₁ * u₁ ^ 2 := by
    rwa [machSq, one_lt_div (mul_pos hγ0 hp)] at hM
  set u₂ := ((γ - 1) * (ρ₁ * u₁ ^ 2) + 2 * γ * p₁) / ((γ + 1) * (ρ₁ * u₁)) with hu₂
  have hu₂0 : 0 < u₂ := by positivity
  have hlt : u₂ < u₁ := by
    rw [hu₂, div_lt_iff₀ (by positivity)]
    nlinarith
  have hp₂ : p₁ < p₁ + ρ₁ * u₁ * (u₁ - u₂) :=
    lt_add_of_pos_right _ (mul_pos (mul_pos hρ hu) (sub_pos.2 hlt))
  refine ⟨ρ₁ * u₁ / u₂, u₂, p₁ + ρ₁ * u₁ * (u₁ - u₂),
    ⟨hρ, hu, hp, by positivity, by field_simp, by field_simp; ring, ?_⟩, hlt, hp₂⟩
  have e : (γ + 1) * (ρ₁ * u₁) * u₂ = (γ - 1) * (ρ₁ * u₁ ^ 2) + 2 * γ * p₁ := by
    rw [hu₂]
    field_simp
  clear_value u₂
  have := hγ1.ne'
  have := hρ.ne'
  have := hu.ne'
  have := hu₂0.ne'
  field_simp
  linear_combination (u₂ - u₁) * e

/-- **Strong shocks**: as the pressure of the incoming gas goes to zero (`M → ∞`), the compression
of the shocks with the given incoming flow tends to `(γ+1)/(γ-1)`. -/
theorem IsGasShock.tendsto_compression {ρ₂ u₂ p₂ : ℝ → ℝ} (hγ : 1 < γ)
    (h : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      IsGasShock γ ρ₁ u₁ p (ρ₂ p) (u₂ p) (p₂ p) ∧ u₂ p ≠ u₁) :
    Tendsto (fun p => u₁ / u₂ p) (𝓝[>] 0) (𝓝 ((γ + 1) / (γ - 1))) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.2 hγ
  obtain ⟨_, h0⟩ := h.exists
  have hρ := h0.1.density₁_pos
  have hu := h0.1.speed₁_pos
  have hA : 0 < ρ₁ * u₁ ^ 2 := by positivity
  have hd : (γ - 1) * (ρ₁ * u₁ ^ 2) + 2 * γ * 0 ≠ 0 := by
    rw [mul_zero, add_zero]
    exact (mul_pos hγ1 hA).ne'
  have hc : ContinuousAt (fun p => (γ + 1) * (ρ₁ * u₁ ^ 2)
      / ((γ - 1) * (ρ₁ * u₁ ^ 2) + 2 * γ * p)) 0 :=
    continuousAt_const.div (by fun_prop) hd
  have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [mul_zero, add_zero, mul_div_mul_right _ _ hA.ne'] at hl
  refine hl.congr' ?_
  filter_upwards [h] with p hp
  have := hp.1.pressure₁_pos.ne'
  rw [hp.1.compression hγ hp.2, machSq]
  field_simp

end PhysicsMath.Astrophysics.CosmicRays
