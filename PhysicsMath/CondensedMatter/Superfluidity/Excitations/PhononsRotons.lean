module

public import PhysicsMath.CondensedMatter.Superfluidity.Landau

/-!
# Phonons and rotons

The excitations of helium have an energy `E(p)` that starts linearly (phonons) and has a minimum
`Δ` at a momentum `p₀` (rotons). This file draws two consequences.

* Feynman's bound `ħ²Q²/(2m S(Q))` for the energy of an excitation of momentum `ħQ` (proved in
  `Feynman.lean`) is linear for small `Q`, `ħcQ + o(Q)`, if the structure factor is
  `S(Q) = ħQ/(2mc) + o(Q)`, the value that the zero-point motion of sound of speed `c` gives.
* For the spectrum `Δ + (p - p₀)²/(2μ)` near the roton minimum, Landau's critical velocity is
  `(√(p₀² + 2μΔ) - p₀)/μ`, less than `Δ/p₀`.

## Physical assumptions (inputs and approximations)
- The behaviour of the structure factor at small momenta is an input.
- The roton spectrum is the quadratic form around the minimum, here used for all momenta (an
  input); the true spectrum has a phonon part, which has a larger critical velocity.
No new postulate.

## Main definitions
- `rotonEnergy Δ p₀ μ p`

## Main results
- `tendsto_feynmanBound_div`: phonons from the structure factor
- `criticalVelocity_roton`, `criticalVelocity_roton_lt`

## References
- R. P. Feynman, *Atomic Theory of the Two-Fluid Model of Liquid Helium*, Phys. Rev. **94**, 262
  (1954), doi 10.1103/PhysRev.94.262
- L. Landau, *Theory of the Superfluidity of Helium II*, Phys. Rev. **60**, 356 (1941),
  doi 10.1103/PhysRev.60.356
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.CondensedMatter.Superfluidity

/-- **Phonons from the structure factor**: if `S(q) = ħq/(2mc) + o(q)` then Feynman's bound is
`ħ²q²/(2m S(q)) = ħcq + o(q)`. -/
theorem tendsto_feynmanBound_div {ħ m c : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0)
    {S : ℝ → ℝ} (hS : Tendsto (fun q => S q / q) (𝓝[>] 0) (𝓝 (ħ / (2 * m * c)))) :
    Tendsto (fun q => ħ ^ 2 * q ^ 2 / (2 * m * S q) / q) (𝓝[>] 0) (𝓝 (ħ * c)) := by
  have h := (tendsto_const_nhds (x := ħ ^ 2 / (2 * m))).div hS
    (div_ne_zero hħ (mul_ne_zero (mul_ne_zero two_ne_zero hm) hc))
  have e : ħ ^ 2 / (2 * m) / (ħ / (2 * m * c)) = ħ * c := by field_simp
  rw [e] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun q (hq : 0 < q) => ?_)
  have := hq.ne'
  simp only [Pi.div_apply]
  field_simp

/-- The **roton spectrum** `Δ + (p - p₀)²/(2μ)` with the gap `Δ` at the momentum `p₀` and the
effective mass `μ`. -/
noncomputable def rotonEnergy (Δ p₀ μ p : ℝ) : ℝ := Δ + (p - p₀) ^ 2 / (2 * μ)

variable {Δ p₀ μ : ℝ}

/-- **The critical velocity of the roton spectrum** is `(√(p₀² + 2μΔ) - p₀)/μ`. -/
theorem criticalVelocity_roton (hμ : 0 < μ) (hp : 0 < p₀ ^ 2 + 2 * μ * Δ) :
    criticalVelocity (rotonEnergy Δ p₀ μ) = (√(p₀ ^ 2 + 2 * μ * Δ) - p₀) / μ := by
  set P := √(p₀ ^ 2 + 2 * μ * Δ) with hP
  have hP0 : 0 < P := Real.sqrt_pos.2 hp
  have hP2 : P ^ 2 = p₀ ^ 2 + 2 * μ * Δ := Real.sq_sqrt hp.le
  have hdiff : ∀ p : ℝ, p ≠ 0 →
      rotonEnergy Δ p₀ μ p / p = (P - p₀) / μ + (p - P) ^ 2 / (2 * μ * p) := by
    intro p hp0
    have : Δ = (P ^ 2 - p₀ ^ 2) / (2 * μ) := by
      rw [hP2]
      field_simp
      ring
    rw [rotonEnergy, this]
    field_simp
    ring
  refine IsLeast.csInf_eq ⟨⟨P, hP0, ?_⟩, ?_⟩
  · simp only [hdiff P hP0.ne', sub_self, zero_pow two_ne_zero, zero_div, add_zero]
  · rintro _ ⟨p, hp0 : 0 < p, rfl⟩
    simp only [hdiff p hp0.ne']
    exact le_add_of_nonneg_right
      (div_nonneg (sq_nonneg _) (mul_pos (mul_pos two_pos hμ) hp0).le)

/-- The critical velocity of the roton spectrum is less than `Δ/p₀`, the velocity at which a roton
of the minimum is created. -/
theorem criticalVelocity_roton_lt (hμ : 0 < μ) (hΔ : 0 < Δ) (hp₀ : 0 < p₀) :
    criticalVelocity (rotonEnergy Δ p₀ μ) < Δ / p₀ := by
  have hp : 0 < p₀ ^ 2 + 2 * μ * Δ := by positivity
  rw [criticalVelocity_roton hμ hp, div_lt_div_iff₀ hμ hp₀]
  have h : √(p₀ ^ 2 + 2 * μ * Δ) < p₀ + μ * Δ / p₀ := by
    rw [Real.sqrt_lt' (by positivity)]
    have h1 : (p₀ + μ * Δ / p₀) ^ 2 = p₀ ^ 2 + 2 * μ * Δ + (μ * Δ / p₀) ^ 2 := by
      field_simp
      ring
    rw [h1]
    exact lt_add_of_pos_right _ (pow_pos (by positivity) 2)
  have h2 := mul_lt_mul_of_pos_right (sub_lt_iff_lt_add'.2 h) hp₀
  rwa [div_mul_cancel₀ _ hp₀.ne', mul_comm μ] at h2

end PhysicsMath.CondensedMatter.Superfluidity
