module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The transformer

Two coils with the self-inductances `L₁`, `L₂` and the mutual inductance `M` obey
`U₁ = L₁ I₁' + M I₂'`, `U₂ = M I₁' + L₂ I₂'`. Without load (`I₂ = 0`) the voltages are in the
ratio `M/L₁ = k √(L₂/L₁)` with the coupling `k = M/√(L₁L₂)`; for perfect coupling of coils with
`n₁` and `n₂` windings this is `n₂/n₁`. The power `U₁ I₁ + U₂ I₂` fed into the coils is the rate
of change of the magnetic energy.

## Physical assumptions
- **Two coupled coils** as concentrated elements without resistance and core losses (inputs, an
  idealization). The inductances are those of `Magnetostatics/Inductance.lean`, where
  `M² < L₁L₂` for distinct currents; perfect coupling `M² = L₁L₂` is the limit of coils whose
  fields coincide.
- For coils of the same shape `L₁ = n₁² Λ`, `L₂ = n₂² Λ`, `M = k n₁ n₂ Λ`.

## Main definitions
- `IsTransformerMotion L₁ L₂ M U₁ U₂ I₁ I₂`, `coilEnergy`

## Main results
- `open_voltage_ratio`, `open_voltage_ratio_windings`
- `IsTransformerMotion.hasDerivAt_energy`, `coilEnergy_nonneg`

## References
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

namespace PhysicsMath.Electromagnetism.Circuits

variable {L₁ L₂ M k Λ n₁ n₂ : ℝ} {U₁ U₂ I₁ I₂ : ℝ → ℝ}

/-- The voltages and currents of two coupled coils. -/
structure IsTransformerMotion (L₁ L₂ M : ℝ) (U₁ U₂ I₁ I₂ : ℝ → ℝ) : Prop where
  /-- The primary current is differentiable. -/
  differentiable_primary : Differentiable ℝ I₁
  /-- The secondary current is differentiable. -/
  differentiable_secondary : Differentiable ℝ I₂
  /-- The induced voltage of the primary winding. -/
  primary : ∀ t, U₁ t = L₁ * deriv I₁ t + M * deriv I₂ t
  /-- The induced voltage of the secondary winding. -/
  secondary : ∀ t, U₂ t = M * deriv I₁ t + L₂ * deriv I₂ t

/-- A primary current that rises linearly, with the secondary open. -/
theorem isTransformerMotion_ramp (L₁ L₂ M : ℝ) :
    IsTransformerMotion L₁ L₂ M (fun _ => L₁) (fun _ => M) (fun t => t) 0 := by
  refine ⟨differentiable_id, differentiable_const 0, fun t => ?_, fun t => ?_⟩ <;> simp

/-- **Without load** the voltages are in the ratio `M/L₁`. -/
theorem open_voltage_ratio (h : IsTransformerMotion L₁ L₂ M U₁ U₂ I₁ 0) (hL : L₁ ≠ 0)
    (t : ℝ) : U₂ t = M / L₁ * U₁ t := by
  rw [h.primary, h.secondary]
  simp only [deriv_zero, Pi.zero_apply, mul_zero, add_zero]
  field_simp

/-- **The ratio of the windings**: for coils of the same shape with the coupling `k`, the open
secondary voltage is `k n₂/n₁` times the primary one; `n₂/n₁` for perfect coupling, `k = 1`. -/
theorem open_voltage_ratio_windings
    (h : IsTransformerMotion (n₁ ^ 2 * Λ) (n₂ ^ 2 * Λ) (k * n₁ * n₂ * Λ) U₁ U₂ I₁ 0)
    (hn : n₁ ≠ 0) (hΛ : Λ ≠ 0) (t : ℝ) : U₂ t = k * (n₂ / n₁) * U₁ t := by
  rw [open_voltage_ratio h (mul_ne_zero (pow_ne_zero _ hn) hΛ)]
  field_simp

/-- The magnetic energy `½(L₁I₁² + 2 M I₁ I₂ + L₂ I₂²)`. -/
noncomputable def coilEnergy (L₁ L₂ M i₁ i₂ : ℝ) : ℝ :=
  (L₁ * i₁ ^ 2 + 2 * M * i₁ * i₂ + L₂ * i₂ ^ 2) / 2

/-- **Conservation of energy**: the energy of the coils grows by the power `U₁I₁ + U₂I₂` that is
fed into them. -/
theorem IsTransformerMotion.hasDerivAt_energy (h : IsTransformerMotion L₁ L₂ M U₁ U₂ I₁ I₂)
    (t : ℝ) : HasDerivAt (fun s => coilEnergy L₁ L₂ M (I₁ s) (I₂ s))
      (U₁ t * I₁ t + U₂ t * I₂ t) t := by
  have h1 := (h.differentiable_primary t).hasDerivAt
  have h2 := (h.differentiable_secondary t).hasDerivAt
  have h3 := HasDerivAt.add (HasDerivAt.add ((h1.pow 2).const_mul L₁)
    ((h1.const_mul (2 * M)).mul h2)) ((h2.pow 2).const_mul L₂)
  refine (HasDerivAt.div_const h3 2).congr_deriv ?_
  rw [h.primary, h.secondary]
  push_cast
  ring

/-- The energy is not negative if `M² ≤ L₁ L₂`. -/
theorem coilEnergy_nonneg (h1 : 0 < L₁) (hM : M ^ 2 ≤ L₁ * L₂) (i₁ i₂ : ℝ) :
    0 ≤ coilEnergy L₁ L₂ M i₁ i₂ := by
  refine div_nonneg (nonneg_of_mul_nonneg_right (a := L₁) ?_ h1) zero_le_two
  have e : L₁ * (L₁ * i₁ ^ 2 + 2 * M * i₁ * i₂ + L₂ * i₂ ^ 2)
      = (L₁ * i₁ + M * i₂) ^ 2 + (L₁ * L₂ - M ^ 2) * i₂ ^ 2 := by ring
  rw [e]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hM) (sq_nonneg _))

end PhysicsMath.Electromagnetism.Circuits
