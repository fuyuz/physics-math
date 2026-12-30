module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Kinematics

/-!
# Compton's shift of the wavelength

A photon of momentum `k` hits an electron at rest and leaves with the momentum `k'`; the electron
recoils with `k - k'`. Conservation of energy alone then gives

`1/ω' - 1/ω = (1 - cos θ)/m`, `ω = |k|`, `ω' = |k'|`.

## Physical assumptions
The conservation of energy and momentum, and the relation `E² = |p|² + m²` for the electron. They
are hypotheses; nothing about the interaction is used.

## Main definitions
- `comptonCos m x y`: the cosine of the angle of the scattered photon in the rest frame of the
  electron, in terms of `x = p·k` and `y = p·k'`

## Main results
- `compton_shift`: **Compton's shift**
- `comptonCos_eq_cos`: `comptonCos m (p·k) (p·k') = cos θ` in the rest frame

## References
- A. H. Compton, *A quantum theory of the scattering of X-rays by light elements*, Phys. Rev.
  **21**, 483 (1923)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open PhysicsMath.SpaceTime.Minkowski PhysicsMath.Mathematics
open scoped RealInnerProductSpace

/-- The cosine of the scattering angle of the photon in the rest frame of the initial electron,
`1 - m² (1/(p·k') - 1/(p·k))`, as a function of the invariants `x = p·k`, `y = p·k'`. -/
noncomputable def comptonCos (m x y : ℝ) : ℝ := 1 - m ^ 2 * (1 / y - 1 / x)

/-- **Compton's shift**: `1/ω' - 1/ω = (1 - cos θ)/m`, from the conservation of energy for the
momenta `k`, `0` before and `k'`, `k - k'` after the collision. -/
theorem compton_shift {m : ℝ} (hm : 0 < m) {k k' : Momentum} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (hE : ‖k‖ + m = ‖k'‖ + particleEnergy m (k - k')) :
    1 / ‖k'‖ - 1 / ‖k‖ = (1 - ⟪k, k'⟫ / (‖k‖ * ‖k'‖)) / m := by
  have h1 : particleEnergy m (k - k') ^ 2 = (‖k‖ + m - ‖k'‖) ^ 2 := by
    rw [hE, add_sub_cancel_left]
  rw [particleEnergy, shellEnergy_sq, norm_sub_sq_real] at h1
  have h2 : m * (‖k‖ - ‖k'‖) = ‖k‖ * ‖k'‖ - ⟪k, k'⟫ := by
    linear_combination -(1 / 2 : ℝ) * h1
  have ha := norm_ne_zero_iff.2 hk
  have hb := norm_ne_zero_iff.2 hk'
  have := hm.ne'
  field_simp
  linear_combination h2

/-- **The invariant expression of the angle**: in the rest frame of the initial electron
`comptonCos m (p·k) (p·k')` is the cosine of the angle between `k` and `k'`. -/
theorem comptonCos_eq_cos {m : ℝ} (hm : 0 < m) {k k' : Momentum} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (hE : ‖k‖ + m = ‖k'‖ + particleEnergy m (k - k')) :
    comptonCos m (minkowski (fourMomentum m 0) (fourMomentum 0 k))
        (minkowski (fourMomentum m 0) (fourMomentum 0 k'))
      = ⟪k, k'⟫ / (‖k‖ * ‖k'‖) := by
  have h0 : particleEnergy m 0 = m := by
    rw [particleEnergy, norm_zero, shellEnergy, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq hm.le]
  have h1 : ∀ q : Momentum, minkowski (fourMomentum m 0) (fourMomentum 0 q) = m * ‖q‖ := by
    intro q
    rw [minkowski_fourMomentum, inner_zero_left, sub_zero, h0, particleEnergy,
      shellEnergy_zero_left (norm_nonneg _)]
  have h2 := compton_shift hm hk hk' hE
  have ha := norm_ne_zero_iff.2 hk
  have hb := norm_ne_zero_iff.2 hk'
  have := hm.ne'
  have h3 : m ^ 2 * (1 / (m * ‖k'‖) - 1 / (m * ‖k‖)) = m * (1 / ‖k'‖ - 1 / ‖k‖) := by
    field_simp
  rw [comptonCos, h1, h1, h3, h2, mul_div_cancel₀ _ hm.ne', sub_sub_cancel]

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
