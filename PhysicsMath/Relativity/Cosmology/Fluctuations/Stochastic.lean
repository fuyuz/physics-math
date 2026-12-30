module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Mathematics.ScalarLinearODE

/-!
# The stochastic approximation in de Sitter spacetime

Waves that leave the horizon add to the mean square `σ = ⟨φ²⟩` of the long waves of a light field,
and the slow roll in the potential `½ m² φ²` reduces it:

`dσ/dt = H³/(4π²) - (2 m²/(3 H)) σ`.

For `m ≠ 0` every solution tends to `3 H⁴/(8 π² m²)`; for `m = 0` it grows as `H³ t/(4π²)`, the
growth that `tendsto_integral_spectrum_deSitter` (`DeSitterModes.lean`) finds in the massless
field.

## Inputs
The equation above, the **stochastic approximation** of Starobinsky. It is not derived here: it
treats the long waves as a classical random field and neglects their gradients. The results are
exact for this equation.

## Main results
- `tendsto_meanSquare_massive`
- `meanSquare_massless`

## References
- A. A. Starobinsky, *Dynamics of phase transition in the new inflationary universe scenario and
  generation of perturbations*, Phys. Lett. B 117, 175 (1982)
- A. Vilenkin, L. H. Ford, *Gravitational effects upon cosmological phase transitions*, Phys. Rev.
  D 26, 1231 (1982)
- A. D. Linde, *Scalar field fluctuations in the expanding universe and the new inflationary
  universe scenario*, Phys. Lett. B 116, 335 (1982)
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics
open scoped Topology Real

namespace PhysicsMath.Relativity.Cosmology

variable {σ : ℝ → ℝ} {H m t : ℝ}

/-- **The fluctuations of a massive field saturate** at `3 H⁴/(8 π² m²)`, whatever their initial
value. -/
theorem tendsto_meanSquare_massive (hH : 0 < H) (hm : m ≠ 0)
    (hσ : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt σ (H ^ 3 / (4 * π ^ 2) - 2 * m ^ 2 / (3 * H) * σ t) t) :
    Tendsto σ atTop (𝓝 (3 * H ^ 4 / (8 * π ^ 2 * m ^ 2))) := by
  have e : H ^ 3 / (4 * π ^ 2) / (2 * m ^ 2 / (3 * H)) = 3 * H ^ 4 / (8 * π ^ 2 * m ^ 2) := by
    have := hH.ne'
    field_simp
    ring
  rw [← e]
  exact tendsto_of_hasDerivWithinAt_affine (by positivity) fun t ht =>
    (hσ t ht).hasDerivWithinAt

/-- **The fluctuations of a massless field grow linearly**, `σ(t) = σ(0) + H³ t/(4π²)`. -/
theorem meanSquare_massless
    (hσ : ∀ t ∈ Ici (0 : ℝ), HasDerivAt σ (H ^ 3 / (4 * π ^ 2)) t) (ht : 0 ≤ t) :
    σ t = σ 0 + H ^ 3 / (4 * π ^ 2) * t := by
  have h := constant_of_has_deriv_right_zero (f := fun s => σ s - H ^ 3 / (4 * π ^ 2) * s)
    (a := 0) (b := t)
    (fun s hs => ((hσ s hs.1).continuousAt.sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt)
    (fun s hs => (((hσ s hs.1).sub ((hasDerivAt_id s).const_mul _)).congr_deriv
      (by rw [mul_one, sub_self])).hasDerivWithinAt) t (right_mem_Icc.2 ht)
  rw [mul_zero, sub_zero] at h
  exact sub_eq_iff_eq_add.1 h

end PhysicsMath.Relativity.Cosmology
