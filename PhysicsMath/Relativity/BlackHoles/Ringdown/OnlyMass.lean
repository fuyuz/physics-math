module

public import PhysicsMath.Relativity.BlackHoles.Ringdown.Isospectral
public import PhysicsMath.Relativity.BlackHoles.Ringdown.QuasinormalModes

/-!
# The frequencies of a black hole depend only on its mass

The Schwarzschild black hole has one parameter, `r_s = 2GM/c²`, and all lengths scale with it. The
potential of a black hole of radius `k r_s` is `V(x/k)/k²`, so its solutions are those of the black
hole of radius `r_s` stretched by `k`, with the frequencies divided by `k` and the reflection and
transmission coefficients unchanged. So a ringing frequency `ω` and its damping time `-1/Im ω`
depend on `M` only through their size: their product, which gives the quality factor, does not
depend on `M`, and one of them fixes the other. A second measured mode then tests whether the object
is a Schwarzschild black hole at all.

## Physical assumptions
Inputs: the potentials of Regge–Wheeler and Zerilli. Units with `c = 1`.

## Main results
- `ringPotential_mul`, `ringZerilliPotential_mul`
- `isLineScatteringWave_ringPotential_mul`, `isLineScatteringWave_zerilli_mul`,
  `isLineMode_ringPotential_mul`
- `qualityFactor_div`, `scale_eq_of_re_eq`

## Not covered
Rotation, for which there is a second parameter.

## References
- B. P. Abbott et al., *Observation of gravitational waves from a binary black hole merger*,
  Phys. Rev. Lett. 116, 061102 (2016)
-/

@[expose] public section

open Filter Complex PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Relativity.BlackHoles

variable {rs k : ℝ} {l : ℕ} {ω : ℂ} {V : ℝ → ℝ} {χ χ' : ℝ → ℂ}

/-- The potential of a black hole of radius `k r_s`. -/
theorem ringPotential_mul (hrs : 0 < rs) (hk : 0 < k) (s l : ℕ) :
    ringPotential (k * rs) s l = fun x => ringPotential rs s l (x / k) / k ^ 2 := by
  funext x
  rw [ringPotential, ringPotential, tortoiseRadius_mul hrs hk, reggeWheelerPotential,
    reggeWheelerPotential, mul_div_mul_left _ _ hk.ne']
  have := hk.ne'
  have := (tortoiseRadius_pos hrs (x / k)).ne'
  field_simp

theorem ringZerilliPotential_mul (hrs : 0 < rs) (hk : 0 < k) (l : ℕ) :
    ringZerilliPotential (k * rs) l = fun x => ringZerilliPotential rs l (x / k) / k ^ 2 := by
  funext x
  rw [ringZerilliPotential, ringZerilliPotential, tortoiseRadius_mul hrs hk, zerilliPotential,
    zerilliPotential, mul_div_mul_left _ _ hk.ne']
  set ρ := tortoiseRadius rs (x / k)
  set n := zerilliIndex l
  have e1 : 2 * n ^ 2 * (n + 1) * (k * ρ) ^ 3 + 3 * n ^ 2 * (k * rs) * (k * ρ) ^ 2
        + 9 / 2 * n * (k * rs) ^ 2 * (k * ρ) + 9 / 4 * (k * rs) ^ 3
      = k ^ 3 * (2 * n ^ 2 * (n + 1) * ρ ^ 3 + 3 * n ^ 2 * rs * ρ ^ 2
        + 9 / 2 * n * rs ^ 2 * ρ + 9 / 4 * rs ^ 3) := by ring
  have e2 : (k * ρ) ^ 3 * (n * (k * ρ) + 3 / 2 * (k * rs)) ^ 2
      = k ^ 3 * (k ^ 2 * (ρ ^ 3 * (n * ρ + 3 / 2 * rs) ^ 2)) := by ring
  rw [e1, e2, ← mul_assoc, mul_comm _ (k ^ 3), mul_assoc (k ^ 3),
    mul_div_mul_left _ _ (pow_ne_zero 3 hk.ne'), mul_comm (k ^ 2), ← div_div]

/-- **The scattering depends on `ω` and the mass only through `ω M`**: a black hole of radius
`k r_s` has at `ω/k` the reflection and transmission coefficients of the black hole of radius `r_s`
at `ω`. The characteristic frequencies, their poles, scale like `1/M`. -/
theorem isLineScatteringWave_ringPotential_mul (hrs : 0 < rs) (hk : 0 < k) (s l : ℕ) {ω : ℝ}
    {A R T : ℂ} (h : IsLineScatteringWave (ringPotential rs s l) ω χ χ' A R T) :
    IsLineScatteringWave (ringPotential (k * rs) s l) (ω / k) (fun x => χ (x / k))
      (fun x => χ' (x / k) / k) A R T := by
  rw [ringPotential_mul hrs hk]
  exact h.rescale hk

theorem isLineScatteringWave_zerilli_mul (hrs : 0 < rs) (hk : 0 < k) (l : ℕ) {ω : ℝ} {A R T : ℂ}
    (h : IsLineScatteringWave (ringZerilliPotential rs l) ω χ χ' A R T) :
    IsLineScatteringWave (ringZerilliPotential (k * rs) l) (ω / k) (fun x => χ (x / k))
      (fun x => χ' (x / k) / k) A R T := by
  rw [ringZerilliPotential_mul hrs hk]
  exact h.rescale hk

/-- A solution at the complex frequency `ω` for `r_s` is one at `ω/k` for `k r_s`. -/
theorem isLineMode_ringPotential_mul (hrs : 0 < rs) (hk : 0 < k) (s l : ℕ)
    (h : IsLineMode (ringPotential rs s l) ω χ χ') :
    IsLineMode (ringPotential (k * rs) s l) (ω / k) (fun x => χ (x / k))
      fun x => χ' (x / k) / k := by
  rw [ringPotential_mul hrs hk]
  exact h.rescale hk.ne'

/-- The quality factor of a mode does not depend on the mass. -/
theorem qualityFactor_div (hk : 0 < k) (ω : ℂ) : qualityFactor (ω / k) = qualityFactor ω := by
  rw [qualityFactor, qualityFactor, div_ofReal_re, div_ofReal_im, abs_div, abs_div,
    abs_of_pos hk]
  have := hk.ne'
  field_simp

/-- **One frequency fixes the mass**: the same mode of two black holes, of radii `k r_s` and
`k' r_s`, has the same real part only if `k = k'`; then also the same damping. -/
theorem scale_eq_of_re_eq {k' : ℝ} (hk : 0 < k) (hk' : 0 < k') (hre : ω.re ≠ 0)
    (h : (ω / k).re = (ω / k').re) : k = k' := by
  rw [div_ofReal_re, div_ofReal_re, div_eq_div_iff hk.ne' hk'.ne'] at h
  exact (mul_left_cancel₀ hre h).symm

end PhysicsMath.Relativity.BlackHoles
