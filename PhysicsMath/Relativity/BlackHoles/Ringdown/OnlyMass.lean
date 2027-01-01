module

public import PhysicsMath.Relativity.BlackHoles.Ringdown.Isospectral
public import PhysicsMath.Relativity.BlackHoles.Ringdown.QuasinormalModes

/-!
# The frequencies of a black hole depend only on its mass

The Schwarzschild black hole has one parameter, `r_s = 2GM/c²`, and all lengths scale with it. The
potential of a black hole of radius `k r_s` is `V(x/k)/k²`, so its outgoing modes are those of the
black hole of radius `r_s` stretched by `k`, with the frequencies divided by `k`. So a measured
frequency `ω` and damping time `-1/Im ω` of one mode depend on `M` only through their size: their
product, which gives the quality factor, does not depend on `M`, and one of them fixes the other. A second
measured mode then tests whether the object is a Schwarzschild black hole at all.

## Physical assumptions
Inputs: the potentials of Regge–Wheeler and Zerilli. Units with `c = 1`.

## Main results
- `ringPotential_mul`, `ringZerilliPotential_mul`
- `hasOutgoingMode_ringPotential_mul_iff`, `hasOutgoingMode_zerilli_mul_iff`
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

/-- A wave that leaves to the right still does after stretching by `k > 0`. -/
theorem _root_.PhysicsMath.Mathematics.IsOutgoingRight.rescale (h : IsOutgoingRight ω χ χ')
    (hk : 0 < k) : IsOutgoingRight (ω / k) (fun x => χ (x / k)) fun x => χ' (x / k) / k := by
  obtain ⟨A, hA, h1, h2⟩ := h
  have hd : Tendsto (fun x : ℝ => x / k) atTop atTop := tendsto_id.atTop_div_const hk
  have hkc : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  have e : ∀ x : ℝ, I * (ω / k) * x = I * ω * (x / k : ℝ) := fun x => by
    push_cast
    ring
  refine ⟨A, hA, ?_, ?_⟩
  · refine (h1.comp hd).congr fun x => ?_
    rw [Function.comp_apply, e]
  · have v : I * (ω / k) * A = I * ω * A / k := by ring
    rw [v]
    refine ((h2.comp hd).div_const (k : ℂ)).congr fun x => ?_
    rw [Function.comp_apply, e, div_mul_eq_mul_div]

/-- Stretching by `k > 0` turns outgoing modes of `V` into outgoing modes of `V(x/k)/k²`. -/
theorem HasOutgoingMode.rescale (h : HasOutgoingMode V ω) (hk : 0 < k) :
    HasOutgoingMode (fun x => V (x / k) / k ^ 2) (ω / k) := by
  obtain ⟨χ, χ', h, hr, hl⟩ := h
  refine ⟨_, _, h.rescale hk.ne', hr.rescale hk, ?_⟩
  have := IsOutgoingRight.rescale hl hk
  unfold IsOutgoingLeft
  simpa only [neg_div] using this

private theorem hasOutgoingMode_iff_of_scaling {V W : ℝ → ℝ} (hk : 0 < k)
    (h : W = fun x => V (x / k) / k ^ 2) :
    HasOutgoingMode W (ω / k) ↔ HasOutgoingMode V ω := by
  have hkc : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  constructor
  · intro H
    have := H.rescale (inv_pos.2 hk)
    have e1 : (fun x => W (x / k⁻¹) / k⁻¹ ^ 2) = V := funext fun x => by
      rw [h]
      dsimp only
      rw [div_inv_eq_mul, mul_div_cancel_right₀ _ hk.ne']
      have := hk.ne'
      field_simp
    have e2 : ω / k / ((k⁻¹ : ℝ) : ℂ) = ω := by
      rw [ofReal_inv, div_inv_eq_mul, div_mul_cancel₀ _ hkc]
    rwa [e1, e2] at this
  · intro H
    rw [h]
    exact H.rescale hk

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

/-- **All frequencies scale like `1/M`**. -/
theorem hasOutgoingMode_ringPotential_mul_iff (hrs : 0 < rs) (hk : 0 < k) (s l : ℕ) :
    HasOutgoingMode (ringPotential (k * rs) s l) (ω / k)
      ↔ HasOutgoingMode (ringPotential rs s l) ω :=
  hasOutgoingMode_iff_of_scaling hk (ringPotential_mul hrs hk s l)

theorem hasOutgoingMode_zerilli_mul_iff (hrs : 0 < rs) (hk : 0 < k) (l : ℕ) :
    HasOutgoingMode (ringZerilliPotential (k * rs) l) (ω / k)
      ↔ HasOutgoingMode (ringZerilliPotential rs l) ω :=
  hasOutgoingMode_iff_of_scaling hk (ringZerilliPotential_mul hrs hk l)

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
