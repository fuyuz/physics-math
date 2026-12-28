module

public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.CondensedMatter.Superfluidity.Bogoliubov

/-!
# The excitation spectrum of a weakly interacting Bose gas

Bogoliubov's energy of an excitation of momentum `p`, `E(p) = √(ε(ε + 2gn))` with `ε = p²/(2m)`,
where `m` is the mass of the particles and `G = gn` the interaction energy of the condensate. Here
`p` is the magnitude of the momentum. At small momenta the excitations are sound waves with the
speed `c = √(G/m)`; at large momenta they are particles whose energy is shifted by `G`.

## Physical assumptions
Those of `Bogoliubov.lean`.

## Main results
- `tendsto_bogoliubovEnergy_div_zero`: `E(p)/p → c` as `p → 0`
- `tendsto_bogoliubovEnergy_sub_atTop`: `E(p) - p²/(2m) → G` as `p → ∞`
- `soundSpeed_mul_le_bogoliubovEnergy`: `E(p) ≥ c p`
- `isGLB_bogoliubovEnergy_div`: `c` is the infimum of `E(p)/p`

## References
- N. N. Bogoliubov, *On the theory of superfluidity*, J. Phys. (USSR) **11**, 23 (1947)
- E. M. Lifshitz, L. P. Pitaevskii, *Statistical Physics*, Part 2, §25
- E. H. Lieb, R. Seiringer, J. P. Solovej, J. Yngvason, *The Mathematics of the Bose Gas and its
  Condensation*, Birkhäuser (2005)
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace PhysicsMath.CondensedMatter.Superfluidity

variable {m G p : ℝ}

/-- The energy `p²/(2m)` of a free particle with momentum of magnitude `p`. -/
noncomputable def freeParticleEnergy (m p : ℝ) : ℝ := p ^ 2 / (2 * m)

/-- **Bogoliubov's spectrum** `E(p) = √(ε(ε + 2G))` with `ε = p²/(2m)`. -/
noncomputable def bogoliubovEnergy (m G p : ℝ) : ℝ := excitationEnergy (freeParticleEnergy m p) G

/-- The speed of sound `c = √(G/m)` of the gas. -/
noncomputable def soundSpeed (m G : ℝ) : ℝ := √(G / m)

/-- `E(p)/p = √(p²/(4m²) + G/m)` for `p > 0`. -/
theorem bogoliubovEnergy_div (hm : 0 < m) (hp : 0 < p) :
    bogoliubovEnergy m G p / p = √((p / (2 * m)) ^ 2 + G / m) := by
  have h : bogoliubovEnergy m G p = p * √((p / (2 * m)) ^ 2 + G / m) := by
    have e : freeParticleEnergy m p * (freeParticleEnergy m p + 2 * G)
        = p ^ 2 * ((p / (2 * m)) ^ 2 + G / m) := by
      rw [freeParticleEnergy]
      have := hm.ne'
      field_simp
    rw [bogoliubovEnergy, excitationEnergy, e, sqrt_mul (sq_nonneg _), sqrt_sq hp.le]
  rw [h, mul_div_cancel_left₀ _ hp.ne']

/-- **Long wavelengths are sound**: `E(p)/p → √(G/m)` as `p → 0`. -/
theorem tendsto_bogoliubovEnergy_div_zero (hm : 0 < m) :
    Tendsto (fun p => bogoliubovEnergy m G p / p) (𝓝[>] 0) (𝓝 (soundSpeed m G)) := by
  have h : Tendsto (fun p : ℝ => √((p / (2 * m)) ^ 2 + G / m)) (𝓝[>] 0)
      (𝓝 (√((0 / (2 * m)) ^ 2 + G / m))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [zero_div, zero_pow two_ne_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  exact (bogoliubovEnergy_div hm hp).symm

/-- **Short wavelengths are particles**: `E(p) - p²/(2m) → G` as `p → ∞`. -/
theorem tendsto_bogoliubovEnergy_sub_atTop (hm : 0 < m) (hG : 0 ≤ G) :
    Tendsto (fun p => bogoliubovEnergy m G p - freeParticleEnergy m p) atTop (𝓝 G) := by
  have hε : Tendsto (freeParticleEnergy m) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (mul_pos two_pos hm)
  have h : Tendsto (fun x : ℝ => 2 * G / (√(1 + 2 * G / x) + 1)) atTop
      (𝓝 (2 * G / (√(1 + 0) + 1))) := by
    refine tendsto_const_nhds.div (((tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_id)).sqrt).add tendsto_const_nhds) ?_
    positivity
  have hv : 2 * G / (√(1 + 0) + 1) = G := by
    rw [add_zero, sqrt_one]
    ring
  rw [hv] at h
  refine (h.comp hε).congr' ?_
  filter_upwards [hε.eventually_gt_atTop 0] with p hp
  rw [Function.comp_apply, bogoliubovEnergy, excitationEnergy]
  set x := freeParticleEnergy m p
  have hs : √(x * (x + 2 * G)) = x * √(1 + 2 * G / x) := by
    have e : x * (x + 2 * G) = x ^ 2 * (1 + 2 * G / x) := by
      have := hp.ne'
      field_simp
    rw [e, sqrt_mul (sq_nonneg _), sqrt_sq hp.le]
  have hsq : √(1 + 2 * G / x) ^ 2 = 1 + 2 * G / x := sq_sqrt (by positivity)
  have hne : √(1 + 2 * G / x) + 1 ≠ 0 := by positivity
  rw [hs, div_eq_iff hne]
  have hx : x * (2 * G / x) = 2 * G := mul_div_cancel₀ _ hp.ne'
  linear_combination -x * hsq - hx

/-- The energy is at least `c p`, the energy of a sound wave. -/
theorem soundSpeed_mul_le_bogoliubovEnergy (hm : 0 < m) (hp : 0 < p) :
    soundSpeed m G * p ≤ bogoliubovEnergy m G p := by
  rw [← le_div_iff₀ hp, bogoliubovEnergy_div hm hp]
  exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- **The speed of sound is the infimum of `E(p)/p`.** -/
theorem isGLB_bogoliubovEnergy_div (hm : 0 < m) :
    IsGLB ((fun p => bogoliubovEnergy m G p / p) '' Ioi 0) (soundSpeed m G) := by
  refine ⟨?_, fun x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (le_div_iff₀ hp).mpr (soundSpeed_mul_le_bogoliubovEnergy hm hp)
  · refine ge_of_tendsto (tendsto_bogoliubovEnergy_div_zero hm) ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact hx (mem_image_of_mem _ hp)

end PhysicsMath.CondensedMatter.Superfluidity
