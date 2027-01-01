module

public import PhysicsMath.Mathematics.RadialDirection
public import PhysicsMath.ParticlePhysics.Skyrmions.IsospinRotation

/-!
# The moment of inertia of the Skyrmion

A slowly rotating hedgehog `U(t) = A(t) U₀ A(t)†`, with `A† Ȧ = (i/2) ω·τ`, has the kinetic energy
`½ Λ |ω|²` with

  `Λ = (16π/3) ∫₀^∞ r² sin² f (1 + f'² + sin² f / r²) dr`.

## Physical assumptions
Those of `IsospinRotation.lean`.

## Main definitions
- `skyrmeMomentOfInertia f`: `Λ`

## Main results
- `skyrmeKineticDensity_rotatingHedgehog`: the density of the kinetic energy
- `skyrmeKineticEnergy_rotatingHedgehog`: the kinetic energy is `½ Λ |ω|²`

## References
- G. S. Adkins, C. R. Nappi, E. Witten, *Static properties of nucleons in the Skyrme model*,
  Nucl. Phys. B **228**, 552 (1983)
-/

@[expose] public section

open MeasureTheory Set Filter Matrix PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.ChiralSymmetry
open scoped Topology ContDiff Real

namespace PhysicsMath.ParticlePhysics.Skyrmions

/-! ### The moment of inertia -/

/-- The moment of inertia `Λ = (16π/3) ∫₀^∞ r² sin² f (1 + f'² + sin² f / r²) dr`. -/
noncomputable def skyrmeMomentOfInertia (f : ℝ → ℝ) : ℝ :=
  16 * π / 3 * ∫ r in Ioi (0 : ℝ),
    r ^ 2 * (Real.sin (f r) ^ 2 * (1 + deriv f r ^ 2 + Real.sin (f r) ^ 2 / r ^ 2))

/-- The vector `k = 2 (-s² (w - (u·w) u) - c s w × u)` of the time current: for a unit vector `u`
and `c² + s² = 1` it is orthogonal to `u`, and `|k|² = 4 s² (|w|² - (u·w)²)`. -/
private theorem timeCurrentVector {c s : ℝ} {u w : Fin 3 → ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hu : u ⬝ᵥ u = 1) :
    let k := (2 : ℝ) • (-(s ^ 2) • (w - (u ⬝ᵥ w) • u) - (c * s) • (w ⨯₃ u))
    u ⬝ᵥ k = 0 ∧ k ⬝ᵥ k = 4 * s ^ 2 * (w ⬝ᵥ w - (u ⬝ᵥ w) ^ 2) := by
  intro k
  set p := w - (u ⬝ᵥ w) • u with hp
  set q := w ⨯₃ u with hq
  have hup : u ⬝ᵥ p = 0 := by
    rw [hp, dotProduct_sub, dotProduct_smul, hu, smul_eq_mul, mul_one, sub_self]
  have huq : u ⬝ᵥ q = 0 := dot_cross_self _ _
  have hpp : p ⬝ᵥ p = w ⬝ᵥ w - (u ⬝ᵥ w) ^ 2 := by
    conv_lhs => arg 1; rw [hp]
    rw [sub_dotProduct, smul_dotProduct, hup, smul_zero, sub_zero, hp, dotProduct_sub,
      dotProduct_smul, dotProduct_comm w u, smul_eq_mul, sq]
  have hqq : q ⬝ᵥ q = w ⬝ᵥ w - (u ⬝ᵥ w) ^ 2 := by
    rw [hq, cross_dot_cross, hu, mul_one, dotProduct_comm w u, sq]
  have hpq : p ⬝ᵥ q = 0 := by
    rw [hp, sub_dotProduct, smul_dotProduct, huq, smul_zero, sub_zero, hq, dot_self_cross]
  have hk : k = (2 : ℝ) • (-(s ^ 2) • p - (c * s) • q) := rfl
  have hqp : q ⬝ᵥ p = 0 := by rw [dotProduct_comm, hpq]
  rw [hk]
  constructor
  · simp only [dotProduct_smul, dotProduct_sub, hup, huq, smul_zero, sub_zero]
  · simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, hpp, hqq, hpq,
      hqp, smul_eq_mul]
    linear_combination 4 * s ^ 2 * (w ⬝ᵥ w - (u ⬝ᵥ w) ^ 2) * hcs

/-- **The density of the kinetic energy of the rotating hedgehog** is
`(|ω|² - (x̂·ω)²) sin² f (1 + f'² + sin² f / r²)`. -/
theorem skyrmeKineticDensity_rotatingHedgehog {f : ℝ → ℝ} {a : ℝ → Fin 4 → ℝ} {t : ℝ}
    {a' : Fin 4 → ℝ} (ha : ∀ s, a s ⬝ᵥ a s = 1) (hd : HasDerivAt a a' t) {x : Fin 3 → ℝ}
    (hx : x ≠ 0) (hf : DifferentiableAt ℝ f (radius x)) :
    let J₀ := skyrmeTimeCurrent (rotatingHedgehog f a) t x
    let J := skyrmeCurrent (rotatingHedgehog f a t) x
    let Ω := angularVelocity (a t) a'
    J₀ ⬝ᵥ J₀ + ∑ i, (J₀ ⨯₃ J i) ⬝ᵥ (J₀ ⨯₃ J i)
      = (Ω ⬝ᵥ Ω - (((radius x)⁻¹ • x) ⬝ᵥ Ω) ^ 2) * (Real.sin (f (radius x)) ^ 2
        * (1 + deriv f (radius x) ^ 2 + Real.sin (f (radius x)) ^ 2 / radius x ^ 2)) := by
  intro J₀ J Ω
  have hA := sigmaMatrix_mem_specialUnitaryGroup (ha t)
  have hu := dotProduct_self_inv_radius_smul hx
  set c := Real.cos (f (radius x)) with hc
  set s := Real.sin (f (radius x)) with hs
  set u := (radius x)⁻¹ • x with hudef
  set w := fun i => quaternionFrame (a t) i ⬝ᵥ a' with hw
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  obtain ⟨hku, hkk⟩ := timeCurrentVector (w := w) hcs hu
  set k := (2 : ℝ) • (-(s ^ 2) • (w - (u ⬝ᵥ w) • u) - (c * s) • (w ⨯₃ u)) with hk
  have hJ0 : J₀ = isoRotation (sigmaMatrix (a t)) *ᵥ k :=
    skyrmeTimeCurrent_rotatingHedgehog ha hd hx
  have hJ : ∀ i, J i = isoRotation (sigmaMatrix (a t)) *ᵥ skyrmeCurrent (hedgehogField f) x i :=
    fun i => skyrmeCurrent_rotated hA (differentiableAt_hedgehogField hx hf) i
  have hinv : ∀ p q : Fin 3 → ℝ,
      ((isoRotation (sigmaMatrix (a t)) *ᵥ p) ⨯₃ (isoRotation (sigmaMatrix (a t)) *ᵥ q))
        ⬝ᵥ ((isoRotation (sigmaMatrix (a t)) *ᵥ p) ⨯₃ (isoRotation (sigmaMatrix (a t)) *ᵥ q))
      = (p ⨯₃ q) ⬝ᵥ (p ⨯₃ q) := by
    intro p q
    simp only [cross_dot_cross, isoRotation_dotProduct hA]
  have hΩ : Ω = (2 : ℝ) • w := rfl
  rw [hJ0, isoRotation_dotProduct hA]
  simp only [hJ, hinv]
  rw [skyrmeCurrent_hedgehogField hx hf, ← hc, ← hs, ← hudef,
    sum_cross_axialMatrix_sq hu hku, add_assoc (deriv f (radius x) ^ 2),
    sq_add_sq_polar_coefficients hcs, hkk, hΩ, div_pow]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- **The kinetic energy of the rotating hedgehog** is `½ Λ |ω|²`. -/
theorem skyrmeKineticEnergy_rotatingHedgehog {f : ℝ → ℝ} {a : ℝ → Fin 4 → ℝ} {t : ℝ}
    {a' : Fin 4 → ℝ} (hf : ∀ r, 0 < r → DifferentiableAt ℝ f r) (ha : ∀ s, a s ⬝ᵥ a s = 1)
    (hd : HasDerivAt a a' t)
    (hi : IntegrableOn (fun r => r ^ 2
      * (Real.sin (f r) ^ 2 * (1 + deriv f r ^ 2 + Real.sin (f r) ^ 2 / r ^ 2))) (Ioi 0)) :
    skyrmeKineticEnergy (rotatingHedgehog f a) t = skyrmeMomentOfInertia f / 2
      * (angularVelocity (a t) a' ⬝ᵥ angularVelocity (a t) a') := by
  set Ω := angularVelocity (a t) a' with hΩ
  set g : ℝ → ℝ := fun r => Real.sin (f r) ^ 2 * (1 + deriv f r ^ 2 + Real.sin (f r) ^ 2 / r ^ 2)
    with hg
  have hG : Integrable fun x : Fin 3 → ℝ => g (radius x) :=
    integrable_comp_radius_fin_three (w := g) hi
  obtain ⟨hTi, hT⟩ := integral_comp_radius_mul_sq_dotProduct (w := g) hi Ω
  have hdens : ∀ x : Fin 3 → ℝ, x ≠ 0 →
      (skyrmeTimeCurrent (rotatingHedgehog f a) t x ⬝ᵥ skyrmeTimeCurrent (rotatingHedgehog f a) t x
        + ∑ i, (skyrmeTimeCurrent (rotatingHedgehog f a) t x
            ⨯₃ skyrmeCurrent (rotatingHedgehog f a t) x i)
          ⬝ᵥ (skyrmeTimeCurrent (rotatingHedgehog f a) t x
            ⨯₃ skyrmeCurrent (rotatingHedgehog f a t) x i))
        = (Ω ⬝ᵥ Ω) * g (radius x) - g (radius x) * (((radius x)⁻¹ • x) ⬝ᵥ Ω) ^ 2 := by
    intro x hx
    rw [skyrmeKineticDensity_rotatingHedgehog ha hd hx (hf _ (radius_pos hx))]
    ring
  have hrad : ∫ p : Fin 3 → ℝ, g (radius p) = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * g r := by
    rw [integral_comp_radius_fin_three g]
    simp only [smul_eq_mul]
  rw [skyrmeKineticEnergy, integral_congr_ae (g := fun x => (Ω ⬝ᵥ Ω) * g (radius x)
      - g (radius x) * (((radius x)⁻¹ • x) ⬝ᵥ Ω) ^ 2)
    ((ae_iff.2 (measure_mono_null (t := {0}) (fun x hx => not_not.1 fun h0 => hx (hdens x h0))
      (measure_singleton 0))))]
  rw [integral_sub (hG.const_mul _) hTi, integral_const_mul, hT, hrad, skyrmeMomentOfInertia]
  ring

end PhysicsMath.ParticlePhysics.Skyrmions
