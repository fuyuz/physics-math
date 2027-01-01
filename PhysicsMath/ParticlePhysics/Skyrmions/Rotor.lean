module

public import PhysicsMath.Mathematics.BoseMomentumIntegrals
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

/-- **The kinetic energy of the rotating hedgehog** is `½ Λ |ω|²`. -/
theorem skyrmeKineticEnergy_rotatingHedgehog {f : ℝ → ℝ} {a : ℝ → Fin 4 → ℝ} {t : ℝ}
    {a' : Fin 4 → ℝ} (hf : ∀ r, 0 < r → DifferentiableAt ℝ f r) (ha : ∀ s, a s ⬝ᵥ a s = 1)
    (hd : HasDerivAt a a' t)
    (hi : IntegrableOn (fun r => r ^ 2
      * (Real.sin (f r) ^ 2 * (1 + deriv f r ^ 2 + Real.sin (f r) ^ 2 / r ^ 2))) (Ioi 0)) :
    skyrmeKineticEnergy (rotatingHedgehog f a) t = skyrmeMomentOfInertia f / 2
      * (angularVelocity (a t) a' ⬝ᵥ angularVelocity (a t) a') := by
  -- `a · ȧ = 0`
  have haa : a t ⬝ᵥ a' = 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      (hasDerivAt_pi.1 hd k).fun_mul (hasDerivAt_pi.1 hd k)
    have e : (fun s => ∑ k, a s k * a s k) = fun _ => 1 := funext ha
    rw [e] at h
    have h2 := h.unique (hasDerivAt_const t 1)
    simp only [mul_comm (a' _), Finset.sum_add_distrib] at h2
    rw [dotProduct]
    linarith
  set Ω := angularVelocity (a t) a' with hΩ
  set g : ℝ → ℝ := fun r => Real.sin (f r) ^ 2 * (1 + deriv f r ^ 2 + Real.sin (f r) ^ 2 / r ^ 2)
    with hg
  -- the density
  have hdens : ∀ x : Fin 3 → ℝ, x ≠ 0 →
      (skyrmeTimeCurrent (rotatingHedgehog f a) t x ⬝ᵥ skyrmeTimeCurrent (rotatingHedgehog f a) t x
        + ∑ i, (skyrmeTimeCurrent (rotatingHedgehog f a) t x
            ⨯₃ skyrmeCurrent (rotatingHedgehog f a t) x i)
          ⬝ᵥ (skyrmeTimeCurrent (rotatingHedgehog f a) t x
            ⨯₃ skyrmeCurrent (rotatingHedgehog f a t) x i))
        = (Ω ⬝ᵥ Ω) * g (radius x)
          - ∑ i, ∑ j, Ω i * Ω j * (x i * x j * (g (radius x) / radius x ^ 2)) := by
    intro x hx
    have hr := (radius_pos hx).ne'
    have hA := sigmaMatrix_mem_specialUnitaryGroup (ha t)
    have hfx := hf _ (radius_pos hx)
    set c := Real.cos (f (radius x)) with hc
    set s := Real.sin (f (radius x)) with hs
    set u := (radius x)⁻¹ • x with hudef
    set w := fun i => quaternionFrame (a t) i ⬝ᵥ a' with hw
    have hu : u ⬝ᵥ u = 1 := by
      rw [hudef, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← radiusSq_eq_dotProduct, ← radius_sq]
      field_simp
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    set k := (2 : ℝ) • (-(s ^ 2) • (w - (u ⬝ᵥ w) • u) - (c * s) • (w ⨯₃ u)) with hk
    have hJ0 : skyrmeTimeCurrent (rotatingHedgehog f a) t x
        = isoRotation (sigmaMatrix (a t)) *ᵥ k :=
      skyrmeTimeCurrent_rotatingHedgehog ha hd haa hx
    have hφd : DifferentiableAt ℝ (hedgehogField f) x :=
      differentiableAt_hedgehogField hx hfx
    have hJ : ∀ i, skyrmeCurrent (rotatingHedgehog f a t) x i
        = isoRotation (sigmaMatrix (a t)) *ᵥ skyrmeCurrent (hedgehogField f) x i :=
      fun i => skyrmeCurrent_rotated hA hφd i
    have hinv : ∀ p q : Fin 3 → ℝ,
        ((isoRotation (sigmaMatrix (a t)) *ᵥ p) ⨯₃ (isoRotation (sigmaMatrix (a t)) *ᵥ q))
          ⬝ᵥ ((isoRotation (sigmaMatrix (a t)) *ᵥ p) ⨯₃ (isoRotation (sigmaMatrix (a t)) *ᵥ q))
        = (p ⨯₃ q) ⬝ᵥ (p ⨯₃ q) := by
      intro p q
      simp only [cross_dot_cross, isoRotation_dotProduct hA]
    have hku : u ⬝ᵥ k = 0 := by
      have h1 : u ⬝ᵥ (w ⨯₃ u) = 0 := dot_cross_self _ _
      rw [hk, dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_sub,
        dotProduct_smul, hu, h1]
      simp
    have hkk : k ⬝ᵥ k = s ^ 2 * (Ω ⬝ᵥ Ω - (u ⬝ᵥ Ω) ^ 2) := by
      have hΩw : Ω = (2 : ℝ) • w := rfl
      have hu1 : u 0 ^ 2 = 1 - u 1 ^ 2 - u 2 ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_three] at hu
        linear_combination hu
      have hc2 : c ^ 2 = 1 - s ^ 2 := eq_sub_of_add_eq hcs
      rw [hk, hΩw]
      simp [cross_apply, dotProduct, Fin.sum_univ_three, vecHead, vecTail]
      ring_nf
      simp only [hc2, show u 0 ^ 4 = (u 0 ^ 2) ^ 2 by ring,
        show u 0 ^ 3 = u 0 ^ 2 * u 0 by ring, hu1]
      ring
    have hb : (c * s / radius x) ^ 2 + (s ^ 2 / radius x) ^ 2 = (s / radius x) ^ 2 := by
      field_simp
      linear_combination s ^ 2 * hcs
    rw [hJ0, isoRotation_dotProduct hA]
    simp only [hJ, hinv]
    rw [skyrmeCurrent_hedgehogField hx hfx, ← hc, ← hs, ← hudef,
      sum_cross_axialMatrix_sq hu hku, hkk]
    have hsum : ∑ i, ∑ j, Ω i * Ω j * (x i * x j * (g (radius x) / radius x ^ 2))
        = (u ⬝ᵥ Ω) ^ 2 * g (radius x) := by
      rw [hudef]
      simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      ring
    have hgx : g (radius x) = s ^ 2 * (1 + deriv f (radius x) ^ 2 + (s / radius x) ^ 2) := by
      rw [div_pow]
    rw [hsum, add_assoc (deriv f (radius x) ^ 2), hb, hgx]
    ring
  -- the integrals
  have hg4 : IntegrableOn (fun r => r ^ 4 * (g r / r ^ 2)) (Ioi 0) := by
    refine hi.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    have := hr.ne'
    simp only [hg]
    field_simp
  have hG : Integrable fun x : Fin 3 → ℝ => g (radius x) :=
    integrable_comp_radius_fin_three (w := g) hi
  have hint := fun i j => integral_apply_mul_apply_mul_radius (f := fun r => g r / r ^ 2) hg4 i j
  have hrr : ∫ p : Fin 3 → ℝ, radius p ^ 2 * (g (radius p) / radius p ^ 2)
      = ∫ p : Fin 3 → ℝ, g (radius p) := by
    refine integral_congr_ae ((ae_iff.2 (measure_mono_null (t := {0}) (fun x hx => ?_)
      (measure_singleton 0))))
    by_contra h0
    exact hx (mul_div_cancel₀ _ (pow_ne_zero 2 (radius_pos h0).ne'))
  have hTi : ∀ i, Integrable fun x : Fin 3 → ℝ =>
      ∑ j, Ω i * Ω j * (x i * x j * (g (radius x) / radius x ^ 2)) := fun i =>
    integrable_finsetSum _ fun j _ => (hint i j).1.const_mul _
  have hrad : ∫ p : Fin 3 → ℝ, g (radius p)
      = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * g r := by
    rw [integral_comp_radius_fin_three g]
    simp only [smul_eq_mul]
  have hsum : ∫ x : Fin 3 → ℝ, ∑ i, ∑ j, Ω i * Ω j * (x i * x j * (g (radius x) / radius x ^ 2))
      = (Ω ⬝ᵥ Ω) * (∫ p : Fin 3 → ℝ, g (radius p)) / 3 := by
    rw [integral_finsetSum _ fun i _ => hTi i]
    have h : ∀ i, ∫ x : Fin 3 → ℝ, ∑ j, Ω i * Ω j * (x i * x j * (g (radius x) / radius x ^ 2))
        = Ω i * Ω i * ((∫ p : Fin 3 → ℝ, g (radius p)) / 3) := by
      intro i
      rw [integral_finsetSum _ fun j _ => (hint i j).1.const_mul _]
      simp only [integral_const_mul, (hint i _).2, hrr, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp only [h, ← Finset.sum_mul, dotProduct]
    ring
  rw [skyrmeKineticEnergy, integral_congr_ae (g := fun x => (Ω ⬝ᵥ Ω) * g (radius x)
      - ∑ i, ∑ j, Ω i * Ω j * (x i * x j * (g (radius x) / radius x ^ 2)))
    ((ae_iff.2 (measure_mono_null (t := {0}) (fun x hx => not_not.1 fun h0 => hx (hdens x h0))
      (measure_singleton 0))))]
  rw [integral_sub (hG.const_mul _) (integrable_finsetSum _ fun i _ => hTi i), integral_const_mul,
    hsum, hrad, skyrmeMomentOfInertia]
  ring

end PhysicsMath.ParticlePhysics.Skyrmions
