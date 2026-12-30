module

public import PhysicsMath.Mathematics.HomogeneousPolarCoordinates
public import PhysicsMath.ParticlePhysics.DiracEquation.Hydrogen.Reduction

/-!
# The normalization of the states of the Dirac atom

For both ansatzes of `Reduction.lean` the probability density is
`|u(x)|² = (G(r)² + F(r)²)/r² · |Φ(x̂)|²`, so that
`∫ |u|² d³x = (∫₀^∞ (G² + F²) dr) · ∫_{S²} |Φ|²`: the radial functions carry the normalization,
and `u` is square integrable over `ℝ³` if `G` and `F` are so on the half line.

## Physical assumptions
None beyond those of `Reduction.lean`; `|u|²` is the density of the Dirac current.

## Main definitions
- `probabilityDensity u x`: `∑_a |u_a(x)|²`
- `angularDensity p x`: `|Φ(x)|²`

## Main results
- `probabilityDensity_minusWave`, `probabilityDensity_plusWave`
- `integrable_probabilityDensity_minusWave`, `integral_probabilityDensity_minusWave`, and the same
  for `plusWave`
-/

@[expose] public section

open MeasureTheory Set Complex

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Mathematics
open PhysicsMath.Electromagnetism.Electrostatics (Space)

variable {l : ℕ} {p : SpinorPoly} {G F : ℝ → ℝ} {y : Space}

/-- The probability density `|u|² = ∑_a |u_a|²` of a four-component wave function. -/
noncomputable def probabilityDensity (u : Space → SpinorIndex → ℂ) (y : Space) : ℝ :=
  ∑ a, normSq (u y a)

/-- The angular density `|Φ|²` of a pair of polynomials. -/
noncomputable def angularDensity (p : SpinorPoly) (y : Space) : ℝ :=
  ∑ a, normSq (spinorEval p y a)

theorem continuous_angularDensity (p : SpinorPoly) : Continuous (angularDensity p) :=
  continuous_finsetSum _ fun a _ => continuous_normSq.comp
    ((continuous_apply a).comp (differentiable_spinorEval p).continuous)

/-- `|Φ(y)|² = r^{2l} |Φ(y/r)|²` for homogeneous `Φ` of degree `l`. -/
theorem angularDensity_eq (hp : ∀ a, (p a).IsHomogeneous l) (hy : y ≠ 0) :
    angularDensity p y = radius y ^ (2 * l) * angularDensity p ((radius y)⁻¹ • y) := by
  have hr := (radius_pos hy).ne'
  have h : spinorEval p y = (radius y : ℂ) ^ l • spinorEval p ((radius y)⁻¹ • y) := by
    rw [← spinorEval_smul_point hp, smul_smul, mul_inv_cancel₀ hr, one_smul]
  rw [angularDensity, angularDensity, Finset.mul_sum, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, normSq_ofReal, pow_mul, pow_two]

private theorem probabilityDensity_spinorWave (g f : ℝ → ℝ) (a b : SpinorPoly) (y : Space) :
    probabilityDensity (spinorWave g f a b) y
      = g (radius y) ^ 2 * angularDensity a y + f (radius y) ^ 2 * angularDensity b y := by
  simp only [probabilityDensity, spinorWave, angularDensity, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.smul_apply, smul_eq_mul, map_mul, normSq_neg, normSq_I, normSq_ofReal,
    one_mul, Finset.mul_sum, pow_two]

private theorem angularDensity_sigmaMulPoly (p : SpinorPoly) (y : Space) :
    angularDensity (sigmaMulPoly p) y = radius y ^ 2 * angularDensity p y := by
  rw [angularDensity, angularDensity, spinorEval_sigmaMulPoly, sum_normSq_sigmaDot_mulVec,
    radius_sq]

/-- `|u|² = (G² + F²)/r² · |Φ(x̂)|²` for `κ = -(l + 1)`. -/
theorem probabilityDensity_minusWave (hp : ∀ a, (p a).IsHomogeneous l) (hy : y ≠ 0) :
    probabilityDensity (minusWave l p G F) y
      = (G (radius y) ^ 2 + F (radius y) ^ 2) / radius y ^ 2
        * angularDensity p ((radius y)⁻¹ • y) := by
  have hr := (radius_pos hy).ne'
  rw [minusWave, probabilityDensity_spinorWave, angularDensity_sigmaMulPoly,
    angularDensity_eq hp hy]
  field_simp
  ring

/-- `|u|² = (G² + F²)/r² · |Φ(x̂)|²` for `κ = l + 1`. -/
theorem probabilityDensity_plusWave (hp : ∀ a, (p a).IsHomogeneous l) (hy : y ≠ 0) :
    probabilityDensity (plusWave l p G F) y
      = (G (radius y) ^ 2 + F (radius y) ^ 2) / radius y ^ 2
        * angularDensity p ((radius y)⁻¹ • y) := by
  have hr := (radius_pos hy).ne'
  rw [plusWave, probabilityDensity_spinorWave, angularDensity_sigmaMulPoly,
    angularDensity_eq hp hy]
  field_simp
  ring

/-- A wave function with the density `(G² + F²)/r² · |Φ(x̂)|²` is square integrable if `G` and `F`
are, and its norm is the product of the radial and the angular integral. -/
private theorem integral_of_density {u : Space → SpinorIndex → ℂ}
    (hu : ∀ y : Space, y ≠ 0 → probabilityDensity u y
      = (G (radius y) ^ 2 + F (radius y) ^ 2) / radius y ^ 2
        * angularDensity p ((radius y)⁻¹ • y))
    (h : IntegrableOn (fun r => G r ^ 2 + F r ^ 2) (Ioi 0)) :
    Integrable (probabilityDensity u) ∧
      ∫ y, probabilityDensity u y
        = sphereIntegral (angularDensity p) * ∫ r in Ioi (0 : ℝ), (G r ^ 2 + F r ^ 2) := by
  have hae : ∀ᵐ y : Space, probabilityDensity u y
      = (fun r => (G r ^ 2 + F r ^ 2) / r ^ 2) (radius y)
        * angularDensity p ((radius y)⁻¹ • y) := by
    filter_upwards [volume.ae_ne (0 : Space)] with y hy using hu y hy
  have he : EqOn (fun r => r ^ 2 * ((G r ^ 2 + F r ^ 2) / r ^ 2)) (fun r => G r ^ 2 + F r ^ 2)
      (Ioi 0) := fun r (hr : 0 < r) => mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')
  have hw : IntegrableOn (fun r => r ^ 2 * ((G r ^ 2 + F r ^ 2) / r ^ 2)) (Ioi 0) :=
    h.congr_fun he.symm measurableSet_Ioi
  constructor
  · exact (integrable_radial_mul_direction (w := fun r => (G r ^ 2 + F r ^ 2) / r ^ 2)
      (continuous_angularDensity p) hw).congr (hae.mono fun _ h => h.symm)
  · rw [integral_congr_ae hae, integral_radial_mul_direction
      (w := fun r => (G r ^ 2 + F r ^ 2) / r ^ 2) (continuous_angularDensity p) hw,
      setIntegral_congr_fun measurableSet_Ioi he]

theorem integrable_probabilityDensity_minusWave (hp : ∀ a, (p a).IsHomogeneous l)
    (h : IntegrableOn (fun r => G r ^ 2 + F r ^ 2) (Ioi 0)) :
    Integrable (probabilityDensity (minusWave l p G F)) :=
  (integral_of_density (fun _ => probabilityDensity_minusWave hp) h).1

/-- **The norm of a state**: `∫ |u|² d³x = (∫_{S²} |Φ|²) ∫₀^∞ (G² + F²) dr`. -/
theorem integral_probabilityDensity_minusWave (hp : ∀ a, (p a).IsHomogeneous l)
    (h : IntegrableOn (fun r => G r ^ 2 + F r ^ 2) (Ioi 0)) :
    ∫ y, probabilityDensity (minusWave l p G F) y
      = sphereIntegral (angularDensity p) * ∫ r in Ioi (0 : ℝ), (G r ^ 2 + F r ^ 2) :=
  (integral_of_density (fun _ => probabilityDensity_minusWave hp) h).2

theorem integrable_probabilityDensity_plusWave (hp : ∀ a, (p a).IsHomogeneous l)
    (h : IntegrableOn (fun r => G r ^ 2 + F r ^ 2) (Ioi 0)) :
    Integrable (probabilityDensity (plusWave l p G F)) :=
  (integral_of_density (fun _ => probabilityDensity_plusWave hp) h).1

theorem integral_probabilityDensity_plusWave (hp : ∀ a, (p a).IsHomogeneous l)
    (h : IntegrableOn (fun r => G r ^ 2 + F r ^ 2) (Ioi 0)) :
    ∫ y, probabilityDensity (plusWave l p G F) y
      = sphereIntegral (angularDensity p) * ∫ r in Ioi (0 : ℝ), (G r ^ 2 + F r ^ 2) :=
  (integral_of_density (fun _ => probabilityDensity_plusWave hp) h).2

end PhysicsMath.ParticlePhysics.DiracEquation
