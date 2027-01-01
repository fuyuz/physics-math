module

public import PhysicsMath.Mathematics.SphereThreeCasimir
public import PhysicsMath.ParticlePhysics.Skyrmions.Rotor

/-!
# Spin and isospin of the rotating Skyrmion

The collective coordinate `A ∈ SU(2) ≅ S³` of the rotating hedgehog has the kinetic energy
`½ Λ |ω|² = 2 Λ |ȧ|²`: a particle of mass `4Λ` on the unit three-sphere. Quantized,
`H = M - Δ_{S³}/(8Λ)`. The functions `(a₀ + i a₁)^l` are eigenfunctions with the energy
`M + j (j + 1)/(2Λ)`, `l = 2j`. The Laplacian is the Casimir operator of the right multiplication
`A ↦ A R` (rotations in space: spin) and of the left multiplication `A ↦ B A` (isospin): spin and
isospin are equal.

With half-integer `j` only, the two lowest levels are the nucleon, `j = ½`, and the Δ, `j = 3/2`:
`M_Δ - M_N = 3/(2Λ)` and `M = (5 M_N - M_Δ)/4`, which fixes the two parameters of the model. The
next level `j = 5/2` would be at `M_N + (8/3)(M_Δ - M_N)`; no such baryon has been seen. The
approximation of a rigid body is not justified there: the rotation would deform the Skyrmion.

## Physical assumptions
Those of `Rotor.lean`. The quantization of the rigid rotation as a particle on `S³` with the
Hamiltonian above is an input, and so is the restriction to wave functions that are odd under
`A ↦ -A`, that is to half-integer `j` (Finkelstein and Rubinstein 1968; Witten 1983 for an odd
number of colours).

## Main definitions
- `rotorHamiltonian M Λ F`
- `rotorLevel M Λ j = M + j (j + 1)/(2Λ)`

## Main results
- `rotorHamiltonian_sphereMonomial`
- `casimir_spin_eq_casimir_isospin`
- `sphereMonomial_neg`: the parity `(-1)^l`
- `delta_sub_nucleon`, `rotor_mass_eq`, `existsUnique_rotor_parameters`, `rotorLevel_five_halves`

## Not covered
The other eigenfunctions of each level and the completeness of the spectrum. That the derivatives
along the two frames of `S³` are the operators of spin and of isospin is how they are read here; what
is proved is that their sums of squares are equal.

## References
- D. Finkelstein, J. Rubinstein, *Connection between spin, statistics, and kinks*,
  J. Math. Phys. **9**, 1762 (1968)
- E. Witten, *Current algebra, baryons, and quark confinement*, Nucl. Phys. B **223**, 433 (1983)
- G. S. Adkins, C. R. Nappi, E. Witten, *Static properties of nucleons in the Skyrme model*,
  Nucl. Phys. B **228**, 552 (1983)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.ParticlePhysics.Skyrmions

variable {M Λ : ℝ}

/-- **The Hamiltonian of the rigid rotation** `H F = M F - Δ_{S³} F/(8Λ)`. -/
noncomputable def rotorHamiltonian (M Λ : ℝ) (F : (Fin 4 → ℝ) → ℂ) (a : Fin 4 → ℝ) : ℂ :=
  M * F a - sphereThreeLaplacian F a / (8 * Λ)

/-- The energy `M + j (j + 1)/(2Λ)` of the level with spin `j`. -/
noncomputable def rotorLevel (M Λ j : ℝ) : ℝ := M + j * (j + 1) / (2 * Λ)

/-- **The spectrum**: `(a₀ + i a₁)^l` has the energy `M + j (j + 1)/(2Λ)` with `j = l/2`. -/
theorem rotorHamiltonian_sphereMonomial (l : ℕ) (a : Fin 4 → ℝ) :
    rotorHamiltonian M Λ (sphereMonomial l) a
      = rotorLevel M Λ (l / 2) * sphereMonomial l a := by
  rw [rotorHamiltonian, sphereThreeLaplacian_sphereMonomial, rotorLevel]
  push_cast
  ring

/-- **Spin equals isospin**: on the unit sphere the Casimir operators of the right and of the left
multiplication agree, and both are the Laplacian. With the generators `½` times the frame
derivatives they are `J² = I² = -Δ_{S³}/4`. -/
theorem casimir_spin_eq_casimir_isospin {F : (Fin 4 → ℝ) → ℂ} (hF : ContDiff ℝ 2 F)
    {a : Fin 4 → ℝ} (ha : a ⬝ᵥ a = 1) :
    ∑ i, frameDeriv (rightFrameMap i) (frameDeriv (rightFrameMap i) F) a
      = ∑ i, frameDeriv (leftFrameMap i) (frameDeriv (leftFrameMap i) F) a := by
  rw [sum_frameDeriv_rightFrameMap hF ha, sum_frameDeriv_leftFrameMap hF ha]

/-- `A` and `-A` give the same field `A U₀ A†`, and the wave function `(a₀ + i a₁)^l` has the
parity `(-1)^l`: half-integer `j` means odd functions. -/
theorem sphereMonomial_neg (l : ℕ) (a : Fin 4 → ℝ) :
    sphereMonomial l (-a) = (-1) ^ l * sphereMonomial l a := by
  rw [sphereMonomial, sphereMonomial, ← mul_pow]
  congr 1
  simp only [Pi.neg_apply, Complex.ofReal_neg]
  ring

/-- `M_Δ - M_N = 3/(2Λ)`. -/
theorem delta_sub_nucleon (M Λ : ℝ) :
    rotorLevel M Λ (3 / 2) - rotorLevel M Λ (1 / 2) = 3 / (2 * Λ) := by
  rw [rotorLevel, rotorLevel]
  ring

/-- `M = (5 M_N - M_Δ)/4`. -/
theorem rotor_mass_eq (M Λ : ℝ) :
    M = (5 * rotorLevel M Λ (1 / 2) - rotorLevel M Λ (3 / 2)) / 4 := by
  rw [rotorLevel, rotorLevel]
  ring

/-- **The two masses fix the two parameters**: for `M_N ≠ M_Δ` there is exactly one pair `(M, Λ)`
with these as the levels `j = ½` and `j = 3/2`. The moment of inertia `Λ = 3/(2 (M_Δ - M_N))` is
positive if `M_N < M_Δ`. -/
theorem existsUnique_rotor_parameters {mN mΔ : ℝ} (h : mN ≠ mΔ) :
    ∃! p : ℝ × ℝ, rotorLevel p.1 p.2 (1 / 2) = mN ∧ rotorLevel p.1 p.2 (3 / 2) = mΔ := by
  have hd : mΔ - mN ≠ 0 := sub_ne_zero.2 h.symm
  refine ⟨((5 * mN - mΔ) / 4, 3 / (2 * (mΔ - mN))), ⟨?_, ?_⟩, ?_⟩
  · simp only [rotorLevel]
    field_simp
    ring
  · simp only [rotorLevel]
    field_simp
    ring
  · rintro ⟨M, Λ⟩ ⟨h1, h2⟩
    have h3 := delta_sub_nucleon M Λ
    have h4 := rotor_mass_eq M Λ
    simp only at h1 h2
    rw [h1, h2] at h3 h4
    refine Prod.ext h4 ?_
    have hΛ : Λ ≠ 0 := fun h0 => hd (by rw [h3, h0, mul_zero, div_zero])
    change Λ = 3 / (2 * (mΔ - mN))
    rw [h3]
    field_simp

/-- The level `j = 5/2` would be at `M_N + (8/3)(M_Δ - M_N)`. -/
theorem rotorLevel_five_halves (M Λ : ℝ) :
    rotorLevel M Λ (5 / 2) = rotorLevel M Λ (1 / 2)
      + 8 / 3 * (rotorLevel M Λ (3 / 2) - rotorLevel M Λ (1 / 2)) := by
  simp only [rotorLevel]
  ring

end PhysicsMath.ParticlePhysics.Skyrmions
