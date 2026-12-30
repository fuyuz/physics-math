module

public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.Loop
public import PhysicsMath.ParticlePhysics.RadiativeCorrections.Vertex

/-!
# The vertex for arbitrary momenta: numerators and denominators

The vertex of one loop between lines with arbitrary momenta `p` and `p + q`, off the mass shell:
the identity of the numerators behind Takahashi's identity, and the denominators of the three
propagators combined by Feynman's parameters. The integrals over the loop momentum are in
`VertexIntegrals.lean`.

## Physical assumptions
Those of `Loop.lean`.

## Main definitions
- `vertexDenominators`, `vertexOperator`, `vertexDelta`

## Main results
- `slash_mul_slash_mul_slash`

## References
- Y. Takahashi, *On the generalized Ward identity*, Nuovo Cimento 6, 371 (1957)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ElectronSelfEnergy

open Matrix Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.RadiativeCorrections
  PhysicsMath.ParticlePhysics.VacuumPolarization
open scoped Real Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-! ### The identity of the numerators -/

/-- **`(k̸' + m) q̸ (k̸ + m) = (k'² - m²)(k̸ + m) - (k² - m²)(k̸' + m)`** with `k' = k + q`. -/
theorem slash_mul_slash_mul_slash (h : IsClifford γ) (m : ℝ) (q k : FourVector) :
    (slash γ (k + q) + (m : ℂ) • 1) * slash γ q * (slash γ k + (m : ℂ) • 1)
      = ((minkowski (k + q) (k + q) - m ^ 2 : ℝ) : ℂ) • (slash γ k + (m : ℂ) • 1)
        - ((minkowski k k - m ^ 2 : ℝ) : ℂ) • (slash γ (k + q) + (m : ℂ) • 1) := by
  have hadd : slash γ (k + q) = slash γ k + slash γ q := by
    simp only [slash, Pi.add_apply, mul_add, ofReal_add, add_smul, Finset.sum_add_distrib]
  have hq : slash γ q = slash γ (k + q) - slash γ k := by rw [hadd, add_sub_cancel_left]
  have hk := h.slash_mul_self k
  have hk' := h.slash_mul_self (k + q)
  set A := slash γ (k + q) with hA
  set B := slash γ k with hB
  rw [hq]
  have e : (A + (m : ℂ) • 1) * (A - B) * (B + (m : ℂ) • 1)
      = A * A * B + (m : ℂ) • (A * A) - A * (B * B) - (m : ℂ) ^ 2 • B + (m : ℂ) ^ 2 • A
        - (m : ℂ) • (B * B) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    module
  rw [e, hk, hk']
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  push_cast
  module

/-! ### The vertex for arbitrary momenta -/

/-- `1/(D₁D₂D₃(M)) - 1/(D₁D₂D₃(Λ))` with `D₂ = (k+q)² - m² + iε`,
`D₃ = (k-p)² - M² + iε`. -/
noncomputable def vertexDenominators (m M Λ ε : ℝ) (p q k : FourVector) : ℂ :=
  (propagatorDenom m ε k * propagatorDenom m ε (k + q) * propagatorDenom M ε (k - p))⁻¹
    - (propagatorDenom m ε k * propagatorDenom m ε (k + q) * propagatorDenom Λ ε (k - p))⁻¹

/-- **The vertex of one loop** `V^μ` as a matrix, for arbitrary momenta `p` and `p + q`: first
the integral over `k⁰`, then over space. -/
noncomputable def vertexOperator (γ : Fin 4 → Matrix n n ℂ) (e m M Λ ε : ℝ) (p q : FourVector)
    (μ : Fin 4) : Matrix n n ℂ :=
  Matrix.of fun i j => -(I * (e : ℂ) ^ 2 / (2 * π) ^ 4)
    * ∫ k : Momentum, ∫ t : ℝ, vertexDenominators m M Λ ε p q (timeSpace t k)
      * vertexMatrix γ m q (timeSpace t k) μ i j

/-- `Δ = (1-z) m² + z M² - y q² - z p² + (y q - z p)²`, the mass in the combined denominator. -/
def vertexDelta (m M : ℝ) (p q : FourVector) (y z : ℝ) : ℝ :=
  (1 - z) * m ^ 2 + z * M ^ 2 - y * minkowski q q - z * minkowski p p
    + minkowski (y • q - z • p) (y • q - z • p)

theorem vertexDelta_eq (m M : ℝ) (p q : FourVector) (y z : ℝ) :
    vertexDelta m M p q y z
      = (m ^ 2 + z * (M ^ 2 - m ^ 2 - minkowski p p) + z ^ 2 * minkowski p p)
        + (-minkowski q q - 2 * z * minkowski p q) * y + minkowski q q * y ^ 2 := by
  have c := minkowski_comm q p
  simp only [vertexDelta, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, c]
  ring

theorem continuous_vertexDelta (m M : ℝ) (p q : FourVector) :
    Continuous fun r : ℝ × ℝ => vertexDelta m M p q r.1 r.2 := by
  simp only [vertexDelta_eq]
  fun_prop

/-- The combined denominator of the three propagators, for arbitrary momenta. -/
theorem combined_vertex_denom (m M ε y z t : ℝ) (p q : FourVector) (k : Momentum) :
    (1 - y - z) * propagatorDenom m ε (timeSpace t k)
        + y * propagatorDenom m ε (timeSpace t k + q)
        + z * propagatorDenom M ε (timeSpace t k - p)
      = (((t + (y * q 0 - z * p 0) : ℝ)) : ℂ) ^ 2
        - shellShift (vertexDelta m M p q y z) ε (k + (y • spaceOf q - z • spaceOf p)) := by
  have e : timeSpace t k + (y • q - z • p)
      = timeSpace (t + (y * q 0 - z * p 0)) (k + (y • spaceOf q - z • spaceOf p)) := by
    funext α
    fin_cases α <;> simp [timeSpace, spaceOf]
  have key : (1 - y - z) * (minkowski (timeSpace t k) (timeSpace t k) - m ^ 2)
      + y * (minkowski (timeSpace t k + q) (timeSpace t k + q) - m ^ 2)
      + z * (minkowski (timeSpace t k - p) (timeSpace t k - p) - M ^ 2)
      = (t + (y * q 0 - z * p 0)) ^ 2
        - (‖k + (y • spaceOf q - z • spaceOf p)‖ ^ 2 + vertexDelta m M p q y z) := by
    have h1 : (t + (y * q 0 - z * p 0)) ^ 2 - ‖k + (y • spaceOf q - z • spaceOf p)‖ ^ 2
        = minkowski (timeSpace t k + (y • q - z • p)) (timeSpace t k + (y • q - z • p)) := by
      rw [e, minkowski_timeSpace_self]
    have c1 := minkowski_comm q (timeSpace t k)
    have c2 := minkowski_comm p (timeSpace t k)
    have c3 := minkowski_comm q p
    rw [← sub_sub, h1]
    simp only [vertexDelta, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c1, c2, c3]
    ring
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  simp only [propagatorDenom, shellShift]
  push_cast at keyC ⊢
  linear_combination keyC

end PhysicsMath.ParticlePhysics.ElectronSelfEnergy
