module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import PhysicsMath.Mathematics.Radius

/-!
# Elastic collisions of two equal masses

Two particles of the same mass with velocities `v`, `w` exchange momentum along a unit vector `n`
(for smooth hard spheres, the line of the centres at the moment of contact):

`v' = v - ((v - w)·n) n`, `w' = w + ((v - w)·n) n`.

This file is kinematics only. The rule is not assumed: a transfer of momentum along `n` that
conserves the kinetic energy is either zero or this one (`eq_zero_or_eq_of_energy_eq`). The
momentum is conserved by any such transfer. The velocity is `Fin 3 → ℝ`, the kinetic energy of the
pair is `m/2 (radiusSq v + radiusSq w)`.

## Physical assumptions
For the converse only: the momentum transferred between the particles is parallel to `n` (no
friction between the surfaces), and no energy goes into internal degrees of freedom.

## Main definitions
- `Velocity`, `collide n v w`: the velocities after the collision

## Main results
- `collide_fst_add_snd`, `radiusSq_collide`: conservation of momentum and kinetic energy
- `collide_collide`: the map is an involution
- `collide_relative_dotProduct`: it reverses `(v - w)·n`
- `measurePreserving_collide`: it preserves the Lebesgue measure `dv dw`
- `eq_zero_or_eq_of_energy_eq`: the converse

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  chapters "Informal Derivation of the Boltzmann Equation" and "Elementary Properties of the
  Solutions"
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.KineticTheory

/-- The velocity of a particle: Cartesian components. -/
abbrev Velocity := Fin 3 → ℝ

/-- The velocities `(v', w')` of two particles of equal mass after a collision along the unit
vector `n`: `v' = v - ((v - w)·n) n` and `w' = w + ((v - w)·n) n`. -/
def collide (n v w : Velocity) : Velocity × Velocity :=
  (v - ((v - w) ⬝ᵥ n) • n, w + ((v - w) ⬝ᵥ n) • n)

variable {n v w : Velocity}

theorem radiusSq_eq_dotProduct (v : Velocity) : radiusSq v = v ⬝ᵥ v := by
  simp [radiusSq, dotProduct, sq]

/-- **Conservation of momentum.** -/
theorem collide_fst_add_snd (n v w : Velocity) :
    (collide n v w).1 + (collide n v w).2 = v + w := by
  simp [collide]

/-- The kinetic energy after a transfer `c n` of velocity from the first to the second particle. -/
theorem radiusSq_sub_smul_add_radiusSq (hn : n ⬝ᵥ n = 1) (v w : Velocity) (c : ℝ) :
    radiusSq (v - c • n) + radiusSq (w + c • n)
      = radiusSq v + radiusSq w + 2 * c * (c - (v - w) ⬝ᵥ n) := by
  simp only [radiusSq_eq_dotProduct, sub_dotProduct, dotProduct_sub, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hn,
    dotProduct_comm n v, dotProduct_comm n w]
  ring

/-- **Conservation of kinetic energy.** -/
theorem radiusSq_collide (hn : n ⬝ᵥ n = 1) (v w : Velocity) :
    radiusSq (collide n v w).1 + radiusSq (collide n v w).2 = radiusSq v + radiusSq w := by
  rw [collide, radiusSq_sub_smul_add_radiusSq hn]
  ring

/-- **The converse**: if the velocity `c n` goes from one particle to the other and the kinetic
energy is conserved, then nothing happens (`c = 0`) or the collision is `collide n`. -/
theorem eq_zero_or_eq_of_energy_eq (hn : n ⬝ᵥ n = 1) {c : ℝ}
    (h : radiusSq (v - c • n) + radiusSq (w + c • n) = radiusSq v + radiusSq w) :
    c = 0 ∨ (v - c • n, w + c • n) = collide n v w := by
  rw [radiusSq_sub_smul_add_radiusSq hn] at h
  have h' : c * (c - (v - w) ⬝ᵥ n) = 0 := by linarith
  rcases mul_eq_zero.1 h' with h0 | h1
  · exact Or.inl h0
  · rw [sub_eq_zero] at h1
    exact Or.inr (by rw [h1, collide])

/-- The collision **reverses the normal relative velocity**. -/
theorem collide_relative_dotProduct (hn : n ⬝ᵥ n = 1) (v w : Velocity) :
    ((collide n v w).1 - (collide n v w).2) ⬝ᵥ n = -((v - w) ⬝ᵥ n) := by
  simp only [collide, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, hn]
  ring

/-- The collision is an **involution**. -/
theorem collide_collide (hn : n ⬝ᵥ n = 1) (v w : Velocity) :
    collide n (collide n v w).1 (collide n v w).2 = (v, w) := by
  have h := collide_relative_dotProduct hn v w
  rw [collide, h]
  simp only [collide, neg_smul, Prod.mk.injEq]
  constructor <;> abel

/-- Exchanging the two particles exchanges their velocities after the collision. -/
theorem collide_swap (n v w : Velocity) : collide n w v = (collide n v w).swap := by
  have h : (w - v) ⬝ᵥ n = -((v - w) ⬝ᵥ n) := by rw [← neg_dotProduct, neg_sub]
  simp only [collide, h, Prod.swap, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]

/-- The collision with the normal `n`, as a linear map of the pair of velocities. -/
def collisionLinearMap (n : Velocity) : Velocity × Velocity →ₗ[ℝ] Velocity × Velocity where
  toFun p := collide n p.1 p.2
  map_add' p q := by
    have h : (p.1 + q.1 - (p.2 + q.2)) ⬝ᵥ n = (p.1 - p.2) ⬝ᵥ n + (q.1 - q.2) ⬝ᵥ n := by
      rw [← add_dotProduct]; congr 1; abel
    simp only [collide, Prod.fst_add, Prod.snd_add, h, add_smul, Prod.mk_add_mk]
    congr 1 <;> abel
  map_smul' c p := by
    have h : (c • p.1 - c • p.2) ⬝ᵥ n = c * ((p.1 - p.2) ⬝ᵥ n) := by
      rw [← smul_sub, smul_dotProduct, smul_eq_mul]
    simp only [collide, Prod.smul_fst, Prod.smul_snd, h, RingHom.id_apply, Prod.smul_mk,
      mul_smul, smul_sub, smul_add]

@[simp]
theorem collisionLinearMap_apply (n : Velocity) (p : Velocity × Velocity) :
    collisionLinearMap n p = collide n p.1 p.2 := rfl

/-- **The collision preserves the measure** `dv dw`. -/
theorem measurePreserving_collide (hn : n ⬝ᵥ n = 1) :
    MeasurePreserving (fun p : Velocity × Velocity => collide n p.1 p.2) volume volume := by
  have hcomp : collisionLinearMap n ∘ₗ collisionLinearMap n = LinearMap.id :=
    LinearMap.ext fun p => by simp [collide_collide hn]
  have hdet : LinearMap.det (collisionLinearMap n) * LinearMap.det (collisionLinearMap n) = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have h0 : LinearMap.det (collisionLinearMap n) ≠ 0 := fun h => by simp [h] at hdet
  have habs : |(LinearMap.det (collisionLinearMap n))⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.1 hdet with h | h <;> simp [h]
  have hcont : Continuous (collisionLinearMap n) :=
    (collisionLinearMap n).continuous_of_finiteDimensional
  have : (volume : Measure (Velocity × Velocity)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨hcont.measurable, ?_⟩
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Velocity × Velocity)) h0
  rw [habs, ENNReal.ofReal_one, one_smul] at h
  exact h

end PhysicsMath.StatisticalMechanics.KineticTheory
