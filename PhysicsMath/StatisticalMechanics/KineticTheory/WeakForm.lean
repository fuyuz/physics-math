module

public import PhysicsMath.StatisticalMechanics.KineticTheory.CollisionOperator

/-!
# The weak form of the collision operator

`∫ Q(f,f) φ dv = ¼ ∫∫∫ B (f' f'_* - f f_*) (φ + φ_* - φ' - φ'_*) dv dv_* dn`

Hence collisions do not change the number of particles, their momentum or their kinetic energy.

## Physical assumptions
No postulate is used: these are properties of the operator `Q`, which follow from the symmetries of
the collision kernel.

## Main definitions
- `IsCollisionInvariant`

## Main results
- `integral_collisionOperator_mul_eq_weak`: the weak form
- `integral_collisionOperator_mul_eq_zero`: conservation of every collision invariant
- `integral_collisionOperator_mul_quadratic`: `∫ Q (a + b·v + c |v|²) dv = 0`

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  chapter "Elementary Properties of the Solutions"
-/

@[expose] public section

open MeasureTheory Function PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.KineticTheory

variable {B : Velocity → Velocity → ℝ} {f φ : Velocity → ℝ}

/-- A **collision invariant**: its sum over the two particles is the same before and after every
collision. -/
def IsCollisionInvariant (φ : Velocity → ℝ) : Prop :=
  ∀ v w n : Velocity, n ⬝ᵥ n = 1 → φ v + φ w = φ (collide n v w).1 + φ (collide n v w).2

/-- `a + b·v + c |v|²` is a collision invariant. -/
theorem isCollisionInvariant_quadratic (a : ℝ) (b : Velocity) (c : ℝ) :
    IsCollisionInvariant fun v => a + b ⬝ᵥ v + c * radiusSq v := by
  intro v w n hn
  have h1 : b ⬝ᵥ (collide n v w).1 + b ⬝ᵥ (collide n v w).2 = b ⬝ᵥ v + b ⬝ᵥ w := by
    rw [← dotProduct_add, collide_fst_add_snd, dotProduct_add]
  have h2 := radiusSq_collide hn v w
  linear_combination -h1 - c * h2

/-- The collision rate does not depend on the labelling of the particles. -/
theorem collisionRate_exchangeMap (hB : IsCollisionKernel B) (p : CollisionSpace) :
    collisionRate B f (exchangeMap p) = collisionRate B f p := by
  obtain ⟨⟨v, w⟩, n⟩ := p
  have h : B (w - v) n = B (v - w) n := by rw [← neg_sub v w, hB.neg]
  simp only [collisionRate, exchangeMap, Prod.swap, h, collide_swap n v w]
  ring

/-- The reverse collision has the opposite rate. -/
theorem collisionRate_collisionMap (hB : IsCollisionKernel B) {p : CollisionSpace}
    (hn : p.2 ⬝ᵥ p.2 = 1) : collisionRate B f (collisionMap p) = -collisionRate B f p := by
  obtain ⟨⟨v, w⟩, n⟩ := p
  have h : B ((collide n v w).1 - (collide n v w).2) n = B (v - w) n := by
    have h' : (collide n v w).1 - (collide n v w).2
        = (v - w) - (2 * ((v - w) ⬝ᵥ n)) • n := by
      simp only [collide]; module
    rw [h', hB.reflect _ _ hn]
  simp only [collisionRate, collisionMap, h, collide_collide hn]
  ring

/-- A measure-preserving change of variables, for integrable functions. -/
private theorem integral_comp_preserving {T : CollisionSpace → CollisionSpace}
    (hT : MeasurePreserving T collisionMeasure collisionMeasure) {h : CollisionSpace → ℝ}
    (hh : Integrable h collisionMeasure) :
    ∫ p, h (T p) ∂collisionMeasure = ∫ p, h p ∂collisionMeasure := by
  have hm : AEStronglyMeasurable h (collisionMeasure.map T) := by
    rw [hT.map_eq]; exact hh.aestronglyMeasurable
  rw [← integral_map hT.measurable.aemeasurable hm, hT.map_eq]

/-- **The weak form** of the collision operator. -/
theorem integral_collisionOperator_mul_eq_weak (hB : IsCollisionKernel B)
    (h : IsCollisionIntegrable B f φ) :
    ∫ v, collisionOperator B f v * φ v
      = 1 / 4 * ∫ p, collisionRate B f p
          * (φ p.1.1 + φ p.1.2 - φ (collide p.2 p.1.1 p.1.2).1 - φ (collide p.2 p.1.1 p.1.2).2)
          ∂collisionMeasure := by
  rw [integral_collisionOperator_mul h]
  set h1 : CollisionSpace → ℝ := fun p => collisionRate B f p * φ p.1.1 with hh1
  set h2 : CollisionSpace → ℝ := fun p => collisionRate B f p * φ p.1.2 with hh2
  set h3 : CollisionSpace → ℝ :=
    fun p => collisionRate B f p * φ (collide p.2 p.1.1 p.1.2).1 with hh3
  set h4 : CollisionSpace → ℝ :=
    fun p => collisionRate B f p * φ (collide p.2 p.1.1 p.1.2).2 with hh4
  have i1 : Integrable h1 collisionMeasure := h
  have e2 : (fun p => h1 (exchangeMap p)) = h2 := by
    funext p
    simp only [hh1, hh2, collisionRate_exchangeMap hB]
    rfl
  have i2 : Integrable h2 collisionMeasure :=
    e2 ▸ measurePreserving_exchangeMap.integrable_comp_of_integrable i1
  have E2 : ∫ p, h2 p ∂collisionMeasure = ∫ p, h1 p ∂collisionMeasure := by
    rw [← e2]; exact integral_comp_preserving measurePreserving_exchangeMap i1
  have e3 : (fun p => h1 (collisionMap p)) =ᵐ[collisionMeasure] fun p => -h3 p := by
    filter_upwards [ae_unit_collisionMeasure] with p hp
    simp only [hh1, hh3, collisionRate_collisionMap hB hp, neg_mul]
    rfl
  have e4 : (fun p => h2 (collisionMap p)) =ᵐ[collisionMeasure] fun p => -h4 p := by
    filter_upwards [ae_unit_collisionMeasure] with p hp
    simp only [hh2, hh4, collisionRate_collisionMap hB hp, neg_mul]
    rfl
  have i3 : Integrable h3 collisionMeasure := by
    have := ((measurePreserving_collisionMap.integrable_comp_of_integrable i1).congr e3).neg
    exact this.congr (Filter.Eventually.of_forall fun p => neg_neg _)
  have i4 : Integrable h4 collisionMeasure := by
    have := ((measurePreserving_collisionMap.integrable_comp_of_integrable i2).congr e4).neg
    exact this.congr (Filter.Eventually.of_forall fun p => neg_neg _)
  have E3 : ∫ p, h3 p ∂collisionMeasure = -∫ p, h1 p ∂collisionMeasure := by
    rw [← integral_comp_preserving measurePreserving_collisionMap i1, integral_congr_ae e3,
      integral_neg, neg_neg]
  have E4 : ∫ p, h4 p ∂collisionMeasure = -∫ p, h2 p ∂collisionMeasure := by
    rw [← integral_comp_preserving measurePreserving_collisionMap i2, integral_congr_ae e4,
      integral_neg, neg_neg]
  have hsum : (fun p => collisionRate B f p * (φ p.1.1 + φ p.1.2
        - φ (collide p.2 p.1.1 p.1.2).1 - φ (collide p.2 p.1.1 p.1.2).2))
      = fun p => h1 p + h2 p - h3 p - h4 p := by
    funext p
    simp only [hh1, hh2, hh3, hh4]
    ring
  have i12 : Integrable (fun p => h1 p + h2 p) collisionMeasure := i1.add i2
  have i123 : Integrable (fun p => h1 p + h2 p - h3 p) collisionMeasure := i12.sub i3
  rw [hsum, integral_sub i123 i4, integral_sub i12 i3, integral_add i1 i2, E4, E3, E2]
  ring

/-- **Conservation of collision invariants**: `∫ Q(f,f) φ dv = 0`. -/
theorem integral_collisionOperator_mul_eq_zero (hB : IsCollisionKernel B)
    (hφ : IsCollisionInvariant φ) (h : IsCollisionIntegrable B f φ) :
    ∫ v, collisionOperator B f v * φ v = 0 := by
  rw [integral_collisionOperator_mul_eq_weak hB h, integral_eq_zero_of_ae, mul_zero]
  filter_upwards [ae_unit_collisionMeasure] with p hp
  have h' := hφ p.1.1 p.1.2 p.2 hp
  have h0 : φ p.1.1 + φ p.1.2 - φ (collide p.2 p.1.1 p.1.2).1
      - φ (collide p.2 p.1.1 p.1.2).2 = 0 := by linarith
  rw [h0, mul_zero, Pi.zero_apply]

/-- **Conservation of particles, momentum and energy in collisions**: for a continuous density with
Gaussian decay, `∫ Q(f,f) (a + b·v + c |v|²) dv = 0`. -/
theorem integral_collisionOperator_mul_quadratic (hB : IsCollisionKernel B)
    (hBg : HasModerateGrowth B) (hf : IsGaussianBounded f) (hfm : Measurable f) (a : ℝ)
    (b : Velocity) (c : ℝ) :
    ∫ v, collisionOperator B f v * (a + b ⬝ᵥ v + c * radiusSq v) = 0 := by
  have hpoly : IsPolyBounded fun v : Velocity => a + b ⬝ᵥ v + c * radiusSq v := by
    have h : IsPolyBounded fun v : Velocity => b ⬝ᵥ v := by
      have h' : (fun v : Velocity => b ⬝ᵥ v) = fun v => b 0 * v 0 + b 1 * v 1 + b 2 * v 2 := by
        funext v; simp [dotProduct, Fin.sum_univ_three]
      rw [h']
      have := fun i => (isPolyBounded_const (b i)).mul (isPolyBounded_apply (d := 3) i)
      exact ((this 0).add (this 1)).add (this 2)
    exact ((isPolyBounded_const a).add h).add
      ((isPolyBounded_const c).mul isPolyBounded_radiusSq)
  have hm : Measurable fun v : Velocity => a + b ⬝ᵥ v + c * radiusSq v := by
    refine Continuous.measurable ?_
    unfold dotProduct radiusSq
    fun_prop
  exact integral_collisionOperator_mul_eq_zero hB (isCollisionInvariant_quadratic a b c)
    (isCollisionIntegrable_of_gaussianBounded hB hBg hf hfm hpoly hm)

end PhysicsMath.StatisticalMechanics.KineticTheory
