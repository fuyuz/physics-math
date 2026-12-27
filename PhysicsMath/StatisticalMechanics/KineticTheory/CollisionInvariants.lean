module

public import PhysicsMath.Mathematics.OrthogonallyAdditive
public import PhysicsMath.StatisticalMechanics.KineticTheory.WeakForm

/-!
# The collision invariants

The only continuous quantities whose sum is conserved in every elastic collision are the
combinations of the number of particles, the momentum and the kinetic energy (Boltzmann, Gronwall):
`φ(v) = a + b·v + c |v|²`.

## Physical assumptions
No postulate is used: this is kinematics of elastic collisions.

## Main results
- `IsCollisionInvariant.add_eq_add`: `φ(v) + φ(w)` depends only on the total momentum and the total
  energy
- `isCollisionInvariant_iff`

## References
- L. Boltzmann, *Über das Wärmegleichgewicht von Gasen, auf welche äußere Kräfte wirken*,
  Wiener Berichte **72** (1875) 427
- T. H. Gronwall, *A functional equation in the kinetic theory of gases*,
  Ann. of Math. **17** (1915) 1
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  chapter "Elementary Properties of the Solutions"
-/

@[expose] public section

open PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.KineticTheory

variable {φ : Velocity → ℝ}

/-- Every pair of velocities with the same total momentum and energy is reached by one collision. So
the sum of a collision invariant depends only on these. -/
theorem IsCollisionInvariant.add_eq_add (hφ : IsCollisionInvariant φ) {v w v' w' : Velocity}
    (hp : v + w = v' + w') (he : radiusSq v + radiusSq w = radiusSq v' + radiusSq w') :
    φ v + φ w = φ v' + φ w' := by
  obtain ⟨g, hg⟩ : ∃ g : Velocity, g = v - w := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : Velocity, g' = v' - w' := ⟨_, rfl⟩
  have hv : v = (1 / 2 : ℝ) • (v + w + g) := by rw [hg]; module
  have hw : w = (1 / 2 : ℝ) • (v + w - g) := by rw [hg]; module
  have hv' : v' = (1 / 2 : ℝ) • (v + w + g') := by rw [hg', hp]; module
  have hw' : w' = (1 / 2 : ℝ) • (v + w - g') := by rw [hg', hp]; module
  -- the relative velocity keeps its length
  have hlen : g ⬝ᵥ g = g' ⬝ᵥ g' := by
    have hpar : ∀ a b : Velocity, (a - b) ⬝ᵥ (a - b)
        = 2 * (radiusSq a + radiusSq b) - (a + b) ⬝ᵥ (a + b) := by
      intro a b
      simp only [radiusSq_eq_dotProduct, sub_dotProduct, dotProduct_sub, add_dotProduct,
        dotProduct_add, dotProduct_comm b a]
      ring
    rw [hg, hg', hpar, hpar, he, hp]
  by_cases hgg : g = g'
  · rw [hgg] at hv hw
    rw [← hv'] at hv
    rw [← hw'] at hw
    rw [hv, hw]
  · obtain ⟨d, hd⟩ : ∃ d : Velocity, d = g - g' := ⟨_, rfl⟩
    have hd0 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.2 hgg
    have hpos : 0 < d ⬝ᵥ d := by
      rw [← radiusSq_eq_dotProduct]
      exact radiusSq_pos hd0
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(d ⬝ᵥ d) := ⟨_, rfl⟩
    have hs0 : s ≠ 0 := by rw [hs]; exact (Real.sqrt_pos.2 hpos).ne'
    have hs2 : s * s = d ⬝ᵥ d := by rw [hs]; exact Real.mul_self_sqrt hpos.le
    have hn : (s⁻¹ • d) ⬝ᵥ (s⁻¹ • d) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hs2]
      field_simp
    have hgd : g ⬝ᵥ d = (s * s) / 2 := by
      rw [hs2, hd]
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm g' g, ← hlen]
      ring
    have hkey : ((v - w) ⬝ᵥ (s⁻¹ • d)) • (s⁻¹ • d) = (1 / 2 : ℝ) • d := by
      rw [← hg, dotProduct_smul, hgd, smul_smul, smul_eq_mul]
      congr 1
      field_simp
    have h := hφ v w (s⁻¹ • d) hn
    have h1 : (collide (s⁻¹ • d) v w).1 = v' := by
      rw [collide, hkey, hv', hd]
      conv_lhs => arg 1; rw [hv]
      module
    have h2 : (collide (s⁻¹ • d) v w).2 = w' := by
      rw [collide, hkey, hw', hd]
      conv_lhs => arg 1; rw [hw]
      module
    rwa [h1, h2] at h

/-- **The collision invariants** are exactly the combinations of `1`, `v` and `|v|²`: for a
continuous function `φ`,
`φ(v) + φ(w) = φ(v') + φ(w')` for all collisions if and only if `φ(v) = a + b·v + c |v|²`. -/
theorem isCollisionInvariant_iff (hφc : Continuous φ) :
    IsCollisionInvariant φ
      ↔ ∃ (a : ℝ) (b : Velocity) (c : ℝ), ∀ v, φ v = a + b ⬝ᵥ v + c * radiusSq v := by
  constructor
  · intro hφ
    have hadd : ∀ a b : Velocity, a ⬝ᵥ b = 0 →
        φ (a + b) - φ 0 = (φ a - φ 0) + (φ b - φ 0) := by
      intro a b hab
      have h := hφ.add_eq_add (v := a + b) (w := 0) (v' := a) (w' := b) (add_zero _) (by
        simp only [radiusSq_eq_dotProduct, add_dotProduct, dotProduct_add, dotProduct_zero,
          dotProduct_comm b a, hab]
        ring)
      linarith
    obtain ⟨b, c, h⟩ := eq_dotProduct_add_radiusSq_of_orthogonally_additive
      (ψ := fun v => φ v - φ 0) (hφc.sub continuous_const) hadd
    exact ⟨φ 0, b, c, fun v => by linear_combination h v⟩
  · rintro ⟨a, b, c, h⟩
    rw [funext h]
    exact isCollisionInvariant_quadratic a b c

end PhysicsMath.StatisticalMechanics.KineticTheory
