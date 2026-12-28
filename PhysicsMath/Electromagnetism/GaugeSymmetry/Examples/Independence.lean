module

public import PhysicsMath.Electromagnetism.GaugeSymmetry.Classification

/-!
# No assumption of the classification can be dropped

Each density below violates one assumption and satisfies the others.

## Main results
- `squaredDensity`: `(F_μν F^μν)²` violates only the superposition principle
- `massDensity`: the mass term `A_μ A^μ` violates only gauge symmetry
- `electricDensity`: `|E|²` violates only Lorentz symmetry
- `invariantDensity 0 1`: `ε^μνρσ F_μν F_ρσ` violates only parity symmetry

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §25, §27
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.Electromagnetism.GaugeSymmetry

open PhysicsMath.SpaceTime.Minkowski (metricSign minkowskiMatrix)

/-! ### Without the superposition principle -/

/-- The density `(F_μν F^μν)²`, whose field equations are not linear. -/
def squaredDensity : LagrangianDensity := fun _ d => scalarInvariant (fieldStrength d) ^ 2

theorem gaugeInvariance_squaredDensity : GaugeInvariance squaredDensity :=
  (gaugeInvariance_iff _).2 ⟨fun F => scalarInvariant F ^ 2, fun _ _ => rfl⟩

theorem lorentzSymmetry_squaredDensity : LorentzSymmetry squaredDensity := fun Λ hΛ a d => by
  simp only [squaredDensity, fieldStrength_lorentz, scalarInvariant_lorentz hΛ]

/-- `(F_μν F^μν)²` is not a combination of the two quadratic invariants. -/
theorem squaredDensity_ne_invariantDensity (α β : ℝ) : squaredDensity ≠ invariantDensity α β := by
  intro h
  have key : ∀ t : ℝ, 4 * t ^ 4 = -2 * α * t ^ 2 := fun t => by
    have := congr_fun (congr_fun h 0) ((1 / 2 : ℝ) • fieldMatrix ![t, 0, 0, 0, 0, 0])
    simp only [squaredDensity, invariantDensity, fieldStrength_half, scalarInvariant_fieldMatrix,
      pseudoscalarInvariant_fieldMatrix] at this
    norm_num at this
    linear_combination this
  linarith [key 1, key 2]

theorem not_superposition_squaredDensity : ¬Superposition squaredDensity := fun h => by
  obtain ⟨α, hα⟩ := (classification_lorentz _).1
    ⟨gaugeInvariance_squaredDensity, lorentzSymmetry_squaredDensity, h⟩
  exact squaredDensity_ne_invariantDensity α 0 hα

/-! ### Without gauge symmetry -/

/-- The mass term `A_μ A^μ`. -/
def massDensity : LagrangianDensity := fun a _ => a ⬝ᵥ (minkowskiMatrix *ᵥ a)

theorem lorentzSymmetry_massDensity : LorentzSymmetry massDensity := fun Λ hΛ a d => by
  simp only [massDensity]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hΛ.mul_minkowskiMatrix_mul_transpose]

theorem superposition_massDensity : Superposition massDensity := by
  refine ⟨∑ μ, metricSign μ • QuadraticMap.linMulLin
    (LinearMap.proj μ ∘ₗ LinearMap.fst ℝ (Fin 4 → ℝ) (Matrix (Fin 4) (Fin 4) ℝ))
    (LinearMap.proj μ ∘ₗ LinearMap.fst ℝ (Fin 4 → ℝ) (Matrix (Fin 4) (Fin 4) ℝ)),
    fun a d => ?_⟩
  simp only [massDensity, minkowskiMatrix, dotProduct, Matrix.mulVec_diagonal, sum_apply,
    smul_apply,
    QuadraticMap.linMulLin_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem not_gaugeInvariance_massDensity : ¬GaugeInvariance massDensity := fun h => by
  have key := h 0 (Pi.single 0 1) 0 0 Matrix.isSymm_zero
  simp [massDensity, minkowskiMatrix, metricSign, dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_four] at key

/-! ### Without Lorentz symmetry -/

/-- The density `|E|² = ∑ (F_0i)²`. It is invariant under rotations, but not under boosts. -/
def electricDensity : LagrangianDensity :=
  fun _ d => ∑ i : Fin 3, fieldStrength d 0 i.succ ^ 2

theorem gaugeInvariance_electricDensity : GaugeInvariance electricDensity :=
  (gaugeInvariance_iff _).2 ⟨fun F => ∑ i : Fin 3, F 0 i.succ ^ 2, fun _ _ => rfl⟩

theorem superposition_electricDensity : Superposition electricDensity := by
  refine ⟨∑ i : Fin 3, QuadraticMap.linMulLin (fieldStrengthEntry 0 i.succ)
    (fieldStrengthEntry 0 i.succ), fun a d => ?_⟩
  simp only [electricDensity, sum_apply, QuadraticMap.linMulLin_apply, sq]
  rfl

theorem not_restrictedLorentzSymmetry_electricDensity :
    ¬RestrictedLorentzSymmetry electricDensity := fun h => by
  have key := h _ isRestrictedLorentz_boostX 0
    ((1 / 2 : ℝ) • fieldMatrix ![0, 1, 0, 0, 0, 0])
  simp only [electricDensity, fieldStrength_lorentz, fieldStrength_half] at key
  norm_num [fieldMatrix, boostX, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three] at key

/-! ### Without parity symmetry -/

/-- `ε^μνρσ F_μν F_ρσ` changes sign under space inversion. It satisfies the other assumptions by
`classification`. -/
theorem not_paritySymmetry_pseudoscalar : ¬ParitySymmetry (invariantDensity 0 1) := fun h =>
  one_ne_zero (eq_zero_of_paritySymmetry h)

end PhysicsMath.Electromagnetism.GaugeSymmetry
