module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import PhysicsMath.Mathematics.CofactorSquares
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.SphereThreeFrame
public import PhysicsMath.ParticlePhysics.ChiralSymmetry.ChiralGroup

/-!
# The energy of Skyrme and the bound of Faddeev and Skyrme

A static pion field is `U = σ + i π·τ ∈ SU(2)`, equivalently a field `φ = (σ, π)` of unit vectors
of `ℝ⁴` on `ℝ³`. Its current is `U† ∂ᵢU = i ∑ₐ Jᵢₐ τₐ` with a real `3 × 3` matrix `J`. In
Skyrme's units of energy and length the energy is

  `E = ∫ (‖J‖² + ‖cof J‖²) d³x = ∫ (-½ tr (U†∂ᵢU)² - (1/16) tr [U†∂ᵢU, U†∂ⱼU]²) d³x`

(sums over `i`, `j`), and the baryon number is `B = -(1/2π²) ∫ det J d³x`.

## Physical assumptions
The energy of Skyrme (the sigma model with one term of fourth order in the derivatives) is an
input. The reading of `B` as the number of baryons (Skyrme 1961; Witten 1983) is not derived. The
sign of `B` is fixed so that the hedgehog of `Hedgehog.lean` has `B = 1`.

## Main definitions
- `IsPionField φ`: continuously differentiable with `σ² + π² = 1`
- `skyrmeCurrent φ x`: the matrix `J`
- `skyrmeDensity`, `quadraticEnergy` (`E₂`), `quarticEnergy` (`E₄`), `skyrmeEnergy`, `baryonNumber`

## Main results
- `IsPionField.conjTranspose_mul_sigmaMatrix`: `U†∂ᵢU = i ∑ₐ Jᵢₐ τₐ`
- `IsPionField.skyrmeDensity_eq_trace`: the two forms of the density
- `IsPionField.quadraticDensity_eq`, `IsPionField.quarticDensity_eq`, `IsPionField.det_current`:
  the density and `det J` in terms of `φ`
- `skyrmeDensity_chiralAction`: the symmetry `U ↦ A U B†`

The bound `E ≥ 12π² |B|` and the scaling of the two terms are in `EnergyBound.lean`.

## References
- T. H. R. Skyrme, *A non-linear field theory*, Proc. R. Soc. Lond. A **260**, 127 (1961)
- T. H. R. Skyrme, *A unified field theory of mesons and baryons*, Nucl. Phys. **31**, 556 (1962)
- E. Witten, *Current algebra, baryons, and quark confinement*, Nucl. Phys. B **223**, 433 (1983)
-/

@[expose] public section

open MeasureTheory Matrix Complex Module PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.ChiralSymmetry
open scoped ContDiff Topology Real

namespace PhysicsMath.ParticlePhysics.Skyrmions

variable {φ : (Fin 3 → ℝ) → Fin 4 → ℝ} {x : Fin 3 → ℝ}

/-- **A static pion field**: continuously differentiable with `σ² + π² = 1`. -/
structure IsPionField (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) : Prop where
  /-- The field is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 φ
  /-- The field takes values in the unit sphere `S³ ≅ SU(2)`. -/
  unit : ∀ x, φ x ⬝ᵥ φ x = 1

/-- The matrix `J` of the current `U† ∂ᵢU = i ∑ₐ Jᵢₐ τₐ`. -/
noncomputable def skyrmeCurrent (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  frameCoefficients (φ x) fun i => partialDeriv i φ x

/-- The density `‖J‖²` of the term of second order. -/
noncomputable def quadraticDensity (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  matrixSqSum (skyrmeCurrent φ x)

/-- The density `‖cof J‖²` of the term of fourth order. -/
noncomputable def quarticDensity (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  matrixSqSum (cofactorMatrix (skyrmeCurrent φ x))

/-- **The energy density of Skyrme** `‖J‖² + ‖cof J‖²`. -/
noncomputable def skyrmeDensity (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  quadraticDensity φ x + quarticDensity φ x

/-- The term `E₂ = ∫ ‖J‖²`. It is meaningful if the density is integrable. -/
noncomputable def quadraticEnergy (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) : ℝ := ∫ x, quadraticDensity φ x

/-- The term `E₄ = ∫ ‖cof J‖²`. It is meaningful if the density is integrable. -/
noncomputable def quarticEnergy (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) : ℝ := ∫ x, quarticDensity φ x

/-- **The energy of Skyrme** `E = E₂ + E₄`. It is meaningful if both densities are integrable. -/
noncomputable def skyrmeEnergy (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) : ℝ :=
  quadraticEnergy φ + quarticEnergy φ

/-- **The baryon number** `B = -(1/2π²) ∫ det J`. -/
noncomputable def baryonNumber (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) : ℝ :=
  -(1 / (2 * π ^ 2)) * ∫ x, (skyrmeCurrent φ x).det

theorem quadraticDensity_nonneg (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    0 ≤ quadraticDensity φ x := matrixSqSum_nonneg _

theorem quarticDensity_nonneg (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    0 ≤ quarticDensity φ x := matrixSqSum_nonneg _

theorem skyrmeDensity_nonneg (φ : (Fin 3 → ℝ) → Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    0 ≤ skyrmeDensity φ x :=
  add_nonneg (quadraticDensity_nonneg φ x) (quarticDensity_nonneg φ x)

theorem skyrmeEnergy_eq_integral (h2 : Integrable (quadraticDensity φ))
    (h4 : Integrable (quarticDensity φ)) : skyrmeEnergy φ = ∫ x, skyrmeDensity φ x :=
  (integral_add h2 h4).symm

theorem continuous_skyrmeCurrent (hφ : ContDiff ℝ 1 φ) : Continuous (skyrmeCurrent φ) := by
  refine continuous_matrix fun i a => ?_
  have hc := continuous_pi_iff.1 hφ.continuous
  have hf : Continuous fun y => quaternionFrame (φ y) a := by
    refine continuous_pi fun k => ?_
    fin_cases a <;> fin_cases k <;> simp [quaternionFrame] <;> fun_prop
  exact hf.dotProduct (continuous_partialDeriv hφ)

/-! ### The current and the density in terms of the field -/

namespace IsPionField

/-- The derivatives are tangent to the sphere: `φ · ∂ᵢφ = 0`. -/
theorem dotProduct_partialDeriv (h : IsPionField φ) (x : Fin 3 → ℝ) (i : Fin 3) :
    φ x ⬝ᵥ partialDeriv i φ x = 0 := by
  have hd := hasDerivAt_line_partialDeriv_zero (h.contDiff.differentiable one_ne_zero x) i
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hasDerivAt_pi.1 hd k).pow 2
  have e : (fun s : ℝ => ∑ k, (φ (x + s • Pi.single i 1) ^ 2 : Fin 4 → ℝ) k) = fun _ => 1 := by
    funext s
    simpa [dotProduct, sq] using h.unit (x + s • Pi.single i 1)
  simp only [Pi.pow_apply] at e h1
  rw [e] at h1
  have h2 := h1.unique (hasDerivAt_const 0 1)
  simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    mul_assoc, ← Finset.mul_sum, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h2
  exact h2

/-- `J Jᵀ` is the Gram matrix `∂ᵢφ · ∂ⱼφ`. -/
theorem current_mul_transpose (h : IsPionField φ) (x : Fin 3 → ℝ) :
    skyrmeCurrent φ x * (skyrmeCurrent φ x)ᵀ
      = Matrix.of fun i j => partialDeriv i φ x ⬝ᵥ partialDeriv j φ x :=
  frameCoefficients_mul_transpose (h.unit x) (h.dotProduct_partialDeriv x)

/-- `det J = det (φ, ∂₁φ, ∂₂φ, ∂₃φ)`. -/
theorem det_current (h : IsPionField φ) (x : Fin 3 → ℝ) :
    (skyrmeCurrent φ x).det = (Matrix.of (Fin.cons (φ x) fun i => partialDeriv i φ x)).det :=
  det_frameCoefficients (h.unit x)

/-- `‖J‖² = ∑ᵢ |∂ᵢφ|²`: the term of second order is that of the sigma model. -/
theorem quadraticDensity_eq (h : IsPionField φ) (x : Fin 3 → ℝ) :
    quadraticDensity φ x = ∑ i, partialDeriv i φ x ⬝ᵥ partialDeriv i φ x := by
  rw [quadraticDensity, matrixSqSum_eq_trace, h.current_mul_transpose]
  rfl

/-- `‖cof J‖² = ∑_{i<j} (|∂ᵢφ|² |∂ⱼφ|² - (∂ᵢφ · ∂ⱼφ)²)`, written as half the sum over all `i`,
`j`. -/
theorem quarticDensity_eq (h : IsPionField φ) (x : Fin 3 → ℝ) :
    quarticDensity φ x
      = (∑ i, ∑ j, ((partialDeriv i φ x ⬝ᵥ partialDeriv i φ x)
          * (partialDeriv j φ x ⬝ᵥ partialDeriv j φ x)
          - (partialDeriv i φ x ⬝ᵥ partialDeriv j φ x) ^ 2)) / 2 := by
  rw [quarticDensity, matrixSqSum_cofactorMatrix, h.current_mul_transpose, sq (trace _)]
  congr 1
  simp only [trace, diag_apply, Matrix.mul_apply, of_apply, Finset.sum_mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sq, dotProduct_comm (partialDeriv j φ x) (partialDeriv i φ x)]

end IsPionField

/-! ### The form with the unitary matrix -/

/-- The derivative of `U = σ + i π·τ` is the matrix of the derivative of the fields. -/
theorem partialDeriv_sigmaMatrix_apply (hφ : DifferentiableAt ℝ φ x) (i : Fin 3) (a b : Fin 2) :
    partialDeriv i (fun y => sigmaMatrix (φ y) a b) x = sigmaMatrix (partialDeriv i φ x) a b := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun v => sigmaMatrix v a b
      map_add' := fun v w => by simp [sigmaMatrix_add]
      map_smul' := fun c v => by simp [sigmaMatrix_smul] }
  exact partialDeriv_clm_comp (LinearMap.toContinuousLinearMap L) hφ i

/-- `V† W = (v·w) 1 + i ∑ₐ (eₐ(v)·w) τₐ` for the matrices of `v`, `w ∈ ℝ⁴`. -/
theorem conjTranspose_sigmaMatrix_mul (v w : Fin 4 → ℝ) :
    (sigmaMatrix v)ᴴ * sigmaMatrix w
      = ((v ⬝ᵥ w : ℝ) : ℂ) • 1 + I • sigmaDot fun a => quaternionFrame v a ⬝ᵥ w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaMatrix_eq, sigmaDot_eq_of, Matrix.mul_apply, Fin.sum_univ_two, quaternionFrame,
      dotProduct, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [I_sq] <;> ring

/-- **The current**: `U† ∂ᵢU = i ∑ₐ Jᵢₐ τₐ`. -/
theorem IsPionField.conjTranspose_mul_sigmaMatrix (h : IsPionField φ) (x : Fin 3 → ℝ)
    (i : Fin 3) :
    (sigmaMatrix (φ x))ᴴ * sigmaMatrix (partialDeriv i φ x)
      = I • sigmaDot (skyrmeCurrent φ x i) := by
  rw [conjTranspose_sigmaMatrix_mul, h.dotProduct_partialDeriv, ofReal_zero, zero_smul, zero_add]
  rfl

private theorem re_trace_I_sigmaDot_sq (a : Fin 3 → ℝ) :
    (I • sigmaDot a * (I • sigmaDot a)).trace.re = -2 * ∑ k, a k ^ 2 := by
  rw [sigmaDot_eq_of, trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

private theorem re_trace_commutator_sq (a b : Fin 3 → ℝ) :
    let C := I • sigmaDot a * (I • sigmaDot b) - I • sigmaDot b * (I • sigmaDot a)
    (C * C).trace.re
      = -8 * ((∑ k, a k ^ 2) * (∑ k, b k ^ 2) - (∑ k, a k * b k) ^ 2) := by
  simp only [sigmaDot_eq_of, trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-- **The two forms of the density agree**: with `Lᵢ = U†∂ᵢU`,
`‖J‖² + ‖cof J‖² = -½ ∑ᵢ tr Lᵢ² - (1/16) ∑ᵢⱼ tr [Lᵢ, Lⱼ]²`. -/
theorem IsPionField.skyrmeDensity_eq_trace (h : IsPionField φ) (x : Fin 3 → ℝ) :
    let L := fun i => (sigmaMatrix (φ x))ᴴ * sigmaMatrix (partialDeriv i φ x)
    skyrmeDensity φ x = -(1 / 2) * ∑ i, (L i * L i).trace.re
      - 1 / 16 * ∑ i, ∑ j, ((L i * L j - L j * L i) * (L i * L j - L j * L i)).trace.re := by
  intro L
  have hL : ∀ i, L i = I • sigmaDot (skyrmeCurrent φ x i) := h.conjTranspose_mul_sigmaMatrix x
  have h4 : quarticDensity φ x
      = (∑ i, ∑ j, ((∑ k, skyrmeCurrent φ x i k ^ 2) * (∑ k, skyrmeCurrent φ x j k ^ 2)
        - (∑ k, skyrmeCurrent φ x i k * skyrmeCurrent φ x j k) ^ 2)) / 2 := by
    simp only [quarticDensity, matrixSqSum, cofactorMatrix, adjugate_fin_three,
      Fin.sum_univ_three, transpose_apply, of_apply, cons_val', cons_val, cons_val_fin_one]
    ring
  simp only [hL, re_trace_I_sigmaDot_sq, re_trace_commutator_sq, ← Finset.mul_sum]
  rw [skyrmeDensity, h4, quadraticDensity, matrixSqSum]
  ring

/-! ### The symmetry `U ↦ A U B†` -/

section Symmetry

variable {A B : Matrix (Fin 2) (Fin 2) ℂ}

theorem partialDeriv_mulVec {M : Matrix (Fin 4) (Fin 4) ℝ} (hφ : DifferentiableAt ℝ φ x)
    (i : Fin 3) : partialDeriv i (fun y => M *ᵥ φ y) x = M *ᵥ partialDeriv i φ x :=
  partialDeriv_clm_comp (LinearMap.toContinuousLinearMap M.mulVecLin) hφ i

/-- A chiral transformation of a pion field is a pion field. -/
theorem IsPionField.chiralAction (h : IsPionField φ)
    (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) (hB : B ∈ specialUnitaryGroup (Fin 2) ℂ) :
    IsPionField fun y => ChiralSymmetry.chiralAction A B (φ y) := by
  refine ⟨?_, fun y => ?_⟩
  · simp only [← chiralRotation_mulVec]
    exact (LinearMap.toContinuousLinearMap (chiralRotation A B).mulVecLin).contDiff.comp
      h.contDiff
  · have hn := fieldSq_chiralAction hA hB (φ y)
    simp only [fieldSq, sq] at hn
    exact hn.trans (h.unit y)

/-- **The symmetry** `U ↦ A U B†` leaves `‖J‖²`, `‖cof J‖²` and `det J` unchanged. -/
theorem densities_chiralAction (h : IsPionField φ)
    (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) (hB : B ∈ specialUnitaryGroup (Fin 2) ℂ)
    (x : Fin 3 → ℝ) :
    let ψ := fun y => chiralAction A B (φ y)
    quadraticDensity ψ x = quadraticDensity φ x ∧ quarticDensity ψ x = quarticDensity φ x
      ∧ (skyrmeCurrent ψ x).det = (skyrmeCurrent φ x).det := by
  intro ψ
  have hψ : IsPionField ψ := h.chiralAction hA hB
  set O := chiralRotation A B with hO
  have hO1 : Oᵀ * O = 1 := chiralRotation_transpose_mul_self hA hB
  have hd : ∀ i, partialDeriv i ψ x = O *ᵥ partialDeriv i φ x := by
    intro i
    have e : ψ = fun y => O *ᵥ φ y := funext fun y => (chiralRotation_mulVec A B (φ y)).symm
    rw [e, partialDeriv_mulVec (h.contDiff.differentiable one_ne_zero x)]
  have hdot : ∀ v w : Fin 4 → ℝ, (O *ᵥ v) ⬝ᵥ (O *ᵥ w) = v ⬝ᵥ w := by
    intro v w
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO1, one_mulVec]
  have hG : skyrmeCurrent ψ x * (skyrmeCurrent ψ x)ᵀ
      = skyrmeCurrent φ x * (skyrmeCurrent φ x)ᵀ := by
    rw [hψ.current_mul_transpose, h.current_mul_transpose]
    simp only [hd, hdot]
  refine ⟨by rw [quadraticDensity, quadraticDensity, matrixSqSum_eq_trace,
      matrixSqSum_eq_trace, hG],
    by rw [quarticDensity, quarticDensity, matrixSqSum_cofactorMatrix,
      matrixSqSum_cofactorMatrix, hG], ?_⟩
  have hN : Matrix.of (Fin.cons (ψ x) fun i => partialDeriv i ψ x)
      = Matrix.of (Fin.cons (φ x) fun i => partialDeriv i φ x) * Oᵀ := by
    have e : ∀ v : Fin 4 → ℝ, O *ᵥ v = v ᵥ* Oᵀ := fun v => (vecMul_transpose O v).symm
    refine Matrix.ext fun i j => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · change ψ x j = (φ x ᵥ* Oᵀ) j
      rw [← e, hO, chiralRotation_mulVec]
    · change partialDeriv k ψ x j = (partialDeriv k φ x ᵥ* Oᵀ) j
      rw [← e, hd]
  rw [hψ.det_current, h.det_current, hN, det_mul, det_transpose, hO, det_chiralRotation hA hB,
    mul_one]

/-- The energy density of Skyrme is invariant under `U ↦ A U B†`. -/
theorem skyrmeDensity_chiralAction (h : IsPionField φ)
    (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) (hB : B ∈ specialUnitaryGroup (Fin 2) ℂ)
    (x : Fin 3 → ℝ) : skyrmeDensity (fun y => chiralAction A B (φ y)) x = skyrmeDensity φ x := by
  obtain ⟨h2, h4, -⟩ := densities_chiralAction h hA hB x
  rw [skyrmeDensity, skyrmeDensity, h2, h4]

/-- The baryon number is invariant under `U ↦ A U B†`. -/
theorem baryonNumber_chiralAction (h : IsPionField φ)
    (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) (hB : B ∈ specialUnitaryGroup (Fin 2) ℂ) :
    baryonNumber (fun y => chiralAction A B (φ y)) = baryonNumber φ := by
  rw [baryonNumber, baryonNumber]
  simp only [(densities_chiralAction h hA hB _).2.2]

end Symmetry

end PhysicsMath.ParticlePhysics.Skyrmions
