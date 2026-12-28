module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import PhysicsMath.Mathematics.SpectralProjection

/-!
# Spectral projections under a unitary change of basis

## Main results
- `spectralProjection_unitary_conj`: the spectral projection of `U A U†` is `U P U†`
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem spectralProjection_eq_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    spectralProjection A hA μ = cfc (fun x : ℝ => if x < μ then (1 : ℝ) else 0) A := by
  rw [hA.cfc_eq]
  rfl

/-- **The spectral projection commutes with unitary conjugation.** -/
theorem spectralProjection_unitary_conj {A U : Matrix n n ℂ} (hA : A.IsHermitian)
    (hU : Uᴴ * U = 1) (hB : (U * A * Uᴴ).IsHermitian) (μ : ℝ) :
    spectralProjection (U * A * Uᴴ) hB μ = U * spectralProjection A hA μ * Uᴴ := by
  have hU' : U ∈ unitaryGroup n ℂ := mem_unitaryGroup_iff'.2 hU
  set φ := Unitary.conjStarAlgAut ℝ (Matrix n n ℂ) ⟨U, hU'⟩ with hφ
  have happ : ∀ M, φ M = U * M * Uᴴ := fun M => rfl
  have hc : Continuous φ := by
    change Continuous fun M => U * M * Uᴴ
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  rw [spectralProjection_eq_cfc, spectralProjection_eq_cfc, ← happ, ← happ]
  exact (StarAlgHomClass.map_cfc φ _ A (Matrix.finite_real_spectrum.continuousOn _) hc
    hA.isSelfAdjoint (by rw [happ]; exact hB.isSelfAdjoint)).symm

end PhysicsMath.Mathematics
