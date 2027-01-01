module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import PhysicsMath.ClassicalMechanics.Scattering.TwoBody

/-!
# Electron and hole: the motion of the centre of mass and the relative motion

Electron at `x_e` and hole at `x_h` with the masses `m_e`, `m_h`, `M = m_e + m_h`, `μ = m_e m_h/M`,
`R = (m_e x_e + m_h x_h)/M`, `r = x_e - x_h`. A twice continuously differentiable function
`ψ(x_e, x_h) = f(R, r)` satisfies `Δ_e ψ/m_e + Δ_h ψ/m_h = Δ_R f/M + Δ_r f/μ`, so the kinetic
energy `-ħ² Δ_e/2m_e - ħ² Δ_h/2m_h` is `-ħ² Δ_R/2M - ħ² Δ_r/2μ`. An attraction that depends only
on `r` acts on `r` alone.

## Physical assumptions
- Electron and hole in the approximation of effective masses (inputs that describe the material).

## Main results
- `partialLaplacian_exciton`: the kinetic energy in the new coordinates

## References
- M. Shinada, S. Sugano, *Interband Optical Transitions in Extremely Anisotropic Semiconductors. I.
  Bound and Unbound Exciton Absorption*, J. Phys. Soc. Jpn. **21**, 1936 (1966), doi
  10.1143/JPSJ.21.1936
-/

@[expose] public section

open PhysicsMath.ClassicalMechanics.Scattering

namespace PhysicsMath.CondensedMatter.Excitons

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] {me mh : ℝ} {f : E × E → ℂ} {p : E × E}

/-- The Laplacian with respect to the first argument, in an orthonormal basis `b`. -/
noncomputable def leftLaplacian (b : OrthonormalBasis ι ℝ E) (f : E × E → ℂ) (p : E × E) : ℂ :=
  ∑ i, iteratedFDeriv ℝ 2 f p ![(b i, 0), (b i, 0)]

/-- The Laplacian with respect to the second argument. -/
noncomputable def rightLaplacian (b : OrthonormalBasis ι ℝ E) (f : E × E → ℂ) (p : E × E) : ℂ :=
  ∑ i, iteratedFDeriv ℝ 2 f p ![(0, b i), (0, b i)]

/-- The coordinates `(R, r)` of electron and hole. -/
noncomputable def excitonCoordinates (me mh : ℝ) : E × E →L[ℝ] E × E :=
  ((me / (me + mh)) • ContinuousLinearMap.fst ℝ E E
      + (mh / (me + mh)) • ContinuousLinearMap.snd ℝ E E).prod
    (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

private theorem second_comp (hf : ContDiff ℝ 2 f) (L : E × E →L[ℝ] E × E) (p u : E × E) :
    iteratedFDeriv ℝ 2 (f ∘ L) p ![u, u] = iteratedFDeriv ℝ 2 f (L p) ![L u, L u] := by
  rw [L.iteratedFDeriv_comp_right hf p le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext i : 1
  fin_cases i <;> rfl

/-- The second derivative in the direction `(c v, s v)` in terms of the pure and mixed ones. -/
private theorem second_split (c s : ℝ) (v : E) :
    iteratedFDeriv ℝ 2 f p ![(c • v, s • v), (c • v, s • v)]
      = c ^ 2 • iteratedFDeriv ℝ 2 f p ![(v, 0), (v, 0)]
        + (c * s) • (iteratedFDeriv ℝ 2 f p ![(v, 0), (0, v)]
          + iteratedFDeriv ℝ 2 f p ![(0, v), (v, 0)])
        + s ^ 2 • iteratedFDeriv ℝ 2 f p ![(0, v), (0, v)] := by
  have e : ((c • v, s • v) : E × E) = c • (v, 0) + s • (0, v) := by simp
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, e, map_add, map_smul, add_apply, smul_apply]
  module

/-- **The kinetic energy of electron and hole** separates into that of the centre of mass with the
mass `M` and that of the relative position with the reduced mass `μ`. -/
theorem partialLaplacian_exciton (b : OrthonormalBasis ι ℝ E) (hme : 0 < me) (hmh : 0 < mh)
    (hf : ContDiff ℝ 2 f) (p : E × E) :
    me⁻¹ • leftLaplacian b (f ∘ excitonCoordinates me mh) p
        + mh⁻¹ • rightLaplacian b (f ∘ excitonCoordinates me mh) p
      = (me + mh)⁻¹ • leftLaplacian b f (excitonCoordinates me mh p)
        + (reducedMass me mh)⁻¹ • rightLaplacian b f (excitonCoordinates me mh p) := by
  have hM : me + mh ≠ 0 := (add_pos hme hmh).ne'
  have hl : ∀ v : E, excitonCoordinates me mh (v, 0) = ((me / (me + mh)) • v, (1 : ℝ) • v) :=
    fun v => by simp [excitonCoordinates]
  have hr : ∀ v : E, excitonCoordinates me mh (0, v) = ((mh / (me + mh)) • v, (-1 : ℝ) • v) :=
    fun v => by simp [excitonCoordinates]
  simp only [leftLaplacian, rightLaplacian, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [second_comp hf, second_comp hf, hl, hr, second_split, second_split]
  have h1 : me⁻¹ * (me / (me + mh)) ^ 2 + mh⁻¹ * (mh / (me + mh)) ^ 2 = (me + mh)⁻¹ := by
    have := hme.ne'
    have := hmh.ne'
    field_simp
  have h2 : me⁻¹ * (me / (me + mh) * 1) + mh⁻¹ * (mh / (me + mh) * -1) = 0 := by
    have := hme.ne'
    have := hmh.ne'
    field_simp
    ring
  have h3 : me⁻¹ * 1 ^ 2 + mh⁻¹ * (-1) ^ 2 = (reducedMass me mh)⁻¹ := by
    have := hme.ne'
    have := hmh.ne'
    rw [reducedMass, inv_div]
    field_simp
    ring
  rw [← h1, ← h3]
  have h4 : me⁻¹ * (me / (me + mh) * 1) = -(mh⁻¹ * (mh / (me + mh) * -1)) :=
    eq_neg_of_add_eq_zero_left h2
  simp only [smul_add, smul_smul, h4]
  module

end PhysicsMath.CondensedMatter.Excitons
