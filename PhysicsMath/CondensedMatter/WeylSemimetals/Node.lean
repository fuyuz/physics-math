module

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PhysicsMath.CondensedMatter.ChernInsulators.TwoBand
public import PhysicsMath.Mathematics.Radius

/-!
# Weyl points: where two bands of a three-dimensional crystal touch

With two orbitals per cell the Bloch Hamiltonian at the crystal momentum `k ∈ ℝ³` is
`H(k) = d₀(k) + d(k)·σ`. Its energies are `d₀ ± |d|`, so the two bands touch exactly where
`d(k) = 0`. These are three equations for three unknowns, so that such points occur without any
symmetry. A **Weyl point** is a zero `q` of `d` with `det d'(q) ≠ 0`: near it
`H ≈ d₀ + ∑ (d'(q) (k - q))ᵢ σᵢ`, a Weyl Hamiltonian, and `χ = sign det d'(q)` is its
**chirality**. The Hamiltonian `χ v σ·k` with `v > 0` has the chirality `χ`. In two dimensions the
analogous points of graphene are removed by a mass term `σ_z` (`Electrons/Graphene.lean`); in
three dimensions there is no fourth Pauli matrix for it, see `Stability.lean`.

## Physical assumptions
Non-interacting electrons in a given Bloch Hamiltonian with two orbitals per cell. The functions
`d₀` and `d` are inputs that describe the crystal.

## Main definitions
- `weylHamiltonian d₀ d k`: `d₀(k) + d(k)·σ`
- `IsWeylPoint d q`, `chirality d q`

## Main results
- `exists_eigenvector_weylHamiltonian_iff`: **the energies are `d₀ ± |d|`**
- `isWeylPoint_mulVec_zero`, `chirality_mulVec`: the linear node `d = A k` has `χ = sign det A`

## Not covered
Bands with more than two levels, nodes of higher charge (`det d'(q) = 0`).

## References
- H. Weyl, *Elektron und Gravitation. I*, Z. Phys. **56**, 330 (1929)
- N. P. Armitage, E. J. Mele, A. Vishwanath, *Weyl and Dirac semimetals in three-dimensional
  solids*, Rev. Mod. Phys. **90**, 015001 (2018)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals

open Matrix Complex
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators

/-- The two-band Bloch Hamiltonian `H(k) = d₀(k) + d(k)·σ` of a three-dimensional crystal. -/
noncomputable def weylHamiltonian (d₀ : (Fin 3 → ℝ) → ℝ) (d : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (k : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (d₀ k : ℂ) • 1 + pauliVector (d k)

theorem isHermitian_weylHamiltonian (d₀ : (Fin 3 → ℝ) → ℝ) (d : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (k : Fin 3 → ℝ) : (weylHamiltonian d₀ d k).IsHermitian := by
  refine IsHermitian.add ?_ (isHermitian_pauliVector _)
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, conj_ofReal]

/-- **The energies of the two bands are `d₀ ± |d|`.** -/
theorem exists_eigenvector_weylHamiltonian_iff (d₀ : (Fin 3 → ℝ) → ℝ)
    (d : (Fin 3 → ℝ) → Fin 3 → ℝ) (k : Fin 3 → ℝ) (E : ℝ) :
    (∃ x ≠ 0, weylHamiltonian d₀ d k *ᵥ x = (E : ℂ) • x)
      ↔ E = d₀ k + radius (d k) ∨ E = d₀ k - radius (d k) := by
  have h : (∃ x ≠ 0, weylHamiltonian d₀ d k *ᵥ x = (E : ℂ) • x)
      ↔ (weylHamiltonian d₀ d k - (E : ℂ) • 1).det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  have hdet : (weylHamiltonian d₀ d k - (E : ℂ) • 1).det
      = (((d₀ k - E) ^ 2 - radius (d k) ^ 2 : ℝ) : ℂ) := by
    rw [radius_sq, radiusSq, Fin.sum_univ_three, det_fin_two]
    simp only [weylHamiltonian, pauliVector, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, one_apply_eq, one_apply_ne (zero_ne_one (α := Fin 2)),
      one_apply_ne (one_ne_zero (α := Fin 2)), of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, smul_eq_mul]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [h, hdet, ofReal_eq_zero, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h)
  · exact Or.inr (by linear_combination -h)
  · exact Or.inl (by linear_combination -h)
  · exact Or.inr (by linear_combination -h)
  · exact Or.inl (by linear_combination -h)

/-- A **Weyl point** of `d`: a zero with a nonzero Jacobian determinant. The determinant is that of
the derivative, so `d` is differentiable at such a point. -/
structure IsWeylPoint (d : (Fin 3 → ℝ) → Fin 3 → ℝ) (q : Fin 3 → ℝ) : Prop where
  /-- The two bands touch. -/
  zero : d q = 0
  /-- The touching is nondegenerate: `det d'(q) ≠ 0`. -/
  det_ne_zero : (fderiv ℝ d q).det ≠ 0

/-- The **chirality** `χ = sign det d'(q)` of a node. -/
noncomputable def chirality (d : (Fin 3 → ℝ) → Fin 3 → ℝ) (q : Fin 3 → ℝ) : ℝ :=
  ((SignType.sign (fderiv ℝ d q).det : SignType) : ℝ)

theorem IsWeylPoint.differentiableAt {d : (Fin 3 → ℝ) → Fin 3 → ℝ} {q : Fin 3 → ℝ}
    (h : IsWeylPoint d q) : DifferentiableAt ℝ d q := by
  by_contra h'
  refine h.det_ne_zero ?_
  rw [fderiv_zero_of_not_differentiableAt h', ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_zero]
  exact LinearMap.det_zero' (Pi.basisFun ℝ (Fin 3))

/-- The chirality of a Weyl point is `1` or `-1`. -/
theorem IsWeylPoint.chirality_eq {d : (Fin 3 → ℝ) → Fin 3 → ℝ} {q : Fin 3 → ℝ}
    (h : IsWeylPoint d q) : chirality d q = 1 ∨ chirality d q = -1 := by
  rcases lt_or_gt_of_ne h.det_ne_zero with h0 | h0
  · exact Or.inr (by rw [chirality, sign_neg h0, SignType.coe_neg_one])
  · exact Or.inl (by rw [chirality, sign_pos h0, SignType.coe_one])

/-! ### The linear node -/

theorem hasFDerivAt_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) :
    HasFDerivAt (fun k => A *ᵥ k) (LinearMap.toContinuousLinearMap A.toLin') q := by
  have h := (LinearMap.toContinuousLinearMap A.toLin').hasFDerivAt (x := q)
  refine h.congr_of_eventuallyEq (.of_forall fun x => ?_)
  rw [LinearMap.coe_toContinuousLinearMap', toLin'_apply', mulVecLin_apply]

theorem det_fderiv_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) :
    (fderiv ℝ (fun k => A *ᵥ k) q).det = A.det := by
  rw [(hasFDerivAt_mulVec A q).fderiv, ContinuousLinearMap.det,
    LinearMap.coe_toContinuousLinearMap, toLin'_apply', det_mulVecLin]

/-- The chirality of the node of `d(k) = A k` is the sign of `det A`. -/
theorem chirality_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) :
    chirality (fun k => A *ᵥ k) q = ((SignType.sign A.det : SignType) : ℝ) := by
  rw [chirality, det_fderiv_mulVec]

/-- `d(k) = A k` with `det A ≠ 0` has a Weyl point at `k = 0`. -/
theorem isWeylPoint_mulVec_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    IsWeylPoint (fun k => A *ᵥ k) 0 :=
  ⟨mulVec_zero A, by rwa [det_fderiv_mulVec]⟩

end PhysicsMath.CondensedMatter.WeylSemimetals
