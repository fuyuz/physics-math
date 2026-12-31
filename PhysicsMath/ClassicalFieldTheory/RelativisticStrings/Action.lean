module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The classical relativistic string: the action of Nambu and Gotō

A string sweeps out a surface `X(τ, σ)` in spacetime. Its action is proportional to the area of this
surface, `S = -T ∫∫ √((Ẋ·X')² - Ẋ² X'²) dτ dσ`, with the tension `T` (and `c = 1`). The metric `η`
is any symmetric bilinear form; in spacetime it has the signature `(+, -, …, -)`.

**The action is the input that defines the model.** No experiment has confirmed that there are such
strings; the theorems are about this model.

## Physical assumptions
The action of Nambu and Gotō.

## Main definitions
- `tauDeriv X`, `sigmaDeriv X`: `Ẋ` and `X'`
- `areaDensity η X`: `√((Ẋ·X')² - Ẋ² X'²)`
- `stringAction η T X s`: the action of the part of the surface with parameters in `s`

## Main results
- `areaDensity_comp`: under a change of the parameters the density gets the factor `|det|`
- `stringAction_comp`: **the action does not depend on the parametrization**
- `hasFDerivAt_areaLagrangian`: in the conformal gauge the derivatives of the Lagrangian are `Ẋ`
  and `-X'`, so that the equations of motion are linear

The same action for a string `x(t, σ)` whose first coordinate is the time, with its equations of
motion and its energy, is in `Relativity/CosmicStrings/NambuGoto.lean`.

## Not covered
The first variation of the action for general parameters, the action of Polyakov, the existence of
the conformal gauge for a given surface.

## References
- T. Gotō, *Relativistic Quantum Mechanics of One-Dimensional Mechanical Continuum and Subsidiary
  Condition of Dual Resonance Model*, Prog. Theor. Phys. **46**, 1560 (1971),
  doi 10.1143/PTP.46.1560
- P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic
  string*, Nucl. Phys. B **56**, 109 (1973), doi 10.1016/0550-3213(73)90223-X
-/

@[expose] public noncomputable section

namespace PhysicsMath.ClassicalFieldTheory.RelativisticStrings

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `Ẋ = ∂X/∂τ` at the point `p = (τ, σ)`. -/
def tauDeriv (X : ℝ × ℝ → V) (p : ℝ × ℝ) : V := fderiv ℝ X p (1, 0)

/-- `X' = ∂X/∂σ` at the point `p = (τ, σ)`. -/
def sigmaDeriv (X : ℝ × ℝ → V) (p : ℝ × ℝ) : V := fderiv ℝ X p (0, 1)

/-- The Lagrangian `√((u·w)² - u² w²)` of the tangent vectors `u = Ẋ`, `w = X'`. -/
def areaLagrangian (η : LinearMap.BilinForm ℝ V) (u w : V) : ℝ :=
  √(η u w ^ 2 - η u u * η w w)

/-- The area of the surface per unit of the parameters. -/
def areaDensity (η : LinearMap.BilinForm ℝ V) (X : ℝ × ℝ → V) (p : ℝ × ℝ) : ℝ :=
  areaLagrangian η (tauDeriv X p) (sigmaDeriv X p)

/-- **The action of Nambu and Gotō** of the part of the surface with parameters in `s`, for the
tension `T`. It is the area if the radicand is not negative (the surface is timelike). -/
def stringAction (η : LinearMap.BilinForm ℝ V) (T : ℝ) (X : ℝ × ℝ → V) (s : Set (ℝ × ℝ)) : ℝ :=
  -T * ∫ p in s, areaDensity η X p

/-- The Lagrangian of two linear combinations of tangent vectors gets the absolute value of the
determinant as a factor. -/
theorem areaLagrangian_linear {η : LinearMap.BilinForm ℝ V} (hη : η.IsSymm) (u w : V)
    (a b c d : ℝ) :
    areaLagrangian η (a • u + c • w) (b • u + d • w)
      = |a * d - b * c| * areaLagrangian η u w := by
  have h : η w u = η u w := hη.eq w u
  have e : η (a • u + c • w) (b • u + d • w) ^ 2
      - η (a • u + c • w) (a • u + c • w) * η (b • u + d • w) (b • u + d • w)
      = (a * d - b * c) ^ 2 * (η u w ^ 2 - η u u * η w w) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h]
    ring
  rw [areaLagrangian, areaLagrangian, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private theorem apply_pair (L : ℝ × ℝ →L[ℝ] V) (v : ℝ × ℝ) :
    L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  exact congrArg L (by ext <;> simp)

/-- The determinant of a linear map of the plane. -/
private theorem det_prod (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- **Change of parameters**: if the parameters are changed by `φ`, the density is multiplied by
`|det Dφ|`. -/
theorem areaDensity_comp {η : LinearMap.BilinForm ℝ V} (hη : η.IsSymm) {X : ℝ × ℝ → V}
    {φ : ℝ × ℝ → ℝ × ℝ} {φ' : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p : ℝ × ℝ} (hφ : HasFDerivAt φ φ' p)
    (hX : DifferentiableAt ℝ X (φ p)) :
    areaDensity η (X ∘ φ) p = |φ'.det| * areaDensity η X (φ p) := by
  have d := (hX.hasFDerivAt.comp p hφ).fderiv
  rw [areaDensity, areaDensity, tauDeriv, sigmaDeriv, d, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, apply_pair (fderiv ℝ X (φ p)) (φ' (1, 0)),
    apply_pair (fderiv ℝ X (φ p)) (φ' (0, 1)), areaLagrangian_linear hη, det_prod]
  rfl

/-- **The action does not depend on the parametrization** of the surface: a differentiable change
of parameters `φ` that is injective on `s` gives the same action. -/
theorem stringAction_comp {η : LinearMap.BilinForm ℝ V} (hη : η.IsSymm) (T : ℝ)
    {X : ℝ × ℝ → V} {φ : ℝ × ℝ → ℝ × ℝ} {φ' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hφ : ∀ p ∈ s, HasFDerivAt φ (φ' p) p)
    (inj : Set.InjOn φ s) (hX : ∀ p ∈ s, DifferentiableAt ℝ X (φ p)) :
    stringAction η T (X ∘ φ) s = stringAction η T X (φ '' s) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [stringAction, stringAction, integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun p hp => (hφ p hp).hasFDerivWithinAt) inj]
  refine congrArg _ (setIntegral_congr_fun hs fun p hp => ?_)
  rw [smul_eq_mul]
  exact areaDensity_comp hη (hφ p hp) (hX p hp)

/-- **The conformal gauge**: at tangent vectors with `u·w = 0`, `u² = -w² > 0` the derivative of
the Lagrangian is `(h, k) ↦ u·h - w·k`. So the momenta of the Lagrangian `-T √(…)` along `τ` and
`σ` are `-T Ẋ` and `T X'`, and the Euler-Lagrange equation is `Ẍ = X''`. -/
theorem hasFDerivAt_areaLagrangian [FiniteDimensional ℝ V] {η : LinearMap.BilinForm ℝ V}
    (hη : η.IsSymm) {u w : V} (orth : η u w = 0) (norm : η u u = -η w w) (pos : 0 < η u u) :
    HasFDerivAt (fun q : V × V => areaLagrangian η q.1 q.2)
      ((LinearMap.toContinuousLinearMap (η u)).comp (ContinuousLinearMap.fst ℝ V V)
        - (LinearMap.toContinuousLinearMap (η w)).comp (ContinuousLinearMap.snd ℝ V V))
      (u, w) := by
  set B : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ η) with hB
  have d1 : HasFDerivAt (Prod.fst : V × V → V) (ContinuousLinearMap.fst ℝ V V) (u, w) :=
    hasFDerivAt_fst
  have d2 : HasFDerivAt (Prod.snd : V × V → V) (ContinuousLinearMap.snd ℝ V V) (u, w) :=
    hasFDerivAt_snd
  have bil : ∀ {f g : V × V → V} {f' g' : V × V →L[ℝ] V}, HasFDerivAt f f' (u, w) →
      HasFDerivAt g g' (u, w) → HasFDerivAt (fun q => η (f q) (g q))
        (B.precompR (V × V) (f (u, w)) g' + B.precompL (V × V) f' (g (u, w))) (u, w) :=
    fun hf hg => B.hasFDerivAt_of_bilinear hf hg
  have rad := ((bil d1 d2).pow 2).sub ((bil d1 d1).mul (bil d2 d2))
  have value : η u w ^ 2 - η u u * η w w = η u u ^ 2 := by
    rw [orth, norm]
    ring
  have root : √(η u w ^ 2 - η u u * η w w) = η u u := by rw [value, Real.sqrt_sq pos.le]
  have s := rad.sqrt (show η u w ^ 2 - η u u * η w w ≠ 0 from value ▸ pow_ne_zero 2 pos.ne')
  refine s.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
  have hw : η w w = -η u u := by rw [norm, neg_neg]
  have s1 : η q.1 u = η u q.1 := hη.eq q.1 u
  have s2 : η q.2 w = η w q.2 := hη.eq q.2 w
  have Bv : ∀ x y, B x y = η x y := fun _ _ => rfl
  simp only [orth, smul_apply,
    sub_apply, add_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Bv, smul_eq_mul, LinearMap.coe_toContinuousLinearMap', s1, s2, hw]
  simp only [Pi.sub_apply, Pi.mul_apply, orth, hw]
  rw [show (0 : ℝ) ^ 2 - η u u * -η u u = η u u ^ 2 by ring, Real.sqrt_sq pos.le,
    show 2 - 1 = 1 by rfl, pow_one]
  have p := pos.ne'
  field_simp
  ring

end PhysicsMath.ClassicalFieldTheory.RelativisticStrings
