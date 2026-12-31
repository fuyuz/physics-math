module

public import PhysicsMath.ClassicalFieldTheory.RelativisticStrings.Action
public import PhysicsMath.Mathematics.PlaneDerivatives
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# The string in the conformal gauge

In the parameters in which `Ẋ·X' = 0` and `Ẋ² + X'² = 0` the equation of motion of the string of
Nambu and Gotō is the wave equation `Ẍ = X''` (see `hasFDerivAt_areaLagrangian` for the momenta).
A string with free ends has `X' = 0` at its ends. Then its momentum and angular momentum are
constant, and its ends move at the speed of light.

## Physical assumptions
The action of Nambu and Gotō, in the form of the equations in the conformal gauge. That a given
surface has such parameters is not shown here.

## Main definitions
- `IsConformalString η X`: `Ẍ = X''` and `(Ẋ ± X')² = 0`
- `HasFreeEnds ℓ X`: `X' = 0` at `σ = 0, ℓ`
- `momentum T ℓ X τ = T ∫₀^ℓ Ẋ dσ`
- `angularMomentum T ℓ X f g τ = T ∫₀^ℓ (f(X) g(Ẋ) - g(X) f(Ẋ)) dσ` for two coordinates `f`, `g`

## Main results
- `IsConformalString.areaDensity_eq`: the density of the action
- `momentum_eq`, `angularMomentum_eq`: **conservation**
- `speed_of_end`: **the ends move at the speed of light**, `Ẋ² = 0`

An example is the rotating rod of `RotatingRod.lean`.

## Not covered
Closed strings, the light cone gauge, the existence of solutions with given initial data.

## References
- P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic
  string*, Nucl. Phys. B **56**, 109 (1973), doi 10.1016/0550-3213(73)90223-X
- T. Gotō, *Relativistic Quantum Mechanics of One-Dimensional Mechanical Continuum and Subsidiary
  Condition of Dual Resonance Model*, Prog. Theor. Phys. **46**, 1560 (1971),
  doi 10.1143/PTP.46.1560
-/

@[expose] public noncomputable section

namespace PhysicsMath.ClassicalFieldTheory.RelativisticStrings

open MeasureTheory PhysicsMath.Mathematics

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {η : LinearMap.BilinForm ℝ V} {X : ℝ × ℝ → V} {T ℓ : ℝ}

/-- A **string in the conformal gauge**: a twice continuously differentiable surface with
`Ẍ = X''` whose tangent vectors satisfy `(Ẋ + X')² = 0` and `(Ẋ - X')² = 0`. -/
structure IsConformalString (η : LinearMap.BilinForm ℝ V) (X : ℝ × ℝ → V) : Prop where
  smooth : ContDiff ℝ 2 X
  wave : ∀ p, tauDeriv (tauDeriv X) p = sigmaDeriv (sigmaDeriv X) p
  constraint_add : ∀ p, η (tauDeriv X p + sigmaDeriv X p) (tauDeriv X p + sigmaDeriv X p) = 0
  constraint_sub : ∀ p, η (tauDeriv X p - sigmaDeriv X p) (tauDeriv X p - sigmaDeriv X p) = 0

/-- **Free ends**: `X' = 0` at `σ = 0` and at `σ = ℓ`. -/
structure HasFreeEnds (ℓ : ℝ) (X : ℝ × ℝ → V) : Prop where
  left : ∀ τ, sigmaDeriv X (τ, 0) = 0
  right : ∀ τ, sigmaDeriv X (τ, ℓ) = 0

/-- The momentum `T ∫₀^ℓ Ẋ dσ`. -/
def momentum (T ℓ : ℝ) (X : ℝ × ℝ → V) (τ : ℝ) : V := T • ∫ σ in (0 : ℝ)..ℓ, tauDeriv X (τ, σ)

/-- The angular momentum in the plane of the coordinates `f` and `g`. -/
def angularMomentum (T ℓ : ℝ) (X : ℝ × ℝ → V) (f g : V →L[ℝ] ℝ) (τ : ℝ) : ℝ :=
  T * ∫ σ in (0 : ℝ)..ℓ,
    (f (X (τ, σ)) * g (tauDeriv X (τ, σ)) - g (X (τ, σ)) * f (tauDeriv X (τ, σ)))

/-- `Ẋ·X' = 0` and `Ẋ² = -X'²`. -/
theorem IsConformalString.orthogonal (h : IsConformalString η X) (hη : η.IsSymm) (p : ℝ × ℝ) :
    η (tauDeriv X p) (sigmaDeriv X p) = 0 ∧
      η (tauDeriv X p) (tauDeriv X p) = -η (sigmaDeriv X p) (sigmaDeriv X p) := by
  have a := h.constraint_add p
  have s := h.constraint_sub p
  have c : η (sigmaDeriv X p) (tauDeriv X p) = η (tauDeriv X p) (sigmaDeriv X p) := hη.eq _ _
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at a s
  exact ⟨by linear_combination (a - s) / 4 - c / 2, by linear_combination (a + s) / 2⟩

/-- In the conformal gauge the density of the action is `|Ẋ²|`. -/
theorem IsConformalString.areaDensity_eq (h : IsConformalString η X) (hη : η.IsSymm)
    (p : ℝ × ℝ) : areaDensity η X p = |η (tauDeriv X p) (tauDeriv X p)| := by
  obtain ⟨o, n⟩ := h.orthogonal hη p
  have m : η (sigmaDeriv X p) (sigmaDeriv X p) = -η (tauDeriv X p) (tauDeriv X p) := by
    rw [n, neg_neg]
  rw [areaDensity, areaLagrangian, o, m, ← Real.sqrt_sq_eq_abs]
  congr 1
  ring

/-! ### Conservation laws -/

private theorem contDiff_tauDeriv (h : ContDiff ℝ 2 X) : ContDiff ℝ 1 (tauDeriv X) :=
  (h.fderiv_right (m := 1) one_add_one_eq_two.le).clm_apply contDiff_const

private theorem contDiff_sigmaDeriv (h : ContDiff ℝ 2 X) : ContDiff ℝ 1 (sigmaDeriv X) :=
  (h.fderiv_right (m := 1) one_add_one_eq_two.le).clm_apply contDiff_const

private theorem hasDerivAt_tau {Y : ℝ × ℝ → V} (h : ContDiff ℝ 1 Y) (τ σ : ℝ) :
    HasDerivAt (fun s => Y (s, σ)) (tauDeriv Y (τ, σ)) τ :=
  ((h.differentiable one_ne_zero) (τ, σ)).hasFDerivAt.comp_hasDerivAt
    (f := fun s => (s, σ)) τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ σ))

private theorem hasDerivAt_sigma {Y : ℝ × ℝ → V} (h : ContDiff ℝ 1 Y) (τ σ : ℝ) :
    HasDerivAt (fun s => Y (τ, s)) (sigmaDeriv Y (τ, σ)) σ :=
  ((h.differentiable one_ne_zero) (τ, σ)).hasFDerivAt.comp_hasDerivAt
    (f := fun s => (τ, s)) σ ((hasDerivAt_const σ τ).prodMk (hasDerivAt_id σ))

private theorem continuous_fderiv_apply {Y : ℝ × ℝ → V} (h : ContDiff ℝ 1 Y) (v : ℝ × ℝ) :
    Continuous fun p => fderiv ℝ Y p v :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- **The momentum of a string with free ends is conserved.** -/
theorem momentum_eq [CompleteSpace V] (h : IsConformalString η X) (e : HasFreeEnds ℓ X)
    (τ τ' : ℝ) : momentum T ℓ X τ = momentum T ℓ X τ' := by
  have dX := contDiff_tauDeriv h.smooth
  have d : ∀ τ, HasDerivAt (fun τ => ∫ σ in (0 : ℝ)..ℓ, tauDeriv X (τ, σ)) 0 τ := fun τ => by
    refine (hasDerivAt_intervalIntegral_of_continuous
      (F := fun s σ => tauDeriv X (s, σ)) (F' := fun s σ => tauDeriv (tauDeriv X) (s, σ))
      (fun s => dX.continuous.comp (Continuous.prodMk_right s))
      (continuous_fderiv_apply dX _) (hasDerivAt_tau dX) τ).congr_deriv ?_
    have dS := contDiff_sigmaDeriv h.smooth
    rw [intervalIntegral.integral_congr (g := fun σ => sigmaDeriv (sigmaDeriv X) (τ, σ))
      (fun σ _ => h.wave (τ, σ)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun σ _ => hasDerivAt_sigma dS τ σ)
        (((continuous_fderiv_apply dS _).comp (Continuous.prodMk_right τ)).intervalIntegrable
          _ _), e.right, e.left, sub_self]
  rw [momentum, momentum]
  exact congrArg _ (is_const_of_deriv_eq_zero (fun τ => (d τ).differentiableAt)
    (fun τ => (d τ).deriv) τ τ')

/-- **The angular momentum of a string with free ends is conserved.** -/
theorem angularMomentum_eq (h : IsConformalString η X) (e : HasFreeEnds ℓ X)
    (f g : V →L[ℝ] ℝ) (τ τ' : ℝ) :
    angularMomentum T ℓ X f g τ = angularMomentum T ℓ X f g τ' := by
  have dX := contDiff_tauDeriv h.smooth
  have dS := contDiff_sigmaDeriv h.smooth
  have X1 : ContDiff ℝ 1 X := h.smooth.of_le one_le_two
  -- the density of the angular momentum and its flux
  let ρ : ℝ → ℝ → ℝ := fun τ σ =>
    f (X (τ, σ)) * g (tauDeriv X (τ, σ)) - g (X (τ, σ)) * f (tauDeriv X (τ, σ))
  let ρ' : ℝ → ℝ → ℝ := fun τ σ =>
    f (X (τ, σ)) * g (tauDeriv (tauDeriv X) (τ, σ))
      - g (X (τ, σ)) * f (tauDeriv (tauDeriv X) (τ, σ))
  let j : ℝ → ℝ → ℝ := fun τ σ =>
    f (X (τ, σ)) * g (sigmaDeriv X (τ, σ)) - g (X (τ, σ)) * f (sigmaDeriv X (τ, σ))
  have cX : Continuous fun p : ℝ × ℝ => X p := h.smooth.continuous
  have c2 : Continuous fun p => tauDeriv (tauDeriv X) p := continuous_fderiv_apply dX _
  have cρ : ∀ s, Continuous (ρ s) := fun s => by
    have a := cX.comp (Continuous.prodMk_right s)
    have b := dX.continuous.comp (Continuous.prodMk_right s)
    exact ((f.continuous.comp a).mul (g.continuous.comp b)).sub
      ((g.continuous.comp a).mul (f.continuous.comp b))
  have cρ' : Continuous (Function.uncurry ρ') :=
    ((f.continuous.comp cX).mul (g.continuous.comp c2)).sub
      ((g.continuous.comp cX).mul (f.continuous.comp c2))
  have dρ : ∀ τ σ, HasDerivAt (fun s => ρ s σ) (ρ' τ σ) τ := fun τ σ => by
    have a := hasDerivAt_tau X1 τ σ
    have b := hasDerivAt_tau dX τ σ
    have fa := f.hasFDerivAt.comp_hasDerivAt τ a
    have ga := g.hasFDerivAt.comp_hasDerivAt τ a
    have fb := f.hasFDerivAt.comp_hasDerivAt τ b
    have gb := g.hasFDerivAt.comp_hasDerivAt τ b
    refine ((fa.mul gb).sub (ga.mul fb)).congr_deriv ?_
    simp only [ρ', Function.comp_apply]
    ring
  have dj : ∀ τ σ, HasDerivAt (fun s => j τ s) (ρ' τ σ) σ := fun τ σ => by
    have a := hasDerivAt_sigma X1 τ σ
    have b := hasDerivAt_sigma dS τ σ
    have fa := f.hasFDerivAt.comp_hasDerivAt σ a
    have ga := g.hasFDerivAt.comp_hasDerivAt σ a
    have fb := f.hasFDerivAt.comp_hasDerivAt σ b
    have gb := g.hasFDerivAt.comp_hasDerivAt σ b
    refine ((fa.mul gb).sub (ga.mul fb)).congr_deriv ?_
    simp only [ρ', h.wave, Function.comp_apply]
    ring
  have d : ∀ τ, HasDerivAt (fun τ => ∫ σ in (0 : ℝ)..ℓ, ρ τ σ) 0 τ := fun τ => by
    refine (hasDerivAt_intervalIntegral_of_continuous cρ cρ' dρ τ).congr_deriv ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => dj τ σ)
      ((cρ'.comp (Continuous.prodMk_right τ)).intervalIntegrable _ _)]
    simp [j, e.left, e.right]
  change T * ∫ σ in (0 : ℝ)..ℓ, ρ τ σ = T * ∫ σ in (0 : ℝ)..ℓ, ρ τ' σ
  exact congrArg _ (is_const_of_deriv_eq_zero (fun τ => (d τ).differentiableAt)
    (fun τ => (d τ).deriv) τ τ')

/-- **The ends move at the speed of light**: where `X' = 0` the velocity `Ẋ` is a null vector. -/
theorem speed_of_end (h : IsConformalString η X) {p : ℝ × ℝ} (e : sigmaDeriv X p = 0) :
    η (tauDeriv X p) (tauDeriv X p) = 0 := by
  have := h.constraint_add p
  rwa [e, add_zero] at this

end PhysicsMath.ClassicalFieldTheory.RelativisticStrings
