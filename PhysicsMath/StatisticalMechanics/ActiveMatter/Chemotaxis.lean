module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhysicsMath.Mathematics.PlaneKernel

/-!
# Aggregation by chemotaxis (Keller and Segel)

Cells of density `ρ` diffuse and drift up the gradient of a chemical `c` that they produce,
`∂ₜρ = Δρ - χ ∇·(ρ ∇c)`.

* **Linear instability.** With `-Δc + κ² c = ρ` the uniform state `ρ₀` is unstable against a wave
  of wave number `q ≠ 0` exactly if `χ ρ₀ > q² + κ²`.
* **Blow up in the plane.** With `-Δc = ρ`, for solutions that decay fast enough,
  `d/dt ∫ |x|² ρ = 4M (1 - χM/(8π))`, where `M` is the mass. So no such solution exists for all
  times if `χ M > 8π`.

## Physical assumptions
The Keller–Segel equations are the description of the cells and the chemical (inputs). The
chemical adjusts at once. In the plane its gradient is that of Newton's potential,
`∇c(x) = -(1/2π) ∫ (x - y)/|x - y|² ρ(y) dy`, which selects a solution of `-Δc = ρ`.

"Decay fast enough" means (`IsDecayingKellerSegel`): the integrals of `ρ`, `|x|² ρ`, the fluxes
and their derivatives that occur converge absolutely, so does the double integral of the
interaction, and the time derivative of the mass and of the second moment can be
taken under the integral. No existence of solutions is proved here.

Not covered: existence of solutions in time, in particular below the critical mass. That there
are densities with every positive mass that decay fast enough at one time is shown in
`ChemotaxisDensities.lean`.

## Main definitions
- `IsKellerSegelWave`, `chemicalGradient`, `IsDecayingKellerSegel`

## Main results
- `hasDerivAt_linearized_chemotaxis`
- `exists_growing_wave_iff`
- `IsDecayingKellerSegel.hasDerivWithinAt_secondMoment`
- `not_isDecayingKellerSegel`

## References
- E. F. Keller, L. A. Segel, *Initiation of slime mold aggregation viewed as an instability*,
  J. Theor. Biol. **26**, 399 (1970)
-/

@[expose] public section

open Real MeasureTheory Set

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open Mathematics

variable {χ κ ρ₀ q : ℝ}

/-! ### Linear instability -/

/-- **The linearization about the uniform state** in one direction: at `ρ₀ + ε δ`,
`c₀ + ε φ` the derivative in `ε` at `0` of `ρ'' - χ (ρ c')'` is `δ'' - χ ρ₀ φ''`. -/
theorem hasDerivAt_linearized_chemotaxis {δ φ : ℝ → ℝ} (hδ : ContDiff ℝ 2 δ)
    (hφ : ContDiff ℝ 2 φ) (c₀ x : ℝ) :
    HasDerivAt (fun ε => deriv (deriv fun y => ρ₀ + ε * δ y) x
        - χ * deriv (fun y => (ρ₀ + ε * δ y) * deriv (fun z => c₀ + ε * φ z) y) x)
      (deriv (deriv δ) x - χ * ρ₀ * deriv (deriv φ) x) 0 := by
  have hd : ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → ∀ y, HasDerivAt f (deriv f y) y := fun f hf y =>
    (hf.differentiable two_ne_zero y).hasDerivAt
  have hdd : ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    fun f hf => (hf.differentiable_deriv_two x).hasDerivAt
  have h1 : ∀ ε, deriv (deriv fun y => ρ₀ + ε * δ y) x = ε * deriv (deriv δ) x := fun ε => by
    have : (deriv fun y => ρ₀ + ε * δ y) = fun y => ε * deriv δ y := funext fun y =>
      (((hd δ hδ y).const_mul ε).const_add ρ₀).deriv
    rw [this, ((hdd δ hδ).const_mul ε).deriv]
  have h2 : ∀ ε, deriv (fun y => (ρ₀ + ε * δ y) * deriv (fun z => c₀ + ε * φ z) y) x
      = ε * (ρ₀ * deriv (deriv φ) x)
        + ε ^ 2 * (deriv δ x * deriv φ x + δ x * deriv (deriv φ) x) := fun ε => by
    have : (fun y => (ρ₀ + ε * δ y) * deriv (fun z => c₀ + ε * φ z) y)
        = fun y => (ρ₀ + ε * δ y) * (ε * deriv φ y) := funext fun y => by
      rw [(((hd φ hφ y).const_mul ε).const_add c₀).deriv]
    rw [this]
    refine ((((hd δ hδ x).const_mul ε).const_add ρ₀).mul
      ((hdd φ hφ).const_mul ε)).deriv.trans ?_
    ring
  simp only [h1, h2]
  refine (((hasDerivAt_id' (0 : ℝ)).mul_const _).sub
    ((((hasDerivAt_id' (0 : ℝ)).mul_const _).add
      (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const _)).const_mul χ)).congr_deriv ?_
  ring

/-- **A solution of the linearized equations**: `∂ₜδ = ∂ₓ²δ - χ ρ₀ ∂ₓ²φ` and
`-∂ₓ²φ + κ² φ = δ`. -/
structure IsKellerSegelWave (χ ρ₀ κ : ℝ) (δ φ : ℝ → ℝ → ℝ) : Prop where
  smooth_density : ∀ t, ContDiff ℝ 2 (δ t)
  smooth_chemical : ∀ t, ContDiff ℝ 2 (φ t)
  density : ∀ t x, HasDerivAt (fun s => δ s x)
    (deriv (deriv (δ t)) x - χ * ρ₀ * deriv (deriv (φ t)) x) t
  chemical : ∀ t x, -deriv (deriv (φ t)) x + κ ^ 2 * φ t x = δ t x

private theorem deriv_deriv_cos (a q x : ℝ) :
    deriv (deriv fun y => a * cos (q * y)) x = -(q ^ 2) * (a * cos (q * x)) := by
  have h1 : (deriv fun y => a * cos (q * y)) = fun y => a * (-sin (q * y) * q) := by
    funext y
    exact ((((hasDerivAt_id' y).const_mul q).cos).const_mul a).congr_deriv
      (by simp only [mul_one]) |>.deriv
  have h2 : HasDerivAt (fun y => a * (-sin (q * y) * q)) (a * (-(cos (q * x) * q) * q)) x := by
    have := ((((hasDerivAt_id' x).const_mul q).sin).neg.mul_const q).const_mul a
    simpa only [mul_one, Pi.neg_apply] using this
  rw [h1, h2.deriv]
  ring

/-- **The instability**: a wave `δ = e^{λt} cos(q x)`, with a chemical `φ` proportional to it,
grows (`λ > 0`) for some `λ` exactly if `χ ρ₀ > q² + κ²`. -/
theorem exists_growing_wave_iff (hq : q ≠ 0) :
    (∃ lam a : ℝ, 0 < lam ∧ IsKellerSegelWave χ ρ₀ κ (fun t x => exp (lam * t) * cos (q * x))
        fun t x => a * exp (lam * t) * cos (q * x))
      ↔ q ^ 2 + κ ^ 2 < χ * ρ₀ := by
  have hs : 0 < q ^ 2 + κ ^ 2 :=
    add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  have hq2 : 0 < q ^ 2 := by positivity
  have ht : ∀ lam c t : ℝ, HasDerivAt (fun s => exp (lam * s) * c)
      (exp (lam * t) * lam * c) t := fun lam c t => by
    simpa using (((hasDerivAt_id t).const_mul lam).exp).mul_const c
  -- what the two equations say about `λ` and `a`
  have key : ∀ lam a : ℝ, IsKellerSegelWave χ ρ₀ κ (fun t x => exp (lam * t) * cos (q * x))
        (fun t x => a * exp (lam * t) * cos (q * x))
      ↔ a * (q ^ 2 + κ ^ 2) = 1 ∧ lam = q ^ 2 * (χ * ρ₀ * a - 1) := by
    intro lam a
    constructor
    · intro h
      have h1 := h.chemical 0 0
      have h2 := (h.density 0 0).unique (ht lam (cos (q * 0)) 0)
      rw [deriv_deriv_cos] at h1
      rw [deriv_deriv_cos, deriv_deriv_cos] at h2
      simp only [mul_zero, exp_zero, cos_zero, mul_one, one_mul] at h1 h2
      exact ⟨by linear_combination h1, by linear_combination -h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun _ => by fun_prop, fun _ => by fun_prop,
        fun t x => (ht lam (cos (q * x)) t).congr_deriv ?_, fun t x => ?_⟩
      · rw [deriv_deriv_cos, deriv_deriv_cos, h2]
        ring
      · rw [deriv_deriv_cos]
        linear_combination (exp (lam * t) * cos (q * x)) * h1
  simp only [key]
  constructor
  · rintro ⟨lam, a, hlam, ha, hl⟩
    rw [hl, mul_pos_iff_of_pos_left hq2, sub_pos] at hlam
    have := mul_lt_mul_of_pos_right hlam hs
    rwa [one_mul, mul_assoc, ha, mul_one] at this
  · intro h
    refine ⟨_, (q ^ 2 + κ ^ 2)⁻¹, mul_pos hq2 (sub_pos.2 ?_), inv_mul_cancel₀ hs.ne', rfl⟩
    rwa [← div_eq_mul_inv, one_lt_div hs]

/-! ### The second moment in the plane -/

/-- `|x|²` in the plane. -/
def sqRadius (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

/-- The gradient of the chemical with `-Δc = ρ` in the plane,
`∇c(x) = -(1/2π) ∫ (x - y)/|x - y|² ρ(y) dy`. -/
noncomputable def chemicalGradient (ρ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-(1 / (2 * π)) * ∫ y, (x.1 - y.1) / sqRadius (x - y) * ρ y,
    -(1 / (2 * π)) * ∫ y, (x.2 - y.2) / sqRadius (x - y) * ρ y)

/-- The first component `∂₁ρ - χ ρ ∂₁c` of the (negative) flux. -/
noncomputable def chemotacticFlux₁ (χ : ℝ) (ρ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ ρ x (1, 0) - χ * ρ x * (chemicalGradient ρ x).1

/-- The second component `∂₂ρ - χ ρ ∂₂c` of the (negative) flux. -/
noncomputable def chemotacticFlux₂ (χ : ℝ) (ρ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ ρ x (0, 1) - χ * ρ x * (chemicalGradient ρ x).2

/-- The right-hand side `Δρ - χ ∇·(ρ ∇c)` of the equation. -/
noncomputable def kellerSegelRHS (χ : ℝ) (ρ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ (chemotacticFlux₁ χ ρ) x (1, 0) + fderiv ℝ (chemotacticFlux₂ χ ρ) x (0, 1)

/-- What "the density decays fast enough" means at one time. -/
structure IsDecayingDensity (χ : ℝ) (ρ : ℝ × ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  differentiable : Differentiable ℝ ρ
  differentiable_flux₁ : Differentiable ℝ (chemotacticFlux₁ χ ρ)
  differentiable_flux₂ : Differentiable ℝ (chemotacticFlux₂ χ ρ)
  integrable_moment : Integrable fun x => sqRadius x * ρ x
  integrable_grad₁ : Integrable fun x => x.1 * fderiv ℝ ρ x (1, 0)
  integrable_grad₂ : Integrable fun x => x.2 * fderiv ℝ ρ x (0, 1)
  integrable_moment_flux₁ : Integrable fun x => sqRadius x * chemotacticFlux₁ χ ρ x
  integrable_moment_flux₂ : Integrable fun x => sqRadius x * chemotacticFlux₂ χ ρ x
  integrable_div₁ : Integrable fun x => fderiv ℝ (chemotacticFlux₁ χ ρ) x (1, 0)
  integrable_div₂ : Integrable fun x => fderiv ℝ (chemotacticFlux₂ χ ρ) x (0, 1)
  integrable_moment_div₁ :
    Integrable fun x => sqRadius x * fderiv ℝ (chemotacticFlux₁ χ ρ) x (1, 0)
  integrable_moment_div₂ :
    Integrable fun x => sqRadius x * fderiv ℝ (chemotacticFlux₂ χ ρ) x (0, 1)
  /-- The double integral of the interaction converges. -/
  integrable_interaction : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      ρ z.1 * ρ z.2 * ((z.1.1 * (z.1.1 - z.2.1) + z.1.2 * (z.1.2 - z.2.2))
        / sqRadius (z.1 - z.2)))
    (volume.prod volume)

/-- **A decaying solution of the Keller–Segel equations** in the plane for all times `t ≥ 0`. -/
structure IsDecayingKellerSegel (χ : ℝ) (ρ : ℝ → ℝ × ℝ → ℝ) : Prop where
  decaying : ∀ t, 0 ≤ t → IsDecayingDensity χ (ρ t)
  equation : ∀ t, 0 ≤ t → ∀ x,
    HasDerivWithinAt (fun s => ρ s x) (kellerSegelRHS χ (ρ t) x) (Ici 0) t
  /-- The time derivative of the mass can be taken under the integral. -/
  mass : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => ∫ x, ρ s x)
    (∫ x, kellerSegelRHS χ (ρ t) x) (Ici 0) t
  /-- The time derivative of the second moment can be taken under the integral. -/
  moment : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => ∫ x, sqRadius x * ρ s x)
    (∫ x, sqRadius x * kellerSegelRHS χ (ρ t) x) (Ici 0) t

variable {ρ : ℝ × ℝ → ℝ}

private instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume.prod volume : Measure (ℝ × ℝ)).IsAddHaarMeasure)

private instance : NullSingletonClass (volume : Measure (ℝ × ℝ)) :=
  inferInstanceAs (NullSingletonClass (volume.prod volume : Measure (ℝ × ℝ)))

/-! #### Integrals that converge by the second moment -/

private theorem abs_fst_le_one_add (x : ℝ × ℝ) : |x.1| ≤ 1 + (x.1 ^ 2 + x.2 ^ 2) := by
  nlinarith [sq_nonneg (|x.1| - 1), sq_abs x.1, sq_nonneg x.2, abs_nonneg x.1]

private theorem abs_snd_le_one_add (x : ℝ × ℝ) : |x.2| ≤ 1 + (x.1 ^ 2 + x.2 ^ 2) := by
  nlinarith [sq_nonneg (|x.2| - 1), sq_abs x.2, sq_nonneg x.1, abs_nonneg x.2]

namespace IsDecayingDensity

/-- The mass is finite. -/
theorem integrable (h : IsDecayingDensity χ ρ) : Integrable ρ :=
  integrable_of_integrable_sq_mul h.differentiable.continuous h.integrable_moment

/-- The first moment in the first coordinate converges. -/
theorem integrable_first₁ (h : IsDecayingDensity χ ρ) : Integrable fun x => x.1 * ρ x :=
  integrable_mul_of_abs_le_one_add_sq continuous_fst abs_fst_le_one_add
    h.differentiable.continuous h.integrable_moment

/-- The first moment in the second coordinate converges. -/
theorem integrable_first₂ (h : IsDecayingDensity χ ρ) : Integrable fun x => x.2 * ρ x :=
  integrable_mul_of_abs_le_one_add_sq continuous_snd abs_snd_le_one_add
    h.differentiable.continuous h.integrable_moment

/-- The first component of the flux is integrable. -/
theorem integrable_flux₁ (h : IsDecayingDensity χ ρ) : Integrable (chemotacticFlux₁ χ ρ) :=
  integrable_of_integrable_sq_mul h.differentiable_flux₁.continuous h.integrable_moment_flux₁

/-- The second component of the flux is integrable. -/
theorem integrable_flux₂ (h : IsDecayingDensity χ ρ) : Integrable (chemotacticFlux₂ χ ρ) :=
  integrable_of_integrable_sq_mul h.differentiable_flux₂.continuous h.integrable_moment_flux₂

/-- The first moment of the first component of the flux converges. -/
theorem integrable_mul_flux₁ (h : IsDecayingDensity χ ρ) :
    Integrable fun x => x.1 * chemotacticFlux₁ χ ρ x :=
  integrable_mul_of_abs_le_one_add_sq continuous_fst abs_fst_le_one_add
    h.differentiable_flux₁.continuous h.integrable_moment_flux₁

/-- The first moment of the second component of the flux converges. -/
theorem integrable_mul_flux₂ (h : IsDecayingDensity χ ρ) :
    Integrable fun x => x.2 * chemotacticFlux₂ χ ρ x :=
  integrable_mul_of_abs_le_one_add_sq continuous_snd abs_snd_le_one_add
    h.differentiable_flux₂.continuous h.integrable_moment_flux₂

/-- Newton's integral for the first component of the gradient converges. -/
theorem integrable_newton₁ (h : IsDecayingDensity χ ρ) (x : ℝ × ℝ) :
    Integrable fun y => (x.1 - y.1) / sqRadius (x - y) * ρ y :=
  integrable_fst_div_sq_sub_mul h.differentiable.continuous h.integrable x

/-- Newton's integral for the second component of the gradient converges. -/
theorem integrable_newton₂ (h : IsDecayingDensity χ ρ) (x : ℝ × ℝ) :
    Integrable fun y => (x.2 - y.2) / sqRadius (x - y) * ρ y :=
  integrable_snd_div_sq_sub_mul h.differentiable.continuous h.integrable x

end IsDecayingDensity

private theorem integral_fderiv_eq_zero {g : ℝ × ℝ → ℝ} {v : ℝ × ℝ} (hg : Differentiable ℝ g)
    (hi : Integrable g) (hi' : Integrable fun x => fderiv ℝ g x v) :
    ∫ x, fderiv ℝ g x v = 0 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (f := fun _ : ℝ × ℝ => 1)
    (g := g) (v := v) (μ := volume) (by simp) (by simpa using hi') (by simpa using hi)
    (fun _ _ => differentiableAt_const _) fun x _ => hg x
  simpa using this

/-- The mass does not change: the right-hand side integrates to `0`. -/
private theorem integral_rhs (h : IsDecayingDensity χ ρ) : ∫ x, kellerSegelRHS χ ρ x = 0 := by
  unfold kellerSegelRHS
  rw [integral_add h.integrable_div₁ h.integrable_div₂,
    integral_fderiv_eq_zero h.differentiable_flux₁ h.integrable_flux₁ h.integrable_div₁,
    integral_fderiv_eq_zero h.differentiable_flux₂ h.integrable_flux₂ h.integrable_div₂,
    add_zero]

private theorem fderiv_sqRadius (x : ℝ × ℝ) :
    fderiv ℝ sqRadius x (1, 0) = 2 * x.1 ∧ fderiv ℝ sqRadius x (0, 1) = 2 * x.2 := by
  have h : HasFDerivAt sqRadius _ x :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2)
  rw [h.fderiv]
  simp

private theorem differentiable_sqRadius : Differentiable ℝ sqRadius := by
  unfold sqRadius
  fun_prop

/-- The integral of `|x|²` times a divergence. -/
private theorem integral_sqRadius_mul_fderiv {g : ℝ × ℝ → ℝ} {v : ℝ × ℝ} {w : ℝ × ℝ → ℝ}
    (hw : ∀ x, fderiv ℝ sqRadius x v = 2 * w x) (hg : Differentiable ℝ g)
    (h1 : Integrable fun x => w x * g x) (h2 : Integrable fun x => sqRadius x * fderiv ℝ g x v)
    (h3 : Integrable fun x => sqRadius x * g x) :
    ∫ x, sqRadius x * fderiv ℝ g x v = -(2 * ∫ x, w x * g x) := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (f := sqRadius)
    (g := g) (v := v) (μ := volume) (by
      simp only [hw, mul_assoc]
      exact h1.const_mul 2) h2 h3
    (fun x _ => differentiable_sqRadius x) fun x _ => hg x
  rw [this, ← integral_const_mul]
  simp only [hw, mul_assoc]

/-- `∫ x·∇ρ = -2 M`, one component. -/
private theorem integral_coord_mul_fderiv {v : ℝ × ℝ} {w : ℝ × ℝ → ℝ} (hwd : Differentiable ℝ w)
    (hw : ∀ x, fderiv ℝ w x v = 1) (hρ : Differentiable ℝ ρ) (h0 : Integrable ρ)
    (h1 : Integrable fun x => w x * fderiv ℝ ρ x v) (h2 : Integrable fun x => w x * ρ x) :
    ∫ x, w x * fderiv ℝ ρ x v = -∫ x, ρ x := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (f := w) (g := ρ)
    (v := v) (μ := volume) (by simpa [hw] using h0) h1 h2
    (fun x _ => hwd x) fun x _ => hρ x
  simpa [hw] using this

/-- **The interaction** `∫ ρ x·∇c = -M²/(4π)`: symmetrizing in the two points. -/
private theorem integral_interaction (h : IsDecayingDensity χ ρ) :
    ∫ x, ρ x * (x.1 * (chemicalGradient ρ x).1 + x.2 * (chemicalGradient ρ x).2)
      = -((∫ x, ρ x) ^ 2) / (4 * π) := by
  set F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => ρ z.1 * ρ z.2
    * ((z.1.1 * (z.1.1 - z.2.1) + z.1.2 * (z.1.2 - z.2.2)) / sqRadius (z.1 - z.2)) with hF
  have hFi : Integrable F (volume.prod volume) := h.integrable_interaction
  have hinner : ∀ x, ρ x * (x.1 * (chemicalGradient ρ x).1 + x.2 * (chemicalGradient ρ x).2)
      = -(1 / (2 * π)) * ∫ y, F (x, y) := fun x => by
    have e : ∀ y, F (x, y) = ρ x * x.1 * ((x.1 - y.1) / sqRadius (x - y) * ρ y)
        + ρ x * x.2 * ((x.2 - y.2) / sqRadius (x - y) * ρ y) := fun y => by
      simp only [hF]
      ring
    simp only [e]
    rw [integral_add ((h.integrable_newton₁ x).const_mul _)
      ((h.integrable_newton₂ x).const_mul _), integral_const_mul, integral_const_mul]
    simp only [chemicalGradient]
    ring
  -- off the diagonal the two orderings of the points add up to the product of the densities
  have hdiag : ∀ᵐ z : (ℝ × ℝ) × (ℝ × ℝ) ∂volume.prod volume, z.1 ≠ z.2 := by
    have hm : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1 ≠ z.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [Measure.ae_prod_iff_ae_ae hm]
    refine ae_of_all _ fun x => ?_
    filter_upwards [(countable_singleton x).ae_notMem volume] with y hy
    exact fun e => hy e.symm
  have hsym : ∫ z, F z ∂volume.prod volume + ∫ z, F z.swap ∂volume.prod volume
      = (∫ x, ρ x) ^ 2 := by
    have hFs : Integrable (fun z => F z.swap) (volume.prod volume) := hFi.swap
    rw [← integral_add hFi hFs, pow_two, ← integral_prod_mul]
    refine integral_congr_ae (hdiag.mono fun z hz => ?_)
    have hne : sqRadius (z.1 - z.2) ≠ 0 := fun h0 => by
      unfold sqRadius at h0
      have h1 := sq_nonneg (z.1 - z.2).1
      have h2 := sq_nonneg (z.1 - z.2).2
      refine hz (sub_eq_zero.1 (Prod.ext ?_ ?_))
      · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hs : sqRadius (z.2 - z.1) = sqRadius (z.1 - z.2) := by
      simp only [sqRadius, Prod.fst_sub, Prod.snd_sub]
      ring
    have e : (z.1.1 * (z.1.1 - z.2.1) + z.1.2 * (z.1.2 - z.2.2))
        + (z.2.1 * (z.2.1 - z.1.1) + z.2.2 * (z.2.2 - z.1.2)) = sqRadius (z.1 - z.2) := by
      simp only [sqRadius, Prod.fst_sub, Prod.snd_sub]
      ring
    simp only [hF, Prod.fst_swap, Prod.snd_swap, hs]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (ρ z.1 * ρ z.2 * (sqRadius (z.1 - z.2))⁻¹) * e
      + (ρ z.1 * ρ z.2) * mul_inv_cancel₀ hne
  rw [integral_prod_swap F] at hsym
  simp only [hinner]
  rw [integral_const_mul, ← integral_prod _ hFi]
  rw [← hsym]
  ring

/-- **The virial identity** at one time: `∫ |x|² ∂ₜρ = 4M (1 - χM/(8π))`. -/
theorem IsDecayingDensity.integral_sqRadius_mul_rhs (h : IsDecayingDensity χ ρ) :
    ∫ x, sqRadius x * kellerSegelRHS χ ρ x
      = 4 * (∫ x, ρ x) * (1 - χ * (∫ x, ρ x) / (8 * π)) := by
  have e : (fun x => sqRadius x * kellerSegelRHS χ ρ x)
      = fun x => sqRadius x * fderiv ℝ (chemotacticFlux₁ χ ρ) x (1, 0)
        + sqRadius x * fderiv ℝ (chemotacticFlux₂ χ ρ) x (0, 1) := funext fun x => mul_add _ _ _
  rw [e, integral_add h.integrable_moment_div₁ h.integrable_moment_div₂,
    integral_sqRadius_mul_fderiv (w := fun x => x.1) (fun x => (fderiv_sqRadius x).1)
      h.differentiable_flux₁ h.integrable_mul_flux₁ h.integrable_moment_div₁
      h.integrable_moment_flux₁,
    integral_sqRadius_mul_fderiv (w := fun x => x.2) (fun x => (fderiv_sqRadius x).2)
      h.differentiable_flux₂ h.integrable_mul_flux₂ h.integrable_moment_div₂
      h.integrable_moment_flux₂]
  -- the flux is diffusion and drift
  have i₁ : Integrable fun x => x.1 * (ρ x * (chemicalGradient ρ x).1) * χ := by
    refine (h.integrable_grad₁.sub h.integrable_mul_flux₁).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, chemotacticFlux₁]
    ring
  have i₂ : Integrable fun x => x.2 * (ρ x * (chemicalGradient ρ x).2) * χ := by
    refine (h.integrable_grad₂.sub h.integrable_mul_flux₂).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, chemotacticFlux₂]
    ring
  have f₁ : ∫ x, x.1 * chemotacticFlux₁ χ ρ x
      = (∫ x, x.1 * fderiv ℝ ρ x (1, 0)) - ∫ x, x.1 * (ρ x * (chemicalGradient ρ x).1) * χ := by
    rw [← integral_sub h.integrable_grad₁ i₁]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [chemotacticFlux₁]
    ring
  have f₂ : ∫ x, x.2 * chemotacticFlux₂ χ ρ x
      = (∫ x, x.2 * fderiv ℝ ρ x (0, 1)) - ∫ x, x.2 * (ρ x * (chemicalGradient ρ x).2) * χ := by
    rw [← integral_sub h.integrable_grad₂ i₂]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [chemotacticFlux₂]
    ring
  have hd : (∫ x, x.1 * (ρ x * (chemicalGradient ρ x).1) * χ)
      + (∫ x, x.2 * (ρ x * (chemicalGradient ρ x).2) * χ)
      = χ * (-((∫ x, ρ x) ^ 2) / (4 * π)) := by
    rw [← integral_add i₁ i₂, ← integral_interaction h, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring
  have g₁ := integral_coord_mul_fderiv (v := (1, 0)) (w := fun x => x.1) differentiable_fst
    (fun x => by rw [fderiv_fst]; rfl) h.differentiable h.integrable h.integrable_grad₁
    h.integrable_first₁
  have g₂ := integral_coord_mul_fderiv (v := (0, 1)) (w := fun x => x.2) differentiable_snd
    (fun x => by rw [fderiv_snd]; rfl) h.differentiable h.integrable h.integrable_grad₂
    h.integrable_first₂
  rw [f₁, f₂, g₁, g₂]
  have : χ * (-((∫ x, ρ x) ^ 2) / (4 * π))
      = -(χ * (∫ x, ρ x) ^ 2 / (4 * π)) := by ring
  rw [this] at hd
  have hπ := pi_ne_zero
  have key : 4 * (∫ x, ρ x) * (1 - χ * (∫ x, ρ x) / (8 * π))
      = 4 * (∫ x, ρ x) - 2 * (χ * (∫ x, ρ x) ^ 2 / (4 * π)) := by
    field_simp
    ring
  rw [key]
  linear_combination 2 * hd

/-- The mass of a decaying solution does not change. -/
theorem IsDecayingKellerSegel.mass_eq {ρ : ℝ → ℝ × ℝ → ℝ} (h : IsDecayingKellerSegel χ ρ)
    {t : ℝ} (ht : 0 ≤ t) : ∫ x, ρ t x = ∫ x, ρ 0 x := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => ∫ x, ρ s x) 0 (Ici 0) s := fun s hs => by
    have := h.mass s hs
    rwa [integral_rhs (h.decaying s hs)] at this
  exact constant_of_has_deriv_right_zero (a := 0) (b := t) (f := fun s => ∫ x, ρ s x)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩

/-- **The second moment of a decaying solution** grows at the constant rate
`4M (1 - χM/(8π))`. -/
theorem IsDecayingKellerSegel.hasDerivWithinAt_secondMoment {ρ : ℝ → ℝ × ℝ → ℝ}
    (h : IsDecayingKellerSegel χ ρ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∫ x, sqRadius x * ρ s x)
      (4 * (∫ x, ρ 0 x) * (1 - χ * (∫ x, ρ 0 x) / (8 * π))) (Ici 0) t := by
  have := h.moment t ht
  rwa [(h.decaying t ht).integral_sqRadius_mul_rhs, h.mass_eq ht] at this

/-- **Blow up**: no decaying solution exists for all times if `χ M > 8π`. -/
theorem not_isDecayingKellerSegel {ρ : ℝ → ℝ × ℝ → ℝ}
    (hM : 8 * π < χ * ∫ x, ρ 0 x) : ¬IsDecayingKellerSegel χ ρ := by
  intro h
  set M := ∫ x, ρ 0 x with hMdef
  have hM0 : 0 < M := by
    refine (integral_nonneg (h.decaying 0 le_rfl).nonneg).lt_of_ne fun e => ?_
    rw [← hMdef] at e
    rw [← e, mul_zero] at hM
    linarith [pi_pos]
  set c := 4 * M * (1 - χ * M / (8 * π)) with hc
  have hc0 : c < 0 := by
    refine mul_neg_of_pos_of_neg (mul_pos four_pos hM0) (sub_neg.2 ?_)
    rwa [one_lt_div (mul_pos (by norm_num : (0 : ℝ) < 8) pi_pos)]
  set m : ℝ → ℝ := fun t => ∫ x, sqRadius x * ρ t x with hm
  have hm0 : ∀ t, 0 ≤ t → 0 ≤ m t := fun t ht => integral_nonneg fun x =>
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ((h.decaying t ht).nonneg x)
  have hlin : ∀ t, 0 ≤ t → m t = m 0 + c * t := by
    intro t ht
    have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => m s - c * s) 0 (Ici 0) s := fun s hs => by
      refine ((h.hasDerivWithinAt_secondMoment hs).sub
        ((hasDerivWithinAt_id s _).const_mul c)).congr_deriv ?_
      rw [mul_one, ← hMdef, ← hc, sub_self]
    have := constant_of_has_deriv_right_zero (a := 0) (b := t) (f := fun s => m s - c * s)
      (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
    simp only [mul_zero, sub_zero] at this
    linarith
  -- at the time `(m 0 + 1)/(-c)` the second moment would be negative
  set T := (m 0 + 1) / -c with hT
  have hT0 : 0 ≤ T := div_nonneg (by linarith [hm0 0 le_rfl]) (neg_pos.2 hc0).le
  have hcT : c * T = -(m 0 + 1) := by
    rw [hT]
    have := hc0.ne
    field_simp
  have := hm0 T hT0
  rw [hlin T hT0, hcT] at this
  linarith

end PhysicsMath.StatisticalMechanics.ActiveMatter
