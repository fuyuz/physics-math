module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.Radius

/-!
# The abelian Higgs model in the plane: fields, energy density and the identity of Bogomolny

A complex field `φ` and a potential `A` on `ℝ²`, with `D_j = ∂_j - i A_j`, the magnetic field
`B = ∂_1 A_2 - ∂_2 A_1` and the energy density
`|D_1 φ|²/2 + |D_2 φ|²/2 + B²/2 + (β/8)(1 - |φ|²)²`. This is the energy per length of a static
string in units of `v²`, with lengths in units of `1/(e v)`, and also the free energy of a
superconductor in reduced units; `β = 1` is the critical coupling.

The indices `0`, `1` of `Fin 2` stand for the directions `1`, `2` of the plane.

## Physical assumptions
The energy of the fields is an input that describes the system.

## Main definitions
- `covDeriv`, `magneticField`, `current`: `D_jφ`, `B` and `J_j = Im(φ̄ D_jφ)`
- `vortexDensity`: the energy density

## Main results
- `covDeriv_gauge`, `vortexDensity_gauge`: gauge invariance
- `normSq_covDeriv_add`: `|D_1φ|² + |D_2φ|² = |D_1φ + iD_2φ|² + B |φ|² + ∂_1 J_2 - ∂_2 J_1`
- `vortexDensity_eq_bogomolny`: the decomposition of the density at `β = 1`

## References
- H. B. Nielsen, P. Olesen, *Vortex-line models for dual strings*, Nucl. Phys. B **61**, 45 (1973),
  doi 10.1016/0550-3213(73)90350-7
- E. B. Bogomolny, *The stability of classical solutions*, Sov. J. Nucl. Phys. **24**, 449 (1976)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics
open scoped ComplexConjugate ContDiff

namespace PhysicsMath.ClassicalFieldTheory.Vortices

variable {φ : (Fin 2 → ℝ) → ℂ} {A : (Fin 2 → ℝ) → Fin 2 → ℝ} {χ : (Fin 2 → ℝ) → ℝ}
  {x : Fin 2 → ℝ} {β : ℝ}

/-- The **covariant derivative** `D_jφ = ∂_jφ - i A_j φ`. -/
noncomputable def covDeriv (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℂ) (j : Fin 2)
    (x : Fin 2 → ℝ) : ℂ :=
  partialDeriv j φ x - I * A x j * φ x

/-- The **magnetic field** `B = ∂_1 A_2 - ∂_2 A_1` of a potential in the plane. -/
noncomputable def magneticField (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  partialDeriv 0 (fun y => A y 1) x - partialDeriv 1 (fun y => A y 0) x

/-- The **current** `J_j = Im(φ̄ D_jφ)`. -/
noncomputable def current (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℂ) (j : Fin 2)
    (x : Fin 2 → ℝ) : ℝ :=
  (conj (φ x) * covDeriv A φ j x).im

/-- The **energy density** `|Dφ|²/2 + B²/2 + (β/8)(1 - |φ|²)²`. -/
noncomputable def vortexDensity (β : ℝ) (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℂ)
    (x : Fin 2 → ℝ) : ℝ :=
  (∑ j, normSq (covDeriv A φ j x)) / 2 + magneticField A x ^ 2 / 2
    + β / 8 * (1 - normSq (φ x)) ^ 2

theorem vortexDensity_nonneg (hβ : 0 ≤ β) : 0 ≤ vortexDensity β A φ x := by
  have h : 0 ≤ ∑ j, normSq (covDeriv A φ j x) := Finset.sum_nonneg fun j _ => normSq_nonneg _
  unfold vortexDensity
  positivity

/-! ### Gauge invariance -/

/-- The **gauge transformation** `φ → e^{iχ} φ`, `A → A + ∇χ` multiplies the covariant derivative
by the phase. -/
theorem covDeriv_gauge (hφ : DifferentiableAt ℝ φ x) (hχ : DifferentiableAt ℝ χ x) (j : Fin 2) :
    covDeriv (fun y k => A y k + partialDeriv k χ y) (fun y => exp (I * χ y) * φ y) j x
      = exp (I * χ x) * covDeriv A φ j x := by
  have h1 : HasFDerivAt (fun y => (χ y : ℂ)) (ofRealCLM.comp (fderiv ℝ χ x)) x :=
    ofRealCLM.hasFDerivAt.comp x hχ.hasFDerivAt
  have h2 := ((h1.const_mul I).cexp.mul hφ.hasFDerivAt).fderiv
  have h3 : partialDeriv j (fun y => exp (I * χ y) * φ y) x
      = exp (I * χ x) * (partialDeriv j φ x + I * partialDeriv j χ x * φ x) := by
    simp only [partialDeriv]
    change (fderiv ℝ ((fun y => exp (I * χ y)) * φ) x) (Pi.single j 1) = _
    rw [h2]
    simp only [ofRealCLM_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    ring
  rw [covDeriv, covDeriv, h3]
  push_cast
  ring

/-- The magnetic field does not change under a gauge transformation. -/
theorem magneticField_gauge (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) x)
    (hχ : ContDiffAt ℝ 2 χ x) :
    magneticField (fun y k => A y k + partialDeriv k χ y) x = magneticField A x := by
  have hd := fun k => differentiableAt_partialDeriv_of_contDiffAt hχ k
  simp only [magneticField, partialDeriv_add (hA _) (hd _), partialDeriv_comm_of_contDiffAt hχ 0 1]
  ring

/-- **The energy density is gauge invariant.** -/
theorem vortexDensity_gauge (hφ : DifferentiableAt ℝ φ x)
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) x) (hχ : ContDiffAt ℝ 2 χ x) :
    vortexDensity β (fun y k => A y k + partialDeriv k χ y) (fun y => exp (I * χ y) * φ y) x
      = vortexDensity β A φ x := by
  have h1 : normSq (exp (I * χ x)) = 1 := by
    rw [normSq_eq_norm_sq, mul_comm, norm_exp_ofReal_mul_I, one_pow]
  simp only [vortexDensity, covDeriv_gauge hφ (hχ.differentiableAt two_ne_zero),
    magneticField_gauge hA hχ, map_mul, h1, one_mul]

/-! ### The identity of Bogomolny -/

private theorem partialDeriv_current (hφ : ContDiffAt ℝ 2 φ x)
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) x) (i j : Fin 2) :
    partialDeriv i (current A φ j) x
      = (conj (partialDeriv i φ x) * covDeriv A φ j x
          + conj (φ x) * (partialDeriv i (partialDeriv j φ) x
            - I * partialDeriv i (fun y => A y j) x * φ x
            - I * A x j * partialDeriv i φ x)).im := by
  have hd : DifferentiableAt ℝ φ x := hφ.differentiableAt two_ne_zero
  have hdj := differentiableAt_partialDeriv_of_contDiffAt hφ j
  have h0 : x + (0 : ℝ) • (Pi.single i 1 : Fin 2 → ℝ) = x := by simp
  have line : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin 2 → ℝ) → E},
      DifferentiableAt ℝ f x → HasDerivAt (fun s : ℝ => f (x + s • Pi.single i 1))
        (partialDeriv i f x) 0 := by
    intro E _ _ f hf
    have h := hasDerivAt_line_partialDeriv (f := f) (x := x) (i := i) (t := 0) (by rwa [h0])
    rwa [h0] at h
  have hc : HasDerivAt (fun s : ℝ => conj (φ (x + s • Pi.single i 1)))
      (conj (partialDeriv i φ x)) 0 :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (line hd)
  have hAj := (line (hA j)).ofReal_comp
  have hD := (line hdj).sub ((hAj.const_mul I).mul (line hd))
  have h := imCLM.hasFDerivAt.comp_hasDerivAt 0 (hc.mul hD)
  have hdc : DifferentiableAt ℝ (current A φ j) x := by
    have hconj : DifferentiableAt ℝ (fun y => conj (φ y)) x :=
      conjCLE.toContinuousLinearMap.differentiableAt.comp x hd
    have hAc : DifferentiableAt ℝ (fun y => (A y j : ℂ)) x :=
      ofRealCLM.differentiableAt.comp x (hA j)
    exact imCLM.differentiableAt.comp x
      (hconj.mul (hdj.sub (((differentiableAt_const I).mul hAc).mul hd)))
  refine (line hdc).unique ((h.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => rfl))
  simp only [imCLM_apply, Pi.sub_apply, Pi.mul_apply, h0, covDeriv]
  ring_nf

/-- **The identity of Bogomolny**:
`|D_1φ|² + |D_2φ|² = |D_1φ + i D_2φ|² + B |φ|² + ∂_1 J_2 - ∂_2 J_1`. The same holds for the other
sign, by `normSq_covDeriv_sub`. -/
theorem normSq_covDeriv_add (hφ : ContDiffAt ℝ 2 φ x)
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) x) :
    normSq (covDeriv A φ 0 x) + normSq (covDeriv A φ 1 x)
      = normSq (covDeriv A φ 0 x + I * covDeriv A φ 1 x) + magneticField A x * normSq (φ x)
        + (partialDeriv 0 (current A φ 1) x - partialDeriv 1 (current A φ 0) x) := by
  rw [partialDeriv_current hφ hA, partialDeriv_current hφ hA,
    partialDeriv_comm_of_contDiffAt hφ 0 1, magneticField]
  simp only [covDeriv, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im,
    conj_re, conj_im, ofReal_re, ofReal_im]
  ring

/-- The identity of Bogomolny with the other sign:
`|D_1φ|² + |D_2φ|² = |D_1φ - i D_2φ|² - B |φ|² - (∂_1 J_2 - ∂_2 J_1)`. -/
theorem normSq_covDeriv_sub (hφ : ContDiffAt ℝ 2 φ x)
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) x) :
    normSq (covDeriv A φ 0 x) + normSq (covDeriv A φ 1 x)
      = normSq (covDeriv A φ 0 x - I * covDeriv A φ 1 x) - magneticField A x * normSq (φ x)
        - (partialDeriv 0 (current A φ 1) x - partialDeriv 1 (current A φ 0) x) := by
  have h := normSq_covDeriv_add hφ hA
  have key : normSq (covDeriv A φ 0 x + I * covDeriv A φ 1 x)
      + normSq (covDeriv A φ 0 x - I * covDeriv A φ 1 x)
      = 2 * (normSq (covDeriv A φ 0 x) + normSq (covDeriv A φ 1 x)) := by
    rw [normSq_add, normSq_sub, normSq_mul, normSq_I]
    ring
  linear_combination -h - key

/-- **At the critical coupling** the energy density is a sum of squares plus `B/2` and a
divergence: `|D_1φ + iD_2φ|²/2 + (B - (1 - |φ|²)/2)²/2 + B/2 + (∂_1 J_2 - ∂_2 J_1)/2`. -/
theorem vortexDensity_eq_bogomolny (hφ : ContDiffAt ℝ 2 φ x)
    (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) x) :
    vortexDensity 1 A φ x
      = normSq (covDeriv A φ 0 x + I * covDeriv A φ 1 x) / 2
        + (magneticField A x - (1 - normSq (φ x)) / 2) ^ 2 / 2 + magneticField A x / 2
        + (partialDeriv 0 (current A φ 1) x - partialDeriv 1 (current A φ 0) x) / 2 := by
  rw [vortexDensity, Fin.sum_univ_two, normSq_covDeriv_add hφ hA]
  ring

end PhysicsMath.ClassicalFieldTheory.Vortices
