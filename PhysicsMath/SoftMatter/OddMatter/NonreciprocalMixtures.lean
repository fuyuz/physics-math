module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.PlaneLinearModes

/-!
# Two coupled conserved fields with a non-reciprocal coupling

Two concentrations on a line, linearized around a uniform state,

`∂_t φ₁ = ∂_xx (a φ₁ + (κ + δ) φ₂ - γ₁ ∂_xx φ₁)`,
`∂_t φ₂ = ∂_xx (b φ₂ + (κ - δ) φ₁ - γ₂ ∂_xx φ₂)`,

with the reciprocal coupling `κ` and the non-reciprocal coupling `δ`, which does not come from a
free energy. A mode `φ(t, x) = cos(qx) z(t)` obeys `z' = -q² [[a', κ + δ], [κ - δ, b']] z` with
`a' = a + γ₁ q²`, `b' = b + γ₂ q²`.

## Physical assumptions
The linearized model of Saha, Agudo-Canalejo and Golestanian and of You, Baskaran and Marchetti is
an input, with constant mobilities equal to `1` and without noise.

## Main results
- `isNonreciprocalMixture_mode_iff`: a mode solves the equations iff its amplitudes solve the
  ordinary differential equation
- `mixture_waves_iff`: **there are growth rates that are not real iff
  `δ² > κ² + ((a' - b')/2)²`**: a non-reciprocity larger than the reciprocal coupling
- `isNonreciprocalMixture_oscillating`: the oscillating solution
- `mixture_exceptional_unique`: at equality there is one eigenvector only (an exceptional point)
- `mixture_stable_iff`: all modes decay iff `a' + b' > 0` and `a' b' - κ² + δ² > 0`

## Not covered
The nonlinear model beyond the example of `TravellingStates.lean`, and noise.

## References
- S. Saha, J. Agudo-Canalejo, R. Golestanian, *Scalar active mixtures: the nonreciprocal
  Cahn–Hilliard model*, Phys. Rev. X **10**, 041009 (2020)
- Z. You, A. Baskaran, M. C. Marchetti, *Nonreciprocity as a generic route to traveling states*,
  Proc. Natl. Acad. Sci. USA **117**, 19767 (2020)
-/

@[expose] public section

open Real Matrix PhysicsMath.Mathematics
open scoped Matrix

namespace PhysicsMath.SoftMatter.OddMatter

/-- The linearized chemical potentials of the two concentrations. -/
noncomputable def mixturePotential (a b κ δ γ₁ γ₂ : ℝ) (φ : ℝ → Fin 2 → ℝ) (x : ℝ) :
    Fin 2 → ℝ :=
  ![a * φ x 0 + (κ + δ) * φ x 1 - γ₁ * deriv (deriv fun y => φ y 0) x,
    b * φ x 1 + (κ - δ) * φ x 0 - γ₂ * deriv (deriv fun y => φ y 1) x]

/-- A solution `φ t x` of the linearized equations of two conserved concentrations, four times
continuously differentiable in space. -/
structure IsNonreciprocalMixture (a b κ δ γ₁ γ₂ : ℝ) (φ : ℝ → ℝ → Fin 2 → ℝ) : Prop where
  contDiff : ∀ t, ContDiff ℝ 4 (φ t)
  eq : ∀ t x i, HasDerivAt (fun s => φ s x i)
    (deriv (deriv fun y => mixturePotential a b κ δ γ₁ γ₂ (φ t) y i) x) t

/-- The matrix of the amplitude equations of the mode with wave number `q`. -/
noncomputable def mixtureMatrix (a b κ δ γ₁ γ₂ q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-(q ^ 2)) • !![a + γ₁ * q ^ 2, κ + δ; κ - δ, b + γ₂ * q ^ 2]

variable {a b κ δ γ₁ γ₂ q : ℝ}

private theorem deriv_deriv_mul_cos (c q : ℝ) :
    (deriv (deriv fun x : ℝ => c * cos (q * x))) = fun x => -(q ^ 2) * (c * cos (q * x)) := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun y => c * cos (q * y)) (-(c * q) * sin (q * x)) x := by
    intro x
    refine (((hasDerivAt_id x).const_mul q).cos.const_mul c).congr_deriv ?_
    simp only [id]
    ring
  have h2 : deriv (fun x : ℝ => c * cos (q * x)) = fun x => -(c * q) * sin (q * x) :=
    funext fun x => (h1 x).deriv
  rw [h2]
  funext x
  refine ((((hasDerivAt_id x).const_mul q).sin.const_mul (-(c * q))).congr_deriv ?_).deriv
  simp only [id]
  ring

/-- **Reduction to an ordinary differential equation**: `cos(qx) z(t)` is a solution if and only if
`z' = mixtureMatrix z`. -/
theorem isNonreciprocalMixture_mode_iff (z : ℝ → Fin 2 → ℝ) :
    IsNonreciprocalMixture a b κ δ γ₁ γ₂ (fun t x i => cos (q * x) * z t i)
      ↔ ∀ t, HasDerivAt z (mixtureMatrix a b κ δ γ₁ γ₂ q *ᵥ z t) t := by
  have hrhs : ∀ t x i, deriv (deriv fun y => mixturePotential a b κ δ γ₁ γ₂
        (fun y i => cos (q * y) * z t i) y i) x
      = cos (q * x) * (mixtureMatrix a b κ δ γ₁ γ₂ q *ᵥ z t) i := by
    intro t x i
    have hφ : ∀ j : Fin 2, (deriv (deriv fun y => cos (q * y) * z t j))
        = fun y => -(q ^ 2) * (z t j * cos (q * y)) := by
      intro j
      rw [show (fun y => cos (q * y) * z t j) = fun y => z t j * cos (q * y) from
        funext fun y => mul_comm _ _]
      exact deriv_deriv_mul_cos _ _
    have hpot : (fun y => mixturePotential a b κ δ γ₁ γ₂ (fun y i => cos (q * y) * z t i) y i)
        = fun y => ![(a + γ₁ * q ^ 2) * z t 0 + (κ + δ) * z t 1,
            (κ - δ) * z t 0 + (b + γ₂ * q ^ 2) * z t 1] i * cos (q * y) := by
      funext y
      fin_cases i <;>
        simp only [mixturePotential, hφ, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one,
          cons_val_fin_one] <;> ring
    rw [hpot, deriv_deriv_mul_cos]
    fin_cases i <;>
      simp only [mixtureMatrix, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, of_apply,
        cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, smul_eq_mul, Fin.zero_eta,
        Fin.mk_one] <;> ring
  constructor
  · intro h t
    refine hasDerivAt_pi.2 fun i => ?_
    have h0 := h.eq t 0 i
    rw [hrhs] at h0
    simpa using h0
  · intro h
    refine ⟨fun t => ?_, fun t x i => ?_⟩
    · refine contDiff_pi.2 fun i => ?_
      fun_prop
    · rw [hrhs]
      exact (hasDerivAt_pi.1 (h t) i).const_mul _

/-- The discriminant of the rates. -/
theorem planeDisc_mixtureMatrix :
    planeDisc (mixtureMatrix a b κ δ γ₁ γ₂ q)
      = 4 * (q ^ 2) ^ 2 * (((a + γ₁ * q ^ 2 - (b + γ₂ * q ^ 2)) / 2) ^ 2 + κ ^ 2 - δ ^ 2) := by
  rw [planeDisc_eq]
  simp only [mixtureMatrix, Matrix.smul_apply, of_apply, cons_val', cons_val_zero,
    cons_val_fin_one, cons_val_one, smul_eq_mul]
  ring

private theorem planeDisc_neg_iff (hq : q ≠ 0) :
    planeDisc (mixtureMatrix a b κ δ γ₁ γ₂ q) < 0
      ↔ κ ^ 2 + ((a + γ₁ * q ^ 2 - (b + γ₂ * q ^ 2)) / 2) ^ 2 < δ ^ 2 := by
  have hp : (0 : ℝ) < 4 * (q ^ 2) ^ 2 := by positivity
  rw [planeDisc_mixtureMatrix]
  constructor
  · intro h
    have := neg_of_mul_neg_right h hp.le
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hp (by linarith)

/-- **Waves need a non-reciprocity larger than the reciprocal coupling**: for `q ≠ 0` there is a
growth rate that is not real if and only if `δ² > κ² + ((a' - b')/2)²`. -/
theorem mixture_waves_iff (hq : q ≠ 0) :
    (∃ lam : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (mixtureMatrix a b κ δ γ₁ γ₂ q).map Complex.ofReal *ᵥ v = lam • v) ∧ lam.im ≠ 0)
      ↔ κ ^ 2 + ((a + γ₁ * q ^ 2 - (b + γ₂ * q ^ 2)) / 2) ^ 2 < δ ^ 2 := by
  simp only [exists_mode_iff]
  rw [exists_nonreal_rate_iff, planeDisc_neg_iff hq]

/-- **The oscillating solution** in the regime of waves. -/
theorem isNonreciprocalMixture_oscillating (hq : q ≠ 0)
    (h : κ ^ 2 + ((a + γ₁ * q ^ 2 - (b + γ₂ * q ^ 2)) / 2) ^ 2 < δ ^ 2) (v : Fin 2 → ℝ) :
    ∃ ω : ℝ, ω ≠ 0 ∧ ω ^ 2 = -(planeDisc (mixtureMatrix a b κ δ γ₁ γ₂ q) / 4)
      ∧ IsNonreciprocalMixture a b κ δ γ₁ γ₂ fun t x i => cos (q * x)
        * (rexp ((mixtureMatrix a b κ δ γ₁ γ₂ q).trace / 2 * t)
          • (cos (ω * t) • v
            + (sin (ω * t) / ω) • (traceShift (mixtureMatrix a b κ δ γ₁ γ₂ q) *ᵥ v))) i := by
  set M := mixtureMatrix a b κ δ γ₁ γ₂ q with hM
  have hpos : 0 < -(planeDisc M / 4) := by
    have := (planeDisc_neg_iff hq).2 h
    rw [← hM] at this
    linarith
  refine ⟨√(-(planeDisc M / 4)), (Real.sqrt_pos.2 hpos).ne', Real.sq_sqrt hpos.le, ?_⟩
  exact (isNonreciprocalMixture_mode_iff _).2 fun t =>
    hasDerivAt_oscillating (Real.sqrt_pos.2 hpos).ne' (Real.sq_sqrt hpos.le) v t

/-- **The exceptional point**: at `δ² = κ² + ((a' - b')/2)²`, unless `a' = b'` and `κ = δ = 0`, all
eigenvectors are proportional. -/
theorem mixture_exceptional_unique (hq : q ≠ 0)
    (he : κ ^ 2 + ((a + γ₁ * q ^ 2 - (b + γ₂ * q ^ 2)) / 2) ^ 2 = δ ^ 2)
    (hne : κ ≠ 0 ∨ δ ≠ 0) {lam nu : ℝ} {v w : Fin 2 → ℝ} (hv0 : v ≠ 0)
    (hv : mixtureMatrix a b κ δ γ₁ γ₂ q *ᵥ v = lam • v) (hw0 : w ≠ 0)
    (hw : mixtureMatrix a b κ δ γ₁ γ₂ q *ᵥ w = nu • w) : ∃ r : ℝ, w = r • v := by
  refine eigenvector_unique_of_planeDisc_eq_zero ?_ ?_ hv0 hv hw0 hw
  · rw [planeDisc_mixtureMatrix]
    linear_combination (4 * (q ^ 2) ^ 2) * he
  · intro h0
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    have h01 := congrFun₂ h0 0 1
    have h10 := congrFun₂ h0 1 0
    simp [traceShift, mixtureMatrix, hq] at h01 h10
    rcases hne with h | h
    · exact h (by linarith)
    · exact h (by linarith)

/-- **Stability of a mode**: for `q ≠ 0` every growth rate has a negative real part if and only if
`a' + b' > 0` and `a' b' - κ² + δ² > 0`. The non-reciprocity helps the second condition. -/
theorem mixture_stable_iff (hq : q ≠ 0) :
    (∀ lam : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (mixtureMatrix a b κ δ γ₁ γ₂ q).map Complex.ofReal *ᵥ v = lam • v) → lam.re < 0)
      ↔ 0 < (a + γ₁ * q ^ 2) + (b + γ₂ * q ^ 2)
        ∧ 0 < (a + γ₁ * q ^ 2) * (b + γ₂ * q ^ 2) - κ ^ 2 + δ ^ 2 := by
  have hp : 0 < q ^ 2 := by positivity
  have ht : (mixtureMatrix a b κ δ γ₁ γ₂ q).trace
      = -(q ^ 2 * ((a + γ₁ * q ^ 2) + (b + γ₂ * q ^ 2))) := by
    simp only [mixtureMatrix, trace_smul, trace_fin_two_of, smul_eq_mul]
    ring
  have hd : (mixtureMatrix a b κ δ γ₁ γ₂ q).det
      = (q ^ 2) ^ 2 * ((a + γ₁ * q ^ 2) * (b + γ₂ * q ^ 2) - κ ^ 2 + δ ^ 2) := by
    simp only [mixtureMatrix, det_smul, det_fin_two_of, Fintype.card_fin]
    ring
  simp only [exists_mode_iff]
  rw [forall_rate_re_neg_iff, ht, hd, neg_lt_zero, mul_pos_iff_of_pos_left hp,
    mul_pos_iff_of_pos_left (pow_pos hp 2)]

end PhysicsMath.SoftMatter.OddMatter
