module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The equation of Ginzburg and Landau for the amplitude of a pattern or an oscillation

`∂ₜA = A + (1 + ib) ∂ₓ²A - (1 + ic) |A|² A` for a complex amplitude `A(t, x)`, in dimensionless
variables. For `b = c = 0` it is the real equation, the amplitude of the rolls that appear at the
onset of a stationary pattern; in general it describes a medium that starts to oscillate. The
equation is a model that describes the system (an input), not derived here from the equations of a
fluid or of a chemical reaction.

A solution is a function that satisfies the equation; its existence is a hypothesis of the
theorems about solutions.

## Physical assumptions
None.

## Main definitions
- `IsGinzburgLandauSolution b c A`, `ginzburgLandauResidual`
- `IsLinearizedGinzburgLandau b c q R w`: the equation linearized at a plane wave

## Main results
- `isGinzburgLandauSolution_planeWave_iff`: `R e^{i(qx - Ωt)}` is a solution exactly if `R = 0`
  and nothing else is asked, or `R² = 1 - q²` and `Ω = c + (b - c) q²`
- `isGinzburgLandauSolution_realPlaneWave_iff`: the band of stationary patterns of the real
  equation, `R² = 1 - q²`
- `hasDerivAt_dispersion`: the group velocity `2 (b - c) q`
- `ginzburgLandauResidual_perturbation`: what the linearized equation neglects

## Not covered
Existence and uniqueness of solutions.

## References
- M. C. Cross, P. C. Hohenberg, *Pattern formation outside of equilibrium*,
  Rev. Mod. Phys. **65**, 851 (1993), doi 10.1103/RevModPhys.65.851
- I. S. Aranson, L. Kramer, *The world of the complex Ginzburg-Landau equation*,
  Rev. Mod. Phys. **74**, 99 (2002), doi 10.1103/RevModPhys.74.99
-/

@[expose] public section

open Complex
open scoped ComplexConjugate ContDiff

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

variable {b c q R Ω ε : ℝ} {A w : ℝ → ℝ → ℂ}

/-- `A(t, x)` solves the **equation of Ginzburg and Landau**
`∂ₜA = A + (1 + ib) ∂ₓ²A - (1 + ic) |A|² A`. -/
structure IsGinzburgLandauSolution (b c : ℝ) (A : ℝ → ℝ → ℂ) : Prop where
  /-- `A` is twice continuously differentiable in space. -/
  contDiff_x : ∀ t, ContDiff ℝ 2 (A t)
  /-- The equation. -/
  equation : ∀ t x, HasDerivAt (fun s => A s x)
    (A t x + (1 + I * b) * iteratedDeriv 2 (A t) x - (1 + I * c) * normSq (A t x) * A t x) t

/-- The difference of the two sides of the equation. -/
noncomputable def ginzburgLandauResidual (b c : ℝ) (A : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  deriv (fun s => A s x) t
    - (A t x + (1 + I * b) * iteratedDeriv 2 (A t) x - (1 + I * c) * normSq (A t x) * A t x)

/-- The wave `e^{i(qx - Ωt)}`. -/
noncomputable def carrierWave (q Ω t x : ℝ) : ℂ := exp (I * (q * x - Ω * t : ℝ))

theorem hasDerivAt_carrierWave_t (q Ω t x : ℝ) :
    HasDerivAt (fun s => carrierWave q Ω s x) (-(I * Ω) * carrierWave q Ω t x) t := by
  have h := ((((hasDerivAt_id t).const_mul Ω).const_sub (q * x)).ofReal_comp.const_mul I).cexp
  refine h.congr_deriv ?_
  simp only [carrierWave, id_eq, mul_one, ofReal_neg]
  ring

theorem hasDerivAt_carrierWave_x (q Ω t x : ℝ) :
    HasDerivAt (carrierWave q Ω t) (I * q * carrierWave q Ω t x) x := by
  have h := ((((hasDerivAt_id x).const_mul q).sub_const (Ω * t)).ofReal_comp.const_mul I).cexp
  refine h.congr_deriv ?_
  simp only [carrierWave, id_eq, mul_one]
  ring

theorem contDiff_carrierWave (q Ω t : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (carrierWave q Ω t) :=
  (contDiff_const.mul (ofRealCLM.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).cexp

theorem normSq_carrierWave (q Ω t x : ℝ) : normSq (carrierWave q Ω t x) = 1 := by
  rw [normSq_eq_norm_sq, carrierWave, norm_exp_I_mul_ofReal, one_pow]

theorem carrierWave_ne_zero (q Ω t x : ℝ) : carrierWave q Ω t x ≠ 0 := exp_ne_zero _

/-- The second derivative in space of a function times the carrier wave. -/
theorem iteratedDeriv_two_mul_carrierWave {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (q Ω t x : ℝ) :
    iteratedDeriv 2 (fun y => f y * carrierWave q Ω t y) x
      = (iteratedDeriv 2 f x + 2 * I * q * deriv f x - q ^ 2 * f x) * carrierWave q Ω t x := by
  have d0 : ∀ y, HasDerivAt f (deriv f y) y := fun y =>
    (hf.differentiable two_ne_zero y).hasDerivAt
  have d1 : ∀ y, HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := fun y => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hf.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt
  have e1 : deriv (fun y => f y * carrierWave q Ω t y)
      = fun y => (deriv f y + I * q * f y) * carrierWave q Ω t y := funext fun y => by
    rw [((d0 y).fun_mul (hasDerivAt_carrierWave_x q Ω t y)).deriv]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, e1,
    (((d1 x).fun_add ((d0 x).const_mul (I * q))).fun_mul
      (hasDerivAt_carrierWave_x q Ω t x)).deriv]
  linear_combination f x * (q : ℂ) ^ 2 * carrierWave q Ω t x * I_sq

/-! ### Plane waves -/

private theorem residual_planeWave (b c q R Ω t x : ℝ) :
    HasDerivAt (fun s => (R : ℂ) * carrierWave q Ω s x)
        ((R : ℂ) * (-(I * Ω) * carrierWave q Ω t x)) t ∧
      (R : ℂ) * carrierWave q Ω t x
          + (1 + I * b) * iteratedDeriv 2 (fun y => (R : ℂ) * carrierWave q Ω t y) x
          - (1 + I * c) * normSq ((R : ℂ) * carrierWave q Ω t x) * ((R : ℂ) * carrierWave q Ω t x)
        = ((R * (1 - q ^ 2 - R ^ 2) : ℝ) + I * (R * (-(b * q ^ 2) - c * R ^ 2) : ℝ))
          * carrierWave q Ω t x := by
  refine ⟨(hasDerivAt_carrierWave_t q Ω t x).const_mul _, ?_⟩
  rw [iteratedDeriv_two_mul_carrierWave contDiff_const, iteratedDeriv_const, deriv_const,
    map_mul, normSq_carrierWave, normSq_ofReal]
  simp only [OfNat.ofNat_ne_zero, ite_false]
  push_cast
  ring

/-- **Plane waves**: `R e^{i(qx - Ωt)}` solves the equation exactly if `R = 0`, or `R² = 1 - q²`
and `Ω = c + (b - c) q²`. -/
theorem isGinzburgLandauSolution_planeWave_iff :
    IsGinzburgLandauSolution b c (fun t x => (R : ℂ) * carrierWave q Ω t x)
      ↔ R = 0 ∨ R ^ 2 = 1 - q ^ 2 ∧ Ω = c + (b - c) * q ^ 2 := by
  have key : ∀ t x : ℝ, (R : ℂ) * (-(I * Ω) * carrierWave q Ω t x)
        = (R : ℂ) * carrierWave q Ω t x
          + (1 + I * b) * iteratedDeriv 2 (fun y => (R : ℂ) * carrierWave q Ω t y) x
          - (1 + I * c) * normSq ((R : ℂ) * carrierWave q Ω t x) * ((R : ℂ) * carrierWave q Ω t x)
      ↔ R * (1 - q ^ 2 - R ^ 2) = 0 ∧ R * (Ω - b * q ^ 2 - c * R ^ 2) = 0 := by
    intro t x
    rw [(residual_planeWave b c q R Ω t x).2, ← mul_assoc,
      mul_left_inj' (carrierWave_ne_zero q Ω t x), Complex.ext_iff]
    simp only [mul_neg, neg_re, mul_re, ofReal_re, I_re, zero_mul, ofReal_im, I_im, mul_zero,
      sub_self, neg_zero, add_re, mul_im, add_zero, neg_im, zero_add, add_im]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, by linear_combination -h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, by linear_combination -h2⟩
  have amp : R * (1 - q ^ 2 - R ^ 2) = 0 ∧ R * (Ω - b * q ^ 2 - c * R ^ 2) = 0
      ↔ R = 0 ∨ R ^ 2 = 1 - q ^ 2 ∧ Ω = c + (b - c) * q ^ 2 := by
    by_cases hR : R = 0
    · simp [hR]
    simp only [mul_eq_zero, hR, false_or]
    constructor
    · rintro ⟨h1, h2⟩
      have hR2 : R ^ 2 = 1 - q ^ 2 := by linarith
      exact ⟨hR2, by rw [hR2] at h2; linear_combination h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, ?_⟩
      rw [h1, h2]
      ring
  rw [← amp]
  constructor
  · intro h
    exact (key 0 0).1 ((residual_planeWave b c q R Ω 0 0).1.unique (h.equation 0 0))
  · intro h
    refine ⟨fun t => contDiff_const.mul (contDiff_carrierWave q Ω t), fun t x => ?_⟩
    exact (residual_planeWave b c q R Ω t x).1.congr_deriv ((key t x).2 h)

/-- **The stationary patterns of the real equation**: `R e^{iqx}` is a solution exactly if
`R² = 1 - q²` or `R = 0`. So patterns exist for the wave numbers `q² < 1`. -/
theorem isGinzburgLandauSolution_realPlaneWave_iff :
    IsGinzburgLandauSolution 0 0 (fun _ x => (R : ℂ) * exp (I * (q * x : ℝ)))
      ↔ R = 0 ∨ R ^ 2 = 1 - q ^ 2 := by
  have e : (fun _ x : ℝ => (R : ℂ) * exp (I * (q * x : ℝ)))
      = fun t x => (R : ℂ) * carrierWave q 0 t x := by
    funext t x
    rw [carrierWave, zero_mul, sub_zero]
  rw [e, isGinzburgLandauSolution_planeWave_iff]
  simp

/-- **The group velocity** of the plane waves is `2 (b - c) q`: the derivative of the frequency
`c + (b - c) q²` with respect to the wave number. -/
theorem hasDerivAt_dispersion (b c q : ℝ) :
    HasDerivAt (fun q => c + (b - c) * q ^ 2) (2 * (b - c) * q) q := by
  refine (((hasDerivAt_pow 2 q).const_mul (b - c)).const_add c).congr_deriv ?_
  push_cast
  ring

/-! ### Linearization at a plane wave -/

/-- `w` solves the equation **linearized** at the plane wave of amplitude `R` and wave number `q`,
for the disturbance `(R + εw) e^{i(qx - Ωt)}`:
`∂ₜw = (1 + ib)(∂ₓ²w + 2iq ∂ₓw) - (1 + ic) R² (w + w̄)`. -/
structure IsLinearizedGinzburgLandau (b c q R : ℝ) (w : ℝ → ℝ → ℂ) : Prop where
  /-- `w` is twice continuously differentiable in space. -/
  contDiff_x : ∀ t, ContDiff ℝ 2 (w t)
  /-- The equation. -/
  equation : ∀ t x, HasDerivAt (fun s => w s x)
    ((1 + I * b) * (iteratedDeriv 2 (w t) x + 2 * I * q * deriv (w t) x)
      - (1 + I * c) * R ^ 2 * (w t x + conj (w t x))) t

/-- **What the linearized equation neglects**: for a plane wave with `R² = 1 - q²` the difference
of the two sides for `(R + εw) e^{i(qx - Ωt)}` is the carrier wave times `ε` times that of the
linearized equation, plus terms of second and third order in `ε`. -/
theorem ginzburgLandauResidual_perturbation (hR : R ^ 2 = 1 - q ^ 2)
    (hΩ : Ω = c + (b - c) * q ^ 2) (ε : ℝ) (hw : ∀ t, ContDiff ℝ 2 (w t)) {t x : ℝ} {wt : ℂ}
    (ht : HasDerivAt (fun s => w s x) wt t) :
    ginzburgLandauResidual b c (fun t x => (R + ε * w t x) * carrierWave q Ω t x) t x
      = carrierWave q Ω t x
        * (ε * (wt - ((1 + I * b) * (iteratedDeriv 2 (w t) x + 2 * I * q * deriv (w t) x)
            - (1 + I * c) * R ^ 2 * (w t x + conj (w t x))))
          + ε ^ 2 * ((1 + I * c) * R * (2 * normSq (w t x) + w t x ^ 2))
          + ε ^ 3 * ((1 + I * c) * (normSq (w t x) * w t x))) := by
  have d2 : iteratedDeriv 2 (fun y => (R : ℂ) + ε * w t y) x = ε * iteratedDeriv 2 (w t) x := by
    rw [iteratedDeriv_const_add two_pos, iteratedDeriv_const_mul_field]
  have d1 : deriv (fun y => (R : ℂ) + ε * w t y) x = ε * deriv (w t) x := by
    rw [deriv_const_add, deriv_const_mul_field]
  have dt : deriv (fun s => (R + ε * w s x) * carrierWave q Ω s x) t
      = ε * wt * carrierWave q Ω t x
        + (R + ε * w t x) * (-(I * Ω) * carrierWave q Ω t x) :=
    (((ht.const_mul (ε : ℂ)).const_add (R : ℂ)).mul (hasDerivAt_carrierWave_t q Ω t x)).deriv
  have hR' : (R : ℂ) ^ 2 = 1 - q ^ 2 := by exact_mod_cast hR
  have hΩ' : (Ω : ℂ) = c + (b - c) * q ^ 2 := by exact_mod_cast hΩ
  rw [ginzburgLandauResidual, dt, iteratedDeriv_two_mul_carrierWave
    (contDiff_const.add (contDiff_const.mul (hw t))), d1, d2, map_mul, normSq_carrierWave,
    mul_one]
  simp only [normSq_eq_conj_mul_self, map_add, map_mul, conj_ofReal]
  rw [hΩ']
  linear_combination ((1 + I * c) * R + (1 + I * c) * ε * w t x) * carrierWave q Ω t x * hR'

end PhysicsMath.StatisticalMechanics.SelfOrganization
