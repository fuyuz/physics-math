module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic solutions of `Q' = -g Q - J`

For a continuous function `g` with the period `ℓ` and a constant `J`, the solutions of
`Q' = -g Q - J` that are periodic. With `Φ x = ∫₀ˣ g` and `I x = ∫₀ˣ e^Φ` every solution obeys
`Q e^Φ = Q 0 - J I`, so a periodic one satisfies `J I ℓ = Q 0 (1 - e^{Φ ℓ})`: the constant `J`
and `Q 0` determine each other, `Q` has the sign of `Q 0` everywhere, and `J` that of `-Φ ℓ`.
Pure analysis; no physical assumption is used.

## Main results
- `periodicWeight_solution_eq`, `periodic_current_eq`
- `periodic_solution_pos`
- `exists_periodic_solution`
-/

@[expose] public section

open Real Function Set

namespace PhysicsMath.Mathematics

variable {g Q : ℝ → ℝ} {ℓ J x : ℝ}

/-- The exponent `Φ x = ∫₀ˣ g`. -/
noncomputable def periodicPhase (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in 0..x, g y

/-- The integral `I x = ∫₀ˣ e^Φ`. -/
noncomputable def periodicWeight (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in 0..x, exp (periodicPhase g y)

theorem hasDerivAt_periodicPhase (hg : Continuous g) (x : ℝ) :
    HasDerivAt (periodicPhase g) (g x) x :=
  (hg.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem continuous_exp_periodicPhase (hg : Continuous g) :
    Continuous fun x => exp (periodicPhase g x) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_periodicPhase hg x).continuousAt.rexp

theorem hasDerivAt_periodicWeight (hg : Continuous g) (x : ℝ) :
    HasDerivAt (periodicWeight g) (exp (periodicPhase g x)) x :=
  ((continuous_exp_periodicPhase hg).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem strictMono_periodicWeight (hg : Continuous g) : StrictMono (periodicWeight g) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_periodicWeight hg) fun _ => exp_pos _

theorem periodicWeight_zero : periodicWeight g 0 = 0 := intervalIntegral.integral_same

theorem periodicWeight_pos (hg : Continuous g) (hℓ : 0 < ℓ) : 0 < periodicWeight g ℓ :=
  periodicWeight_zero (g := g) ▸ strictMono_periodicWeight hg hℓ

/-- Every solution of `Q' = -g Q - J` obeys `Q e^Φ = Q 0 - J I`. -/
theorem periodicWeight_solution_eq (hg : Continuous g)
    (h : ∀ x, HasDerivAt Q (-(g x * Q x) - J) x) (x : ℝ) :
    Q x * exp (periodicPhase g x) = Q 0 - J * periodicWeight g x := by
  have hd : ∀ y, HasDerivAt
      (fun y => Q y * exp (periodicPhase g y) + J * periodicWeight g y) 0 y := fun y => by
    refine (((h y).mul (hasDerivAt_periodicPhase hg y).exp).add
      ((hasDerivAt_periodicWeight hg y).const_mul J)).congr_deriv ?_
    ring
  have := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x 0
  have h0 : periodicPhase g 0 = 0 := intervalIntegral.integral_same
  rw [periodicWeight_zero, mul_zero, add_zero, h0, exp_zero, mul_one] at this
  linarith

/-- For a periodic solution `J I ℓ = Q 0 (1 - e^{Φ ℓ})`. -/
theorem periodic_current_eq (hg : Continuous g) (h : ∀ x, HasDerivAt Q (-(g x * Q x) - J) x)
    (hQ : Periodic Q ℓ) :
    J * periodicWeight g ℓ = Q 0 * (1 - exp (periodicPhase g ℓ)) := by
  have h1 := periodicWeight_solution_eq hg h ℓ
  rw [hQ.eq] at h1
  linear_combination h1

/-- A periodic solution with `Q 0 > 0` is positive everywhere. -/
theorem periodic_solution_pos (hg : Continuous g) (h : ∀ x, HasDerivAt Q (-(g x * Q x) - J) x)
    (hQ : Periodic Q ℓ) (hℓ : 0 < ℓ) (h0 : 0 < Q 0) (x : ℝ) : 0 < Q x := by
  obtain ⟨y, ⟨hy0, hyℓ⟩, hxy⟩ := hQ.exists_mem_Ico₀ hℓ x
  rw [hxy]
  have hI := periodicWeight_pos hg hℓ
  have hmono := strictMono_periodicWeight hg
  have hIy : 0 ≤ periodicWeight g y :=
    periodicWeight_zero (g := g) ▸ hmono.monotone hy0
  have key : Q y * exp (periodicPhase g y) * periodicWeight g ℓ
      = Q 0 * ((periodicWeight g ℓ - periodicWeight g y)
        + exp (periodicPhase g ℓ) * periodicWeight g y) := by
    rw [periodicWeight_solution_eq hg h]
    linear_combination (-periodicWeight g y) * periodic_current_eq hg h hQ
  have hpos : 0 < Q y * exp (periodicPhase g y) * periodicWeight g ℓ := by
    rw [key]
    exact mul_pos h0 (add_pos_of_pos_of_nonneg (sub_pos.2 (hmono hyℓ))
      (mul_nonneg (exp_pos _).le hIy))
  exact pos_of_mul_pos_left (pos_of_mul_pos_left hpos hI.le) (exp_pos _).le

private theorem periodicPhase_add (hg : Continuous g) (hper : Periodic g ℓ) (x : ℝ) :
    periodicPhase g (x + ℓ) = periodicPhase g ℓ + periodicPhase g x := by
  have h : ∫ y in ℓ..x + ℓ, g y = ∫ y in 0..x, g y := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := x) g ℓ
    rw [zero_add] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun y _ => hper y
  rw [periodicPhase, ← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 ℓ) (hg.intervalIntegrable ℓ (x + ℓ)), h, periodicPhase,
    periodicPhase]

private theorem periodicWeight_add (hg : Continuous g) (hper : Periodic g ℓ) (x : ℝ) :
    periodicWeight g (x + ℓ)
      = periodicWeight g ℓ + exp (periodicPhase g ℓ) * periodicWeight g x := by
  have hc := continuous_exp_periodicPhase hg
  have h : ∫ y in ℓ..x + ℓ, exp (periodicPhase g y)
      = exp (periodicPhase g ℓ) * periodicWeight g x := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := x)
      (fun y => exp (periodicPhase g y)) ℓ
    rw [zero_add] at this
    rw [← this, periodicWeight, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ => by
      rw [periodicPhase_add hg hper, exp_add]
  rw [periodicWeight, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 ℓ) (hc.intervalIntegrable ℓ (x + ℓ)), h]
  simp only [periodicWeight]

/-- **The periodic solutions exist**: for every value `q` at `0` there is a periodic solution, with
`J = q (1 - e^{Φ ℓ}) / I ℓ`. -/
theorem exists_periodic_solution (hg : Continuous g) (hper : Periodic g ℓ) (hℓ : 0 < ℓ)
    (q : ℝ) :
    ∃ (Q : ℝ → ℝ) (J : ℝ), Periodic Q ℓ ∧ Q 0 = q ∧
      ∀ x, HasDerivAt Q (-(g x * Q x) - J) x := by
  have hI := (periodicWeight_pos hg hℓ).ne'
  set J := q * (1 - exp (periodicPhase g ℓ)) / periodicWeight g ℓ with hJ
  have hJI : J * periodicWeight g ℓ = q * (1 - exp (periodicPhase g ℓ)) := by
    rw [hJ, div_mul_cancel₀ _ hI]
  refine ⟨fun x => (q - J * periodicWeight g x) * exp (-periodicPhase g x), J, fun x => ?_,
    ?_, fun x => ?_⟩
  · have hq : q - J * periodicWeight g (x + ℓ)
        = (q - J * periodicWeight g x) * exp (periodicPhase g ℓ) := by
      rw [periodicWeight_add hg hper]
      linear_combination -hJI
    simp only
    rw [hq, periodicPhase_add hg hper, neg_add, exp_add, exp_neg (periodicPhase g ℓ)]
    have := (exp_pos (periodicPhase g ℓ)).ne'
    field_simp
  · simp [periodicWeight, periodicPhase]
  · refine ((((hasDerivAt_periodicWeight hg x).const_mul J).const_sub q).mul
      (hasDerivAt_periodicPhase hg x).neg.exp).congr_deriv ?_
    have e : exp (periodicPhase g x) * exp (-periodicPhase g x) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    simp only [Pi.neg_apply]
    linear_combination (-J) * e

end PhysicsMath.Mathematics
