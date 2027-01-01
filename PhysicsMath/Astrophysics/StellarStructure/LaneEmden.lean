module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The equation of Lane and Emden

`(ξ² θ')' = -ξ² θⁿ`, the equation of a polytrope in dimensionless variables (see
`Polytrope.lean`). Written with `w = ξ² θ'` it is the pair `θ' = w/ξ²`, `w' = -ξ² θⁿ`; `-w(ξ)` is
proportional to the mass inside `ξ`. Pure mathematics; no physical assumption is used.

## Main definitions
- `IsLaneEmden n θ w I`

## Main results
The exact solutions with `θ(0) = 1`:
- `isLaneEmden_zero`: `n = 0`, `θ = 1 - ξ²/6`
- `isLaneEmden_one`: `n = 1`, `θ = sin ξ/ξ`
- `isLaneEmden_five`: `n = 5`, `θ = (1 + ξ²/3)^{-1/2}`, which is positive everywhere

## References
- J. H. Lane, *On the theoretical temperature of the Sun*, Am. J. Sci. s2-**50**, 57 (1870)
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, ch. IV
-/

@[expose] public section

open Set

namespace PhysicsMath.Astrophysics.StellarStructure

/-- The **equation of Lane and Emden** of index `n` on the set `I`, for `θ` and `w = ξ² θ'`. -/
def IsLaneEmden (n : ℝ) (θ w : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ ξ ∈ I, HasDerivAt θ (w ξ / ξ ^ 2) ξ ∧ HasDerivAt w (-(ξ ^ 2 * θ ξ ^ n)) ξ

theorem isLaneEmden_zero : IsLaneEmden 0 (fun ξ => 1 - ξ ^ 2 / 6) (fun ξ => -(ξ ^ 3 / 3)) univ := by
  intro ξ _
  constructor
  · refine (((hasDerivAt_pow 2 ξ).div_const 6).const_sub 1).congr_deriv ?_
    rcases eq_or_ne ξ 0 with rfl | h
    · simp
    push_cast
    field_simp
    ring
  · refine ((hasDerivAt_pow 3 ξ).div_const 3).neg.congr_deriv ?_
    rw [Real.rpow_zero]
    push_cast
    ring

theorem isLaneEmden_one :
    IsLaneEmden 1 Real.sinc (fun ξ => ξ * Real.cos ξ - Real.sin ξ) (Ioi 0) := by
  intro ξ (hξ : 0 < ξ)
  have h0 : ξ ≠ 0 := hξ.ne'
  constructor
  · have h := (Real.hasDerivAt_sin ξ).fun_div (hasDerivAt_id ξ) h0
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_ne.mem_nhds h0] with x hx
      exact Real.sinc_of_ne_zero hx
    · simp only [id_eq]
      ring
  · refine (((hasDerivAt_id ξ).fun_mul (Real.hasDerivAt_cos ξ)).sub
      (Real.hasDerivAt_sin ξ)).congr_deriv ?_
    rw [Real.rpow_one, Real.sinc_of_ne_zero h0, id_eq]
    field_simp
    ring

theorem isLaneEmden_five :
    IsLaneEmden 5 (fun ξ => (1 + ξ ^ 2 / 3) ^ (-(1 / 2) : ℝ))
      (fun ξ => -(ξ ^ 3 / 3) * (1 + ξ ^ 2 / 3) ^ (-(3 / 2) : ℝ)) univ := by
  intro ξ _
  have hq : 0 < 1 + ξ ^ 2 / 3 := by positivity
  have hd : HasDerivAt (fun x : ℝ => 1 + x ^ 2 / 3) (2 * ξ / 3) ξ := by
    refine (((hasDerivAt_pow 2 ξ).div_const 3).const_add 1).congr_deriv ?_
    push_cast
    ring
  have h5 : (1 + ξ ^ 2 / 3) ^ (-(3 / 2) : ℝ)
      = (1 + ξ ^ 2 / 3) ^ (-(5 / 2) : ℝ) * (1 + ξ ^ 2 / 3) := by
    rw [← Real.rpow_add_one hq.ne']
    norm_num
  constructor
  · refine (hd.rpow_const (Or.inl hq.ne')).congr_deriv ?_
    rw [show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num]
    rcases eq_or_ne ξ 0 with rfl | h
    · simp
    field_simp
  · refine (((hasDerivAt_pow 3 ξ).div_const 3).neg.mul
      (hd.rpow_const (p := -(3 / 2)) (Or.inl hq.ne'))).congr_deriv ?_
    have hpow : ((1 + ξ ^ 2 / 3) ^ (-(1 / 2) : ℝ)) ^ (5 : ℝ)
        = (1 + ξ ^ 2 / 3) ^ (-(5 / 2) : ℝ) := by
      rw [← Real.rpow_mul hq.le]
      norm_num
    rw [hpow, show (-(3 / 2) - 1 : ℝ) = -(5 / 2) by norm_num, Pi.neg_apply, h5]
    push_cast
    ring

end PhysicsMath.Astrophysics.StellarStructure
