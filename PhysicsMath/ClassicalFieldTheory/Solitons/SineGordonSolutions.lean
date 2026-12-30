module

public import PhysicsMath.ClassicalFieldTheory.Solitons.Boost
public import PhysicsMath.Mathematics.FourArctan

/-!
# Exact solutions of the sine-Gordon equation and their energies

For `γ = 1/√(1 - u²)`, `0 < u < 1`, and for `0 < ω < 1`, `η = √(1 - ω²)`:

* two kinks `4 arctan (u sinh γx / cosh γut)`,
* a kink and an antikink `4 arctan (sinh γut / (u cosh γx))`,
* the breather `4 arctan (η sin ωt / (ω cosh ηx))`

solve `φ_tt - φ_xx + sin φ = 0`. Their energies are in `SineGordonEnergy.lean`.

## Physical assumptions
The sine-Gordon equation is an input that describes the system.

## Main definitions
- `sineGordonTwoKinks u`, `sineGordonKinkAntikink u`, `sineGordonBreather ω`

## Main results
- `isSineGordon_four_arctan`: for `φ = 4 arctan (f/g)` the equation is a polynomial identity
- `isSineGordon_twoKinks`, `isSineGordon_kinkAntikink`, `isSineGordon_breather`

## References
- J. K. Perring, T. H. R. Skyrme, *A model unified field equation*, Nucl. Phys. **31**, 550 (1962)
- R. F. Dashen, B. Hasslacher, A. Neveu, *Nonperturbative methods and extended-hadron models in
  field theory. II. Two-dimensional models and extended hadrons*, Phys. Rev. D **10**, 4130 (1974)
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics PhysicsMath.Elasticity.Dislocations
open scoped Topology

namespace PhysicsMath.ClassicalFieldTheory.Solitons

/-! ### The equation for `4 arctan (f/g)` -/

/-- **The sine-Gordon equation for `φ = 4 arctan (f/g)`** is a polynomial identity in `f`, `g` and
their first and second derivatives. -/
theorem isSineGordon_four_arctan {f g ft ftt fx fxx gt gtt gx gxx : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (h0 : ∀ t x, g t x ≠ 0)
    (hft : ∀ t x, HasDerivAt (fun s => f s x) (ft t x) t)
    (hftt : ∀ t x, HasDerivAt (fun s => ft s x) (ftt t x) t)
    (hfx : ∀ t x, HasDerivAt (f t) (fx t x) x)
    (hfxx : ∀ t x, HasDerivAt (fx t) (fxx t x) x)
    (hgt : ∀ t x, HasDerivAt (fun s => g s x) (gt t x) t)
    (hgtt : ∀ t x, HasDerivAt (fun s => gt s x) (gtt t x) t)
    (hgx : ∀ t x, HasDerivAt (g t) (gx t x) x)
    (hgxx : ∀ t x, HasDerivAt (gx t) (gxx t x) x)
    (h : ∀ t x, (ftt t x * g t x - f t x * gtt t x - fxx t x * g t x + f t x * gxx t x)
        * (f t x ^ 2 + g t x ^ 2)
      - 2 * (ft t x * g t x - f t x * gt t x) * (f t x * ft t x + g t x * gt t x)
      + 2 * (fx t x * g t x - f t x * gx t x) * (f t x * fx t x + g t x * gx t x)
      + f t x * g t x * (g t x ^ 2 - f t x ^ 2) = 0) :
    IsSineGordon fun t x => 4 * arctan (f t x / g t x) := by
  refine ⟨contDiff_const.mul ((hf.div hg fun p => h0 p.1 p.2).arctan), fun t x => ?_⟩
  have h1 : f t x ^ 2 + g t x ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero (h0 t x))).ne'
  rw [(hasDerivAt_deriv_four_arctan_div (fun s => hft s x) (fun s => hgt s x) (fun s => h0 s x)
      (hftt t x) (hgtt t x)).deriv,
    (hasDerivAt_deriv_four_arctan_div (hfx t) (hgx t) (h0 t) (hfxx t x) (hgxx t x)).deriv,
    sin_four_arctan]
  have h2 : 4 * (f t x / g t x) * (1 - (f t x / g t x) ^ 2) / (1 + (f t x / g t x) ^ 2) ^ 2
      = 4 * (f t x * g t x * (g t x ^ 2 - f t x ^ 2)) / (f t x ^ 2 + g t x ^ 2) ^ 2 := by
    have := h0 t x
    have h3 : g t x ^ 2 + f t x ^ 2 ≠ 0 := by rwa [add_comm]
    field_simp
    ring
  have h3 : ∀ a b c D : ℝ, 4 * (a / D) - 4 * (b / D) + 4 * c / D = 4 * (a - b + c) / D :=
    fun a b c D => by ring
  rw [h2, h3, div_eq_zero_iff]
  left
  linear_combination 4 * h t x

/-! ### The three solutions -/

/-- **Two kinks** `4 arctan (u sinh γx / cosh γut)`. -/
noncomputable def sineGordonTwoKinks (u t x : ℝ) : ℝ :=
  4 * arctan (u * sinh ((√(1 - u ^ 2))⁻¹ * x) / cosh ((√(1 - u ^ 2))⁻¹ * u * t))

/-- **A kink and an antikink** `4 arctan (sinh γut / (u cosh γx))`. -/
noncomputable def sineGordonKinkAntikink (u t x : ℝ) : ℝ :=
  4 * arctan (sinh ((√(1 - u ^ 2))⁻¹ * u * t) / (u * cosh ((√(1 - u ^ 2))⁻¹ * x)))

/-- **The breather** `4 arctan (η sin ωt / (ω cosh ηx))`, `η = √(1 - ω²)`. -/
noncomputable def sineGordonBreather (ω t x : ℝ) : ℝ :=
  4 * arctan (√(1 - ω ^ 2) * sin (ω * t) / (ω * cosh (√(1 - ω ^ 2) * x)))

variable {u ω : ℝ}

theorem isSineGordon_twoKinks (hu : u ^ 2 < 1) : IsSineGordon (sineGordonTwoKinks u) := by
  set γ := (√(1 - u ^ 2))⁻¹ with hγ
  have hγ2 : γ ^ 2 * (1 - u ^ 2) = 1 := lorentzFactor_sq hu
  have h := isSineGordon_four_arctan (f := fun _ x => u * sinh (γ * x))
    (g := fun t _ => 1 * cosh (γ * u * t)) (ft := fun _ _ => 0) (ftt := fun _ _ => 0)
    (fx := fun _ x => u * γ * cosh (γ * x)) (fxx := fun _ x => u * γ * γ * sinh (γ * x))
    (gt := fun t _ => 1 * (γ * u) * sinh (γ * u * t))
    (gtt := fun t _ => 1 * (γ * u) * (γ * u) * cosh (γ * u * t))
    (gx := fun _ _ => 0) (gxx := fun _ _ => 0)
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    (fun t _ => by simp [(cosh_pos _).ne'])
    (fun t x => hasDerivAt_const _ _) (fun t x => hasDerivAt_const _ _)
    (fun t x => hasDerivAt_sinh_mul _ _ _) (fun t x => hasDerivAt_cosh_mul _ _ _)
    (fun t x => hasDerivAt_cosh_mul _ _ _) (fun t x => hasDerivAt_sinh_mul _ _ _)
    (fun t x => hasDerivAt_const _ _) (fun t x => hasDerivAt_const _ _) (fun t x => ?_)
  · simp only [one_mul] at h
    exact h
  · have h1 := cosh_sq_sub_sinh_sq (γ * u * t)
    have h2 := cosh_sq_sub_sinh_sq (γ * x)
    set A := cosh (γ * u * t)
    set A' := sinh (γ * u * t)
    set S := sinh (γ * x)
    set C := cosh (γ * x)
    linear_combination (-(2 * u * S * A * γ ^ 2 * u ^ 2)) * h1
      + (2 * u * S * A * γ ^ 2 * u ^ 2) * h2
      + (u * S * A * (u ^ 2 * S ^ 2 - A ^ 2)) * hγ2

theorem isSineGordon_kinkAntikink (hu : u ^ 2 < 1) (hu0 : u ≠ 0) :
    IsSineGordon (sineGordonKinkAntikink u) := by
  set γ := (√(1 - u ^ 2))⁻¹ with hγ
  have hγ2 : γ ^ 2 * (1 - u ^ 2) = 1 := lorentzFactor_sq hu
  have h := isSineGordon_four_arctan (f := fun t _ => 1 * sinh (γ * u * t))
    (g := fun _ x => u * cosh (γ * x))
    (ft := fun t _ => 1 * (γ * u) * cosh (γ * u * t))
    (ftt := fun t _ => 1 * (γ * u) * (γ * u) * sinh (γ * u * t))
    (fx := fun _ _ => 0) (fxx := fun _ _ => 0) (gt := fun _ _ => 0) (gtt := fun _ _ => 0)
    (gx := fun _ x => u * γ * sinh (γ * x)) (gxx := fun _ x => u * γ * γ * cosh (γ * x))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    (fun _ x => mul_ne_zero hu0 (cosh_pos _).ne')
    (fun t x => hasDerivAt_sinh_mul _ _ _) (fun t x => hasDerivAt_cosh_mul _ _ _)
    (fun t x => hasDerivAt_const _ _) (fun t x => hasDerivAt_const _ _)
    (fun t x => hasDerivAt_const _ _) (fun t x => hasDerivAt_const _ _)
    (fun t x => hasDerivAt_cosh_mul _ _ _) (fun t x => hasDerivAt_sinh_mul _ _ _)
    (fun t x => ?_)
  · simp only [one_mul] at h
    exact h
  · have h1 := cosh_sq_sub_sinh_sq (γ * u * t)
    have h2 := cosh_sq_sub_sinh_sq (γ * x)
    set A := sinh (γ * u * t)
    set A' := cosh (γ * u * t)
    set S := sinh (γ * x)
    set C := cosh (γ * x)
    linear_combination (-(2 * A * u * C * γ ^ 2 * u ^ 2)) * h1
      + (2 * A * u * C * γ ^ 2 * u ^ 2) * h2
      + (A * u * C * (A ^ 2 - u ^ 2 * C ^ 2)) * hγ2

theorem isSineGordon_breather (hω : ω ^ 2 < 1) (hω0 : ω ≠ 0) :
    IsSineGordon (sineGordonBreather ω) := by
  set η := √(1 - ω ^ 2) with hη
  have hη2 : η ^ 2 = 1 - ω ^ 2 := sq_sqrt (sub_pos.2 hω).le
  have h := isSineGordon_four_arctan (f := fun t _ => η * sin (ω * t))
    (g := fun _ x => ω * cosh (η * x))
    (ft := fun t _ => η * ω * cos (ω * t))
    (ftt := fun t _ => -(η * ω * ω) * sin (ω * t))
    (fx := fun _ _ => 0) (fxx := fun _ _ => 0) (gt := fun _ _ => 0) (gtt := fun _ _ => 0)
    (gx := fun _ x => ω * η * sinh (η * x)) (gxx := fun _ x => ω * η * η * cosh (η * x))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    (fun _ x => mul_ne_zero hω0 (cosh_pos _).ne')
    (fun t x => hasDerivAt_sin_mul _ _ _)
    (fun t x => (hasDerivAt_cos_mul _ _ _).congr_deriv (by ring))
    (fun t x => hasDerivAt_const _ _) (fun t x => hasDerivAt_const _ _)
    (fun t x => hasDerivAt_const _ _) (fun t x => hasDerivAt_const _ _)
    (fun t x => hasDerivAt_cosh_mul _ _ _) (fun t x => hasDerivAt_sinh_mul _ _ _)
    (fun t x => ?_)
  · exact h
  · have h1 := sin_sq_add_cos_sq (ω * t)
    have h2 := cosh_sq_sub_sinh_sq (η * x)
    set A := sin (ω * t)
    set A' := cos (ω * t)
    set S := sinh (η * x)
    set C := cosh (η * x)
    linear_combination (-(2 * η * A * ω * C * η ^ 2 * ω ^ 2)) * h1
      + (2 * η * A * ω * C * η ^ 2 * ω ^ 2) * h2
      + (η * A * ω * C * (η ^ 2 * A ^ 2 - ω ^ 2 * C ^ 2)) * hη2

end PhysicsMath.ClassicalFieldTheory.Solitons
