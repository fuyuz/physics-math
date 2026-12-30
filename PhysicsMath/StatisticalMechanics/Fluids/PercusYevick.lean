module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Percus–Yevick equation for hard spheres: the factor function and the compressibility route

Hard spheres of diameter `1` at the packing fraction `η = πρ/6`. The Percus–Yevick closure says
that the direct correlation function `c(r)` vanishes for `r > 1`; the hard core says that the
total correlation function is `h(r) = -1` for `r < 1`. Baxter's factorization of the
Ornstein–Zernike equation expresses both functions through one function `Q` on `[0, 1]` with
`Q(1) = 0`:

`r h(r) = -Q'(r) + 12η ∫₀¹ (r - t) h(|r - t|) Q(t) dt`,
`r c(r) = -Q'(r) + 12η ∫_r^1 Q'(t) Q(t - r) dt`.

Inside the core the first equation determines `Q`, and then the second one gives `c` (Wertheim,
Thiele). The pressure follows from the compressibility equation `∂p/∂ρ = T (1 - ρ ĉ(0))`.

## Physical assumptions
- **The Percus–Yevick closure is an approximation.**
- Baxter's two equations are the input here. Their derivation from the Ornstein–Zernike equation
  is not formalized.

## Main results
- `IsBaxterFactor.eqOn_pyFactor`, `isBaxterFactor_pyFactor`: the factor function exists and is
  unique on `[0, 1]`
- `baxter_direct_eq`: the direct correlation function is a cubic polynomial inside the core
- `one_sub_integral_pyDirect`: `1 - ρ ĉ(0) = (1 + 2η)²/(1 - η)⁴`
- `hasDerivAt_pyCompressibility`: `p/(ρT) = (1 + η + η²)/(1 - η)³` by the compressibility route

## References
- J. K. Percus, G. J. Yevick, *Analysis of Classical Statistical Mechanics by Means of Collective
  Coordinates*, Phys. Rev. **110**, 1 (1958)
- M. S. Wertheim, *Exact Solution of the Percus-Yevick Integral Equation for Hard Spheres*,
  Phys. Rev. Lett. **10**, 321 (1963)
- E. Thiele, *Equation of State for Hard Spheres*, J. Chem. Phys. **39**, 474 (1963)
- R. J. Baxter, *Ornstein–Zernike Relation for a Disordered Fluid*, Aust. J. Phys. **21**, 563
  (1968)
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {η r t : ℝ} {Q : ℝ → ℝ}

private theorem integral_cubic (c0 c1 c2 c3 a b : ℝ) :
    ∫ t in a..b, c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3
      = c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 + c2 * (b ^ 3 - a ^ 3) / 3
        + c3 * (b ^ 4 - a ^ 4) / 4 := by
  have h : ∀ x : ℝ, HasDerivAt
      (fun t => c0 * t + c1 * t ^ 2 / 2 + c2 * t ^ 3 / 3 + c3 * t ^ 4 / 4)
      (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) x := fun x => by
    refine (((((hasDerivAt_id x).const_mul c0).add
      (((hasDerivAt_pow 2 x).const_mul c1).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul c2).div_const 3)).add
      (((hasDerivAt_pow 4 x).const_mul c3).div_const 4)).congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The coefficient `(1 + 2η)/(1 - η)²` of the factor function. -/
noncomputable def pyA (η : ℝ) : ℝ := (1 + 2 * η) / (1 - η) ^ 2

/-- The coefficient `-(3/2) η/(1 - η)²` of the factor function. -/
noncomputable def pyB (η : ℝ) : ℝ := -(3 / 2) * η / (1 - η) ^ 2

/-- Baxter's factor function `Q(t) = (A/2)(t² - 1) + B (t - 1)` on `[0, 1]`. -/
noncomputable def pyFactor (η t : ℝ) : ℝ := pyA η / 2 * (t ^ 2 - 1) + pyB η * (t - 1)

/-- A factor function of the Percus–Yevick equation: `Q` is continuous on `[0, 1]`, `Q(1) = 0`,
and Baxter's equation for `h` holds inside the core, where `h = -1`. -/
structure IsBaxterFactor (η : ℝ) (Q : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn Q (Icc 0 1)
  apply_one : Q 1 = 0
  differentiableAt : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ Q r
  core : ∀ r ∈ Ioo (0 : ℝ) 1,
    r * (-1) = -deriv Q r + 12 * η * ∫ t in (0 : ℝ)..1, (r - t) * (-1) * Q t

theorem hasDerivAt_pyFactor (η t : ℝ) : HasDerivAt (pyFactor η) (pyA η * t + pyB η) t := by
  refine (((((hasDerivAt_pow 2 t).sub_const 1).const_mul (pyA η / 2))).add
    (((hasDerivAt_id t).sub_const 1).const_mul (pyB η))).congr_deriv ?_
  push_cast
  ring

theorem continuous_pyFactor (η : ℝ) : Continuous (pyFactor η) := by
  unfold pyFactor
  fun_prop

/-- The two integrals of a quadratic factor function that enter Baxter's equation. -/
private theorem integral_quadratic (A B : ℝ) :
    ∫ t in (0 : ℝ)..1, A / 2 * (t ^ 2 - 1) + B * (t - 1) = -A / 3 - B / 2 := by
  have h : ∀ t : ℝ, A / 2 * (t ^ 2 - 1) + B * (t - 1)
      = (-A / 2 - B) + B * t + A / 2 * t ^ 2 + 0 * t ^ 3 := fun t => by ring
  simp_rw [h]
  rw [integral_cubic]
  ring

private theorem integral_mul_quadratic (A B : ℝ) :
    ∫ t in (0 : ℝ)..1, t * (A / 2 * (t ^ 2 - 1) + B * (t - 1)) = -A / 8 - B / 6 := by
  have h : ∀ t : ℝ, t * (A / 2 * (t ^ 2 - 1) + B * (t - 1))
      = 0 + (-A / 2 - B) * t + B * t ^ 2 + A / 2 * t ^ 3 := fun t => by ring
  simp_rw [h]
  rw [integral_cubic]
  ring

private theorem integral_core (hQ : ContinuousOn Q (Icc 0 1)) (r : ℝ) :
    ∫ t in (0 : ℝ)..1, (r - t) * (-1) * Q t
      = (∫ t in (0 : ℝ)..1, t * Q t) - r * ∫ t in (0 : ℝ)..1, Q t := by
  have hi : IntervalIntegrable Q volume 0 1 := hQ.intervalIntegrable_of_Icc zero_le_one
  have hi' : IntervalIntegrable (fun t => t * Q t) volume 0 1 :=
    (continuousOn_id.mul hQ).intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi' (hi.const_mul r)]
  exact intervalIntegral.integral_congr fun t _ => by ring

/-- **The factor function exists**: the polynomial `pyFactor` satisfies Baxter's equation inside
the core. -/
theorem isBaxterFactor_pyFactor (hη : η ≠ 1) : IsBaxterFactor η (pyFactor η) where
  continuousOn := (continuous_pyFactor η).continuousOn
  apply_one := by simp [pyFactor]
  differentiableAt r _ := (hasDerivAt_pyFactor η r).differentiableAt
  core r _ := by
    have h1 : 1 - η ≠ 0 := sub_ne_zero.2 hη.symm
    rw [(hasDerivAt_pyFactor η r).deriv, integral_core (continuous_pyFactor η).continuousOn]
    unfold pyFactor
    rw [integral_quadratic, integral_mul_quadratic]
    unfold pyA pyB
    field_simp
    ring

/-- **The factor function is unique**: Baxter's equation inside the core has no other solution
than `pyFactor`. -/
theorem IsBaxterFactor.eqOn_pyFactor (h : IsBaxterFactor η Q) (hη : η ≠ 1)
    (hη' : 1 + 2 * η ≠ 0) : EqOn Q (pyFactor η) (Icc 0 1) := by
  set A := 1 - 12 * η * ∫ t in (0 : ℝ)..1, Q t with hA
  set B := 12 * η * ∫ t in (0 : ℝ)..1, t * Q t with hB
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Q (A * x + B) x := fun x hx => by
    refine (h.differentiableAt x hx).hasDerivAt.congr_deriv ?_
    have h1 := h.core x hx
    rw [integral_core h.continuousOn] at h1
    rw [hA, hB]
    linear_combination h1
  have hQ : EqOn Q (fun t => A / 2 * (t ^ 2 - 1) + B * (t - 1)) (Icc 0 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp [h.apply_one]
    set g : ℝ → ℝ := fun t => Q t - (A / 2 * (t ^ 2 - 1) + B * (t - 1)) with hg
    have hg' : ∀ y ∈ Ioo x 1, HasDerivAt g 0 y := fun y hy => by
      have h2 := (((((hasDerivAt_pow 2 y).sub_const 1).const_mul (A / 2))).add
        (((hasDerivAt_id y).sub_const 1).const_mul B))
      refine ((hd y ⟨hx.1.trans_lt hy.1, hy.2⟩).sub h2).congr_deriv ?_
      push_cast
      ring
    have hgc : ContinuousOn g (Icc x 1) :=
      (h.continuousOn.mono (Icc_subset_Icc_left hx.1)).sub (by fun_prop)
    obtain ⟨y, _, hy⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hx1 hgc hg'
    have h1 : g 1 = 0 := by simp [hg, h.apply_one]
    rw [eq_div_iff (sub_pos.2 hx1).ne', zero_mul, h1, zero_sub, zero_eq_neg] at hy
    exact sub_eq_zero.1 hy
  -- the two constants
  have hI : ∫ t in (0 : ℝ)..1, Q t = -A / 3 - B / 2 := by
    rw [← integral_quadratic A B]
    exact intervalIntegral.integral_congr fun t ht => hQ (uIcc_of_le (zero_le_one' ℝ) ▸ ht)
  have hJ : ∫ t in (0 : ℝ)..1, t * Q t = -A / 8 - B / 6 := by
    rw [← integral_mul_quadratic A B]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have := hQ (uIcc_of_le (zero_le_one' ℝ) ▸ ht)
    simp only [this]
  have e1 : A = 1 - 12 * η * (-A / 3 - B / 2) := by rw [← hI]
  have e2 : B = 12 * η * (-A / 8 - B / 6) := by rw [← hJ]
  have h1 : 1 - η ≠ 0 := sub_ne_zero.2 hη.symm
  have hAv : A = pyA η := by
    rw [pyA, eq_div_iff (pow_ne_zero 2 h1)]
    linear_combination (1 + 2 * η) * e1 + 6 * η * e2
  have hBv : B = pyB η := by
    have h2 : B * (1 + 2 * η) = pyB η * (1 + 2 * η) := by
      have h3 : pyB η * (1 + 2 * η) = -(3 / 2) * η * pyA η := by
        unfold pyA pyB
        ring
      rw [h3, ← hAv]
      linear_combination e2
    exact mul_right_cancel₀ hη' h2
  intro x hx
  rw [hQ hx, pyFactor, ← hAv, ← hBv]

/-- The **Percus–Yevick direct correlation function** of hard spheres. -/
noncomputable def pyDirect (η r : ℝ) : ℝ :=
  if r < 1 then
    -((1 + 2 * η) ^ 2 / (1 - η) ^ 4 + 6 * η * (-(1 + η / 2) ^ 2 / (1 - η) ^ 4) * r
      + η / 2 * ((1 + 2 * η) ^ 2 / (1 - η) ^ 4) * r ^ 3)
  else 0

/-- **Baxter's equation for `c`**: inside the core the factor function gives the cubic polynomial
`pyDirect`. -/
theorem baxter_direct_eq (hη : η ≠ 1) (hr : r < 1) :
    r * pyDirect η r = -(pyA η * r + pyB η)
      + 12 * η * ∫ t in r..1, (pyA η * t + pyB η) * pyFactor η (t - r) := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.2 hη.symm
  set A := pyA η with hA
  set B := pyB η with hB
  have hp : ∀ t : ℝ, (A * t + B) * pyFactor η (t - r)
      = B * (A / 2 * (r ^ 2 - 1) - B * (r + 1))
        + (A * (A / 2 * (r ^ 2 - 1) - B * (r + 1)) + B * (B - A * r)) * t
        + (A * (B - A * r) + B * A / 2) * t ^ 2 + A * A / 2 * t ^ 3 := fun t => by
    rw [pyFactor, ← hA, ← hB]
    ring
  simp_rw [hp]
  rw [integral_cubic, pyDirect, ite_eq_left hr, hA, hB]
  unfold pyA pyB
  field_simp
  ring

/-- **The compressibility of the Percus–Yevick fluid**: since `ρ ĉ(0) = 24 η ∫₀¹ c(r) r² dr`,
`1 - ρ ĉ(0) = (1 + 2η)²/(1 - η)⁴`. -/
theorem one_sub_integral_pyDirect (hη : η ≠ 1) :
    1 - 24 * η * ∫ r in (0 : ℝ)..1, pyDirect η r * r ^ 2 = (1 + 2 * η) ^ 2 / (1 - η) ^ 4 := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.2 hη.symm
  set l1 := (1 + 2 * η) ^ 2 / (1 - η) ^ 4 with hl1
  set l2 := -(1 + η / 2) ^ 2 / (1 - η) ^ 4 with hl2
  have hi : ∫ r in (0 : ℝ)..1, pyDirect η r * r ^ 2
      = ∫ r in (0 : ℝ)..1,
        -(l1 + 6 * η * l2 * r + η / 2 * l1 * r ^ 3) * r ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx hm
    rw [uIoc_of_le zero_le_one] at hm
    rw [pyDirect, ite_eq_left (lt_of_le_of_ne hm.2 hx)]
  have hd : ∀ x : ℝ, HasDerivAt
      (fun r => -(l1 * r ^ 3 / 3 + 6 * η * l2 * r ^ 4 / 4 + η / 2 * l1 * r ^ 6 / 6))
      (-(l1 + 6 * η * l2 * x + η / 2 * l1 * x ^ 3) * x ^ 2) x := fun x => by
    refine (((((hasDerivAt_pow 3 x).const_mul l1).div_const 3).add
      (((hasDerivAt_pow 4 x).const_mul (6 * η * l2)).div_const 4)).add
      (((hasDerivAt_pow 6 x).const_mul (η / 2 * l1)).div_const 6)).neg.congr_deriv ?_
    push_cast
    ring
  rw [hi, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hl1, hl2]
  field_simp
  ring

/-- `p/(ρT)` of the Percus–Yevick fluid by the **compressibility route**. -/
noncomputable def pyCompressibilityFactor (η : ℝ) : ℝ := (1 + η + η ^ 2) / (1 - η) ^ 3

/-- **The compressibility route**: `∂(p/T)/∂ρ = 1 - ρ ĉ(0)`, written with `η = πρ/6`, holds for
`p/(ρT) = (1 + η + η²)/(1 - η)³`. -/
theorem hasDerivAt_pyCompressibility (hη : η ≠ 1) :
    HasDerivAt (fun x => x * pyCompressibilityFactor x)
      (1 - 24 * η * ∫ r in (0 : ℝ)..1, pyDirect η r * r ^ 2) η := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.2 hη.symm
  rw [one_sub_integral_pyDirect hη]
  have h := (hasDerivAt_id η).mul
    ((((hasDerivAt_id η).const_add 1).add (hasDerivAt_pow 2 η)).div
      (((hasDerivAt_id η).const_sub 1).pow 3) (pow_ne_zero 3 h1))
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, Pi.div_apply, id]
  push_cast
  field_simp
  ring

/-- The compressibility equation determines the pressure: a differentiable `p η/(ρT)` on
`[0, 1)` that vanishes at `η = 0` and has the derivative `1 - ρ ĉ(0)` is
`η pyCompressibilityFactor η`. -/
theorem eq_pyCompressibility {P : ℝ → ℝ} (h0 : P 0 = 0)
    (hP : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivAt P (1 - 24 * x * ∫ r in (0 : ℝ)..1, pyDirect x r * r ^ 2) x)
    (hη : η ∈ Ico (0 : ℝ) 1) : P η = η * pyCompressibilityFactor η := by
  have hd : ∀ x ∈ Icc 0 η, HasDerivAt (fun x => P x - x * pyCompressibilityFactor x) 0 x :=
    fun x hx => by
      have hx1 : x < 1 := hx.2.trans_lt hη.2
      exact ((hP x ⟨hx.1, hx1⟩).sub (hasDerivAt_pyCompressibility hx1.ne)).congr_deriv
        (sub_self _)
  have h := constant_of_has_deriv_right_zero
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt) η (right_mem_Icc.2 hη.1)
  simp only [h0, zero_mul, sub_zero] at h
  exact sub_eq_zero.1 h

end PhysicsMath.StatisticalMechanics.Fluids
