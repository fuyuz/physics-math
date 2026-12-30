module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PhysicsMath.Mathematics.LaguerreRealIndex

/-!
# The radial equations of the Dirac atom and Sommerfeld's formula

For an electron of mass `M` in the potential energy `-ζ/r`, the two radial functions `G`, `F` of a
state of energy `E` with the angular quantum number `κ` obey

`G' = -(κ/r) G + (E + M + ζ/r) F`,  `F' = (κ/r) F + (M - E - ζ/r) G`

(see `Reduction.lean` for the way from Dirac's equation to these). Written as `y' = (A/r + B) y`
with `A = [[-κ, ζ], [-ζ, κ]]` and `B = [[0, E + M], [M - E, 0]]`, one has `A² = s²` with
`s = √(κ² - ζ²)`, `B² = M² - E²` and `AB + BA = -2 ζ E`. So the equations become equations of
second order with the form of the nonrelativistic radial equation, with `l (l + 1)` replaced by
`s (s ∓ 1)`, and are solved by Laguerre polynomials. The energies are those of Sommerfeld's formula
`E = M / √(1 + ζ²/(N + s)²)`.

## Physical assumptions
None beyond the equations `IsDiracRadialSolution`, which `Reduction.lean` derives from Dirac's
equation for the potential of a point charge. The charge of the nucleus, `ζ = Z α`, is an input.

## Conventions
`ħ = c = 1`. `κ` is real here; for the atom it is a nonzero integer with `|κ| = j + 1/2`.

## Main definitions
- `IsDiracRadialSolution M ζ E κ G F`: the radial equations for `r > 0`
- `diracExponent κ ζ`: `s = √(κ² - ζ²)`
- `sommerfeldEnergy M ζ ν`: `M / √(1 + ζ²/ν²)`
- `radialG`, `radialF`: the solutions with `N` nodes of the Laguerre polynomial

## Main results
- `IsDiracRadialSolution.hasDerivAt_deriv_fst`, `hasDerivAt_deriv_snd`: the equations of second
  order
- `IsDiracRadialSolution.hasDerivAt_combination`, `hasDerivAt_combination'`: on the eigenvectors of
  `A` these are the radial equations of the nonrelativistic atom
- `isDiracRadialSolution_of_secondOrder`: every solution `w` of the equation of second order gives a
  solution of the radial equations
- `isDiracRadialSolution_radial`: the solutions with Sommerfeld's energies
- `radial_eq_zero`, `exists_radial_ne_zero`: they are zero exactly for `N = 0`, `κ > 0`
- `integrableOn_sq_radial`: they are square integrable

## References
- W. Gordon, *Die Energieniveaus des Wasserstoffatoms nach der Diracschen Quantentheorie des
  Elektrons*, Z. Phys. 48, 11 (1928)
- C. G. Darwin, *The wave equations of the electron*, Proc. R. Soc. Lond. A 118, 654 (1928)
- A. Sommerfeld, *Zur Quantentheorie der Spektrallinien*, Ann. Phys. 356, 1 (1916)
- P. C. Martin, R. J. Glauber, *Relativistic Theory of Radiative Orbital Electron Capture*,
  Phys. Rev. 109, 1307 (1958), for the reduction to an equation of second order
-/

@[expose] public section

open Polynomial MeasureTheory Set
open scoped Topology

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Mathematics

/-- **The radial equations** of the Dirac atom for `r > 0`:
`G' = -(κ/r) G + (E + M + ζ/r) F`, `F' = (κ/r) F + (M - E - ζ/r) G`. -/
def IsDiracRadialSolution (M ζ E κ : ℝ) (G F : ℝ → ℝ) : Prop :=
  ∀ r, 0 < r → HasDerivAt G (-(κ / r) * G r + (E + M + ζ / r) * F r) r ∧
    HasDerivAt F (κ / r * F r + (M - E - ζ / r) * G r) r

/-- The exponent `s = √(κ² - ζ²)` of the solutions at the origin. -/
noncomputable def diracExponent (κ ζ : ℝ) : ℝ := √(κ ^ 2 - ζ ^ 2)

/-- **Sommerfeld's formula** `E = M / √(1 + ζ²/ν²)`, where `ν = N + s` for the states of the
Dirac atom. -/
noncomputable def sommerfeldEnergy (M ζ ν : ℝ) : ℝ := M / √(1 + ζ ^ 2 / ν ^ 2)

section Exponent

variable {κ ζ : ℝ}

theorem sq_sub_sq_pos (hζ : 0 ≤ ζ) (h : ζ < |κ|) : 0 < κ ^ 2 - ζ ^ 2 := by
  have h1 : ζ ^ 2 < |κ| ^ 2 := pow_lt_pow_left₀ h hζ two_ne_zero
  rw [sq_abs] at h1
  linarith

theorem diracExponent_pos (hζ : 0 ≤ ζ) (h : ζ < |κ|) : 0 < diracExponent κ ζ :=
  Real.sqrt_pos.2 (sq_sub_sq_pos hζ h)

theorem diracExponent_sq (hζ : 0 ≤ ζ) (h : ζ < |κ|) :
    diracExponent κ ζ ^ 2 = κ ^ 2 - ζ ^ 2 :=
  Real.sq_sqrt (sq_sub_sq_pos hζ h).le

end Exponent

/-! ### Sommerfeld's energies -/

section Energy

variable {M ζ ν : ℝ}

theorem sommerfeldEnergy_eq (hν : 0 < ν) :
    sommerfeldEnergy M ζ ν = M * ν / √(ν ^ 2 + ζ ^ 2) := by
  have h : 1 + ζ ^ 2 / ν ^ 2 = (ν ^ 2 + ζ ^ 2) / ν ^ 2 := by
    rw [add_div, div_self (pow_ne_zero 2 hν.ne')]
  rw [sommerfeldEnergy, h, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hν.le, div_div_eq_mul_div]

theorem sommerfeldEnergy_pos (hM : 0 < M) : 0 < sommerfeldEnergy M ζ ν :=
  div_pos hM (Real.sqrt_pos.2 (by positivity))

/-- `M² - E² = (M ζ)²/(ν² + ζ²)` for Sommerfeld's energy. -/
theorem sq_sub_sq_sommerfeldEnergy (hν : 0 < ν) :
    M ^ 2 - sommerfeldEnergy M ζ ν ^ 2 = (M * ζ / √(ν ^ 2 + ζ ^ 2)) ^ 2 := by
  have h : 0 < ν ^ 2 + ζ ^ 2 := by positivity
  rw [sommerfeldEnergy_eq hν, div_pow, div_pow, Real.sq_sqrt h.le]
  field_simp
  ring

/-- The rate of decay `√(M² - E²)` of the state of energy `E = sommerfeldEnergy M ζ ν`. -/
theorem sqrt_sq_sub_sommerfeldEnergy (hM : 0 ≤ M) (hζ : 0 ≤ ζ) (hν : 0 < ν) :
    √(M ^ 2 - sommerfeldEnergy M ζ ν ^ 2) = M * ζ / √(ν ^ 2 + ζ ^ 2) := by
  rw [sq_sub_sq_sommerfeldEnergy hν, Real.sqrt_sq (by positivity)]

/-- The condition of quantization `√(M² - E²) ν = ζ E`. -/
theorem sqrt_sq_sub_sommerfeldEnergy_mul (hM : 0 ≤ M) (hζ : 0 ≤ ζ) (hν : 0 < ν) :
    √(M ^ 2 - sommerfeldEnergy M ζ ν ^ 2) * ν = ζ * sommerfeldEnergy M ζ ν := by
  rw [sqrt_sq_sub_sommerfeldEnergy hM hζ hν, sommerfeldEnergy_eq hν]
  ring

theorem sqrt_sq_sub_sommerfeldEnergy_pos (hM : 0 < M) (hζ : 0 < ζ) (hν : 0 < ν) :
    0 < √(M ^ 2 - sommerfeldEnergy M ζ ν ^ 2) := by
  rw [sqrt_sq_sub_sommerfeldEnergy hM.le hζ.le hν]
  exact div_pos (mul_pos hM hζ) (Real.sqrt_pos.2 (by positivity))

end Energy

/-! ### The equations of second order -/

namespace IsDiracRadialSolution

variable {M ζ E κ μ : ℝ} {G F : ℝ → ℝ} {r : ℝ}

/-- The combination `ζ G - (κ + μ) F`, with `μ² = κ² - ζ²`, belongs to an eigenvector of `A`:
it satisfies `u' = μ u/r + v` with a combination `v` without the factor `1/r`. -/
theorem hasDerivAt_combination (h : IsDiracRadialSolution M ζ E κ G F)
    (hμ : μ ^ 2 = κ ^ 2 - ζ ^ 2) (hr : 0 < r) :
    HasDerivAt (fun r => ζ * G r - (κ + μ) * F r)
      (μ / r * (ζ * G r - (κ + μ) * F r)
        + (ζ * (E + M) * F r - (κ + μ) * (M - E) * G r)) r := by
  refine (((h r hr).1.const_mul ζ).sub ((h r hr).2.const_mul (κ + μ))).congr_deriv ?_
  have hr' := hr.ne'
  field_simp
  linear_combination F r * hμ

/-- **The radial equation of second order**: `u = ζ G - (κ + μ) F` with `μ = ±s` obeys
`u'' = [M² - E² - 2 ζ E/r + μ (μ - 1)/r²] u`. This is the equation of the nonrelativistic atom
with `l (l + 1)` replaced by `s (s ∓ 1)`. -/
theorem hasDerivAt_combination' (h : IsDiracRadialSolution M ζ E κ G F)
    (hμ : μ ^ 2 = κ ^ 2 - ζ ^ 2) (hr : 0 < r) :
    HasDerivAt (fun r => μ / r * (ζ * G r - (κ + μ) * F r)
        + (ζ * (E + M) * F r - (κ + μ) * (M - E) * G r))
      ((M ^ 2 - E ^ 2 - 2 * ζ * E / r + μ * (μ - 1) / r ^ 2)
        * (ζ * G r - (κ + μ) * F r)) r := by
  have hu := h.hasDerivAt_combination hμ hr
  have hdiv : HasDerivAt (fun r => μ / r) (-μ / r ^ 2) r := by
    refine ((hasDerivAt_const r μ).div (hasDerivAt_id r) hr.ne').congr_deriv ?_
    simp
  refine ((hdiv.mul hu).add (((h r hr).2.const_mul (ζ * (E + M))).sub
    ((h r hr).1.const_mul ((κ + μ) * (M - E))))).congr_deriv ?_
  have hr' := hr.ne'
  field_simp
  linear_combination (E - M) * r * G r * hμ

private theorem hasDerivAt_const_div (c : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r => c / r) (-c / r ^ 2) r := by
  refine ((hasDerivAt_const r c).div (hasDerivAt_id r) hr).congr_deriv ?_
  simp

/-- `G'' = [M² - E² - 2 ζ E/r + s²/r²] G - (A y)₁/r²`. -/
theorem hasDerivAt_deriv_fst (h : IsDiracRadialSolution M ζ E κ G F) (hr : 0 < r) :
    HasDerivAt (deriv G)
      ((M ^ 2 - E ^ 2 - 2 * ζ * E / r + (κ ^ 2 - ζ ^ 2) / r ^ 2) * G r
        - (-κ * G r + ζ * F r) / r ^ 2) r := by
  have he : deriv G =ᶠ[𝓝 r] fun r => -(κ / r) * G r + (E + M + ζ / r) * F r := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (h x hx).1.deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  refine (((hasDerivAt_const_div κ hr.ne').fun_neg.mul (h r hr).1).add
    (((hasDerivAt_const_div ζ hr.ne').const_add (E + M)).mul (h r hr).2)).congr_deriv ?_
  have hr' := hr.ne'
  field_simp
  ring

/-- `F'' = [M² - E² - 2 ζ E/r + s²/r²] F - (A y)₂/r²`. -/
theorem hasDerivAt_deriv_snd (h : IsDiracRadialSolution M ζ E κ G F) (hr : 0 < r) :
    HasDerivAt (deriv F)
      ((M ^ 2 - E ^ 2 - 2 * ζ * E / r + (κ ^ 2 - ζ ^ 2) / r ^ 2) * F r
        - (-ζ * G r + κ * F r) / r ^ 2) r := by
  have he : deriv F =ᶠ[𝓝 r] fun r => κ / r * F r + (M - E - ζ / r) * G r := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (h x hx).2.deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  refine (((hasDerivAt_const_div κ hr.ne').mul (h r hr).2).add
    (((hasDerivAt_const_div ζ hr.ne').const_sub (M - E)).mul (h r hr).1)).congr_deriv ?_
  have hr' := hr.ne'
  field_simp
  ring

end IsDiracRadialSolution

/-- **The solutions**: let `s² = κ² - ζ²` and let `w` solve
`w'' = [M² - E² - 2 ζ E/r + s (s - 1)/r²] w`. Then `y = (w' - s w/r) e + w B e` with
`e = (ζ, κ - s)`, for which `A e = -s e`, solves the radial equations. -/
theorem isDiracRadialSolution_of_secondOrder {M ζ E κ s : ℝ} (hs : s ^ 2 = κ ^ 2 - ζ ^ 2)
    {w w' : ℝ → ℝ} (hw : ∀ r, 0 < r → HasDerivAt w (w' r) r)
    (hw' : ∀ r, 0 < r → HasDerivAt w'
      ((M ^ 2 - E ^ 2 - 2 * ζ * E / r + s * (s - 1) / r ^ 2) * w r) r) :
    IsDiracRadialSolution M ζ E κ
      (fun r => ζ * (w' r - s / r * w r) + (E + M) * (κ - s) * w r)
      (fun r => (κ - s) * (w' r - s / r * w r) + (M - E) * ζ * w r) := by
  intro r hr
  have hdiv : HasDerivAt (fun r => s / r) (-s / r ^ 2) r := by
    refine ((hasDerivAt_const r s).div (hasDerivAt_id r) hr.ne').congr_deriv ?_
    simp
  have hD := (hw' r hr).sub (hdiv.mul (hw r hr))
  have hr' := hr.ne'
  constructor
  · refine ((hD.const_mul ζ).add ((hw r hr).const_mul ((E + M) * (κ - s)))).congr_deriv ?_
    field_simp
    linear_combination -(E + M) * r * w r * hs
  · refine ((hD.const_mul (κ - s)).add ((hw r hr).const_mul ((M - E) * ζ))).congr_deriv ?_
    field_simp
    linear_combination (r * w' r - s * w r) * hs

/-! ### The solutions with Laguerre polynomials -/

section Solutions

variable (M ζ κ : ℝ) (N : ℕ)

/-- The energy of the solution with a Laguerre polynomial of degree `N`:
`sommerfeldEnergy M ζ (N + s)`. -/
noncomputable def radialEnergy : ℝ := sommerfeldEnergy M ζ (N + diracExponent κ ζ)

/-- The rate of decay `λ = √(M² - E²)` of this solution. -/
noncomputable def radialRate : ℝ := √(M ^ 2 - radialEnergy M ζ κ N ^ 2)

/-- The polynomial `L(2 λ r)`, with the Laguerre polynomial of degree `N` and index `2s - 1`. -/
noncomputable def radialLaguerre : ℝ[X] :=
  (realLaguerre N (2 * diracExponent κ ζ - 1)).comp (C (2 * radialRate M ζ κ N) * X)

/-- The polynomial `λ (2 L'(2 λ r) - L(2 λ r))`, which belongs to `w' - s w/r`. -/
noncomputable def radialDeriv : ℝ[X] :=
  C (radialRate M ζ κ N)
    * (C 2 * (derivative (realLaguerre N (2 * diracExponent κ ζ - 1))).comp
        (C (2 * radialRate M ζ κ N) * X) - radialLaguerre M ζ κ N)

/-- The polynomial in `G`. -/
noncomputable def radialPolyG : ℝ[X] :=
  C ζ * radialDeriv M ζ κ N
    + C ((radialEnergy M ζ κ N + M) * (κ - diracExponent κ ζ)) * radialLaguerre M ζ κ N

/-- The polynomial in `F`. -/
noncomputable def radialPolyF : ℝ[X] :=
  C (κ - diracExponent κ ζ) * radialDeriv M ζ κ N
    + C ((M - radialEnergy M ζ κ N) * ζ) * radialLaguerre M ζ κ N

/-- The first radial function `G = r^s e^{-λ r} P(r)`. -/
noncomputable def radialG (r : ℝ) : ℝ :=
  r ^ diracExponent κ ζ * Real.exp (-radialRate M ζ κ N * r) * (radialPolyG M ζ κ N).eval r

/-- The second radial function `F = r^s e^{-λ r} Q(r)`. -/
noncomputable def radialF (r : ℝ) : ℝ :=
  r ^ diracExponent κ ζ * Real.exp (-radialRate M ζ κ N * r) * (radialPolyF M ζ κ N).eval r

variable {M ζ κ N}

private theorem index_pos (hζ : 0 < ζ) (h : ζ < |κ|) : 0 < (N : ℝ) + diracExponent κ ζ :=
  add_pos_of_nonneg_of_pos N.cast_nonneg (diracExponent_pos hζ.le h)

theorem radialRate_pos (hM : 0 < M) (hζ : 0 < ζ) (h : ζ < |κ|) : 0 < radialRate M ζ κ N :=
  sqrt_sq_sub_sommerfeldEnergy_pos hM hζ (index_pos hζ h)

private theorem radialRate_sq (hM : 0 < M) (hζ : 0 < ζ) (h : ζ < |κ|) :
    radialRate M ζ κ N ^ 2 = M ^ 2 - radialEnergy M ζ κ N ^ 2 :=
  Real.sq_sqrt (Real.sqrt_pos.1 (radialRate_pos (N := N) hM hζ h)).le

private theorem radialRate_mul (hM : 0 < M) (hζ : 0 < ζ) (h : ζ < |κ|) :
    radialRate M ζ κ N * (N + diracExponent κ ζ) = ζ * radialEnergy M ζ κ N :=
  sqrt_sq_sub_sommerfeldEnergy_mul hM.le hζ.le (index_pos hζ h)

/-- Laguerre's equation for `L(2 λ r)`. -/
private theorem radialLaguerre_equation (hζ : 0 ≤ ζ) (h : ζ < |κ|) (r : ℝ) :
    2 * radialRate M ζ κ N * r
        * (derivative (derivative (realLaguerre N (2 * diracExponent κ ζ - 1)))).eval
            (2 * radialRate M ζ κ N * r)
      + (2 * diracExponent κ ζ - 2 * radialRate M ζ κ N * r)
        * (derivative (realLaguerre N (2 * diracExponent κ ζ - 1))).eval
            (2 * radialRate M ζ κ N * r)
      + N * (realLaguerre N (2 * diracExponent κ ζ - 1)).eval (2 * radialRate M ζ κ N * r)
      = 0 := by
  have hs := diracExponent_pos hζ h
  have h1 := congrArg (eval (2 * radialRate M ζ κ N * r))
    (realLaguerre_equation N (α := 2 * diracExponent κ ζ - 1) (by linarith))
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero] at h1
  linear_combination h1

/-- **The solutions of the Dirac atom**: `radialG`, `radialF` solve the radial equations with
Sommerfeld's energy `M / √(1 + ζ²/(N + s)²)`. -/
theorem isDiracRadialSolution_radial (hM : 0 < M) (hζ : 0 < ζ) (h : ζ < |κ|) (N : ℕ) :
    IsDiracRadialSolution M ζ (radialEnergy M ζ κ N) κ (radialG M ζ κ N) (radialF M ζ κ N) := by
  set s := diracExponent κ ζ with hs
  set l := radialRate M ζ κ N with hl
  set L := realLaguerre N (2 * s - 1) with hL
  set w : ℝ → ℝ := fun r => r ^ s * Real.exp (-l * r) * L.eval (2 * l * r) with hw
  set D : ℝ → ℝ := fun r => r ^ s * Real.exp (-l * r)
    * (l * (2 * (derivative L).eval (2 * l * r) - L.eval (2 * l * r))) with hD
  have hbase : ∀ r : ℝ, 0 < r → HasDerivAt (fun r => r ^ s * Real.exp (-l * r))
      (r ^ s * Real.exp (-l * r) * (s / r - l)) r := by
    intro r hr
    have h1 := (Real.hasDerivAt_rpow_const (p := s) (Or.inl hr.ne')).mul
      ((hasDerivAt_id r).const_mul (-l)).exp
    refine h1.congr_deriv ?_
    rw [Real.rpow_sub_one hr.ne']
    simp only [id]
    ring
  have hcomp : ∀ (p : ℝ[X]) (r : ℝ), HasDerivAt (fun r => p.eval (2 * l * r))
      ((derivative p).eval (2 * l * r) * (2 * l)) r := by
    intro p r
    have h1 : HasDerivAt (fun r : ℝ => 2 * l * r) (2 * l) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * l)
    exact (p.hasDerivAt _).comp r h1
  have hw1 : ∀ r, 0 < r → HasDerivAt w (D r + s / r * w r) r := by
    intro r hr
    refine ((hbase r hr).mul (hcomp L r)).congr_deriv ?_
    simp only [hD, hw]
    ring
  have hw2 : ∀ r, 0 < r → HasDerivAt (fun r => D r + s / r * w r)
      ((M ^ 2 - radialEnergy M ζ κ N ^ 2 - 2 * ζ * radialEnergy M ζ κ N / r
        + s * (s - 1) / r ^ 2) * w r) r := by
    intro r hr
    have hD' := (hbase r hr).mul (((hcomp (derivative L) r).const_mul 2 |>.sub
      (hcomp L r)).const_mul l)
    have hdiv : HasDerivAt (fun r => s / r) (-s / r ^ 2) r := by
      refine ((hasDerivAt_const r s).div (hasDerivAt_id r) hr.ne').congr_deriv ?_
      simp
    refine (hD'.add (hdiv.mul (hw1 r hr))).congr_deriv ?_
    have hr' := hr.ne'
    have hq : ζ * radialEnergy M ζ κ N = l * (N + s) := (radialRate_mul hM hζ h).symm
    have hlag := radialLaguerre_equation (M := M) (N := N) hζ.le h r
    rw [← hs, ← hl, ← hL] at hlag
    rw [← radialRate_sq hM hζ h, ← hl, mul_assoc 2 ζ, hq]
    simp only [hD, hw, Pi.sub_apply]
    generalize eval (2 * l * r) L = a₀ at hlag ⊢
    generalize eval (2 * l * r) (derivative L) = a₁ at hlag ⊢
    generalize eval (2 * l * r) (derivative (derivative L)) = a₂ at hlag ⊢
    field_simp
    linear_combination 2 * l * r * hlag
  have hsol := isDiracRadialSolution_of_secondOrder (diracExponent_sq hζ.le h) hw1 hw2
  have hG : radialG M ζ κ N = fun r => ζ * (D r + s / r * w r - s / r * w r)
      + (radialEnergy M ζ κ N + M) * (κ - s) * w r := by
    funext r
    simp only [radialG, radialPolyG, radialDeriv, radialLaguerre, eval_add, eval_mul, eval_sub,
      eval_C, eval_comp, eval_X, ← hs, ← hl, ← hL, hD, hw]
    ring
  have hF : radialF M ζ κ N = fun r => (κ - s) * (D r + s / r * w r - s / r * w r)
      + (M - radialEnergy M ζ κ N) * ζ * w r := by
    funext r
    simp only [radialF, radialPolyF, radialDeriv, radialLaguerre, eval_add, eval_mul, eval_sub,
      eval_C, eval_comp, eval_X, ← hs, ← hl, ← hL, hD, hw]
    ring
  rw [hG, hF]
  exact hsol

/-! ### Vanishing -/

private theorem eval_zero_radialLaguerre : (radialLaguerre M ζ κ N).eval 0 = 1 := by
  rw [radialLaguerre, eval_comp, eval_mul, eval_X, mul_zero, eval_zero_realLaguerre]

private theorem eval_zero_radialDeriv (hM : 0 < M) (hζ : 0 < ζ) (h : ζ < |κ|) :
    (radialDeriv M ζ κ N).eval 0
      = -(ζ * radialEnergy M ζ κ N / diracExponent κ ζ) := by
  have hs := (diracExponent_pos hζ.le h).ne'
  rw [radialDeriv, eval_mul, eval_sub, eval_mul, eval_C, eval_C, eval_comp, eval_mul, eval_X,
    mul_zero, eval_zero_derivative_realLaguerre, eval_zero_radialLaguerre,
    ← radialRate_mul hM hζ h, sub_add_cancel]
  field_simp
  ring

/-- **The values of the polynomial `Q` at `0`**: `Q(0) = ζ (M s - E κ)/s`. -/
private theorem eval_zero_radialPolyF (hM : 0 < M) (hζ : 0 < ζ) (h : ζ < |κ|) :
    (radialPolyF M ζ κ N).eval 0
      = ζ * (M * diracExponent κ ζ - radialEnergy M ζ κ N * κ) / diracExponent κ ζ := by
  have hs := (diracExponent_pos hζ.le h).ne'
  rw [radialPolyF, eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_zero_radialDeriv hM hζ h,
    eval_zero_radialLaguerre]
  field_simp
  ring

/-- For `N = 0` and `κ > 0` both functions vanish: `e` lies in the kernel of `A/s + B/λ`. -/
theorem radial_eq_zero (hM : 0 < M) (hζ : 0 < ζ) (h : ζ < |κ|) (hκ : 0 < κ) (r : ℝ) :
    radialG M ζ κ 0 r = 0 ∧ radialF M ζ κ 0 r = 0 := by
  set s := diracExponent κ ζ with hs
  have hs0 : 0 < s := diracExponent_pos hζ.le h
  have hs2 : s ^ 2 = κ ^ 2 - ζ ^ 2 := diracExponent_sq hζ.le h
  have hsq : √(s ^ 2 + ζ ^ 2) = κ := by
    rw [hs2, sub_add_cancel, Real.sqrt_sq hκ.le]
  have hE : radialEnergy M ζ κ 0 = M * s / κ := by
    rw [radialEnergy, Nat.cast_zero, zero_add, ← hs, sommerfeldEnergy_eq hs0, hsq]
  have hl : radialRate M ζ κ 0 = M * ζ / κ := by
    rw [radialRate, radialEnergy, Nat.cast_zero, zero_add, ← hs,
      sqrt_sq_sub_sommerfeldEnergy hM.le hζ.le hs0, hsq]
  have hL : realLaguerre 0 (2 * s - 1) = 1 := by
    simp [realLaguerre, realLaguerreCoeff]
  have hκ' := hκ.ne'
  have hG : radialPolyG M ζ κ 0 = 0 := by
    have h0 : -(ζ * (M * ζ / κ)) + (M * s / κ + M) * (κ - s) = 0 := by
      field_simp
      linear_combination -M * hs2
    simp only [radialPolyG, radialDeriv, radialLaguerre, ← hs, hL, hE, hl, derivative_one,
      zero_comp, mul_zero, zero_sub, one_comp, mul_neg, mul_one, ← map_mul, ← map_neg, ← map_add,
      h0, map_zero]
  have hF : radialPolyF M ζ κ 0 = 0 := by
    have h0 : -((κ - s) * (M * ζ / κ)) + (M - M * s / κ) * ζ = 0 := by
      field_simp
      ring
    simp only [radialPolyF, radialDeriv, radialLaguerre, ← hs, hL, hE, hl, derivative_one,
      zero_comp, mul_zero, zero_sub, one_comp, mul_neg, mul_one, ← map_mul, ← map_neg, ← map_add,
      h0, map_zero]
  simp [radialG, radialF, hG, hF]

/-- Unless `N = 0` and `κ > 0`, the solution is not zero. -/
theorem exists_radial_ne_zero (hM : 0 < M) (hζ : 0 < ζ) (h : ζ < |κ|) (hN : κ < 0 ∨ N ≠ 0) :
    ∃ r, 0 < r ∧ radialF M ζ κ N r ≠ 0 := by
  have hs0 : 0 < diracExponent κ ζ := diracExponent_pos hζ.le h
  have h0 : (radialPolyF M ζ κ N).eval 0 ≠ 0 := by
    rw [eval_zero_radialPolyF hM hζ h]
    refine div_ne_zero (mul_ne_zero hζ.ne' ?_) hs0.ne'
    have hE : 0 < radialEnergy M ζ κ N := sommerfeldEnergy_pos hM
    rcases hN with hκ | hN
    · have := mul_neg_of_pos_of_neg hE hκ
      have := mul_pos hM hs0
      intro h0
      linarith
    rcases lt_or_ge κ 0 with hκ | hκ
    · have := mul_neg_of_pos_of_neg hE hκ
      have := mul_pos hM hs0
      intro h0
      linarith
    have hν : 0 < (N : ℝ) + diracExponent κ ζ := index_pos hζ h
    have hκ2 : √(diracExponent κ ζ ^ 2 + ζ ^ 2) = κ := by
      rw [diracExponent_sq hζ.le h, sub_add_cancel, Real.sqrt_sq hκ]
    have hκpos : 0 < κ := by
      rw [abs_of_nonneg hκ] at h
      exact hζ.trans h
    intro h1
    set s := diracExponent κ ζ with hs
    set ν := (N : ℝ) + s with hνdef
    have hsν : s < ν := by
      have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
      linarith
    have hq : 0 < √(ν ^ 2 + ζ ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [radialEnergy, ← hs, ← hνdef, sommerfeldEnergy_eq hν, sub_eq_zero,
      div_mul_eq_mul_div, eq_div_iff hq.ne', mul_assoc M, mul_assoc M] at h1
    have h2 := congrArg (· ^ 2) (mul_left_cancel₀ hM.ne' h1)
    simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ν ^ 2 + ζ ^ 2)] at h2
    have hs2 : s ^ 2 = κ ^ 2 - ζ ^ 2 := diracExponent_sq hζ.le h
    have h3 : ζ ^ 2 * (ν ^ 2 - s ^ 2) = 0 := by linear_combination -h2 + ν ^ 2 * hs2
    have h4 : 0 < ν ^ 2 - s ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hsν hs0.le two_ne_zero)
    exact (mul_pos (pow_pos hζ 2) h4).ne' h3
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), (radialPolyF M ζ κ N).eval r ≠ 0 :=
    (Polynomial.continuous _).continuousAt.eventually_ne h0
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ (radialPolyF M ζ κ N).eval r ≠ 0 :=
    eventually_mem_nhdsWithin.and (h1.filter_mono nhdsWithin_le_nhds)
  obtain ⟨r, hr, hr'⟩ := h2.exists
  exact ⟨r, hr, mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hr _).ne'
    (Real.exp_pos _).ne') hr'⟩

/-! ### Behaviour at the origin and at infinity -/

/-- `r^s e^{-λ r} p(r)` is bounded by a multiple of `r^s e^{-λ r/2}`. -/
private theorem exists_abs_radial_le (hM : 0 < M) (hζ : 0 < ζ) (h : ζ < |κ|) (p : ℝ[X]) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      |r ^ diracExponent κ ζ * Real.exp (-radialRate M ζ κ N * r) * p.eval r|
        ≤ C * (r ^ diracExponent κ ζ * Real.exp (-(radialRate M ζ κ N / 2) * r)) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_eval_mul_exp_le p (radialRate_pos (N := N) hM hζ h)
  refine ⟨C, hC, fun r hr => ?_⟩
  have h0 : 0 ≤ r ^ diracExponent κ ζ := Real.rpow_nonneg hr.le _
  rw [mul_assoc, mul_comm (Real.exp _), abs_mul, abs_of_nonneg h0, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hb r hr.le) h0

/-- The solutions are bounded by `C r^s e^{-λ r/2}`: they are of the order `r^s` at the origin and
decay exponentially. -/
theorem exists_abs_radialG_radialF_le (hM : 0 < M) (hζ : 0 < ζ) (h : ζ < |κ|) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      |radialG M ζ κ N r|
          ≤ C * (r ^ diracExponent κ ζ * Real.exp (-(radialRate M ζ κ N / 2) * r)) ∧
        |radialF M ζ κ N r|
          ≤ C * (r ^ diracExponent κ ζ * Real.exp (-(radialRate M ζ κ N / 2) * r)) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_radial_le (N := N) hM hζ h (radialPolyG M ζ κ N)
  obtain ⟨D, hD, hb'⟩ := exists_abs_radial_le (N := N) hM hζ h (radialPolyF M ζ κ N)
  refine ⟨C + D, add_nonneg hC hD, fun r hr => ?_⟩
  have h0 : 0 ≤ r ^ diracExponent κ ζ * Real.exp (-(radialRate M ζ κ N / 2) * r) :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le
  exact ⟨(hb r hr).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) h0),
    (hb' r hr).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) h0)⟩

theorem continuousOn_radialG : ContinuousOn (radialG M ζ κ N) (Ioi 0) := fun r hr =>
  (((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hr))).mul (by fun_prop)).mul
    (Polynomial.continuous _).continuousAt).continuousWithinAt

theorem continuousOn_radialF : ContinuousOn (radialF M ζ κ N) (Ioi 0) := fun r hr =>
  (((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hr))).mul (by fun_prop)).mul
    (Polynomial.continuous _).continuousAt).continuousWithinAt

/-- **The solutions are square integrable**: `∫₀^∞ (G² + F²) dr < ∞`. -/
theorem integrableOn_sq_radial (hM : 0 < M) (hζ : 0 < ζ) (h : ζ < |κ|) :
    IntegrableOn (fun r => radialG M ζ κ N r ^ 2 + radialF M ζ κ N r ^ 2) (Ioi 0) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_radialG_radialF_le (N := N) hM hζ h
  have hs := diracExponent_pos hζ.le h
  have hl := radialRate_pos (N := N) hM hζ h
  have hint : IntegrableOn
      (fun r => r ^ (2 * diracExponent κ ζ) * Real.exp (-radialRate M ζ κ N * r)) (Ioi 0) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2 * diracExponent κ ζ)
      (b := radialRate M ζ κ N) (by linarith) one_pos hl
    simpa only [Real.rpow_one] using h1
  refine (hint.const_mul (2 * C ^ 2)).mono' ?_ ?_
  · exact ((continuousOn_radialG.pow 2).add (continuousOn_radialF.pow 2)).aestronglyMeasurable
      measurableSet_Ioi
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
  have h1 : (r ^ diracExponent κ ζ * Real.exp (-(radialRate M ζ κ N / 2) * r)) ^ 2
      = r ^ (2 * diracExponent κ ζ) * Real.exp (-radialRate M ζ κ N * r) := by
    rw [mul_pow, pow_two, pow_two, ← Real.rpow_add hr, ← Real.exp_add, two_mul]
    congr 2
    ring
  have h2 : ∀ a : ℝ, |a| ≤ C * (r ^ diracExponent κ ζ
      * Real.exp (-(radialRate M ζ κ N / 2) * r)) → a ^ 2
        ≤ C ^ 2 * (r ^ (2 * diracExponent κ ζ) * Real.exp (-radialRate M ζ κ N * r)) := by
    intro a ha
    rw [← h1, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine (add_le_add (h2 _ (hb r hr).1) (h2 _ (hb r hr).2)).trans_eq ?_
  ring

end Solutions

end PhysicsMath.ParticlePhysics.DiracEquation
