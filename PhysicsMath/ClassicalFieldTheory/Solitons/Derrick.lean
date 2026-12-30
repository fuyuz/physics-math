module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Derrick's theorem

A static field `φ : ℝ^d → ℝ^N` with the energy `K + V`, `K = ½ ∫ |∇φ|²`, `V = ∫ U(φ)` and
`U ≥ 0`. Under `x ↦ φ(l x)` the energy becomes `l^(2-d) K + l^(-d) V`. A field whose energy is
stationary under this scaling has `(2 - d) K = d V`. For `d ≥ 3` both terms vanish, so the field
is a constant vacuum; for `d = 2` the potential energy vanishes; for `d = 1` the two parts are
equal (virial theorem). Hence a scalar field alone has no static solitons of finite energy in three
dimensions.

## Physical assumptions
The energy is an input that describes the system.

## Main definitions
- `gradientEnergy φ`, `potentialEnergy U φ`

## Main results
- `gradientEnergy_comp_smul`, `potentialEnergy_comp_smul`: the scaling of the two parts
- `derrick_virial`: `(2 - d) K = d V` if the energy is stationary under scaling
- `derrick_vacuum`: for `d ≥ 3` only the vacuum is left
- `derrick_two`, `derrick_one`

## Not covered
Gauge fields, terms of higher order in the derivatives and time-dependent solutions, which escape
the theorem.

## References
- G. H. Derrick, *Comments on Nonlinear Wave Equations as Models for Elementary Particles*,
  J. Math. Phys. **5**, 1252 (1964)
-/

@[expose] public section

open MeasureTheory Module PhysicsMath.Mathematics
open scoped Topology ContDiff

namespace PhysicsMath.ClassicalFieldTheory.Solitons

variable {d N : ℕ} {φ : (Fin d → ℝ) → Fin N → ℝ} {U : (Fin N → ℝ) → ℝ} {l : ℝ}

/-- The density `|∇φ|² = ∑_i ∑_a (∂_i φ_a)²`. -/
noncomputable def gradientDensity (φ : (Fin d → ℝ) → Fin N → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ a, partialDeriv i φ x a ^ 2

/-- The **gradient energy** `K = ½ ∫ |∇φ|²`. It is meaningful if the density is integrable. -/
noncomputable def gradientEnergy (φ : (Fin d → ℝ) → Fin N → ℝ) : ℝ :=
  1 / 2 * ∫ x, gradientDensity φ x

/-- The **potential energy** `V = ∫ U(φ)`. It is meaningful if the density is integrable. -/
noncomputable def potentialEnergy (U : (Fin N → ℝ) → ℝ) (φ : (Fin d → ℝ) → Fin N → ℝ) : ℝ :=
  ∫ x, U (φ x)

private theorem partialDeriv_comp_smul (c : ℝ) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (fun y => φ (c • y)) x = c • partialDeriv i φ (c • x) := by
  rw [partialDeriv, fderiv_comp_smul, smul_apply, partialDeriv]

private theorem integral_comp_smul_pi (f : (Fin d → ℝ) → ℝ) (hl : 0 < l) :
    ∫ x, f (l • x) = (l ^ d)⁻¹ * ∫ x, f x := by
  rw [Measure.integral_comp_smul, finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos hl d)),
    smul_eq_mul]

/-- `K(φ(l ·)) = l² l^(-d) K(φ)`. -/
theorem gradientEnergy_comp_smul (hl : 0 < l) :
    gradientEnergy (fun x => φ (l • x)) = l ^ 2 / l ^ d * gradientEnergy φ := by
  have h : ∀ x, gradientDensity (fun x => φ (l • x)) x = l ^ 2 * gradientDensity φ (l • x) := by
    intro x
    simp only [gradientDensity, partialDeriv_comp_smul, Pi.smul_apply, smul_eq_mul, mul_pow,
      Finset.mul_sum]
  unfold gradientEnergy
  simp only [h]
  rw [integral_const_mul, integral_comp_smul_pi (gradientDensity φ) hl]
  ring

/-- `V(φ(l ·)) = l^(-d) V(φ)`. -/
theorem potentialEnergy_comp_smul (hl : 0 < l) :
    potentialEnergy U (fun x => φ (l • x)) = (l ^ d)⁻¹ * potentialEnergy U φ :=
  integral_comp_smul_pi (fun x => U (φ x)) hl

/-- **The virial theorem of Derrick**: if the energy of `x ↦ φ(l x)` is stationary at `l = 1`,
then `(2 - d) K = d V`. -/
theorem derrick_virial
    (h : HasDerivAt (fun l : ℝ => gradientEnergy (fun x => φ (l • x))
      + potentialEnergy U (fun x => φ (l • x))) 0 1) :
    (2 - (d : ℝ)) * gradientEnergy φ = d * potentialEnergy U φ := by
  have hpow : HasDerivAt (fun l : ℝ => l ^ d) d 1 := by simpa using hasDerivAt_pow d (1 : ℝ)
  have hd := (((hasDerivAt_pow 2 (1 : ℝ)).fun_div hpow (by simp)).mul_const
    (gradientEnergy φ)).add ((hpow.fun_inv (by simp)).mul_const (potentialEnergy U φ))
  have h' : HasDerivAt (fun l : ℝ => l ^ 2 / l ^ d * gradientEnergy φ
      + (l ^ d)⁻¹ * potentialEnergy U φ) 0 1 := by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with l hl
    rw [gradientEnergy_comp_smul hl, potentialEnergy_comp_smul hl]
  have := hd.unique h'
  push_cast at this
  simp only [one_pow, mul_one, div_one] at this
  linear_combination this

/-- **Derrick's theorem**: in three or more dimensions a field of finite energy whose energy is
stationary under scaling is a constant that is a zero of the potential. -/
theorem derrick_vacuum (hd : 3 ≤ d) (hφ : ContDiff ℝ 1 φ) (hU : Continuous U)
    (hU0 : ∀ y, 0 ≤ U y) (hK : Integrable (gradientDensity φ))
    (hV : Integrable fun x => U (φ x))
    (h : HasDerivAt (fun l : ℝ => gradientEnergy (fun x => φ (l • x))
      + potentialEnergy U (fun x => φ (l • x))) 0 1) :
    ∃ c, φ = (fun _ => c) ∧ U c = 0 := by
  have hv := derrick_virial h
  have hρ0 : ∀ x, 0 ≤ gradientDensity φ x := fun x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hK0 : 0 ≤ gradientEnergy φ := mul_nonneg (by norm_num) (integral_nonneg hρ0)
  have hV0 : 0 ≤ potentialEnergy U φ := integral_nonneg fun x => hU0 _
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hVz : potentialEnergy U φ = 0 := by nlinarith
  have hKz : gradientEnergy φ = 0 := by nlinarith
  have hρc : Continuous (gradientDensity φ) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => ?_
    exact ((continuous_apply a).comp (continuous_partialDeriv hφ)).pow 2
  have hρ : gradientDensity φ = 0 :=
    (hρc.ae_eq_iff_eq volume continuous_zero).1
      ((integral_eq_zero_iff_of_nonneg hρ0 hK).1
        ((mul_eq_zero.1 hKz).resolve_left (by norm_num)))
  have hpd : ∀ x i, partialDeriv i φ x = 0 := by
    intro x i
    funext a
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun a _ => sq_nonneg (partialDeriv i φ x a)).1 (congrFun hρ x) i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 h1 a (Finset.mem_univ a))
  have hfd : ∀ x, fderiv ℝ φ x = 0 := fun x => by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [fderiv_apply_eq_sum]
    simp [hpd]
  have hconst : φ = fun _ => φ 0 :=
    funext fun x => is_const_of_fderiv_eq_zero (hφ.differentiable one_ne_zero) hfd x 0
  refine ⟨φ 0, hconst, ?_⟩
  have hVc : Continuous fun x => U (φ x) := hU.comp hφ.continuous
  have hz := (hVc.ae_eq_iff_eq volume continuous_zero).1
    ((integral_eq_zero_iff_of_nonneg (fun x => hU0 _) hV).1 hVz)
  exact congrFun hz 0

/-- **In two dimensions** the potential energy of a stationary field vanishes: the field takes only
values at which the potential is zero. -/
theorem derrick_two {φ : (Fin 2 → ℝ) → Fin N → ℝ} (hφ : Continuous φ) (hU : Continuous U)
    (hU0 : ∀ y, 0 ≤ U y) (hV : Integrable fun x => U (φ x))
    (h : HasDerivAt (fun l : ℝ => gradientEnergy (fun x => φ (l • x))
      + potentialEnergy U (fun x => φ (l • x))) 0 1) (x : Fin 2 → ℝ) : U (φ x) = 0 := by
  have hv := derrick_virial h
  have hVz : potentialEnergy U φ = 0 := by
    norm_num at hv
    linarith
  have hVc : Continuous fun x => U (φ x) := hU.comp hφ
  exact congrFun ((hVc.ae_eq_iff_eq volume continuous_zero).1
    ((integral_eq_zero_iff_of_nonneg (fun x => hU0 _) hV).1 hVz)) x

/-- **In one dimension** the two parts of the energy of a stationary field are equal. -/
theorem derrick_one {φ : (Fin 1 → ℝ) → Fin N → ℝ}
    (h : HasDerivAt (fun l : ℝ => gradientEnergy (fun x => φ (l • x))
      + potentialEnergy U (fun x => φ (l • x))) 0 1) :
    gradientEnergy φ = potentialEnergy U φ := by
  have hv := derrick_virial h
  norm_num at hv
  exact hv

end PhysicsMath.ClassicalFieldTheory.Solitons
