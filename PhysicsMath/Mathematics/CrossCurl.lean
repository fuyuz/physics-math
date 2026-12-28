module

public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.SpacetimeOperators

/-!
# Curl and divergence of products

Identities of vector calculus for fields on spacetime `(t, x₁, x₂, x₃)`, with the spatial operators
of `SpacetimeOperators`. Pure analysis; no physical assumption is used.

## Main definitions
- `convectiveDeriv a F`: `(a · ∇) F`

## Main results
- `spatialCurl_cross`: `∇ × (a × b) = (∇·b) a - (∇·a) b + (b·∇) a - (a·∇) b`
- `spatialCurl_cross_self`: `(∇ × B) × B = (B·∇) B - ∇ (B²/2)`
- `spatialCurl_spatialGradient`: `∇ × ∇f = 0`
- `spatialDiv_smul`: `∇ · (f F) = ∇f · F + f ∇ · F`
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace PhysicsMath.Mathematics

/-- The derivative `(a · ∇) F = a_j ∂_j F` of a field of vectors along the field `a`. -/
noncomputable def convectiveDeriv (a F : (Fin 4 → ℝ) → Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    Fin 3 → ℝ :=
  fun i => ∑ j, a x j * partialDeriv j.succ (fun y => F y i) x

variable {a b F : (Fin 4 → ℝ) → Fin 3 → ℝ} {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}

/-- `∇ × (a × b) = (∇·b) a - (∇·a) b + (b·∇) a - (a·∇) b`. -/
theorem spatialCurl_cross (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    spatialCurl (fun y => a y ⨯₃ b y) x
      = spatialDiv b x • a x - spatialDiv a x • b x + convectiveDeriv b a x
        - convectiveDeriv a b x := by
  have ha' := differentiableAt_pi.1 ha
  have hb' := differentiableAt_pi.1 hb
  have key : ∀ (μ : Fin 4) (i j k l : Fin 3),
      partialDeriv μ (fun y => a y i * b y j - a y k * b y l) x
        = partialDeriv μ (fun y => a y i) x * b x j + a x i * partialDeriv μ (fun y => b y j) x
          - (partialDeriv μ (fun y => a y k) x * b x l
            + a x k * partialDeriv μ (fun y => b y l) x) := by
    intro μ i j k l
    have h1 : DifferentiableAt ℝ (fun y => a y i * b y j) x := (ha' i).mul (hb' j)
    have h2 : DifferentiableAt ℝ (fun y => a y k * b y l) x := (ha' k).mul (hb' l)
    rw [partialDeriv_sub h1 h2, partialDeriv_mul (ha' i) (hb' j), partialDeriv_mul (ha' k) (hb' l)]
  funext i
  fin_cases i <;>
    simp [spatialCurl, cross_apply, key, convectiveDeriv, spatialDiv, Fin.sum_univ_three] <;>
    ring

/-- `(∇ × B) × B = (B·∇) B - ∇ (B²/2)`. -/
theorem spatialCurl_cross_self (hF : DifferentiableAt ℝ F x) :
    spatialCurl F x ⨯₃ F x
      = convectiveDeriv F F x - spatialGradient (fun y => F y ⬝ᵥ F y / 2) x := by
  have hF' := differentiableAt_pi.1 hF
  have hsq : ∀ i, DifferentiableAt ℝ (fun y => F y i * F y i) x := fun i => (hF' i).mul (hF' i)
  have hg : ∀ μ : Fin 4, partialDeriv μ (fun y => F y ⬝ᵥ F y / 2) x
      = ∑ i, F x i * partialDeriv μ (fun y => F y i) x := by
    intro μ
    have h : (fun y => F y ⬝ᵥ F y / 2) = fun y => (1 / 2 : ℝ) * ∑ i, F y i * F y i := by
      funext y
      rw [dotProduct]
      ring
    rw [h, partialDeriv_const_mul _ (DifferentiableAt.fun_sum fun i _ => hsq i),
      partialDeriv_sum fun i _ => hsq i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialDeriv_mul (hF' i) (hF' i)]
    ring
  funext i
  fin_cases i <;>
    simp [spatialCurl, cross_apply, convectiveDeriv, spatialGradient, hg, Fin.sum_univ_three] <;>
    ring

/-- `∇ × ∇f = 0` for a `C²` function. -/
theorem spatialCurl_spatialGradient (hf : ContDiff ℝ 2 f) (x : Fin 4 → ℝ) :
    spatialCurl (spatialGradient f) x = 0 := by
  funext i
  fin_cases i <;>
    simp only [spatialCurl, spatialGradient, Fin.reduceFinMk, Matrix.cons_val, Fin.reduceSucc,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.zero_apply] <;>
    exact sub_eq_zero.2 (partialDeriv_comm hf _ _ x)

/-- `∇ · (f F) = ∇f · F + f ∇ · F`. -/
theorem spatialDiv_smul (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    spatialDiv (fun y => f y • F y) x
      = spatialGradient f x ⬝ᵥ F x + f x * spatialDiv F x := by
  simp only [spatialDiv, spatialGradient, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => partialDeriv_mul hf (differentiableAt_pi.1 hF i)

end PhysicsMath.Mathematics
