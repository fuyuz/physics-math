module

public import PhysicsMath.Mathematics.PseudoRiemannian.Variation.FirstVariation

/-!
# The actions of gravity and of matter

Definitions used by the principle of stationary action for general relativity; no physical
assumption is made here.

The gravitational action is `S_g[g] = -(1/2κ) ∫ (R + 2Λ) √|det g| d⁴x`, for the signature
`(+,-,-,-)` and the sign conventions of `General/EinsteinEquation.lean`. The integral need not
converge, so it is used through its change under a variation `h` of compact support, `S_g[g + ε h] -
S_g[g]`.

## Inputs, definitions and assumptions
- **Input**: the gravitational action above (with the constants `κ` and `Λ`), and the matter action,
  given as its change `S_m[g + ε h] - S_m[g]` at fixed matter fields. It describes the system.
- **Definition**: the stress-energy tensor of the matter is its variation,
  `δS_m = -½ ∫ √|det g| T^ab h_ab d⁴x`, where `T^ab = g^ac T_cd g^db`.
- **Assumption**: stationarity of the total action (`Action/Postulates.lean`).

The equations of motion of the matter fields are not described.

## Main definitions
- `gravitationalActionChange`
- `MatterActionChange`, `IsStressEnergy`

## Main results
- `IsStressEnergy.unique`: the matter action determines the stress-energy tensor on the chart

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §93–§95
-/

@[expose] public section

open scoped Matrix ContDiff Topology
open MeasureTheory PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ} (g : ChartMetric n)

/-- The change `S_g[g + ε h] - S_g[g]` of the **gravitational action**
`S_g = -(1/2κ) ∫ (R + 2Λ) √|det g| d^n x` (the Einstein–Hilbert action with a cosmological
constant). -/
noncomputable def gravitationalActionChange (cosmologicalConstant coupling : ℝ)
    (h : g.Variation) (ε : ℝ) : ℝ :=
  -(1 / (2 * coupling)) * ∫ x, ((g.perturb h ε).hilbertDensity cosmologicalConstant x
    - g.hilbertDensity cosmologicalConstant x)

/-- A matter action, given as its change `S_m[g + ε h] - S_m[g]` under a variation `h` of the
metric, with the matter fields held fixed. It is an input that describes the matter. -/
abbrev MatterActionChange := g.Variation → ℝ → ℝ

/-- `T_μν` is the **stress-energy tensor** of the matter action: `δS_m = -½ ∫ √|det g| T^ab h_ab`,
with `T^ab = g^ac T_cd g^db`. A variation only sees the symmetric part of `T`, so `T` is required to
be symmetric. -/
structure IsStressEnergy (matter : MatterActionChange g)
    (T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop where
  isSymm : ∀ x ∈ g.domain, (T x).IsSymm
  continuousOn : ∀ a b, ContinuousOn (fun x => T x a b) g.domain
  /-- The defining property: the variation of the matter action. -/
  variation : ∀ h : g.Variation, HasDerivAt (matter h)
    (-(1 / 2) * ∫ x, g.volumeDensity x
      * (g.inverse x * T x * g.inverse x * h.toFun x).trace) 0

variable {g}

/-- `T^ab` is continuous on the chart if `T_ab` is. -/
theorem continuousOn_raise {T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hT : ∀ a b, ContinuousOn (fun x => T x a b) g.domain) (a b : Fin n) :
    ContinuousOn (fun x => (g.inverse x * T x * g.inverse x) a b) g.domain := by
  have hi : ∀ a b, ContinuousOn (fun x => g.inverse x a b) g.domain := fun a b x hx =>
    (g.smooth_inverse hx a b).continuousAt.continuousWithinAt
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun c _ =>
    (continuousOn_finsetSum _ fun d _ => (hi a d).mul (hT d c)).mul (hi c b)

/-- The matter action determines its stress-energy tensor on the chart. -/
theorem IsStressEnergy.unique {matter : MatterActionChange g}
    {T T' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hT : IsStressEnergy g matter T)
    (hT' : IsStressEnergy g matter T') {x : Fin n → ℝ} (hx : x ∈ g.domain) : T x = T' x := by
  set E : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun y => g.inverse y * (T y - T' y) * g.inverse y with hE
  have hsub : ∀ a b, ContinuousOn (fun y => (T y - T' y) a b) g.domain := fun a b =>
    (hT.continuousOn a b).sub (hT'.continuousOn a b)
  have h0 : E x = 0 := by
    refine g.eq_zero_of_integral_trace_mul_variation
      (continuousOn_raise (g := g) hsub) (fun y hy => ?_) (fun v => ?_) hx
    · change (g.inverse y * (T y - T' y) * g.inverse y)ᵀ
        = g.inverse y * (T y - T' y) * g.inverse y
      rw [Matrix.transpose_mul, Matrix.transpose_mul, g.inverse_transpose hy,
        Matrix.transpose_sub, (hT.isSymm y hy).eq, (hT'.isSymm y hy).eq, Matrix.mul_assoc]
    · have h1 := (hT.variation v).unique (hT'.variation v)
      have hi := g.integrable_volumeDensity_mul_trace v
        (continuousOn_raise (g := g) hT.continuousOn)
      have hi' := g.integrable_volumeDensity_mul_trace v
        (continuousOn_raise (g := g) hT'.continuousOn)
      have heq : (fun y => g.volumeDensity y * (E y * v.toFun y).trace)
          = fun y => g.volumeDensity y * (g.inverse y * T y * g.inverse y * v.toFun y).trace
            - g.volumeDensity y * (g.inverse y * T' y * g.inverse y * v.toFun y).trace :=
        funext fun y => by
          simp only [hE, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
          ring
      rw [heq, integral_sub hi hi', sub_eq_zero]
      exact mul_left_cancel₀ (by norm_num) h1
  have h2 := congrArg (fun M => g.toFun x * M * g.toFun x) h0
  simp only [hE, Matrix.mul_zero, Matrix.zero_mul] at h2
  rw [← sub_eq_zero]
  simpa only [Matrix.mul_assoc, g.inverse_mul hx, Matrix.mul_one, ← Matrix.mul_assoc (g.toFun x),
    g.mul_inverse hx, Matrix.one_mul] using h2

end PhysicsMath.Relativity.General
