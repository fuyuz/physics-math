module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import PhysicsMath.Thermodynamics.StateFunctions.Maxwell

/-!
# The energy equation

How the internal energy and the heat capacity at constant volume depend on the volume, determined
by the equation of state `p(T, V)`. All results are in coordinates `(T, V)`.

## Physical assumptions
- The fundamental relation (`IsFundamentalRelation`).

## Main results
- `partialFst_energy_of_coords_TV`: `C_V = ∂U/∂T = T ∂S/∂T`
- `partialSnd_energy_of_coords_TV`: `∂U/∂V = T ∂p/∂T - p`
- `partialSnd_partialFst_energy`: `∂C_V/∂V = T ∂²p/∂T²`, for `S` twice continuously
  differentiable

## References
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., §7.4
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, Part 1, §16
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Thermodynamics.StateFunctions.IsFundamentalRelation

variable {Ω : Set (ℝ × ℝ)} {T p V S U : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

/-- In coordinates `(T, V)`: `∂U/∂T = T ∂S/∂T`. -/
theorem partialFst_energy_of_coords_TV (h : IsFundamentalRelation Ω T p V S U)
    (hT : Set.EqOn T Prod.fst Ω) (hV : Set.EqOn V Prod.snd Ω) (hx : x ∈ Ω) :
    partialFst U x = x.1 * partialFst S x := by
  rw [h.partialFst_energy hx, (partial_of_eqOn_snd h.isOpen hV hx).1, hT hx, mul_zero, sub_zero]

/-- **Energy equation**: in coordinates `(T, V)`, `∂U/∂V = T ∂p/∂T - p`. -/
theorem partialSnd_energy_of_coords_TV (h : IsFundamentalRelation Ω T p V S U)
    (hT : Set.EqOn T Prod.fst Ω) (hV : Set.EqOn V Prod.snd Ω) (hx : x ∈ Ω) :
    partialSnd U x = x.1 * partialFst p x - p x := by
  rw [h.partialSnd_energy hx, (partial_of_eqOn_snd h.isOpen hV hx).2, hT hx, mul_one,
    h.maxwell_of_coords_TV hT hV hx]

/-- If `S` is twice continuously differentiable, then `∂p/∂T` is differentiable, because it equals
`∂S/∂V`. -/
theorem differentiableAt_partialFst_pressure (h : IsFundamentalRelation Ω T p V S U)
    (hT : Set.EqOn T Prod.fst Ω) (hV : Set.EqOn V Prod.snd Ω) (hS : ContDiffOn ℝ 2 S Ω)
    (hx : x ∈ Ω) : DifferentiableAt ℝ (partialFst p) x := by
  have hn := h.isOpen.mem_nhds hx
  have hd : DifferentiableAt ℝ (fderiv ℝ S) x :=
    ((hS.fderiv_of_isOpen h.isOpen (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt hn
  refine (hd.clm_apply (differentiableAt_const ((0, 1) : ℝ × ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [hn] with y hy
  exact (h.maxwell_of_coords_TV hT hV hy).symm

/-- In coordinates `(T, V)`: `∂C_V/∂V = T ∂²p/∂T²`, where `C_V = ∂U/∂T`. -/
theorem partialSnd_partialFst_energy (h : IsFundamentalRelation Ω T p V S U)
    (hT : Set.EqOn T Prod.fst Ω) (hV : Set.EqOn V Prod.snd Ω) (hS : ContDiffOn ℝ 2 S Ω)
    (hx : x ∈ Ω) :
    partialSnd (partialFst U) x = x.1 * partialFst (partialFst p) x := by
  have hn := h.isOpen.mem_nhds hx
  have hd : DifferentiableAt ℝ (fderiv ℝ S) x :=
    ((hS.fderiv_of_isOpen h.isOpen (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt hn
  have h1 : partialFst U =ᶠ[𝓝 x] fun y => y.1 * fderiv ℝ S y (1, 0) := by
    filter_upwards [hn] with y hy
    exact h.partialFst_energy_of_coords_TV hT hV hy
  have h2 : (fun y => fderiv ℝ S y (0, 1)) =ᶠ[𝓝 x] partialFst p := by
    filter_upwards [hn] with y hy
    exact h.maxwell_of_coords_TV hT hV hy
  have hsym : fderiv ℝ (fderiv ℝ S) x (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ S) x (1, 0) (0, 1) :=
    (hS.contDiffAt hn).isSymmSndFDerivAt (by simp) _ _
  have h3 : fderiv ℝ (fun y => fderiv ℝ S y (1, 0)) x (0, 1) = partialFst (partialFst p) x := by
    rw [fderiv_clm_apply hd (differentiableAt_const _), partialFst, ← h2.fderiv_eq,
      fderiv_clm_apply hd (differentiableAt_const _)]
    simp [hsym]
  rw [partialSnd, h1.fderiv_eq,
    fderiv_fun_mul differentiableAt_fst (hd.clm_apply (differentiableAt_const _))]
  simp [h3, fderiv_fst]

end PhysicsMath.Thermodynamics.StateFunctions.IsFundamentalRelation
