module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import PhysicsMath.Thermodynamics.StateFunctions.Postulates

/-!
# The Maxwell relations

All follow from one identity, `dT ∧ dS = dp ∧ dV`, which says that `d(dU) = 0`. Since `S` and `V`
are only once differentiable, the symmetry of second derivatives is applied not to `U` but to
`U - T(x) S + p(x) V`, whose derivative `(T - T(x)) dS - (p - p(x)) dV` is differentiable at `x`.

## Physical assumptions
- The fundamental relation (`IsFundamentalRelation`).

## Main results
- `jacobian_temperature_entropy`: `∂(T, S) = ∂(p, V)`
- `maxwell_SV`, `maxwell_Sp`, `maxwell_TV`, `maxwell_Tp`: the four Maxwell relations, for
  `derivAtConst`, in any coordinates
- `maxwell_of_coords_SV`, ...: the same in adapted coordinates

## References
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., §7.1
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace PhysicsMath.Thermodynamics.StateFunctions

/-- If `φ` is differentiable and vanishes at `x` and `ψ` is only continuous there, then `φ • ψ` is
differentiable at `x`. -/
theorem hasFDerivAt_smul_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {ψ : E → F} {x : E}
    (hφ : HasFDerivAt φ φ' x) (h0 : φ x = 0) (hψ : ContinuousAt ψ x) :
    HasFDerivAt (fun y => φ y • ψ y) (φ'.smulRight (ψ x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hφ' := hasFDerivAt_iff_isLittleO_nhds_zero.1 hφ
  have hψ0 : (fun h : E => ψ (x + h) - ψ x) =o[𝓝 0] (fun _ => (1 : ℝ)) := by
    rw [isLittleO_one_iff, tendsto_sub_nhds_zero_iff]
    refine hψ.tendsto.comp ?_
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0 : E)))
  have hO : (fun h : E => φ (x + h)) =O[𝓝 0] (fun h => h) := by
    refine (hφ'.isBigO.add (φ'.isBigO_id (𝓝 0))).congr_left fun h => ?_
    simp [h0]
  have h1 : (fun h : E => φ (x + h) • (ψ (x + h) - ψ x)) =o[𝓝 0] (fun h => h) := by
    refine (hO.norm_right.smul_isLittleO hψ0).trans_isBigO ?_
    simpa using (isBigO_refl (fun h : E => h) (𝓝 0)).norm_left
  have h2 : (fun h : E => (φ (x + h) - φ x - φ' h) • ψ x) =o[𝓝 0] (fun h => h) := by
    refine (hφ'.norm_right.smul_isBigO (isBigO_const_const (ψ x) (one_ne_zero' ℝ) (𝓝
        0))).trans_isBigO ?_
    simpa using (isBigO_refl (fun h : E => h) (𝓝 0)).norm_left
  refine (h1.add h2).congr_left fun h => ?_
  simp only [h0, ContinuousLinearMap.smulRight_apply, sub_zero, zero_smul]
  module

namespace IsFundamentalRelation

variable {Ω : Set (ℝ × ℝ)} {T p V S U : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

/-- `dT ∧ dS = dp ∧ dV`, evaluated on two tangent vectors. -/
theorem wedge_temperature_entropy (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω)
    (v w : ℝ × ℝ) :
    fderiv ℝ T x v * fderiv ℝ S x w - fderiv ℝ T x w * fderiv ℝ S x v
      = fderiv ℝ p x v * fderiv ℝ V x w - fderiv ℝ p x w * fderiv ℝ V x v := by
  have hn := h.isOpen.mem_nhds hx
  have hW : ∀ᶠ y in 𝓝 x, HasFDerivAt (fun z => U z - T x * S z + p x * V z)
      ((T y - T x) • fderiv ℝ S y - (p y - p x) • fderiv ℝ V y) y := by
    filter_upwards [hn] with y hy
    refine (((h.fundamental y hy).sub ((h.differentiableAt_entropy hy).hasFDerivAt.const_mul
      (T x))).add ((h.differentiableAt_volume hy).hasFDerivAt.const_mul (p x))).congr_fderiv ?_
    module
  have hS : ContinuousAt (fderiv ℝ S) x :=
    (h.contDiffOn_entropy.continuousOn_fderiv_of_isOpen h.isOpen le_rfl).continuousAt hn
  have hV : ContinuousAt (fderiv ℝ V) x :=
    (h.contDiffOn_volume.continuousOn_fderiv_of_isOpen h.isOpen le_rfl).continuousAt hn
  have h' := (hasFDerivAt_smul_of_eq_zero
      ((h.differentiableAt_temperature hx).hasFDerivAt.sub_const (T x)) (sub_self _) hS).sub
    (hasFDerivAt_smul_of_eq_zero
      ((h.differentiableAt_pressure hx).hasFDerivAt.sub_const (p x)) (sub_self _) hV)
  have := second_derivative_symmetric_of_eventually hW h' v w
  simp only [_root_.sub_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    smul_eq_mul] at this
  linear_combination this

/-- **The master identity** of the Maxwell relations: `∂(T, S) = ∂(p, V)`. -/
theorem jacobian_temperature_entropy (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    jacobian T S x = jacobian p V x :=
  h.wedge_temperature_entropy hx (1, 0) (0, 1)

/-- Maxwell relation `(∂T/∂V)_S = -(∂p/∂S)_V`. -/
theorem maxwell_SV (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    derivAtConst T V S x = -derivAtConst p S V x := by
  rw [derivAtConst, derivAtConst, h.jacobian_temperature_entropy hx, jacobian_swap V S, div_neg,
      neg_neg]

/-- Maxwell relation `(∂T/∂p)_S = (∂V/∂S)_p`. -/
theorem maxwell_Sp (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    derivAtConst T p S x = derivAtConst V S p x := by
  rw [derivAtConst, derivAtConst, h.jacobian_temperature_entropy hx, jacobian_swap p V,
    jacobian_swap p S, neg_div_neg_eq]

/-- Maxwell relation `(∂S/∂V)_T = (∂p/∂T)_V`. -/
theorem maxwell_TV (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    derivAtConst S V T x = derivAtConst p T V x := by
  rw [derivAtConst, derivAtConst, ← h.jacobian_temperature_entropy hx, jacobian_swap T S,
    jacobian_swap T V, neg_div_neg_eq]

/-- Maxwell relation `(∂S/∂p)_T = -(∂V/∂T)_p`. -/
theorem maxwell_Tp (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    derivAtConst S p T x = -derivAtConst V T p x := by
  rw [derivAtConst, derivAtConst, jacobian_swap T S, h.jacobian_temperature_entropy hx,
    jacobian_swap p V, jacobian_swap T p, neg_div_neg_eq, neg_div, neg_neg]

/-- In coordinates `(S, V)`: `∂T/∂V = -∂p/∂S`. -/
theorem maxwell_of_coords_SV (h : IsFundamentalRelation Ω T p V S U)
    (hS : Set.EqOn S Prod.fst Ω) (hV : Set.EqOn V Prod.snd Ω) (hx : x ∈ Ω) :
    partialSnd T x = -partialFst p x := by
  rw [← derivAtConst_snd h.isOpen hV hS hx, ← derivAtConst_fst h.isOpen hS hV hx,
    h.maxwell_SV hx]

/-- In coordinates `(S, p)`: `∂T/∂p = ∂V/∂S`. -/
theorem maxwell_of_coords_Sp (h : IsFundamentalRelation Ω T p V S U)
    (hS : Set.EqOn S Prod.fst Ω) (hp : Set.EqOn p Prod.snd Ω) (hx : x ∈ Ω) :
    partialSnd T x = partialFst V x := by
  rw [← derivAtConst_snd h.isOpen hp hS hx, ← derivAtConst_fst h.isOpen hS hp hx,
    h.maxwell_Sp hx]

/-- In coordinates `(T, V)`: `∂S/∂V = ∂p/∂T`. -/
theorem maxwell_of_coords_TV (h : IsFundamentalRelation Ω T p V S U)
    (hT : Set.EqOn T Prod.fst Ω) (hV : Set.EqOn V Prod.snd Ω) (hx : x ∈ Ω) :
    partialSnd S x = partialFst p x := by
  rw [← derivAtConst_snd h.isOpen hV hT hx, ← derivAtConst_fst h.isOpen hT hV hx,
    h.maxwell_TV hx]

/-- In coordinates `(T, p)`: `∂S/∂p = -∂V/∂T`. -/
theorem maxwell_of_coords_Tp (h : IsFundamentalRelation Ω T p V S U)
    (hT : Set.EqOn T Prod.fst Ω) (hp : Set.EqOn p Prod.snd Ω) (hx : x ∈ Ω) :
    partialSnd S x = -partialFst V x := by
  rw [← derivAtConst_snd h.isOpen hp hT hx, ← derivAtConst_fst h.isOpen hT hp hx,
    h.maxwell_Tp hx]

end IsFundamentalRelation

end PhysicsMath.Thermodynamics.StateFunctions
