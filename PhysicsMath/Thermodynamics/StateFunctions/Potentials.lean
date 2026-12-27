module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import PhysicsMath.Thermodynamics.StateFunctions.Postulates

/-!
# The thermodynamic potentials

The enthalpy `H = U + p V`, the free energy `F = U - T S` and the Gibbs energy `G = H - T S`,
their differentials, and the derivatives of the potentials in their natural coordinates.
Conversely, any twice continuously differentiable function `F(T, V)` defines `S`, `p` and `U` that
satisfy the fundamental relation, so one function determines all others.

## Physical assumptions
- The fundamental relation (`IsFundamentalRelation`).

## Main results
- `hasFDerivAt_enthalpy`, `hasFDerivAt_freeEnergy`, `hasFDerivAt_gibbsEnergy`:
  `dH = T dS + V dp`, `dF = -S dT - p dV`, `dG = -S dT + V dp`
- `of_coords_SV_energy`, `of_coords_Sp_enthalpy`, `of_coords_TV_freeEnergy`,
  `of_coords_Tp_gibbsEnergy`: the derivatives of a potential in its natural coordinates
- `isFundamentalRelation_of_freeEnergy`: the converse, from a free energy `F(T, V)`

## References
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., Ch. 5, 6
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.StateFunctions

variable {Ω : Set (ℝ × ℝ)} {T p V S U F : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

/-- The enthalpy `H = U + p V`. -/
def enthalpy (U p V : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun x => U x + p x * V x

/-- The (Helmholtz) free energy `F = U - T S`. -/
def freeEnergy (U T S : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun x => U x - T x * S x

/-- The Gibbs energy `G = H - T S = U + p V - T S`. -/
def gibbsEnergy (U p V T S : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun x => enthalpy U p V x - T x * S x

namespace IsFundamentalRelation

/-- `dH = T dS + V dp`. -/
theorem hasFDerivAt_enthalpy (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    HasFDerivAt (enthalpy U p V) (T x • fderiv ℝ S x + V x • fderiv ℝ p x) x := by
  refine ((h.fundamental x hx).add ((h.differentiableAt_pressure hx).hasFDerivAt.mul
    (h.differentiableAt_volume hx).hasFDerivAt)).congr_fderiv ?_
  module

/-- `dF = -S dT - p dV`. -/
theorem hasFDerivAt_freeEnergy (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    HasFDerivAt (freeEnergy U T S) (-(S x • fderiv ℝ T x) - p x • fderiv ℝ V x) x := by
  refine ((h.fundamental x hx).sub ((h.differentiableAt_temperature hx).hasFDerivAt.mul
    (h.differentiableAt_entropy hx).hasFDerivAt)).congr_fderiv ?_
  module

/-- `dG = -S dT + V dp`. -/
theorem hasFDerivAt_gibbsEnergy (h : IsFundamentalRelation Ω T p V S U) (hx : x ∈ Ω) :
    HasFDerivAt (gibbsEnergy U p V T S) (-(S x • fderiv ℝ T x) + V x • fderiv ℝ p x) x := by
  refine ((h.hasFDerivAt_enthalpy hx).sub ((h.differentiableAt_temperature hx).hasFDerivAt.mul
    (h.differentiableAt_entropy hx).hasFDerivAt)).congr_fderiv ?_
  module

/-- In coordinates `(S, V)`: `T = ∂U/∂S` and `p = -∂U/∂V`. -/
theorem of_coords_SV_energy (h : IsFundamentalRelation Ω T p V S U)
    (hS : Set.EqOn S Prod.fst Ω) (hV : Set.EqOn V Prod.snd Ω) (hx : x ∈ Ω) :
    T x = partialFst U x ∧ p x = -partialSnd U x := by
  simp [h.partialFst_energy hx, h.partialSnd_energy hx, partial_of_eqOn_fst h.isOpen hS hx,
    partial_of_eqOn_snd h.isOpen hV hx]

/-- In coordinates `(S, p)`: `T = ∂H/∂S` and `V = ∂H/∂p`. -/
theorem of_coords_Sp_enthalpy (h : IsFundamentalRelation Ω T p V S U)
    (hS : Set.EqOn S Prod.fst Ω) (hp : Set.EqOn p Prod.snd Ω) (hx : x ∈ Ω) :
    T x = partialFst (enthalpy U p V) x ∧ V x = partialSnd (enthalpy U p V) x := by
  have hS' := partial_of_eqOn_fst h.isOpen hS hx
  have hp' := partial_of_eqOn_snd h.isOpen hp hx
  simp only [partialFst, partialSnd] at hS' hp'
  simp [partialFst, partialSnd, (h.hasFDerivAt_enthalpy hx).fderiv, hS', hp']

/-- In coordinates `(T, V)`: `S = -∂F/∂T` and `p = -∂F/∂V`. -/
theorem of_coords_TV_freeEnergy (h : IsFundamentalRelation Ω T p V S U)
    (hT : Set.EqOn T Prod.fst Ω) (hV : Set.EqOn V Prod.snd Ω) (hx : x ∈ Ω) :
    S x = -partialFst (freeEnergy U T S) x ∧ p x = -partialSnd (freeEnergy U T S) x := by
  have hT' := partial_of_eqOn_fst h.isOpen hT hx
  have hV' := partial_of_eqOn_snd h.isOpen hV hx
  simp only [partialFst, partialSnd] at hT' hV'
  simp [partialFst, partialSnd, (h.hasFDerivAt_freeEnergy hx).fderiv, hT', hV']

/-- In coordinates `(T, p)`: `S = -∂G/∂T` and `V = ∂G/∂p`. -/
theorem of_coords_Tp_gibbsEnergy (h : IsFundamentalRelation Ω T p V S U)
    (hT : Set.EqOn T Prod.fst Ω) (hp : Set.EqOn p Prod.snd Ω) (hx : x ∈ Ω) :
    S x = -partialFst (gibbsEnergy U p V T S) x ∧ V x = partialSnd (gibbsEnergy U p V T S) x := by
  have hT' := partial_of_eqOn_fst h.isOpen hT hx
  have hp' := partial_of_eqOn_snd h.isOpen hp hx
  simp only [partialFst, partialSnd] at hT' hp'
  simp [partialFst, partialSnd, (h.hasFDerivAt_gibbsEnergy hx).fderiv, hT', hp']

end IsFundamentalRelation

/-- **One function determines all others.** Let `F` be a twice continuously differentiable
function of `(T, V)`, and define `S = -∂F/∂T`, `p = -∂F/∂V` and `U = F + T S`. Then these satisfy
the fundamental relation. -/
theorem isFundamentalRelation_of_freeEnergy (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (hS : Set.EqOn S (fun x => -partialFst F x) Ω)
    (hp : Set.EqOn p (fun x => -partialSnd F x) Ω)
    (hU : Set.EqOn U (fun x => F x + x.1 * S x) Ω) :
    IsFundamentalRelation Ω Prod.fst p Prod.snd S U := by
  have hdF : ContDiffOn ℝ 1 (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by norm_num)
  have hS1 : ContDiffOn ℝ 1 S Ω := ((hdF.clm_apply contDiffOn_const).neg).congr hS
  have hp1 : ContDiffOn ℝ 1 p Ω := ((hdF.clm_apply contDiffOn_const).neg).congr hp
  refine ⟨hΩ, contDiff_fst.contDiffOn, hp1, contDiff_snd.contDiffOn, hS1, fun x hx => ?_⟩
  have hn := hΩ.mem_nhds hx
  have hFx : HasFDerivAt F (fderiv ℝ F x) x :=
    ((hF.differentiableOn two_ne_zero).differentiableAt hn).hasFDerivAt
  have hSx : HasFDerivAt S (fderiv ℝ S x) x :=
    ((hS1.differentiableOn one_ne_zero).differentiableAt hn).hasFDerivAt
  refine ((hFx.add ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).mul hSx)).congr_of_eventuallyEq
    (hU.eventuallyEq_of_mem hn)).congr_fderiv ?_
  rw [fderiv_snd]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, fderiv_apply_eq_partial F x v, hS hx, hp hx]
  ring

end PhysicsMath.Thermodynamics.StateFunctions
