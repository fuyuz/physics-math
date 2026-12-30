module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import PhysicsMath.ClassicalMechanics.Hamiltonian.Basic

/-!
# Particles of unit mass with a potential: Hamilton's equations in coordinates

The Hamiltonian `H = ½ ∑ pᵢ² + V(q)` of `N` coordinates, as a Hamiltonian of the library, and its
Hamilton's equations written for the components `qᵢ` and `pᵢ = p(eᵢ)`. The form of `H` (unit
masses, a potential of the positions only) is an input that describes the system. The statement is
exact.

## Main definitions
- `unitMassHamiltonian`

## Main results
- `solvesHamilton_unitMass_iff`: Hamilton's equations are `qᵢ' = pᵢ`, `pᵢ' = -∂V/∂qᵢ`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §40
-/

@[expose] public section

open scoped ContDiff

namespace PhysicsMath.ClassicalMechanics.Integrable

variable {N : ℕ} {V : (Fin N → ℝ) → ℝ} {U : Set (Fin N → ℝ)}

/-- The Hamiltonian `½ ∑ pᵢ² + V(q)` with `pᵢ = p(eᵢ)`, for positions in the open set `U`. -/
noncomputable def unitMassHamiltonian (V : (Fin N → ℝ) → ℝ) (U : Set (Fin N → ℝ)) (hU : IsOpen U)
    (hV : ContDiffOn ℝ 2 V U) : Hamiltonian (Fin N → ℝ) where
  toFun _ q p := (∑ i, p (Pi.single i 1) ^ 2) / 2 + V q
  domain := {z | z.2.1 ∈ U}
  isOpen_domain := hU.preimage (continuous_fst.comp continuous_snd)
  contDiffOn := by
    refine ContDiffOn.add (ContDiff.contDiffOn ?_) (hV.comp (contDiff_snd.fst).contDiffOn
      fun z hz => hz)
    refine (ContDiff.sum fun i _ => ?_).div_const 2
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Fin N → ℝ)).contDiff.comp
      (contDiff_snd.snd)).pow 2

/-- A covector on `ℝᴺ` is determined by its components. -/
theorem covector_eq_sum (π : StrongDual ℝ (Fin N → ℝ)) :
    π = ∑ i, π (Pi.single i 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i := by
  refine ContinuousLinearMap.ext fun v => ?_
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [map_sum, mul_comm]

/-- **Hamilton's equations** of `½ ∑ pᵢ² + V(q)`: `qᵢ' = pᵢ` and `pᵢ' = -∂V/∂qᵢ`. -/
theorem solvesHamilton_unitMass_iff (hU : IsOpen U) (hV : ContDiffOn ℝ 2 V U)
    (q : ℝ → Fin N → ℝ) (p : ℝ → StrongDual ℝ (Fin N → ℝ)) :
    SolvesHamilton (unitMassHamiltonian V U hU hV) q p ↔
      (∀ t, q t ∈ U) ∧ (∀ t i, HasDerivAt (fun s => q s i) (p t (Pi.single i 1)) t) ∧
      ∀ t i, HasDerivAt (fun s => p s (Pi.single i 1)) (-fderiv ℝ V (q t) (Pi.single i 1)) t := by
  have hmom : ∀ (t : ℝ) (y : Fin N → ℝ) (ρ π : StrongDual ℝ (Fin N → ℝ)),
      (unitMassHamiltonian V U hU hV).momentumDeriv t y ρ π
        = ∑ i, ρ (Pi.single i 1) * π (Pi.single i 1) := by
    intro t y ρ π
    have h : HasFDerivAt (fun σ : StrongDual ℝ (Fin N → ℝ) =>
        (∑ i, σ (Pi.single i 1) ^ 2) / 2 + V y)
        (∑ i, ρ (Pi.single i 1)
          • ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Fin N → ℝ)) ρ := by
      have hi : ∀ i : Fin N, HasFDerivAt
          (fun σ : StrongDual ℝ (Fin N → ℝ) => σ (Pi.single i 1) ^ 2)
          ((2 * ρ (Pi.single i 1))
            • ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Fin N → ℝ)) ρ := fun i => by
        have := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Fin N → ℝ)).hasFDerivAt
          (x := ρ)).pow 2
        simpa using this
      refine (((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hi i).mul_const
        (2 : ℝ)⁻¹).add_const (V y)).congr_fderiv ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [smul_smul, inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
    change fderiv ℝ (fun σ : StrongDual ℝ (Fin N → ℝ) =>
        (∑ i, σ (Pi.single i 1) ^ 2) / 2 + V y) ρ π = _
    rw [h.fderiv]
    simp [_root_.sum_apply]
  have hpos : ∀ (t : ℝ) (y : Fin N → ℝ) (ρ : StrongDual ℝ (Fin N → ℝ)),
      (unitMassHamiltonian V U hU hV).positionDeriv t y ρ = fderiv ℝ V y := fun t y ρ =>
    fderiv_const_add (𝕜 := ℝ) (f := V) (x := y) _
  constructor
  · intro h
    refine ⟨h.mem_domain, fun t i => ?_, fun t i => ?_⟩
    · have e := h.velocity_eq t (ContinuousLinearMap.proj i)
      rw [hmom] at e
      simp only [ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
      rw [e]
      exact hasDerivAt_pi.1 (h.differentiable_position t).hasDerivAt i
    · have e := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Fin N → ℝ)).hasFDerivAt
        |>.comp_hasDerivAt t (h.hasDerivAt_momentum t)
      rw [hpos] at e
      exact e
  · rintro ⟨hq, hv, hf⟩
    have hd : ∀ t, HasDerivAt q (fun i => p t (Pi.single i 1)) t := fun t =>
      hasDerivAt_pi.2 (hv t)
    refine ⟨hq, fun t => (hd t).differentiableAt, fun t π => ?_, fun t => ?_⟩
    · rw [hmom, (hd t).deriv]
      conv_rhs => rw [covector_eq_sum π]
      simp [_root_.sum_apply, mul_comm]
    · have h := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
        (hf t i).smul_const
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i)
      simp only [← covector_eq_sum] at h
      refine h.congr_deriv ?_
      rw [hpos]
      conv_rhs => rw [covector_eq_sum (fderiv ℝ V (q t))]
      simp only [neg_smul, Finset.sum_neg_distrib]

end PhysicsMath.ClassicalMechanics.Integrable
