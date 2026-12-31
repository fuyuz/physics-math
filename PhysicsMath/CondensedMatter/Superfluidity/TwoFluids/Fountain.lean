module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The fountain effect (H. London)

Two vessels with helium are joined by a narrow channel through which only the superfluid flows.
The superfluid is driven by the gradient of the chemical potential per mass `μ`,
`∂v_s/∂t = -∇μ`, so it is in equilibrium exactly if the two vessels have the same `μ(p, T)`.
Since `dμ = dp/ρ - σ dT`, along such states `dp/dT = ρσ`: warming one vessel raises its pressure.

## Physical assumptions (inputs and approximations)
- `∂v_s/∂t = -∇μ` (the equation of the superfluid part, Landau; an input), a channel of constant
  cross-section in which `v_s` does not depend on the position.
- A chemical potential with `dμ = dp/ρ - σ dT` (thermodynamics of a fluid; `ρ` the density and `σ`
  the entropy per mass as functions of the state `(p, T)`).
- Only the superfluid passes, so no condition of equal temperatures holds. No new postulate.

## Main definitions
- `IsChemicalPotential μ ρ σ`

## Main results
- `channel_static_iff`: the superfluid in the channel is not accelerated exactly for equal
  chemical potentials
- `hasDerivAt_pressure_of_fountain`: `dp/dT = ρσ`
- `fountain_iff`: a path of states keeps `μ` constant exactly if `dp/dT = ρσ`

## References
- H. London, *Thermodynamics of the thermomechanical effect of liquid He II*, Proc. R. Soc. Lond.
  A **171**, 484 (1939), doi 10.1098/rspa.1939.0079
- J. F. Allen, H. Jones, *New Phenomena Connected with Heat Flow in Helium II*, Nature **141**,
  243 (1938), doi 10.1038/141243a0
-/

@[expose] public section

open Set

namespace PhysicsMath.CondensedMatter.Superfluidity

/-- **The chemical potential** `μ(p, T)` per mass of a fluid with `dμ = dp/ρ - σ dT`, where `ρ` is
the density and `σ` the entropy per mass in the state `(p, T)`. -/
def IsChemicalPotential (μ ρ σ : ℝ × ℝ → ℝ) : Prop :=
  ∀ x, HasFDerivAt μ
    ((ρ x)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ - σ x • ContinuousLinearMap.snd ℝ ℝ ℝ) x

/-- **Equilibrium through the channel**: the superfluid in a channel of length `L`, accelerated by
`a = dv_s/dt = -∂μ/∂z` everywhere, is not accelerated exactly if the chemical potentials at the two
ends are equal. -/
theorem channel_static_iff {L a : ℝ} (hL : 0 < L) {m : ℝ → ℝ}
    (hm : ∀ z ∈ Icc 0 L, HasDerivAt m (-a) z) : a = 0 ↔ m 0 = m L := by
  have h : m L = m 0 - a * L := by
    have := (convex_Icc (0 : ℝ) L).eqOn_of_fderivWithin_eq (𝕜 := ℝ) (f := m)
      (g := fun z => m 0 - a * z)
      (fun z hz => (hm z hz).differentiableAt.differentiableWithinAt)
      (by fun_prop) (uniqueDiffOn_Icc hL) (fun z hz => ?_) (left_mem_Icc.2 hL.le) (by simp)
    · exact this (right_mem_Icc.2 hL.le)
    · have hg : HasDerivAt (fun z => m 0 - a * z) (-a) z := by
        simpa using ((hasDerivAt_id z).const_mul a).const_sub (m 0)
      rw [(hm z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hL z hz),
        hg.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hL z hz)]
  rw [h, eq_sub_iff_add_eq, add_eq_left, mul_eq_zero, or_iff_left hL.ne']

private theorem hasDerivAt_chemicalPotential_path {μ ρ σ : ℝ × ℝ → ℝ}
    (hμ : IsChemicalPotential μ ρ σ) {p : ℝ → ℝ} {p' T : ℝ} (hp : HasDerivAt p p' T) :
    HasDerivAt (fun T => μ (p T, T)) ((ρ (p T, T))⁻¹ * p' - σ (p T, T)) T := by
  have hpath : HasDerivAt (fun S => (p S, S)) (p', 1) T := hp.prodMk (hasDerivAt_id T)
  have h := (hμ (p T, T)).comp_hasDerivAt (f := fun S => (p S, S)) T hpath
  exact h.congr_deriv (by simp)

/-- **London's relation** `dp/dT = ρσ` along a path of states with a constant chemical potential. -/
theorem hasDerivAt_pressure_of_fountain {μ ρ σ : ℝ × ℝ → ℝ} (hμ : IsChemicalPotential μ ρ σ)
    {p : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) {μ₀ : ℝ} (heq : ∀ T ∈ s, μ (p T, T) = μ₀) {T : ℝ}
    (hT : T ∈ s) (hp : DifferentiableAt ℝ p T) (hρ : ρ (p T, T) ≠ 0) :
    HasDerivAt p (ρ (p T, T) * σ (p T, T)) T := by
  have h1 := hasDerivAt_chemicalPotential_path hμ hp.hasDerivAt
  have h2 : HasDerivAt (fun T => μ (p T, T)) 0 T :=
    (hasDerivAt_const T μ₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hs.mem_nhds hT) heq)
  have h := h1.unique h2
  rw [sub_eq_zero, inv_mul_eq_iff_eq_mul₀ hρ] at h
  rw [← h]
  exact hp.hasDerivAt

/-- A differentiable path of states of an interval keeps the chemical potential constant exactly if
`dp/dT = ρσ` along it. -/
theorem fountain_iff {μ ρ σ : ℝ × ℝ → ℝ} (hμ : IsChemicalPotential μ ρ σ) {p : ℝ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s) (hp : DifferentiableOn ℝ p s)
    (hρ : ∀ T ∈ s, ρ (p T, T) ≠ 0) :
    (∀ T₁ ∈ s, ∀ T₂ ∈ s, μ (p T₁, T₁) = μ (p T₂, T₂))
      ↔ ∀ T ∈ s, HasDerivAt p (ρ (p T, T) * σ (p T, T)) T := by
  have hpd : ∀ T ∈ s, DifferentiableAt ℝ p T := fun T hT => hp.differentiableAt (hs.mem_nhds hT)
  constructor
  · intro h T hT
    exact hasDerivAt_pressure_of_fountain hμ hs (μ₀ := μ (p T, T)) (fun S hS => h S hS T hT) hT
      (hpd T hT) (hρ T hT)
  · intro h T₁ h1 T₂ h2
    have hd : ∀ T ∈ s, HasDerivAt (fun T => μ (p T, T)) 0 T := fun T hT => by
      refine (hasDerivAt_chemicalPotential_path hμ (h T hT)).congr_deriv ?_
      rw [inv_mul_cancel_left₀ (hρ T hT), sub_self]
    exact hs.is_const_of_deriv_eq_zero hs'
      (fun T hT => (hd T hT).differentiableAt.differentiableWithinAt)
      (fun T hT => (hd T hT).deriv) h1 h2

end PhysicsMath.CondensedMatter.Superfluidity
