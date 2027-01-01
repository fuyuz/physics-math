module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import PhysicsMath.Mathematics.SecondDerivativeAtMaximum
public import PhysicsMath.Mathematics.SectorMinimum

/-!
# The superfluid stiffness is at most the diamagnetic term

The superfluid weight is the second derivative of the ground-state energy `E(φ)` of a system under
a twist `φ` of the phase at its boundary. The ground state `ψ` of `H(0)` is a trial state for
`H(φ)`, so `E(φ) ≤ ⟨ψ, H(φ) ψ⟩`, with equality at `φ = 0`. Hence

`E''(0) ≤ ⟨ψ, H''(0) ψ⟩`:

the superfluid weight is at most the expectation value of the second derivative of the
Hamiltonian, which for hopping is the kinetic (diamagnetic) term (Hazra, Verma, Randeria). The
kinetic energy of a narrow band is small, and with it the stiffness and the temperature of the
transition.

## Physical assumptions
A finite system at zero temperature; the Hamiltonian `H(φ)` with the twist is an input.

## Main results
- `stiffness_le_diamagnetic`

## Not covered
The relation of the stiffness to the transition temperature; degenerate ground states for which
`E(φ)` is not twice differentiable.

## References
- T. Hazra, N. Verma, M. Randeria, *Bounds on the superconducting transition temperature:
  applications to twisted bilayer graphene and cold atoms*, Phys. Rev. X **9**, 031049 (2019)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FlatBandPairs

open Matrix Filter PhysicsMath.Mathematics
open scoped Topology

variable {m : Type*} [Fintype m]

private theorem hasDerivAt_quadForm {H : ℝ → Matrix m m ℂ} {H' : Matrix m m ℂ} {φ : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => H s i j) (H' i j) φ) (ψ : m → ℂ) :
    HasDerivAt (fun s => quadForm (H s) ψ) (quadForm H' ψ) φ := by
  have d : HasDerivAt (fun s => star ψ ⬝ᵥ (H s *ᵥ ψ)) (star ψ ⬝ᵥ (H' *ᵥ ψ)) φ := by
    simp only [dotProduct, mulVec]
    exact HasDerivAt.fun_sum fun i _ =>
      (HasDerivAt.fun_sum fun j _ => (h i j).mul_const _).const_mul _
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ d

/-- **The superfluid weight is at most the diamagnetic term**: let `E(φ)` be the ground-state
energy of `H(φ)` for small `φ`, twice differentiable at `0`,
and `ψ` a normalized ground state of `H(0)`. Then `E''(0) ≤ ⟨ψ, H''(0) ψ⟩`. -/
theorem stiffness_le_diamagnetic {H H' : ℝ → Matrix m m ℂ} {H'' : Matrix m m ℂ} {E E' : ℝ → ℝ}
    {E'' : ℝ} (hH : ∀ᶠ φ in 𝓝 (0 : ℝ), ∀ i j, HasDerivAt (fun s => H s i j) (H' φ i j) φ)
    (hH' : ∀ i j, HasDerivAt (fun s => H' s i j) (H'' i j) 0)
    (hE : ∀ᶠ φ in 𝓝 (0 : ℝ), HasDerivAt E (E' φ) φ) (hE' : HasDerivAt E' E'' 0)
    (ground : ∀ᶠ φ in 𝓝 (0 : ℝ), IsLeastEnergy (H φ) (fun _ => True) (E φ))
    {ψ : m → ℂ} (hψ : sqNorm ψ = 1) (h0 : H 0 *ᵥ ψ = (E 0 : ℂ) • ψ) : E'' ≤ quadForm H'' ψ := by
  set f : ℝ → ℝ := fun φ => E φ - quadForm (H φ) ψ with hf
  have d1 : ∀ᶠ φ in 𝓝 (0 : ℝ), HasDerivAt f (E' φ - quadForm (H' φ) ψ) φ := by
    filter_upwards [hH, hE] with φ h1 h2
    exact h2.sub (hasDerivAt_quadForm h1 ψ)
  have d2 : HasDerivAt (deriv f) (E'' - quadForm H'' ψ) 0 :=
    (hE'.sub (hasDerivAt_quadForm hH' ψ)).congr_of_eventuallyEq
      (d1.mono fun φ h => h.deriv)
  have max : IsLocalMax f 0 := by
    filter_upwards [ground] with φ hφ
    have t := hφ.le_quadForm ψ fun _ h => absurd trivial h
    rw [hψ, mul_one] at t
    have z : f 0 = 0 := by
      simp only [hf, quadForm_of_mulVec_eq h0, hψ, mul_one, sub_self]
    rw [z]
    exact sub_nonpos.2 t
  have h := deriv_deriv_nonpos_of_isLocalMax d1.self_of_nhds.continuousAt max
  rw [d2.deriv] at h
  exact sub_nonpos.1 h

end PhysicsMath.CondensedMatter.FlatBandPairs
