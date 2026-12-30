module

public import PhysicsMath.Astrophysics.StructureFormation.Shell
public import PhysicsMath.Relativity.Cosmology.HubbleRate

/-!
# The shell of the background follows from the Friedmann equations

In a universe with matter, radiation and a cosmological constant, a comoving sphere of radius
`r = R a` moves like a Newtonian shell: `r'' = -m/r² + q r` with `m = κ ε_m r³/6`, which is
constant, and `q = Λ/3 - κ ε_r/3`. So the background shell is a consequence of Einstein's equation,
and only for a perturbed shell Newton's law is needed. Since `3 m/r³ = κ ε_m/2`, a small
perturbation of such a shell obeys `δ'' + 2 H δ' = (κ ε_m/2) δ`. The variable is `x⁰`.

## Physical assumptions
- Einstein's equation, through `FriedmannEquations`.
- The motion of a shell in Newtonian gravity, for the perturbed shell.

## Inputs
The symmetric form of the metric, the matter and radiation with `p = ε_r/3`, that the matter is
conserved by itself (`ε_m a³` is constant), and the linearized equation `IsShellPerturbation`
(derived in `LinearizedShell.lean`).

## Main results
- `isShellOrbit_of_friedmann`
- `isGrowthSolution_of_friedmann`

## References
- W. H. McCrea, E. A. Milne, *Newtonian universes and the curvature of space*, Q. J. Math. os-5,
  73 (1934)
-/

@[expose] public section

open Set PhysicsMath.Relativity.Cosmology

namespace PhysicsMath.Astrophysics.StructureFormation

variable {a : ScaleFactor} {k Λ κ M R : ℝ} {εm εr ξ ξ' : ℝ → ℝ} {s : Set ℝ}

/-- **A comoving sphere is a Newtonian shell**: `r = R a` obeys `r'' = -m/r² + q r` with
`m = κ ε_m r³/6 = κ M R³/6` and `q = Λ/3 - κ ε_r/3`, where `M = ε_m a³`. -/
theorem isShellOrbit_of_friedmann (hsa : s ⊆ a.times)
    (hF : ∀ t ∈ s, FriedmannEquations a k Λ κ (fun t => εm t + εr t) (fun t => εr t / 3) t)
    (hM : ∀ t ∈ s, εm t * a.toFun t ^ 3 = M) (hR : 0 < R) :
    IsShellOrbit (κ * M * R ^ 3 / 6) (fun t => Λ / 3 - κ * εr t / 3) (fun t => R * a.toFun t)
      (fun t => R * deriv a.toFun t) s := by
  intro t ht
  have ha := a.pos t (hsa ht)
  refine ⟨mul_pos hR ha, (a.hasDerivAt (hsa ht)).const_mul R, ?_⟩
  refine ((a.hasDerivAt_deriv (hsa ht)).const_mul R).congr_deriv ?_
  have h1 := (hF t ht).first
  have h2 := (hF t ht).second
  have h3 : deriv (deriv a.toFun) t / a.toFun t
      = Λ / 3 - κ * (εm t + 2 * εr t) / 6 := by
    linear_combination (1 / 2 : ℝ) * h2 - (1 / 6 : ℝ) * h1
  rw [div_eq_iff ha.ne'] at h3
  rw [h3, ← hM t ht]
  have := hR.ne'
  have := ha.ne'
  field_simp
  ring

/-- **The growth equation in the expanding universe**: a small perturbation `ξ` of the comoving
sphere has the density contrast `δ = -3 ξ/(R a)` with `δ'' + 2 H δ' = (κ ε_m/2) δ`. -/
theorem isGrowthSolution_of_friedmann (hsa : s ⊆ a.times)
    (hF : ∀ t ∈ s, FriedmannEquations a k Λ κ (fun t => εm t + εr t) (fun t => εr t / 3) t)
    (hM : ∀ t ∈ s, εm t * a.toFun t ^ 3 = M) (hR : 0 < R)
    (hξ : IsShellPerturbation (κ * M * R ^ 3 / 6) (fun t => Λ / 3 - κ * εr t / 3)
      (fun t => R * a.toFun t) ξ ξ' s) :
    IsGrowthSolution (hubbleRate a) (fun t => κ / 2 * εm t)
      (densityContrast (fun t => R * a.toFun t) ξ)
      (fun t => -3 * (ξ' t * (R * a.toFun t) - ξ t * (R * deriv a.toFun t))
        / (R * a.toFun t) ^ 2) s := by
  intro t ht
  have h := hξ.isGrowthSolution (isShellOrbit_of_friedmann hsa hF hM hR) t ht
  have ha := (a.pos t (hsa ht)).ne'
  have hR' := hR.ne'
  have hH : R * deriv a.toFun t / (R * a.toFun t) = hubbleRate a t :=
    mul_div_mul_left _ _ hR'
  have hσ : 3 * (κ * M * R ^ 3 / 6) / (R * a.toFun t) ^ 3 = κ / 2 * εm t := by
    rw [← hM t ht]
    field_simp
    ring
  simp only [hH, hσ] at h
  exact h

end PhysicsMath.Astrophysics.StructureFormation
