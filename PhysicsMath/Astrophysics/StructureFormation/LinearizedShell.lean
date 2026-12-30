module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import PhysicsMath.Astrophysics.StructureFormation.Shell
public import PhysicsMath.Mathematics.MixedDerivative

/-!
# The linearized shell equation as a derivative

Take a family of shells `r u`, `u` near `0`, with the same mass inside and the same smooth
components. The derivative `ξ = ∂_u r` at `u = 0` obeys the linearized equation
`ξ'' = (2 m/r³ + q) ξ`, and the density contrast `-3 ξ/r` is the derivative of the ratio of the
densities `(r₀/r_u)³`. So `IsShellPerturbation` is not a further assumption.

## Physical assumptions
- The motion of a shell in Newtonian gravity, `IsShellOrbit`.

## Inputs
The family of shells, jointly `C³` in `(u, t)`.

## Main results
- `isShellPerturbation_of_family`
- `hasDerivAt_densityRatio`
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Astrophysics.StructureFormation

variable {m : ℝ} {q : ℝ → ℝ} {r r' : ℝ → ℝ → ℝ} {U s : Set ℝ}

/-- **The linearized shell equation**: for a family of shell orbits with the same `m` and `q` the
derivative `ξ = ∂_u r` at `u = 0` is a perturbation of the orbit `r 0`. -/
theorem isShellPerturbation_of_family (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U) (hs : IsOpen s)
    (hr : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => r p.1 p.2) (U ×ˢ s))
    (horbit : ∀ u ∈ U, IsShellOrbit m q (r u) (r' u) s) :
    IsShellPerturbation m q (r 0) (fun t => deriv (fun u => r u t) 0)
      (fun t => deriv (fun u => r' u t) 0) s := by
  intro t ht
  have hW : IsOpen (U ×ˢ s) := hU.prod hs
  -- the velocity `r'` is jointly `C²`
  have hr' : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => r' p.1 p.2) (U ×ˢ s) := by
    refine ((hr.fderiv_of_isOpen hW (m := 2) (by norm_num)).clm_apply
      (contDiffOn_const (c := ((0, 1) : ℝ × ℝ)))).congr fun p hp => ?_
    have hd : HasFDerivAt (fun p : ℝ × ℝ => r p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => r p.1 p.2) p) (p.1, p.2) :=
      ((hr.contDiffAt (hW.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
    have h1 := hd.comp_hasDerivAt (f := fun τ : ℝ => (p.1, τ)) p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact ((horbit p.1 hp.1 p.2 hp.2).2.1).unique h1
  -- derivative in the time of a derivative in the parameter
  have key : ∀ F G : ℝ → ℝ → ℝ, ContDiffOn ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (U ×ˢ s) →
      (∀ u ∈ U, HasDerivAt (F u) (G u t) t) →
      HasDerivAt (fun τ => deriv (fun u => F u τ) 0) (deriv (fun u => G u t) 0) t := by
    intro F G hF hG
    have hmem : ((0 : ℝ), t) ∈ U ×ˢ s := ⟨h0, ht⟩
    have h1 := (differentiableAt_deriv_param hW hF hmem).hasDerivAt
    have h2 := hasDerivAt_fderiv_param hW hF hmem 1
    rw [fderiv_apply_one_eq_deriv] at h2
    refine h1.congr_deriv (h2.deriv.symm.trans (EventuallyEq.deriv_eq ?_))
    filter_upwards [hU.mem_nhds h0] with u hu
    rw [fderiv_apply_one_eq_deriv, (hG u hu).deriv]
  refine ⟨key r r' (hr.of_le (by norm_num)) fun u hu => (horbit u hu t ht).2.1, ?_⟩
  refine (key r' (fun u t => -m / r u t ^ 2 + q t * r u t) hr'
    fun u hu => (horbit u hu t ht).2.2).congr_deriv ?_
  have hd : DifferentiableAt ℝ (fun u => r u t) 0 :=
    ((hr.contDiffAt (hW.mem_nhds ⟨h0, ht⟩)).differentiableAt (by norm_num)).comp 0
      (f := fun u : ℝ => (u, t)) (differentiableAt_id.prodMk (differentiableAt_const t))
  have hne : r 0 t ≠ 0 := (horbit 0 h0 t ht).1.ne'
  have h := ((hasDerivAt_const (0 : ℝ) (-m)).fun_div (hd.hasDerivAt.fun_pow 2)
    (pow_ne_zero 2 hne)).fun_add (hd.hasDerivAt.const_mul (q t))
  rw [h.deriv]
  push_cast
  field_simp
  ring

/-- **The density contrast** is the derivative of the ratio of the densities: the mass inside a shell
is kept, so the densities of the shells `r 0` and `r u` are in the ratio `(r 0/r u)³`. -/
theorem hasDerivAt_densityRatio {ρ : ℝ → ℝ → ℝ} {t : ℝ} (hd : DifferentiableAt ℝ (ρ · t) 0)
    (h0 : ρ 0 t ≠ 0) :
    HasDerivAt (fun u => (ρ 0 t / ρ u t) ^ 3)
      (densityContrast (ρ 0) (fun t => deriv (fun u => ρ u t) 0) t) 0 := by
  refine (((hasDerivAt_const (0 : ℝ) (ρ 0 t)).fun_div hd.hasDerivAt h0).fun_pow 3).congr_deriv ?_
  rw [densityContrast, div_self h0]
  push_cast
  field_simp
  ring

end PhysicsMath.Astrophysics.StructureFormation
