module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import PhysicsMath.Astrophysics.StructureFormation.Jeans
public import PhysicsMath.Mathematics.MixedDerivative

/-!
# Jeans' linearized equations as a derivative

Take a family `(ρ_u, v_u, Φ_u)`, `u` near `0`, of solutions of the equations of a self-gravitating
barotropic fluid,

`∂_t ρ + ∂_j (ρ v_j) = 0`, `ρ (∂_t v_i + v_j ∂_j v_i) = -∂_i P(ρ) - ρ ∂_i Φ`,
`ΔΦ = 4π G (ρ - ρ₀)`,

that at `u = 0` is the uniform medium `ρ₀` at rest with a constant `Φ`. Then the derivatives at
`u = 0` solve the linearized system, whose definition is `IsLinearizedPerturbation`, with
`c_s² = P'(ρ₀)`.

The source `ρ - ρ₀` is what makes the uniform medium a solution. It is not Newton's law of gravity
alone: it is what Newtonian gravity with a cosmological constant, `ΔΦ = 4π G ρ - Λ c²`, gives for
`Λ c² = 4π G ρ₀`, that is Einstein's static universe. Without it Jeans' argument has no background
(the "swindle").

The first two equations are those of `SolvesContinuity` and `SolvesMomentum`
(`ContinuumMechanics`) with the stress `-P(ρ) δ_ij`, stated here at every event.

## Physical assumptions
- Conservation of mass and balance of momentum of a continuum, in their differential form.
- Newton's law of gravity with a cosmological constant, `ΔΦ = 4π G (ρ - ρ₀)`.

## Inputs
The barotropic equation of state `p = P(ρ)`, and the family of solutions, jointly `C²` in `u` and
the event (`C³` for `Φ`), through the uniform medium at rest.

## Main results
- `isLinearizedPerturbation_of_family`

## References
- J. H. Jeans, *The stability of a spherical nebula*, Phil. Trans. R. Soc. Lond. A 199, 1 (1902)
-/

@[expose] public section

open Set Filter Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped Topology ContDiff

namespace PhysicsMath.Astrophysics.StructureFormation

/-- `∂_u ∂_c F = ∂_c ∂_u F` for a jointly `C²` family of functions of the events. -/
private theorem hasDerivAt_partialDeriv_param {F : ℝ → ScalarField} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 (fun p : ℝ × Event => F p.1 p.2) (U ×ˢ univ)) (h0 : (0 : ℝ) ∈ U)
    (c : Fin 4) (x : Event) :
    HasDerivAt (fun u => partialDeriv c (F u) x)
      (partialDeriv c (fun y => deriv (fun u => F u y) 0) x) 0 :=
  hasDerivAt_fderiv_param (hU.prod isOpen_univ) hF ⟨h0, mem_univ x⟩ _

variable {G ρ₀ Φ₀ : ℝ} {P : ℝ → ℝ} {U : Set ℝ} {ρ Φ : ℝ → ScalarField} {v : ℝ → VectorField}

/-- **Jeans' equations are the linearization** of the equations of a self-gravitating barotropic
fluid about the uniform medium at rest: the derivatives in the parameter of a family of solutions
solve `IsLinearizedPerturbation` with `c_s² = P'(ρ₀)`. -/
theorem isLinearizedPerturbation_of_family (hρ₀ : ρ₀ ≠ 0) (hP : ContDiffAt ℝ 1 P ρ₀)
    (hP0 : 0 ≤ deriv P ρ₀) (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U)
    (hρ : ContDiffOn ℝ 2 (fun p : ℝ × Event => ρ p.1 p.2) (U ×ˢ univ))
    (hv : ContDiffOn ℝ 2 (fun p : ℝ × Event => v p.1 p.2) (U ×ˢ univ))
    (hΦ : ContDiffOn ℝ 3 (fun p : ℝ × Event => Φ p.1 p.2) (U ×ˢ univ))
    (hcont : ∀ u ∈ U, ∀ x, partialDeriv 0 (ρ u) x
      + spatialDiv (fun y j => ρ u y * v u y j) x = 0)
    (heuler : ∀ u ∈ U, ∀ x i, ρ u x * materialDeriv (v u) (fun y => v u y i) x
      = -partialDeriv i.succ (fun y => P (ρ u y)) x - ρ u x * partialDeriv i.succ (Φ u) x)
    (hpoisson : ∀ u ∈ U, ∀ x, spatialLaplacian (Φ u) x = 4 * π * G * (ρ u x - ρ₀))
    (hρ0 : ∀ x, ρ 0 x = ρ₀) (hv0 : ∀ x i, v 0 x i = 0) (hΦ0 : ∀ x, Φ 0 x = Φ₀) :
    IsLinearizedPerturbation G ρ₀ (√(deriv P ρ₀)) (fun x => deriv (fun u => ρ u x) 0)
      (fun x i => deriv (fun u => v u x i) 0) (fun x => deriv (fun u => Φ u x) 0) := by
  have hW : IsOpen (U ×ˢ (univ : Set Event)) := hU.prod isOpen_univ
  have hvi : ∀ i, ContDiffOn ℝ 2 (fun p : ℝ × Event => v p.1 p.2 i) (U ×ˢ univ) := fun i =>
    contDiffOn_pi.1 hv i
  -- derivatives in the parameter at a fixed event
  have hu : ∀ {F : ℝ → ScalarField}, ContDiffOn ℝ 2 (fun p : ℝ × Event => F p.1 p.2) (U ×ˢ univ) →
      ∀ x, HasDerivAt (fun u => F u x) (deriv (fun u => F u x) 0) 0 := fun {F} hF x =>
    (((hF.contDiffAt (hW.mem_nhds (x := (0, x)) ⟨h0, mem_univ x⟩)).differentiableAt
      two_ne_zero).comp 0 (f := fun u : ℝ => (u, x))
      (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt
  have hsl : ∀ {F : ℝ → ScalarField}, ContDiffOn ℝ 2 (fun p : ℝ × Event => F p.1 p.2) (U ×ˢ univ) →
      ∀ u ∈ U, ∀ x, DifferentiableAt ℝ (F u) x := fun hF u hu x =>
    ((hF.contDiffAt (hW.mem_nhds (x := (u, x)) ⟨hu, mem_univ x⟩)).differentiableAt
      two_ne_zero).comp x (f := fun y : Event => (u, y))
      ((differentiableAt_const u).prodMk differentiableAt_id)
  have hρd := hsl hρ
  have hΦ2 : ContDiffOn ℝ 2 (fun p : ℝ × Event => Φ p.1 p.2) (U ×ˢ univ) := hΦ.of_le (by norm_num)
  -- the uniform medium at `u = 0`
  have dρ0 : ∀ c x, partialDeriv c (ρ 0) x = 0 := fun c x => by
    rw [partialDeriv, funext hρ0, fderiv_const_apply, zero_apply]
  have dv0 : ∀ c i x, partialDeriv c (fun y => v 0 y i) x = 0 := fun c i x => by
    rw [partialDeriv, funext fun y => hv0 y i, fderiv_const_apply, zero_apply]
  have dΦ0 : ∀ c x, partialDeriv c (Φ 0) x = 0 := fun c x => by
    rw [partialDeriv, funext hΦ0, fderiv_const_apply, zero_apply]
  have dc0 : ∀ c x, partialDeriv c (fun _ : Event => (0 : ℝ)) x = 0 := fun c x => by
    rw [partialDeriv, fderiv_const_apply, zero_apply]
  refine
    { contDiff_density := contDiff_deriv_param (n := 1) hU hρ h0
      contDiff_velocity := contDiff_pi.2 fun i => contDiff_deriv_param (n := 1) hU (hvi i) h0
      contDiff_potential := contDiff_deriv_param (n := 2) hU hΦ h0
      continuity := fun x => ?_
      euler := fun x i => ?_
      poisson := fun x => ?_ }
  · -- continuity
    have h1 := hasDerivAt_partialDeriv_param hU hρ h0 0 x
    have h2 : HasDerivAt (fun u => spatialDiv (fun y j => ρ u y * v u y j) x)
        (ρ₀ * spatialDiv (fun y i => deriv (fun u => v u y i) 0) x) 0 := by
      have h3 : ∀ j : Fin 3, HasDerivAt (fun u => partialDeriv j.succ (fun y => ρ u y * v u y j) x)
          (ρ₀ * partialDeriv j.succ (fun y => deriv (fun u => v u y j) 0) x) 0 := fun j => by
        have h4 := ((hasDerivAt_partialDeriv_param hU hρ h0 j.succ x).fun_mul (hu (F := fun u y => v u y j) (hvi j) x)).fun_add
          ((hu hρ x).fun_mul (hasDerivAt_partialDeriv_param (F := fun u y => v u y j) hU (hvi j) h0 j.succ x))
        refine (h4.congr_deriv ?_).congr_of_eventuallyEq ?_
        · simp only [dρ0, dv0, dc0, hv0, hρ0, mul_zero, zero_mul, add_zero, zero_add]
        filter_upwards [hU.mem_nhds h0] with u hu'
        exact partialDeriv_mul (hρd u hu' x) (hsl (F := fun u y => v u y j) (hvi j) u hu' x)
      simp only [spatialDiv]
      rw [Finset.mul_sum]
      exact HasDerivAt.fun_sum fun j _ => h3 j
    refine (h1.fun_add h2).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq ?_)
    filter_upwards [hU.mem_nhds h0] with u hu'
    exact hcont u hu' x
  · -- Euler's equation
    rw [sq_sqrt hP0]
    have hm : HasDerivAt (fun u => ρ u x * materialDeriv (v u) (fun y => v u y i) x)
        (ρ₀ * partialDeriv 0 (fun y => deriv (fun u => v u y i) 0) x) 0 := by
      have h1 := hasDerivAt_partialDeriv_param (F := fun u y => v u y i) hU (hvi i) h0 0 x
      have h2 : HasDerivAt
          (fun u => ∑ j, v u x j * partialDeriv j.succ (fun y => v u y i) x) 0 0 := by
        refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hu (F := fun u y => v u y j) (hvi j) x).fun_mul
          (hasDerivAt_partialDeriv_param (F := fun u y => v u y i) hU (hvi i) h0 j.succ x)).congr_deriv
          (Finset.sum_eq_zero fun j _ => ?_)
        rw [dv0, hv0, mul_zero, zero_mul, add_zero]
      refine ((hu hρ x).fun_mul (h1.fun_add h2)).congr_deriv ?_
      simp only [hρ0, hv0, dv0, dc0, zero_mul, Finset.sum_const_zero, add_zero, mul_zero, zero_add]
    -- the pressure force: `∂_i ρ` vanishes at `u = 0`, so only `P'(ρ₀)` enters
    have hPd : HasDerivAt (fun u => partialDeriv i.succ (fun y => P (ρ u y)) x)
        (deriv P ρ₀ * partialDeriv i.succ (fun y => deriv (fun u => ρ u y) 0) x) 0 := by
      have hρx : Tendsto (fun u => ρ u x) (𝓝 0) (𝓝 ρ₀) := hρ0 x ▸ (hu hρ x).continuousAt
      have hc : Tendsto (fun u => deriv P (ρ u x)) (𝓝 0) (𝓝 (deriv P ρ₀)) :=
        (hP.derivWithin (m := 0) (by simp)).continuousAt.tendsto.comp hρx
      have hg := hasDerivAt_partialDeriv_param hU hρ h0 i.succ x
      -- the product of a continuous function with one that vanishes at `0`
      have hprod : HasDerivAt (fun u => deriv P (ρ u x) * partialDeriv i.succ (ρ u) x)
          (deriv P ρ₀ * partialDeriv i.succ (fun y => deriv (fun u => ρ u y) 0) x) 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        have h1 := hasDerivAt_iff_tendsto_slope.1 hg
        have h2 := hc.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        refine (h2.mul h1).congr fun u => ?_
        simp only [slope_def_field, dρ0, sub_zero, mul_zero, mul_div_assoc]
      refine hprod.congr_of_eventuallyEq ?_
      have hPev : ∀ᶠ r in 𝓝 ρ₀, DifferentiableAt ℝ P r :=
        (hP.eventually (by simp)).mono fun r hr => hr.differentiableAt one_ne_zero
      filter_upwards [hU.mem_nhds h0, hρx.eventually hPev] with u hu' hPu
      have h : HasFDerivAt (fun y => P (ρ u y)) (deriv P (ρ u x) • fderiv ℝ (ρ u) x) x :=
        hPu.hasDerivAt.comp_hasFDerivAt x (hρd u hu' x).hasFDerivAt
      rw [partialDeriv, partialDeriv, h.fderiv, _root_.smul_apply, smul_eq_mul]
    have hg : HasDerivAt (fun u => ρ u x * partialDeriv i.succ (Φ u) x)
        (ρ₀ * partialDeriv i.succ (fun y => deriv (fun u => Φ u y) 0) x) 0 := by
      refine ((hu hρ x).fun_mul
        (hasDerivAt_partialDeriv_param hU hΦ2 h0 i.succ x)).congr_deriv ?_
      rw [dΦ0, mul_zero, zero_add, hρ0]
    have h := hm.unique ((hPd.fun_neg.fun_sub hg).congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds h0] with u hu'
      exact heuler u hu' x i))
    refine mul_left_cancel₀ hρ₀ (h.trans ?_)
    field_simp
  · -- Poisson's equation
    have h1 : HasDerivAt (fun u => spatialLaplacian (Φ u) x)
        (spatialLaplacian (fun y => deriv (fun u => Φ u y) 0) x) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      -- the first derivatives are again a `C²` family
      have hd : ContDiffOn ℝ 2 (fun p : ℝ × Event => partialDeriv i.succ (Φ p.1) p.2)
          (U ×ˢ univ) := by
        refine ((hΦ.fderiv_of_isOpen hW (m := 2) (by norm_num)).clm_apply
          (contDiffOn_const (c := ((0, Pi.single i.succ 1) : ℝ × Event)))).congr fun p hp => ?_
        have hq : HasFDerivAt (fun q : ℝ × Event => Φ q.1 q.2)
            (fderiv ℝ (fun q : ℝ × Event => Φ q.1 q.2) p) (p.1, p.2) :=
          ((hΦ.contDiffAt (hW.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
        have h : HasFDerivAt (Φ p.1) ((fderiv ℝ (fun q : ℝ × Event => Φ q.1 q.2) p).comp
            (ContinuousLinearMap.inr ℝ ℝ Event)) p.2 :=
          hq.comp p.2 (f := fun y : Event => (p.1, y)) (hasFDerivAt_prodMk_right p.1 p.2)
        rw [partialDeriv, h.fderiv]
        simp
      have h2 := hasDerivAt_partialDeriv_param (F := fun u => partialDeriv i.succ (Φ u)) hU hd h0 i.succ x
      have e : (fun y => deriv (fun u => partialDeriv i.succ (Φ u) y) 0)
          = partialDeriv i.succ fun y => deriv (fun u => Φ u y) 0 :=
        funext fun y => (hasDerivAt_partialDeriv_param hU hΦ2 h0 i.succ y).deriv
      rwa [e] at h2
    have h2 := ((hu hρ x).sub_const ρ₀).const_mul (4 * π * G)
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [hU.mem_nhds h0] with u hu'
    exact hpoisson u hu' x

end PhysicsMath.Astrophysics.StructureFormation
