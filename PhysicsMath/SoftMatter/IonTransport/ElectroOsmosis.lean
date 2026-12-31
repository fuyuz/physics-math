module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import PhysicsMath.Mathematics.VanishingSecondDerivative

/-!
# Electro-osmosis: Helmholtz and Smoluchowski

A fluid with the viscosity `η` between two walls at `x = 0` and `x = h`, both at the potential
`ζ`, carries the charge density `-ε φ''` of its ions. A field `E` along the walls drags it: the
flow is exactly `v = (ε/η)(φ - ζ) E`, so that far from the walls (`φ = 0`) there is the plug flow
`-εζE/η`. The flux of the fluid per field equals the electric current per pressure gradient that
is carried along by a pressure-driven flow (Onsager's relation).

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Stokes' equation** for a steady flow along the walls, `η v'' = ε φ'' E`: the force of the field
  on the charge of the fluid balances the viscous force; no slip at the walls. SI-like units with
  the permittivity `ε` (the potential in units of the voltage).
- **The distribution of the ions is that of equilibrium** (`ρ = -ε φ''`), not changed by the field
  or the flow (an **approximation** for weak fields).
- For the reciprocal flow: `η u'' = -1`, a pressure gradient `-dp/dx = 1`.

## Main definitions
- `IsWallFlow`, `channelFlow`

## Main results
- `IsWallFlow.eqOn_electroOsmotic`, `isWallFlow_electroOsmotic`: **the flow** and its uniqueness
- `electroOsmotic_plug`: the plug flow far from the walls
- `IsWallFlow.eqOn_channelFlow`, `isWallFlow_channelFlow`: the pressure-driven flow
- `onsager_electrokinetic`: **Onsager's relation**

## References
- L. Onsager, *Reciprocal Relations in Irreversible Processes. I.*, Phys. Rev. **37**, 405 (1931),
  doi 10.1103/PhysRev.37.405
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral PhysicsMath.Mathematics

namespace PhysicsMath.SoftMatter.IonTransport

variable {η ε E h ζ x : ℝ} {f φ φ' φ'' u u' v v' : ℝ → ℝ}

/-- **A steady flow between two walls** at `0` and `h`: `η v'' = f` inside and no slip at the
walls, for the force density `-f` of the fluid. -/
structure IsWallFlow (η h : ℝ) (f v v' : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn v (Icc 0 h)
  hasDerivAt : ∀ x ∈ Ioo 0 h, HasDerivAt v (v' x) x
  stokes : ∀ x ∈ Ioo 0 h, HasDerivAt v' (f x / η) x
  wall_zero : v 0 = 0
  wall_h : v h = 0

/-- Two flows with the same force are equal. -/
theorem IsWallFlow.eqOn (hu : IsWallFlow η h f u u') (hv : IsWallFlow η h f v v') :
    EqOn u v (Icc 0 h) := fun x hx => by
  refine sub_eq_zero.1 (eq_zero_of_deriv_deriv_zero (w := fun x => u x - v x)
    (w' := fun x => u' x - v' x) (hu.continuousOn.sub hv.continuousOn)
    (fun y hy => (hu.hasDerivAt y hy).sub (hv.hasDerivAt y hy))
    (fun y hy => ((hu.stokes y hy).sub (hv.stokes y hy)).congr_deriv (sub_self _))
    (by rw [hu.wall_zero, hv.wall_zero, sub_self]) (by rw [hu.wall_h, hv.wall_h, sub_self]) hx)

/-- **Electro-osmosis**: the flow `(ε/η)(φ - ζ) E` solves Stokes' equation with the force of the
field on the ions. -/
theorem isWallFlow_electroOsmotic (hc : ContinuousOn φ (Icc 0 h))
    (h1 : ∀ x ∈ Ioo 0 h, HasDerivAt φ (φ' x) x) (h2 : ∀ x ∈ Ioo 0 h, HasDerivAt φ' (φ'' x) x)
    (h0 : φ 0 = ζ) (hh : φ h = ζ) (η ε E : ℝ) :
    IsWallFlow η h (fun x => ε * φ'' x * E) (fun x => ε / η * (φ x - ζ) * E)
      (fun x => ε / η * φ' x * E) where
  continuousOn := (continuousOn_const.mul (hc.sub continuousOn_const)).mul continuousOn_const
  hasDerivAt x hx := (((h1 x hx).sub_const ζ).const_mul (ε / η)).mul_const E
  stokes x hx := (((h2 x hx).const_mul (ε / η)).mul_const E).congr_deriv (by ring)
  wall_zero := by rw [h0, sub_self, mul_zero, zero_mul]
  wall_h := by rw [hh, sub_self, mul_zero, zero_mul]

/-- **The flow is unique**: every flow with this force is `(ε/η)(φ - ζ) E`. -/
theorem IsWallFlow.eqOn_electroOsmotic (hv : IsWallFlow η h (fun x => ε * φ'' x * E) v v')
    (hc : ContinuousOn φ (Icc 0 h)) (h1 : ∀ x ∈ Ioo 0 h, HasDerivAt φ (φ' x) x)
    (h2 : ∀ x ∈ Ioo 0 h, HasDerivAt φ' (φ'' x) x) (h0 : φ 0 = ζ) (hh : φ h = ζ) :
    EqOn v (fun x => ε / η * (φ x - ζ) * E) (Icc 0 h) :=
  hv.eqOn (isWallFlow_electroOsmotic hc h1 h2 h0 hh η ε E)

/-- **The plug flow** of Helmholtz and Smoluchowski: where the potential of the wall is screened
(`φ = 0`), the velocity is `-εζE/η`. -/
theorem electroOsmotic_plug (hv : IsWallFlow η h (fun x => ε * φ'' x * E) v v')
    (hc : ContinuousOn φ (Icc 0 h)) (h1 : ∀ x ∈ Ioo 0 h, HasDerivAt φ (φ' x) x)
    (h2 : ∀ x ∈ Ioo 0 h, HasDerivAt φ' (φ'' x) x) (h0 : φ 0 = ζ) (hh : φ h = ζ)
    (hx : x ∈ Icc 0 h) (hφ : φ x = 0) : v x = -(ε * ζ * E / η) := by
  have e : v x = ε / η * (φ x - ζ) * E := hv.eqOn_electroOsmotic hc h1 h2 h0 hh hx
  rw [e, hφ]
  ring

/-- **The flow driven by a unit pressure gradient**, `x(h - x)/2η`. -/
noncomputable def channelFlow (η h x : ℝ) : ℝ := x * (h - x) / (2 * η)

private theorem hasDerivAt_channelFlow (η h x : ℝ) :
    HasDerivAt (channelFlow η h) ((h - 2 * x) / (2 * η)) x := by
  refine (((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub h)).div_const
    (2 * η)).congr_deriv ?_
  simp only [id_eq]
  ring

/-- `x(h - x)/2η` solves Stokes' equation `η u'' = -1` between the walls. -/
theorem isWallFlow_channelFlow (hη : η ≠ 0) (h : ℝ) :
    IsWallFlow η h (fun _ => -1) (channelFlow η h) (fun x => (h - 2 * x) / (2 * η)) where
  continuousOn := (continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_channelFlow η h x).continuousAt).continuousOn
  hasDerivAt x _ := hasDerivAt_channelFlow η h x
  stokes x _ := by
    refine ((((hasDerivAt_id x).const_mul 2).const_sub h).div_const (2 * η)).congr_deriv ?_
    field_simp
  wall_zero := by rw [channelFlow, zero_mul, zero_div]
  wall_h := by rw [channelFlow, sub_self, mul_zero, zero_div]

/-- It is the only flow with this force. -/
theorem IsWallFlow.eqOn_channelFlow (hu : IsWallFlow η h (fun _ => -1) u u') (hη : η ≠ 0) :
    EqOn u (channelFlow η h) (Icc 0 h) :=
  hu.eqOn (isWallFlow_channelFlow hη h)

/-- Two integrations by parts: `∫ φ'' x(h - x) = -2 ∫ (φ - ζ)`. -/
private theorem integral_mul_channel (h1 : ∀ x ∈ uIcc 0 h, HasDerivAt φ (φ' x) x)
    (h2 : ∀ x ∈ uIcc 0 h, HasDerivAt φ' (φ'' x) x) (h3 : ContinuousOn φ'' (uIcc 0 h))
    (h0 : φ 0 = ζ) (hh : φ h = ζ) :
    ∫ x in (0 : ℝ)..h, φ'' x * (x * (h - x)) = -2 * ∫ x in (0 : ℝ)..h, (φ x - ζ) := by
  have hcφ : ContinuousOn φ (uIcc 0 h) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have hcφ' : ContinuousOn φ' (uIcc 0 h) := fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have hp : ∀ x ∈ uIcc 0 h, HasDerivAt (fun x => x * (h - x)) (h - 2 * x) x := fun x _ => by
    refine ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub h)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hq : ∀ x ∈ uIcc 0 h, HasDerivAt (fun x => h - 2 * x) (-2) x := fun x _ => by
    refine (((hasDerivAt_id x).const_mul 2).const_sub h).congr_deriv ?_
    rw [mul_one]
  have a := integral_mul_deriv_eq_deriv_mul hp h2
    (Continuous.intervalIntegrable (by fun_prop) _ _) h3.intervalIntegrable
  have b := integral_mul_deriv_eq_deriv_mul hq (fun x hx => (h1 x hx).sub_const ζ)
    (Continuous.intervalIntegrable continuous_const _ _) hcφ'.intervalIntegrable
  rw [h0, hh, sub_self, mul_zero, mul_zero, sub_zero, zero_sub,
    intervalIntegral.integral_const_mul] at b
  simp only [sub_self, mul_zero, zero_mul, sub_zero, zero_sub] at a
  rw [b] at a
  have e : (fun x => φ'' x * (x * (h - x))) = fun x => x * (h - x) * φ'' x :=
    funext fun x => mul_comm _ _
  rw [e, a, neg_neg]

/-- **Onsager's relation** of electrokinetics: the flux of the fluid that a field `E` drives is `E`
times the electric current `∫ ρ u` that the flow `u` driven by a unit pressure gradient carries,
`ρ = -ε φ''`. -/
theorem onsager_electrokinetic (h0h : 0 ≤ h) (hη : η ≠ 0)
    (h1 : ∀ x ∈ Icc 0 h, HasDerivAt φ (φ' x) x) (h2 : ∀ x ∈ Icc 0 h, HasDerivAt φ' (φ'' x) x)
    (h3 : ContinuousOn φ'' (Icc 0 h)) (h0 : φ 0 = ζ) (hh : φ h = ζ)
    (hv : IsWallFlow η h (fun x => ε * φ'' x * E) v v')
    (hu : IsWallFlow η h (fun _ => -1) u u') :
    ∫ x in (0 : ℝ)..h, v x = E * ∫ x in (0 : ℝ)..h, -(ε * φ'' x) * u x := by
  have hI : uIcc 0 h = Icc 0 h := uIcc_of_le h0h
  have hφ : ContinuousOn φ (Icc 0 h) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have e1 : ∫ x in (0 : ℝ)..h, v x = ∫ x in (0 : ℝ)..h, ε / η * E * (φ x - ζ) := by
    refine integral_congr fun x hx => ?_
    rw [hI] at hx
    have e : v x = ε / η * (φ x - ζ) * E := hv.eqOn_electroOsmotic hφ
      (fun y hy => h1 y (Ioo_subset_Icc_self hy)) (fun y hy => h2 y (Ioo_subset_Icc_self hy))
      h0 hh hx
    rw [e]
    ring
  have e2 : ∫ x in (0 : ℝ)..h, -(ε * φ'' x) * u x
      = ∫ x in (0 : ℝ)..h, -(ε / (2 * η)) * (φ'' x * (x * (h - x))) := by
    refine integral_congr fun x hx => ?_
    rw [hI] at hx
    simp only [hu.eqOn_channelFlow hη hx, channelFlow]
    ring
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_mul_channel (by rwa [hI]) (by rwa [hI]) (by rwa [hI]) h0 hh]
  field_simp

end PhysicsMath.SoftMatter.IonTransport
