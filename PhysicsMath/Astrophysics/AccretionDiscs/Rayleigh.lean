module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Astrophysics.AccretionDiscs.ThinDisc

/-!
# Rayleigh's criterion: the stability of circular orbits in a disc

A fluid element that is displaced from its circular orbit without a change of its angular momentum
oscillates about it with the **epicyclic frequency** `κ² = r⁻³ d(r⁴ Ω²)/dr` if the angular momentum
`r² |Ω|` increases outwards, and moves away if it decreases. Kepler's discs are stable, with
`κ = Ω`.

## Physical assumptions
- Newton's equation of the radial motion at fixed angular momentum `h`,
  `r'' = h²/r³ - Φ'(r)`, with `Φ'(r) = r Ω(r)²` (an input). The displaced element keeps `h` and
  does not change the pressure: the test-particle form of the criterion. Only axisymmetric
  displacements in the plane are considered, and there is no magnetic field.

## Main definitions
- `epicyclicSq Ω r`
- `IsEpicycle k δ`: a solution of the linearized equation `δ'' = -k δ`

## Main results
- `epicyclicSq_eq`: `κ² = 4 Ω² + 2 r Ω Ω'`
- `hasDerivAt_radialForce`: the circle is an equilibrium and the linearized radial force is
  `-κ² δ`
- `IsEpicycle.abs_le`: for `κ² > 0` every displacement stays bounded;
  `exists_isEpicycle_unbounded`: for `κ² < 0` there is one that grows without bound
- `epicyclicSq_powerLaw`: `κ² = 2(2-q) Ω²` for `Ω ∝ r^(-q)`; `epicyclicSq_kepler`: `κ = Ω`

## Not covered
Non-axisymmetric disturbances and pressure waves.

## References
- Lord Rayleigh, *On the dynamics of revolving fluids*, Proc. R. Soc. Lond. A **93**, 148 (1917)
- J. E. Pringle, *Accretion discs in astrophysics*, Annu. Rev. Astron. Astrophys. **19**, 137 (1981)
- S. A. Balbus, J. F. Hawley, *Instability, turbulence, and enhanced transport in accretion disks*,
  Rev. Mod. Phys. **70**, 1 (1998)
-/

@[expose] public section

open Filter Real
open scoped Topology

namespace PhysicsMath.Astrophysics.AccretionDiscs

/-- The square of the **epicyclic frequency**, `κ² = r⁻³ d(r⁴ Ω²)/dr`. -/
noncomputable def epicyclicSq (Ω : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (fun x => x ^ 4 * Ω x ^ 2) r / r ^ 3

variable {Ω : ℝ → ℝ} {Ω' r μ q k : ℝ} {δ δ' : ℝ → ℝ}

theorem epicyclicSq_eq (hΩ : HasDerivAt Ω Ω' r) (hr : r ≠ 0) :
    epicyclicSq Ω r = 4 * Ω r ^ 2 + 2 * r * Ω r * Ω' := by
  have hd : HasDerivAt (fun x => x ^ 4 * Ω x ^ 2)
      (4 * r ^ 3 * Ω r ^ 2 + r ^ 4 * (2 * Ω r * Ω')) r := by
    refine ((hasDerivAt_pow 4 r).mul (hΩ.pow 2)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  rw [epicyclicSq, hd.deriv]
  field_simp

/-- **The linearized radial force**: at fixed angular momentum `h = r² Ω(r)` the force
`h²/x³ - x Ω(x)²` vanishes on the circle `x = r`, and its derivative there is `-κ²`. -/
theorem hasDerivAt_radialForce (hΩ : HasDerivAt Ω Ω' r) (hr : r ≠ 0) :
    (r ^ 2 * Ω r) ^ 2 / r ^ 3 - r * Ω r ^ 2 = 0 ∧
      HasDerivAt (fun x => (r ^ 2 * Ω r) ^ 2 / x ^ 3 - x * Ω x ^ 2) (-epicyclicSq Ω r) r := by
  refine ⟨by field_simp; ring, ?_⟩
  have h := ((hasDerivAt_const r ((r ^ 2 * Ω r) ^ 2)).div (hasDerivAt_pow 3 r)
    (pow_ne_zero 3 hr)).sub ((hasDerivAt_id' r).mul (hΩ.pow 2))
  refine h.congr_deriv ?_
  rw [epicyclicSq_eq hΩ hr]
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

/-- A solution of the linearized equation `δ'' = -k δ` of the radial displacement, `k = κ²`. -/
structure IsEpicycle (k : ℝ) (δ δ' : ℝ → ℝ) : Prop where
  velocity : ∀ t, HasDerivAt δ (δ' t) t
  acceleration : ∀ t, HasDerivAt δ' (-(k * δ t)) t

/-- The energy `δ'² + k δ²` of the displacement is conserved. -/
theorem IsEpicycle.energy_eq (h : IsEpicycle k δ δ') (t : ℝ) :
    δ' t ^ 2 + k * δ t ^ 2 = δ' 0 ^ 2 + k * δ 0 ^ 2 := by
  have hd : ∀ s, HasDerivAt (fun s => δ' s ^ 2 + k * δ s ^ 2) 0 s := by
    intro s
    refine (((h.acceleration s).pow 2).add (((h.velocity s).pow 2).const_mul k)).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Rayleigh's criterion, stable side**: for `κ² > 0` the displacement stays bounded. -/
theorem IsEpicycle.abs_le (h : IsEpicycle k δ δ') (hk : 0 < k) (t : ℝ) :
    |δ t| ≤ √((δ' 0 ^ 2 + k * δ 0 ^ 2) / k) := by
  refine abs_le_sqrt ((le_div_iff₀ hk).2 ?_)
  have := h.energy_eq t
  nlinarith [sq_nonneg (δ' t)]

/-- **Rayleigh's criterion, unstable side**: for `κ² < 0` there is a displacement that grows
without bound. -/
theorem exists_isEpicycle_unbounded (hk : k < 0) :
    ∃ δ δ' : ℝ → ℝ, IsEpicycle k δ δ' ∧ Tendsto δ atTop atTop := by
  set s := √(-k) with hs
  have hs0 : 0 < s := sqrt_pos.2 (neg_pos.2 hk)
  have he : ∀ t, HasDerivAt (fun t => exp (s * t)) (s * exp (s * t)) t := fun t =>
    (((hasDerivAt_id' t).const_mul s).exp).congr_deriv (by ring)
  refine ⟨fun t => exp (s * t), fun t => s * exp (s * t), ⟨he, fun t => ?_⟩,
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hs0)⟩
  refine ((he t).const_mul s).congr_deriv ?_
  rw [← mul_assoc, ← sq, hs, sq_sqrt (neg_nonneg.2 hk.le), neg_mul]

/-- For the rotation `Ω = Ω₁ r^(-q)` the epicyclic frequency is `κ² = 2(2-q) Ω²`. -/
theorem epicyclicSq_powerLaw (Ω₁ q : ℝ) (hr : 0 < r) :
    epicyclicSq (fun x => Ω₁ * x ^ (-q)) r = 2 * (2 - q) * (Ω₁ * r ^ (-q)) ^ 2 := by
  have hd := (hasDerivAt_rpow_const (p := -q) (Or.inl hr.ne')).const_mul Ω₁
  rw [epicyclicSq_eq hd hr.ne', rpow_sub_one hr.ne']
  have := hr.ne'
  field_simp
  ring

/-- **Kepler's discs are stable without a magnetic field**: `κ = Ω`. -/
theorem epicyclicSq_kepler (hμ : 0 ≤ μ) (hr : 0 < r) :
    epicyclicSq (keplerFrequency μ) r = keplerFrequency μ r ^ 2 := by
  rw [epicyclicSq_eq (hasDerivAt_keplerFrequency hμ hr) hr.ne', keplerFrequency_eq hμ hr]
  have hs : √r ≠ 0 := (sqrt_pos.2 hr).ne'
  have := hr.ne'
  field_simp
  ring

end PhysicsMath.Astrophysics.AccretionDiscs
