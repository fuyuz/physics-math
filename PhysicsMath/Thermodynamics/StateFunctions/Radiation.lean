module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Thermodynamics.StateFunctions.EnergyEquation

/-!
# Thermal radiation: the Stefan–Boltzmann law

Radiation in equilibrium in a volume `V` at temperature `T`. Its energy density `u` depends on the
temperature only, and its pressure is a third of the energy density (from electromagnetism, or from
the kinetic theory of a gas of photons). The fundamental relation then forces `u(T) = a T⁴`. The
constant `a` is not determined by thermodynamics. All in coordinates `(T, V)` with `T, V > 0`.

## Physical assumptions
- The fundamental relation (`IsFundamentalRelation`).
- `U = u(T) V` and `p = u(T) / 3`, which describe the system and are inputs.

## Main results
- `stefanBoltzmann`: `u(T) = a T⁴` and `S = (4/3) a T³ V + const`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, Part 1, §63
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., §3.6
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.Thermodynamics.StateFunctions

/-- The states of the radiation: temperature and volume are positive. -/
def positiveQuadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

theorem isOpen_positiveQuadrant : IsOpen positiveQuadrant := isOpen_Ioi.prod isOpen_Ioi

/-- **Stefan–Boltzmann law**: radiation with `U = u(T) V` and `p = u(T) / 3` has `u(T) = a T⁴`
for a constant `a`, and its entropy is `S = (4/3) a T³ V` up to a constant. -/
theorem stefanBoltzmann {T p V S U : ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    (h : IsFundamentalRelation positiveQuadrant T p V S U)
    (hT : EqOn T Prod.fst positiveQuadrant) (hV : EqOn V Prod.snd positiveQuadrant)
    (hU : EqOn U (fun x => u x.1 * x.2) positiveQuadrant)
    (hp : EqOn p (fun x => u x.1 / 3) positiveQuadrant) :
    ∃ a c : ℝ, (∀ t, 0 < t → u t = a * t ^ 4) ∧
      ∀ x ∈ positiveQuadrant, S x = 4 / 3 * a * x.1 ^ 3 * x.2 + c := by
  have mem : ∀ t v : ℝ, 0 < t → 0 < v → (t, v) ∈ positiveQuadrant := fun t v ht hv => ⟨ht, hv⟩
  -- `u = 3 p` is differentiable
  have hu : ∀ t, 0 < t → DifferentiableAt ℝ u t := by
    intro t ht
    have h1 : DifferentiableAt ℝ (fun s => 3 * p (s, 1)) t :=
      ((h.differentiableAt_pressure (mem t 1 ht one_pos)).comp t
        (differentiableAt_id.prodMk (differentiableAt_const _))).const_mul 3
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [hp (mem s 1 hs one_pos)]; ring
  -- the derivatives of `u(T) V` and `u(T) / 3`
  have hdU : ∀ x ∈ positiveQuadrant,
      partialFst U x = deriv u x.1 * x.2 ∧ partialSnd U x = u x.1 ∧
        partialFst p x = deriv u x.1 / 3 := by
    intro x hx
    have h1 := (hu x.1 hx.1).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
    have hUx := (h1.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := x))).congr_of_eventuallyEq
      (hU.eventuallyEq_of_mem (isOpen_positiveQuadrant.mem_nhds hx))
    have hpx := (h1.mul_const (3 : ℝ)⁻¹).congr_of_eventuallyEq (f₁ := p)
      (hp.eventuallyEq_of_mem (isOpen_positiveQuadrant.mem_nhds hx))
    simp only [partialFst, partialSnd, hUx.fderiv, hpx.fderiv]
    simp [mul_comm, div_eq_mul_inv]
  -- the energy equation: `T u' = 4 u`
  have hode : ∀ t, 0 < t → t * deriv u t = 4 * u t := by
    intro t ht
    have hx := mem t 1 ht one_pos
    have h1 := h.partialSnd_energy_of_coords_TV hT hV hx
    rw [(hdU _ hx).2.1, (hdU _ hx).2.2, hp hx] at h1
    simp only at h1
    linear_combination (-3 : ℝ) * h1
  -- hence `u / T⁴` is constant
  have hq : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s => u s / s ^ 4) 0 t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    refine ((hu t ht).hasDerivAt.div (hasDerivAt_pow 4 t) (pow_ne_zero 4 ht0)).congr_deriv ?_
    have : deriv u t * t ^ 4 - u t * ((4 : ℕ) * t ^ (4 - 1)) = 0 := by
      push_cast
      linear_combination t ^ 3 * hode t ht
    rw [this, zero_div]
  set a := u 1 / 1 ^ 4 with ha
  have hua : ∀ t, 0 < t → u t = a * t ^ 4 := by
    intro t ht
    have := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs => (hq s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hq s hs).deriv) (mem_Ioi.2 ht) (mem_Ioi.2 one_pos)
    rw [← ha] at this
    rwa [div_eq_iff (pow_ne_zero 4 ht.ne')] at this
  have hdu : ∀ t, 0 < t → deriv u t = 4 * a * t ^ 3 := by
    intro t ht
    have : u =ᶠ[𝓝 t] fun s => a * s ^ 4 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hua s hs
    rw [this.deriv_eq, ((hasDerivAt_pow 4 t).const_mul a).deriv]
    push_cast; ring
  -- the entropy
  set W : ℝ × ℝ → ℝ := fun x => S x - 4 / 3 * a * x.1 ^ 3 * x.2 with hW
  have hdW : ∀ x ∈ positiveQuadrant, HasFDerivAt W (0 : ℝ × ℝ →L[ℝ] ℝ) x := by
    intro x hx
    have ht0 : x.1 ≠ 0 := ne_of_gt hx.1
    have h1 : partialFst S x = 4 * a * x.1 ^ 2 * x.2 := by
      have := h.partialFst_energy_of_coords_TV hT hV hx
      rw [(hdU x hx).1, hdu _ hx.1] at this
      exact mul_left_cancel₀ ht0 (by linear_combination -this)
    have h2 : partialSnd S x = 4 / 3 * a * x.1 ^ 3 := by
      have := h.partialSnd_energy hx
      rw [(hdU x hx).2.1, (partial_of_eqOn_snd h.isOpen hV hx).2, hT hx, hp hx] at this
      simp only [mul_one] at this
      rw [hua _ hx.1] at this
      exact mul_left_cancel₀ ht0 (by linear_combination -this)
    have h3 := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 3).const_mul (4 / 3 * a)).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x)))
    refine ((h.differentiableAt_entropy hx).hasFDerivAt.sub h3).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul,
      _root_.zero_apply, fderiv_apply_eq_partial S x v, h1, h2]
    push_cast; ring
  obtain ⟨c, hc⟩ := isOpen_positiveQuadrant.exists_is_const_of_fderiv_eq_zero
    (𝕜 := ℝ) (f := W) (isPreconnected_Ioi.prod isPreconnected_Ioi)
    (fun x hx => (hdW x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hdW x hx).fderiv)
  refine ⟨a, c, hua, fun x hx => ?_⟩
  have := hc x hx
  simp only [hW] at this
  linear_combination this

end PhysicsMath.Thermodynamics.StateFunctions
