module

public import PhysicsMath.CondensedMatter.WeylSemimetals.ChiralMagneticEffect
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The longitudinal magnetoconductance of a Weyl semimetal

Two nodes of chirality `χ = ±1`, filled up to the energy `μ > 0` above the node. The anomaly moves
electrons from one to the other at the rate `q² E B/(4π²ħ²)`, and scattering between the nodes, with
the relaxation time `τ`, moves them back. In the stationary state

`n₊ - n₋ = q² E B τ/(2π²ħ²)`,

and every solution of the balance equations approaches this difference. A node holds
`μ³/(6π²ħ³v³)` states per volume below `μ`, with the density of states `μ²/(2π²ħ³v³)`, so the
chemical potentials differ, and the chiral magnetic effect gives a current along the field:

`J = σ E`, `σ = q⁴ B² v³ τ/(4π²ħμ²)`.

The conductivity of this mechanism grows as `B²`: the **negative longitudinal magnetoresistance** of
Weyl semimetals.

## Physical assumptions
The inputs of `ChiralAnomaly.lean` and `ChiralMagneticEffect.lean`; scattering between the two
nodes is described by one relaxation time `τ`, and within a node it is so fast that each has a
chemical potential of its own. The density of a node is that of the zero temperature (`μ ≫ T`)
and of the dispersion `ħv|k|` without field: a weak field.

## Main definitions
- `IsNodeBalance p τ E n₊ n₋`
- `nodeDensity p v μ`, `chemicalPotential p v n`
- `anomalyImbalance p τ E`

## Main results
- `IsNodeBalance.tendsto_sub`, `sub_eq_of_stationary`
- `nodeDensity_eq`, `hasDerivAt_nodeDensity`
- `hasDerivAt_magnetoCurrent`: **`σ = q⁴B²v³τ/(4π²ħμ²)`**

## Not covered
The Boltzmann equation, scattering within a node, strong fields, where only the level `0` is
filled, and the ordinary Drude conductivity.

## References
- H. B. Nielsen, M. Ninomiya, *The Adler–Bell–Jackiw anomaly and Weyl fermions in a crystal*,
  Phys. Lett. B **130**, 389 (1983)
- D. T. Son, B. Z. Spivak, *Chiral anomaly and classical negative magnetoresistance of Weyl
  metals*, Phys. Rev. B **88**, 104412 (2013)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals

open PhysicsMath.CondensedMatter.QuantumHall MeasureTheory Filter Topology
open scoped Real

variable (p : ChargedParticle)

/-- **The balance of the two nodes**: each gains `±q²EB/(4π²ħ²)` by the anomaly and loses
`(n₊ - n₋)/(2τ)` to the other by scattering. -/
structure IsNodeBalance (τ E : ℝ) (np nm : ℝ → ℝ) : Prop where
  /-- The node of chirality `1`. -/
  plus : ∀ t, HasDerivAt np
    (p.charge ^ 2 * E * p.field / (4 * π ^ 2 * p.hbar ^ 2) - (np t - nm t) / (2 * τ)) t
  /-- The node of chirality `-1`. -/
  minus : ∀ t, HasDerivAt nm
    (-(p.charge ^ 2 * E * p.field / (4 * π ^ 2 * p.hbar ^ 2)) + (np t - nm t) / (2 * τ)) t

/-- The stationary difference `q² E B τ/(2π²ħ²)` of the densities. -/
noncomputable def anomalyImbalance (τ E : ℝ) : ℝ :=
  p.charge ^ 2 * E * p.field * τ / (2 * π ^ 2 * p.hbar ^ 2)

variable {p} {τ E : ℝ} {np nm : ℝ → ℝ}

theorem IsNodeBalance.hasDerivAt_sub (h : IsNodeBalance p τ E np nm) (hτ : τ ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => np t - nm t - anomalyImbalance p τ E)
      (-(np t - nm t - anomalyImbalance p τ E) / τ) t := by
  refine (((h.plus t).sub (h.minus t)).sub_const _).congr_deriv ?_
  have := p.hbar_pos.ne'
  rw [anomalyImbalance]
  field_simp
  ring

/-- The total number of electrons is conserved. -/
theorem IsNodeBalance.add_eq (h : IsNodeBalance p τ E np nm) (t : ℝ) :
    np t + nm t = np 0 + nm 0 := by
  have hd : ∀ s, HasDerivAt (fun t => np t + nm t) 0 s := fun s =>
    ((h.plus s).add (h.minus s)).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- A stationary state has the difference `q²EBτ/(2π²ħ²)`. -/
theorem sub_eq_of_stationary {a b : ℝ} (h : IsNodeBalance p τ E (fun _ => a) fun _ => b)
    (hτ : τ ≠ 0) : a - b = anomalyImbalance p τ E := by
  have h' := (h.hasDerivAt_sub hτ 0).unique (hasDerivAt_const (0 : ℝ) _)
  rw [div_eq_zero_iff, neg_eq_zero, sub_eq_zero] at h'
  exact h'.resolve_right hτ

/-- Every solution of the balance equations approaches the stationary difference. -/
theorem IsNodeBalance.tendsto_sub (h : IsNodeBalance p τ E np nm) (hτ : 0 < τ) :
    Tendsto (fun t => np t - nm t) atTop (𝓝 (anomalyImbalance p τ E)) := by
  set u : ℝ → ℝ := fun t => np t - nm t - anomalyImbalance p τ E with hu
  have hd : ∀ s, HasDerivAt (fun t => u t * Real.exp (t / τ)) 0 s := fun s =>
    ((h.hasDerivAt_sub hτ.ne' s).mul ((hasDerivAt_id' s).div_const τ).exp).congr_deriv
      (by ring)
  have hsol : ∀ t, u t = u 0 * Real.exp (-(t / τ)) := by
    intro t
    have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [zero_div, Real.exp_zero, mul_one] at hc
    rw [Real.exp_neg, ← hc, mul_inv_cancel_right₀ (Real.exp_ne_zero _)]
  have h0 : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => u 0 * Real.exp (-(t / τ))) atTop (𝓝 (u 0 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hτ)).const_mul _
    rw [mul_zero] at h1
    exact h1.congr fun t => (hsol t).symm
  have h2 := h0.add_const (anomalyImbalance p τ E)
  rw [zero_add] at h2
  exact h2.congr fun t => by rw [hu, sub_add_cancel]

/-! ### The states of a node -/

variable (p)

/-- The number of states per volume of a node with energies `ħv|k|` below `μ`: the volume of the
ball in `k`-space divided by `(2π)³`. -/
noncomputable def nodeDensity (v μ : ℝ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (μ / (v * p.hbar))) / (2 * π) ^ 3

/-- The chemical potential `ħv (6π² n)^{1/3}` of a node with `n` states per volume. -/
noncomputable def chemicalPotential (v n : ℝ) : ℝ := v * p.hbar * (6 * π ^ 2 * n) ^ (3⁻¹ : ℝ)

variable {p} {v μ : ℝ}

theorem nodeDensity_eq (hv : 0 < v) (hμ : 0 ≤ μ) :
    nodeDensity p v μ = μ ^ 3 / (6 * π ^ 2 * p.hbar ^ 3 * v ^ 3) := by
  have h : 0 ≤ μ / (v * p.hbar) := div_nonneg hμ (mul_pos hv p.hbar_pos).le
  rw [nodeDensity, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal h, ENNReal.toReal_ofReal (by positivity)]
  have := p.hbar_pos.ne'
  have := hv.ne'
  field_simp
  ring

/-- The density of states of a node is `μ²/(2π²ħ³v³)`. -/
theorem hasDerivAt_nodeDensity (hv : 0 < v) (hμ : 0 < μ) :
    HasDerivAt (nodeDensity p v) (μ ^ 2 / (2 * π ^ 2 * p.hbar ^ 3 * v ^ 3)) μ := by
  have h := (hasDerivAt_pow 3 μ).div_const (6 * π ^ 2 * p.hbar ^ 3 * v ^ 3)
  have e : ((3 : ℕ) : ℝ) * μ ^ (3 - 1) / (6 * π ^ 2 * p.hbar ^ 3 * v ^ 3)
      = μ ^ 2 / (2 * π ^ 2 * p.hbar ^ 3 * v ^ 3) := by
    have := p.hbar_pos.ne'
    have := hv.ne'
    push_cast
    field_simp
    ring
  rw [e] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hμ] with x hx
  exact nodeDensity_eq hv hx.le

private theorem six_pi_sq_mul_nodeDensity (hv : 0 < v) (hμ : 0 ≤ μ) :
    6 * π ^ 2 * nodeDensity p v μ = (μ / (v * p.hbar)) ^ 3 := by
  have := p.hbar_pos.ne'
  have := hv.ne'
  rw [nodeDensity_eq hv hμ]
  field_simp

/-- `chemicalPotential` inverts `nodeDensity`. -/
theorem chemicalPotential_nodeDensity (hv : 0 < v) (hμ : 0 ≤ μ) :
    chemicalPotential p v (nodeDensity p v μ) = μ := by
  have h : 0 ≤ μ / (v * p.hbar) := div_nonneg hμ (mul_pos hv p.hbar_pos).le
  have e := Real.pow_rpow_inv_natCast h three_ne_zero
  rw [Nat.cast_ofNat] at e
  rw [chemicalPotential, six_pi_sq_mul_nodeDensity hv hμ, e,
    mul_div_cancel₀ _ (mul_pos hv p.hbar_pos).ne']

/-- The derivative of the chemical potential is the inverse density of states. -/
theorem hasDerivAt_chemicalPotential (hv : 0 < v) (hμ : 0 < μ) :
    HasDerivAt (chemicalPotential p v) (2 * π ^ 2 * p.hbar ^ 3 * v ^ 3 / μ ^ 2)
      (nodeDensity p v μ) := by
  have hħ := p.hbar_pos
  have hx : 0 < μ / (v * p.hbar) := div_pos hμ (mul_pos hv hħ)
  have h6 := six_pi_sq_mul_nodeDensity (p := p) hv hμ.le
  have h := (((hasDerivAt_id' (nodeDensity p v μ)).const_mul (6 * π ^ 2)).rpow_const
    (p := (3⁻¹ : ℝ)) (Or.inl (h6 ▸ (pow_pos hx 3).ne'))).const_mul (v * p.hbar)
  refine h.congr_deriv ?_
  have e : (6 * π ^ 2 * nodeDensity p v μ) ^ ((3⁻¹ : ℝ) - 1) = ((μ / (v * p.hbar)) ^ 2)⁻¹ := by
    have h3 := Real.pow_rpow_inv_natCast hx.le three_ne_zero
    rw [Nat.cast_ofNat] at h3
    rw [h6, Real.rpow_sub (pow_pos hx 3), h3, Real.rpow_one, pow_succ' _ 2, div_mul_cancel_left₀
      hx.ne']
  rw [e]
  have := hv.ne'
  have := hμ.ne'
  have := hħ.ne'
  field_simp
  ring

/-! ### The current -/

/-- **The negative magnetoresistance.** Let each node have the chemical potential which belongs to
its density `n(μ) ± (n₊ - n₋)/2` in the stationary state. The chiral magnetic current of the two
nodes then has, at `E = 0`, the derivative `σ = q⁴B²v³τ/(4π²ħμ²)` in the electric field. -/
theorem hasDerivAt_magnetoCurrent (hv : 0 < v) (hμ : 0 < μ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt
      (fun E => magneticCurrent p 1 v
          (chemicalPotential p v (nodeDensity p v μ + anomalyImbalance p τ E / 2)) T
        + magneticCurrent p (-1) v
          (chemicalPotential p v (nodeDensity p v μ - anomalyImbalance p τ E / 2)) T)
      (p.charge ^ 4 * p.field ^ 2 * v ^ 3 * τ / (4 * π ^ 2 * p.hbar * μ ^ 2)) 0 := by
  have hn : HasDerivAt (fun E => anomalyImbalance p τ E / 2)
      (p.charge ^ 2 * p.field * τ / (2 * π ^ 2 * p.hbar ^ 2) / 2) 0 := by
    have h := ((((hasDerivAt_id' (0 : ℝ)).const_mul (p.charge ^ 2)).mul_const p.field).mul_const
      τ).div_const (2 * π ^ 2 * p.hbar ^ 2) |>.div_const 2
    rw [mul_one] at h
    exact h
  have h0 : anomalyImbalance p τ 0 / 2 = 0 := by simp [anomalyImbalance]
  have hplus : HasDerivAt
      (fun E => chemicalPotential p v (nodeDensity p v μ + anomalyImbalance p τ E / 2))
      (2 * π ^ 2 * p.hbar ^ 3 * v ^ 3 / μ ^ 2
        * (p.charge ^ 2 * p.field * τ / (2 * π ^ 2 * p.hbar ^ 2) / 2)) 0 := by
    have hc : HasDerivAt (chemicalPotential p v) (2 * π ^ 2 * p.hbar ^ 3 * v ^ 3 / μ ^ 2)
        (nodeDensity p v μ + anomalyImbalance p τ 0 / 2) := by
      rw [h0, add_zero]
      exact hasDerivAt_chemicalPotential hv hμ
    have := hc.comp (0 : ℝ) (hn.const_add (nodeDensity p v μ))
    exact this
  have hminus : HasDerivAt
      (fun E => chemicalPotential p v (nodeDensity p v μ - anomalyImbalance p τ E / 2))
      (2 * π ^ 2 * p.hbar ^ 3 * v ^ 3 / μ ^ 2
        * -(p.charge ^ 2 * p.field * τ / (2 * π ^ 2 * p.hbar ^ 2) / 2)) 0 := by
    have hc : HasDerivAt (chemicalPotential p v) (2 * π ^ 2 * p.hbar ^ 3 * v ^ 3 / μ ^ 2)
        (nodeDensity p v μ - anomalyImbalance p τ 0 / 2) := by
      rw [h0, sub_zero]
      exact hasDerivAt_chemicalPotential hv hμ
    have := hc.comp (0 : ℝ) (hn.const_sub (nodeDensity p v μ))
    exact this
  have h := (hplus.sub hminus).const_mul
    (p.charge ^ 2 * p.field / (4 * π ^ 2 * p.hbar ^ 2))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun E => ?_)).congr_deriv ?_
  · change _ = p.charge ^ 2 * p.field / (4 * π ^ 2 * p.hbar ^ 2)
      * (chemicalPotential p v (nodeDensity p v μ + anomalyImbalance p τ E / 2)
        - chemicalPotential p v (nodeDensity p v μ - anomalyImbalance p τ E / 2))
    rw [magneticCurrent_eq (Or.inl rfl) hv hT, magneticCurrent_eq (Or.inr rfl) hv hT]
    ring
  · have := p.hbar_pos.ne'
    have := hμ.ne'
    field_simp
    ring

end PhysicsMath.CondensedMatter.WeylSemimetals
