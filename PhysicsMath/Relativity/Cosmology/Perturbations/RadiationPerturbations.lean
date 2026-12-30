module

public import PhysicsMath.Mathematics.SphericalBesselLimit
public import PhysicsMath.Relativity.Cosmology.Fluctuations.ConformalMetric
public import PhysicsMath.Relativity.Cosmology.Perturbations.FluidWaves

/-!
# Perturbations in a universe of radiation: sound waves that decay

In a flat universe of radiation, `a ∝ η`, `p = ρ/3`, `c² = 1/3`, the potential of a wave that
stays finite at the beginning is

`Φ = 3 Φ₀ (sin x - x cos x)/x³`, `x = kη/√3`.

It is constant, `Φ₀`, before the wave enters the horizon, and then it is a sound wave that decays
like `x⁻²`, while the density contrast oscillates: `δρ/ρ ≈ 6 Φ₀ cos x`.

## Physical assumptions
- Einstein's equation, through the equations of `FluidWaves.lean`.

## Inputs
As in `FluidWaves.lean`, with `p = ρ/3`. That the potential stays finite for `η → 0` selects the
solution.

## Main definitions
- `radiationPotential`

## Main results
- `isFluidBackground_radiation`, `isFluidPotential_radiationPotential`
- `exists_waveSolution_radiationPotential`
- `IsFluidPotential.eqOn_radiationPotential`: the only solution with `Φ → Φ₀`
- `tendsto_radiationPotential`, `tendsto_radiationPotential_atTop`,
  `tendsto_sq_mul_radiationPotential`
- `radiation_densityContrast`, `tendsto_radiation_densityContrast`

## Not covered
The solution that diverges at the beginning, the damping of the sound waves by the free flight of
the light, the coupling to other matter.

## References
- E. Lifshitz, *On the gravitational stability of the expanding universe*, J. Phys. (USSR) 10, 116
  (1946)
- H. Kodama, M. Sasaki, *Cosmological Perturbation Theory*, Prog. Theor. Phys. Suppl. 78, 1 (1984)
-/

@[expose] public section

open scoped ContDiff Topology
open Filter Set PhysicsMath.Mathematics

namespace PhysicsMath.Relativity.Cosmology

variable {κ k Φ₀ η C : ℝ} {A E W : ℝ → ℝ}

/-- The potential `3 Φ₀ (sin x - x cos x)/x³`, `x = kη/√3`. -/
noncomputable def radiationPotential (k Φ₀ η : ℝ) : ℝ :=
  3 * Φ₀ * ((Real.sin (k * η / √3) - k * η / √3 * Real.cos (k * η / √3)) / (k * η / √3) ^ 3)

/-- The potential does not depend on the sign of the wave number. -/
private theorem radiationPotential_neg (k Φ₀ : ℝ) :
    radiationPotential (-k) Φ₀ = radiationPotential k Φ₀ := by
  funext η
  have h : -k * η / √3 = -(k * η / √3) := by ring
  rw [radiationPotential, radiationPotential, h]
  generalize k * η / √3 = x
  rw [Real.sin_neg, Real.cos_neg, neg_mul,
    show -Real.sin x - -(x * Real.cos x) = -(Real.sin x - x * Real.cos x) by ring,
    Odd.neg_pow (by decide : Odd 3), neg_div_neg_eq]

private theorem deriv_hubbleRate_linear (hC : 0 < C) (hη : 0 < η) :
    deriv (hubbleRate (linearScaleFactor C hC)) η = -(1 / η ^ 2) := by
  have e : hubbleRate (linearScaleFactor C hC) = fun s => s⁻¹ :=
    funext fun s => by rw [hubbleRate_linear, one_div]
  rw [e, (hasDerivAt_inv hη.ne').deriv, one_div]

/-- **Radiation**: `a = C η` with `ρ = 3/(κ C² η⁴)`, `p = ρ/3` solves the background equations. -/
theorem isFluidBackground_radiation (hκ : κ ≠ 0) (hC : 0 < C) :
    IsFluidBackground (linearScaleFactor C hC) κ (fun η => 3 / (κ * C ^ 2 * η ^ 4))
      (fun η => 3 / (κ * C ^ 2 * η ^ 4) / 3) fun _ => 1 / 3 := by
  have hd : ∀ η : ℝ, 0 < η → DifferentiableAt ℝ (fun η => 3 / (κ * C ^ 2 * η ^ 4)) η :=
    fun η hη => (differentiableAt_const _).div ((differentiableAt_id.pow 4).const_mul _)
      (mul_ne_zero (mul_ne_zero hκ (pow_ne_zero 2 hC.ne')) (pow_ne_zero 4 hη.ne'))
  refine ⟨hd, fun η (hη : 0 < η) => ?_, fun η (hη : 0 < η) => ?_,
    fun η (hη : 0 < η) => ?_⟩
  · rw [hubbleRate_linear]
    change _ = κ * ((C * η) ^ 2 * _)
    have := hη.ne'
    have := hC.ne'
    field_simp
  · rw [hubbleRate_linear, deriv_hubbleRate_linear hC hη]
    change _ = κ / 2 * ((C * η) ^ 2 * _)
    have := hη.ne'
    have := hC.ne'
    field_simp
    ring
  · exact ((hd η hη).hasDerivAt.div_const 3).congr_deriv (by ring)

private theorem isFluidPotential_radiation_iff (hC : 0 < C) :
    IsFluidPotential (linearScaleFactor C hC) (fun _ => 1 / 3) k A ↔ ∀ η, 0 < η →
      DifferentiableAt ℝ A η ∧ DifferentiableAt ℝ (deriv A) η ∧
        deriv (deriv A) η + 4 / η * deriv A η + (k / √3) ^ 2 * A η = 0 := by
  refine forall₂_congr fun η (hη : 0 < η) => and_congr_right' (and_congr_right' ?_)
  have e : deriv (deriv A) η
        + 3 * hubbleRate (linearScaleFactor C hC) η * (1 + 1 / 3) * deriv A η
        + (1 / 3 * k ^ 2 + 2 * deriv (hubbleRate (linearScaleFactor C hC)) η
          + (1 + 3 * (1 / 3)) * hubbleRate (linearScaleFactor C hC) η ^ 2) * A η
      = deriv (deriv A) η + 4 / η * deriv A η + (k / √3) ^ 2 * A η := by
    rw [hubbleRate_linear, deriv_hubbleRate_linear hC hη, div_pow k,
      Real.sq_sqrt zero_le_three]
    ring
  rw [e]

/-- The two solutions `f(qη)/(qη)³` with `f = sin x - x cos x` or `cos x + x sin x`, and their
derivatives. -/
private theorem solutions_radiation {q : ℝ} (hq : q ≠ 0) (hη : η ≠ 0) :
    let y₁ := fun s => (Real.sin (q * s) - q * s * Real.cos (q * s)) / (q * s) ^ 3
    let y₁' := fun s => q * (Real.sin (q * s) / (q * s) ^ 2 - 3 * Real.sin (q * s) / (q * s) ^ 4
      + 3 * Real.cos (q * s) / (q * s) ^ 3)
    let y₂ := fun s => (Real.cos (q * s) + q * s * Real.sin (q * s)) / (q * s) ^ 3
    let y₂' := fun s => q * (Real.cos (q * s) / (q * s) ^ 2 - 3 * Real.cos (q * s) / (q * s) ^ 4
      - 3 * Real.sin (q * s) / (q * s) ^ 3)
    HasDerivAt y₁ (y₁' η) η ∧ HasDerivAt y₁' (-(4 / η * y₁' η) - q ^ 2 * y₁ η) η ∧
    HasDerivAt y₂ (y₂' η) η ∧ HasDerivAt y₂' (-(4 / η * y₂' η) - q ^ 2 * y₂ η) η := by
  intro y₁ y₁' y₂ y₂'
  have hx : q * η ≠ 0 := mul_ne_zero hq hη
  have dx : HasDerivAt (fun s => q * s) q η := by
    simpa using (hasDerivAt_id η).const_mul q
  have dp : ∀ n : ℕ, HasDerivAt (fun s => (q * s) ^ n) (n * (q * η) ^ (n - 1) * q) η :=
    fun n => dx.pow n
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((dx.sin.sub (dx.mul dx.cos)).div (dp 3) (pow_ne_zero 3 hx)).congr_deriv ?_
    simp only [y₁', Pi.sub_apply, Pi.mul_apply]
    push_cast
    field_simp
    ring
  · refine ((((dx.sin.div (dp 2) (pow_ne_zero 2 hx)).sub
      ((dx.sin.const_mul 3).div (dp 4) (pow_ne_zero 4 hx))).add
      ((dx.cos.const_mul 3).div (dp 3) (pow_ne_zero 3 hx))).const_mul q).congr_deriv ?_
    simp only [y₁', y₁]
    push_cast
    field_simp
    ring
  · refine ((dx.cos.add (dx.mul dx.sin)).div (dp 3) (pow_ne_zero 3 hx)).congr_deriv ?_
    simp only [y₂', Pi.add_apply, Pi.mul_apply]
    push_cast
    field_simp
    ring
  · refine ((((dx.cos.div (dp 2) (pow_ne_zero 2 hx)).sub
      ((dx.cos.const_mul 3).div (dp 4) (pow_ne_zero 4 hx))).sub
      ((dx.sin.const_mul 3).div (dp 3) (pow_ne_zero 3 hx))).const_mul q).congr_deriv ?_
    simp only [y₂', y₂]
    push_cast
    field_simp
    ring

private theorem radiationPotential_eq (k Φ₀ : ℝ) :
    radiationPotential k Φ₀ = fun η => 3 * Φ₀ *
      ((Real.sin (k / √3 * η) - k / √3 * η * Real.cos (k / √3 * η)) / (k / √3 * η) ^ 3) := by
  funext η
  rw [radiationPotential, show k / √3 * η = k * η / √3 from div_mul_eq_mul_div _ _ _]

/-- `radiationPotential` solves the equation of the potential. -/
theorem isFluidPotential_radiationPotential (hC : 0 < C) (hk : k ≠ 0) (Φ₀ : ℝ) :
    IsFluidPotential (linearScaleFactor C hC) (fun _ => 1 / 3) k (radiationPotential k Φ₀) := by
  rw [isFluidPotential_radiation_iff, radiationPotential_eq]
  intro η hη
  have hq : k / √3 ≠ 0 := div_ne_zero hk (Real.sqrt_ne_zero'.2 three_pos)
  have h := fun s (hs : (0 : ℝ) < s) => solutions_radiation hq hs.ne'
  have e : deriv (fun s => 3 * Φ₀ * ((Real.sin (k / √3 * s)
        - k / √3 * s * Real.cos (k / √3 * s)) / (k / √3 * s) ^ 3))
      =ᶠ[𝓝 η] fun s => 3 * Φ₀ * (k / √3 * (Real.sin (k / √3 * s) / (k / √3 * s) ^ 2
        - 3 * Real.sin (k / √3 * s) / (k / √3 * s) ^ 4
        + 3 * Real.cos (k / √3 * s) / (k / √3 * s) ^ 3)) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hη) fun s hs => ((h s hs).1.const_mul _).deriv
  have d1 := (h η hη).1.const_mul (3 * Φ₀)
  have d2 := (((h η hη).2.1).const_mul (3 * Φ₀)).congr_of_eventuallyEq e
  refine ⟨d1.differentiableAt, d2.differentiableAt, ?_⟩
  rw [d2.deriv, d1.deriv]
  ring

/-- There is a solution of all of Einstein's equations to first order with this potential. -/
theorem exists_waveSolution_radiationPotential (hκ : κ ≠ 0) (hC : 0 < C) (hk : k ≠ 0) (Φ₀ : ℝ) :
    ∃ E W, IsFluidWaveSolution (linearScaleFactor C hC) κ (fun η => 3 / (κ * C ^ 2 * η ^ 4))
      (fun η => 3 / (κ * C ^ 2 * η ^ 4) / 3) (fun _ => 1 / 3) k (radiationPotential k Φ₀) E W := by
  refine (isFluidPotential_radiationPotential hC hk Φ₀).exists_waveSolution hκ
    (fun η (hη : 0 < η) => ?_) ?_
  · have : 0 < 3 / (κ * C ^ 2 * η ^ 4) ∨ 3 / (κ * C ^ 2 * η ^ 4) < 0 :=
      (div_ne_zero three_ne_zero (mul_ne_zero (mul_ne_zero hκ (pow_ne_zero 2 hC.ne'))
        (pow_ne_zero 4 hη.ne'))).lt_or_gt.symm
    rcases this with h | h
    · exact (by linarith : (0 : ℝ) < _).ne'
    · exact (by linarith : _ < (0 : ℝ)).ne
  · have hq : k / √3 ≠ 0 := div_ne_zero hk (Real.sqrt_ne_zero'.2 three_pos)
    have hx : ContDiffOn ℝ ∞ (fun η : ℝ => k / √3 * η) (Ioi 0) :=
      contDiffOn_const.mul contDiffOn_id
    rw [radiationPotential_eq]
    exact contDiffOn_const.mul ((hx.sin.sub (hx.mul hx.cos)).div (hx.pow 3)
      fun η (hη : 0 < η) => pow_ne_zero 3 (mul_ne_zero hq hη.ne'))

/-- **The potential is `Φ₀` before the wave enters the horizon.** -/
theorem tendsto_radiationPotential (hk : k ≠ 0) (Φ₀ : ℝ) :
    Tendsto (radiationPotential k Φ₀) (𝓝[>] 0) (𝓝 Φ₀) := by
  have hq : k / √3 ≠ 0 := div_ne_zero hk (Real.sqrt_ne_zero'.2 three_pos)
  have hx : Tendsto (fun η => k / √3 * η) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun η (hη : 0 < η) =>
      mul_ne_zero hq hη.ne'⟩
    have : Tendsto (fun η : ℝ => k / √3 * η) (𝓝 0) (𝓝 (k / √3 * 0)) := tendsto_id.const_mul _
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := (tendsto_sin_sub_mul_cos_div_cube.comp hx).const_mul (3 * Φ₀)
  have e : 3 * Φ₀ * (1 / 3) = Φ₀ := by ring
  rw [e] at h
  rw [radiationPotential_eq]
  exact h

/-- For two solutions of `Φ'' + (4/η) Φ' + q² Φ = 0` the Wronskian times `η⁴` is constant. -/
private theorem fluid_wronskian_const {q : ℝ} {y y' : ℝ → ℝ}
    (h : ∀ η, 0 < η → DifferentiableAt ℝ A η ∧ DifferentiableAt ℝ (deriv A) η ∧
      deriv (deriv A) η + 4 / η * deriv A η + q ^ 2 * A η = 0)
    (hy : ∀ η, 0 < η → HasDerivAt y (y' η) η ∧
      HasDerivAt y' (-(4 / η * y' η) - q ^ 2 * y η) η) :
    ∃ K, ∀ η ∈ Ioi (0 : ℝ), η ^ 4 * (A η * y' η - deriv A η * y η) = K := by
  have hd : ∀ η ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => s ^ 4 * (A s * y' s - deriv A s * y s)) 0 η := fun η (hη : 0 < η) => by
    obtain ⟨d1, d2, ode⟩ := h η hη
    refine ((hasDerivAt_pow 4 η).mul ((d1.hasDerivAt.mul (hy η hη).2).sub
      (d2.hasDerivAt.mul (hy η hη).1))).congr_deriv ?_
    have e : deriv (deriv A) η = -(4 / η * deriv A η) - q ^ 2 * A η := by
      linear_combination ode
    have := hη.ne'
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [e]
    push_cast
    field_simp
    ring
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun η hη => (hd η hη).differentiableAt.differentiableWithinAt) fun η hη => (hd η hη).deriv

/-- **The only solution that tends to `Φ₀` at the beginning** is `radiationPotential`. -/
theorem IsFluidPotential.eqOn_radiationPotential {hC : 0 < C}
    (h : IsFluidPotential (linearScaleFactor C hC) (fun _ => 1 / 3) k A) (hk : k ≠ 0)
    (h0 : Tendsto A (𝓝[>] 0) (𝓝 Φ₀)) : EqOn A (radiationPotential k Φ₀) (Ioi 0) := by
  rw [isFluidPotential_radiation_iff] at h
  set q := k / √3 with hqdef
  have hq : q ≠ 0 := div_ne_zero hk (Real.sqrt_ne_zero'.2 three_pos)
  clear_value q
  have wr := fun y y' hy => fluid_wronskian_const (y := y) (y' := y') h hy
  set y₁ := fun s => (Real.sin (q * s) - q * s * Real.cos (q * s)) / (q * s) ^ 3 with hy₁
  set y₂ := fun s => (Real.cos (q * s) + q * s * Real.sin (q * s)) / (q * s) ^ 3 with hy₂
  obtain ⟨K₁, h1⟩ := wr y₁ _ fun η hη =>
    ⟨(solutions_radiation hq hη.ne').1, (solutions_radiation hq hη.ne').2.1⟩
  obtain ⟨K₂, h2⟩ := wr y₂ _ fun η hη =>
    ⟨(solutions_radiation hq hη.ne').2.2.1, (solutions_radiation hq hη.ne').2.2.2⟩
  have comb : ∀ η ∈ Ioi (0 : ℝ), A η = -(K₂ * q ^ 3) * y₁ η + K₁ * q ^ 3 * y₂ η := by
    intro η (hη : 0 < η)
    have e1 := h1 η hη
    have e2 := h2 η hη
    have hη0 := hη.ne'
    rw [← e1, ← e2]
    simp only [hy₁, hy₂]
    have hsc := Real.sin_sq_add_cos_sq (q * η)
    field_simp
    rw [mul_comm η q]
    linear_combination (-(A η * η ^ 3 * q ^ 3)) * hsc
  -- the second solution diverges, so it does not occur
  have hx : Tendsto (fun η => q * η) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun η : ℝ => q * η) (𝓝 0) (𝓝 (q * 0)) := tendsto_id.const_mul _
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hy1 : Tendsto y₁ (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h := tendsto_radiationPotential hk (1 / 3)
    rw [radiationPotential_eq, ← hqdef] at h
    exact h.congr fun η => by
      simp only [hy₁]
      ring
  have hy2 : Tendsto (fun η => (q * η) ^ 3 * y₂ η) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun x : ℝ => Real.cos x + x * Real.sin x := by fun_prop
    have h := (hc.tendsto 0).comp hx
    simp only [Real.cos_zero, zero_mul, add_zero] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => ?_)
    have := hη.ne'
    simp only [Function.comp_apply, hy₂]
    field_simp
  have hK1 : K₁ * q ^ 3 = 0 := by
    have h3 : Tendsto (fun η => (q * η) ^ 3 * (A η - -(K₂ * q ^ 3) * y₁ η)) (𝓝[>] 0)
        (𝓝 (0 ^ 3 * (Φ₀ - -(K₂ * q ^ 3) * (1 / 3)))) :=
      (hx.pow 3).mul (h0.sub (hy1.const_mul _))
    rw [zero_pow three_ne_zero, zero_mul] at h3
    refine tendsto_nhds_unique ?_ h3
    have h4 := hy2.const_mul (K₁ * q ^ 3)
    rw [mul_one] at h4
    refine h4.congr' (eventually_nhdsWithin_of_forall fun η hη => ?_)
    dsimp only
    rw [comb η hη]
    ring
  have hK2 : -(K₂ * q ^ 3) = 3 * Φ₀ := by
    have h3 := hy1.const_mul (-(K₂ * q ^ 3))
    have h4 : Tendsto (fun η => -(K₂ * q ^ 3) * y₁ η) (𝓝[>] 0) (𝓝 Φ₀) := by
      refine h0.congr' (eventually_nhdsWithin_of_forall fun η hη => ?_)
      rw [comb η hη, hK1, zero_mul, add_zero]
    linear_combination 3 * tendsto_nhds_unique h3 h4
  intro η hη
  rw [comb η hη, hK1, hK2, zero_mul, add_zero, radiationPotential_eq, ← hqdef]

/-- **The potential far inside the horizon** is a sound wave that decays like `x⁻²`:
`x² Φ + 3 Φ₀ cos x → 0`. -/
theorem tendsto_sq_mul_radiationPotential (hk : k ≠ 0) (Φ₀ : ℝ) :
    Tendsto (fun η => (k * η / √3) ^ 2 * radiationPotential k Φ₀ η
      + 3 * Φ₀ * Real.cos (k * η / √3)) atTop (𝓝 0) := by
  wlog hk0 : 0 < k generalizing k
  · refine (this (neg_ne_zero.2 hk) (neg_pos.2 (hk.lt_or_gt.resolve_right hk0))).congr fun η => ?_
    rw [radiationPotential_neg, neg_mul, neg_div, neg_sq, Real.cos_neg]
  have hx : Tendsto (fun η => k * η / √3) atTop atTop :=
    (tendsto_id.const_mul_atTop hk0).atTop_div_const (Real.sqrt_pos.2 three_pos)
  have h : Tendsto (fun η => Real.sin (k * η / √3) / (k * η / √3)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp hx)
    filter_upwards [hx.eventually_gt_atTop 0] with η hη
    rw [Function.comp_apply, norm_div, Real.norm_of_nonneg hη.le, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hη.le
  have h' := h.const_mul (3 * Φ₀)
  rw [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0] with η hη
  have := hη.ne'
  rw [radiationPotential]
  generalize k * η / √3 = x at this ⊢
  field_simp
  ring

/-- **The sound wave decays**: the potential tends to zero long after the wave has entered the
horizon. -/
theorem tendsto_radiationPotential_atTop (hk : k ≠ 0) (Φ₀ : ℝ) :
    Tendsto (radiationPotential k Φ₀) atTop (𝓝 0) := by
  wlog hk0 : 0 < k generalizing k
  · refine (this (neg_ne_zero.2 hk) (neg_pos.2 (hk.lt_or_gt.resolve_right hk0))).congr fun η => ?_
    rw [radiationPotential_neg]
  have hx : Tendsto (fun η => k * η / √3) atTop atTop :=
    (tendsto_id.const_mul_atTop hk0).atTop_div_const (Real.sqrt_pos.2 three_pos)
  have h2 : Tendsto (fun η => ((k * η / √3) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hx)
  have hc : Tendsto (fun η => ((k * η / √3) ^ 2)⁻¹ * Real.cos (k * η / √3)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun η => ?_) h2
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
    exact mul_le_of_le_one_right (inv_nonneg.2 (sq_nonneg _)) (Real.abs_cos_le_one _)
  have h := (h2.mul (tendsto_sq_mul_radiationPotential hk Φ₀)).sub (hc.const_mul (3 * Φ₀))
  rw [zero_mul, mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0] with η hη
  generalize k * η / √3 = x at hη ⊢
  have := hη.ne'
  field_simp
  ring

/-- **The density contrast in radiation**: `δρ/ρ = -(2/3) (k²η² Φ + 3η Φ' + 3Φ)`. -/
theorem radiation_densityContrast (hκ : κ ≠ 0) {hC : 0 < C}
    (h : IsFluidWaveSolution (linearScaleFactor C hC) κ (fun η => 3 / (κ * C ^ 2 * η ^ 4))
      (fun η => 3 / (κ * C ^ 2 * η ^ 4) / 3) (fun _ => 1 / 3) k A E W) (hη : 0 < η) :
    E η / (3 / (κ * C ^ 2 * η ^ 4))
      = -(2 / 3 * (k ^ 2 * η ^ 2 * A η + 3 * η * deriv A η + 3 * A η)) := by
  have h1 := h.energy η hη
  rw [hubbleRate_linear] at h1
  change _ = κ / 2 * ((C * η) ^ 2 * E η) at h1
  have h0 := hη.ne'
  have hC0 := hC.ne'
  have hE : E η = 2 * (-(k ^ 2 * A η) - 3 * (1 / η) * (deriv A η + 1 / η * A η))
      / (κ * C ^ 2 * η ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hκ (pow_ne_zero 2 hC0)) (pow_ne_zero 2 h0))]
    linear_combination (-2 : ℝ) * h1
  rw [hE]
  field_simp
  ring

/-- **The density contrast oscillates**: long after the wave has entered the horizon
`δρ/ρ - 6 Φ₀ cos x → 0`. -/
theorem tendsto_radiation_densityContrast (hκ : κ ≠ 0) {hC : 0 < C}
    (h : IsFluidWaveSolution (linearScaleFactor C hC) κ (fun η => 3 / (κ * C ^ 2 * η ^ 4))
      (fun η => 3 / (κ * C ^ 2 * η ^ 4) / 3) (fun _ => 1 / 3) k A E W) (hk : k ≠ 0)
    (hA : EqOn A (radiationPotential k Φ₀) (Ioi 0)) :
    Tendsto (fun η => E η / (3 / (κ * C ^ 2 * η ^ 4)) - 6 * Φ₀ * Real.cos (k * η / √3))
      atTop (𝓝 0) := by
  have hkabs : 0 < |k| := abs_pos.2 hk
  have hR : radiationPotential k Φ₀ = radiationPotential |k| Φ₀ := by
    rcases abs_choice k with e | e <;> rw [e]
    rw [radiationPotential_neg]
  have hcos : ∀ η, Real.cos (k * η / √3) = Real.cos (|k| * η / √3) := fun η => by
    rcases abs_choice k with e | e <;> rw [e]
    rw [neg_mul, neg_div, Real.cos_neg]
  set q := |k| / √3 with hqdef
  have hq : 0 < q := div_pos hkabs (Real.sqrt_pos.2 three_pos)
  have hx : ∀ η, |k| * η / √3 = q * η := fun η => (div_mul_eq_mul_div _ _ _).symm
  have hk2 : k ^ 2 = 3 * q ^ 2 := by
    rw [hqdef, div_pow, Real.sq_sqrt zero_le_three, sq_abs]
    ring
  have hxt : Tendsto (fun η => q * η) atTop atTop := tendsto_id.const_mul_atTop hq
  have hinv := tendsto_inv_atTop_zero.comp hxt
  have bound : ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ 1) →
      Tendsto (fun η => f (q * η) * (q * η)⁻¹) atTop (𝓝 0) := by
    intro f hf
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [hxt.eventually_gt_atTop 0] with η hη
    rw [Function.comp_apply, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hη.le)]
    exact mul_le_of_le_one_left (inv_nonneg.2 hη.le) (hf _)
  have hs := bound Real.sin Real.abs_sin_le_one
  have hc := bound Real.cos Real.abs_cos_le_one
  -- `δ - 6 Φ₀ cos x` in terms of quantities that tend to zero
  have key : Tendsto (fun η => -(2 * ((q * η) ^ 2 * radiationPotential |k| Φ₀ η
        + 3 * Φ₀ * Real.cos (q * η)))
      - 2 * radiationPotential |k| Φ₀ η
      - 6 * Φ₀ * (Real.sin (q * η) * (q * η)⁻¹ - 3 * (Real.sin (q * η) * (q * η)⁻¹) * (q * η)⁻¹
          ^ 2 + 3 * (Real.cos (q * η) * (q * η)⁻¹) * (q * η)⁻¹)) atTop
      (𝓝 (-(2 * 0) - 2 * 0 - 6 * Φ₀ * (0 - 3 * 0 * 0 ^ 2 + 3 * 0 * 0))) := by
    have h1 := tendsto_sq_mul_radiationPotential hkabs.ne' Φ₀
    simp only [hx] at h1
    exact (((h1.const_mul 2).neg).sub
      ((tendsto_radiationPotential_atTop hkabs.ne' Φ₀).const_mul 2)).sub
      (((hs.sub ((hs.const_mul 3).mul (hinv.pow 2))).add ((hc.const_mul 3).mul hinv)).const_mul _)
  have e0 : (-(2 * 0) - 2 * 0 - 6 * Φ₀ * (0 - 3 * 0 * 0 ^ 2 + 3 * 0 * 0) : ℝ) = 0 := by ring
  rw [e0] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  have h0 := hη.ne'
  have hq0 := hq.ne'
  have hd : HasDerivAt (radiationPotential |k| Φ₀)
      (3 * Φ₀ * (q * (Real.sin (q * η) / (q * η) ^ 2 - 3 * Real.sin (q * η) / (q * η) ^ 4
        + 3 * Real.cos (q * η) / (q * η) ^ 3))) η := by
    rw [radiationPotential_eq]
    exact (solutions_radiation hq0 h0).1.const_mul _
  have dA : deriv A η = _ :=
    (hd.congr_of_eventuallyEq ((hR ▸ hA).eventuallyEq_of_mem (Ioi_mem_nhds hη))).deriv
  rw [radiation_densityContrast hκ h hη, dA, hA hη, hR, hk2, hcos, hx]
  field_simp
  ring

end PhysicsMath.Relativity.Cosmology
