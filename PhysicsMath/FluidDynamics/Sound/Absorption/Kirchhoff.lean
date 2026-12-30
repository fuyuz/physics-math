module

public import PhysicsMath.FluidDynamics.Sound.Absorption.Viscous
public import PhysicsMath.Mathematics.RootBranch

/-!
# Long waves in a viscous gas that conducts heat

The cubic equation of `Viscous.lean` has, for small wave numbers `k`, two roots that describe sound,
`s = ±ick - ½(b + (γ-1)χ)k² + o(k²)` (Kirchhoff), and one that describes the diffusion of heat,
`s = -χk² + o(k²)`. Viscosity and conduction add up in the damping of sound.

## Physical assumptions
As in `Viscous.lean`.

## Main results
- `exists_sound_root`, `exists_heat_root`

## References
- G. Kirchhoff, *Ueber den Einfluss der Wärmeleitung in einem Gase auf die Schallbewegung*,
  Ann. Phys. **210**, 177 (1868), doi 10.1002/andp.18682100602
-/

@[expose] public section

open Filter PhysicsMath.Mathematics
open Complex (I)
open scoped Topology

namespace PhysicsMath.FluidDynamics.Sound

variable {T₀ m γ b χ c : ℝ}

/-- With `s = kσ` the equation of dispersion is `k³` times a polynomial in `σ`. For a simple root
`σ₀` of it at `k = 0` there is a root `s = kσ(k)` with the slope `σ'(0)`. -/
private theorem exists_scaled_root (hc : c ^ 2 = γ * (T₀ / m)) (σ₀ a d : ℂ)
    (h0 : σ₀ ^ 3 + c ^ 2 * σ₀ = 0)
    (ha : a = σ₀ ^ 2 * (b + γ * χ) + (T₀ / m : ℝ) * (γ * χ))
    (hd : d = 3 * σ₀ ^ 2 + c ^ 2) (hd0 : d ≠ 0) :
    ∃ σ : ℂ → ℂ, σ 0 = σ₀ ∧ HasDerivAt σ (-a / d) 0 ∧
      ∀ᶠ k in 𝓝 0, (k * σ k + b * k ^ 2) * (k * σ k + (γ * χ : ℝ) * k ^ 2) * (k * σ k)
        + k ^ 2 * (T₀ / m : ℝ) * (γ * (k * σ k) + (γ * χ : ℝ) * k ^ 2) = 0 := by
  set F : ℂ × ℂ → ℂ := fun q => (q.2 + b * q.1) * (q.2 + (γ * χ : ℝ) * q.1) * q.2
    + (T₀ / m : ℝ) * (γ * q.2 + (γ * χ : ℝ) * q.1) with hF
  have hcC : (c : ℂ) ^ 2 = γ * (T₀ / m : ℝ) := by exact_mod_cast hc
  have hD : HasStrictFDerivAt F
      (a • ContinuousLinearMap.fst ℂ ℂ ℂ + d • ContinuousLinearMap.snd ℂ ℂ ℂ) (0, σ₀) := by
    have h1 : HasStrictFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ)
        (0, σ₀) := hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ)
        (0, σ₀) := hasStrictFDerivAt_snd
    have h := (((h2.add (h1.const_mul (b : ℂ))).mul
      (h2.add (h1.const_mul ((γ * χ : ℝ) : ℂ)))).mul h2).add
      (((h2.const_mul (γ : ℂ)).add (h1.const_mul ((γ * χ : ℝ) : ℂ))).const_mul
        ((T₀ / m : ℝ) : ℂ))
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [Pi.mul_apply, Pi.add_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_zero, add_zero, ha, hd, hcC]
    push_cast
    ring
  have hF0 : F (0, σ₀) = 0 := by
    simp only [hF, mul_zero, add_zero]
    linear_combination h0 - σ₀ * hcC
  obtain ⟨σ, hσ0, hσd, hσ⟩ := exists_root_branch hD hF0 hd0
  refine ⟨σ, hσ0, hσd, hσ.mono fun k hk => ?_⟩
  simp only [hF] at hk
  linear_combination k ^ 3 * hk

/-- **The two roots of sound** (`σ = ±1`): `s(k)` solves the equation of dispersion,
`s/k → ±ic` and `(s ∓ ick)/k² → -½(b + (γ-1)χ)`. -/
theorem exists_sound_root (hc : c ^ 2 = γ * (T₀ / m)) (hc0 : c ≠ 0) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ s : ℂ → ℂ,
      (∀ᶠ k in 𝓝 0, (s k + b * k ^ 2) * (s k + (γ * χ : ℝ) * k ^ 2) * s k
        + k ^ 2 * (T₀ / m : ℝ) * (γ * s k + (γ * χ : ℝ) * k ^ 2) = 0) ∧
      Tendsto (fun k => s k / k) (𝓝[≠] 0) (𝓝 (σ * (I * c))) ∧
      Tendsto (fun k => (s k - σ * (I * c) * k) / k ^ 2) (𝓝[≠] 0)
        (𝓝 (-((b + (γ - 1) * χ : ℝ) / 2))) := by
  set σ₀ : ℂ := σ * (I * c) with hσ₀
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hsq : σ₀ ^ 2 = -(c : ℂ) ^ 2 := by
    rw [hσ₀, mul_pow, mul_pow, hσC, Complex.I_sq]
    ring
  have hc0' : (c : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hc0)
  obtain ⟨g, hg0, hgd, hg⟩ := exists_scaled_root (b := b) (χ := χ) hc σ₀ _ _
    (by linear_combination σ₀ * hsq) rfl rfl
    (by
      rw [hsq]
      intro h
      exact hc0' (by linear_combination (-(1 : ℂ) / 2) * h))
  refine ⟨fun k => k * g k, hg, ?_, ?_⟩
  · have h := hgd.continuousAt.tendsto
    rw [hg0] at h
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : k ≠ 0)
    rw [mul_div_cancel_left₀ _ hk]
  · have h := hgd.tendsto_slope_zero
    have hcC : (c : ℂ) ^ 2 = γ * (T₀ / m : ℝ) := by exact_mod_cast hc
    have e : -(σ₀ ^ 2 * (b + γ * χ) + (T₀ / m : ℝ) * (γ * χ)) / (3 * σ₀ ^ 2 + c ^ 2)
        = -((b + (γ - 1) * χ : ℝ) / 2) := by
      have h2 : (3 * -(c : ℂ) ^ 2 + c ^ 2) ≠ 0 := fun h =>
        hc0' (by linear_combination (-(1 : ℂ) / 2) * h)
      rw [hsq, div_eq_iff h2]
      push_cast at hcC ⊢
      linear_combination (χ : ℂ) * hcC
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : k ≠ 0)
    rw [zero_add, hg0, smul_eq_mul]
    field_simp

/-- **The root of the diffusion of heat**: `s/k² → -χ`. -/
theorem exists_heat_root (hc : c ^ 2 = γ * (T₀ / m)) (hc0 : c ≠ 0) :
    ∃ s : ℂ → ℂ,
      (∀ᶠ k in 𝓝 0, (s k + b * k ^ 2) * (s k + (γ * χ : ℝ) * k ^ 2) * s k
        + k ^ 2 * (T₀ / m : ℝ) * (γ * s k + (γ * χ : ℝ) * k ^ 2) = 0) ∧
      Tendsto (fun k => s k / k ^ 2) (𝓝[≠] 0) (𝓝 (-χ)) := by
  have hc0' : (c : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hc0)
  obtain ⟨g, hg0, hgd, hg⟩ := exists_scaled_root (b := b) (χ := χ) hc 0 _ _ (by ring) rfl rfl
    (by simpa using hc0')
  refine ⟨fun k => k * g k, hg, ?_⟩
  have h := hgd.tendsto_slope_zero
  have hcC : (c : ℂ) ^ 2 = γ * (T₀ / m : ℝ) := by exact_mod_cast hc
  have e : -((0 : ℂ) ^ 2 * (b + γ * χ) + (T₀ / m : ℝ) * (γ * χ)) / (3 * 0 ^ 2 + c ^ 2)
      = -χ := by
    rw [div_eq_iff (by simpa using hc0')]
    linear_combination (χ : ℂ) * hcC
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : k ≠ 0)
  rw [zero_add, hg0, smul_eq_mul]
  field_simp
  ring

end PhysicsMath.FluidDynamics.Sound
