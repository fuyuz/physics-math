module

public import PhysicsMath.Mathematics.CosineDeficit
public import PhysicsMath.Optics.Metamaterials.FineLayers

/-!
# Hyperbolic dispersion

For fine layers with the magnetic field along them, `K²/ε_∥ + β²/ε_⊥ = ω²`, with `K` the wave
number across and `β` along the layers. If `ε_∥ > 0 > ε_⊥` the surfaces of constant frequency
are hyperboloids: there is a real `K` for **every** `β`, so waves with arbitrarily fine structure
run through the stack, while in an ordinary medium they die out for `β² > εω²`. For
`ε_∥ < 0 < ε_⊥` there is a real `K` exactly for `β² ≥ ε_⊥ω²`. Equal layers of a metal and an
insulator realize both cases.

## Physical assumptions
Those of `FineLayers.lean`: Maxwell's equations at one frequency in layers with real
permittivities of any sign, without losses.

Not covered: losses, which limit the values of `β`, and the sizes of the molecules and of the
layers, which limit them too: for a given thickness the description holds only for `βd ≪ 1`. The
statements here fix `β` and then let the period go to zero.

## Main results
- `exists_wavenumber_hyperbolic`, `not_exists_wavenumber_ordinary`,
  `exists_wavenumber_metallic_iff`
- `eventually_bloch_of_pos`, `eventually_not_bloch_of_neg`: what the fine stack does
- `metal_insulator_of_pos`, `metal_insulator_of_neg`

## References
- S. M. Rytov, *Electromagnetic properties of a finely stratified medium*, Sov. Phys. JETP **2**,
  466 (1956)
- A. Poddubny, I. Iorsh, P. Belov, Y. Kivshar, *Hyperbolic metamaterials*, Nat. Photonics **7**,
  948 (2013)
-/

@[expose] public section

open Complex Matrix Filter PhysicsMath.Mathematics PhysicsMath.Optics.Layers
open scoped Topology

namespace PhysicsMath.Optics.Metamaterials

variable {ω β ε ε₁ ε₂ f₁ f₂ εpar εperp L : ℝ}

/-- There is a real `K` with `K²/ε_∥ + β²/ε_⊥ = ω²` exactly if `ε_∥(ω² - β²/ε_⊥) ≥ 0`. -/
theorem exists_wavenumber_iff (h : εpar ≠ 0) :
    (∃ K : ℝ, K ^ 2 / εpar + β ^ 2 / εperp = ω ^ 2)
      ↔ 0 ≤ εpar * (ω ^ 2 - β ^ 2 / εperp) := by
  constructor
  · rintro ⟨K, hK⟩
    have e : εpar * (ω ^ 2 - β ^ 2 / εperp) = K ^ 2 := by
      rw [← hK, add_sub_cancel_right, mul_div_cancel₀ _ h]
    exact e ▸ sq_nonneg K
  · intro h0
    refine ⟨√(εpar * (ω ^ 2 - β ^ 2 / εperp)), ?_⟩
    rw [Real.sq_sqrt h0, mul_div_cancel_left₀ _ h, sub_add_cancel]

/-- **Every wave number along the layers propagates** for `ε_∥ > 0 > ε_⊥`. -/
theorem exists_wavenumber_hyperbolic (hpar : 0 < εpar) (hperp : εperp < 0) (ω β : ℝ) :
    ∃ K : ℝ, K ^ 2 / εpar + β ^ 2 / εperp = ω ^ 2 := by
  refine (exists_wavenumber_iff hpar.ne').2 (mul_nonneg hpar.le (sub_nonneg.2 ?_))
  exact (div_nonpos_of_nonneg_of_nonpos (sq_nonneg β) hperp.le).trans (sq_nonneg ω)

/-- In an ordinary medium there is no real `K` for `β² > εω²`. -/
theorem not_exists_wavenumber_ordinary (h : ε * ω ^ 2 < β ^ 2) :
    ¬∃ K : ℝ, K ^ 2 + β ^ 2 = ε * ω ^ 2 := by
  rintro ⟨K, hK⟩
  linarith [sq_nonneg K]

/-- **For `ε_∥ < 0 < ε_⊥`** there is a real `K` exactly for `β² ≥ ε_⊥ω²`. -/
theorem exists_wavenumber_metallic_iff (hpar : εpar < 0) (hperp : 0 < εperp) :
    (∃ K : ℝ, K ^ 2 / εpar + β ^ 2 / εperp = ω ^ 2) ↔ εperp * ω ^ 2 ≤ β ^ 2 := by
  have h : ∀ x : ℝ, 0 ≤ εpar * x ↔ x ≤ 0 := fun x => by
    rw [← neg_mul_neg, mul_nonneg_iff_of_pos_left (neg_pos.2 hpar), neg_nonneg]
  rw [exists_wavenumber_iff hpar.ne, h, sub_nonpos, le_div_iff₀' hperp]

/-! ### The fine stack -/

/-- The limit `L = ε_∥(ω² - β²/ε_⊥)` of the square of the wave number across the layers, for the
magnetic field along them. -/
noncomputable def layerLimit (ω β f₁ f₂ ε₁ ε₂ : ℝ) : ℝ :=
  parallelPermittivity f₁ f₂ ε₁ ε₂ * (ω ^ 2 - β ^ 2 * inversePerpPermittivity f₁ f₂ ε₁ ε₂)

private theorem tendsto_deficit (ω β : ℝ) (h1 : ε₁ ≠ 0) (h2 : ε₂ ≠ 0) (hf : f₁ + f₂ = 1) :
    Tendsto (fun d => 2 * (1 - layerHalfTrace .p ω β ε₁ ε₂ (f₁ * d) (f₂ * d)) / d ^ 2) (𝓝[>] 0)
      (𝓝 (layerLimit ω β f₁ f₂ ε₁ ε₂)) :=
  (tendsto_layerHalfTrace_p ω β h1 h2 hf).mono_left
    (nhdsWithin_mono _ fun _ h => ne_of_gt h)

/-- **Waves run through the fine stack** if `L > 0`: for every small period `d` there is a wave of
Bloch with a real wave number `K_d`, and `K_d → √L`. -/
theorem eventually_bloch_of_pos (hω : ω ≠ 0) (h1 : ε₁ ≠ 0) (h2 : ε₂ ≠ 0) (hf : f₁ + f₂ = 1)
    (hL : 0 < layerLimit ω β f₁ f₂ ε₁ ε₂) :
    ∃ K : ℝ → ℝ, Tendsto K (𝓝[>] 0) (𝓝 √(layerLimit ω β f₁ f₂ ε₁ ε₂)) ∧
      ∀ᶠ d in 𝓝[>] 0, ∃ s : Fin 2 → ℂ, s ≠ 0 ∧
        (layerTransfer .p ω β ε₂ (f₂ * d) * layerTransfer .p ω β ε₁ (f₁ * d)) *ᵥ s
          = exp (I * (K d * d : ℝ)) • s := by
  have h := tendsto_deficit ω β h1 h2 hf
  refine ⟨_, tendsto_arccos_div_of_tendsto_deficit h hL, ?_⟩
  filter_upwards [eventually_abs_lt_one_of_tendsto_deficit h hL, self_mem_nhdsWithin] with d hd
    (hd0 : 0 < d)
  refine (exists_bloch_iff (σ := .p) hω h1 h2 _ d).2 ?_
  rw [div_mul_cancel₀ _ hd0.ne', Real.cos_arccos (abs_lt.1 hd).1.le (abs_lt.1 hd).2.le]

/-- **No wave runs through the fine stack** if `L < 0`: for every small period there is no wave of
Bloch with a real wave number. -/
theorem eventually_not_bloch_of_neg (hω : ω ≠ 0) (h1 : ε₁ ≠ 0) (h2 : ε₂ ≠ 0) (hf : f₁ + f₂ = 1)
    (hL : layerLimit ω β f₁ f₂ ε₁ ε₂ < 0) :
    ∀ᶠ d in 𝓝[>] 0, ∀ K : ℝ, ¬∃ s : Fin 2 → ℂ, s ≠ 0 ∧
      (layerTransfer .p ω β ε₂ (f₂ * d) * layerTransfer .p ω β ε₁ (f₁ * d)) *ᵥ s
        = exp (I * (K * d : ℝ)) • s := by
  filter_upwards [eventually_one_lt_of_tendsto_deficit (tendsto_deficit ω β h1 h2 hf) hL]
    with d hd K h
  have hc := (exists_bloch_iff (σ := .p) hω h1 h2 K d).1 h
  exact absurd (Real.cos_le_one (K * d)) (not_le.2 (hc ▸ hd))

private theorem layerLimit_half (h1 : ε₁ ≠ 0) (h2 : ε₂ ≠ 0) :
    layerLimit ω β (1 / 2) (1 / 2) ε₁ ε₂
      = (ε₁ + ε₂) / 2 * ω ^ 2 - (ε₁ + ε₂) ^ 2 / (4 * (ε₁ * ε₂)) * β ^ 2 := by
  rw [layerLimit, parallelPermittivity, inversePerpPermittivity]
  field_simp
  ring

/-- **A metal and an insulator in equal layers with `ε₁ + ε₂ > 0`** (`ε_∥ > 0 > ε_⊥`): `L > 0`
for every `β`. -/
theorem metal_insulator_of_pos (hω : ω ≠ 0) (h1 : ε₁ < 0) (h2 : 0 < ε₂) (h : 0 < ε₁ + ε₂)
    (β : ℝ) : 0 < layerLimit ω β (1 / 2) (1 / 2) ε₁ ε₂ := by
  rw [layerLimit_half h1.ne h2.ne', sub_pos]
  have hneg : (ε₁ + ε₂) ^ 2 / (4 * (ε₁ * ε₂)) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_neg_of_neg_of_pos h1 h2).le)
  exact (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg β)).trans_lt
    (mul_pos (half_pos h) (pow_two_pos_of_ne_zero hω))

/-- **With `ε₁ + ε₂ < 0`** (`ε_∥ < 0 < ε_⊥`): `L > 0` exactly for `β² > ε_⊥ω²`, with
`ε_⊥ = 2ε₁ε₂/(ε₁ + ε₂)`. -/
theorem metal_insulator_of_neg (h1 : ε₁ < 0) (h2 : 0 < ε₂) (h : ε₁ + ε₂ < 0) (ω β : ℝ) :
    (0 < layerLimit ω β (1 / 2) (1 / 2) ε₁ ε₂
        ↔ 2 * (ε₁ * ε₂) / (ε₁ + ε₂) * ω ^ 2 < β ^ 2) ∧
      (layerLimit ω β (1 / 2) (1 / 2) ε₁ ε₂ < 0
        ↔ β ^ 2 < 2 * (ε₁ * ε₂) / (ε₁ + ε₂) * ω ^ 2) := by
  have hp : ε₁ * ε₂ < 0 := mul_neg_of_neg_of_pos h1 h2
  -- `L` is a positive multiple of `β² - ε_⊥ω²`
  have hc : 0 < (ε₁ + ε₂) ^ 2 / (-(4 * (ε₁ * ε₂))) :=
    div_pos (pow_two_pos_of_ne_zero h.ne) (by linarith)
  have e : layerLimit ω β (1 / 2) (1 / 2) ε₁ ε₂ = (ε₁ + ε₂) ^ 2 / (-(4 * (ε₁ * ε₂)))
      * (β ^ 2 - 2 * (ε₁ * ε₂) / (ε₁ + ε₂) * ω ^ 2) := by
    have := h1.ne
    have := h2.ne'
    have := h.ne
    rw [layerLimit_half h1.ne h2.ne']
    field_simp
    ring
  rw [e]
  refine ⟨by rw [mul_pos_iff_of_pos_left hc, sub_pos], ?_⟩
  rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hc, neg_pos, sub_neg]

end PhysicsMath.Optics.Metamaterials
