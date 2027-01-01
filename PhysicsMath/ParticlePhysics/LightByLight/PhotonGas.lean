module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import PhysicsMath.ParticlePhysics.LightByLight.ProbeIndex
public import PhysicsMath.ParticlePhysics.StrongFields.VacuumBirefringence
public import PhysicsMath.StatisticalMechanics.IdealGases.BlackBody

/-!
# The speed of light in a bath of photons

A weak probe wave runs along the unit vector `n` through weak constant fields `(E₀, B₀)` in the
theory with the Lagrangian `S + c₁S² + c₂P²`. With `Q = E₀ + n × B₀` and a polarization `e ⊥ n`
the index of refraction is, to first order in `c₁`, `c₂`,

`ν = 1 + c₁ (e·Q)² + c₂ ((n × e)·Q)²`

for the polarizations for which the perturbation is diagonal, `(c₁ - c₂)(e·Q)((n×e)·Q) = 0`.
The mean over both polarizations and over an isotropic background of energy density `ρ` is
`1 + (2/3)(c₁ + c₂) ρ`. With the loop of the electron and the radiation of a black body

**`ν - 1 = (44π²α²/2025) T⁴/m⁴`**:

light is slower in hot empty space. This is an index at low frequency, far below `m`; it does not
contradict causality, which concerns the limit of high frequencies.

## Physical assumptions
The linearized equations of `ProbeEquations.lean`, with a background that is treated as constant,
and the index of `ProbeIndex.lean`. For the bath: the
background is a random pair of fields, isotropic, whose second moments are those of radiation of
energy density `ρ`, and it is averaged over after the linearization; `ρ` is taken from Planck's law
(`StatisticalMechanics/IdealGases/BlackBody.lean`). Heaviside–Lorentz units with `ħ = c = 1`.

## Main definitions
- `IsIsotropicBath`

## Main results
- `hasDerivAt_indexElectricAlong_eq_indexShift`, `hasDerivAt_indexMagneticAlong_eq_indexShift`:
  agreement with the two indices in a magnetic field
- `integral_mean_indexShift`: **`(2/3)(c₁ + c₂) ρ`**
- `mean_indexShift_blackBody`: **`(44π²α²/2025) T⁴/m⁴`**

## Not covered
The fluctuations of the background in
time and space; frequencies comparable to `m` or temperatures comparable to `m`; the derivation of
the Lagrangian from quantum electrodynamics.

## References
- J. I. Latorre, P. Pascual, R. Tarrach, *Speed of light in non-trivial vacua*, Nucl. Phys. B
  **437**, 60 (1995)
- S. L. Adler, *Photon splitting and photon dispersion in a strong magnetic field*, Ann. Phys.
  **67**, 599 (1971)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.LightByLight

open Real Matrix MeasureTheory PhysicsMath.Mathematics PhysicsMath.Electromagnetism.NonlinearVacuum
  PhysicsMath.Electromagnetism.Electrostatics PhysicsMath.ParticlePhysics.StrongFields
  PhysicsMath.StatisticalMechanics.IdealGases

variable {c₁ c₂ : ℝ} {n e₀ : Space}

/-! ### Comparison with the two indices in a magnetic field -/

/-- With the electric field of the wave along the magnetic field `B z`, the first-order index
agrees with `indexElectricAlong`: `7κB²`. -/
theorem hasDerivAt_indexElectricAlong_eq_indexShift {z : Space} (h : IsTransverseFrame n z)
    (B : ℝ) :
    HasDerivAt (fun κ => indexElectricAlong κ B) (indexShift 4 7 n 0 (B • z) z) 0 := by
  have h1 : z ⬝ᵥ effectiveField n 0 (B • z) = 0 := by
    rw [effectiveField, zero_add, map_smul, dotProduct_smul, dot_cross_self, smul_zero]
  have h2 : (n ⨯₃ z) ⬝ᵥ effectiveField n 0 (B • z) = B := by
    rw [effectiveField, zero_add, map_smul, dotProduct_smul, cross_dot_cross, h.unit_dir,
      h.unit_field, h.orth, one_mul, zero_mul, sub_zero, smul_eq_mul, mul_one]
  rw [indexShift, h1, h2, zero_pow two_ne_zero, mul_zero, zero_add]
  exact hasDerivAt_indexElectricAlong B

/-- With the magnetic field of the wave along the magnetic field `B z`, that is `e = n × z`, the
first-order index agrees with `indexMagneticAlong`: `4κB²`. -/
theorem hasDerivAt_indexMagneticAlong_eq_indexShift {z : Space} (h : IsTransverseFrame n z)
    (B : ℝ) :
    HasDerivAt (fun κ => indexMagneticAlong κ B)
      (indexShift 4 7 n 0 (B • z) (n ⨯₃ z)) 0 := by
  have hc : n ⨯₃ (n ⨯₃ z) = -z := by
    rw [cross_cross_eq_smul_sub_smul', h.orth, h.unit_dir, zero_smul, one_smul, zero_sub]
  have h1 : (n ⨯₃ z) ⬝ᵥ effectiveField n 0 (B • z) = B := by
    rw [effectiveField, zero_add, map_smul, dotProduct_smul, cross_dot_cross, h.unit_dir,
      h.unit_field, h.orth, one_mul, zero_mul, sub_zero, smul_eq_mul, mul_one]
  have h2 : (-z) ⬝ᵥ effectiveField n 0 (B • z) = 0 := by
    rw [effectiveField, zero_add, map_smul, neg_dotProduct, dotProduct_smul, dot_cross_self,
      smul_zero, neg_zero]
  rw [indexShift, hc, h1, h2, zero_pow two_ne_zero, mul_zero, add_zero]
  exact hasDerivAt_indexMagneticAlong B

/-! ### The bath of photons -/

/-- **An isotropic background** of energy density `ρ`: random fields `E`, `B` with
`⟨EᵢEⱼ⟩ = ⟨BᵢBⱼ⟩ = (ρ/3) δᵢⱼ` and `⟨EᵢBⱼ⟩ = 0`, as for radiation. -/
structure IsIsotropicBath {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E B : Ω → Space)
    (ρ : ℝ) : Prop where
  /-- The products of components are integrable. -/
  integrable_EE : ∀ i j, Integrable (fun x => E x i * E x j) μ
  /-- The products of components are integrable. -/
  integrable_BB : ∀ i j, Integrable (fun x => B x i * B x j) μ
  /-- The products of components are integrable. -/
  integrable_EB : ∀ i j, Integrable (fun x => E x i * B x j) μ
  /-- `⟨EᵢEⱼ⟩ = (ρ/3) δᵢⱼ`. -/
  mean_EE : ∀ i j, ∫ x, E x i * E x j ∂μ = if i = j then ρ / 3 else 0
  /-- `⟨BᵢBⱼ⟩ = (ρ/3) δᵢⱼ`. -/
  mean_BB : ∀ i j, ∫ x, B x i * B x j ∂μ = if i = j then ρ / 3 else 0
  /-- `⟨EᵢBⱼ⟩ = 0`: no flux of energy, and no `⟨E·B⟩`. -/
  mean_EB : ∀ i j, ∫ x, E x i * B x j ∂μ = 0

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E B : Ω → Space} {ρ : ℝ}

private theorem integral_sq_sub (h : IsIsotropicBath μ E B ρ) {v w : Space} (hv : v ⬝ᵥ v = 1)
    (hw : w ⬝ᵥ w = 1) :
    Integrable (fun x => (E x ⬝ᵥ v - B x ⬝ᵥ w) ^ 2) μ ∧
      ∫ x, (E x ⬝ᵥ v - B x ⬝ᵥ w) ^ 2 ∂μ = 2 * ρ / 3 := by
  have e : (fun x => (E x ⬝ᵥ v - B x ⬝ᵥ w) ^ 2)
      = fun x => ∑ i, ∑ j, (v i * v j * (E x i * E x j) + w i * w j * (B x i * B x j)
          - 2 * v i * w j * (E x i * B x j)) := by
    funext x
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have hi : ∀ i j, Integrable (fun x => v i * v j * (E x i * E x j)
      + w i * w j * (B x i * B x j) - 2 * v i * w j * (E x i * B x j)) μ := fun i j =>
    (((h.integrable_EE i j).const_mul _).add ((h.integrable_BB i j).const_mul _)).sub
      ((h.integrable_EB i j).const_mul _)
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  have hij : ∀ i j, ∫ x, (v i * v j * (E x i * E x j) + w i * w j * (B x i * B x j)
      - 2 * v i * w j * (E x i * B x j)) ∂μ
        = (v i * v j + w i * w j) * (if i = j then ρ / 3 else 0) := by
    intro i j
    have i1 : Integrable (fun x => v i * v j * (E x i * E x j)) μ :=
      (h.integrable_EE i j).const_mul _
    have i2 : Integrable (fun x => w i * w j * (B x i * B x j)) μ :=
      (h.integrable_BB i j).const_mul _
    have i3 : Integrable (fun x => 2 * v i * w j * (E x i * B x j)) μ :=
      (h.integrable_EB i j).const_mul _
    have i12 : Integrable (fun x => v i * v j * (E x i * E x j)
        + w i * w j * (B x i * B x j)) μ := i1.add i2
    rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, h.mean_EE, h.mean_BB, h.mean_EB]
    ring
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [integral_finsetSum _ fun j _ => hi _ j, hij]
  simp only [dotProduct, Fin.sum_univ_three] at hv hw
  simp only [Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add]
  linear_combination (ρ / 3) * hv + (ρ / 3) * hw

/-- **The mean index in an isotropic bath**: the mean over both polarizations `e`, `n × e` and
over the background of the change of the index is `(2/3)(c₁ + c₂) ρ`. -/
theorem integral_mean_indexShift (h : IsIsotropicBath μ E B ρ) (hn : n ⬝ᵥ n = 1)
    (he : e₀ ⬝ᵥ e₀ = 1) (hne : n ⬝ᵥ e₀ = 0) :
    ∫ x, (indexShift c₁ c₂ n (E x) (B x) e₀ + indexShift c₁ c₂ n (E x) (B x) (n ⨯₃ e₀)) / 2 ∂μ
      = 2 / 3 * (c₁ + c₂) * ρ := by
  set f := n ⨯₃ e₀ with hf
  have hff : f ⬝ᵥ f = 1 := by
    rw [hf, cross_dot_cross, hn, he, hne, one_mul, zero_mul, sub_zero]
  have hnf : n ⨯₃ f = -e₀ := by
    rw [hf, cross_cross_eq_smul_sub_smul', hne, hn, zero_smul, one_smul, zero_sub]
  have hnf0 : n ⬝ᵥ f = 0 := dot_self_cross n e₀
  have e : (fun x => (indexShift c₁ c₂ n (E x) (B x) e₀
        + indexShift c₁ c₂ n (E x) (B x) f) / 2)
      = fun x => (c₁ + c₂) / 2 * ((E x ⬝ᵥ e₀ - B x ⬝ᵥ f) ^ 2
          + (E x ⬝ᵥ f - B x ⬝ᵥ (-e₀)) ^ 2) := by
    funext x
    have h1 : f ⬝ᵥ effectiveField n (E x) (B x) = E x ⬝ᵥ f - B x ⬝ᵥ (-e₀) := by
      rw [dot_effectiveField, hnf]
    have h2 : e₀ ⬝ᵥ effectiveField n (E x) (B x) = E x ⬝ᵥ e₀ - B x ⬝ᵥ f := by
      rw [dot_effectiveField, hf]
    rw [indexShift, indexShift, ← hf, hnf, neg_dotProduct, neg_sq, h1, h2]
    ring
  have hee : (-e₀) ⬝ᵥ (-e₀) = 1 := by rwa [neg_dotProduct_neg]
  obtain ⟨i1, v1⟩ := integral_sq_sub h he hff
  obtain ⟨i2, v2⟩ := integral_sq_sub h hff hee
  rw [e, integral_const_mul, integral_add i1 i2, v1, v2]
  ring

/-- **Isotropic backgrounds exist** for every `ρ ≥ 0`: both fields point along one of the six
directions of the axes, independently and with equal probability. -/
theorem exists_isIsotropicBath (hρ : 0 ≤ ρ) :
    ∃ (μ : Measure ((Fin 3 × Bool) × (Fin 3 × Bool)))
      (E B : (Fin 3 × Bool) × (Fin 3 × Bool) → Space),
      IsProbabilityMeasure μ ∧ IsIsotropicBath μ E B ρ := by
  set v : Fin 3 × Bool → Space := fun a => Pi.single a.1 (bif a.2 then √ρ else -√ρ) with hv
  set μ : Measure ((Fin 3 × Bool) × (Fin 3 × Bool)) := (36 : ENNReal)⁻¹ • Measure.count with hμ
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, _root_.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      smul_eq_mul, show Fintype.card ((Fin 3 × Bool) × (Fin 3 × Bool)) = 36 from rfl]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hint : ∀ g : (Fin 3 × Bool) × (Fin 3 × Bool) → ℝ, ∫ x, g x ∂μ = (36 : ℝ)⁻¹ * ∑ x, g x := by
    intro g
    rw [hμ, integral_smul_measure, integral_fintype .of_finite]
    simp [Measure.real]
  have hs : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ
  refine ⟨μ, fun x => v x.1, fun x => v x.2, hprob, ⟨fun _ _ => .of_finite, fun _ _ => .of_finite,
    fun _ _ => .of_finite, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩⟩
  all_goals
    rw [hint]
    fin_cases i <;> fin_cases j <;>
      simp [hv, Fintype.sum_prod_type, Fin.sum_univ_three, Pi.single_apply, hs] <;> ring

/-- **Light in a bath of black-body radiation** of the temperature `T`: with the constants of the
loop of the electron the mean change of the index is `(44π²α²/2025) T⁴/m⁴`. -/
theorem mean_indexShift_blackBody {α m T : ℝ} (hT : 0 < T)
    (h : IsIsotropicBath μ E B (radiationEnergyDensity 1 1 T⁻¹)) (hn : n ⬝ᵥ n = 1)
    (he : e₀ ⬝ᵥ e₀ = 1) (hne : n ⬝ᵥ e₀ = 0) :
    ∫ x, (indexShift (4 * weakFieldCoefficient α m) (7 * weakFieldCoefficient α m) n (E x) (B x) e₀
        + indexShift (4 * weakFieldCoefficient α m) (7 * weakFieldCoefficient α m) n (E x) (B x)
          (n ⨯₃ e₀)) / 2 ∂μ
      = 44 * π ^ 2 * α ^ 2 / 2025 * (T ^ 4 / m ^ 4) := by
  rw [integral_mean_indexShift h hn he hne,
    radiationEnergyDensity_eq one_pos 1 (inv_pos.2 hT), inv_inv, radiationConstant,
    weakFieldCoefficient]
  ring

end PhysicsMath.ParticlePhysics.LightByLight
