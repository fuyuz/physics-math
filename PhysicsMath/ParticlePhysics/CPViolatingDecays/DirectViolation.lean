module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PhysicsMath.Mathematics.PairSums
public import PhysicsMath.Mathematics.SineOverCosine

/-!
# CP violation in a decay needs two kinds of phases

The amplitude of a decay is a sum `A = ∑ₖ aₖ e^{i(δₖ + φₖ)}` of contributions with *weak* phases
`φₖ`, which come from the couplings and change their sign for the antiparticle, and *strong*
phases `δₖ`, which come from the interaction of the particles in the final state and do not. Then

`|A|² - |Ā|² = -4 ∑_{j<k} aⱼ aₖ sin (δⱼ - δₖ) sin (φⱼ - φₖ)`,

so the decay of a particle and that of its antiparticle have different rates only if at least two
contributions interfere and differ in both kinds of phases. For two contributions with the ratio
`r` of the moduli, the asymmetry `(|Ā|² - |A|²)/(|Ā|² + |A|²)` is
`2r sin Δδ sin Δφ/(1 + r² + 2r cos Δδ cos Δφ)`; its largest value over all strong phases is
`2|r sin Δφ|/√((1 - r²)² + 4r² sin² Δφ)`. Phases of the states cannot be observed.

## Physical assumptions
The decomposition of the amplitude into contributions with weak and strong phases is an input that
describes the decay; a rate is `|A|²`, with the phase space absorbed in the amplitude.

## Main definitions
- `decayAmplitude a δ φ`; the antiparticle has the amplitude `decayAmplitude a δ (-φ)`
- `rateAsymmetry A Ā`, `twoAmplitudeAsymmetry r Δδ Δφ`

## Main results
- `norm_sq_decayAmplitude_sub`, `norm_sq_decayAmplitude_sub_pairs`
- `norm_decayAmplitude_eq_of_weak`, `norm_decayAmplitude_eq_of_strong`,
  `norm_decayAmplitude_eq_of_one`: when there is no difference
- `rateAsymmetry_two`, `isGreatest_twoAmplitudeAsymmetry`
- `abs_rateAsymmetry_le_one`, `abs_rateAsymmetry_eq_one_iff`
- `rateAsymmetry_rephase`

## Not covered
The calculation of the moduli and phases from the Standard Model.

## References
- M. Bander, D. Silverman, A. Soni, *CP noninvariance in the decays of heavy charged quark
  systems*, Phys. Rev. Lett. **43**, 242 (1979)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics

namespace PhysicsMath.ParticlePhysics.CPViolatingDecays

variable {N : ℕ}

/-- The amplitude `∑ₖ aₖ e^{i(δₖ + φₖ)}` with the moduli `aₖ`, the strong phases `δₖ` and the weak
phases `φₖ`. The antiparticle has the weak phases `-φ`. -/
noncomputable def decayAmplitude (a δ φ : Fin N → ℝ) : ℂ :=
  ∑ k, a k * exp ((δ k + φ k : ℝ) * I)

/-- `|∑ₖ aₖ e^{iθₖ}|² = ∑ⱼₖ aⱼ aₖ cos (θⱼ - θₖ)`. -/
theorem norm_sq_decayAmplitude (a δ φ : Fin N → ℝ) :
    ‖decayAmplitude a δ φ‖ ^ 2
      = ∑ j, ∑ k, a j * a k * Real.cos (δ j + φ j - (δ k + φ k)) := by
  have hre : (decayAmplitude a δ φ).re = ∑ k, a k * Real.cos (δ k + φ k) := by
    rw [decayAmplitude, re_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  have him : (decayAmplitude a δ φ).im = ∑ k, a k * Real.sin (δ k + φ k) := by
    rw [decayAmplitude, im_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [im_ofReal_mul, exp_ofReal_mul_I_im]
  rw [Complex.sq_norm, normSq_apply, hre, him, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.cos_sub (δ j + φ j)]
  ring

/-- **The difference of the rates**: `|A|² - |Ā|² = -2 ∑ⱼₖ aⱼ aₖ sin (δⱼ - δₖ) sin (φⱼ - φₖ)`. -/
theorem norm_sq_decayAmplitude_sub (a δ φ : Fin N → ℝ) :
    ‖decayAmplitude a δ φ‖ ^ 2 - ‖decayAmplitude a δ (-φ)‖ ^ 2
      = -2 * ∑ j, ∑ k, a j * a k * (Real.sin (δ j - δ k) * Real.sin (φ j - φ k)) := by
  rw [norm_sq_decayAmplitude, norm_sq_decayAmplitude, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : δ j + φ j - (δ k + φ k) = (δ j - δ k) + (φ j - φ k) := by ring
  have h2 : δ j + (-φ) j - (δ k + (-φ) k) = (δ j - δ k) - (φ j - φ k) := by
    simp only [Pi.neg_apply]
    ring
  rw [h1, h2, Real.cos_add, Real.cos_sub (δ j - δ k)]
  ring

/-- **The difference of the rates** as a sum over the pairs `j < k`:
`|A|² - |Ā|² = -4 ∑_{j<k} aⱼ aₖ sin (δⱼ - δₖ) sin (φⱼ - φₖ)`. -/
theorem norm_sq_decayAmplitude_sub_pairs (a δ φ : Fin N → ℝ) :
    ‖decayAmplitude a δ φ‖ ^ 2 - ‖decayAmplitude a δ (-φ)‖ ^ 2
      = -4 * ∑ j, ∑ k ∈ Finset.Ioi j,
          a j * a k * (Real.sin (δ j - δ k) * Real.sin (φ j - φ k)) := by
  set f : Fin N → Fin N → ℝ := fun j k =>
    a j * a k * (Real.sin (δ j - δ k) * Real.sin (φ j - φ k)) with hf
  have hsymm : ∀ j k, f j k = f k j := fun j k => by
    simp only [hf]
    rw [← neg_sub (δ k), ← neg_sub (φ k), Real.sin_neg, Real.sin_neg]
    ring
  have h : 2 * ∑ j, ∑ k ∈ Finset.Ioi j, f j k = ∑ j, ∑ k, f j k := by
    rw [two_mul_sum_Ioi f hsymm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hjk
    · simp [hf, hjk]
    · rfl
  rw [norm_sq_decayAmplitude_sub]
  simp only [hf] at h
  rw [← h]
  ring

private theorem norm_eq_of_sin (a δ φ : Fin N → ℝ)
    (h : ∀ j k, Real.sin (δ j - δ k) * Real.sin (φ j - φ k) = 0) :
    ‖decayAmplitude a δ φ‖ = ‖decayAmplitude a δ (-φ)‖ := by
  have h' := norm_sq_decayAmplitude_sub a δ φ
  simp only [h, mul_zero, Finset.sum_const_zero] at h'
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sub_eq_zero.1 h')

/-- **Equal weak phases give equal rates.** -/
theorem norm_decayAmplitude_eq_of_weak (a δ : Fin N → ℝ) {φ : Fin N → ℝ}
    (h : ∀ j k, φ j = φ k) : ‖decayAmplitude a δ φ‖ = ‖decayAmplitude a δ (-φ)‖ :=
  norm_eq_of_sin a δ φ fun j k => by rw [h j k, sub_self, Real.sin_zero, mul_zero]

/-- **Equal strong phases give equal rates.** -/
theorem norm_decayAmplitude_eq_of_strong (a φ : Fin N → ℝ) {δ : Fin N → ℝ}
    (h : ∀ j k, δ j = δ k) : ‖decayAmplitude a δ φ‖ = ‖decayAmplitude a δ (-φ)‖ :=
  norm_eq_of_sin a δ φ fun j k => by rw [h j k, sub_self, Real.sin_zero, zero_mul]

/-- **A single contribution gives equal rates.** -/
theorem norm_decayAmplitude_eq_of_one (a δ φ : Fin 1 → ℝ) :
    ‖decayAmplitude a δ φ‖ = ‖decayAmplitude a δ (-φ)‖ :=
  norm_decayAmplitude_eq_of_weak a δ fun j k => by rw [Subsingleton.elim j k]

/-! ### The asymmetry -/

/-- The asymmetry `(|Ā|² - |A|²)/(|Ā|² + |A|²)` of the rates of the antiparticle (amplitude `Ā`)
and the particle (amplitude `A`). It is `0` by convention if both vanish. -/
noncomputable def rateAsymmetry (A Abar : ℂ) : ℝ :=
  (‖Abar‖ ^ 2 - ‖A‖ ^ 2) / (‖Abar‖ ^ 2 + ‖A‖ ^ 2)

/-- `2r sin Δδ sin Δφ/(1 + r² + 2r cos Δδ cos Δφ)`: the asymmetry of two contributions. -/
noncomputable def twoAmplitudeAsymmetry (r Δδ Δφ : ℝ) : ℝ :=
  2 * r * Real.sin Δδ * Real.sin Δφ / (1 + r ^ 2 + 2 * r * Real.cos Δδ * Real.cos Δφ)

/-- **The asymmetry of two contributions** with the ratio `r = a₂/a₁` of the moduli. -/
theorem rateAsymmetry_two {a₁ : ℝ} (ha : a₁ ≠ 0) (a₂ δ₁ δ₂ φ₁ φ₂ : ℝ) :
    rateAsymmetry (decayAmplitude ![a₁, a₂] ![δ₁, δ₂] ![φ₁, φ₂])
        (decayAmplitude ![a₁, a₂] ![δ₁, δ₂] (-![φ₁, φ₂]))
      = twoAmplitudeAsymmetry (a₂ / a₁) (δ₂ - δ₁) (φ₂ - φ₁) := by
  have h : ∀ φ₁ φ₂ : ℝ, ‖decayAmplitude ![a₁, a₂] ![δ₁, δ₂] ![φ₁, φ₂]‖ ^ 2
      = a₁ ^ 2 * (1 + (a₂ / a₁) ^ 2
        + 2 * (a₂ / a₁) * Real.cos ((δ₂ - δ₁) + (φ₂ - φ₁))) := by
    intro φ₁ φ₂
    have e : δ₁ + φ₁ - (δ₂ + φ₂) = -((δ₂ - δ₁) + (φ₂ - φ₁)) := by ring
    have e' : δ₂ + φ₂ - (δ₁ + φ₁) = (δ₂ - δ₁) + (φ₂ - φ₁) := by ring
    rw [norm_sq_decayAmplitude]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_self, Real.cos_zero, e, e', Real.cos_neg]
    field_simp
    ring
  have hneg : -![φ₁, φ₂] = ![-φ₁, -φ₂] := by simp
  have e : -φ₂ - -φ₁ = -(φ₂ - φ₁) := by ring
  rw [rateAsymmetry, twoAmplitudeAsymmetry, hneg, h, h, e, ← sub_eq_add_neg, Real.cos_add,
    Real.cos_sub, ← mul_sub, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]
  rw [show 1 + (a₂ / a₁) ^ 2 + 2 * (a₂ / a₁)
        * (Real.cos (δ₂ - δ₁) * Real.cos (φ₂ - φ₁) + Real.sin (δ₂ - δ₁) * Real.sin (φ₂ - φ₁))
        - (1 + (a₂ / a₁) ^ 2 + 2 * (a₂ / a₁)
        * (Real.cos (δ₂ - δ₁) * Real.cos (φ₂ - φ₁) - Real.sin (δ₂ - δ₁) * Real.sin (φ₂ - φ₁)))
      = 2 * (2 * (a₂ / a₁) * Real.sin (δ₂ - δ₁) * Real.sin (φ₂ - φ₁)) by ring,
    show 1 + (a₂ / a₁) ^ 2 + 2 * (a₂ / a₁)
        * (Real.cos (δ₂ - δ₁) * Real.cos (φ₂ - φ₁) + Real.sin (δ₂ - δ₁) * Real.sin (φ₂ - φ₁))
        + (1 + (a₂ / a₁) ^ 2 + 2 * (a₂ / a₁)
        * (Real.cos (δ₂ - δ₁) * Real.cos (φ₂ - φ₁) - Real.sin (δ₂ - δ₁) * Real.sin (φ₂ - φ₁)))
      = 2 * (1 + (a₂ / a₁) ^ 2 + 2 * (a₂ / a₁) * Real.cos (δ₂ - δ₁) * Real.cos (φ₂ - φ₁))
      by ring, mul_div_mul_left _ _ (two_ne_zero' ℝ)]

/-- **The largest asymmetry** of two contributions over all strong phases is
`2|r sin Δφ|/√((1 - r²)² + 4r² sin² Δφ)`. -/
theorem isGreatest_twoAmplitudeAsymmetry (r Δφ : ℝ) :
    IsGreatest (Set.range fun Δδ => twoAmplitudeAsymmetry r Δδ Δφ)
      (2 * |r * Real.sin Δφ| / √((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin Δφ ^ 2)) := by
  have hD : (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin Δφ ^ 2
      = (1 + r ^ 2) ^ 2 - (2 * r * Real.cos Δφ) ^ 2 := by
    linear_combination (4 * r ^ 2) * Real.sin_sq_add_cos_sq Δφ
  have hf : (fun Δδ => twoAmplitudeAsymmetry r Δδ Δφ) = fun Δδ =>
      2 * (r * Real.sin Δφ) * Real.sin Δδ / (1 + r ^ 2 + 2 * r * Real.cos Δφ * Real.cos Δδ) := by
    funext Δδ
    rw [twoAmplitudeAsymmetry]
    ring_nf
  rw [hf]
  rcases eq_or_ne (r * Real.sin Δφ) 0 with h | h
  · simp [h]
  have hpos : 0 < (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin Δφ ^ 2 := by
    have : 0 < (r * Real.sin Δφ) ^ 2 := by positivity
    linarith [sq_nonneg (1 - r ^ 2), mul_pow r (Real.sin Δφ) 2]
  have hlt : |2 * r * Real.cos Δφ| < 1 + r ^ 2 :=
    abs_lt_of_sq_lt_sq (by linarith) (by positivity)
  have key := isGreatest_range_mul_sin_div (2 * (r * Real.sin Δφ)) hlt
  rwa [← hD, abs_mul, abs_two] at key

/-- The asymmetry is at most `1` in absolute value. -/
theorem abs_rateAsymmetry_le_one (A Abar : ℂ) : |rateAsymmetry A Abar| ≤ 1 := by
  have h : |‖Abar‖ ^ 2 - ‖A‖ ^ 2| ≤ ‖Abar‖ ^ 2 + ‖A‖ ^ 2 :=
    abs_le.2 ⟨by linarith [sq_nonneg ‖Abar‖], by linarith [sq_nonneg ‖A‖]⟩
  rw [rateAsymmetry, abs_div, abs_of_nonneg (a := ‖Abar‖ ^ 2 + ‖A‖ ^ 2) (by positivity)]
  exact div_le_one_of_le₀ h (by positivity)

/-- **The asymmetry is `±1` exactly if one of the two decays is forbidden** and the other one is
not. -/
theorem abs_rateAsymmetry_eq_one_iff (A Abar : ℂ) :
    |rateAsymmetry A Abar| = 1 ↔ (A = 0 ∧ Abar ≠ 0) ∨ (Abar = 0 ∧ A ≠ 0) := by
  rcases eq_or_ne A 0 with hA | hA <;> rcases eq_or_ne Abar 0 with hB | hB
  · simp [rateAsymmetry, hA, hB]
  · simp [rateAsymmetry, hA, hB]
  · simp [rateAsymmetry, hA, hB]
  · have ha : 0 < ‖A‖ ^ 2 := pow_pos (norm_pos_iff.2 hA) 2
    have hb : 0 < ‖Abar‖ ^ 2 := pow_pos (norm_pos_iff.2 hB) 2
    have h : |rateAsymmetry A Abar| < 1 := by
      rw [rateAsymmetry, abs_div, abs_of_pos (add_pos hb ha), div_lt_one (add_pos hb ha), abs_lt]
      constructor <;> linarith
    simp [h.ne, hA, hB]

/-- **The phases of the states cannot be observed**: the asymmetry does not change under
`A ↦ e^{iα} A`, `Ā ↦ e^{iβ} Ā`. -/
theorem rateAsymmetry_rephase (α β : ℝ) (A Abar : ℂ) :
    rateAsymmetry (exp (α * I) * A) (exp (β * I) * Abar) = rateAsymmetry A Abar := by
  simp only [rateAsymmetry, norm_mul, norm_exp_ofReal_mul_I, one_mul]

end PhysicsMath.ParticlePhysics.CPViolatingDecays
