module

public import PhysicsMath.Mathematics.DecayingSolutions
public import PhysicsMath.Optics.SurfaceWaves.Plasmon

/-!
# The two surface plasmons of a thin metal film

For waves much shorter than the wavelength of light, retardation can be neglected: the field is
`-∇φ` and `φ = f(z) e^{iβx}` obeys Laplace's equation. A film of the thickness `d` with the
permittivity `ε` in vacuum has a mode exactly if `(ε - 1)² = (ε + 1)² e^{2βd}`; for a metal
without friction these are the two frequencies `ω² = (ω_p²/2)(1 ± e^{-βd})`.

## Physical assumptions
- **The quasi-static approximation** (short waves): `∇ × E = 0`, `∇ · D = 0` in place of the full
  Maxwell equations.
- No free charge inside the media (so the bulk oscillation `ε = 0` is not among these modes), the
  potential and the normal component of `D` continuous at the two surfaces, and decay far away.
- Drude's permittivity without friction, an input that describes the metal.

## Main definitions
- `IsFilmMode ε β d`

## Main results
- `exists_isFilmMode_iff`, `exists_isFilmMode_plasma_iff`

## References
- R. H. Ritchie, *Plasma Losses by Fast Electrons in Thin Films*, Phys. Rev. **106**, 874 (1957),
  doi 10.1103/PhysRev.106.874
-/

@[expose] public section

open Real Set Filter Complex PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Optics.SurfaceWaves

/-- A **quasi-static mode of a film** `0 < z < d`: the profiles `f₁, f₂, f₃` of the potential
below, inside and above the film, with their derivatives `g₁, g₂, g₃`. -/
structure IsFilmMode (ε β d : ℝ) (f₁ g₁ f₂ g₂ f₃ g₃ : ℝ → ℂ) : Prop where
  deriv₁ : ∀ z ≤ 0, HasDerivAt f₁ (g₁ z) z
  /-- Laplace's equation below the film. -/
  laplace₁ : ∀ z ≤ 0, HasDerivAt g₁ (((β ^ 2 : ℝ) : ℂ) * f₁ z) z
  deriv₂ : ∀ z ∈ Icc 0 d, HasDerivAt f₂ (g₂ z) z
  /-- Laplace's equation in the film. -/
  laplace₂ : ∀ z ∈ Icc 0 d, HasDerivAt g₂ (((β ^ 2 : ℝ) : ℂ) * f₂ z) z
  deriv₃ : ∀ z, d ≤ z → HasDerivAt f₃ (g₃ z) z
  /-- Laplace's equation above the film. -/
  laplace₃ : ∀ z, d ≤ z → HasDerivAt g₃ (((β ^ 2 : ℝ) : ℂ) * f₃ z) z
  continuity₀ : f₁ 0 = f₂ 0
  continuity_d : f₂ d = f₃ d
  /-- `D_z` is continuous at the lower surface. -/
  normal₀ : g₁ 0 = ε * g₂ 0
  /-- `D_z` is continuous at the upper surface. -/
  normal_d : ε * g₂ d = g₃ d
  tendsto_bot : Tendsto f₁ atBot (𝓝 0)
  tendsto_top : Tendsto f₃ atTop (𝓝 0)

variable {ε β d : ℝ}

/-- Below the film a mode has `f₁' = β f₁` at the surface: the other solution grows. -/
private theorem IsFilmMode.deriv_lower {f₁ g₁ f₂ g₂ f₃ g₃ : ℝ → ℂ}
    (h : IsFilmMode ε β d f₁ g₁ f₂ g₂ f₃ g₃) (hβ : 0 < β) : g₁ 0 = β * f₁ 0 := by
  have hsq : √(β ^ 2) = β := Real.sqrt_sq hβ.le
  have d1 : ∀ z, 0 ≤ z → HasDerivAt (fun z => f₁ (-z)) (-g₁ (-z)) z := fun z hz => by
    have h' := (h.deriv₁ (-z) (neg_nonpos.mpr hz)).scomp z (hasDerivAt_neg z)
    rwa [neg_one_smul] at h'
  have d2 : ∀ z, 0 ≤ z →
      HasDerivAt (fun z => -g₁ (-z)) (((β ^ 2 : ℝ) : ℂ) * f₁ (-z)) z := fun z hz => by
    have h' := ((h.laplace₁ (-z) (neg_nonpos.mpr hz)).scomp z (hasDerivAt_neg z)).fun_neg
    rwa [neg_one_smul, neg_neg] at h'
  have h' := (decaying_solution d1 d2 (h.tendsto_bot.comp tendsto_neg_atTop_atBot)).2.1
  simp only [neg_zero, hsq] at h'
  linear_combination -h'

/-- Above the film a mode has `f₃' = -β f₃` at the surface. -/
private theorem IsFilmMode.deriv_upper {f₁ g₁ f₂ g₂ f₃ g₃ : ℝ → ℂ}
    (h : IsFilmMode ε β d f₁ g₁ f₂ g₂ f₃ g₃) (hβ : 0 < β) : g₃ d = -β * f₃ d := by
  have hsq : √(β ^ 2) = β := Real.sqrt_sq hβ.le
  have d1 : ∀ z, 0 ≤ z → HasDerivAt (fun z => f₃ (z + d)) (g₃ (z + d)) z := fun z hz =>
    (h.deriv₃ (z + d) (le_add_of_nonneg_left hz)).comp_add_const z d
  have d2 : ∀ z, 0 ≤ z →
      HasDerivAt (fun z => g₃ (z + d)) (((β ^ 2 : ℝ) : ℂ) * f₃ (z + d)) z := fun z hz =>
    (h.laplace₃ (z + d) (le_add_of_nonneg_left hz)).comp_add_const z d
  have h' := (decaying_solution d1 d2
    (h.tendsto_top.comp (tendsto_atTop_add_const_right atTop d tendsto_id))).2.1
  simpa only [zero_add, hsq] using h'

/-- If `(ε - 1)² = (ε + 1)² e^{2βd}`, there is a mode with a field at the lower surface. -/
private theorem exists_isFilmMode_of_condition (hβ : 0 < β) (hd : 0 < d)
    (hc : (ε - 1) ^ 2 = (ε + 1) ^ 2 * Real.exp (β * d) ^ 2) :
    ∃ f₁ g₁ f₂ g₂ f₃ g₃, IsFilmMode ε β d f₁ g₁ f₂ g₂ f₃ g₃ ∧ ∃ z ∈ Icc 0 d, f₂ z ≠ 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 d := left_mem_Icc.mpr hd.le
  set X := Real.exp (β * d) with hX
  have hXinv : Real.exp (-(β * d)) = X⁻¹ := by rw [Real.exp_neg]
  have hX0 : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have e0 : Real.exp (β * 0) = 1 := by rw [mul_zero, Real.exp_zero]
  have e0' : Real.exp (-(β * 0)) = 1 := by rw [mul_zero, neg_zero, Real.exp_zero]
  have hc' : ((ε : ℂ) - 1) ^ 2 = (ε + 1) ^ 2 * X ^ 2 := by exact_mod_cast hc
  have hε : ε ≠ 0 := by
    intro h
    have h1 : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos hβ hd)
    rw [h] at hc
    have h2 : 1 < X ^ 2 := one_lt_pow₀ h1 two_ne_zero
    linarith
  -- the profiles
  set P : ℂ := ε + 1 with hP
  set Q : ℂ := ε - 1 with hQ
  set f : ℝ → ℂ := fun z => P * Real.exp (β * z) + Q * Real.exp (-(β * z)) with hf
  set g : ℝ → ℂ := fun z => β * (P * Real.exp (β * z) - Q * Real.exp (-(β * z))) with hg
  have hexp : ∀ (σ z : ℝ), HasDerivAt (fun z => (Real.exp (σ * z) : ℂ))
      (σ * Real.exp (σ * z)) z := fun σ z => by
    have h := (((hasDerivAt_id z).const_mul σ).exp).ofReal_comp
    simp only [id_eq, mul_one] at h
    refine h.congr_deriv ?_
    push_cast
    ring
  have hp : ∀ z, HasDerivAt (fun z => (Real.exp (β * z) : ℂ)) (β * Real.exp (β * z)) z :=
    hexp β
  have hm : ∀ z, HasDerivAt (fun z => (Real.exp (-(β * z)) : ℂ))
      (-β * Real.exp (-(β * z))) z := fun z => by
    simpa only [neg_mul, ofReal_neg] using hexp (-β) z
  have hfd : ∀ z, HasDerivAt f (g z) z := fun z => by
    refine (((hp z).const_mul P).add ((hm z).const_mul Q)).congr_deriv ?_
    simp only [hg]
    ring
  have hgd : ∀ z, HasDerivAt g (((β ^ 2 : ℝ) : ℂ) * f z) z := fun z => by
    refine ((((hp z).const_mul P).sub ((hm z).const_mul Q)).const_mul (β : ℂ)).congr_deriv ?_
    simp only [hf]
    push_cast
    ring
  set A : ℂ := f 0 with hA
  set C : ℂ := f d with hC
  have hC1 : ∀ z, HasDerivAt (fun z => C * Real.exp (-(β * (z - d))))
      (-β * (C * Real.exp (-(β * (z - d))))) z := fun z => by
    refine (((hm (z - d)).comp_sub_const z d).const_mul C).congr_deriv ?_
    ring
  have hA1 : ∀ z, HasDerivAt (fun z => A * Real.exp (β * z))
      (β * (A * Real.exp (β * z))) z := fun z =>
    ((hp z).const_mul A).congr_deriv (by ring)
  have hA0 : A = 2 * ε := by
    rw [hA]
    simp only [hf, e0, e0', ofReal_one, hP, hQ]
    ring
  have hfd0 : f d = P * X + Q * (X : ℂ)⁻¹ := by
    simp only [hf, ← hX, hXinv, ofReal_inv]
  have hgd0 : g d = β * (P * X - Q * (X : ℂ)⁻¹) := by
    simp only [hg, ← hX, hXinv, ofReal_inv]
  refine ⟨fun z => A * Real.exp (β * z), fun z => β * (A * Real.exp (β * z)), f, g,
    fun z => C * Real.exp (-(β * (z - d))),
    fun z => -β * (C * Real.exp (-(β * (z - d)))),
    ⟨fun z _ => hA1 z, fun z _ => ?_, fun z _ => hfd z, fun z _ => hgd z, fun z _ => hC1 z,
      fun z _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, 0, h0, ?_⟩
  · refine ((hA1 z).const_mul (β : ℂ)).congr_deriv ?_
    push_cast
    ring
  · refine ((hC1 z).const_mul (-β : ℂ)).congr_deriv ?_
    push_cast
    ring
  · simp only [e0, ofReal_one, mul_one, hA]
  · simp only [sub_self, e0', ofReal_one, mul_one, hC]
  · simp only [e0, ofReal_one, mul_one, hA0, hg, e0', hP, hQ]
    ring
  · simp only [sub_self, e0', ofReal_one, mul_one]
    rw [hgd0, hC, hfd0]
    field_simp
    simp only [hP, hQ]
    linear_combination -hc'
  · have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hβ)).ofReal
    simpa using h.const_mul A
  · have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_atTop_add_const_right atTop (-d) tendsto_id).const_mul_atTop hβ))).ofReal
    simpa [Function.comp_def, ← sub_eq_add_neg] using h.const_mul C
  · rw [← hA, hA0]
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hε)

/-- **The modes of a film**: a mode with a field in the film exists exactly if
`(ε - 1)² = (ε + 1)² (e^{βd})²`. -/
theorem exists_isFilmMode_iff (hβ : 0 < β) (hd : 0 < d) :
    (∃ f₁ g₁ f₂ g₂ f₃ g₃, IsFilmMode ε β d f₁ g₁ f₂ g₂ f₃ g₃ ∧ ∃ z ∈ Icc 0 d, f₂ z ≠ 0) ↔
      (ε - 1) ^ 2 = (ε + 1) ^ 2 * Real.exp (β * d) ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc 0 d := left_mem_Icc.mpr hd.le
  have hdm : d ∈ Icc 0 d := right_mem_Icc.mpr hd.le
  have hβ' : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  refine ⟨?_, exists_isFilmMode_of_condition hβ hd⟩
  set X := Real.exp (β * d) with hX
  have hXinv : Real.exp (-(β * d)) = X⁻¹ := by rw [Real.exp_neg]
  have hX0 : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have e0 : Real.exp (β * 0) = 1 := by rw [mul_zero, Real.exp_zero]
  have e0' : Real.exp (-(β * 0)) = 1 := by rw [mul_zero, neg_zero, Real.exp_zero]
  rintro ⟨f₁, g₁, f₂, g₂, f₃, g₃, h, z, hz, hne⟩
  have b := h.deriv_lower hβ
  have t := h.deriv_upper hβ
  obtain ⟨P, Q, hPQ⟩ := solution_on_Icc hβ.ne' h.deriv₂ h.laplace₂
  have m0 := hPQ 0 h0
  have md := hPQ d hdm
  rw [e0, e0', ofReal_one, mul_one, mul_one] at m0
  rw [← hX, hXinv, ofReal_inv] at md
  have E1 : ((ε : ℂ) - 1) * P = (ε + 1) * Q := by
    have h1 := h.normal₀
    rw [b, h.continuity₀, m0.1, m0.2] at h1
    refine mul_left_cancel₀ hβ' ?_
    linear_combination -h1
  have E2 : ((ε : ℂ) + 1) * P * X ^ 2 = (ε - 1) * Q := by
    have h1 := h.normal_d
    rw [t, ← h.continuity_d, md.1, md.2] at h1
    have h2 : (ε : ℂ) * (P * X - Q * (X : ℂ)⁻¹) = -(P * X + Q * (X : ℂ)⁻¹) := by
      refine mul_left_cancel₀ hβ' ?_
      linear_combination h1
    field_simp at h2
    linear_combination h2
  have hne' : P ≠ 0 ∨ Q ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hne (by rw [(hPQ z hz).1, hc.1, hc.2, zero_mul, zero_mul, add_zero])
  have key : ((ε : ℂ) - 1) ^ 2 = (ε + 1) ^ 2 * X ^ 2 := by
    rcases hne' with hP | hQ
    · refine mul_right_cancel₀ hP ?_
      linear_combination ((ε : ℂ) - 1) * E1 - ((ε : ℂ) + 1) * E2
    · refine mul_right_cancel₀ hQ ?_
      linear_combination ((ε : ℂ) + 1) * X ^ 2 * E1 - ((ε : ℂ) - 1) * E2
  exact_mod_cast key

/-- **The two plasmons of a film** (Ritchie): `ω² = (ω_p²/2)(1 ± e^{-βd})`. -/
theorem exists_isFilmMode_plasma_iff {ωp ω : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hd : 0 < d) :
    (∃ f₁ g₁ f₂ g₂ f₃ g₃, IsFilmMode (plasmaPermittivity ωp ω) β d f₁ g₁ f₂ g₂ f₃ g₃ ∧
        ∃ z ∈ Icc 0 d, f₂ z ≠ 0) ↔
      ω ^ 2 = ωp ^ 2 / 2 * (1 + Real.exp (-(β * d)))
        ∨ ω ^ 2 = ωp ^ 2 / 2 * (1 - Real.exp (-(β * d))) := by
  rw [exists_isFilmMode_iff hβ hd, Real.exp_neg]
  have h1 : 1 < Real.exp (β * d) := Real.one_lt_exp_iff.mpr (mul_pos hβ hd)
  set X := Real.exp (β * d)
  have hX : X ≠ 0 := (zero_lt_one.trans h1).ne'
  have hω2 : ω ^ 2 ≠ 0 := (pow_pos hω 2).ne'
  have e : (plasmaPermittivity ωp ω - 1) ^ 2 - (plasmaPermittivity ωp ω + 1) ^ 2 * X ^ 2
      = -(4 * X ^ 2 / (ω ^ 2) ^ 2)
        * ((ω ^ 2 - ωp ^ 2 / 2 * (1 + X⁻¹)) * (ω ^ 2 - ωp ^ 2 / 2 * (1 - X⁻¹))) := by
    rw [plasmaPermittivity]
    field_simp
    ring
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 2 hX))
    (pow_ne_zero 2 hω2))

end PhysicsMath.Optics.SurfaceWaves
