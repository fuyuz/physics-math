module

public import Mathlib.Analysis.Complex.Norm
public import PhysicsMath.Optics.Interfaces.Refraction

/-!
# Fresnel's formulas

The plane of incidence is the `xz` plane. The incident wave vector is `(q, 0, p₁)`, the reflected
one `(q, 0, -p₁)` and the transmitted one `(q, 0, p₂)` (`Refraction.lean` derives this form). A
wave with such a wave vector is determined by `A = E_y` (the `s` or TE polarization) and
`B = H_y` (the `p` or TM polarization). The boundary conditions fix the reflected and transmitted
amplitudes. The normal component `p₂` may be imaginary (total reflection).

## Physical assumptions
- `SolvesInterface`, `Postulates.lean`.
- The incident wave comes from the first medium (`p₁ > 0`, `ω > 0`). The transmitted wave moves
  away from the interface or decays with the distance from it: `0 ≤ Re p₂` and `0 ≤ Im p₂`. This
  describes the experiment: nothing comes in from the far side.

## Main results
- `fresnel`: **Fresnel's formulas**, uniquely determining the reflected and transmitted waves
- `solvesInterface_fresnel`: the waves given by the formulas satisfy the postulate, which is
  therefore satisfiable

## References
- J. D. Jackson, *Classical Electrodynamics*, §7.3
- M. Born, E. Wolf, *Principles of Optics*, §1.5
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped Matrix ComplexConjugate

namespace PhysicsMath.Optics.Interfaces

/-- The geometry of a wave of frequency `ω > 0` hitting the interface: tangential wave number
`q`, normal wave numbers `p₁` in the first and `p₂` in the second medium. -/
structure Incidence (M₁ M₂ : Medium) where
  /-- The frequency. -/
  ω : ℝ
  /-- The wave number along the interface. -/
  q : ℝ
  /-- The normal component of the incident wave vector. -/
  p₁ : ℝ
  /-- The normal component of the transmitted wave vector. -/
  p₂ : ℂ
  ω_pos : 0 < ω
  p₁_pos : 0 < p₁
  dispersion₁ : q ^ 2 + p₁ ^ 2 = M₁.ε * M₁.μ * ω ^ 2
  dispersion₂ : (q : ℂ) ^ 2 + p₂ ^ 2 = M₂.ε * M₂.μ * ω ^ 2
  re_nonneg : 0 ≤ p₂.re
  im_nonneg : 0 ≤ p₂.im

/-- The wave with wave vector `(k₀, 0, k₂)`, `E_y = A` and `H_y = B`. -/
noncomputable def polarizedWave (M : Medium) (k₀ k₂ : ℂ) (ω : ℝ) (A B : ℂ) : Wave where
  k := ![k₀, 0, k₂]
  ω := ω
  e := ![B * k₂ / (ω * M.ε), A, -(B * k₀) / (ω * M.ε)]
  b := ![-(k₂ * A) / ω, M.μ * B, k₀ * A / ω]

theorem isIn_polarizedWave (M : Medium) {k₀ k₂ : ℂ} {ω : ℝ} (hω : ω ≠ 0)
    (hk : k₀ ^ 2 + k₂ ^ 2 = M.ε * M.μ * ω ^ 2) (A B : ℂ) :
    (polarizedWave M k₀ k₂ ω A B).IsIn M := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hε : (M.ε : ℂ) ≠ 0 := ofReal_ne_zero.2 M.ε_pos.ne'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hω⟩
  · simp [polarizedWave, dotProduct, Fin.sum_univ_three]
    ring
  · funext j
    fin_cases j <;> simp [polarizedWave, cross_apply] <;> field_simp
    linear_combination (-A) * hk
  · simp [polarizedWave, dotProduct, Fin.sum_univ_three]
    ring
  · funext j
    fin_cases j <;> simp [polarizedWave, cross_apply] <;> field_simp
    linear_combination B * hk

/-- Every wave with wave vector `(k₀, 0, k₂)` is a `polarizedWave`. -/
theorem eq_polarizedWave {M : Medium} {k₀ k₂ : ℂ} {w : Wave} (h : w.IsIn M)
    (hk : w.k = ![k₀, 0, k₂]) :
    w = polarizedWave M k₀ k₂ w.ω (w.e 1) (w.b 1 / M.μ) := by
  have hω : (w.ω : ℂ) ≠ 0 := ofReal_ne_zero.2 h.frequency_ne_zero
  have hε : (M.ε : ℂ) ≠ 0 := ofReal_ne_zero.2 M.ε_pos.ne'
  have hμ : (M.μ : ℂ) ≠ 0 := ofReal_ne_zero.2 M.μ_pos.ne'
  have he0 := congrFun h.cross_B 0
  have he2 := congrFun h.cross_B 2
  have hb0 := congrFun h.cross_E 0
  have hb2 := congrFun h.cross_E 2
  simp [cross_apply, hk] at he0 he2 hb0 hb2
  have h1 : w.e = (polarizedWave M k₀ k₂ w.ω (w.e 1) (w.b 1 / M.μ)).e := by
    funext j
    fin_cases j
    · simp only [polarizedWave, Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      linear_combination -he0
    · rfl
    · simp only [polarizedWave, Fin.reduceFinMk, Matrix.cons_val]
      field_simp
      linear_combination he2
  have h2 : w.b = (polarizedWave M k₀ k₂ w.ω (w.e 1) (w.b 1 / M.μ)).b := by
    funext j
    fin_cases j
    · simp only [polarizedWave, Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      linear_combination -hb0
    · simp only [polarizedWave, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
    · simp only [polarizedWave, Fin.reduceFinMk, Matrix.cons_val]
      field_simp
      linear_combination -hb2
  exact Wave.ext hk rfl h1 h2

/-- The amplitude reflection coefficient `(a - b)/(a + b)`. -/
noncomputable def reflectionRatio (a b : ℂ) : ℂ :=
  (a - b) / (a + b)

/-- The amplitude transmission coefficient `2a/(a + b)`. -/
noncomputable def transmissionRatio (a b : ℂ) : ℂ :=
  2 * a / (a + b)

namespace Incidence

variable {M₁ M₂ : Medium} (g : Incidence M₁ M₂)

/-- `r_s = (p₁/μ₁ - p₂/μ₂)/(p₁/μ₁ + p₂/μ₂)`, the ratio of the `E_y`. -/
noncomputable def rs : ℂ :=
  reflectionRatio (g.p₁ / M₁.μ) (g.p₂ / M₂.μ)

/-- `t_s = 2(p₁/μ₁)/(p₁/μ₁ + p₂/μ₂)`, the ratio of the `E_y`. -/
noncomputable def ts : ℂ :=
  transmissionRatio (g.p₁ / M₁.μ) (g.p₂ / M₂.μ)

/-- `r_p = (p₁/ε₁ - p₂/ε₂)/(p₁/ε₁ + p₂/ε₂)`, the ratio of the `H_y`. -/
noncomputable def rp : ℂ :=
  reflectionRatio (g.p₁ / M₁.ε) (g.p₂ / M₂.ε)

/-- `t_p = 2(p₁/ε₁)/(p₁/ε₁ + p₂/ε₂)`, the ratio of the `H_y`. -/
noncomputable def tp : ℂ :=
  transmissionRatio (g.p₁ / M₁.ε) (g.p₂ / M₂.ε)

/-- The incident wave with `E_y = A`, `H_y = B`. -/
noncomputable def incident (A B : ℂ) : Wave :=
  polarizedWave M₁ g.q g.p₁ g.ω A B

/-- The reflected wave of Fresnel's formulas. -/
noncomputable def reflected (A B : ℂ) : Wave :=
  polarizedWave M₁ g.q (-g.p₁) g.ω (g.rs * A) (g.rp * B)

/-- The transmitted wave of Fresnel's formulas. -/
noncomputable def transmitted (A B : ℂ) : Wave :=
  polarizedWave M₂ g.q g.p₂ g.ω (g.ts * A) (g.tp * B)

theorem add_ne_zero_of_index {a : ℝ} (ha : 0 < a) {c : ℝ} (hc : 0 < c) :
    (a : ℂ) + g.p₂ / c ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  rw [add_re, ofReal_re, div_ofReal_re, zero_re] at h1
  linarith [div_nonneg g.re_nonneg hc.le]

theorem s_ne_zero : (g.p₁ : ℂ) / M₁.μ + g.p₂ / M₂.μ ≠ 0 := by
  rw [← ofReal_div]
  exact g.add_ne_zero_of_index (div_pos g.p₁_pos M₁.μ_pos) M₂.μ_pos

theorem p_ne_zero : (g.p₁ : ℂ) / M₁.ε + g.p₂ / M₂.ε ≠ 0 := by
  rw [← ofReal_div]
  exact g.add_ne_zero_of_index (div_pos g.p₁_pos M₁.ε_pos) M₂.ε_pos

theorem isIn_incident (A B : ℂ) : (g.incident A B).IsIn M₁ :=
  isIn_polarizedWave M₁ g.ω_pos.ne' (by exact_mod_cast g.dispersion₁) A B

theorem isIn_reflected (A B : ℂ) : (g.reflected A B).IsIn M₁ :=
  isIn_polarizedWave M₁ g.ω_pos.ne' (by rw [neg_sq]; exact_mod_cast g.dispersion₁) _ _

theorem isIn_transmitted (A B : ℂ) : (g.transmitted A B).IsIn M₂ :=
  isIn_polarizedWave M₂ g.ω_pos.ne' g.dispersion₂ _ _

/-- For waves of the geometry `g` the boundary conditions are four linear equations. -/
theorem solvesInterface_iff (A B Ar Br At Bt : ℂ) :
    SolvesInterface M₁ M₂
        ((g.incident A B).E + (polarizedWave M₁ g.q (-g.p₁) g.ω Ar Br).E)
        ((g.incident A B).B + (polarizedWave M₁ g.q (-g.p₁) g.ω Ar Br).B)
        (polarizedWave M₂ g.q g.p₂ g.ω At Bt).E (polarizedWave M₂ g.q g.p₂ g.ω At Bt).B ↔
      tangentialAmplitude M₁.μ (g.incident A B)
          + tangentialAmplitude M₁.μ (polarizedWave M₁ g.q (-g.p₁) g.ω Ar Br)
        = tangentialAmplitude M₂.μ (polarizedWave M₂ g.q g.p₂ g.ω At Bt) := by
  rw [solvesInterface_iff_matching (g.isIn_incident A B)
    (isIn_polarizedWave M₁ g.ω_pos.ne' (by rw [neg_sq]; exact_mod_cast g.dispersion₁) _ _)
    (isIn_polarizedWave M₂ g.ω_pos.ne' g.dispersion₂ _ _)]
  constructor
  · intro h
    have h1 := h 1
    rw [map_one, map_one, map_one, one_smul, one_smul, one_smul] at h1
    exact h1
  · intro h p
    change character (interfaceExponent (g.incident A B)) p • _
        + character (interfaceExponent (g.incident A B)) p • _
      = character (interfaceExponent (g.incident A B)) p • _
    rw [← smul_add, h]

/-- The four boundary conditions written out. -/
theorem matching_iff (A B Ar Br At Bt : ℂ) :
    (tangentialAmplitude M₁.μ (g.incident A B)
          + tangentialAmplitude M₁.μ (polarizedWave M₁ g.q (-g.p₁) g.ω Ar Br)
        = tangentialAmplitude M₂.μ (polarizedWave M₂ g.q g.p₂ g.ω At Bt)) ↔
      (A + Ar = At ∧ (g.p₁ / M₁.μ : ℂ) * (A - Ar) = g.p₂ / M₂.μ * At) ∧
        B + Br = Bt ∧ (g.p₁ / M₁.ε : ℂ) * (B - Br) = g.p₂ / M₂.ε * Bt := by
  have hω : (g.ω : ℂ) ≠ 0 := ofReal_ne_zero.2 g.ω_pos.ne'
  have hμ₁ : (M₁.μ : ℂ) ≠ 0 := ofReal_ne_zero.2 M₁.μ_pos.ne'
  have hμ₂ : (M₂.μ : ℂ) ≠ 0 := ofReal_ne_zero.2 M₂.μ_pos.ne'
  have h0 : ((g.incident A B).e 0 + (polarizedWave M₁ g.q (-g.p₁) g.ω Ar Br).e 0
        = (polarizedWave M₂ g.q g.p₂ g.ω At Bt).e 0)
      ↔ (g.p₁ / M₁.ε : ℂ) * (B - Br) = g.p₂ / M₂.ε * Bt := by
    have e : (g.incident A B).e 0 + (polarizedWave M₁ g.q (-g.p₁) g.ω Ar Br).e 0
        - (polarizedWave M₂ g.q g.p₂ g.ω At Bt).e 0
        = (g.ω : ℂ)⁻¹ * ((g.p₁ / M₁.ε : ℂ) * (B - Br) - g.p₂ / M₂.ε * Bt) := by
      simp only [incident, polarizedWave, Matrix.cons_val_zero]
      ring
    rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right (inv_ne_zero hω), sub_eq_zero]
  have h2 : ((g.incident A B).b 0 / M₁.μ + (polarizedWave M₁ g.q (-g.p₁) g.ω Ar Br).b 0 / M₁.μ
        = (polarizedWave M₂ g.q g.p₂ g.ω At Bt).b 0 / M₂.μ)
      ↔ (g.p₁ / M₁.μ : ℂ) * (A - Ar) = g.p₂ / M₂.μ * At := by
    have e : (g.incident A B).b 0 / M₁.μ + (polarizedWave M₁ g.q (-g.p₁) g.ω Ar Br).b 0 / M₁.μ
        - (polarizedWave M₂ g.q g.p₂ g.ω At Bt).b 0 / M₂.μ
        = -(g.ω : ℂ)⁻¹ * ((g.p₁ / M₁.μ : ℂ) * (A - Ar) - g.p₂ / M₂.μ * At) := by
      simp only [incident, polarizedWave, Matrix.cons_val_zero]
      ring
    rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right (neg_ne_zero.2 (inv_ne_zero hω)),
      sub_eq_zero]
  have h3 : (g.incident A B).b 1 / M₁.μ + (polarizedWave M₁ g.q (-g.p₁) g.ω Ar Br).b 1 / M₁.μ
        = (polarizedWave M₂ g.q g.p₂ g.ω At Bt).b 1 / M₂.μ ↔ B + Br = Bt := by
    simp only [incident, polarizedWave, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_div_cancel_left₀ _ hμ₁, mul_div_cancel_left₀ _ hμ₂]
  constructor
  · intro h
    exact ⟨⟨congrFun h 1, h2.1 (congrFun h 2)⟩, h3.1 (congrFun h 3), h0.1 (congrFun h 0)⟩
  · rintro ⟨⟨hA, hA'⟩, hB, hB'⟩
    funext m
    fin_cases m
    · exact h0.2 hB'
    · exact hA
    · exact h2.2 hA'
    · exact h3.2 hB

theorem ratio_iff {a b x y z : ℂ} (hab : a + b ≠ 0) :
    (x + y = z ∧ a * (x - y) = b * z) ↔
      y = reflectionRatio a b * x ∧ z = transmissionRatio a b * x := by
  unfold reflectionRatio transmissionRatio
  constructor
  · rintro ⟨rfl, h⟩
    have hy : y = (a - b) / (a + b) * x := by
      field_simp
      linear_combination -h
    refine ⟨hy, ?_⟩
    rw [hy]
    field_simp
    ring
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

/-- **Fresnel's formulas**: the boundary conditions hold exactly for the reflected and transmitted
amplitudes `r_s A`, `r_p B` and `t_s A`, `t_p B`. -/
theorem solvesInterface_iff_fresnel (A B Ar Br At Bt : ℂ) :
    SolvesInterface M₁ M₂
        ((g.incident A B).E + (polarizedWave M₁ g.q (-g.p₁) g.ω Ar Br).E)
        ((g.incident A B).B + (polarizedWave M₁ g.q (-g.p₁) g.ω Ar Br).B)
        (polarizedWave M₂ g.q g.p₂ g.ω At Bt).E (polarizedWave M₂ g.q g.p₂ g.ω At Bt).B ↔
      (Ar = g.rs * A ∧ At = g.ts * A) ∧ Br = g.rp * B ∧ Bt = g.tp * B := by
  rw [g.solvesInterface_iff, g.matching_iff, ratio_iff g.s_ne_zero, ratio_iff g.p_ne_zero]
  rfl

/-- The waves of Fresnel's formulas satisfy the postulate. -/
theorem solvesInterface_fresnel (A B : ℂ) :
    SolvesInterface M₁ M₂ ((g.incident A B).E + (g.reflected A B).E)
      ((g.incident A B).B + (g.reflected A B).B) (g.transmitted A B).E (g.transmitted A B).B :=
  (g.solvesInterface_iff_fresnel A B _ _ _ _).2 ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- **Uniqueness**: given the incident wave, any reflected and transmitted plane waves with the
wave vectors of the geometry `g` that satisfy the postulate are those of Fresnel's formulas. -/
theorem fresnel {A B : ℂ} {r t : Wave} (hr : r.IsIn M₁) (ht : t.IsIn M₂) (hrω : r.ω = g.ω)
    (htω : t.ω = g.ω) (hrk : r.k = ![(g.q : ℂ), 0, -g.p₁]) (htk : t.k = ![(g.q : ℂ), 0, g.p₂])
    (h : SolvesInterface M₁ M₂ ((g.incident A B).E + r.E) ((g.incident A B).B + r.B) t.E t.B) :
    r = g.reflected A B ∧ t = g.transmitted A B := by
  have h1 := eq_polarizedWave hr hrk
  have h2 := eq_polarizedWave ht htk
  rw [hrω] at h1
  rw [htω] at h2
  rw [h1, h2] at h
  obtain ⟨⟨hA, hA'⟩, hB, hB'⟩ := (g.solvesInterface_iff_fresnel A B _ _ _ _).1 h
  constructor
  · rw [h1, hA, hB]
    rfl
  · rw [h2, hA', hB']
    rfl

end Incidence

end PhysicsMath.Optics.Interfaces
