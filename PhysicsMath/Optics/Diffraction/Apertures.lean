module

public import PhysicsMath.Mathematics.SincIntegral
public import PhysicsMath.Optics.Diffraction.Fraunhofer
public import PhysicsMath.Optics.Interference.Grating

/-!
# The patterns of a rectangle and of several equal openings

A plane wave that falls perpendicularly on a screen with an opening `Ω` has far away the
amplitude `-(ik s_z/2π) ∫_Ω e^{-ik s·y} dy`.

## Physical assumptions
Those of `Fraunhofer.lean`, with the incident wave `e^{ikz}`, which is `1` on the screen.

## Main results
- `tendsto_farField_opening`: the pattern of an opening
- `openingPattern_rectangle`: the rectangle, `b h sinc(q₁b/2) sinc(q₂h/2)`
- `sinc_rectangle_first_zero`: the first dark fringe at `sin θ = λ/b`
- `openingPattern_iUnion`, `normSq_openingPattern_grating`: several equal openings: the
  pattern of one times that of the grating

## References
- M. Born, E. Wolf, *Principles of Optics*
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.Optics.Interference MeasureTheory Filter Set
open scoped Topology Real Matrix

namespace PhysicsMath.Optics.Diffraction

/-- The integral `∫_Ω e^{-i q·y} dy` over the opening, for a wave vector `q` in the plane. -/
noncomputable def openingPattern (Ω : Set (Fin 2 → ℝ)) (q : Fin 2 → ℝ) : ℂ :=
  ∫ y in Ω, exp (-(I * (q ⬝ᵥ y : ℝ)))

theorem apertureFourier_opening (k : ℝ) {Ω : Set (Fin 2 → ℝ)} (hΩ : MeasurableSet Ω)
    (s : Fin 3 → ℝ) :
    apertureFourier k (apertureField Ω 1) s = openingPattern Ω ![k * s 0, k * s 1] := by
  rw [apertureFourier, openingPattern, ← integral_indicator hΩ]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Ω
  · simp only [apertureField, indicator_of_mem hy, Pi.one_apply, one_mul]
    congr 2
    simp only [dotProduct, screenPoint, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero,
      add_zero]
    push_cast
    ring
  · simp [apertureField, hy]

/-- **The pattern of an opening** in a plane wave at normal incidence. -/
theorem tendsto_farField_opening (k : ℝ) {Ω : Set (Fin 2 → ℝ)} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {s : Fin 3 → ℝ} (hs : radius s = 1) (hs2 : 0 < s 2) :
    Tendsto (fun R : ℝ => R * exp (-(I * k * R))
        * screenField k (apertureField Ω 1) (R • s)) atTop
      (𝓝 (-(I * k * s 2 / (2 * π)) * openingPattern Ω ![k * s 0, k * s 1])) := by
  rw [← apertureFourier_opening k hΩ]
  exact tendsto_farField_screenField k hb.isCompact_closure
    (integrable_apertureField hΩ hb continuous_const)
    (fun _ hy => apertureField_eq_zero_of_notMem_closure hy) hs hs2

/-! ### The rectangle -/

/-- The rectangle of the sides `b` and `h` about the origin. -/
noncomputable def rectangleOpening (b h : ℝ) : Set (Fin 2 → ℝ) :=
  Set.pi univ fun i => Icc (-(![b, h] i / 2)) (![b, h] i / 2)

theorem measurableSet_rectangleOpening (b h : ℝ) : MeasurableSet (rectangleOpening b h) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- **The pattern of a rectangle**: `b sinc(q₁b/2) · h sinc(q₂h/2)`. -/
theorem openingPattern_rectangle {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (q : Fin 2 → ℝ) :
    openingPattern (rectangleOpening b h) q
      = (b * Real.sinc (q 0 * b / 2) : ℝ) * (h * Real.sinc (q 1 * h / 2) : ℝ) := by
  have hI : ∀ (α : ℝ), 0 ≤ α → ∀ τ : ℝ, ∫ x in Icc (-(α / 2)) (α / 2), exp (-(I * (τ * x : ℝ)))
      = (α * Real.sinc (τ * α / 2) : ℝ) := by
    intro α hα τ
    have e : ∀ x : ℝ, exp (-(I * (τ * x : ℝ))) = exp ((-τ : ℝ) * x * I) := by
      intro x
      congr 1
      push_cast
      ring
    simp only [e]
    rw [integral_Icc_exp_mul_I hα, neg_mul, neg_div, Real.sinc_neg]
  set f : Fin 2 → ℝ → ℂ := fun i x =>
    (Icc (-(![b, h] i / 2)) (![b, h] i / 2)).indicator
      (fun x => exp (-(I * (q i * x : ℝ)))) x with hf
  have e : ∀ y : Fin 2 → ℝ, (rectangleOpening b h).indicator
      (fun y => exp (-(I * (q ⬝ᵥ y : ℝ)))) y = ∏ i, f i (y i) := by
    intro y
    by_cases hy : y ∈ rectangleOpening b h
    · have hy' : ∀ i, y i ∈ Icc (-(![b, h] i / 2)) (![b, h] i / 2) := fun i => hy i (mem_univ i)
      rw [indicator_of_mem hy, Fin.prod_univ_two]
      simp only [hf, indicator_of_mem (hy' 0), indicator_of_mem (hy' 1)]
      rw [← exp_add, dotProduct, Fin.sum_univ_two]
      push_cast
      ring_nf
    · obtain ⟨i, hi⟩ : ∃ i, y i ∉ Icc (-(![b, h] i / 2)) (![b, h] i / 2) := by
        by_contra hc
        push Not at hc
        exact hy fun i _ => hc i
      rw [indicator_of_notMem hy, eq_comm]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  rw [openingPattern, ← integral_indicator (measurableSet_rectangleOpening b h)]
  simp only [e]
  rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_two]
  simp only [hf, integral_indicator measurableSet_Icc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hI b hb, hI h hh]

/-- **The first dark fringe of a slit** of width `b` in light of wavelength `l`: the factor
`sinc(k sin θ b/2)` of the pattern does not vanish for `sin θ < l/b` and vanishes at
`sin θ = l/b`. -/
theorem sinc_rectangle_first_zero {b l : ℝ} (hb : 0 < b) (hl : 0 < l) :
    (∀ S ∈ Ico 0 (l / b), Real.sinc (2 * π / l * S * b / 2) ≠ 0) ∧
      Real.sinc (2 * π / l * (l / b) * b / 2) = 0 := by
  constructor
  · intro S hS
    have e : 2 * π / l * S * b / 2 = π * (S / (l / b)) := by
      field_simp
    have h1 : S / (l / b) < 1 := (div_lt_one (by positivity)).2 hS.2
    rw [e]
    rcases (div_nonneg hS.1 (div_pos hl hb).le).eq_or_lt with h | h
    · rw [← h, mul_zero, Real.sinc_zero]
      exact one_ne_zero
    · have hx : 0 < π * (S / (l / b)) := mul_pos Real.pi_pos h
      rw [Real.sinc_of_ne_zero hx.ne']
      exact (div_pos (Real.sin_pos_of_pos_of_lt_pi hx (mul_lt_of_lt_one_right Real.pi_pos h1))
        hx).ne'
  · have e : 2 * π / l * (l / b) * b / 2 = π := by
      field_simp
    rw [e, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div]

/-! ### Several equal openings -/

theorem integrableOn_phase {Ω : Set (Fin 2 → ℝ)} (hb : Bornology.IsBounded Ω) (q : Fin 2 → ℝ) :
    IntegrableOn (fun y : Fin 2 → ℝ => exp (-(I * (q ⬝ᵥ y : ℝ)))) Ω :=
  ((by unfold dotProduct; fun_prop : Continuous fun y : Fin 2 → ℝ =>
    exp (-(I * (q ⬝ᵥ y : ℝ)))).continuousOn.integrableOn_compact
    hb.isCompact_closure).mono_set subset_closure

/-- **Several equal openings**: the pattern is that of one times `∑ e^{-i q·c_j}`, the sum over
their positions `c_j`. -/
theorem openingPattern_iUnion {ι : Type*} [Fintype ι] {Ω : Set (Fin 2 → ℝ)}
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) (c : ι → Fin 2 → ℝ)
    (hd : Pairwise (Function.onFun Disjoint fun j => (fun y => y - c j) ⁻¹' Ω))
    (q : Fin 2 → ℝ) :
    openingPattern (⋃ j, (fun y => y - c j) ⁻¹' Ω) q
      = (∑ j, exp (-(I * (q ⬝ᵥ c j : ℝ)))) * openingPattern Ω q := by
  have hm : ∀ j, MeasurableSet ((fun y => y - c j) ⁻¹' Ω) := fun j =>
    (measurable_id.sub_const (c j)) hΩ
  have hbj : ∀ j, Bornology.IsBounded ((fun y => y - c j) ⁻¹' Ω) := by
    intro j
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨M + ‖c j‖, fun y hy => ?_⟩
    have h := norm_add_le (y - c j) (c j)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (hM _ hy) le_rfl)
  rw [openingPattern, integral_iUnion_fintype hm hd fun j => integrableOn_phase (hbj j) q,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [openingPattern, ← integral_indicator (hm j), ← integral_indicator hΩ,
    ← integral_const_mul, ← integral_sub_right_eq_self
      (fun y => exp (-(I * (q ⬝ᵥ c j : ℝ))) * Ω.indicator
        (fun y => exp (-(I * (q ⬝ᵥ y : ℝ)))) y) (c j)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y - c j ∈ Ω
  · simp only [indicator_of_mem (show y ∈ (fun y => y - c j) ⁻¹' Ω from hy),
      indicator_of_mem hy]
    rw [← exp_add, dotProduct_sub]
    push_cast
    ring_nf
  · simp only [indicator_of_notMem (show y ∉ (fun y => y - c j) ⁻¹' Ω from hy),
      indicator_of_notMem hy, mul_zero]

/-- **A grating of `N` equal openings** at the distance `a`: the pattern of one opening times the
sum of the grating. -/
theorem normSq_openingPattern_grating {N : ℕ} {Ω : Set (Fin 2 → ℝ)} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (a : Fin 2 → ℝ)
    (hd : Pairwise (Function.onFun Disjoint
      fun n : Fin N => (fun y => y - (n : ℝ) • a) ⁻¹' Ω))
    (q : Fin 2 → ℝ) :
    normSq (openingPattern (⋃ n : Fin N, (fun y => y - (n : ℝ) • a) ⁻¹' Ω) q)
      = normSq (gratingSum N (q ⬝ᵥ a)) * normSq (openingPattern Ω q) := by
  have h : ∑ n : Fin N, exp (-(I * (q ⬝ᵥ ((n : ℝ) • a) : ℝ)))
      = (starRingEnd ℂ) (gratingSum N (q ⬝ᵥ a)) := by
    rw [gratingSum, map_sum, ← Fin.sum_univ_eq_sum_range
      fun n : ℕ => (starRingEnd ℂ) (exp (I * (n * (q ⬝ᵥ a) : ℝ)))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← exp_conj, map_mul, conj_I, conj_ofReal, dotProduct_smul, smul_eq_mul]
    push_cast
    ring_nf
  rw [openingPattern_iUnion hΩ hb _ hd, h, normSq_mul, normSq_conj]

end PhysicsMath.Optics.Diffraction
