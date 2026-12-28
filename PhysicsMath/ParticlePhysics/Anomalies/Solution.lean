module

public import PhysicsMath.ParticlePhysics.Anomalies.Representation

/-!
# Anomaly cancellation in one generation

For the representation of one generation with unknown hypercharges, the postulate
`IsAnomalyFree` holds exactly if the hypercharges satisfy four polynomial equations. The traces of
`su(N)³` cancel between `Q`, `u^c` and `d^c`, and those of `su(2)³` vanish doublet by doublet. The
equations are solved for every number of colours `N ≥ 2`.

## Physical assumptions
`IsAnomalyFree`.

## Main results
- `isAnomalyFree_nuRep_iff_equations`: the four equations
- `isAnomalyFree_smRep_iff`, `isAnomalyFree_smRep_three_iff`: all solutions without `ν^c`; up to
  the common factor `y_q` and the exchange of `u^c` and `d^c` they are those of nature, apart from
  the second family `y_q = y_l = y_e = 0`, `y_d = -y_u`
- `isAnomalyFree_nuRep_iff`: all solutions with `ν^c`
- `isAnomalyFree_bMinusL`: with `ν^c` the difference of baryon and lepton number can be added to the
  hypercharge

## What is not covered
More than one generation: the postulate then constrains only the sum over the generations, and
further solutions exist that treat the generations differently.

## References
- C. Q. Geng, R. E. Marshak, *Uniqueness of quark and lepton representations in the standard model
  from the anomalies viewpoint*, Phys. Rev. D 39, 693 (1989)
- J. A. Minahan, P. Ramond, R. C. Warner, *Comment on anomaly cancellation in the standard model*,
  Phys. Rev. D 41, 715 (1990)
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.GaugeTheory.YangMills

namespace PhysicsMath.ParticlePhysics.Anomalies

variable {N : ℕ} {h : Hypercharges} {ν : ℝ}

/-- The equations for the cancellation of the gauge anomalies, with `ν^c` of hypercharge `ν`. -/
structure GaugeAnomalyEquations (N : ℕ) (h : Hypercharges) (ν : ℝ) : Prop where
  /-- `su(N)² u(1)`. -/
  colour : 2 * h.q + h.u + h.d = 0
  /-- `su(2)² u(1)`. -/
  weak : N * h.q + h.l = 0
  /-- `u(1)³`. -/
  cubic : 2 * N * h.q ^ 3 + N * h.u ^ 3 + N * h.d ^ 3 + 2 * h.l ^ 3 + h.e ^ 3 + ν ^ 3 = 0

/-- The sum of all hypercharges, the coefficient of the mixed anomaly with gravity. -/
def hyperchargeSum (N : ℕ) (h : Hypercharges) (ν : ℝ) : ℝ :=
  2 * N * h.q + N * h.u + N * h.d + 2 * h.l + h.e + ν

/-- The element `i (e_i - e_j)` of `su(N)` has `tr A² = -2`. -/
private theorem exists_specialUnitary_trace_sq (hN : 2 ≤ N) :
    ∃ A ∈ (specialUnitaryAlgebra N).carrier, trace (A ^ 2) = -2 := by
  set i : Fin N := ⟨0, by lia⟩
  set j : Fin N := ⟨1, by lia⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  refine ⟨diagonal (Pi.single i I - Pi.single j I), mem_specialUnitaryAlgebra.2 ⟨?_, ?_⟩, ?_⟩
  · have hs : star (Pi.single i I - Pi.single j I : Fin N → ℂ)
        = -(Pi.single i I - Pi.single j I) := by
      rw [star_sub, ← Pi.single_star, ← Pi.single_star, star_def, conj_I, Pi.single_neg,
        Pi.single_neg]
      abel
    rw [star_eq_conjTranspose, diagonal_conjTranspose, hs, diagonal_neg]
    rfl
  · rw [trace_diagonal]
    simp
  · have hsq : ∀ k, (Pi.single i I - Pi.single j I : Fin N → ℂ) k
          * (Pi.single i I - Pi.single j I : Fin N → ℂ) k
        = (Pi.single i (-1) + Pi.single j (-1) : Fin N → ℂ) k := by
      intro k
      rcases eq_or_ne k i with rfl | hi
      · simp [hij]
      rcases eq_or_ne k j with rfl | hj
      · simp [hij.symm]
      simp [hi, hj]
    rw [pow_two, diagonal_mul_diagonal, trace_diagonal]
    simp only [hsq, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ite_true]
    norm_num

/-- The gauge anomaly of the representation vanishes exactly if the hypercharges satisfy the three
equations. -/
theorem cubic_nuRep_iff (hN : 2 ≤ N) :
    (∀ X, trace (nuRep N h ν X ^ 3) = 0) ↔ GaugeAnomalyEquations N h ν := by
  have key : ∀ X : GaugeLie N, trace (nuRep N h ν X ^ 3)
      = 3 * (I * abelian X) * ((2 * h.q + h.u + h.d : ℝ) * trace (colour X ^ 2)
          + (N * h.q + h.l : ℝ) * trace (weak X ^ 2))
        + (I * abelian X) ^ 3 * (2 * N * h.q ^ 3 + N * h.u ^ 3 + N * h.d ^ 3 + 2 * h.l ^ 3
          + h.e ^ 3 + ν ^ 3 : ℝ) := by
    intro X
    rw [trace_nuRep_pow_three, trace_smRep_pow_three]
    push_cast
    ring
  constructor
  · intro H
    have hcubic : 2 * N * h.q ^ 3 + N * h.u ^ 3 + N * h.d ^ 3 + 2 * h.l ^ 3 + h.e ^ 3 + ν ^ 3
        = 0 := by
      have h1 := (key (0, 0, 1)).symm.trans (H _)
      have hc : colour (N := N) (0, 0, 1) = 0 := rfl
      have hw : weak (N := N) (0, 0, 1) = 0 := rfl
      have ha : abelian (N := N) (0, 0, 1) = 1 := rfl
      rw [hc, hw, ha, zero_pow two_ne_zero, zero_pow two_ne_zero, trace_zero, trace_zero,
        mul_zero, mul_zero, add_zero, mul_zero, zero_add, ofReal_one, mul_one] at h1
      exact ofReal_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 3 I_ne_zero))
    have h3I : (3 : ℂ) * I ≠ 0 := mul_ne_zero three_ne_zero I_ne_zero
    refine ⟨?_, ?_, hcubic⟩
    · obtain ⟨A, hA, htr⟩ := exists_specialUnitary_trace_sq hN
      have h1 := (key (⟨A, hA⟩, 0, 1)).symm.trans (H _)
      have hc : colour (N := N) (⟨A, hA⟩, 0, 1) = A := rfl
      have hw : weak (N := N) (⟨A, hA⟩, 0, 1) = 0 := rfl
      have ha : abelian (N := N) (⟨A, hA⟩, 0, 1) = 1 := rfl
      rw [hc, hw, ha, htr, hcubic, zero_pow two_ne_zero, trace_zero, mul_zero, add_zero,
        ofReal_zero, mul_zero, add_zero, ofReal_one, mul_one] at h1
      exact ofReal_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h3I)).resolve_right
        (neg_ne_zero.2 two_ne_zero))
    · obtain ⟨B, hB, htr⟩ := exists_specialUnitary_trace_sq (N := 2) le_rfl
      have h1 := (key (0, ⟨B, hB⟩, 1)).symm.trans (H _)
      have hc : colour (N := N) (0, ⟨B, hB⟩, 1) = 0 := rfl
      have hw : weak (N := N) (0, ⟨B, hB⟩, 1) = B := rfl
      have ha : abelian (N := N) (0, ⟨B, hB⟩, 1) = 1 := rfl
      rw [hc, hw, ha, htr, hcubic, zero_pow two_ne_zero, trace_zero, mul_zero, zero_add,
        ofReal_zero, mul_zero, add_zero, ofReal_one, mul_one] at h1
      exact ofReal_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h3I)).resolve_right
        (neg_ne_zero.2 two_ne_zero))
  · intro H X
    rw [key, H.colour, H.weak, H.cubic, ofReal_zero, zero_mul, zero_mul, add_zero, mul_zero,
      mul_zero, add_zero]

/-- The mixed anomaly with gravity vanishes exactly if the hypercharges add up to zero. -/
theorem gravitational_nuRep_iff :
    (∀ X, trace (nuRep N h ν X) = 0) ↔ hyperchargeSum N h ν = 0 := by
  have key : ∀ X : GaugeLie N, trace (nuRep N h ν X)
      = I * abelian X * (hyperchargeSum N h ν : ℝ) := by
    intro X
    rw [trace_nuRep, trace_smRep, hyperchargeSum]
    push_cast
    ring
  constructor
  · intro H
    have h1 := (key (0, 0, 1)).symm.trans (H _)
    have ha : abelian (N := N) (0, 0, 1) = 1 := rfl
    rw [ha, ofReal_one, mul_one] at h1
    exact ofReal_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left I_ne_zero)
  · intro H X
    rw [key, H, ofReal_zero, mul_zero]

/-- Anomaly freedom as equations for the hypercharges. -/
theorem isAnomalyFree_nuRep_iff_equations (hN : 2 ≤ N) :
    IsAnomalyFree (nuRep N h ν) ↔ GaugeAnomalyEquations N h ν ∧ hyperchargeSum N h ν = 0 := by
  rw [← cubic_nuRep_iff hN, ← gravitational_nuRep_iff]
  exact ⟨fun H => ⟨H.cubic, H.gravitational⟩, fun H => ⟨H.1, H.2⟩⟩

/-- The solutions of the four equations. -/
theorem anomalyEquations_iff (hN : N ≠ 0) :
    GaugeAnomalyEquations N h ν ∧ hyperchargeSum N h ν = 0 ↔
      h.l = -(N * h.q) ∧ h.e = 2 * N * h.q - ν ∧ h.d = -(2 * h.q) - h.u ∧
        (h.q = 0 ∨ h.u = -((N + 1) * h.q) + ν ∨ h.u = (N - 1) * h.q - ν) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have factor : h.l = -(N * h.q) → h.e = 2 * N * h.q - ν → h.d = -(2 * h.q) - h.u →
      2 * N * h.q ^ 3 + N * h.u ^ 3 + N * h.d ^ 3 + 2 * h.l ^ 3 + h.e ^ 3 + ν ^ 3
        = -(6 * N) * (h.q * ((h.u - (-((N + 1) * h.q) + ν)) * (h.u - ((N - 1) * h.q - ν)))) := by
    intro hl he hd
    rw [hl, he, hd]
    ring
  have hfac : (-(6 * N) : ℝ) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by norm_num) hN')
  constructor
  · rintro ⟨⟨hc, hw, h3⟩, hg⟩
    have hl : h.l = -(N * h.q) := by linear_combination hw
    have hd : h.d = -(2 * h.q) - h.u := by linear_combination hc
    have he : h.e = 2 * N * h.q - ν := by
      rw [hyperchargeSum, hl, hd] at hg
      linear_combination hg
    refine ⟨hl, he, hd, ?_⟩
    rw [factor hl he hd] at h3
    simpa only [mul_eq_zero, hfac, false_or, sub_eq_zero] using h3
  · rintro ⟨hl, he, hd, hq⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hd]
      ring
    · rw [hl]
      ring
    · rw [factor hl he hd]
      simp only [mul_eq_zero, sub_eq_zero]
      exact Or.inr hq
    · rw [hyperchargeSum, hl, he, hd]
      ring

/-- **Anomaly cancellation with a right-handed neutrino**: all solutions. -/
theorem isAnomalyFree_nuRep_iff (hN : 2 ≤ N) :
    IsAnomalyFree (nuRep N h ν) ↔
      h.l = -(N * h.q) ∧ h.e = 2 * N * h.q - ν ∧ h.d = -(2 * h.q) - h.u ∧
        (h.q = 0 ∨ h.u = -((N + 1) * h.q) + ν ∨ h.u = (N - 1) * h.q - ν) := by
  rw [isAnomalyFree_nuRep_iff_equations hN, anomalyEquations_iff (by lia)]

/-- A `ν^c` without hypercharge does not contribute to any trace. -/
theorem isAnomalyFree_smRep_iff_nuRep :
    IsAnomalyFree (smRep N h) ↔ IsAnomalyFree (nuRep N h 0) := by
  have h3 : ∀ X, trace (nuRep N h 0 X ^ 3) = trace (smRep N h X ^ 3) := fun X => by
    rw [trace_nuRep_pow_three, ofReal_zero, zero_pow three_ne_zero, mul_zero, add_zero]
  have h1 : ∀ X, trace (nuRep N h 0 X) = trace (smRep N h X) := fun X => by
    rw [trace_nuRep, ofReal_zero, mul_zero, add_zero]
  exact ⟨fun H => ⟨fun X => (h3 X).trans (H.cubic X), fun X => (h1 X).trans (H.gravitational X)⟩,
    fun H => ⟨fun X => (h3 X).symm.trans (H.cubic X),
      fun X => (h1 X).symm.trans (H.gravitational X)⟩⟩

/-- **Anomaly cancellation** in one generation: all solutions for `N ≥ 2` colours. -/
theorem isAnomalyFree_smRep_iff (hN : 2 ≤ N) :
    IsAnomalyFree (smRep N h) ↔
      h.l = -(N * h.q) ∧ h.e = 2 * N * h.q ∧ h.d = -(2 * h.q) - h.u ∧
        (h.q = 0 ∨ h.u = -((N + 1) * h.q) ∨ h.u = (N - 1) * h.q) := by
  rw [isAnomalyFree_smRep_iff_nuRep, isAnomalyFree_nuRep_iff hN]
  simp only [sub_zero, add_zero]

/-- Anomaly freedom of one generation with three colours as four equations. -/
theorem isAnomalyFree_smRep_three_iff_equations :
    IsAnomalyFree (smRep 3 h) ↔
      2 * h.q + h.u + h.d = 0 ∧ 3 * h.q + h.l = 0 ∧
        6 * h.q + 3 * h.u + 3 * h.d + 2 * h.l + h.e = 0 ∧
        6 * h.q ^ 3 + 3 * h.u ^ 3 + 3 * h.d ^ 3 + 2 * h.l ^ 3 + h.e ^ 3 = 0 := by
  rw [isAnomalyFree_smRep_iff_nuRep, isAnomalyFree_nuRep_iff_equations (by norm_num)]
  have hs : hyperchargeSum 3 h 0 = 6 * h.q + 3 * h.u + 3 * h.d + 2 * h.l + h.e := by
    rw [hyperchargeSum]
    push_cast
    ring
  have hc : 2 * ((3 : ℕ) : ℝ) * h.q ^ 3 + (3 : ℕ) * h.u ^ 3 + (3 : ℕ) * h.d ^ 3 + 2 * h.l ^ 3
      + h.e ^ 3 + 0 ^ 3 = 6 * h.q ^ 3 + 3 * h.u ^ 3 + 3 * h.d ^ 3 + 2 * h.l ^ 3 + h.e ^ 3 := by
    push_cast
    ring
  have hw : ((3 : ℕ) : ℝ) * h.q + h.l = 3 * h.q + h.l := by push_cast; ring
  rw [hs]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, hw ▸ h2, h4, hc ▸ h3⟩
  · rintro ⟨h1, h2, h4, h3⟩
    exact ⟨⟨h1, hw.trans h2, hc.trans h3⟩, h4⟩

/-- **Anomaly cancellation** with three colours: either the hypercharges of the quark doublet and
of the leptons vanish, or all are fixed by `y_q` up to the exchange of `u^c` and `d^c`. -/
theorem isAnomalyFree_smRep_three_iff :
    IsAnomalyFree (smRep 3 h) ↔
      (h.q = 0 ∧ h.l = 0 ∧ h.e = 0 ∧ h.d = -h.u) ∨
        (h.l = -3 * h.q ∧ h.e = 6 * h.q ∧
          ((h.u = -4 * h.q ∧ h.d = 2 * h.q) ∨ (h.u = 2 * h.q ∧ h.d = -4 * h.q))) := by
  rw [isAnomalyFree_smRep_iff (by norm_num)]
  have h4 : -((((3 : ℕ) : ℝ) + 1) * h.q) = -4 * h.q := by push_cast; ring
  have h2 : (((3 : ℕ) : ℝ) - 1) * h.q = 2 * h.q := by push_cast; ring
  have h3 : -(((3 : ℕ) : ℝ) * h.q) = -3 * h.q := by push_cast; ring
  have h6 : 2 * ((3 : ℕ) : ℝ) * h.q = 6 * h.q := by push_cast; ring
  rw [h4, h2, h3, h6]
  constructor
  · rintro ⟨hl, he, hd, hq | hu | hu⟩
    · refine Or.inl ⟨hq, ?_, ?_, ?_⟩
      · rw [hl, hq, mul_zero]
      · rw [he, hq, mul_zero]
      · rw [hd, hq, mul_zero, neg_zero, zero_sub]
    · exact Or.inr ⟨hl, he, Or.inl ⟨hu, by rw [hd, hu]; ring⟩⟩
    · exact Or.inr ⟨hl, he, Or.inr ⟨hu, by rw [hd, hu]; ring⟩⟩
  · rintro (⟨hq, hl, he, hd⟩ | ⟨hl, he, ⟨hu, hd⟩ | ⟨hu, hd⟩⟩)
    · refine ⟨?_, ?_, ?_, Or.inl hq⟩
      · rw [hl, hq, mul_zero]
      · rw [he, hq, mul_zero]
      · rw [hd, hq, mul_zero, neg_zero, zero_sub]
    · exact ⟨hl, he, by rw [hd, hu]; ring, Or.inr (Or.inl hu)⟩
    · exact ⟨hl, he, by rw [hd, hu]; ring, Or.inr (Or.inr hu)⟩

/-- The hypercharges of nature, up to the unit `y_q`: with `y_q = 1/(2N)` they are those of the
Standard Model. -/
def smHypercharges (N : ℕ) (q : ℝ) : Hypercharges :=
  ⟨q, -((N + 1) * q), (N - 1) * q, -(N * q), 2 * N * q⟩

/-- The hypercharges of nature plus `ε` times the difference of baryon and lepton number. -/
noncomputable def shiftedBMinusL (N : ℕ) (q ε : ℝ) : Hypercharges :=
  ⟨q + ε / N, -((N + 1) * q) - ε / N, (N - 1) * q - ε / N, -(N * q) - ε, 2 * N * q + ε⟩

/-- **The freedom left by a right-handed neutrino**: `B - L` can be added to the hypercharge. -/
theorem isAnomalyFree_bMinusL (hN : 2 ≤ N) (q ε : ℝ) :
    IsAnomalyFree (nuRep N (shiftedBMinusL N q ε) ε) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  rw [isAnomalyFree_nuRep_iff hN]
  simp only [shiftedBMinusL]
  refine ⟨?_, ?_, ?_, Or.inr (Or.inl ?_)⟩ <;> field_simp <;> ring

end PhysicsMath.ParticlePhysics.Anomalies
