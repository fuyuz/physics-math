module

public import PhysicsMath.CondensedMatter.ChernInsulators.Examples.QiWuZhang
public import PhysicsMath.CondensedMatter.WeylSemimetals.BerryCharge

/-!
# A lattice model with two Weyl points

`d(k) = (sin k₀, sin k₁, 2 + cos κ - cos k₀ - cos k₁ - cos k₂)` on a cubic lattice, with
`0 < κ < π`, where `k = (k₀, k₁, k₂)`. In a slice `k₂ = const` it is the Qi–Wu–Zhang model with the
mass `m(k₂) = 2 + cos κ - cos k₂ > 0`. The bands touch at `(0, 0, ±κ)` only, with the chiralities
`±1`. The Chern number of the lower band of the slice is `1` between the nodes and `0` outside:
it changes by `-χ` when `k₂` passes a node, as the flux of the monopole requires.

## Physical assumptions
Non-interacting electrons with two orbitals per site of a cubic lattice. The Hamiltonian is an
input.

## Main definitions
- `TwoNodes.d κ`, `TwoNodes.mass κ`

## Main results
- `TwoNodes.d_eq_zero_iff`: the nodes
- `TwoNodes.chirality_plus`, `TwoNodes.chirality_minus`
- `TwoNodes.chernNumber_slice_of_abs_lt`, `TwoNodes.chernNumber_slice_of_lt_abs`
- `TwoNodes.integral_bandCurvature_slice`: `∫∫ Ω₂ = -2π C`
- `TwoNodes.integral_bandCurvature_sub`: the flux changes by `2πχ` across a node

## References
- N. P. Armitage, E. J. Mele, A. Vishwanath, *Weyl and Dirac semimetals in three-dimensional
  solids*, Rev. Mod. Phys. **90**, 015001 (2018)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals.TwoNodes

open Matrix Complex MeasureTheory
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open scoped Real

/-- `d(k) = (sin k₀, sin k₁, 2 + cos κ - cos k₀ - cos k₁ - cos k₂)`. -/
noncomputable def d (κ : ℝ) (k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.sin (k 0), Real.sin (k 1),
    2 + Real.cos κ - Real.cos (k 0) - Real.cos (k 1) - Real.cos (k 2)]

/-- The mass `m(k₂) = 2 + cos κ - cos k₂` of the Qi–Wu–Zhang model in the slice `k₂`. -/
noncomputable def mass (κ z : ℝ) : ℝ := 2 + Real.cos κ - Real.cos z

theorem slicePoint_two (z : ℝ) (x : ℝ × ℝ) : slicePoint 2 z x = ![x.1, x.2, z] := by
  funext i
  fin_cases i <;> simp [slicePoint, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]

/-- **The slices are Qi–Wu–Zhang models.** -/
theorem d_slicePoint (κ z : ℝ) :
    (fun x => d κ (slicePoint 2 z x)) = QiWuZhang.d (mass κ z) := by
  funext x i
  rw [slicePoint_two]
  fin_cases i <;> simp [d, QiWuZhang.d, mass]
  ring

theorem contDiff_d (κ : ℝ) : ContDiff ℝ 2 (d κ) := by
  have h : ∀ j : Fin 3, ContDiff ℝ 2 fun k : Fin 3 → ℝ => k j := fun j =>
    contDiff_pi.1 contDiff_id j
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact Real.contDiff_sin.comp (h 0)
  · exact Real.contDiff_sin.comp (h 1)
  · exact ((contDiff_const.sub (Real.contDiff_cos.comp (h 0))).sub
      (Real.contDiff_cos.comp (h 1))).sub (Real.contDiff_cos.comp (h 2))

theorem isBoxPeriodic_d (κ : ℝ) : IsBoxPeriodic (fun _ => 2 * π) (d κ) := by
  intro i k
  have hs : ∀ j, Real.sin ((k + Pi.single i (2 * π) : Fin 3 → ℝ) j) = Real.sin (k j)
      ∧ Real.cos ((k + Pi.single i (2 * π) : Fin 3 → ℝ) j) = Real.cos (k j) := by
    intro j
    rcases eq_or_ne j i with rfl | h
    · simp [Real.sin_add_two_pi, Real.cos_add_two_pi]
    · simp [h]
  simp only [d, (hs _).1, (hs _).2]

theorem mass_pos {κ : ℝ} (h0 : 0 < κ) (hπ : κ < π) (z : ℝ) : 0 < mass κ z := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
  rw [Real.cos_pi] at h
  have h' := Real.cos_le_one z
  rw [mass]
  linarith

/-! ### The nodes -/

/-- **The bands touch exactly at `(0, 0, ±κ)`** modulo `2π`. -/
theorem d_eq_zero_iff {κ : ℝ} (h0 : 0 < κ) (hπ : κ < π) (k : Fin 3 → ℝ) :
    d κ k = 0 ↔ Real.cos (k 0) = 1 ∧ Real.cos (k 1) = 1 ∧ Real.cos (k 2) = Real.cos κ := by
  have hκ : -1 < Real.cos κ := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    rwa [Real.cos_pi] at h
  have hsin : ∀ x, Real.sin x = 0 → Real.cos x = 1 ∨ Real.cos x = -1 := fun x hx => by
    have h := Real.sin_sq_add_cos_sq x
    rw [hx] at h
    exact sq_eq_one_iff.1 (by linear_combination h)
  have hcos : ∀ x, Real.cos x = 1 → Real.sin x = 0 := fun x hx => by
    have h := Real.sin_sq_add_cos_sq x
    rw [hx] at h
    exact (pow_eq_zero_iff two_ne_zero).1 (by linear_combination h)
  constructor
  · intro h
    have e0 : Real.sin (k 0) = 0 := congrFun h 0
    have e1 : Real.sin (k 1) = 0 := congrFun h 1
    have e2 : 2 + Real.cos κ - Real.cos (k 0) - Real.cos (k 1) - Real.cos (k 2) = 0 :=
      congrFun h 2
    have h2 := Real.cos_le_one (k 2)
    rcases hsin _ e0 with a | a <;> rcases hsin _ e1 with b | b <;> rw [a, b] at e2
    · exact ⟨a, b, by linear_combination -e2⟩
    all_goals exact absurd h2 (by linarith)
  · rintro ⟨a, b, c⟩
    funext i
    fin_cases i
    · exact hcos _ a
    · exact hcos _ b
    · change 2 + Real.cos κ - Real.cos (k 0) - Real.cos (k 1) - Real.cos (k 2) = 0
      rw [a, b, c]
      ring

/-- The Jacobian determinant is `cos k₀ cos k₁ sin k₂`. -/
theorem det_fderiv_d (κ : ℝ) (k : Fin 3 → ℝ) :
    (fderiv ℝ (d κ) k).det = Real.cos (k 0) * Real.cos (k 1) * Real.sin (k 2) := by
  rw [det_fderiv_eq_det_partialDeriv ((contDiff_d κ).differentiable two_ne_zero k),
    det_fin_three]
  have h : ∀ j : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ => x j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) k := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt
  have h0 : ∀ j, partialDeriv j (fun x => d κ x 0) k
      = Real.cos (k 0) * (Pi.single j 1 : Fin 3 → ℝ) 0 := by
    intro j
    change fderiv ℝ (fun x : Fin 3 → ℝ => Real.sin (x 0)) k (Pi.single j 1) = _
    rw [(h 0).sin.fderiv]
    rfl
  have h1 : ∀ j, partialDeriv j (fun x => d κ x 1) k
      = Real.cos (k 1) * (Pi.single j 1 : Fin 3 → ℝ) 1 := by
    intro j
    change fderiv ℝ (fun x : Fin 3 → ℝ => Real.sin (x 1)) k (Pi.single j 1) = _
    rw [(h 1).sin.fderiv]
    rfl
  have h2 : ∀ j, partialDeriv j (fun x => d κ x 2) k
      = Real.sin (k 0) * (Pi.single j 1 : Fin 3 → ℝ) 0
        + Real.sin (k 1) * (Pi.single j 1 : Fin 3 → ℝ) 1
        + Real.sin (k 2) * (Pi.single j 1 : Fin 3 → ℝ) 2 := by
    intro j
    change fderiv ℝ (fun x : Fin 3 → ℝ => 2 + Real.cos κ - Real.cos (x 0) - Real.cos (x 1)
      - Real.cos (x 2)) k (Pi.single j 1) = _
    have e : HasFDerivAt (fun x : Fin 3 → ℝ => 2 + Real.cos κ - Real.cos (x 0) - Real.cos (x 1)
        - Real.cos (x 2)) _ k :=
      (((h 0).cos.const_sub (2 + Real.cos κ)).sub (h 1).cos).sub (h 2).cos
    rw [e.fderiv]
    simp only [_root_.sub_apply, _root_.neg_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  simp only [of_apply, h0, h1, h2, Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq,
    Fin.reduceEq, not_false_eq_true]
  ring

/-- The node at `k₂ = κ` has the chirality `1`. -/
theorem chirality_plus {κ : ℝ} (h0 : 0 < κ) (hπ : κ < π) : chirality (d κ) ![0, 0, κ] = 1 := by
  rw [chirality, det_fderiv_d]
  simp [sign_pos (Real.sin_pos_of_pos_of_lt_pi h0 hπ)]

/-- The node at `k₂ = -κ` has the chirality `-1`. -/
theorem chirality_minus {κ : ℝ} (h0 : 0 < κ) (hπ : κ < π) :
    chirality (d κ) ![0, 0, -κ] = -1 := by
  have h : -Real.sin κ < 0 := neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi h0 hπ)
  rw [chirality, det_fderiv_d]
  simp [sign_neg h]

/-- All band touchings of the model are Weyl points. -/
theorem isWeylPoint {κ : ℝ} (h0 : 0 < κ) (hπ : κ < π) {k : Fin 3 → ℝ} (h : d κ k = 0) :
    IsWeylPoint (d κ) k := by
  refine ⟨h, ?_⟩
  obtain ⟨a, b, c⟩ := (d_eq_zero_iff h0 hπ k).1 h
  rw [det_fderiv_d, a, b, one_mul, one_mul]
  intro hs
  have h1 := Real.sin_sq_add_cos_sq (k 2)
  rw [hs, c, ← Real.sin_sq_add_cos_sq κ, zero_pow two_ne_zero, zero_add] at h1
  have h2 := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  exact (pow_pos h2 2).ne' (by linear_combination -h1)

/-! ### The Chern numbers of the slices -/

theorem isGappedTwoBand_slice {κ z : ℝ} (h0 : 0 < κ) (hπ : κ < π)
    (hz : Real.cos z ≠ Real.cos κ) : IsGappedTwoBand (QiWuZhang.d (mass κ z)) := by
  have hm := mass_pos h0 hπ z
  refine QiWuZhang.isGapped (by linarith) hm.ne' fun h => hz ?_
  rw [mass] at h
  linear_combination -h

/-- `C = 1` in the slices with `cos k₂ > cos κ`. -/
theorem chernNumber_slice_of_cos_lt {κ z : ℝ} (h0 : 0 < κ) (hπ : κ < π)
    (hz : Real.cos κ < Real.cos z) : chernNumber (lowerBand (QiWuZhang.d (mass κ z))) = 1 :=
  QiWuZhang.chernNumber_of_pos_of_lt_two (mass_pos h0 hπ z) (by rw [mass]; linarith)

/-- `C = 0` in the slices with `cos k₂ < cos κ`. -/
theorem chernNumber_slice_of_lt_cos {κ z : ℝ} (hz : Real.cos z < Real.cos κ) :
    chernNumber (lowerBand (QiWuZhang.d (mass κ z))) = 0 :=
  QiWuZhang.chernNumber_of_two_lt (by rw [mass]; linarith)

/-- **`C = 1` between the nodes**, `|k₂| < κ`. -/
theorem chernNumber_slice_of_abs_lt {κ z : ℝ} (h0 : 0 < κ) (hπ : κ < π) (hz : |z| < κ) :
    chernNumber (lowerBand (QiWuZhang.d (mass κ z))) = 1 := by
  refine chernNumber_slice_of_cos_lt h0 hπ ?_
  rw [← Real.cos_abs z]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ.le hz

/-- **`C = 0` outside**, `κ < |k₂| ≤ π`. -/
theorem chernNumber_slice_of_lt_abs {κ z : ℝ} (h0 : 0 < κ) (hz : κ < |z|) (hzπ : |z| ≤ π) :
    chernNumber (lowerBand (QiWuZhang.d (mass κ z))) = 0 := by
  refine chernNumber_slice_of_lt_cos ?_
  rw [← Real.cos_abs z]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le hzπ hz

/-- **The flux of the curvature through a slice** is `-2π` times its Chern number. -/
theorem integral_bandCurvature_slice {κ z : ℝ} (h0 : 0 < κ) (hπ : κ < π)
    (hz : Real.cos z ≠ Real.cos κ) :
    ((∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, bandCurvature (d κ) ![x, y, z] 2 : ℝ) : ℂ)
      = -(2 * π) * chernNumber (lowerBand (QiWuZhang.d (mass κ z))) := by
  have hg := isGappedTwoBand_slice h0 hπ hz
  have h : ∀ x y : ℝ, (bandCurvature (d κ) ![x, y, z] 2 : ℂ)
      = I * berryCurvature (lowerBand (QiWuZhang.d (mass κ z))) (x, y) := by
    intro x y
    have h := ofReal_bandCurvature_eq_berryCurvature (d := d κ) 2 z (x, y)
      ((contDiff_d κ).differentiable two_ne_zero _) (by
        rw [congrFun (d_slicePoint κ z) (x, y)]
        exact hg.ne_zero _)
    rwa [d_slicePoint, slicePoint_two] at h
  simp only [← intervalIntegral.integral_ofReal, h, intervalIntegral.integral_const_mul]
  rw [chernNumber_eq_integral]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI := I_ne_zero
  field_simp
  rw [I_sq]
  ring

/-- **The flux changes by `2πχ` across a node**: between a slice just above the node `+κ` and one
just below it, the box around the node has the outward flux `2π`. -/
theorem integral_bandCurvature_sub {κ z₁ z₂ : ℝ} (h0 : 0 < κ) (hπ : κ < π)
    (h₁ : Real.cos κ < Real.cos z₁) (h₂ : Real.cos z₂ < Real.cos κ) :
    (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, bandCurvature (d κ) ![x, y, z₂] 2)
      - (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, bandCurvature (d κ) ![x, y, z₁] 2)
      = 2 * π * chirality (d κ) ![0, 0, κ] := by
  refine ofReal_injective ?_
  rw [ofReal_sub, integral_bandCurvature_slice h0 hπ h₂.ne,
    integral_bandCurvature_slice h0 hπ h₁.ne', chernNumber_slice_of_cos_lt h0 hπ h₁,
    chernNumber_slice_of_lt_cos h₂, chirality_plus h0 hπ]
  push_cast
  ring

end PhysicsMath.CondensedMatter.WeylSemimetals.TwoNodes
