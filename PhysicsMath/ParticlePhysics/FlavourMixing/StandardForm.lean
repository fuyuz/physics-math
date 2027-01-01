module

public import PhysicsMath.Mathematics.SpecialUnitaryThree
public import PhysicsMath.ParticlePhysics.FlavourMixing.KMMatrix
public import PhysicsMath.ParticlePhysics.FlavourMixing.Rephasing

/-!
# The standard form of a unitary `3 × 3` matrix

Every unitary `3 × 3` matrix is, up to the phases of the states, the matrix with three angles in
`[0, π/2]` and one phase. So the mixing of three generations of quarks is described by at most four
parameters, and the Jarlskog invariant `J` vanishes exactly if the mixing matrix can be made real.

## Physical assumptions
None beyond the model: a unitary mixing matrix.

## Main results
- `exists_rephase_eq_kmMatrix`: the standard form
- `jarlskog_eq_zero_iff_canBeMadeReal`: `J = 0` exactly if some choice of the phases makes the
  matrix real

## Not covered
The uniqueness of the angles and of the phase.

## References
- M. Kobayashi, T. Maskawa, *CP-violation in the renormalizable theory of weak interaction*,
  Prog. Theor. Phys. 49, 652 (1973)
- L.-L. Chau, W.-Y. Keung, *Comments on the parametrization of the Kobayashi–Maskawa matrix*,
  Phys. Rev. Lett. 53, 1802 (1984)
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.FlavourMixing

/-- The entries of the mixing matrix in the standard parametrization. -/
theorem kmMatrix_eq (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) :
    kmMatrix θ₁₂ θ₁₃ θ₂₃ δ =
      !![(Real.cos θ₁₃ : ℂ) * Real.cos θ₁₂, Real.cos θ₁₃ * Real.sin θ₁₂,
          Real.sin θ₁₃ * exp (-(δ * I));
        -(Real.cos θ₂₃ * Real.sin θ₁₂)
            - Real.sin θ₂₃ * Real.sin θ₁₃ * Real.cos θ₁₂ * exp (δ * I),
          Real.cos θ₂₃ * Real.cos θ₁₂
            - Real.sin θ₂₃ * Real.sin θ₁₃ * Real.sin θ₁₂ * exp (δ * I),
          Real.sin θ₂₃ * Real.cos θ₁₃;
        Real.sin θ₂₃ * Real.sin θ₁₂
            - Real.cos θ₂₃ * Real.sin θ₁₃ * Real.cos θ₁₂ * exp (δ * I),
          -(Real.sin θ₂₃ * Real.cos θ₁₂)
            - Real.cos θ₂₃ * Real.sin θ₁₃ * Real.sin θ₁₂ * exp (δ * I),
          Real.cos θ₂₃ * Real.cos θ₁₃] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kmMatrix, rotation12, rotation13, rotation23, Matrix.mul_apply, Fin.sum_univ_three,
      -ofReal_cos, -ofReal_sin] <;> ring

theorem det_kmMatrix (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) : (kmMatrix θ₁₂ θ₁₃ θ₂₃ δ).det = 1 := by
  have h : ∀ θ : ℝ, (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := fun θ => by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have he : exp (δ * I) * exp (-(δ * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h12 : (rotation12 θ₁₂).det = 1 := by
    rw [det_fin_three]
    simp only [rotation12, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val,
      cons_val_fin_one]
    linear_combination h θ₁₂
  have h23 : (rotation23 θ₂₃).det = 1 := by
    rw [det_fin_three]
    simp only [rotation23, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val,
      cons_val_fin_one]
    linear_combination h θ₂₃
  have h13 : (rotation13 θ₁₃ δ).det = 1 := by
    rw [det_fin_three]
    simp only [rotation13, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val,
      cons_val_fin_one]
    linear_combination h θ₁₃ + (Real.sin θ₁₃ : ℂ) ^ 2 * he
  rw [kmMatrix, det_mul, det_mul, h12, h13, h23, mul_one, mul_one]

variable {U : Matrix (Fin 3) (Fin 3) ℂ}

private theorem sum_norm_sq_row (hU : U ∈ unitaryGroup (Fin 3) ℂ) (i : Fin 3) :
    ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 + ‖U i 2‖ ^ 2 = 1 := by
  have h := sum_row_mul_conj hU i i
  rw [Fin.sum_univ_three, ite_eq_left rfl, mul_conj, mul_conj, mul_conj, ← ofReal_add,
    ← ofReal_add, ofReal_eq_one] at h
  simpa only [normSq_eq_norm_sq] using h

private theorem sum_norm_sq_col (hU : U ∈ unitaryGroup (Fin 3) ℂ) (j : Fin 3) :
    ‖U 0 j‖ ^ 2 + ‖U 1 j‖ ^ 2 + ‖U 2 j‖ ^ 2 = 1 := by
  have h := sum_col_conj_mul hU j j
  rw [Fin.sum_univ_three, ite_eq_left rfl, ← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self,
    ← normSq_eq_conj_mul_self, ← ofReal_add, ← ofReal_add, ofReal_eq_one] at h
  simpa only [normSq_eq_norm_sq] using h

private theorem eq_norm_mul_exp (z : ℂ) : z = ‖z‖ * exp (I * arg z) := by
  rw [mul_comm I, norm_mul_exp_arg_mul_I]

private theorem exp_mul_exp_neg_eq (x y z : ℝ) (w : ℂ) (r : ℝ)
    (hw : w = r * exp (I * z)) (h : x + z - y = 0) :
    exp (I * x) * w * exp (-(I * y)) = r := by
  have e : exp (I * x) * exp (I * z) * exp (-(I * y)) = 1 := by
    rw [← exp_add, ← exp_add]
    have : I * x + I * z + -(I * y) = I * ((x + z - y : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, h, ofReal_zero, mul_zero, exp_zero]
  rw [hw]
  linear_combination (r : ℂ) * e

/-- If the entry `02` has the modulus one, the rest of its row and of its column vanishes. -/
private theorem eq_zero_of_norm_eq_one (hU : U ∈ unitaryGroup (Fin 3) ℂ) (h02 : ‖U 0 2‖ = 1) :
    U 0 0 = 0 ∧ U 0 1 = 0 ∧ U 1 2 = 0 ∧ U 2 2 = 0 := by
  have zero : ∀ {x y : ℂ}, ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0 → x = 0 ∧ y = 0 := fun h => by
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
      norm_eq_zero, norm_eq_zero] at h
    exact h
  have hr := sum_norm_sq_row hU 0
  have hc := sum_norm_sq_col hU 2
  rw [h02, one_pow] at hr hc
  obtain ⟨h00, h01⟩ := zero (x := U 0 0) (y := U 0 1) (by linarith)
  obtain ⟨h12, h22⟩ := zero (x := U 1 2) (y := U 2 2) (by linarith)
  exact ⟨h00, h01, h12, h22⟩

/-- Phases that bring such a matrix to `V₀₂ = 1`, `V₁₀ = -sin θ`, `V₁₁ = cos θ`. -/
private theorem exists_rephase_real_middle_row (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (h02 : ‖U 0 2‖ = 1) :
    ∃ a b : Fin 3 → ℝ, ∃ θ ∈ Set.Icc 0 (Real.pi / 2), rephase a b U 0 2 = 1
      ∧ rephase a b U 1 0 = -(Real.sin θ : ℂ) ∧ rephase a b U 1 1 = Real.cos θ := by
  have h1 := sum_norm_sq_row hU 1
  rw [(eq_zero_of_norm_eq_one hU h02).2.2.1, norm_zero, zero_pow two_ne_zero, add_zero] at h1
  obtain ⟨θ, hθ, hc11, hs10⟩ := exists_angle (norm_nonneg (U 1 1)) (norm_nonneg (U 1 0))
    one_pos (by rw [one_pow, ← h1, add_comm])
  rw [one_mul] at hc11 hs10
  set a₀ : ℝ := -arg (U 0 2) with ha₀
  set b₀ : ℝ := arg (U 1 0) + Real.pi with hb₀
  set b₁ : ℝ := arg (U 1 1) with hb₁
  refine ⟨![a₀, 0, 0], ![b₀, b₁, 0], θ, hθ, ?_, ?_, ?_⟩
  · simp only [rephase, of_apply, cons_val_zero, cons_val]
    rw [exp_mul_exp_neg_eq a₀ 0 (arg (U 0 2)) _ _ (eq_norm_mul_exp _)
      (by rw [ha₀, neg_add_cancel, sub_zero]), h02, ofReal_one]
  · have e : rephase ![a₀, 0, 0] ![b₀, b₁, 0] U 1 0 * exp (I * Real.pi) = (‖U 1 0‖ : ℂ) := by
      simp only [rephase, of_apply, cons_val_one, cons_val_zero]
      have e : exp (I * (0 : ℝ)) * exp (I * arg (U 1 0)) * exp (-(I * b₀))
          * exp (I * Real.pi) = 1 := by
        rw [← exp_add, ← exp_add, ← exp_add, ← exp_zero]
        congr 1
        rw [hb₀]
        push_cast
        ring
      have e10 := eq_norm_mul_exp (U 1 0)
      linear_combination (‖U 1 0‖ : ℂ) * e
        + exp (I * (0 : ℝ)) * exp (-(I * b₀)) * exp (I * Real.pi) * e10
    rw [mul_comm I, exp_pi_mul_I, hs10] at e
    linear_combination -e
  · simp only [rephase, of_apply, cons_val_one, cons_val_zero]
    rw [exp_mul_exp_neg_eq 0 b₁ (arg (U 1 1)) _ _ (eq_norm_mul_exp _)
      (by rw [hb₁, zero_add, sub_self]), hc11]

/-- The last row of such a matrix is `(-l cos θ, -l sin θ, 0)` with a phase `l`. -/
private theorem exists_last_row {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V ∈ unitaryGroup (Fin 3) ℂ)
    {θ : ℝ} (v10 : V 1 0 = -(Real.sin θ : ℂ)) (v11 : V 1 1 = Real.cos θ) (v12 : V 1 2 = 0)
    (v22 : V 2 2 = 0) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ V 2 0 = -(Real.cos θ * l) ∧ V 2 1 = -(Real.sin θ * l) := by
  have orth : -(Real.sin θ : ℂ) * conj (V 2 0) + Real.cos θ * conj (V 2 1) = 0 := by
    have h := sum_row_mul_conj hV 1 2
    rwa [Fin.sum_univ_three, v10, v11, v12, zero_mul, add_zero,
      ite_eq_right (by decide : (1 : Fin 3) ≠ 2)] at h
  have orth' : -(Real.sin θ : ℂ) * V 2 0 + Real.cos θ * V 2 1 = 0 := by
    have h := congrArg conj orth
    simpa only [map_add, map_mul, map_neg, conj_ofReal, conj_conj, map_zero] using h
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  set l : ℂ := -(Real.cos θ * V 2 0 + Real.sin θ * V 2 1) with hl
  have v20 : V 2 0 = -(Real.cos θ * l) := by
    rw [hl]
    linear_combination (-V 2 0) * hcs - (Real.sin θ : ℂ) * orth'
  have v21 : V 2 1 = -(Real.sin θ * l) := by
    rw [hl]
    linear_combination (-V 2 1) * hcs + (Real.cos θ : ℂ) * orth'
  refine ⟨l, ?_, v20, v21⟩
  have h := sum_norm_sq_row hV 2
  rw [v22, norm_zero, zero_pow two_ne_zero, add_zero, v20, v21, norm_neg, norm_neg,
    norm_mul, norm_mul, mul_pow, mul_pow, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, ← add_mul, Real.cos_sq_add_sin_sq, one_mul] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The standard form if the first row lies along the third coordinate: `θ₁₃ = π/2`, and neither
`θ₂₃` nor the phase is needed. -/
private theorem exists_rephase_eq_of_norm_eq_one (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (h02 : ‖U 0 2‖ = 1) :
    ∃ (a b : Fin 3 → ℝ), ∃ θ ∈ Set.Icc 0 (Real.pi / 2),
      rephase a b U = kmMatrix θ (Real.pi / 2) 0 0 := by
  obtain ⟨a, b, θ, hθ, v02, v10, v11⟩ := exists_rephase_real_middle_row hU h02
  obtain ⟨h00, h01, h12, h22⟩ := eq_zero_of_norm_eq_one hU h02
  set V := rephase a b U with hV
  have v00 : V 0 0 = 0 := by simp [hV, rephase, h00]
  have v01 : V 0 1 = 0 := by simp [hV, rephase, h01]
  have v12 : V 1 2 = 0 := by simp [hV, rephase, h12]
  have v22 : V 2 2 = 0 := by simp [hV, rephase, h22]
  obtain ⟨l, hl1, v20, v21⟩ :=
    exists_last_row (rephase_mem_unitaryGroup a b hU) v10 v11 v12 v22
  rw [← hV] at v20 v21
  have hlam : exp (I * -(arg l : ℂ)) * l = 1 := by
    have e := eq_norm_mul_exp l
    rw [hl1, ofReal_one, one_mul] at e
    refine (congrArg (exp (I * -(arg l : ℂ)) * ·) e).trans ?_
    rw [← exp_add, mul_neg, neg_add_cancel, exp_zero]
  refine ⟨![0, 0, -arg l] + a, 0 + b, θ, hθ, ?_⟩
  rw [← rephase_rephase, ← hV, kmMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rephase, of_apply, Pi.zero_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val, cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ofReal_neg, one_mul,
      mul_one, v00, v01, v02, v10, v11, v12, v20, v21, v22, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, ofReal_zero, ofReal_one,
      zero_mul, mul_zero, neg_zero, sub_zero, zero_sub, exp_zero]
  · linear_combination (-(Real.cos θ : ℂ)) * hlam
  · linear_combination (-(Real.sin θ : ℂ)) * hlam

/-- Phases that make the entries `00`, `01`, `12` and `22` real and not negative and the
determinant one. -/
private theorem exists_rephase_real_det_one (hU : U ∈ unitaryGroup (Fin 3) ℂ) :
    ∃ a b : Fin 3 → ℝ, rephase a b U 0 0 = ‖U 0 0‖ ∧ rephase a b U 0 1 = ‖U 0 1‖
      ∧ rephase a b U 1 2 = ‖U 1 2‖ ∧ rephase a b U 2 2 = ‖U 2 2‖ ∧ (rephase a b U).det = 1 := by
  have hdet : ‖U.det‖ = 1 := by
    have h := det_of_mem_unitary hU
    exact CStarRing.norm_of_mem_unitary h
  set t : ℝ := arg U.det - arg (U 1 2) - arg (U 2 2) - arg (U 0 0) - arg (U 0 1) with ht
  set a : Fin 3 → ℝ := ![t, -arg (U 1 2), -arg (U 2 2)] with ha
  set b : Fin 3 → ℝ := ![t + arg (U 0 0), t + arg (U 0 1), 0] with hb
  set V := rephase a b U with hV
  have v00 : V 0 0 = ‖U 0 0‖ := by
    refine exp_mul_exp_neg_eq (a 0) (b 0) _ _ _ (eq_norm_mul_exp _) ?_
    simp only [ha, hb, cons_val_zero]
    ring
  have v01 : V 0 1 = ‖U 0 1‖ := by
    refine exp_mul_exp_neg_eq (a 0) (b 1) _ _ _ (eq_norm_mul_exp _) ?_
    simp only [ha, hb, cons_val_zero, cons_val_one]
    ring
  have v12 : V 1 2 = ‖U 1 2‖ := by
    refine exp_mul_exp_neg_eq (a 1) (b 2) _ _ _ (eq_norm_mul_exp _) ?_
    simp only [ha, hb, cons_val_one, cons_val_zero, cons_val]
    ring
  have v22 : V 2 2 = ‖U 2 2‖ := by
    refine exp_mul_exp_neg_eq (a 2) (b 2) _ _ _ (eq_norm_mul_exp _) ?_
    simp only [ha, hb, cons_val]
    ring
  have hVdet : V.det = 1 := by
    have hUd : U.det = exp (I * arg U.det) := by
      have h := eq_norm_mul_exp U.det
      rwa [hdet, ofReal_one, one_mul] at h
    rw [hV, rephase_eq_mul, det_mul, det_mul, det_diagonal, det_diagonal, Fin.prod_univ_three,
      Fin.prod_univ_three, hUd]
    simp only [← exp_add]
    rw [← exp_zero]
    congr 1
    simp only [ha, hb, ht, cons_val_zero, cons_val_one, cons_val]
    push_cast
    ring
  exact ⟨a, b, v00, v01, v12, v22, hVdet⟩

/-- **The standard form**: every unitary `3 × 3` matrix is the mixing matrix with three angles in
`[0, π/2]` and one phase, up to the phases of the states. -/
theorem exists_rephase_eq_kmMatrix (hU : U ∈ unitaryGroup (Fin 3) ℂ) :
    ∃ (a b : Fin 3 → ℝ), ∃ θ₁₂ ∈ Set.Icc 0 (Real.pi / 2), ∃ θ₁₃ ∈ Set.Icc 0 (Real.pi / 2),
      ∃ θ₂₃ ∈ Set.Icc 0 (Real.pi / 2), ∃ δ : ℝ, U = rephase a b (kmMatrix θ₁₂ θ₁₃ θ₂₃ δ) := by
  suffices h : ∃ (a b : Fin 3 → ℝ), ∃ θ₁₂ ∈ Set.Icc 0 (Real.pi / 2),
      ∃ θ₁₃ ∈ Set.Icc 0 (Real.pi / 2), ∃ θ₂₃ ∈ Set.Icc 0 (Real.pi / 2), ∃ δ : ℝ,
        rephase a b U = kmMatrix θ₁₂ θ₁₃ θ₂₃ δ by
    obtain ⟨a, b, θ₁₂, h₁₂, θ₁₃, h₁₃, θ₂₃, h₂₃, δ, h⟩ := h
    exact ⟨-a, -b, θ₁₂, h₁₂, θ₁₃, h₁₃, θ₂₃, h₂₃, δ, by rw [← h, rephase_neg_rephase]⟩
  have hpi : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) :=
    Set.right_mem_Icc.2 (by positivity)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := Set.left_mem_Icc.2 (by positivity)
  have hrow := sum_norm_sq_row hU 0
  have hcol := sum_norm_sq_col hU 2
  by_cases h02 : ‖U 0 2‖ = 1
  · obtain ⟨a, b, θ, hθ, h⟩ := exists_rephase_eq_of_norm_eq_one hU h02
    exact ⟨a, b, θ, hθ, _, hpi, 0, h0, 0, h⟩
  have hlt : ‖U 0 2‖ ^ 2 < 1 := by
    refine pow_lt_one₀ (norm_nonneg _) (lt_of_le_of_ne ?_ h02) two_ne_zero
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (by linarith [sq_nonneg ‖U 0 0‖, sq_nonneg ‖U 0 1‖])
  set c₁₃ := √(1 - ‖U 0 2‖ ^ 2) with hc₁₃
  have hc : 0 < c₁₃ := Real.sqrt_pos.2 (by linarith)
  have hcsq : c₁₃ ^ 2 = 1 - ‖U 0 2‖ ^ 2 := Real.sq_sqrt (by linarith)
  obtain ⟨a, b, v00, v01, v12, v22, hVdet⟩ := exists_rephase_real_det_one hU
  set V := rephase a b U with hV
  have hVmem : V ∈ unitaryGroup (Fin 3) ℂ := rephase_mem_unitaryGroup _ _ hU
  have n02 : ‖V 0 2‖ = ‖U 0 2‖ := by
    simp only [hV, rephase, of_apply, norm_mul, ← mul_neg, ← ofReal_neg, norm_exp_I_mul_ofReal,
      one_mul, mul_one]
  set δ : ℝ := -arg (V 0 2) with hδ
  obtain ⟨θ₁₃, h13, hcos13, hsin13⟩ := exists_angle hc.le (norm_nonneg (U 0 2)) one_pos
    (by rw [hcsq]; ring)
  rw [one_mul] at hcos13 hsin13
  have hr00 : ‖U 0 0‖ ^ 2 + ‖U 0 1‖ ^ 2 = c₁₃ ^ 2 := by linarith
  obtain ⟨θ₁₂, h12, hcos12, hsin12⟩ := exists_angle (norm_nonneg _) (norm_nonneg _) hc hr00
  obtain ⟨θ₂₃, h23, hcos23, hsin23⟩ := exists_angle (norm_nonneg (U 2 2)) (norm_nonneg (U 1 2)) hc
    (by linarith)
  have k00 : V 0 0 = kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 0 0 := by
    rw [v00, hcos12, hcos13, ofReal_mul, kmMatrix_eq]
    simp [-ofReal_cos, -ofReal_sin]
  have k01 : V 0 1 = kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 0 1 := by
    rw [v01, hsin12, hcos13, ofReal_mul, kmMatrix_eq]
    simp [-ofReal_cos, -ofReal_sin]
  have k02 : V 0 2 = kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 0 2 := by
    have e := eq_norm_mul_exp (V 0 2)
    rw [n02, hsin13] at e
    rw [e, kmMatrix_eq, hδ, ofReal_neg, neg_mul, neg_neg, mul_comm I]
    simp [-ofReal_cos, -ofReal_sin]
  have k12 : V 1 2 = kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 1 2 := by
    rw [v12, hsin23, hcos13, mul_comm, ofReal_mul, kmMatrix_eq]
    simp [-ofReal_cos, -ofReal_sin]
  have k22 : V 2 2 = kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 2 2 := by
    rw [v22, hcos23, hcos13, mul_comm, ofReal_mul, kmMatrix_eq]
    simp [-ofReal_cos, -ofReal_sin]
  refine ⟨a, b, θ₁₂, h12, θ₁₃, h13, θ₂₃, h23, δ, specialUnitary_three_ext hVmem
    (kmMatrix_mem_unitaryGroup _ _ _ _) hVdet (det_kmMatrix _ _ _ _) ?_ k12 k22 ?_⟩
  · intro j
    fin_cases j
    exacts [k00, k01, k02]
  · rw [← hV, v00, v01]
    by_contra h
    rw [not_or, not_not, not_not, ofReal_eq_zero, ofReal_eq_zero] at h
    rw [h.1, h.2, zero_pow two_ne_zero, add_zero] at hr00
    exact (pow_pos hc 2).ne' hr00.symm

/-! ### CP violation and the Jarlskog invariant -/

private theorem canBeMadeReal_of_eq_map {ι : Type*} {U : Matrix ι ι ℂ} {a b : ι → ℝ}
    {R : Matrix ι ι ℝ} (h : rephase a b U = R.map ofReal) : CanBeMadeReal U := by
  refine ⟨a, b, ?_⟩
  ext i j
  rw [antiMixing_apply, h, map_apply, conj_ofReal]

/-- A real phase factor `e^{iδ}` leaves a real matrix. -/
private theorem canBeMadeReal_kmMatrix_of_sin_delta (θ₁₂ θ₁₃ θ₂₃ : ℝ) {δ : ℝ}
    (h : Real.sin δ = 0) : CanBeMadeReal (kmMatrix θ₁₂ θ₁₃ θ₂₃ δ) := by
  have e : exp (δ * I) = (Real.cos δ : ℂ) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, h, ofReal_zero, zero_mul, add_zero]
  have e' : exp (-(δ * I)) = (Real.cos δ : ℂ) := by
    rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
      Real.sin_neg, h, neg_zero, ofReal_zero, zero_mul, add_zero]
  refine canBeMadeReal_of_eq_map (a := 0) (b := 0)
    (R := !![Real.cos θ₁₃ * Real.cos θ₁₂, Real.cos θ₁₃ * Real.sin θ₁₂,
        Real.sin θ₁₃ * Real.cos δ;
      -(Real.cos θ₂₃ * Real.sin θ₁₂)
          - Real.sin θ₂₃ * Real.sin θ₁₃ * Real.cos θ₁₂ * Real.cos δ,
        Real.cos θ₂₃ * Real.cos θ₁₂
          - Real.sin θ₂₃ * Real.sin θ₁₃ * Real.sin θ₁₂ * Real.cos δ,
        Real.sin θ₂₃ * Real.cos θ₁₃;
      Real.sin θ₂₃ * Real.sin θ₁₂
          - Real.cos θ₂₃ * Real.sin θ₁₃ * Real.cos θ₁₂ * Real.cos δ,
        -(Real.sin θ₂₃ * Real.cos θ₁₂)
          - Real.cos θ₂₃ * Real.sin θ₁₃ * Real.sin θ₁₂ * Real.cos δ,
        Real.cos θ₂₃ * Real.cos θ₁₃]) ?_
  rw [rephase_zero, kmMatrix_eq, e, e']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [-ofReal_cos, -ofReal_sin]

/-- For `θ₁₃ = ±π/2` the first row lies along the third coordinate, so that neither `θ₂₃` nor the
phase matters. -/
private theorem canBeMadeReal_kmMatrix_of_cos_eq_zero (θ₁₂ θ₂₃ δ : ℝ) {θ₁₃ : ℝ}
    (h : Real.cos θ₁₃ = 0) : CanBeMadeReal (kmMatrix θ₁₂ θ₁₃ θ₂₃ δ) := by
  have h02 : ‖kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 0 2‖ = 1 := by
    have hs : |Real.sin θ₁₃| = 1 := by
      rw [Real.abs_sin_eq_sqrt_one_sub_cos_sq, h, zero_pow two_ne_zero, sub_zero, Real.sqrt_one]
    have e : kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 0 2 = Real.sin θ₁₃ * exp (-(δ * I)) := by
      rw [kmMatrix_eq]
      simp [-ofReal_cos, -ofReal_sin]
    rw [e, norm_mul, norm_real, Real.norm_eq_abs, ← neg_mul, ← ofReal_neg,
      norm_exp_ofReal_mul_I, mul_one, hs]
  obtain ⟨a, b, θ, -, e⟩ :=
    exists_rephase_eq_of_norm_eq_one (kmMatrix_mem_unitaryGroup _ _ _ _) h02
  refine (canBeMadeReal_rephase_iff a b _).1 (canBeMadeReal_of_eq_map (a := 0) (b := 0)
    (R := !![0, 0, 1; -Real.sin θ, Real.cos θ, 0; -Real.cos θ, -Real.sin θ, 0]) ?_)
  rw [rephase_zero, e, kmMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [-ofReal_cos, -ofReal_sin]

/-- If one of the other factors of `J` vanishes, a change of the phases removes `δ`. -/
private theorem canBeMadeReal_kmMatrix_of_eq_zero {θ₁₂ θ₁₃ θ₂₃ : ℝ} (δ : ℝ)
    (h : Real.cos θ₁₂ = 0 ∨ Real.sin θ₁₂ = 0 ∨ Real.sin θ₁₃ = 0 ∨
      Real.cos θ₂₃ = 0 ∨ Real.sin θ₂₃ = 0) :
    CanBeMadeReal (kmMatrix θ₁₂ θ₁₃ θ₂₃ δ) := by
  set c₁₂ := Real.cos θ₁₂ with hc12
  set s₁₂ := Real.sin θ₁₂ with hs12
  set c₁₃ := Real.cos θ₁₃ with hc13
  set s₁₃ := Real.sin θ₁₃ with hs13
  set c₂₃ := Real.cos θ₂₃ with hc23
  set s₂₃ := Real.sin θ₂₃ with hs23
  have he : exp (δ * I) ≠ 0 := exp_ne_zero _
  have move : ∀ a b : Fin 3 → ℝ, ∀ R : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, exp (I * a i) * kmMatrix θ₁₂ θ₁₃ θ₂₃ δ i j * exp (-(I * b j)) = R i j) →
      CanBeMadeReal (kmMatrix θ₁₂ θ₁₃ θ₂₃ δ) := fun a b R hR =>
    canBeMadeReal_of_eq_map (a := a) (b := b) (R := R) (by ext i j; exact hR i j)
  rcases h with h | h | h | h | h
  · refine move ![δ, 0, 0] ![0, δ, 0]
      !![0, c₁₃ * s₁₂, s₁₃; -(c₂₃ * s₁₂), -(s₂₃ * s₁₃ * s₁₂), s₂₃ * c₁₃;
        s₂₃ * s₁₂, -(c₂₃ * s₁₃ * s₁₂), c₂₃ * c₁₃] fun i j => ?_
    rw [kmMatrix_eq, ← hc12, ← hs12, ← hc13, ← hs13, ← hc23, ← hs23, h]
    fin_cases i <;> fin_cases j <;> simp [mul_comm I, exp_neg, -ofReal_cos, -ofReal_sin] <;>
      field_simp
  · refine move ![δ, 0, 0] ![δ, 0, 0]
      !![c₁₃ * c₁₂, 0, s₁₃; -(s₂₃ * s₁₃ * c₁₂), c₂₃ * c₁₂, s₂₃ * c₁₃;
        -(c₂₃ * s₁₃ * c₁₂), -(s₂₃ * c₁₂), c₂₃ * c₁₃] fun i j => ?_
    rw [kmMatrix_eq, ← hc12, ← hs12, ← hc13, ← hs13, ← hc23, ← hs23, h]
    fin_cases i <;> fin_cases j <;> simp [mul_comm I, exp_neg, -ofReal_cos, -ofReal_sin] <;>
      field_simp
  · refine canBeMadeReal_of_eq_map (a := 0) (b := 0)
      (R := !![c₁₃ * c₁₂, c₁₃ * s₁₂, 0; -(c₂₃ * s₁₂), c₂₃ * c₁₂, s₂₃ * c₁₃;
        s₂₃ * s₁₂, -(s₂₃ * c₁₂), c₂₃ * c₁₃]) ?_
    rw [rephase_zero, kmMatrix_eq, ← hc12, ← hs12, ← hc13, ← hs13, ← hc23, ← hs23, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [-ofReal_cos, -ofReal_sin]
  · refine move ![0, -δ, 0] ![0, 0, -δ]
      !![c₁₃ * c₁₂, c₁₃ * s₁₂, s₁₃; -(s₂₃ * s₁₃ * c₁₂), -(s₂₃ * s₁₃ * s₁₂), s₂₃ * c₁₃;
        s₂₃ * s₁₂, -(s₂₃ * c₁₂), 0] fun i j => ?_
    rw [kmMatrix_eq, ← hc12, ← hs12, ← hc13, ← hs13, ← hc23, ← hs23, h]
    fin_cases i <;> fin_cases j <;> simp [mul_comm I, exp_neg, -ofReal_cos, -ofReal_sin] <;>
      field_simp
  · refine move ![0, 0, -δ] ![0, 0, -δ]
      !![c₁₃ * c₁₂, c₁₃ * s₁₂, s₁₃; -(c₂₃ * s₁₂), c₂₃ * c₁₂, 0;
        -(c₂₃ * s₁₃ * c₁₂), -(c₂₃ * s₁₃ * s₁₂), c₂₃ * c₁₃] fun i j => ?_
    rw [kmMatrix_eq, ← hc12, ← hs12, ← hc13, ← hs13, ← hc23, ← hs23, h]
    fin_cases i <;> fin_cases j <;> simp [mul_comm I, exp_neg, -ofReal_cos, -ofReal_sin] <;>
      field_simp

/-- **The Jarlskog invariant decides**: it vanishes exactly if the mixing matrix of three
generations can be made real by a choice of the phases of the states. -/
theorem jarlskog_eq_zero_iff_canBeMadeReal (hU : U ∈ unitaryGroup (Fin 3) ℂ) :
    jarlskog U 0 1 0 1 = 0 ↔ CanBeMadeReal U := by
  refine ⟨fun h => ?_, fun h => jarlskog_eq_zero_of_canBeMadeReal h _ _ _ _⟩
  obtain ⟨a, b, θ₁₂, -, θ₁₃, -, θ₂₃, -, δ, e⟩ := exists_rephase_eq_kmMatrix hU
  rw [e, jarlskog_rephase, jarlskog_kmMatrix] at h
  rw [e, canBeMadeReal_rephase_iff]
  simp only [mul_eq_zero, pow_eq_zero_iff two_ne_zero] at h
  have h' : (Real.cos θ₁₂ = 0 ∨ Real.sin θ₁₂ = 0 ∨ Real.sin θ₁₃ = 0 ∨
      Real.cos θ₂₃ = 0 ∨ Real.sin θ₂₃ = 0) ∨ Real.cos θ₁₃ = 0 ∨ Real.sin δ = 0 := by tauto
  rcases h' with h' | h' | h'
  · exact canBeMadeReal_kmMatrix_of_eq_zero δ h'
  · exact canBeMadeReal_kmMatrix_of_cos_eq_zero θ₁₂ θ₂₃ δ h'
  · exact canBeMadeReal_kmMatrix_of_sin_delta θ₁₂ θ₁₃ θ₂₃ h'

end PhysicsMath.ParticlePhysics.FlavourMixing
