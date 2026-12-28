module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import PhysicsMath.Mathematics.QuadraticRoots
public import PhysicsMath.StatisticalMechanics.SelfOrganization.Patterns.Postulates

/-!
# Turing patterns: instability through diffusion

A homogeneous stationary state of substances that react and diffuse, linearized: `R(u) = J u` for
the deviations `u`, with the matrix `J` of the derivatives of the rates. The modes
`e^{λt} cos(kx) v` solve the equations if `(J - k² D) v = λ v`. A homogeneous state that is stable
without diffusion can be unstable to such a mode with `k ≠ 0`.

## Physical assumptions
Balance of the substances and Fick's law (`Postulates.lean`).

## Main definitions
- `IsGrowthRate J D k z`: `z` is the growth rate of a mode with the wave number `k`
- `turingMode`

## Main results
- `reactionDiffusion_of_fick_balance`: `∂ₜc = D ∂ₓ²c + R(c)`
- `obeys_turingMode`
- `turing_iff`: **Turing's theorem** for two substances
- `turing_unstable_band`, `turing_critical`
- `turing_diffusion_ne`, `turing_selfActivation`, `turing_inhibitor_diffuses_faster`
- `not_growing_of_one_species`, `not_growing_of_equal_diffusion`

## Not covered
The nonlinear equations: the growth of a mode of the linear equations is shown, not the pattern that
forms. That every solution is a superposition of modes. The fastest growing wave number.

## References
- A. M. Turing, *The chemical basis of morphogenesis*, Philos. Trans. R. Soc. B **237**, 37 (1952)
- M. C. Cross, P. C. Hohenberg, *Pattern formation outside of equilibrium*,
  Rev. Mod. Phys. **65**, 851 (1993)
-/

@[expose] public section

open Real Matrix

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {σ : Type*} {R : (σ → ℝ) → σ → ℝ} {D : σ → ℝ} {c j : ℝ → ℝ → σ → ℝ}

/-- **The reaction–diffusion equation** `∂ₜc_s = D_s ∂ₓ²c_s + R_s(c)`. -/
theorem reactionDiffusion_of_fick_balance (hF : ObeysFickLaw D c j)
    (hB : ObeysSpeciesBalance R c j) (t x : ℝ) (s : σ) :
    HasDerivAt (fun u => c u x s)
      (D s * deriv (deriv fun y => c t y s) x + R (c t x) s) t := by
  obtain ⟨jx, hj, hc⟩ := hB t x s
  have h : (fun y => j t y s) = fun y => -(D s * deriv (fun y => c t y s) y) :=
    funext fun y => by
      obtain ⟨cx, h1, h2⟩ := hF t y s
      rw [h2, h1.deriv]
  rw [h] at hj
  have h1 : deriv (fun y => -(D s * deriv (fun y => c t y s) y)) x
      = -(D s * deriv (deriv fun y => c t y s) x) := by
    rw [deriv.fun_neg, deriv_const_mul_field]
  refine hc.congr_deriv ?_
  rw [← hj.deriv, h1]
  ring

variable [Fintype σ] [DecidableEq σ] {J : Matrix σ σ ℝ} {k d : ℝ} {z : ℂ} {v : σ → ℂ}

/-- The matrix `J - k² D` of the mode with the wave number `k`. -/
def modeMatrix (J : Matrix σ σ ℝ) (D : σ → ℝ) (k : ℝ) : Matrix σ σ ℝ :=
  J - k ^ 2 • diagonal D

/-- `z` is the **growth rate** of a mode with the wave number `k`: an eigenvalue of `J - k² D`. -/
def IsGrowthRate (J : Matrix σ σ ℝ) (D : σ → ℝ) (k : ℝ) (z : ℂ) : Prop :=
  ∃ v : σ → ℂ, v ≠ 0 ∧ (modeMatrix J D k).map Complex.ofReal *ᵥ v = z • v

/-- The real part of the mode `e^{zt} cos(kx) v`. -/
noncomputable def turingMode (k : ℝ) (z : ℂ) (v : σ → ℂ) (t x : ℝ) (s : σ) : ℝ :=
  (Complex.exp (z * t) * v s).re * cos (k * x)

/-- **The modes solve the linearized equations**: balance and Fick's law with `R(u) = J u`. -/
theorem obeys_turingMode (hv : (modeMatrix J D k).map Complex.ofReal *ᵥ v = z • v) :
    ∃ j, ObeysFickLaw D (turingMode k z v) j
      ∧ ObeysSpeciesBalance (fun u => J *ᵥ u) (turingMode k z v) j := by
  set a : ℝ → σ → ℝ := fun t s => (Complex.exp (z * t) * v s).re with ha
  have hcos : ∀ x, HasDerivAt (fun y => cos (k * y)) (-sin (k * x) * k) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul k).cos
  have hsin : ∀ x, HasDerivAt (fun y => sin (k * y)) (cos (k * x) * k) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul k).sin
  refine ⟨fun t x s => D s * k * a t s * sin (k * x), fun t x s => ?_, fun t x s => ?_⟩
  · refine ⟨_, (hcos x).const_mul (a t s), ?_⟩
    ring
  refine ⟨_, (hsin x).const_mul (D s * k * a t s), ?_⟩
  have h1 : HasDerivAt (fun u => a u s) (Complex.exp (z * t) * (z * v s)).re t := by
    have h := (((hasDerivAt_id (t : ℂ)).const_mul z).cexp.mul_const (v s)).real_of_complex
    refine h.congr_deriv ?_
    simp only [id_eq, mul_one, mul_assoc]
  refine (h1.mul_const (cos (k * x))).congr_deriv ?_
  have h2 : (Complex.exp (z * t) * (z * v s)).re
      = ∑ i, J s i * a t i - k ^ 2 * D s * a t s := by
    have h3 := congrFun hv s
    rw [Pi.smul_apply, smul_eq_mul] at h3
    rw [← h3]
    simp only [mulVec, dotProduct, map_apply, Finset.mul_sum, Complex.re_sum, ha]
    have h4 : ∀ i, (Complex.exp (z * t) * (Complex.ofReal (modeMatrix J D k s i) * v i)).re
        = J s i * (Complex.exp (z * t) * v i).re
          - (if s = i then k ^ 2 * D s * (Complex.exp (z * t) * v i).re else 0) := fun i => by
      rw [mul_left_comm, Complex.re_ofReal_mul, modeMatrix, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    simp only [h4, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h5 : (J *ᵥ turingMode k z v t x) s = (∑ i, J s i * a t i) * cos (k * x) := by
    rw [mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [turingMode, ha, mul_assoc]
  simp only [h5, h2]
  ring

theorem isGrowthRate_iff_det :
    IsGrowthRate J D k z ↔ ((modeMatrix J D k).map Complex.ofReal - z • 1).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-! ### Equal diffusion constants, and one substance -/

/-- With equal diffusion constants the growth rates are those without diffusion, shifted down. -/
theorem IsGrowthRate.of_equal_diffusion (h : IsGrowthRate J (fun _ => d) k z) :
    IsGrowthRate J (fun _ => d) 0 (z + (k ^ 2 * d : ℝ)) := by
  obtain ⟨v, hv, h⟩ := h
  refine ⟨v, hv, ?_⟩
  have h1 : (modeMatrix J (fun _ => d) 0).map Complex.ofReal
      = (modeMatrix J (fun _ => d) k).map Complex.ofReal
        + ((k ^ 2 * d : ℝ) : ℂ) • (1 : Matrix σ σ ℂ) := by
    ext a b
    simp only [modeMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.add_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  rw [h1, add_mulVec, smul_mulVec, one_mulVec, h, add_smul]

/-- **With equal diffusion constants there is no instability through diffusion**, for any number
of substances. -/
theorem not_growing_of_equal_diffusion (hd : 0 ≤ d)
    (h : ∀ z, IsGrowthRate J (fun _ => d) 0 z → z.re < 0) (k : ℝ)
    (hz : IsGrowthRate J (fun _ => d) k z) : z.re < 0 := by
  have := h _ hz.of_equal_diffusion
  rw [Complex.add_re, Complex.ofReal_re] at this
  linarith [mul_nonneg (sq_nonneg k) hd]

/-- **With one substance there is no instability through diffusion.** -/
theorem not_growing_of_one_species [Unique σ] (hD : 0 ≤ D default)
    (h : ∀ z, IsGrowthRate J D 0 z → z.re < 0) (k : ℝ) (hz : IsGrowthRate J D k z) :
    z.re < 0 := by
  have hD' : D = fun _ => D default := funext fun s => by rw [Unique.eq_default s]
  rw [hD'] at h hz
  exact not_growing_of_equal_diffusion hD h k hz

/-! ### Two substances -/

variable {J : Matrix (Fin 2) (Fin 2) ℝ} {D₁ D₂ q : ℝ}

/-- The determinant `D₁ D₂ q² - (D₂ J₁₁ + D₁ J₂₂) q + det J` of `J - q D`. -/
def turingDet (J : Matrix (Fin 2) (Fin 2) ℝ) (D₁ D₂ q : ℝ) : ℝ :=
  D₁ * D₂ * q ^ 2 - (D₂ * J 0 0 + D₁ * J 1 1) * q + J.det

/-- The growth rates of two substances are the roots of a quadratic polynomial. -/
theorem isGrowthRate_two_iff : IsGrowthRate J ![D₁, D₂] k z
    ↔ z ^ 2 - (J.trace - k ^ 2 * (D₁ + D₂) : ℝ) * z + (turingDet J D₁ D₂ (k ^ 2) : ℝ) = 0 := by
  rw [isGrowthRate_iff_det, det_fin_two]
  refine Eq.congr_left ?_
  simp only [modeMatrix, turingDet, trace_fin_two, det_fin_two, Matrix.sub_apply,
    Matrix.map_apply, Matrix.smul_apply, diagonal_apply_eq,
    diagonal_apply_ne _ (zero_ne_one (α := Fin 2)),
    diagonal_apply_ne _ (one_ne_zero (α := Fin 2)), one_apply_eq,
    one_apply_ne (zero_ne_one (α := Fin 2)), one_apply_ne (one_ne_zero (α := Fin 2)),
    cons_val_zero, cons_val_one, cons_val_fin_one, smul_eq_mul, mul_zero, sub_zero, mul_one]
  push_cast
  ring

/-- Without diffusion the state is stable exactly if `tr J < 0` and `det J > 0`. -/
theorem stable_without_diffusion_iff :
    (∀ z, IsGrowthRate J ![D₁, D₂] 0 z → z.re < 0) ↔ J.trace < 0 ∧ 0 < J.det := by
  have h : turingDet J D₁ D₂ 0 = J.det := by simp [turingDet]
  simp only [isGrowthRate_two_iff, zero_pow two_ne_zero, zero_mul, sub_zero, h]
  exact forall_root_re_neg_iff

/-- A mode of a state with `tr J < 0` grows exactly if the determinant of `J - k² D` is
negative. -/
theorem exists_growing_iff_turingDet_neg (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (ht : J.trace < 0) :
    (∃ z, IsGrowthRate J ![D₁, D₂] k z ∧ 0 < z.re) ↔ turingDet J D₁ D₂ (k ^ 2) < 0 := by
  simp only [isGrowthRate_two_iff]
  have : ¬0 < J.trace - k ^ 2 * (D₁ + D₂) := by
    have := mul_nonneg (sq_nonneg k) (add_nonneg hD₁ hD₂)
    linarith
  rw [exists_root_re_pos_iff, or_iff_right this]

/-- **Turing's theorem**: a state that is stable without diffusion has a growing mode exactly if
`D₂ J₁₁ + D₁ J₂₂ > 2 √(D₁ D₂ det J)`. -/
theorem turing_iff (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (ht : J.trace < 0) (hd : 0 < J.det) :
    (∃ k z, IsGrowthRate J ![D₁, D₂] k z ∧ 0 < z.re)
      ↔ 2 * √(D₁ * D₂ * J.det) < D₂ * J 0 0 + D₁ * J 1 1 := by
  simp only [exists_growing_iff_turingDet_neg hD₁.le hD₂.le ht, turingDet]
  set b := D₂ * J 0 0 + D₁ * J 1 1 with hb
  have hP : 0 < D₁ * D₂ := mul_pos hD₁ hD₂
  set s := √(D₁ * D₂ * J.det) with hs
  have hs2 : s ^ 2 = D₁ * D₂ * J.det := sq_sqrt (mul_pos hP hd).le
  have hs0 : 0 ≤ s := sqrt_nonneg _
  constructor
  · rintro ⟨k, h⟩
    by_contra hb'
    rw [not_lt] at hb'
    have h1 := mul_le_mul_of_nonneg_right hb' (sq_nonneg k)
    have h2 : 0 ≤ (D₁ * D₂ * k ^ 2 - s) ^ 2 := sq_nonneg _
    have h3 : D₁ * D₂ * (D₁ * D₂ * (k ^ 2) ^ 2 - b * k ^ 2 + J.det) < 0 :=
      mul_neg_of_pos_of_neg hP h
    nlinarith [mul_le_mul_of_nonneg_left h1 hP.le]
  · intro h
    have hb0 : 0 < b := lt_of_le_of_lt (by positivity) h
    refine ⟨√(b / (2 * (D₁ * D₂))), ?_⟩
    rw [sq_sqrt (by positivity)]
    have h1 : 4 * (D₁ * D₂ * J.det) < b ^ 2 := by nlinarith
    have h2 : D₁ * D₂ * (b / (2 * (D₁ * D₂))) ^ 2 - b * (b / (2 * (D₁ * D₂))) + J.det
        = (4 * (D₁ * D₂ * J.det) - b ^ 2) / (4 * (D₁ * D₂)) := by
      have := hD₁.ne'
      have := hD₂.ne'
      field_simp
      ring
    rw [h2]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- **The band of unstable wave numbers**: `k²` lies between the two roots of the determinant. -/
theorem turing_unstable_band (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (ht : J.trace < 0) :
    (∃ z, IsGrowthRate J ![D₁, D₂] k z ∧ 0 < z.re) ↔
      |2 * (D₁ * D₂) * k ^ 2 - (D₂ * J 0 0 + D₁ * J 1 1)|
        < √((D₂ * J 0 0 + D₁ * J 1 1) ^ 2 - 4 * (D₁ * D₂ * J.det)) := by
  rw [exists_growing_iff_turingDet_neg hD₁.le hD₂.le ht, turingDet,
    lt_sqrt (abs_nonneg _), sq_abs]
  have hP : 0 < 4 * (D₁ * D₂) := by positivity
  set b := D₂ * J 0 0 + D₁ * J 1 1 with hb'
  have h : (2 * (D₁ * D₂) * k ^ 2 - b) ^ 2 - (b ^ 2 - 4 * (D₁ * D₂ * J.det))
      = 4 * (D₁ * D₂) * (D₁ * D₂ * (k ^ 2) ^ 2 - b * k ^ 2 + J.det) := by ring
  rw [← sub_neg (a := (2 * (D₁ * D₂) * k ^ 2 - b) ^ 2), h]
  exact ⟨mul_neg_of_pos_of_neg hP, fun h => neg_of_mul_neg_right h hP.le⟩

/-- **At the threshold** `D₂ J₁₁ + D₁ J₂₂ = 2 √(D₁ D₂ det J)` the determinant vanishes only at
the **critical wave number**, `k² = √(det J / (D₁ D₂))`, and is positive elsewhere. -/
theorem turing_critical (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hd : 0 ≤ J.det)
    (hb : D₂ * J 0 0 + D₁ * J 1 1 = 2 * √(D₁ * D₂ * J.det)) (q : ℝ) :
    0 ≤ turingDet J D₁ D₂ q ∧ (turingDet J D₁ D₂ q = 0 ↔ q = √(J.det / (D₁ * D₂))) := by
  have hP : 0 < D₁ * D₂ := mul_pos hD₁ hD₂
  set e := √(J.det / (D₁ * D₂)) with he
  have he2 : e ^ 2 = J.det / (D₁ * D₂) := sq_sqrt (div_nonneg hd hP.le)
  have hdet : J.det = D₁ * D₂ * e ^ 2 := by rw [he2, mul_div_cancel₀ _ hP.ne']
  have hs : √(D₁ * D₂ * J.det) = D₁ * D₂ * e := by
    rw [hdet, show D₁ * D₂ * (D₁ * D₂ * e ^ 2) = (D₁ * D₂ * e) ^ 2 by ring,
      sqrt_sq (mul_nonneg hP.le (sqrt_nonneg _))]
  have h : turingDet J D₁ D₂ q = D₁ * D₂ * (q - e) ^ 2 := by
    rw [turingDet, hb, hs, hdet]
    ring
  rw [h]
  refine ⟨mul_nonneg hP.le (sq_nonneg _), ?_⟩
  rw [mul_eq_zero, or_iff_right hP.ne', pow_eq_zero_iff two_ne_zero, sub_eq_zero]

/-- For Turing's instability the diffusion constants must be different. -/
theorem turing_diffusion_ne (hD₁ : 0 ≤ D₁) (ht : J.trace < 0)
    (h : 2 * √(D₁ * D₂ * J.det) < D₂ * J 0 0 + D₁ * J 1 1) : D₁ ≠ D₂ := by
  rintro rfl
  rw [← mul_add, ← trace_fin_two] at h
  linarith [sqrt_nonneg (D₁ * D₁ * J.det), mul_nonpos_of_nonneg_of_nonpos hD₁ ht.le]

/-- One substance must activate itself. -/
theorem turing_selfActivation (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (h : 2 * √(D₁ * D₂ * J.det) < D₂ * J 0 0 + D₁ * J 1 1) : 0 < J 0 0 ∨ 0 < J 1 1 := by
  by_contra h'
  rw [not_or, not_lt, not_lt] at h'
  linarith [sqrt_nonneg (D₁ * D₂ * J.det), mul_nonpos_of_nonneg_of_nonpos hD₂ h'.1,
    mul_nonpos_of_nonneg_of_nonpos hD₁ h'.2]

/-- **The inhibitor diffuses faster than the activator**: if the first substance activates itself,
`D₁ < D₂`. -/
theorem turing_inhibitor_diffuses_faster (hD₁ : 0 ≤ D₁) (ht : J.trace < 0)
    (h0 : 0 ≤ J 0 0) (h : 2 * √(D₁ * D₂ * J.det) < D₂ * J 0 0 + D₁ * J 1 1) : D₁ < D₂ := by
  by_contra h'
  rw [not_lt] at h'
  rw [trace_fin_two] at ht
  have h1 := mul_le_mul_of_nonneg_right h' h0
  have h2 := mul_nonpos_of_nonneg_of_nonpos hD₁ ht.le
  linarith [sqrt_nonneg (D₁ * D₂ * J.det)]

end PhysicsMath.StatisticalMechanics.SelfOrganization
