module

public import PhysicsMath.Mathematics.UnitFieldJacobian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.CrossProductCalculus
public import PhysicsMath.Mathematics.PlaneRadialIntegrals

/-!
# Skyrmions: the bound of Belavin and Polyakov and its solutions

A magnetization `m : ℝ² → S²` with the density `ρ = m · (∂₁m × ∂₂m)` and the charge
`Q = (1/4π) ∫ ρ`. The exchange energy `A ∫ (|∂₁m|² + |∂₂m|²)` is at least `8πA |Q|`, with equality
exactly if `∂₁m = -m × ∂₂m` everywhere, or `∂₁m = m × ∂₂m` everywhere. The stereographic images of
holomorphic functions `w` satisfy the first of these equations; `w = (z/λ)ⁿ` has `Q = n` and the
energy `8πAn` for every size `λ`.

## Physical assumptions
The exchange energy is an input that describes the model.

Not covered: the classification of all solutions of finite energy (they are the rational
functions `w`), stability, and the other energies (see `Derrick.lean` and
`CriticalCoupling.lean`).

## Main definitions
- `exchangeDensity`, `chargeDensity`, `charge`
- `stereographic w`, `planeComplex x`, `powerSkyrmion s lam n`

## Main results
- `exchangeDensity_eq_square_add`
- `eight_pi_mul_charge_le`, `exchangeEnergy_eq_iff`: the bound of Belavin and Polyakov
- `stereographic_holomorphic`: the first order equation for the images of holomorphic functions
- `charge_powerSkyrmion`, `exchangeEnergy_powerSkyrmion`

## References
- A. A. Belavin, A. M. Polyakov, *Metastable states of two-dimensional isotropic ferromagnets*,
  JETP Lett. **22**, 245 (1975)
-/

@[expose] public section

open Real Matrix MeasureTheory Filter Set PhysicsMath.Mathematics
open scoped Topology ContDiff

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- `|∂₁m|² + |∂₂m|²`. -/
noncomputable def exchangeDensity (m : (Fin 2 → ℝ) → Fin 3 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  partialDeriv 0 m x ⬝ᵥ partialDeriv 0 m x + partialDeriv 1 m x ⬝ᵥ partialDeriv 1 m x

/-- The density `ρ = m · (∂₁m × ∂₂m)`. -/
noncomputable def chargeDensity (m : (Fin 2 → ℝ) → Fin 3 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  areaDensity m 0 1 x

/-- The **topological charge** `Q = (1/4π) ∫ ρ`. -/
noncomputable def charge (m : (Fin 2 → ℝ) → Fin 3 → ℝ) : ℝ :=
  (∫ x, chargeDensity m x) / (4 * π)

variable {m : (Fin 2 → ℝ) → Fin 3 → ℝ} {A s : ℝ}

theorem continuous_exchangeDensity (hm : ContDiff ℝ 1 m) : Continuous (exchangeDensity m) := by
  have h0 := continuous_partialDeriv (i := 0) hm
  have h1 := continuous_partialDeriv (i := 1) hm
  unfold exchangeDensity dotProduct
  fun_prop

theorem continuous_chargeDensity (hm : ContDiff ℝ 1 m) : Continuous (chargeDensity m) := by
  have h0 := continuous_partialDeriv (i := 0) hm
  have h1 := continuous_partialDeriv (i := 1) hm
  have h := hm.continuous
  unfold chargeDensity areaDensity
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val]
  fun_prop

/-- **The identity of Belavin and Polyakov**:
`|∂₁m|² + |∂₂m|² = |∂₁m + s m × ∂₂m|² + 2sρ` for `s = ±1`. -/
theorem exchangeDensity_eq_square_add (hm : ContDiff ℝ 1 m) (h1 : ∀ x, m x ⬝ᵥ m x = 1)
    (hs : s ^ 2 = 1) (x : Fin 2 → ℝ) :
    exchangeDensity m x
      = (partialDeriv 0 m x + s • (m x ⨯₃ partialDeriv 1 m x))
          ⬝ᵥ (partialDeriv 0 m x + s • (m x ⨯₃ partialDeriv 1 m x))
        + 2 * s * chargeDensity m x := by
  rw [dotProduct_self_add_smul_cross (h1 x) (dotProduct_partialDeriv_eq_zero
    (hm.differentiable one_ne_zero x) h1 1) hs, exchangeDensity, chargeDensity, areaDensity]
  ring

/-- `2 |ρ|` is at most the exchange density. -/
theorem two_mul_abs_chargeDensity_le (hm : ContDiff ℝ 1 m) (h1 : ∀ x, m x ⬝ᵥ m x = 1)
    (x : Fin 2 → ℝ) : 2 * |chargeDensity m x| ≤ exchangeDensity m x := by
  have h : ∀ s : ℝ, s ^ 2 = 1 → 2 * s * chargeDensity m x ≤ exchangeDensity m x := by
    intro s hs
    rw [exchangeDensity_eq_square_add hm h1 hs x]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have h2 := h 1 (one_pow 2)
  have h3 := h (-1) neg_one_sq
  rcases abs_cases (chargeDensity m x) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] <;> linarith

theorem integrable_chargeDensity (hm : ContDiff ℝ 1 m) (h1 : ∀ x, m x ⬝ᵥ m x = 1)
    (hi : Integrable (exchangeDensity m)) : Integrable (chargeDensity m) := by
  refine hi.mono' (continuous_chargeDensity hm).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have := two_mul_abs_chargeDensity_le hm h1 x
  rw [Real.norm_eq_abs]
  linarith [abs_nonneg (chargeDensity m x)]

/-- `∫ (|∂₁m|² + |∂₂m|²) - 2s ∫ ρ` is the integral of a square. -/
private theorem integral_square (hm : ContDiff ℝ 1 m) (h1 : ∀ x, m x ⬝ᵥ m x = 1)
    (hi : Integrable (exchangeDensity m)) (hs : s ^ 2 = 1) :
    0 ≤ (∫ x, exchangeDensity m x) - 2 * s * ∫ x, chargeDensity m x ∧
      ((∫ x, exchangeDensity m x) - 2 * s * ∫ x, chargeDensity m x = 0 ↔
        ∀ x, partialDeriv 0 m x = -s • (m x ⨯₃ partialDeriv 1 m x)) := by
  set f : (Fin 2 → ℝ) → ℝ := fun x => (partialDeriv 0 m x + s • (m x ⨯₃ partialDeriv 1 m x))
    ⬝ᵥ (partialDeriv 0 m x + s • (m x ⨯₃ partialDeriv 1 m x)) with hf
  have hρ := (integrable_chargeDensity hm h1 hi).const_mul (2 * s)
  have e : f = fun x => exchangeDensity m x - 2 * s * chargeDensity m x := by
    funext x
    rw [exchangeDensity_eq_square_add hm h1 hs x, hf, add_sub_cancel_right]
  have hfi : Integrable f := e ▸ hi.sub hρ
  have hf0 : 0 ≤ f := fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hfc : Continuous f := by
    have h2 : Continuous fun x => 2 * s * chargeDensity m x :=
      continuous_const.mul (continuous_chargeDensity hm)
    rw [e]
    exact (continuous_exchangeDensity hm).sub h2
  have hint : ∫ x, f x = (∫ x, exchangeDensity m x) - 2 * s * ∫ x, chargeDensity m x := by
    rw [e, integral_sub hi hρ, integral_const_mul]
  refine ⟨hint ▸ integral_nonneg hf0, ?_⟩
  have hzero : ∀ x, f x = 0 ↔ partialDeriv 0 m x = -s • (m x ⨯₃ partialDeriv 1 m x) := fun x => by
    rw [hf]
    simp only
    rw [dotProduct_self_eq_zero, add_eq_zero_iff_eq_neg, neg_smul]
  rw [← hint, integral_eq_zero_iff_of_nonneg hf0 hfi]
  constructor
  · intro h x
    have h0 : f = fun _ => 0 := Measure.eq_of_ae_eq h hfc continuous_const
    exact (hzero x).1 (congrFun h0 x)
  · intro h
    exact Eventually.of_forall fun x => (hzero x).2 (h x)

/-- **The bound of Belavin and Polyakov**: `8πA |Q| ≤ A ∫ (|∂₁m|² + |∂₂m|²)`. -/
theorem eight_pi_mul_charge_le (hm : ContDiff ℝ 1 m) (h1 : ∀ x, m x ⬝ᵥ m x = 1)
    (hi : Integrable (exchangeDensity m)) (hA : 0 ≤ A) :
    8 * π * A * |charge m| ≤ A * ∫ x, exchangeDensity m x := by
  have h2 := (integral_square hm h1 hi (one_pow 2)).1
  have h3 := (integral_square hm h1 hi neg_one_sq).1
  have e : 8 * π * A * |charge m| = A * (2 * |∫ x, chargeDensity m x|) := by
    rw [charge, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
    field_simp
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hA
  rcases abs_cases (∫ x, chargeDensity m x) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] <;> linarith

/-- **Equality** holds exactly if `∂₁m = -m × ∂₂m` everywhere or `∂₁m = m × ∂₂m` everywhere. -/
theorem exchangeEnergy_eq_iff (hm : ContDiff ℝ 1 m) (h1 : ∀ x, m x ⬝ᵥ m x = 1)
    (hi : Integrable (exchangeDensity m)) (hA : 0 < A) :
    A * (∫ x, exchangeDensity m x) = 8 * π * A * |charge m| ↔
      (∀ x, partialDeriv 0 m x = -(m x ⨯₃ partialDeriv 1 m x)) ∨
        ∀ x, partialDeriv 0 m x = m x ⨯₃ partialDeriv 1 m x := by
  obtain ⟨h2, h2'⟩ := integral_square hm h1 hi (s := 1) (one_pow 2)
  obtain ⟨h3, h3'⟩ := integral_square hm h1 hi (s := -1) neg_one_sq
  simp only [neg_smul, one_smul, neg_neg] at h2' h3'
  have e : 8 * π * A * |charge m| = A * (2 * |∫ x, chargeDensity m x|) := by
    rw [charge, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
    field_simp
    ring
  rw [e, mul_right_inj' hA.ne', ← h2', ← h3']
  constructor
  · intro h
    rcases abs_cases (∫ x, chargeDensity m x) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] at h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h | h) <;>
      rcases abs_cases (∫ x, chargeDensity m x) with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4] <;> linarith

/-! ### The stereographic images of holomorphic functions -/

/-- The unit vector `(2 Re w, 2 Im w, 1 - |w|²)/(1 + |w|²)`. -/
noncomputable def stereographic (w : ℂ) : Fin 3 → ℝ :=
  ![2 * w.re / (1 + Complex.normSq w), 2 * w.im / (1 + Complex.normSq w),
    (1 - Complex.normSq w) / (1 + Complex.normSq w)]

/-- The derivative of `stereographic` at `w` in the direction `h`. -/
noncomputable def stereographicDeriv (w h : ℂ) : Fin 3 → ℝ :=
  let N := 1 + Complex.normSq w
  let d := 2 * (w.re * h.re + w.im * h.im)
  ![2 * h.re / N - 2 * w.re * d / N ^ 2, 2 * h.im / N - 2 * w.im * d / N ^ 2, -(2 * d / N ^ 2)]

private theorem one_add_normSq_pos (w : ℂ) : 0 < 1 + Complex.normSq w :=
  add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg w)

theorem stereographic_dotProduct_self (w : ℂ) : stereographic w ⬝ᵥ stereographic w = 1 := by
  have h := (one_add_normSq_pos w).ne'
  simp only [stereographic, dotProduct, Fin.sum_univ_three, cons_val]
  rw [Complex.normSq_apply] at h ⊢
  field_simp
  ring

theorem contDiff_stereographic {n : ℕ∞ω} : ContDiff ℝ n stereographic := by
  have hre : ContDiff ℝ n fun w : ℂ => w.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ n fun w : ℂ => w.im := Complex.imCLM.contDiff
  have hsq : ContDiff ℝ n fun w : ℂ => Complex.normSq w := by
    simp only [Complex.normSq_apply]
    exact (hre.mul hre).add (him.mul him)
  have h : ∀ w : ℂ, 1 + Complex.normSq w ≠ 0 := fun w => (one_add_normSq_pos w).ne'
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [stereographic, Fin.reduceFinMk, cons_val]
  exacts [(contDiff_const.mul hre).div (contDiff_const.add hsq) h,
    (contDiff_const.mul him).div (contDiff_const.add hsq) h,
    (contDiff_const.sub hsq).div (contDiff_const.add hsq) h]

theorem hasDerivAt_stereographic {c : ℝ → ℂ} {h : ℂ} {t : ℝ} (hc : HasDerivAt c h t) :
    HasDerivAt (fun t => stereographic (c t)) (stereographicDeriv (c t) h) t := by
  have hre : HasDerivAt (fun t => (c t).re) h.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have him : HasDerivAt (fun t => (c t).im) h.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
  have hN : HasDerivAt (fun t => 1 + Complex.normSq (c t))
      (2 * ((c t).re * h.re + (c t).im * h.im)) t := by
    simp only [Complex.normSq_apply]
    exact (((hre.mul hre).add (him.mul him)).const_add 1).congr_deriv (by ring)
  have h0 := (one_add_normSq_pos (c t)).ne'
  have hsq : HasDerivAt (fun t => Complex.normSq (c t))
      (2 * ((c t).re * h.re + (c t).im * h.im)) t := by
    have := hN.sub_const 1
    simpa using this
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;> simp only [stereographic, stereographicDeriv, Fin.reduceFinMk, cons_val]
  · exact ((hre.const_mul 2).div hN h0).congr_deriv (by field_simp)
  · exact ((him.const_mul 2).div hN h0).congr_deriv (by field_simp)
  · refine ((hsq.const_sub 1).div hN h0).congr_deriv ?_
    field_simp
    ring

/-- **The stereographic map is conformal**: turning the direction by a right angle turns the
derivative by a right angle on the sphere. -/
theorem stereographicDeriv_I_mul (w h : ℂ) :
    stereographicDeriv w (Complex.I * h) = stereographic w ⨯₃ stereographicDeriv w h := by
  have h0 := (one_add_normSq_pos w).ne'
  rw [Complex.normSq_apply] at h0
  funext i
  fin_cases i <;>
    simp only [stereographic, stereographicDeriv, cross_apply, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add,
      Fin.reduceFinMk, cons_val] <;>
    field_simp <;>
    ring

theorem stereographicDeriv_dotProduct_self (w h : ℂ) :
    stereographicDeriv w h ⬝ᵥ stereographicDeriv w h
      = 4 * Complex.normSq h / (1 + Complex.normSq w) ^ 2 := by
  have h0 := (one_add_normSq_pos w).ne'
  rw [Complex.normSq_apply] at h0
  simp only [stereographicDeriv, dotProduct, Fin.sum_univ_three, cons_val, Complex.normSq_apply]
  field_simp
  ring

/-- The point `x₁ + i x₂` of the complex plane. -/
def planeComplex (x : Fin 2 → ℝ) : ℂ := ⟨x 0, x 1⟩

/-- `x ↦ x₁ + i s x₂`: `z` for `s = 1` and `z̄` for `s = -1`. -/
private noncomputable def planeCLM (s : ℝ) : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0)
    + (s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight Complex.I

private theorem planeCLM_apply (s : ℝ) (x : Fin 2 → ℝ) : planeCLM s x = ⟨x 0, s * x 1⟩ := by
  apply Complex.ext <;> simp [planeCLM]

/-- The chain rule for `stereographic`. -/
theorem partialDeriv_stereographic_comp {g : (Fin 2 → ℝ) → ℂ} {L : (Fin 2 → ℝ) →L[ℝ] ℂ}
    {x : Fin 2 → ℝ} (hg : HasFDerivAt g L x) (i : Fin 2) :
    partialDeriv i (fun y => stereographic (g y)) x
      = stereographicDeriv (g x) (L (Pi.single i 1)) := by
  have hF : DifferentiableAt ℝ (fun y => stereographic (g y)) x :=
    DifferentiableAt.comp (g := stereographic) x
      ((contDiff_stereographic (n := 1)).differentiable one_ne_zero _) hg.differentiableAt
  have h1 : HasDerivAt (fun t : ℝ => x + t • Pi.single i 1) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have h2 : HasDerivAt (fun t : ℝ => g (x + t • Pi.single i 1)) (L (Pi.single i 1)) 0 :=
    hg.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have h3 := hasDerivAt_stereographic h2
  simp only [zero_smul, add_zero] at h3
  exact (hF.hasFDerivAt.hasLineDerivAt (Pi.single i 1)).unique h3

/-- The partial derivatives of the stereographic image of a holomorphic function of `z` or `z̄`. -/
private theorem partialDeriv_stereographic {w : ℂ → ℂ} {w' : ℂ} {x : Fin 2 → ℝ} (s : ℝ)
    (hw : HasDerivAt w w' ⟨x 0, s * x 1⟩) :
    partialDeriv 0 (fun y => stereographic (w ⟨y 0, s * y 1⟩)) x
        = stereographicDeriv (w ⟨x 0, s * x 1⟩) w' ∧
      partialDeriv 1 (fun y => stereographic (w ⟨y 0, s * y 1⟩)) x
        = stereographicDeriv (w ⟨x 0, s * x 1⟩) (s * (Complex.I * w')) := by
  simp only [← planeCLM_apply] at hw ⊢
  set L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ w').restrictScalars ℝ with hL
  have hwL : HasFDerivAt w L (planeCLM s x) := hw.hasFDerivAt.restrictScalars ℝ
  have hc : HasFDerivAt (fun y => w (planeCLM s y)) (L ∘L planeCLM s) x :=
    hwL.comp x (planeCLM s).hasFDerivAt
  have key : ∀ i : Fin 2, partialDeriv i (fun y => stereographic (w (planeCLM s y))) x
      = stereographicDeriv (w (planeCLM s x)) (planeCLM s (Pi.single i 1) * w') := fun i => by
    rw [partialDeriv_stereographic_comp hc i]
    simp [hL]
  refine ⟨?_, ?_⟩
  · rw [key 0]
    congr 1
    rw [planeCLM_apply]
    have e : (⟨(Pi.single 0 1 : Fin 2 → ℝ) 0, s * (Pi.single 0 1 : Fin 2 → ℝ) 1⟩ : ℂ) = 1 := by
      apply Complex.ext <;> simp
    rw [e, one_mul]
  · rw [key 1]
    congr 1
    rw [planeCLM_apply]
    have e : (⟨(Pi.single 1 1 : Fin 2 → ℝ) 0, s * (Pi.single 1 1 : Fin 2 → ℝ) 1⟩ : ℂ)
        = s * Complex.I := by
      apply Complex.ext <;> simp
    rw [e, mul_assoc]

private theorem stereographicDeriv_neg (w h : ℂ) :
    stereographicDeriv w (-h) = -stereographicDeriv w h := by
  funext i
  fin_cases i <;>
    simp only [stereographicDeriv, Complex.neg_re, Complex.neg_im, Fin.reduceFinMk, cons_val,
      Pi.neg_apply] <;>
    ring

private theorem stereographicDeriv_sign (w h : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    stereographicDeriv w (s * h) = s • stereographicDeriv w h := by
  rcases hs with rfl | rfl
  · simp
  · simp [stereographicDeriv_neg]

/-- **The first order equation and the density** for `m(x) = stereographic (w(x₁ + i s x₂))` with
`s = ±1`: `∂₁m = -s m × ∂₂m` and `ρ = 4s |w'|²/(1 + |w|²)²`. -/
theorem stereographic_holomorphic {w : ℂ → ℂ} {w' : ℂ} {x : Fin 2 → ℝ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hw : HasDerivAt w w' ⟨x 0, s * x 1⟩) :
    let m := fun y : Fin 2 → ℝ => stereographic (w ⟨y 0, s * y 1⟩)
    partialDeriv 0 m x = -s • (m x ⨯₃ partialDeriv 1 m x) ∧
      chargeDensity m x
        = s * (4 * Complex.normSq w' / (1 + Complex.normSq (w ⟨x 0, s * x 1⟩)) ^ 2) ∧
      exchangeDensity m x
        = 8 * Complex.normSq w' / (1 + Complex.normSq (w ⟨x 0, s * x 1⟩)) ^ 2 := by
  intro m
  obtain ⟨h0, h1⟩ := partialDeriv_stereographic s hw
  rw [stereographicDeriv_sign _ _ hs, stereographicDeriv_I_mul] at h1
  set z := w ⟨x 0, s * x 1⟩ with hz
  set a := stereographicDeriv z w' with ha
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have horth : stereographic z ⬝ᵥ a = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => z + t * w') w' 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w').const_add z
    have h3 := hasDerivAt_stereographic h2
    have h4 := dotProduct_eq_zero_of_hasDerivAt_unit h3
      fun t => stereographic_dotProduct_self _
    simpa using h4
  have hmm := cross_cross_of_orthogonal (stereographic_dotProduct_self z) horth
  have hm : m x = stereographic z := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, h1, hm, map_smul, hmm, smul_smul, neg_mul, hs2, neg_one_smul, neg_neg]
  · rw [chargeDensity, areaDensity, h0, h1, hm, map_smul, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [triple_product_permutation, triple_product_permutation,
      cross_dot_cross_of_orthogonal (stereographic_dotProduct_self z) horth a, ha,
      stereographicDeriv_dotProduct_self]
  · rw [exchangeDensity, h0, h1, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hs2, one_mul,
      cross_dot_cross_of_orthogonal (stereographic_dotProduct_self z) horth a, ha,
      stereographicDeriv_dotProduct_self]
    ring

/-- The field `stereographic ((z/λ)ⁿ)` for `s = 1` and `stereographic ((z̄/λ)ⁿ)` for `s = -1`. -/
noncomputable def powerSkyrmion (s lam : ℝ) (n : ℕ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  stereographic (((⟨x 0, s * x 1⟩ : ℂ) / lam) ^ n)

theorem contDiff_powerSkyrmion (s lam : ℝ) (n : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (powerSkyrmion s lam n) := by
  have h : ContDiff ℝ k fun x : Fin 2 → ℝ => ((planeCLM s x) / lam) ^ n :=
    (((planeCLM s).contDiff).div_const _).pow n
  simp only [planeCLM_apply] at h
  exact contDiff_stereographic.comp h

/-- The radial profile of the densities of `powerSkyrmion`. -/
noncomputable def powerDensity (lam : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  4 * n ^ 2 * (r / lam) ^ (2 * (n - 1)) / lam ^ 2 / (1 + (r / lam) ^ (2 * n)) ^ 2

private theorem densities_powerSkyrmion {lam : ℝ} (hs : s = 1 ∨ s = -1) (n : ℕ)
    (x : Fin 2 → ℝ) :
    partialDeriv 0 (powerSkyrmion s lam n) x
        = -s • (powerSkyrmion s lam n x ⨯₃ partialDeriv 1 (powerSkyrmion s lam n) x) ∧
      chargeDensity (powerSkyrmion s lam n) x = s * powerDensity lam n (radius x) ∧
      exchangeDensity (powerSkyrmion s lam n) x = 2 * powerDensity lam n (radius x) := by
  have hw : HasDerivAt (fun z : ℂ => (z / lam) ^ n)
      (n * ((⟨x 0, s * x 1⟩ : ℂ) / lam) ^ (n - 1) * (1 / lam)) ⟨x 0, s * x 1⟩ :=
    ((hasDerivAt_id _).div_const (lam : ℂ)).pow n
  obtain ⟨h1, h2, h3⟩ := stereographic_holomorphic hs hw
  have hr : Complex.normSq ((⟨x 0, s * x 1⟩ : ℂ) / lam) = (radius x / lam) ^ 2 := by
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [map_div₀, Complex.normSq_ofReal, Complex.normSq_mk, div_pow, radius_sq, radiusSq,
      Fin.sum_univ_two, sq lam]
    congr 1
    linear_combination (x 1 ^ 2) * hs2
  have e : 4 * Complex.normSq (n * ((⟨x 0, s * x 1⟩ : ℂ) / lam) ^ (n - 1) * (1 / lam))
        / (1 + Complex.normSq (((⟨x 0, s * x 1⟩ : ℂ) / lam) ^ n)) ^ 2
      = powerDensity lam n (radius x) := by
    rw [map_mul, map_mul, map_pow, map_pow, hr, map_div₀, map_one, Complex.normSq_ofReal,
      Complex.normSq_natCast, ← pow_mul, ← pow_mul, powerDensity]
    ring
  refine ⟨h1, ?_, ?_⟩
  · rw [← e]
    exact h2
  · rw [← e]
    refine h3.trans ?_
    ring

/-- `∫ f(|x|)` over the plane for the radial profile: `4πn`. -/
theorem integral_powerDensity {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    ∫ x : Fin 2 → ℝ, powerDensity lam n (radius x) = 4 * π * n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [powerDensity]
  have hd : ∀ r : ℝ, HasDerivAt (fun r => -(2 * n / (1 + (r / lam) ^ (2 * n))))
      (r * powerDensity lam n r) r := fun r => by
    have h0 : 0 < 1 + (r / lam) ^ (2 * n) := by
      have : 0 ≤ (r / lam) ^ (2 * n) := by
        rw [pow_mul]
        positivity
      linarith
    have h1 := ((((hasDerivAt_id r).div_const lam).pow (2 * n)).const_add 1)
    refine (((hasDerivAt_const r (2 * (n : ℝ))).div h1 h0.ne').neg).congr_deriv ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [powerDensity, e1, Nat.add_sub_cancel]
    simp only [Pi.pow_apply, id, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one]
    field_simp
    have h2 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
    linear_combination (r * r ^ (k * 2) * lam⁻¹ ^ (k * 2) * 4 * (k + 1) ^ 2) * h2
  have hlim : Tendsto (fun r : ℝ => -(2 * n / (1 + (r / lam) ^ (2 * n)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (r / lam) ^ (2 * n)) atTop atTop := by
      simp only [pow_mul]
      refine (tendsto_pow_atTop hn.ne').comp ?_
      simp only [div_pow]
      exact (tendsto_pow_atTop two_ne_zero).atTop_div_const (sq_pos_of_ne_zero hlam)
    have h2 := (tendsto_atTop_add_const_left atTop 1 h1).inv_tendsto_atTop.const_mul
      (2 * (n : ℝ))
    rw [mul_zero] at h2
    have h3 := h2.neg
    rw [neg_zero] at h3
    exact h3
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r * powerDensity lam n r := fun r hr => by
    have : 0 ≤ (r / lam) ^ (2 * (n - 1)) := by
      rw [pow_mul]
      positivity
    exact mul_nonneg (le_of_lt hr) (div_nonneg (div_nonneg (mul_nonneg (by positivity) this)
      (sq_nonneg _)) (sq_nonneg _))
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r) hpos hlim
  rw [integral_comp_radius_fin_two (powerDensity lam n)]
  simp only [smul_eq_mul]
  rw [hint, zero_div, zero_pow (by omega), add_zero]
  ring

theorem integrable_powerDensity {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    Integrable fun x : Fin 2 → ℝ => powerDensity lam n (radius x) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [powerDensity]
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_powerDensity hlam n]
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  positivity

/-- **`(z/λ)ⁿ` has the charge `n`**, and `(z̄/λ)ⁿ` the charge `-n`. -/
theorem charge_powerSkyrmion {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ)
    (hs : s = 1 ∨ s = -1) : charge (powerSkyrmion s lam n) = s * n := by
  rw [charge, integral_congr_ae (Eventually.of_forall fun x =>
    (densities_powerSkyrmion hs n x).2.1), integral_const_mul, integral_powerDensity hlam n]
  field_simp

/-- **The energy of these skyrmions is `8πAn` for every size `λ`**: the bound of Belavin and
Polyakov is attained. -/
theorem exchangeEnergy_powerSkyrmion (A : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ)
    (hs : s = 1 ∨ s = -1) :
    Integrable (exchangeDensity (powerSkyrmion s lam n)) ∧
      A * ∫ x, exchangeDensity (powerSkyrmion s lam n) x = 8 * π * A * n := by
  have e : exchangeDensity (powerSkyrmion s lam n)
      = fun x => 2 * powerDensity lam n (radius x) :=
    funext fun x => (densities_powerSkyrmion hs n x).2.2
  rw [e]
  refine ⟨(integrable_powerDensity hlam n).const_mul 2, ?_⟩
  rw [integral_const_mul, integral_powerDensity hlam n]
  ring

/-- The fields `powerSkyrmion` solve the first order equation of Belavin and Polyakov. -/
theorem firstOrder_powerSkyrmion (lam : ℝ) (n : ℕ) (hs : s = 1 ∨ s = -1) (x : Fin 2 → ℝ) :
    partialDeriv 0 (powerSkyrmion s lam n) x
      = -s • (powerSkyrmion s lam n x ⨯₃ partialDeriv 1 (powerSkyrmion s lam n) x) :=
  (densities_powerSkyrmion hs n x).1

end PhysicsMath.CondensedMatter.Micromagnetism
