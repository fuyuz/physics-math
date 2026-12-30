module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Algebra.Order.Field.Pointwise
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhysicsMath.Mathematics.CoulombGradientBound

/-!
# Pekar's functional: strong coupling in three dimensions

For strong coupling the lattice follows the electron, and the energy is that of an electron which
attracts itself through the polarization that it causes (`ħ = m = ω = 1`):

`E_α(φ) = ½ ∫ |∇φ|² - (α/√2) ∬ φ(x)² φ(y)²/|x - y|`, `∫ φ² = 1`.

Here `φ` runs through the real `C¹` functions with `∫ φ² = 1` and square integrable derivatives;
all integrals that occur are shown to converge.

The dependence on `α` is exact: `inf E_α = α² inf E_1`. The infimum is at least `-α²/4`
(`PekarGaussian.lean` has the upper bound `-α²/(3π)`).

## Physical input
The functional is an input: Pekar's approximation, valid for strong coupling (that the ground state
energy of the polaron divided by `α²` tends to its infimum is the theorem of Lieb and Thomas, not
covered). No new postulate.

## Main definitions
- `IsPekarState φ`, `pekarKinetic φ`, `pekarCoulomb φ`, `pekarEnergy α φ`, `pekarInfimum α`
- `pekarScale l φ`: `l^{3/2} φ(l x)`

## Main results
- `integrable_pekarCoulomb`, `integrable_pekarCoulomb_prod`
- `pekarCoulomb_le`: `∬ φ² φ²/|x - y| ≤ ‖∇φ‖`
- `neg_sq_div_four_le_pekarEnergy`: **`E_α(φ) ≥ -α²/4`**
- `pekarEnergy_pekarScale`: `E_α(φ_α) = α² E_1(φ)`
- `pekarInfimum_eq`: **`inf E_α = α² inf E_1`**

## Not covered
The existence and uniqueness of the minimizer (Lieb), the theorem of Lieb and Thomas, and the
functional integrals of Feynman and of Donsker and Varadhan.

## References
- E. H. Lieb, *Existence and Uniqueness of the Minimizing Solution of Choquard's Nonlinear
  Equation*, Stud. Appl. Math. 57, 93 (1977) (not covered)
- E. H. Lieb, L. E. Thomas, *Exact Ground State Energy of the Strong-Coupling Polaron*,
  Commun. Math. Phys. 183, 511 (1997) (not covered)
-/

@[expose] public section

open MeasureTheory Real PhysicsMath.Mathematics
open scoped Pointwise

namespace PhysicsMath.CondensedMatter.ElectronPhonon

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- A normalized real `C¹` function on `ℝ³` with square integrable derivatives. -/
structure IsPekarState (φ : E₃ → ℝ) : Prop where
  /-- `φ` is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 φ
  /-- `φ²` is integrable. -/
  integrable_sq : Integrable fun x => φ x ^ 2
  /-- `φ` is normalized. -/
  normalized : ∫ x, φ x ^ 2 = 1
  /-- The derivatives are square integrable. -/
  integrable_deriv_sq : ∀ i : Fin 3,
    Integrable fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) ^ 2

/-- `∫ |∇φ|²`. -/
noncomputable def pekarKinetic (φ : E₃ → ℝ) : ℝ := ∫ x, gradientSq φ x

/-- `∬ φ(x)² φ(y)²/|x - y| dx dy`. -/
noncomputable def pekarCoulomb (φ : E₃ → ℝ) : ℝ := ∫ y, φ y ^ 2 * ∫ x, φ x ^ 2 / ‖x - y‖

/-- **Pekar's functional** `½ ∫ |∇φ|² - (α/√2) ∬ φ² φ²/|x - y|`. -/
noncomputable def pekarEnergy (α : ℝ) (φ : E₃ → ℝ) : ℝ :=
  pekarKinetic φ / 2 - α / √2 * pekarCoulomb φ

/-- The lowest value of Pekar's functional. -/
noncomputable def pekarInfimum (α : ℝ) : ℝ := sInf (pekarEnergy α '' {φ | IsPekarState φ})

theorem pekarKinetic_nonneg (φ : E₃ → ℝ) : 0 ≤ pekarKinetic φ :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {φ : E₃ → ℝ}

private theorem potential_nonneg (φ : E₃ → ℝ) (y : E₃) : 0 ≤ ∫ x, φ x ^ 2 / ‖x - y‖ :=
  integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)

theorem pekarCoulomb_nonneg (φ : E₃ → ℝ) : 0 ≤ pekarCoulomb φ :=
  integral_nonneg fun y => mul_nonneg (sq_nonneg _) (potential_nonneg φ y)

private theorem potential_le (h : IsPekarState φ) (y : E₃) :
    ∫ x, φ x ^ 2 / ‖x - y‖ ≤ √(pekarKinetic φ) := by
  have h1 := integral_sq_div_dist_le h.contDiff h.integrable_sq h.integrable_deriv_sq y
  rwa [h.normalized, mul_one] at h1

/-- The integrand of the Coulomb energy is integrable. -/
theorem integrable_pekarCoulomb (h : IsPekarState φ) :
    Integrable fun y => φ y ^ 2 * ∫ x, φ x ^ 2 / ‖x - y‖ := by
  have hm : AEStronglyMeasurable (fun y => ∫ x, φ x ^ 2 / ‖x - y‖) volume := by
    have hc := h.contDiff.continuous.measurable
    have h1 : StronglyMeasurable fun p : E₃ × E₃ => φ p.2 ^ 2 / ‖p.2 - p.1‖ :=
      (((hc.comp measurable_snd).pow_const 2).div
        (measurable_snd.sub measurable_fst).norm).stronglyMeasurable
    exact h1.integral_prod_right'.aestronglyMeasurable
  refine h.integrable_sq.mul_bdd (c := √(pekarKinetic φ)) hm (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (potential_nonneg φ y)]
  exact potential_le h y

/-- The Coulomb energy is a convergent integral over pairs of points. -/
theorem integrable_pekarCoulomb_prod (h : IsPekarState φ) :
    Integrable (fun p : E₃ × E₃ => φ p.2 ^ 2 * (φ p.1 ^ 2 / ‖p.1 - p.2‖))
      (volume.prod volume) := by
  have hc := h.contDiff.continuous.measurable
  have hm : AEStronglyMeasurable (fun p : E₃ × E₃ => φ p.2 ^ 2 * (φ p.1 ^ 2 / ‖p.1 - p.2‖))
      (volume.prod volume) :=
    (((hc.comp measurable_snd).pow_const 2).mul (((hc.comp measurable_fst).pow_const 2).div
      (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable
  refine (integrable_prod_iff' hm).2 ⟨ae_of_all _ fun y => ?_, ?_⟩
  · exact (integrable_sq_div_dist h.contDiff h.integrable_sq h.integrable_deriv_sq y).const_mul
      (φ y ^ 2)
  · refine (integrable_pekarCoulomb h).congr (ae_of_all _ fun y => ?_)
    change φ y ^ 2 * ∫ x, φ x ^ 2 / ‖x - y‖ = ∫ x, ‖φ y ^ 2 * (φ x ^ 2 / ‖x - y‖)‖
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (div_nonneg (sq_nonneg _) (norm_nonneg _)))).symm)

/-- **The Coulomb energy is bounded by the gradient**: `∬ φ²φ²/|x - y| ≤ ‖∇φ‖`. -/
theorem pekarCoulomb_le (h : IsPekarState φ) : pekarCoulomb φ ≤ √(pekarKinetic φ) := by
  have h1 : pekarCoulomb φ ≤ ∫ y, φ y ^ 2 * √(pekarKinetic φ) :=
    integral_mono (integrable_pekarCoulomb h) (h.integrable_sq.mul_const _) fun y =>
      mul_le_mul_of_nonneg_left (potential_le h y) (sq_nonneg _)
  rwa [integral_mul_const, h.normalized, one_mul] at h1

/-- **The lower bound** `E_α(φ) ≥ -α²/4`. -/
theorem neg_sq_div_four_le_pekarEnergy (α : ℝ) (h : IsPekarState φ) :
    -α ^ 2 / 4 ≤ pekarEnergy α φ := by
  rw [pekarEnergy]
  have h1 := pekarKinetic_nonneg φ
  have h2 := pekarCoulomb_nonneg φ
  have h3 := pekarCoulomb_le h
  have h4 : √(pekarKinetic φ) ^ 2 = pekarKinetic φ := sq_sqrt h1
  have h5 : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by rw [inv_pow, sq_sqrt zero_le_two, one_div]
  rcases le_or_gt 0 α with hα | hα
  · have h6 := mul_le_mul_of_nonneg_left h3 (div_nonneg hα (sqrt_nonneg 2))
    have h7 := sq_nonneg (√(pekarKinetic φ) - α * (√2)⁻¹)
    rw [div_eq_mul_inv α] at h6 ⊢
    have e : (√(pekarKinetic φ) - α * (√2)⁻¹) ^ 2
        = pekarKinetic φ - 2 * (α * (√2)⁻¹ * √(pekarKinetic φ)) + α ^ 2 / 2 := by
      rw [sub_sq, h4, mul_pow, h5]
      ring
    linarith
  · have h6 : α / √2 * pekarCoulomb φ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hα.le (sqrt_nonneg _)) h2
    have h7 := sq_nonneg α
    linarith

/-! ### Scaling -/

/-- The scaled function `l^{3/2} φ(l x)`. -/
noncomputable def pekarScale (l : ℝ) (φ : E₃ → ℝ) (x : E₃) : ℝ := √(l ^ 3) * φ (l • x)

private theorem integral_comp_smul_three {l : ℝ} (hl : 0 < l) (g : E₃ → ℝ) :
    ∫ x, g (l • x) = (l ^ 3)⁻¹ * ∫ x, g x := by
  rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (inv_pos.2 (pow_pos hl 3))]

private theorem pekarScale_sq {l : ℝ} (hl : 0 ≤ l) (φ : E₃ → ℝ) (x : E₃) :
    pekarScale l φ x ^ 2 = l ^ 3 * φ (l • x) ^ 2 := by
  rw [pekarScale, mul_pow, sq_sqrt (pow_nonneg hl 3)]

private theorem fderiv_pekarScale (l : ℝ) (h : ContDiff ℝ 1 φ) (x v : E₃) :
    fderiv ℝ (pekarScale l φ) x v = √(l ^ 3) * (l * fderiv ℝ φ (l • x) v) := by
  have h1 : HasFDerivAt (fun y : E₃ => l • y) (l • ContinuousLinearMap.id ℝ E₃) x :=
    (hasFDerivAt_id x).const_smul l
  have h2 := ((h.differentiable one_ne_zero (l • x)).hasFDerivAt.comp x h1).const_mul √(l ^ 3)
  have e : pekarScale l φ = fun y => √(l ^ 3) * (φ ∘ fun z => l • z) y := rfl
  rw [e, h2.fderiv]
  simp

/-- The scaled function is again a state. -/
theorem isPekarState_pekarScale {l : ℝ} (hl : 0 < l) (h : IsPekarState φ) :
    IsPekarState (pekarScale l φ) := by
  refine ⟨contDiff_const.mul (h.contDiff.comp (contDiff_const_smul l)), ?_, ?_, fun i => ?_⟩
  · simp only [pekarScale_sq hl.le]
    exact (h.integrable_sq.comp_smul hl.ne').const_mul _
  · simp only [pekarScale_sq hl.le]
    rw [integral_const_mul, integral_comp_smul_three hl (fun x => φ x ^ 2), h.normalized, mul_one,
      mul_inv_cancel₀ (pow_ne_zero 3 hl.ne')]
  · simp only [fderiv_pekarScale l h.contDiff, mul_pow]
    exact (((h.integrable_deriv_sq i).comp_smul hl.ne').const_mul _).const_mul _

theorem pekarKinetic_pekarScale {l : ℝ} (hl : 0 < l) (h : ContDiff ℝ 1 φ) :
    pekarKinetic (pekarScale l φ) = l ^ 2 * pekarKinetic φ := by
  have e : ∀ x, gradientSq (pekarScale l φ) x = l ^ 3 * l ^ 2 * gradientSq φ (l • x) := by
    intro x
    rw [gradientSq, gradientSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_pekarScale l h, mul_pow, mul_pow, sq_sqrt (pow_nonneg hl.le 3), mul_assoc]
  rw [pekarKinetic, pekarKinetic]
  simp only [e]
  rw [integral_const_mul, integral_comp_smul_three hl (gradientSq φ)]
  have := hl.ne'
  field_simp

theorem pekarCoulomb_pekarScale {l : ℝ} (hl : 0 < l) :
    pekarCoulomb (pekarScale l φ) = l * pekarCoulomb φ := by
  have hin : ∀ y, ∫ x, pekarScale l φ x ^ 2 / ‖x - y‖
      = l * ∫ x, φ x ^ 2 / ‖x - l • y‖ := by
    intro y
    have e : ∀ x, pekarScale l φ x ^ 2 / ‖x - y‖
        = l ^ 3 * l * (φ (l • x) ^ 2 / ‖l • x - l • y‖) := by
      intro x
      rw [pekarScale_sq hl.le, ← smul_sub, norm_smul, Real.norm_of_nonneg hl.le]
      have := hl.ne'
      field_simp
    simp only [e]
    rw [integral_const_mul, integral_comp_smul_three hl (fun z => φ z ^ 2 / ‖z - l • y‖)]
    have := hl.ne'
    field_simp
  have e : ∀ y, pekarScale l φ y ^ 2 * (l * ∫ x, φ x ^ 2 / ‖x - l • y‖)
      = l ^ 3 * l * (φ (l • y) ^ 2 * ∫ x, φ x ^ 2 / ‖x - l • y‖) := by
    intro y
    rw [pekarScale_sq hl.le]
    ring
  rw [pekarCoulomb, pekarCoulomb]
  simp only [hin, e]
  rw [integral_const_mul,
    integral_comp_smul_three hl (fun z => φ z ^ 2 * ∫ x, φ x ^ 2 / ‖x - z‖)]
  have := hl.ne'
  field_simp

/-- **Scaling**: `E_α(φ_α) = α² E_1(φ)`. -/
theorem pekarEnergy_pekarScale {α : ℝ} (hα : 0 < α) (h : ContDiff ℝ 1 φ) :
    pekarEnergy α (pekarScale α φ) = α ^ 2 * pekarEnergy 1 φ := by
  rw [pekarEnergy, pekarEnergy, pekarKinetic_pekarScale hα h, pekarCoulomb_pekarScale hα]
  ring

private theorem pekarScale_pekarScale_inv {l : ℝ} (hl : 0 < l) (φ : E₃ → ℝ) :
    pekarScale l (pekarScale l⁻¹ φ) = φ := by
  funext x
  rw [pekarScale, pekarScale, smul_smul, inv_mul_cancel₀ hl.ne', one_smul, ← mul_assoc,
    ← sqrt_mul (pow_nonneg hl.le 3), ← mul_pow, mul_inv_cancel₀ hl.ne', one_pow, sqrt_one,
    one_mul]

/-- **The infimum is `α²` times that for `α = 1`.** -/
theorem pekarInfimum_eq {α : ℝ} (hα : 0 < α) : pekarInfimum α = α ^ 2 * pekarInfimum 1 := by
  have h : pekarEnergy α '' {φ | IsPekarState φ}
      = α ^ 2 • (pekarEnergy 1 '' {φ | IsPekarState φ}) := by
    ext e
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      have h1 := isPekarState_pekarScale (inv_pos.2 hα) hφ
      refine ⟨_, ⟨pekarScale α⁻¹ φ, h1, rfl⟩, ?_⟩
      have h2 := pekarEnergy_pekarScale hα h1.contDiff
      rw [pekarScale_pekarScale_inv hα] at h2
      exact h2.symm
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      exact ⟨pekarScale α φ, isPekarState_pekarScale hα hφ,
        pekarEnergy_pekarScale hα hφ.contDiff⟩
  rw [pekarInfimum, pekarInfimum, h, Real.sInf_smul_of_nonneg (sq_nonneg α), smul_eq_mul]

end PhysicsMath.CondensedMatter.ElectronPhonon
