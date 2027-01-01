module

public import PhysicsMath.Optics.Beams.Paraxial

/-!
# The error of the paraxial equation

The beam `A e^{ikz}` of the paraxial equation differs in `L²` from the exact solution of the
Helmholtz equation with the same data `f` at `z = 0` by at most `(z/(2k³) + 2/k⁴) ‖f''''‖`.

## Physical assumptions
Those of `Paraxial.lean`, with `z ≥ 0` and one transverse dimension.

## Main results
- `norm_exactPhase_sub_le`: the error of each Fourier mode
- `integral_normSq_exactField_sub_le`: **the error of the paraxial equation**

## References
- M. Lax, W. H. Louisell, W. B. McKnight, *From Maxwell to paraxial wave optics*,
  Phys. Rev. A 11, 1365 (1975)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.Optics.Diffraction MeasureTheory SchwartzMap
  FourierTransform
open scoped Real SchwartzMap ENNReal

namespace PhysicsMath.Optics.Beams

/-- **The error of one mode**: the exact and the paraxial phase differ by at most
`(z/(2k³) + 2/k⁴) κ⁴`. -/
theorem norm_exactPhase_sub_le {k z : ℝ} (hk : 0 < k) (hz : 0 ≤ z) (κ : ℝ) :
    ‖exp (I * longitudinalWaveNumber k κ * z) - exp (I * (k * z - κ ^ 2 / (2 * k) * z : ℝ))‖
      ≤ (z / (2 * k ^ 3) + 2 / k ^ 4) * κ ^ 4 := by
  have hz3 : 0 ≤ z / (2 * k ^ 3) := by positivity
  have h24 : (0 : ℝ) ≤ 2 / k ^ 4 := by positivity
  have h4 : 0 ≤ κ ^ 4 := by positivity
  rcases le_or_gt (κ ^ 2) (k ^ 2) with h | h
  · set r := √(k ^ 2 - κ ^ 2) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = k ^ 2 - κ ^ 2 := Real.sq_sqrt (sub_nonneg.2 h)
    have hrk : r ≤ k := by
      refine le_of_sq_le_sq ?_ hk.le
      rw [hr2]
      exact sub_le_self _ (sq_nonneg _)
    have hw : longitudinalWaveNumber k κ = r := by
      rw [longitudinalWaveNumber, ← hr, Real.sqrt_eq_zero'.2 (sub_nonpos.2 h), ofReal_zero,
        mul_zero, add_zero]
    set φ := k * z - κ ^ 2 / (2 * k) * z with hφ
    have e : exp (I * longitudinalWaveNumber k κ * z) - exp (I * (φ : ℝ))
        = exp (I * (φ : ℝ)) * (exp (I * ((r * z - φ : ℝ) : ℂ)) - 1) := by
      rw [hw, mul_sub, mul_one, ← exp_add]
      push_cast
      ring_nf
    have hkr : k - r ≤ κ ^ 2 / k := by
      rw [le_div_iff₀ hk]
      nlinarith
    have hd : r * z - φ = -((k - r) ^ 2 / (2 * k) * z) := by
      have e2 : κ ^ 2 = k ^ 2 - r ^ 2 := by rw [hr2]; ring
      rw [hφ, e2]
      field_simp
      ring
    have hbound : |r * z - φ| ≤ z / (2 * k ^ 3) * κ ^ 4 := by
      rw [hd, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hz)]
      have h1 : (k - r) ^ 2 ≤ (κ ^ 2 / k) ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 hrk) hkr 2
      refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1
        (by positivity)) hz).trans_eq ?_
      field_simp
    rw [e, norm_mul, norm_exp_I_mul_ofReal, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, add_mul]
    exact hbound.trans (le_add_of_nonneg_right (mul_nonneg h24 h4))
  · have h1 : ‖exp (I * longitudinalWaveNumber k κ * z)‖ ≤ 1 := by
      rw [norm_exp, Real.exp_le_one_iff, longitudinalWaveNumber]
      simpa [← ofReal_pow] using mul_nonneg (Real.sqrt_nonneg (κ ^ 2 - k ^ 2)) hz
    have h2 : (2 : ℝ) ≤ 2 / k ^ 4 * κ ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hk 4)]
      have h3 := pow_le_pow_left₀ (sq_nonneg k) h.le 2
      rw [← pow_mul, ← pow_mul] at h3
      exact mul_le_mul_of_nonneg_left h3 two_pos.le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp_I_mul_ofReal, add_mul]
    linarith [mul_nonneg hz3 h4]

/-- The beam `A e^{ikz}` of the paraxial equation. -/
noncomputable def paraxialBeam (k : ℝ) (f : 𝓢(ℝ, ℂ)) (v : Fin 3 → ℝ) : ℂ :=
  paraxialField k f v * planeWaveZ k v

/-- The exact phase factor is at most one in norm, also for evanescent modes. -/
private theorem norm_exp_longitudinalWaveNumber_le {k z : ℝ} (hz : 0 ≤ z) (κ : ℝ) :
    ‖exp (I * longitudinalWaveNumber k κ * z)‖ ≤ 1 := by
  rw [norm_exp, Real.exp_le_one_iff, longitudinalWaveNumber]
  simpa [← ofReal_pow] using mul_nonneg (Real.sqrt_nonneg (κ ^ 2 - k ^ 2)) hz

/-- The difference of the exact field and the paraxial beam is the Fourier integral of the spectrum
times the difference of the two phase factors. -/
private theorem exactField_sub_paraxialBeam (k : ℝ) {z : ℝ} (hz : 0 ≤ z) (f : 𝓢(ℝ, ℂ))
    (x y : ℝ) : exactField k f ![x, y, z] - paraxialBeam k f ![x, y, z]
      = 𝓕⁻ (fun ξ => (exp (I * longitudinalWaveNumber k (2 * π * ξ) * z)
          - exp (I * (k * z - (2 * π * ξ) ^ 2 / (2 * k) * z : ℝ))) * (𝓕 f : 𝓢(ℝ, ℂ)) ξ) x := by
  set F : 𝓢(ℝ, ℂ) := 𝓕 f with hF
  set e1 : ℝ → ℂ := fun ξ => exp (I * longitudinalWaveNumber k (2 * π * ξ) * z) with he1
  set e2 : ℝ → ℂ := fun ξ => exp (I * (k * z - (2 * π * ξ) ^ 2 / (2 * k) * z : ℝ)) with he2
  have hwave : ∀ e : ℝ → ℂ, Continuous e → (∀ ξ, ‖e ξ‖ ≤ 1) →
      Integrable fun ξ => exp (I * (2 * π * ξ * x : ℝ)) * e ξ * F ξ := by
    intro e he hb
    refine F.integrable.norm.mono' (((by fun_prop : Continuous fun ξ : ℝ =>
      exp (I * (2 * π * ξ * x : ℝ))).mul he).mul F.continuous).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, norm_mul, norm_exp_I_mul_ofReal, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb ξ)
  have hE : exactField k f ![x, y, z]
      = ∫ ξ, exp (I * (2 * π * ξ * x : ℝ)) * e1 ξ * F ξ := by
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [he1, ← hF, ← exp_add, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  have hP : paraxialBeam k f ![x, y, z]
      = ∫ ξ, exp (I * (2 * π * ξ * x : ℝ)) * e2 ξ * F ξ := by
    rw [paraxialBeam, paraxialField, planeWaveZ, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [he2, ← hF, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [mul_right_comm, ← exp_add, ← exp_add]
    congr 2
    push_cast
    ring
  have he1c : Continuous e1 := by
    unfold e1 longitudinalWaveNumber
    fun_prop
  rw [hE, hP, ← integral_sub
    (hwave e1 he1c fun ξ => norm_exp_longitudinalWaveNumber_le hz _)
    (hwave e2 (by fun_prop) fun ξ => (norm_exp_I_mul_ofReal _).le), Real.fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  have e : exp (((2 * π * (x * ξ) : ℝ) : ℂ) * I) = exp (I * (2 * π * ξ * x : ℝ)) := by
    congr 1
    push_cast
    ring
  rw [e]
  ring

/-- A derivative multiplies the norm of the Fourier transform by `|2πξ|`. -/
private theorem norm_fourier_derivCLM (u : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    ‖(𝓕 (derivCLM ℂ ℂ u) : 𝓢(ℝ, ℂ)) ξ‖ = |2 * π * ξ| * ‖(𝓕 u : 𝓢(ℝ, ℂ)) ξ‖ := by
  have e : (2 * π * I * ξ : ℂ) = I * ((2 * π * ξ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [fourier_derivCLM_apply, norm_mul, e, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]

/-- **The error of the paraxial equation**: in `L²` across the beam, the paraxial beam differs
from the exact solution with the same data by at most `(z/(2k³) + 2/k⁴) ‖f''''‖`. -/
theorem integral_normSq_exactField_sub_le {k z : ℝ} (hk : 0 < k) (hz : 0 ≤ z) (f : 𝓢(ℝ, ℂ))
    (y : ℝ) :
    ∫ x, ‖exactField k f ![x, y, z] - paraxialBeam k f ![x, y, z]‖ ^ 2
      ≤ (z / (2 * k ^ 3) + 2 / k ^ 4) ^ 2 * ∫ x, ‖iteratedDeriv 4 f x‖ ^ 2 := by
  set C := z / (2 * k ^ 3) + 2 / k ^ 4 with hC
  have hC0 : 0 ≤ C := by positivity
  set F : 𝓢(ℝ, ℂ) := 𝓕 f with hF
  set D : 𝓢(ℝ, ℂ) := derivCLM ℂ ℂ (derivCLM ℂ ℂ (derivCLM ℂ ℂ (derivCLM ℂ ℂ f))) with hD
  set g : ℝ → ℂ := fun ξ => (exp (I * longitudinalWaveNumber k (2 * π * ξ) * z)
    - exp (I * (k * z - (2 * π * ξ) ^ 2 / (2 * k) * z : ℝ))) * F ξ with hg
  have h12 : ∀ ξ, ‖g ξ‖ ≤ 2 * ‖F ξ‖ := by
    intro ξ
    rw [hg, norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    linarith [norm_exp_longitudinalWaveNumber_le (k := k) hz (2 * π * ξ),
      norm_exp_I_mul_ofReal (k * z - (2 * π * ξ) ^ 2 / (2 * k) * z)]
  have hgm : AEStronglyMeasurable g volume := by
    refine (Continuous.mul ?_ F.continuous).aestronglyMeasurable
    unfold longitudinalWaveNumber
    fun_prop
  have hgi : Integrable g :=
    (F.integrable.norm.const_mul 2).mono' hgm (ae_of_all _ h12)
  have hg2 : MemLp g 2 :=
    MemLp.of_le_mul (c := 2) (F.memLp 2 two_ne_zero volume) hgm (ae_of_all _ h12)
  have hdiff : ∀ x, exactField k f ![x, y, z] - paraxialBeam k f ![x, y, z] = 𝓕⁻ g x :=
    fun x => exactField_sub_paraxialBeam k hz f x y
  -- the derivative of fourth order
  have hD4 : ⇑D = iteratedDeriv 4 f := by
    have h : ∀ u : 𝓢(ℝ, ℂ), ⇑(derivCLM ℂ ℂ u) = deriv u := fun u =>
      funext fun x => derivCLM_apply ℂ u x
    simp only [hD, h, iteratedDeriv_succ, iteratedDeriv_zero]
  have hFD : ∀ ξ, ‖(𝓕 D : 𝓢(ℝ, ℂ)) ξ‖ = (2 * π * ξ) ^ 4 * ‖F ξ‖ := by
    intro ξ
    have h4 : |2 * π * ξ| ^ 4 = (2 * π * ξ) ^ 4 := (show Even 4 by decide).pow_abs _
    rw [hD, norm_fourier_derivCLM, norm_fourier_derivCLM, norm_fourier_derivCLM,
      norm_fourier_derivCLM, ← hF, ← h4]
    ring
  have hbound : ∀ ξ, ‖g ξ‖ ^ 2 ≤ C ^ 2 * ‖(𝓕 D : 𝓢(ℝ, ℂ)) ξ‖ ^ 2 := by
    intro ξ
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hFD, hg, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_exactPhase_sub_le hk hz _) (norm_nonneg _)
  have hsq : ∀ u : 𝓢(ℝ, ℂ), Integrable fun ξ => ‖u ξ‖ ^ 2 := fun u =>
    (u.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
  simp only [hdiff]
  rw [integral_norm_sq_fourierInv hgi hg2, ← hD4, ← SchwartzMap.integral_norm_sq_fourier D,
    ← integral_const_mul]
  exact integral_mono (hg2.integrable_norm_pow two_ne_zero) ((hsq _).const_mul _) hbound

end PhysicsMath.Optics.Beams
