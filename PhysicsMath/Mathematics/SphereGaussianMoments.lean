module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Gamma
public import PhysicsMath.Mathematics.UnitSphereUniform

/-!
# The moments of two linear forms over the unit sphere of `ℝᴺ`

For complex vectors `a`, `b` with `a·a = b·b = 1` (without complex conjugation) let `S i j` be the
integral of `(a·n)ⁱ (b·n)ʲ` over the unit vectors `n` of `ℝᴺ`. Then

`(N - 1 + i + j) S (i+1) j = i S (i-1) j + j (a·b) S i (j-1)`.

The proof integrates `(a·x)ⁱ⁺¹ (b·x)ʲ exp (-|x|²/2)` over `ℝᴺ` by parts and then uses polar
coordinates. Pure mathematics; no physical assumption is used.

## Main definitions
- `complexForm a`: the linear form `x ↦ ∑ aₖ xₖ` on `ℝᴺ` with complex coefficients

## Main results
- `integral_complexForm_succ`: the recursion for the moments
-/

@[expose] public section

open MeasureTheory Set Metric Matrix
open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {N : ℕ}

/-! ## Polar coordinates -/

/-- The radial integral `∫ rᴺ⁻¹⁺ᵈ exp (-r²/2) dr`. -/
private noncomputable def radialMoment (N d : ℕ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (N - 1 + d) * Real.exp (-(r ^ 2) / 2)

private theorem radialMoment_eq (N d : ℕ) : radialMoment N d
    = (1 / 2 : ℝ) ^ (-(((N - 1 + d : ℕ) : ℝ) + 1) / 2) * (1 / 2)
      * Real.Gamma ((((N - 1 + d : ℕ) : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((N - 1 + d : ℕ) : ℝ)) (b := 1 / 2)
    two_pos (by have : (0 : ℝ) ≤ ((N - 1 + d : ℕ) : ℝ) := Nat.cast_nonneg _
                linarith) one_half_pos
  rw [← h, radialMoment]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [Real.rpow_natCast, Real.rpow_two]
  congr 2
  ring

private theorem radialMoment_pos (N d : ℕ) : 0 < radialMoment N d := by
  rw [radialMoment_eq]
  have : (0 : ℝ) < (((N - 1 + d : ℕ) : ℝ) + 1) / 2 := by positivity
  have := Real.Gamma_pos_of_pos this
  positivity

private theorem radialMoment_add_two (hN : 1 ≤ N) (d : ℕ) :
    radialMoment N (d + 2) = (N + d) * radialMoment N d := by
  have e : ((N - 1 + (d + 2) : ℕ) : ℝ) = ((N - 1 + d : ℕ) : ℝ) + 2 := by push_cast; ring
  have e2 : ((N - 1 + d : ℕ) : ℝ) + 1 = N + d := by push_cast [Nat.cast_sub hN]; ring
  have h0 : (N + d : ℝ) / 2 ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  rw [radialMoment_eq, radialMoment_eq, e,
    show ((N - 1 + d : ℕ) : ℝ) + 2 + 1 = ((N - 1 + d : ℕ) : ℝ) + 1 + 2 by ring, e2,
    show (N + d + 2 : ℝ) / 2 = (N + d) / 2 + 1 by ring, Real.Gamma_add_one h0,
    show -(N + d + 2 : ℝ) / 2 = -(N + d) / 2 - 1 by ring, Real.rpow_sub_one (by norm_num)]
  ring

private theorem integral_volumeIoiPow (k : ℕ) (f : ℝ → ℝ) :
    ∫ r : Ioi (0 : ℝ), f r ∂.volumeIoiPow k = ∫ r in Ioi (0 : ℝ), r ^ k * f r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtypeVal.pow_const _).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi fun a ↦ Real.toNNReal (a ^ k) • f a]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]

/-- **Polar coordinates** for a function `h` that is homogeneous of degree `d`, with the Gaussian
weight. -/
private theorem integral_homogeneous_mul_exp [NeZero N] {h : EuclideanSpace ℝ (Fin N) → ℂ} {d : ℕ}
    (hh : ∀ (r : ℝ) x, h (r • x) = (r : ℂ) ^ d * h x) :
    ∫ x, h x * (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)
      = (∫ n, h n ∂unitSphereMeasure N) * (radialMoment N d : ℂ) := by
  have hN : (0 : ℕ) < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let E := EuclideanSpace ℝ (Fin N)
  have hdim : Module.finrank ℝ E = N := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; exact hN)
  have h1 : ∫ x : E, h x * (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)
      = ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), h p.1
        * (((p.2 : ℝ) ^ d * Real.exp (-((p.2 : ℝ) ^ 2) / 2) : ℝ) : ℂ)
        ∂(volume : Measure E).toSphere.prod (.volumeIoiPow (N - 1)) := by
    have h2 := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integral_comp
      (Homeomorph.measurableEmbedding _) fun p => h p.1
        * (((p.2 : ℝ) ^ d * Real.exp (-((p.2 : ℝ) ^ 2) / 2) : ℝ) : ℂ)
    rw [hdim] at h2
    have h3 : ∫ x : E, h x * (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)
        = ∫ x : ({(0 : E)}ᶜ : Set E), h x * (Real.exp (-(‖(x : E)‖ ^ 2) / 2) : ℂ)
          ∂(volume : Measure E).comap (↑) := by
      rw [integral_subtype_comap (measurableSet_singleton (0 : E)).compl
        fun x : E => h x * (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ), restrict_compl_singleton]
    rw [← h2, h3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hx : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    have h3 := hh ‖(x : E)‖ (‖(x : E)‖⁻¹ • (x : E))
    rw [smul_inv_smul₀ hx] at h3
    simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [h3]
    push_cast
    ring
  have h4 : ∫ r : Ioi (0 : ℝ), (((r : ℝ) ^ d * Real.exp (-((r : ℝ) ^ 2) / 2) : ℝ) : ℂ)
      ∂.volumeIoiPow (N - 1) = (radialMoment N d : ℂ) := by
    rw [integral_complex_ofReal,
      integral_volumeIoiPow (N - 1) fun r => r ^ d * Real.exp (-(r ^ 2) / 2), radialMoment]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [pow_add, mul_assoc]
  rw [h1, integral_prod_mul (fun n : sphere (0 : E) 1 => h n)
    (fun r : Ioi (0 : ℝ) => (((r : ℝ) ^ d * Real.exp (-((r : ℝ) ^ 2) / 2) : ℝ) : ℂ)), h4,
    unitSphereMeasure, (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map]

/-! ## Integration by parts -/

/-- The linear form `x ↦ ∑ aₖ xₖ` on `ℝᴺ` with complex coefficients. -/
noncomputable def complexForm (a : Fin N → ℂ) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ :=
  ∑ k, a k • (Complex.ofRealCLM ∘L EuclideanSpace.proj k)

theorem complexForm_apply (a : Fin N → ℂ) (x : EuclideanSpace ℝ (Fin N)) :
    complexForm a x = ∑ k, a k * (x k : ℂ) := by
  simp [complexForm]

theorem complexForm_single (a : Fin N → ℂ) (k : Fin N) :
    complexForm a (EuclideanSpace.single k 1) = a k := by
  simp [complexForm_apply, apply_ite Complex.ofReal]

/-- A continuous function with polynomial growth is integrable with the Gaussian weight. -/
private theorem integrable_mul_exp [NeZero N] {F : EuclideanSpace ℝ (Fin N) → ℂ} (hF : Continuous F)
    {C : ℝ} {d : ℕ} (hb : ∀ x, ‖F x‖ ≤ C * ‖x‖ ^ d) :
    Integrable fun x => F x * (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) := by
  have h1 : Integrable fun x : EuclideanSpace ℝ (Fin N) => ‖x‖ ^ d * Real.exp (-(‖x‖ ^ 2) / 2) := by
    have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
      rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne N)
    have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) hdim
    rw [integrable_fun_norm_addHaar volume (f := fun r => r ^ d * Real.exp (-(r ^ 2) / 2))]
    have h2 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) one_half_pos
      (s := ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1 + d : ℕ) : ℝ))
      (neg_one_lt_zero.trans_le (Nat.cast_nonneg _))
    refine h2.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, smul_eq_mul]
    rw [pow_add, mul_assoc]
    congr 3
    ring
  refine (h1.const_mul C).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x) (Real.exp_pos _).le

/-- The derivative of the Gaussian weight in the direction of a coordinate. -/
private theorem fderiv_exp (x : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin N) => (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)) x ∧
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin N) => (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)) x
        (EuclideanSpace.single k 1) = -((x k : ℂ) * (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)) := by
  simp only [div_eq_mul_inv]
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.mul_const (2 : ℝ)⁻¹).exp
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp x h1
  refine ⟨h2.differentiableAt, ?_⟩
  have h3 := congrArg (fun L => L (EuclideanSpace.single k 1)) h2.fderiv
  refine h3.trans ?_
  simp [EuclideanSpace.inner_single_right]
  ring

/-- **The recursion for the moments** of two complex linear forms over the unit sphere. -/
theorem integral_complexForm_succ (hN : 2 ≤ N) {a b : Fin N → ℂ} (ha : a ⬝ᵥ a = 1) (i j : ℕ) :
    (N - 1 + i + j : ℂ)
        * ∫ n, complexForm a n ^ (i + 1) * complexForm b n ^ j ∂unitSphereMeasure N
      = i * (∫ n, complexForm a n ^ (i - 1) * complexForm b n ^ j ∂unitSphereMeasure N)
        + j * (a ⬝ᵥ b) * ∫ n, complexForm a n ^ i * complexForm b n ^ (j - 1)
          ∂unitSphereMeasure N := by
  have : NeZero N := ⟨by omega⟩
  set g : EuclideanSpace ℝ (Fin N) → ℂ := fun x => (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) with hg
  have hhom : ∀ i j : ℕ, ∫ x, complexForm a x ^ i * complexForm b x ^ j * g x
      = (∫ n, complexForm a n ^ i * complexForm b n ^ j ∂unitSphereMeasure N)
        * (radialMoment N (i + j) : ℂ) := fun i j =>
    integral_homogeneous_mul_exp (h := fun x => complexForm a x ^ i * complexForm b x ^ j)
      fun r x => by
        simp only [map_smul, Complex.real_smul]
        ring
  have hbound : ∀ (a : Fin N → ℂ) (i : ℕ) (x : EuclideanSpace ℝ (Fin N)),
      ‖complexForm a x ^ i‖ ≤ ‖complexForm a‖ ^ i * ‖x‖ ^ i := fun a i x => by
    rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((complexForm a).le_opNorm x) i
  have hint : ∀ i j : ℕ, Integrable fun x => complexForm a x ^ i * complexForm b x ^ j * g x :=
    fun i j => by
      refine integrable_mul_exp (C := ‖complexForm a‖ ^ i * ‖complexForm b‖ ^ j) (d := i + j)
        (by fun_prop) fun x => ?_
      rw [norm_mul]
      refine (mul_le_mul (hbound a i x) (hbound b j x) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
  have hx : ∀ k : Fin N, Integrable fun x : EuclideanSpace ℝ (Fin N) =>
      (x k : ℂ) * (complexForm a x ^ i * complexForm b x ^ j * g x) := fun k => by
    have h := integrable_mul_exp (F := fun x : EuclideanSpace ℝ (Fin N) =>
      (x k : ℂ) * (complexForm a x ^ i * complexForm b x ^ j)) (by fun_prop)
      (C := ‖complexForm a‖ ^ i * ‖complexForm b‖ ^ j) (d := 1 + (i + j)) fun x => by
        rw [norm_mul, norm_mul, Complex.norm_real]
        refine (mul_le_mul (PiLp.norm_apply_le x k) (mul_le_mul (hbound a i x) (hbound b j x)
          (norm_nonneg _) (by positivity)) (by positivity) (norm_nonneg _)).trans_eq ?_
        ring
    simpa only [mul_assoc] using h
  -- integration by parts in the direction `k`
  have hibp : ∀ k : Fin N, ∫ x, (x k : ℂ) * (complexForm a x ^ i * complexForm b x ^ j * g x)
      = i * a k * (∫ x, complexForm a x ^ (i - 1) * complexForm b x ^ j * g x)
        + j * b k * ∫ x, complexForm a x ^ i * complexForm b x ^ (j - 1) * g x := by
    intro k
    set e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single k 1 with he
    have hm : ∀ x, DifferentiableAt ℝ (fun x => complexForm a x ^ i * complexForm b x ^ j) x ∧
        fderiv ℝ (fun x => complexForm a x ^ i * complexForm b x ^ j) x e
          = i * a k * (complexForm a x ^ (i - 1) * complexForm b x ^ j)
            + j * b k * (complexForm a x ^ i * complexForm b x ^ (j - 1)) := fun x => by
      have h := ((complexForm a).hasFDerivAt (x := x).pow i).mul
        ((complexForm b).hasFDerivAt (x := x).pow j)
      refine ⟨h.differentiableAt, ?_⟩
      refine (congrArg (fun L => L e) h.fderiv).trans ?_
      simp [he, complexForm_single]
      ring
    have h2 : ∀ x, fderiv ℝ g x e = -((x k : ℂ) * g x) := fun x => (fderiv_exp x k).2
    have h3 : ∀ x, (complexForm a x ^ i * complexForm b x ^ j) * fderiv ℝ g x e
        = -((x k : ℂ) * (complexForm a x ^ i * complexForm b x ^ j * g x)) := fun x => by
      rw [h2]; ring
    have h4 : ∀ x, fderiv ℝ (fun x => complexForm a x ^ i * complexForm b x ^ j) x e * g x
        = i * a k * (complexForm a x ^ (i - 1) * complexForm b x ^ j * g x)
          + j * b k * (complexForm a x ^ i * complexForm b x ^ (j - 1) * g x) := fun x => by
      rw [(hm x).2]; ring
    have h5 := (hint (i - 1) j).const_mul (i * a k)
    have h6 := (hint i (j - 1)).const_mul (j * b k)
    have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) (v := e)
      (f := fun x => complexForm a x ^ i * complexForm b x ^ j) (g := g)
      (by simp only [h4]; exact h5.add h6) (by simp only [h3]; exact (hx k).neg) (hint i j)
      (fun x _ => (hm x).1) fun x _ => (fderiv_exp x k).1
    simp only [h3, h4] at h1
    rw [integral_neg, integral_add h5 h6, integral_const_mul, integral_const_mul] at h1
    exact neg_injective h1
  have hsum : ∫ x, complexForm a x ^ (i + 1) * complexForm b x ^ j * g x
      = i * (∫ x, complexForm a x ^ (i - 1) * complexForm b x ^ j * g x)
        + j * (a ⬝ᵥ b) * ∫ x, complexForm a x ^ i * complexForm b x ^ (j - 1) * g x := by
    have e1 : ∀ x, complexForm a x ^ (i + 1) * complexForm b x ^ j * g x
        = ∑ k, a k * ((x k : ℂ) * (complexForm a x ^ i * complexForm b x ^ j * g x)) := fun x => by
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← complexForm_apply]
      ring
    simp only [e1]
    rw [integral_finsetSum _ fun k _ => (hx k).const_mul _]
    simp only [integral_const_mul, hibp, mul_add, Finset.sum_add_distrib, dotProduct]
    set I := ∫ x, complexForm a x ^ (i - 1) * complexForm b x ^ j * g x
    set J := ∫ x, complexForm a x ^ i * complexForm b x ^ (j - 1) * g x
    have e2 : ∑ k, a k * (i * a k * I) = i * I := by
      rw [← mul_one (i * I), ← ha, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e2, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hhom, hhom, hhom] at hsum
  have hR : ∀ d, radialMoment N (d + 2) = (N + d) * radialMoment N d :=
    radialMoment_add_two (by omega)
  have hpos : ∀ d, (radialMoment N d : ℂ) ≠ 0 := fun d =>
    Complex.ofReal_ne_zero.2 (radialMoment_pos N d).ne'
  rcases i with _ | i
  · rcases j with _ | j
    · simp only [Nat.cast_zero, zero_mul, add_zero] at hsum ⊢
      rw [(mul_eq_zero.1 hsum).resolve_right (hpos _), mul_zero]
    · refine mul_right_cancel₀ (hpos j) ?_
      have h := hR j
      rw [show 0 + 1 + (j + 1) = j + 2 by ring, h, Nat.add_sub_cancel, zero_add j] at hsum
      push_cast at hsum ⊢
      linear_combination hsum
  · refine mul_right_cancel₀ (hpos (i + j)) ?_
    have h := hR (i + j)
    have e1 : (j : ℂ) * (a ⬝ᵥ b) * ((∫ n, complexForm a n ^ (i + 1) * complexForm b n ^ (j - 1)
        ∂unitSphereMeasure N) * (radialMoment N (i + 1 + (j - 1)) : ℂ))
        = j * (a ⬝ᵥ b) * ((∫ n, complexForm a n ^ (i + 1) * complexForm b n ^ (j - 1)
        ∂unitSphereMeasure N) * (radialMoment N (i + j) : ℂ)) := by
      rcases j with _ | j
      · simp
      · rw [Nat.add_sub_cancel, show i + 1 + j = i + (j + 1) by ring]
    rw [show i + 1 + 1 + j = i + j + 2 by ring, h, e1, Nat.add_sub_cancel] at hsum
    push_cast at hsum ⊢
    linear_combination hsum

end PhysicsMath.Mathematics
