module

public import PhysicsMath.Mathematics.LayerColumns
public import PhysicsMath.Mathematics.PlaneFourier

/-!
# Fourier coefficients of fields in a periodic layer, height by height

The coefficients in `(x₁, x₂)` of a field at a fixed time and height, their derivatives, and the
way an estimate for every wave number gives an estimate for the field. Pure analysis; no physical
assumption is used.

## Main definitions
- `layerCoeff L₁ L₂ F t z k`

## Main results
- `hasDerivAt_layerCoeff`: the derivative in the height is the coefficient of `∂₃F`
- `layerCoeff_partialDeriv_one`, `_two`: horizontal derivatives multiply by `2πik/L`
- `integral_le_of_forall_modes`: an estimate mode by mode gives an estimate of the sum
- `layerIntegral_sq_le_of_mean_zero`: **Poincaré's inequality** for a periodic field with mean
  zero in the layer `0 ≤ x₃ ≤ 1`
-/

@[expose] public section

open MeasureTheory Set Real Complex intervalIntegral Filter
open scoped ComplexConjugate Topology

namespace PhysicsMath.Mathematics

variable {L₁ L₂ t z : ℝ} {F G : (Fin 4 → ℝ) → ℝ}

/-- The Fourier coefficient of `F` in `(x₁, x₂)` at the time `t` and the height `z`. -/
noncomputable def layerCoeff (L₁ L₂ : ℝ) (F : (Fin 4 → ℝ) → ℝ) (t z : ℝ) (k : ℤ × ℤ) : ℂ :=
  planeCoeff L₁ L₂ (fun x y => F (layerPoint t x y z)) k

private theorem continuous_slice (hF : Continuous F) (t z : ℝ) :
    Continuous (Function.uncurry fun x y => F (layerPoint t x y z)) :=
  hF.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

private theorem continuous_integrand (hF : Continuous F) (L₁ L₂ t : ℝ) (k : ℤ × ℤ) :
    Continuous fun q : (ℝ × ℝ) × ℝ => waveFactor L₁ k.1 q.1.2
      * (waveFactor L₂ k.2 q.2 * (F (layerPoint t q.1.2 q.2 q.1.1) : ℂ)) :=
  ((continuous_waveFactor _ _).comp (continuous_snd.comp continuous_fst)).mul
    (((continuous_waveFactor _ _).comp continuous_snd).mul (continuous_ofReal.comp
      (hF.comp (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))))

private theorem continuous_inner (hF : Continuous F) (L₁ L₂ t : ℝ) (k : ℤ × ℤ) :
    Continuous fun q : ℝ × ℝ => ∫ y in (0 : ℝ)..L₂,
      waveFactor L₁ k.1 q.2 * (waveFactor L₂ k.2 y * (F (layerPoint t q.2 y q.1) : ℂ)) :=
  continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (q : ℝ × ℝ) y => waveFactor L₁ k.1 q.2
      * (waveFactor L₂ k.2 y * (F (layerPoint t q.2 y q.1) : ℂ)))
    (continuous_integrand hF L₁ L₂ t k) 0 L₂

theorem continuous_layerCoeff (hF : Continuous F) (L₁ L₂ t : ℝ) (k : ℤ × ℤ) :
    Continuous fun z => layerCoeff L₁ L₂ F t z k :=
  (continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z x => ∫ y in (0 : ℝ)..L₂,
      waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * (F (layerPoint t x y z) : ℂ)))
    (continuous_inner hF L₁ L₂ t k) 0 L₁).const_smul ((L₁ * L₂)⁻¹ : ℝ)

/-- The derivative of a coefficient in the height. -/
theorem hasDerivAt_layerCoeff (hF : ContDiff ℝ 1 F) (L₁ L₂ t z : ℝ) (k : ℤ × ℤ) :
    HasDerivAt (fun z => layerCoeff L₁ L₂ F t z k)
      (layerCoeff L₁ L₂ (partialDeriv 3 F) t z k) z := by
  have hF' := continuous_partialDeriv (i := 3) hF
  refine HasDerivAt.const_smul ((L₁ * L₂)⁻¹ : ℝ) ?_
  refine hasDerivAt_intervalIntegral_of_continuous_uncurry
    (F := fun z x => ∫ y in (0 : ℝ)..L₂,
      waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * (F (layerPoint t x y z) : ℂ)))
    (F' := fun z x => ∫ y in (0 : ℝ)..L₂,
      waveFactor L₁ k.1 x
        * (waveFactor L₂ k.2 y * ((partialDeriv 3 F (layerPoint t x y z) : ℝ) : ℂ)))
    (continuous_inner hF.continuous L₁ L₂ t k) (continuous_inner hF' L₁ L₂ t k)
    (fun z x => ?_) 0 L₁ z
  have c : ∀ {H : (Fin 4 → ℝ) → ℝ}, Continuous H → Continuous (Function.uncurry fun z y =>
      waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * (H (layerPoint t x y z) : ℂ))) := fun hH =>
    continuous_const.mul (((continuous_waveFactor _ _).comp continuous_snd).mul
      (continuous_ofReal.comp (hH.comp
        (continuous_layerPoint (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))))
  exact hasDerivAt_intervalIntegral_of_continuous_uncurry (c hF.continuous) (c hF')
    (fun z y => (((hasDerivAt_comp_three (hF.differentiable one_ne_zero) t x y z).ofReal_comp
      ).const_mul _).const_mul _) 0 L₂ z

theorem layerCoeff_partialDeriv_one (hL₁ : 0 < L₁) (hF : ContDiff ℝ 1 F)
    (hp : IsCellPeriodic L₁ L₂ F) (t z : ℝ) (k : ℤ × ℤ) :
    layerCoeff L₁ L₂ (partialDeriv 1 F) t z k
      = (2 * π * k.1 / L₁ : ℝ) * I * layerCoeff L₁ L₂ F t z k :=
  planeCoeff_derivative_fst hL₁ (continuous_slice hF.continuous t z)
    (continuous_slice (continuous_partialDeriv hF) t z)
    (fun x y => hasDerivAt_comp_one (hF.differentiable one_ne_zero) t x y z)
    (fun y => hp.layerPoint_one t y z) k

theorem layerCoeff_partialDeriv_two (hL₂ : 0 < L₂) (hF : ContDiff ℝ 1 F)
    (hp : IsCellPeriodic L₁ L₂ F) (t z : ℝ) (k : ℤ × ℤ) :
    layerCoeff L₁ L₂ (partialDeriv 2 F) t z k
      = (2 * π * k.2 / L₂ : ℝ) * I * layerCoeff L₁ L₂ F t z k :=
  planeCoeff_derivative_snd hL₂ (continuous_slice (continuous_partialDeriv hF) t z)
    (fun x y => hasDerivAt_comp_two (hF.differentiable one_ne_zero) t x y z)
    (fun x => hp.layerPoint_two t x z) k

theorem layerCoeff_add (hF : Continuous F) (hG : Continuous G) (t z : ℝ) (k : ℤ × ℤ) :
    layerCoeff L₁ L₂ (fun x => F x + G x) t z k
      = layerCoeff L₁ L₂ F t z k + layerCoeff L₁ L₂ G t z k := by
  have h := planeCoeff_add_mul (L₁ := L₁) (L₂ := L₂) (continuous_slice hF t z)
    (continuous_slice hG t z) 1 k
  simp only [one_mul, Complex.ofReal_one] at h
  exact h

/-- The coefficients of a function that vanishes on the cross-section vanish. -/
theorem layerCoeff_eq_zero (h : ∀ x y, F (layerPoint t x y z) = 0) (k : ℤ × ℤ) :
    layerCoeff L₁ L₂ F t z k = 0 := by
  simp [layerCoeff, planeCoeff, h]

theorem hasSum_norm_sq_layerCoeff (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hF : Continuous F) (t z : ℝ) :
    HasSum (fun k => ‖layerCoeff L₁ L₂ F t z k‖ ^ 2)
      ((L₁ * L₂)⁻¹ * planeIntegral L₁ L₂ (fun x => F x ^ 2) t z) :=
  hasSum_norm_sq_planeCoeff hL₁ hL₂ (continuous_slice hF t z)

theorem hasSum_re_layerCoeff (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hF : Continuous F)
    (hG : Continuous G) (t z : ℝ) :
    HasSum (fun k => (conj (layerCoeff L₁ L₂ F t z k) * layerCoeff L₁ L₂ G t z k).re)
      ((L₁ * L₂)⁻¹ * planeIntegral L₁ L₂ (fun x => F x * G x) t z) :=
  hasSum_re_planeCoeff hL₁ hL₂ (continuous_slice hF t z) (continuous_slice hG t z)

/-- **Bessel's inequality** for a finite set of wave numbers. -/
theorem sum_norm_sq_layerCoeff_le (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hF : Continuous F) (t z : ℝ)
    (s : Finset (ℤ × ℤ)) : ∑ k ∈ s, ‖layerCoeff L₁ L₂ F t z k‖ ^ 2
      ≤ (L₁ * L₂)⁻¹ * planeIntegral L₁ L₂ (fun x => F x ^ 2) t z :=
  sum_le_hasSum s (fun _ _ => sq_nonneg _) (hasSum_norm_sq_layerCoeff hL₁ hL₂ hF t z)

/-- **From the modes to the field**: if for every wave number `∫ Qₖ ≤ λ ∫ Gₖ`, the `Qₖ` add up to
`Q` with bounded partial sums and the partial sums of the `Gₖ` are at most `G`, then
`∫ Q ≤ λ ∫ G`. -/
theorem integral_le_of_forall_modes {ι : Type*} [Countable ι] {Q P : ι → ℝ → ℝ}
    {Qt Pt B : ℝ → ℝ} {c a b : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hQ : ∀ k, Continuous (Q k))
    (hP : ∀ k, Continuous (P k)) (hPt : Continuous Pt) (hB : Continuous B)
    (mode : ∀ k, ∫ z in a..b, Q k z ≤ c * ∫ z in a..b, P k z)
    (sum : ∀ z, HasSum (fun k => Q k z) (Qt z))
    (bound : ∀ (s : Finset ι) z, |∑ k ∈ s, Q k z| ≤ B z)
    (bessel : ∀ (s : Finset ι) z, ∑ k ∈ s, P k z ≤ Pt z) :
    ∫ z in a..b, Qt z ≤ c * ∫ z in a..b, Pt z := by
  have lim : Tendsto (fun s : Finset ι => ∫ z in a..b, ∑ k ∈ s, Q k z) atTop
      (𝓝 (∫ z in a..b, Qt z)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun s =>
        (continuous_finsetSum s fun k _ => hQ k).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ fun z _ => bound s z)
      (hB.intervalIntegrable _ _) (ae_of_all _ fun z _ => sum z)
  refine le_of_tendsto' lim fun s => ?_
  rw [intervalIntegral.integral_finsetSum fun k _ => (hQ k).intervalIntegrable _ _]
  refine (Finset.sum_le_sum fun k _ => mode k).trans ?_
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ =>
    (hP k).intervalIntegrable _ _]
  exact mul_le_mul_of_nonneg_left (integral_mono_on hab
    ((continuous_finsetSum s fun k _ => hP k).intervalIntegrable _ _)
    (hPt.intervalIntegrable _ _) fun z _ => bessel s z) hc

/-- The integral of the square of the norm of a complex function is at most that of its derivative
if the function has mean zero on `[0, 1]`. -/
private theorem integral_norm_sq_le_of_mean_zero {w w' : ℝ → ℂ} (hw : ∀ z, HasDerivAt w (w' z) z)
    (hw' : Continuous w') (h0 : ∫ z in (0 : ℝ)..1, w z = 0) :
    ∫ z in (0 : ℝ)..1, ‖w z‖ ^ 2 ≤ ∫ z in (0 : ℝ)..1, ‖w' z‖ ^ 2 := by
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun z => (hw z).continuousAt
  have real : ∀ L : ℂ →L[ℝ] ℝ, ∫ z in (0 : ℝ)..1, L (w z) ^ 2
      ≤ ∫ z in (0 : ℝ)..1, L (w' z) ^ 2 := by
    intro L
    have hd : ∀ z, HasDerivAt (fun z => L (w z)) (L (w' z)) z := fun z =>
      L.hasFDerivAt.comp_hasDerivAt z (hw z)
    have e : deriv (fun z => L (w z)) = fun z => L (w' z) := funext fun z => (hd z).deriv
    have h1 : ContDiff ℝ 1 fun z => L (w z) :=
      contDiff_one_iff_deriv.2 ⟨fun z => (hd z).differentiableAt, e ▸ L.continuous.comp hw'⟩
    have h := integral_sq_le_of_integral_eq_zero h1 (by
      rw [L.intervalIntegral_comp_comm (hwc.intervalIntegrable _ _), h0, map_zero])
    rwa [e] at h
  have split : ∀ {u : ℝ → ℂ}, Continuous u → ∫ z in (0 : ℝ)..1, ‖u z‖ ^ 2
      = (∫ z in (0 : ℝ)..1, (u z).re ^ 2) + ∫ z in (0 : ℝ)..1, (u z).im ^ 2 := by
    intro u hu
    have c1 : Continuous fun z => (u z).re ^ 2 := (continuous_re.comp hu).pow 2
    have c2 : Continuous fun z => (u z).im ^ 2 := (continuous_im.comp hu).pow 2
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine integral_congr fun z _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [split hwc, split hw']
  exact add_le_add (real reCLM) (real imCLM)

/-- A horizontal mode with `k ≠ 0` is bounded by its horizontal derivatives, at every height. -/
private theorem norm_sq_layerCoeff_le_of_ne_zero (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hF : ContDiff ℝ 1 F) (hp : IsCellPeriodic L₁ L₂ F) {k : ℤ × ℤ} (hk : k ≠ 0) (t z : ℝ) :
    ‖layerCoeff L₁ L₂ F t z k‖ ^ 2
      ≤ max 1 (max ((L₁ / (2 * π)) ^ 2) ((L₂ / (2 * π)) ^ 2))
        * ∑ j : Fin 3, ‖layerCoeff L₁ L₂ (partialDeriv j.succ F) t z k‖ ^ 2 := by
  set C := max 1 (max ((L₁ / (2 * π)) ^ 2) ((L₂ / (2 * π)) ^ 2)) with hC
  have C0 : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  set a := ‖layerCoeff L₁ L₂ F t z k‖ with ha
  have key : ∀ (L : ℝ) (m : ℤ), 0 < L → m ≠ 0 → (L / (2 * π)) ^ 2 ≤ C →
      a ^ 2 ≤ C * ‖((2 * π * m / L : ℝ) : ℂ) * I * layerCoeff L₁ L₂ F t z k‖ ^ 2 := by
    intro L m hL hm hLC
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs, ← ha, ← mul_assoc]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ m ^ 2 := by
        have := sq_pos_of_ne_zero hm
        omega
      exact_mod_cast h1
    have hπ := pi_pos
    have e : (2 * π * m / L) ^ 2 = (m : ℝ) ^ 2 / (L / (2 * π)) ^ 2 := by
      field_simp
    have hpos : 0 < (L / (2 * π)) ^ 2 := by positivity
    rw [e, ← mul_div_assoc, one_le_div hpos]
    exact hLC.trans (le_mul_of_one_le_right C0 hm1)
  have : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hk (Prod.ext h.1 h.2)
  rw [Fin.sum_univ_three, e0, e1, e2, mul_add, mul_add]
  have p1 := mul_nonneg C0 (sq_nonneg ‖layerCoeff L₁ L₂ (partialDeriv 1 F) t z k‖)
  have p2 := mul_nonneg C0 (sq_nonneg ‖layerCoeff L₁ L₂ (partialDeriv 2 F) t z k‖)
  have p3 := mul_nonneg C0 (sq_nonneg ‖layerCoeff L₁ L₂ (partialDeriv 3 F) t z k‖)
  rcases this with h | h
  · have := key L₁ k.1 hL₁ h ((le_max_left _ _).trans (le_max_right _ _))
    rw [← layerCoeff_partialDeriv_one hL₁ hF hp] at this
    linarith
  · have := key L₂ k.2 hL₂ h ((le_max_right _ _).trans (le_max_right _ _))
    rw [← layerCoeff_partialDeriv_two hL₂ hF hp] at this
    linarith

/-- **Poincaré's inequality for one horizontal mode** of a field of mean zero. -/
private theorem integral_norm_sq_layerCoeff_le (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hF : ContDiff ℝ 1 F) (hp : IsCellPeriodic L₁ L₂ F) (h0 : layerIntegral L₁ L₂ 1 F t = 0)
    (k : ℤ × ℤ) :
    ∫ z in (0 : ℝ)..1, ‖layerCoeff L₁ L₂ F t z k‖ ^ 2
      ≤ max 1 (max ((L₁ / (2 * π)) ^ 2) ((L₂ / (2 * π)) ^ 2))
        * ∫ z in (0 : ℝ)..1,
          ∑ j : Fin 3, ‖layerCoeff L₁ L₂ (partialDeriv j.succ F) t z k‖ ^ 2 := by
  set C := max 1 (max ((L₁ / (2 * π)) ^ 2) ((L₂ / (2 * π)) ^ 2)) with hC
  have C1 : 1 ≤ C := le_max_left _ _
  have cf : Continuous fun z => layerCoeff L₁ L₂ F t z k :=
    continuous_layerCoeff hF.continuous _ _ _ k
  have cd : ∀ κ : Fin 4, Continuous fun z => layerCoeff L₁ L₂ (partialDeriv κ F) t z k :=
    fun _ => continuous_layerCoeff (continuous_partialDeriv hF) _ _ _ k
  have c3 : Continuous fun z => ∑ j : Fin 3,
      ‖layerCoeff L₁ L₂ (partialDeriv j.succ F) t z k‖ ^ 2 :=
    continuous_finsetSum _ fun j _ => (cd j.succ).norm.pow 2
  have e2 : (2 : Fin 3).succ = 3 := rfl
  rw [← intervalIntegral.integral_const_mul]
  by_cases hk : k = 0
  · -- the horizontal mean
    have h1 := integral_norm_sq_le_of_mean_zero
      (w := fun z => layerCoeff L₁ L₂ F t z k)
      (w' := fun z => layerCoeff L₁ L₂ (partialDeriv 3 F) t z k)
      (fun z => hasDerivAt_layerCoeff hF _ _ _ z k) (cd 3) (by
        have e : ∀ z, layerCoeff L₁ L₂ F t z k
            = (((L₁ * L₂)⁻¹ * planeIntegral L₁ L₂ F t z : ℝ) : ℂ) := fun z => by
          subst hk
          simp only [layerCoeff, planeCoeff, waveFactor, Prod.fst_zero, Prod.snd_zero,
            Int.cast_zero, mul_zero, zero_div, zero_mul, Complex.ofReal_zero, neg_zero,
            Complex.exp_zero, one_mul, intervalIntegral.integral_ofReal, planeIntegral,
            Complex.real_smul, Complex.ofReal_mul]
        simp only [e]
        rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
        rw [layerIntegral] at h0
        rw [h0, mul_zero, Complex.ofReal_zero])
    refine h1.trans (integral_mono_on zero_le_one (((cd 3).norm.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul c3).intervalIntegrable _ _) fun z _ => ?_)
    refine le_trans ?_ (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) C1)
    rw [Fin.sum_univ_three, e2]
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · refine integral_mono_on zero_le_one ((cf.norm.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul c3).intervalIntegrable _ _) fun z _ =>
      norm_sq_layerCoeff_le_of_ne_zero hL₁ hL₂ hF hp hk t z

/-- **Poincaré's inequality** for a periodic field whose integral over the cell of the layer
`0 ≤ x₃ ≤ 1` vanishes: `∫ F² ≤ C ∫ |∇F|²` with `C = max 1 (L₁/2π)² (L₂/2π)²`. No condition at
the walls. -/
theorem layerIntegral_sq_le_of_mean_zero (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hF : ContDiff ℝ 1 F)
    (hp : IsCellPeriodic L₁ L₂ F) (h0 : layerIntegral L₁ L₂ 1 F t = 0) :
    layerIntegral L₁ L₂ 1 (fun x => F x ^ 2) t
      ≤ max 1 (max ((L₁ / (2 * π)) ^ 2) ((L₂ / (2 * π)) ^ 2))
        * layerIntegral L₁ L₂ 1 (fun x => ∑ j : Fin 3, partialDeriv j.succ F x ^ 2) t := by
  set C := max 1 (max ((L₁ / (2 * π)) ^ 2) ((L₂ / (2 * π)) ^ 2)) with hC
  have C1 : 1 ≤ C := le_max_left _ _
  have C0 : 0 ≤ C := zero_le_one.trans C1
  have hd : ∀ κ : Fin 4, Continuous (partialDeriv κ F) := fun _ => continuous_partialDeriv hF
  have cf : ∀ k, Continuous fun z => layerCoeff L₁ L₂ F t z k :=
    fun k => continuous_layerCoeff hF.continuous _ _ _ k
  have cd : ∀ (κ : Fin 4) k, Continuous fun z => layerCoeff L₁ L₂ (partialDeriv κ F) t z k :=
    fun κ k => continuous_layerCoeff (hd κ) _ _ _ k
  have key := integral_le_of_forall_modes (a := 0) (b := 1) (c := C) zero_le_one C0
    (Q := fun k z => ‖layerCoeff L₁ L₂ F t z k‖ ^ 2)
    (P := fun k z => ∑ j : Fin 3, ‖layerCoeff L₁ L₂ (partialDeriv j.succ F) t z k‖ ^ 2)
    (Qt := fun z => (L₁ * L₂)⁻¹ * planeIntegral L₁ L₂ (fun x => F x ^ 2) t z)
    (Pt := fun z => ∑ j : Fin 3,
      (L₁ * L₂)⁻¹ * planeIntegral L₁ L₂ (fun x => partialDeriv j.succ F x ^ 2) t z)
    (B := fun z => (L₁ * L₂)⁻¹ * planeIntegral L₁ L₂ (fun x => F x ^ 2) t z)
    (fun k => (cf k).norm.pow 2)
    (fun k => continuous_finsetSum _ fun j _ => (cd j.succ k).norm.pow 2)
    (continuous_finsetSum _ fun j _ => continuous_const.mul
      (continuous_planeIntegral_height ((hd j.succ).pow 2) t))
    (continuous_const.mul (continuous_planeIntegral_height (hF.continuous.pow 2) t))
    (integral_norm_sq_layerCoeff_le hL₁ hL₂ hF hp h0)
    (fun z => hasSum_norm_sq_layerCoeff hL₁ hL₂ hF.continuous t z)
    (fun s z => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact sum_norm_sq_layerCoeff_le hL₁ hL₂ hF.continuous t z s)
    (fun s z => by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => sum_norm_sq_layerCoeff_le hL₁ hL₂ (hd j.succ) t z s)
  have c2 : ∀ j : Fin 3, Continuous fun x => partialDeriv j.succ F x ^ 2 :=
    fun j => (hd j.succ).pow 2
  have e : (∫ z in (0 : ℝ)..1, ∑ j : Fin 3,
        (L₁ * L₂)⁻¹ * planeIntegral L₁ L₂ (fun x => partialDeriv j.succ F x ^ 2) t z)
      = (L₁ * L₂)⁻¹ * layerIntegral L₁ L₂ 1
        (fun x => ∑ j : Fin 3, partialDeriv j.succ F x ^ 2) t := by
    rw [layerIntegral, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun z _ => ?_
    rw [planeIntegral_sum _ fun j _ => c2 j, Finset.mul_sum]
  rw [e, intervalIntegral.integral_const_mul] at key
  have h := mul_le_mul_of_nonneg_left key (mul_pos hL₁ hL₂).le
  have hA : L₁ * L₂ ≠ 0 := (mul_pos hL₁ hL₂).ne'
  rw [mul_inv_cancel_left₀ hA, mul_left_comm C, mul_inv_cancel_left₀ hA] at h
  exact h

end PhysicsMath.Mathematics
