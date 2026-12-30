module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier coefficients on a periodic rectangle, and Parseval's identity

The coefficients of a continuous function on `[0, L₁] × [0, L₂]` with respect to the waves
`e^{−2πi(mx/L₁ + ny/L₂)}`. Parseval's identity follows from the one in one variable, used twice.
Pure analysis; no physical assumption is used.

## Main definitions
- `waveFactor L m x = e^{−2πimx/L}`, `planeCoeff L₁ L₂ g k`

## Main results
- `hasSum_norm_sq_planeCoeff`: `∑ |ĝ(k)|² = (L₁L₂)⁻¹ ∫∫ g²`
- `hasSum_re_planeCoeff`: the same for the product of two functions
- `planeCoeff_derivative_fst`, `_snd`: the coefficients of the derivative of a periodic function
-/

@[expose] public section

open MeasureTheory Set Real Complex intervalIntegral
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- The wave `e^{−2πimx/L}`. -/
noncomputable def waveFactor (L : ℝ) (m : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (-(2 * π * m / L * x : ℝ) * I)

/-- The Fourier coefficient of `g` on `[0, L₁] × [0, L₂]` for the wave numbers `k`. -/
noncomputable def planeCoeff (L₁ L₂ : ℝ) (g : ℝ → ℝ → ℝ) (k : ℤ × ℤ) : ℂ :=
  ((L₁ * L₂)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂,
    waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * (g x y : ℂ))

variable {L L₁ L₂ : ℝ} {f g : ℝ → ℝ → ℝ}

theorem continuous_waveFactor (L : ℝ) (m : ℤ) : Continuous (waveFactor L m) := by
  unfold waveFactor
  fun_prop

theorem norm_waveFactor (L : ℝ) (m : ℤ) (x : ℝ) : ‖waveFactor L m x‖ = 1 := by
  rw [waveFactor, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem hasDerivAt_waveFactor (L : ℝ) (m : ℤ) (x : ℝ) :
    HasDerivAt (waveFactor L m) (-(2 * π * m / L : ℝ) * I * waveFactor L m x) x := by
  have h : HasDerivAt (fun x : ℝ => -(2 * π * m / L * x : ℝ) * I)
      (-(2 * π * m / L : ℝ) * I) x := by
    have h1 := ((hasDerivAt_id' x).const_mul (2 * π * m / L)).ofReal_comp.neg.mul_const I
    simpa using h1
  exact h.cexp.congr_deriv (by rw [waveFactor, mul_comm])

theorem waveFactor_zero (L : ℝ) (m : ℤ) : waveFactor L m 0 = 1 := by
  simp [waveFactor]

theorem waveFactor_period (hL : L ≠ 0) (m : ℤ) : waveFactor L m L = 1 := by
  rw [waveFactor, div_mul_cancel₀ _ hL]
  have e : -((2 * π * m : ℝ) : ℂ) * I = (-m : ℤ) * (2 * π * I) := by
    push_cast
    ring
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

private theorem fourierCoeffOn_eq_waveFactor (hL : 0 < L) (F : ℝ → ℂ) (m : ℤ) :
    AddCircle.fourierCoeffOn hL F m = (L⁻¹ : ℝ) • ∫ x in (0 : ℝ)..L, waveFactor L m x * F x := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div]
  congr 1
  refine integral_congr fun x _ => ?_
  rw [AddCircle.fourier_coe_apply, smul_eq_mul, waveFactor]
  congr 2
  push_cast
  ring

private theorem memLp_of_continuous {F : ℝ → ℂ} (hF : Continuous F) (L : ℝ) :
    MemLp F 2 (volume.restrict (Ioc 0 L)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) L)) := by infer_instance
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hF.continuousOn
  exact MemLp.of_bound hF.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => hC x (Ioc_subset_Icc_self hx)))

/-- The coefficient in the second variable alone. -/
private noncomputable def lineCoeff (L₂ : ℝ) (g : ℝ → ℝ → ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  (L₂⁻¹ : ℝ) • ∫ y in (0 : ℝ)..L₂, waveFactor L₂ n y * (g x y : ℂ)

private theorem continuous_lineCoeff (hg : Continuous g.uncurry) (L₂ : ℝ) (n : ℤ) :
    Continuous (lineCoeff L₂ g n) := by
  refine (continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => waveFactor L₂ n y * (g x y : ℂ)) ?_ 0 L₂).const_smul (L₂⁻¹ : ℝ)
  exact ((continuous_waveFactor L₂ n).comp continuous_snd).mul (continuous_ofReal.comp hg)

private theorem planeCoeff_eq_lineCoeff (L₁ L₂ : ℝ) (g : ℝ → ℝ → ℝ) (k : ℤ × ℤ) :
    planeCoeff L₁ L₂ g k
      = (L₁⁻¹ : ℝ) • ∫ x in (0 : ℝ)..L₁, waveFactor L₁ k.1 x * lineCoeff L₂ g k.2 x := by
  have h : ∀ x, waveFactor L₁ k.1 x * lineCoeff L₂ g k.2 x = (L₂⁻¹ : ℝ) • ∫ y in (0 : ℝ)..L₂,
      waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * (g x y : ℂ)) := fun x => by
    rw [lineCoeff, mul_smul_comm, intervalIntegral.integral_const_mul]
  simp only [h, planeCoeff]
  rw [intervalIntegral.integral_smul, smul_smul, mul_inv]

/-- **Parseval's identity** on the periodic rectangle. -/
theorem hasSum_norm_sq_planeCoeff (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hg : Continuous g.uncurry) :
    HasSum (fun k => ‖planeCoeff L₁ L₂ g k‖ ^ 2)
      ((L₁ * L₂)⁻¹ * ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, g x y ^ 2) := by
  have hgx : ∀ x, Continuous (g x) := fun x => hg.comp (Continuous.prodMk_right x)
  -- Parseval in the second variable
  have inner : ∀ x, HasSum (fun n => ‖lineCoeff L₂ g n x‖ ^ 2)
      (L₂⁻¹ * ∫ y in (0 : ℝ)..L₂, g x y ^ 2) := by
    intro x
    have h := AddCircle.hasSum_sq_fourierCoeffOn hL₂
      (memLp_of_continuous (F := fun y => (g x y : ℂ)) (continuous_ofReal.comp (hgx x)) L₂)
    simp only [fourierCoeffOn_eq_waveFactor hL₂, sub_zero, smul_eq_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] at h
    exact h
  -- Parseval in the first variable
  have outer : ∀ n, HasSum (fun m => ‖planeCoeff L₁ L₂ g (m, n)‖ ^ 2)
      (L₁⁻¹ * ∫ x in (0 : ℝ)..L₁, ‖lineCoeff L₂ g n x‖ ^ 2) := by
    intro n
    have h := AddCircle.hasSum_sq_fourierCoeffOn hL₁
      (memLp_of_continuous (continuous_lineCoeff hg L₂ n) L₁)
    simp only [fourierCoeffOn_eq_waveFactor hL₁, sub_zero, smul_eq_mul] at h
    simp only [planeCoeff_eq_lineCoeff]
    exact h
  have cs : Continuous fun x => L₂⁻¹ * ∫ y in (0 : ℝ)..L₂, g x y ^ 2 :=
    continuous_const.mul (continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => g x y ^ 2)
      (show Continuous (Function.uncurry fun x y => g x y ^ 2) from hg.pow 2) 0 L₂)
  have swap : HasSum (fun n => ∫ x in (0 : ℝ)..L₁, ‖lineCoeff L₂ g n x‖ ^ 2)
      (∫ x in (0 : ℝ)..L₁, L₂⁻¹ * ∫ y in (0 : ℝ)..L₂, g x y ^ 2) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n x => ‖lineCoeff L₂ g n x‖ ^ 2)
      (fun n => ((continuous_lineCoeff hg L₂ n).norm.pow 2).aestronglyMeasurable)
      (fun n => ae_of_all _ fun x _ => by rw [Real.norm_of_nonneg (sq_nonneg _)])
      (ae_of_all _ fun x _ => (inner x).summable) ?_ (ae_of_all _ fun x _ => inner x)
    have e : (fun x => ∑' n, ‖lineCoeff L₂ g n x‖ ^ 2)
        = fun x => L₂⁻¹ * ∫ y in (0 : ℝ)..L₂, g x y ^ 2 := funext fun x => (inner x).tsum_eq
    rw [e]
    exact cs.intervalIntegrable _ _
  have total := swap.mul_left L₁⁻¹
  have e : L₁⁻¹ * (∫ x in (0 : ℝ)..L₁, L₂⁻¹ * ∫ y in (0 : ℝ)..L₂, g x y ^ 2)
      = (L₁ * L₂)⁻¹ * ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, g x y ^ 2 := by
    rw [intervalIntegral.integral_const_mul, mul_inv, mul_assoc]
  rw [e] at total
  -- the double series of nonnegative terms
  set F : ℤ × ℤ → ℝ := fun q => ‖planeCoeff L₁ L₂ g (q.2, q.1)‖ ^ 2 with hF
  have sF : Summable F := by
    refine (summable_prod_of_nonneg fun _ => sq_nonneg _).2 ⟨fun n => (outer n).summable, ?_⟩
    have e : (fun n => ∑' m, F (n, m))
        = fun n => L₁⁻¹ * ∫ x in (0 : ℝ)..L₁, ‖lineCoeff L₂ g n x‖ ^ 2 :=
      funext fun n => (outer n).tsum_eq
    rw [e]
    exact total.summable
  have val : ∑' q, F q = (L₁ * L₂)⁻¹ * ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, g x y ^ 2 := by
    rw [sF.tsum_prod' fun n => (outer n).summable]
    exact (tsum_congr fun n => (outer n).tsum_eq).trans total.tsum_eq
  have h := val ▸ sF.hasSum
  exact ((Equiv.prodComm ℤ ℤ).hasSum_iff).2 h

/-- The coefficients are linear. -/
theorem planeCoeff_add_mul (hf : Continuous f.uncurry) (hg : Continuous g.uncurry) (c : ℝ)
    (k : ℤ × ℤ) :
    planeCoeff L₁ L₂ (fun x y => f x y + c * g x y) k
      = planeCoeff L₁ L₂ f k + (c : ℂ) * planeCoeff L₁ L₂ g k := by
  have cont : ∀ {u : ℝ → ℝ → ℝ}, Continuous u.uncurry → Continuous
      (Function.uncurry fun x y => waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * (u x y : ℂ))) :=
    fun {u} hu => ((continuous_waveFactor _ _).comp continuous_fst).mul
      (((continuous_waveFactor _ _).comp continuous_snd).mul (continuous_ofReal.comp hu))
  have line : ∀ {u : ℝ → ℝ → ℝ}, Continuous u.uncurry → ∀ x, IntervalIntegrable
      (fun y => waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * (u x y : ℂ))) volume 0 L₂ :=
    fun hu x => ((cont hu).comp (Continuous.prodMk_right x)).intervalIntegrable _ _
  have outer : ∀ {u : ℝ → ℝ → ℝ}, Continuous u.uncurry → IntervalIntegrable
      (fun x => ∫ y in (0 : ℝ)..L₂, waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * (u x y : ℂ)))
      volume 0 L₁ := fun hu =>
    (continuous_parametric_intervalIntegral_of_continuous' (cont hu) 0 L₂).intervalIntegrable _ _
  have inner : ∀ x, (∫ y in (0 : ℝ)..L₂,
        waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * ((f x y + c * g x y : ℝ) : ℂ)))
      = (∫ y in (0 : ℝ)..L₂, waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * (f x y : ℂ)))
        + (c : ℂ) * ∫ y in (0 : ℝ)..L₂,
          waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * (g x y : ℂ)) := by
    intro x
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (line hf x) ((line hg x).const_mul _)]
    refine integral_congr fun y _ => ?_
    push_cast
    ring
  unfold planeCoeff
  simp only [inner]
  rw [intervalIntegral.integral_add (outer hf) ((outer hg).const_mul _),
    intervalIntegral.integral_const_mul, smul_add, mul_smul_comm]

/-- **Parseval's identity** for the product of two real functions. -/
theorem hasSum_re_planeCoeff (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hf : Continuous f.uncurry)
    (hg : Continuous g.uncurry) :
    HasSum (fun k => (conj (planeCoeff L₁ L₂ f k) * planeCoeff L₁ L₂ g k).re)
      ((L₁ * L₂)⁻¹ * ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, f x y * g x y) := by
  have hp : Continuous (Function.uncurry fun x y => f x y + 1 * g x y) :=
    hf.add (continuous_const.mul hg)
  have hm : Continuous (Function.uncurry fun x y => f x y + (-1) * g x y) :=
    hf.add (continuous_const.mul hg)
  have h := ((hasSum_norm_sq_planeCoeff hL₁ hL₂ hp).sub
    (hasSum_norm_sq_planeCoeff hL₁ hL₂ hm)).div_const 4
  have term : ∀ k, (‖planeCoeff L₁ L₂ (fun x y => f x y + 1 * g x y) k‖ ^ 2
      - ‖planeCoeff L₁ L₂ (fun x y => f x y + (-1) * g x y) k‖ ^ 2) / 4
      = (conj (planeCoeff L₁ L₂ f k) * planeCoeff L₁ L₂ g k).re := by
    intro k
    rw [planeCoeff_add_mul hf hg, planeCoeff_add_mul hf hg, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  simp only [term] at h
  convert h using 1
  have cont : ∀ {u : ℝ → ℝ → ℝ}, Continuous u.uncurry →
      IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..L₂, u x y ^ 2) volume 0 L₁ := fun {u} hu =>
    (continuous_parametric_intervalIntegral_of_continuous' (f := fun x y => u x y ^ 2)
      (show Continuous (Function.uncurry fun x y => u x y ^ 2) from hu.pow 2)
      0 L₂).intervalIntegrable _ _
  have e : (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, (f x y + 1 * g x y) ^ 2)
      - (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, (f x y + (-1) * g x y) ^ 2)
      = 4 * ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, f x y * g x y := by
    rw [← intervalIntegral.integral_sub (cont hp) (cont hm),
      ← intervalIntegral.integral_const_mul]
    refine integral_congr fun x _ => ?_
    have l : ∀ {u : ℝ → ℝ → ℝ}, Continuous u.uncurry →
        IntervalIntegrable (fun y => u x y ^ 2) volume 0 L₂ := fun hu =>
      ((hu.comp (Continuous.prodMk_right x)).pow 2).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (l hp) (l hm), ← intervalIntegral.integral_const_mul]
    refine integral_congr fun y _ => ?_
    ring
  linear_combination (-(L₁ * L₂)⁻¹ / 4) * e

/-- Integration by parts against a wave for a periodic function of one variable. -/
private theorem integral_waveFactor_deriv (hL : 0 < L) {F F' : ℝ → ℂ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Continuous F') (hp : F L = F 0) (m : ℤ) :
    ∫ x in (0 : ℝ)..L, waveFactor L m x * F' x
      = (2 * π * m / L : ℝ) * I * ∫ x in (0 : ℝ)..L, waveFactor L m x * F x := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have c : Continuous fun x => -((2 * π * m / L : ℝ) : ℂ) * I * waveFactor L m x :=
    continuous_const.mul (continuous_waveFactor L m)
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hasDerivAt_waveFactor L m x) (fun x _ => hF x)
    (c.intervalIntegrable _ _) (hF'.intervalIntegrable _ _), waveFactor_period hL.ne',
    waveFactor_zero, one_mul, one_mul, hp, sub_self, zero_sub,
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine integral_congr fun x _ => ?_
  ring

/-- The coefficients of the derivative in the first variable of a periodic function. -/
theorem planeCoeff_derivative_fst (hL₁ : 0 < L₁) {g' : ℝ → ℝ → ℝ} (hg : Continuous g.uncurry)
    (hg' : Continuous g'.uncurry) (hd : ∀ x y, HasDerivAt (fun x => g x y) (g' x y) x)
    (hp : ∀ y, g L₁ y = g 0 y) (k : ℤ × ℤ) :
    planeCoeff L₁ L₂ g' k = (2 * π * k.1 / L₁ : ℝ) * I * planeCoeff L₁ L₂ g k := by
  set H : (ℝ → ℝ → ℝ) → ℝ → ℂ := fun u x =>
    ∫ y in (0 : ℝ)..L₂, waveFactor L₂ k.2 y * (u x y : ℂ) with hH
  have cont : ∀ {u : ℝ → ℝ → ℝ}, Continuous u.uncurry →
      Continuous (Function.uncurry fun x y => waveFactor L₂ k.2 y * (u x y : ℂ)) := fun hu =>
    ((continuous_waveFactor _ _).comp continuous_snd).mul (continuous_ofReal.comp hu)
  have cH : ∀ {u : ℝ → ℝ → ℝ}, Continuous u.uncurry → Continuous (H u) := fun hu =>
    continuous_parametric_intervalIntegral_of_continuous' (cont hu) 0 L₂
  have dH : ∀ x, HasDerivAt (H g) (H g' x) x := by
    intro x
    obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
      (isCompact_uIcc (a := (0 : ℝ)) (b := L₂))).exists_bound_of_continuousOn
        (cont hg').continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun x y => waveFactor L₂ k.2 y * (g x y : ℂ))
      (F' := fun x y => waveFactor L₂ k.2 y * (g' x y : ℂ)) (bound := fun _ => C)
      (s := Metric.closedBall x 1) (Metric.closedBall_mem_nhds x one_pos)
      (Filter.Eventually.of_forall fun x =>
        ((cont hg).comp (Continuous.prodMk_right x)).aestronglyMeasurable)
      (((cont hg).comp (Continuous.prodMk_right x)).intervalIntegrable _ _)
      ((cont hg').comp (Continuous.prodMk_right x)).aestronglyMeasurable
      (ae_of_all _ fun y hy r hr => hC (r, y) ⟨hr, uIoc_subset_uIcc hy⟩)
      intervalIntegrable_const
      (ae_of_all _ fun y _ r _ => ((hd r y).ofReal_comp).const_mul _)).2
  have per : H g L₁ = H g 0 := integral_congr fun y _ => by simp only [hp]
  have eq : ∀ u : ℝ → ℝ → ℝ, planeCoeff L₁ L₂ u k
      = ((L₁ * L₂)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..L₁, waveFactor L₁ k.1 x * H u x := fun u => by
    simp only [planeCoeff, hH, intervalIntegral.integral_const_mul]
  rw [eq, eq, integral_waveFactor_deriv hL₁ dH (cH hg') per, mul_smul_comm]

/-- The coefficients of the derivative in the second variable of a periodic function. -/
theorem planeCoeff_derivative_snd (hL₂ : 0 < L₂) {g' : ℝ → ℝ → ℝ} (hg' : Continuous g'.uncurry)
    (hd : ∀ x y, HasDerivAt (g x) (g' x y) y) (hp : ∀ x, g x L₂ = g x 0) (k : ℤ × ℤ) :
    planeCoeff L₁ L₂ g' k = (2 * π * k.2 / L₂ : ℝ) * I * planeCoeff L₁ L₂ g k := by
  have inner : ∀ x, (∫ y in (0 : ℝ)..L₂,
        waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * (g' x y : ℂ)))
      = (2 * π * k.2 / L₂ : ℝ) * I * ∫ y in (0 : ℝ)..L₂,
          waveFactor L₁ k.1 x * (waveFactor L₂ k.2 y * (g x y : ℂ)) := by
    intro x
    have h := integral_waveFactor_deriv hL₂ (F := fun y => (g x y : ℂ))
      (F' := fun y => (g' x y : ℂ)) (fun y => (hd x y).ofReal_comp)
      (continuous_ofReal.comp (hg'.comp (Continuous.prodMk_right x))) (by rw [hp]) k.2
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h]
    ring
  unfold planeCoeff
  simp only [inner]
  rw [intervalIntegral.integral_const_mul, mul_smul_comm]

end PhysicsMath.Mathematics
