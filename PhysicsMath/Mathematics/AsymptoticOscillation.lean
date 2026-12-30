module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.SecondOrderLinear
public import PhysicsMath.Mathematics.VariableFrequency

/-!
# Asymptotic form of the solutions of `u'' + (1 - q) u = 0` with integrable `q`

`q` is continuous on `(-∞, 0)` and integrable at `-∞`. Every complex solution on `(-∞, 0)` has the
form `A e^(-ix) + B e^(ix)` for `x → -∞`, together with its derivative, and for given `(A, B)`
there is exactly one solution. The proof is variation of constants: the amplitudes
`α = (u + i u') e^(ix)/2` and `β = (u - i u') e^(-ix)/2` obey `α' = i q u e^(ix)/2` and
`β' = -i q u e^(-ix)/2`, and `u` is bounded. Pure analysis; no physical assumption is used.

## Main results
- `exists_isOscillatorSolutionOn_Iio`: existence of solutions on `(-∞, 0)`
- `exists_asymptotic_form`
- `exists_solution_with_asymptotic_form`, `eqOn_of_asymptotic_form`: existence and uniqueness
- `modeWronskian_of_asymptotic_form`: `u ū' - ū u' = 2i (|A|² - |B|²)`
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace PhysicsMath.Mathematics

/-- **Existence of solutions** of `u'' + Q u = 0` on `(-∞, 0)` for a continuous coefficient,
with given values at `-1`. -/
theorem exists_isOscillatorSolutionOn_Iio {Q : ℝ → ℝ} (hQ : ContinuousOn Q (Iio 0)) (a b : ℂ) :
    ∃ u v : ℝ → ℂ, IsOscillatorSolutionOn Q (Iio 0) u v ∧ u (-1) = a ∧ v (-1) = b := by
  set c : ℕ → ℝ := fun n => -((n : ℝ) + 1)⁻¹ with hc
  have hcneg : ∀ n, c n < 0 := fun n => neg_neg_of_pos (by positivity)
  have hc1 : ∀ n, -1 ≤ c n := fun n => by
    refine neg_le_neg (inv_le_one_of_one_le₀ ?_)
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hcmono : Monotone c := fun m n hmn =>
    neg_le_neg (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
  set p : ℕ → ℝ → ℝ := fun n x => -Q (min x (c n)) with hp
  have hpc : ∀ n, Continuous (p n) := fun n =>
    (hQ.comp_continuous (continuous_id.min continuous_const) fun x =>
      (min_le_right _ _).trans_lt (hcneg n)).neg
  have hsol := fun n => hasSecondOrderSolutions_of_continuous (E := ℂ) (hpc n) (-1) a b
  choose U V hUV hU hV using hsol
  have hpQ : ∀ n x, x ≤ c n → p n x = -Q x := fun n x hx => by
    simp only [hp, min_eq_left hx]
  have agree : ∀ m n, m ≤ n → ∀ x < c m, U m x = U n x ∧ V m x = V n x := by
    intro m n hmn x hx
    have hpp : ∀ y ≤ c m, p m y = p n y := fun y hy => by
      rw [hpQ m y hy, hpQ n y (hy.trans (hcmono hmn))]
    have h0 : U m (-1) = U n (-1) := by rw [hU, hU]
    have h1 : V m (-1) = V n (-1) := by rw [hV, hV]
    rcases le_total x (-1) with hx1 | hx1
    · have := (hUV m).eqOn_Iic (hUV n) (isRegularCoefficient_of_continuous (hpc m)) (a := -1)
        (fun y hy => hpp y (le_of_lt (lt_of_lt_of_le hy (hc1 m)))) h0 h1
      exact ⟨this.1 hx1, this.2 hx1⟩
    · exact (hUV m).eqOn_Icc_of_eq_left (hUV n) (isRegularCoefficient_of_continuous (hpc m))
        (b := -1) (c := c m) (fun y hy => hpp y hy.2.le) h0 h1 x ⟨hx1, hx.le⟩
  set N : ℝ → ℕ := fun x => ⌈(-x)⁻¹⌉₊ with hN
  have hNc : ∀ x < 0, x < c (N x) := fun x hx => by
    have h1 : (-x)⁻¹ < (N x : ℝ) + 1 := (Nat.le_ceil _).trans_lt (lt_add_one _)
    have h2 := inv_strictAnti₀ (inv_pos.2 (neg_pos.2 hx)) h1
    rw [inv_inv] at h2
    exact lt_neg.1 h2
  have local_eq : ∀ x₀ < 0, ∀ x < c (N x₀),
      U (N x) x = U (N x₀) x ∧ V (N x) x = V (N x₀) x := by
    intro x₀ hx₀ x hx
    have hx0 : x < 0 := hx.trans (hcneg _)
    rcases le_total (N x) (N x₀) with h | h
    · exact agree _ _ h x (hNc x hx0)
    · exact ⟨(agree _ _ h x hx).1.symm, (agree _ _ h x hx).2.symm⟩
  refine ⟨fun x => U (N x) x, fun x => V (N x) x, ⟨fun x₀ hx₀ => ?_, fun x₀ hx₀ => ?_⟩,
    ?_, ?_⟩
  · have he : (fun x => U (N x) x) =ᶠ[𝓝 x₀] U (N x₀) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds (hNc x₀ hx₀)) fun x hx =>
        (local_eq x₀ hx₀ x hx).1
    exact ((hUV (N x₀)).hasDerivAt x₀).congr_of_eventuallyEq he
  · have he : (fun x => V (N x) x) =ᶠ[𝓝 x₀] V (N x₀) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds (hNc x₀ hx₀)) fun x hx =>
        (local_eq x₀ hx₀ x hx).2
    refine (((hUV (N x₀)).hasDerivAt_deriv (hpc _) x₀).congr_of_eventuallyEq he).congr_deriv ?_
    rw [hpQ _ _ (hNc x₀ hx₀).le]
  · have h := local_eq (-1) (by norm_num) (-1) (hNc _ (by norm_num))
    exact h.1.trans (hU _)
  · have h := local_eq (-1) (by norm_num) (-1) (hNc _ (by norm_num))
    exact h.2.trans (hV _)

/-- `e^(-ix)`. -/
private noncomputable def em (x : ℝ) : ℂ := Complex.exp (-(Complex.I * x))

/-- `e^(ix)`. -/
private noncomputable def ep (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

private theorem em_mul_ep (x : ℝ) : em x * ep x = 1 := by
  rw [em, ep, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private theorem norm_em (x : ℝ) : ‖em x‖ = 1 := by
  rw [em, show -(Complex.I * x) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private theorem norm_ep (x : ℝ) : ‖ep x‖ = 1 := by
  rw [ep, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem hasDerivAt_ep (x : ℝ) : HasDerivAt ep (Complex.I * ep x) x := by
  have := ((hasDerivAt_id (x : ℂ)).const_mul Complex.I).cexp.comp_ofReal
  simp only [id_eq, mul_one] at this
  rw [mul_comm]
  exact this

private theorem hasDerivAt_em (x : ℝ) : HasDerivAt em (-Complex.I * em x) x := by
  have := ((hasDerivAt_id (x : ℂ)).const_mul (-Complex.I)).cexp.comp_ofReal
  simp only [id_eq, mul_one] at this
  have e : em = fun y : ℝ => Complex.exp (-Complex.I * y) := funext fun y => by
    rw [em, neg_mul]
  rw [e, mul_comm]
  exact this

/-- The amplitude of `e^(-ix)`. -/
private noncomputable def amp₁ (u v : ℝ → ℂ) (x : ℝ) : ℂ := (u x + Complex.I * v x) * ep x / 2

/-- The amplitude of `e^(ix)`. -/
private noncomputable def amp₂ (u v : ℝ → ℂ) (x : ℝ) : ℂ := (u x - Complex.I * v x) * em x / 2

private theorem eq_amp (u v : ℝ → ℂ) (x : ℝ) :
    u x = amp₁ u v x * em x + amp₂ u v x * ep x ∧
      v x = -Complex.I * amp₁ u v x * em x + Complex.I * amp₂ u v x * ep x := by
  have h := em_mul_ep x
  simp only [amp₁, amp₂]
  constructor
  · linear_combination (-(u x)) * h
  · linear_combination (-(v x)) * h + (v x * em x * ep x) * Complex.I_mul_I

private theorem wronskian_amp (u v w z : ℝ → ℂ) (x : ℝ) :
    u x * z x - v x * w x
      = 2 * Complex.I * (amp₁ u v x * amp₂ w z x - amp₂ u v x * amp₁ w z x) := by
  have h := em_mul_ep x
  simp only [amp₁, amp₂]
  linear_combination (-(u x * z x - v x * w x)) * h
    + ((u x * z x - v x * w x) * (em x * ep x)) * Complex.I_mul_I

variable {q : ℝ → ℝ} {u v : ℝ → ℂ}

/-- A solution stays bounded for `x → -∞`: the energy `|u|² + |u'|²` changes at most like
`exp ∫ |q|`. -/
private theorem energy_bound (h : IsOscillatorSolutionOn (fun x => 1 - q x) (Iio 0) u v)
    (hq : ContinuousOn q (Iio 0)) (hi : IntegrableOn q (Iic (-1))) :
    ∃ M, ∀ x ≤ (-1 : ℝ), ‖u x‖ ≤ M := by
  have hsub : Iic (-1 : ℝ) ⊆ Iio 0 := fun x hx => lt_of_le_of_lt hx (by norm_num)
  set E := fun x => Complex.normSq (u x) + Complex.normSq (v x) with hE
  set W := fun x => ∫ t in (-1 : ℝ)..x, |q t| with hW
  have hqc : ∀ x < 0, IntervalIntegrable (fun t => |q t|) volume (-1) x := fun x hx =>
    (hq.abs.mono fun t ht =>
      (ordConnected_Iio.uIcc_subset (by norm_num : (-1 : ℝ) < 0) hx) ht).intervalIntegrable
  have hWd : ∀ x < 0, HasDerivAt W |q x| x := fun x hx =>
    intervalIntegral.integral_hasDerivAt_right (hqc x hx)
      (hq.abs.stronglyMeasurableAtFilter isOpen_Iio x hx)
      (hq.abs.continuousAt (Iio_mem_nhds hx))
  have hnsq : ∀ {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}, HasDerivAt f f' x →
      HasDerivAt (fun t => Complex.normSq (f t)) (2 * (f x * conj f').re) x := by
    intro f f' x hf
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
    have := (hre.mul hre).add (him.mul him)
    refine this.congr_deriv ?_
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hF : ∀ x < 0, ∃ d, 0 ≤ d ∧ HasDerivAt (fun x => E x * Real.exp (W x)) d x := by
    intro x hx
    have h1 := hnsq (h.hasDerivAt x hx)
    have h2 := hnsq (h.hasDerivAt_deriv x hx)
    refine ⟨_, ?_, (h1.add h2).mul (hWd x hx).exp⟩
    have hb : |2 * (u x * conj (v x)).re + 2 * (v x * conj (-(1 - q x) • u x)).re|
        ≤ |q x| * E x := by
      have e : 2 * (u x * conj (v x)).re + 2 * (v x * conj (-(1 - q x) • u x)).re
          = q x * (2 * (u x * conj (v x)).re) := by
        simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [e, abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) (abs_nonneg _)
      have m := Complex.normSq_nonneg (u x - v x)
      have p := Complex.normSq_nonneg (u x + v x)
      rw [Complex.normSq_sub] at m
      rw [Complex.normSq_add] at p
      simp only [hE]
      exact ⟨by linarith, by linarith⟩
    have := (abs_le.1 hb).1
    simp only [Pi.add_apply]
    rw [show ∀ A B C D : ℝ, A * B + C * (B * D) = (A + D * C) * B from fun _ _ _ _ => by ring]
    refine mul_nonneg ?_ (Real.exp_pos _).le
    change 0 ≤ 2 * (u x * conj (v x)).re + 2 * (v x * conj (-(1 - q x) • u x)).re + |q x| * E x
    linarith
  choose! d hd0 hd using hF
  have hmono : MonotoneOn (fun x => E x * Real.exp (W x)) (Iic (-1)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Iic _)
      (fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt) (fun x hx => ?_)
      fun x hx => ?_
    all_goals rw [interior_Iic] at hx
    · exact (hd x (hsub (mem_Iic.2 (le_of_lt hx)))).hasDerivWithinAt
    · exact hd0 x (hsub (mem_Iic.2 (le_of_lt hx)))
  refine ⟨√(E (-1) * Real.exp (∫ t in Iic (-1), |q t|)), fun x hx => ?_⟩
  have h1 := hmono hx (mem_Iic.2 le_rfl) hx
  simp only at h1
  have hW1 : W (-1) = 0 := intervalIntegral.integral_same
  rw [hW1, Real.exp_zero, mul_one] at h1
  have h2 : -W x ≤ ∫ t in Iic (-1), |q t| := by
    simp only [hW]
    rw [← intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
    exact setIntegral_mono_set hi.abs (Eventually.of_forall fun t => abs_nonneg _)
      (Eventually.of_forall fun t ht => ht.2)
  have h3 : E x ≤ E (-1) * Real.exp (∫ t in Iic (-1), |q t|) := by
    have e : E x = E x * Real.exp (W x) * Real.exp (-W x) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [e]
    exact mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  rw [Complex.norm_def]
  exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right (Complex.normSq_nonneg _)).trans h3)

/-- The amplitudes have limits at `-∞`. -/
private theorem exists_tendsto_amp (h : IsOscillatorSolutionOn (fun x => 1 - q x) (Iio 0) u v)
    (hq : ContinuousOn q (Iio 0)) (hi : IntegrableOn q (Iic (-1))) :
    ∃ A B, Tendsto (amp₁ u v) atBot (𝓝 A) ∧ Tendsto (amp₂ u v) atBot (𝓝 B) := by
  obtain ⟨M, hM⟩ := energy_bound h hq hi
  have hsub : Iic (-1 : ℝ) ⊆ Iio 0 := fun x hx => lt_of_le_of_lt hx (by norm_num)
  have huc : ContinuousOn u (Iio 0) := fun x hx =>
    (h.hasDerivAt x hx).continuousAt.continuousWithinAt
  have key : ∀ (f e : ℝ → ℂ) (c : ℂ), ‖c‖ = 1 / 2 → (∀ x, ‖e x‖ = 1) → Continuous e →
      (∀ x < 0, HasDerivAt f (c * (q x * u x * e x)) x) → ∃ L, Tendsto f atBot (𝓝 L) := by
    intro f e c hc he hec hf
    have hcont : ContinuousOn (fun x => c * (q x * u x * e x)) (Iio 0) :=
      continuousOn_const.mul (((Complex.continuous_ofReal.comp_continuousOn hq).mul huc).mul
        hec.continuousOn)
    have hint : IntegrableOn (fun x => c * (q x * u x * e x)) (Iic (-1)) := by
      refine Integrable.mono' (hi.abs.const_mul (M / 2))
        ((hcont.mono hsub).aestronglyMeasurable measurableSet_Iic) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [norm_mul, norm_mul, norm_mul, hc, he, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg (q x))
      linarith
    refine ⟨f (-1) - ∫ x in Iic (-1), c * (q x * u x * e x), ?_⟩
    have ht := intervalIntegral_tendsto_integral_Iic (-1 : ℝ) hint tendsto_id
    refine (tendsto_const_nhds.sub ht).congr' ?_
    filter_upwards [Iic_mem_atBot (-1 : ℝ)] with x hx
    have hxsub : uIcc x (-1) ⊆ Iio 0 := by
      rw [uIcc_of_le hx]
      exact fun t ht => hsub ht.2
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hf t (hxsub ht))
      (hcont.mono hxsub).intervalIntegrable
    rw [id_eq, this, sub_sub_cancel]
  have hepc : Continuous ep := continuous_iff_continuousAt.2 fun x => (hasDerivAt_ep x).continuousAt
  have hemc : Continuous em := continuous_iff_continuousAt.2 fun x => (hasDerivAt_em x).continuousAt
  obtain ⟨A, hA⟩ := key (amp₁ u v) ep (Complex.I / 2) (by simp) norm_ep hepc fun x hx => by
    refine ((((h.hasDerivAt x hx).add ((h.hasDerivAt_deriv x hx).const_mul Complex.I)).mul
      (hasDerivAt_ep x)).div_const 2).congr_deriv ?_
    simp only [Pi.add_apply, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.ofReal_one]
    linear_combination (v x * ep x / 2) * Complex.I_mul_I
  obtain ⟨B, hB⟩ := key (amp₂ u v) em (-Complex.I / 2) (by simp) norm_em hemc fun x hx => by
    refine ((((h.hasDerivAt x hx).sub ((h.hasDerivAt_deriv x hx).const_mul Complex.I)).mul
      (hasDerivAt_em x)).div_const 2).congr_deriv ?_
    simp only [Pi.sub_apply, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.ofReal_one]
    linear_combination (v x * em x / 2) * Complex.I_mul_I
  exact ⟨A, B, hA, hB⟩

private theorem tendsto_form {A B : ℂ} (hA : Tendsto (amp₁ u v) atBot (𝓝 A))
    (hB : Tendsto (amp₂ u v) atBot (𝓝 B)) :
    Tendsto (fun x => u x - (A * Complex.exp (-(Complex.I * x))
        + B * Complex.exp (Complex.I * x))) atBot (𝓝 0) ∧
      Tendsto (fun x => v x - (-Complex.I * A * Complex.exp (-(Complex.I * x))
        + Complex.I * B * Complex.exp (Complex.I * x))) atBot (𝓝 0) := by
  have z : ∀ (f : ℝ → ℂ) (L : ℂ) (e : ℝ → ℂ), Tendsto f atBot (𝓝 L) → (∀ x, ‖e x‖ = 1) →
      Tendsto (fun x => (f x - L) * e x) atBot (𝓝 0) := by
    intro f L e hf he
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hf)
    exact this.congr fun x => by rw [norm_mul, he, mul_one]
  have h1 := z _ _ _ hA norm_em
  have h2 := z _ _ _ hB norm_ep
  constructor
  · have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun x => ?_
    change _ = u x - (A * em x + B * ep x)
    linear_combination -(eq_amp u v x).1
  · have := (h1.const_mul (-Complex.I)).add (h2.const_mul Complex.I)
    rw [mul_zero, mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    change _ = v x - (-Complex.I * A * em x + Complex.I * B * ep x)
    linear_combination -(eq_amp u v x).2

/-- **Every solution has an asymptotic form** `A e^(-ix) + B e^(ix)` at `-∞`, together with its
derivative. -/
theorem exists_asymptotic_form (h : IsOscillatorSolutionOn (fun x => 1 - q x) (Iio 0) u v)
    (hq : ContinuousOn q (Iio 0)) (hi : IntegrableOn q (Iic (-1))) :
    ∃ A B : ℂ, Tendsto (fun x => u x - (A * Complex.exp (-(Complex.I * x))
        + B * Complex.exp (Complex.I * x))) atBot (𝓝 0) ∧
      Tendsto (fun x => v x - (-Complex.I * A * Complex.exp (-(Complex.I * x))
        + Complex.I * B * Complex.exp (Complex.I * x))) atBot (𝓝 0) := by
  obtain ⟨A, B, hA, hB⟩ := exists_tendsto_amp h hq hi
  exact ⟨A, B, tendsto_form hA hB⟩

/-- **For every `(A, B)` there is a solution with this asymptotic form.** -/
theorem exists_solution_with_asymptotic_form (hq : ContinuousOn q (Iio 0))
    (hi : IntegrableOn q (Iic (-1))) (A B : ℂ) :
    ∃ u v : ℝ → ℂ, IsOscillatorSolutionOn (fun x => 1 - q x) (Iio 0) u v ∧
      Tendsto (fun x => u x - (A * Complex.exp (-(Complex.I * x))
        + B * Complex.exp (Complex.I * x))) atBot (𝓝 0) ∧
      Tendsto (fun x => v x - (-Complex.I * A * Complex.exp (-(Complex.I * x))
        + Complex.I * B * Complex.exp (Complex.I * x))) atBot (𝓝 0) := by
  have hQ : ContinuousOn (fun x => 1 - q x) (Iio 0) := continuousOn_const.sub hq
  obtain ⟨c, c', hc, c0, c1⟩ := exists_isOscillatorSolutionOn_Iio hQ 1 0
  obtain ⟨s, s', hs, s0, s1⟩ := exists_isOscillatorSolutionOn_Iio hQ 0 1
  obtain ⟨A₁, B₁, hA₁, hB₁⟩ := exists_tendsto_amp hc hq hi
  obtain ⟨A₂, B₂, hA₂, hB₂⟩ := exists_tendsto_amp hs hq hi
  -- the Wronskian of the two fundamental solutions is `1` everywhere
  have hW : 2 * Complex.I * (A₁ * B₂ - B₁ * A₂) = 1 := by
    have hlim := ((hA₁.mul hB₂).sub (hB₁.mul hA₂)).const_mul (2 * Complex.I)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [Iio_mem_atBot (0 : ℝ)] with x hx
    have := hc.wronskian_eq hs isOpen_Iio isPreconnected_Iio (x := -1) (y := x)
      (by norm_num) hx
    rw [c0, c1, s0, s1] at this
    rw [← wronskian_amp c c' s s' x, ← this]
    ring
  set α := 2 * Complex.I * (A * B₂ - B * A₂) with hα
  set β := 2 * Complex.I * (B * A₁ - A * B₁) with hβ
  refine ⟨_, _, (hc.const_mul α).add (hs.const_mul β), ?_⟩
  have h1 : α * A₁ + β * A₂ = A := by
    rw [hα, hβ]
    linear_combination A * hW
  have h2 : α * B₁ + β * B₂ = B := by
    rw [hα, hβ]
    linear_combination B * hW
  refine tendsto_form (u := (fun x => α * c x) + fun x => β * s x)
    (v := (fun x => α * c' x) + fun x => β * s' x) ?_ ?_
  · refine h1 ▸ ((hA₁.const_mul α).add (hA₂.const_mul β)).congr fun x => ?_
    simp only [amp₁, Pi.add_apply]
    ring
  · refine h2 ▸ ((hB₁.const_mul α).add (hB₂.const_mul β)).congr fun x => ?_
    simp only [amp₂, Pi.add_apply]
    ring

/-- **The Wronskian of a solution and its conjugate** is `2 i (|A|² - |B|²)`, for a solution with
the asymptotic form `A e^(-ix) + B e^(ix)`. -/
theorem modeWronskian_of_asymptotic_form
    (h : IsOscillatorSolutionOn (fun x => 1 - q x) (Iio 0) u v) {A B : ℂ}
    (hu : Tendsto (fun x => u x - (A * Complex.exp (-(Complex.I * x))
        + B * Complex.exp (Complex.I * x))) atBot (𝓝 0))
    (hv : Tendsto (fun x => v x - (-Complex.I * A * Complex.exp (-(Complex.I * x))
        + Complex.I * B * Complex.exp (Complex.I * x))) atBot (𝓝 0))
    {x : ℝ} (hx : x < 0) :
    modeWronskian u v x = 2 * Complex.I * (Complex.normSq A - Complex.normSq B) := by
  have hr : Tendsto (fun x => u x - (A * em x + B * ep x)) atBot (𝓝 0) := hu
  have hs : Tendsto (fun x => v x - (-Complex.I * A * em x + Complex.I * B * ep x)) atBot
      (𝓝 0) := hv
  have small : ∀ (f e : ℝ → ℂ), Tendsto f atBot (𝓝 0) → (∀ x, ‖e x‖ = 1) →
      Tendsto (fun x => f x * e x / 2) atBot (𝓝 0) := by
    intro f e hf he
    have : Tendsto (fun x => f x * e x) atBot (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      exact (tendsto_zero_iff_norm_tendsto_zero.1 hf).congr fun x => by
        rw [norm_mul, he, mul_one]
    simpa using this.div_const 2
  have hA : Tendsto (amp₁ u v) atBot (𝓝 A) := by
    have h0 := hr.add (hs.const_mul Complex.I)
    rw [mul_zero, add_zero] at h0
    have t := (small _ _ h0 norm_ep).const_add A
    rw [add_zero] at t
    refine t.congr fun y => ?_
    have m := em_mul_ep y
    simp only [amp₁]
    linear_combination ((A * (em y * ep y) - B * ep y * ep y) / 2) * Complex.I_mul_I - A * m
  have hB : Tendsto (amp₂ u v) atBot (𝓝 B) := by
    have h0 := hr.sub (hs.const_mul Complex.I)
    rw [mul_zero, sub_zero] at h0
    have t := (small _ _ h0 norm_em).const_add B
    rw [add_zero] at t
    refine t.congr fun y => ?_
    have m := em_mul_ep y
    simp only [amp₂]
    linear_combination ((B * (em y * ep y) - A * em y * em y) / 2) * Complex.I_mul_I - B * m
  have hconj : ∀ y, modeWronskian u v y = 2 * Complex.I
      * (amp₁ u v y * conj (amp₁ u v y) - amp₂ u v y * conj (amp₂ u v y)) := by
    intro y
    have h1 : conj (em y) = ep y := by
      rw [em, ep, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul, neg_neg]
    have h2 : conj (ep y) = em y := by rw [← h1, Complex.conj_conj]
    have a1 : amp₂ (fun t => conj (u t)) (fun t => conj (v t)) y = conj (amp₁ u v y) := by
      simp only [amp₁, amp₂, map_div₀, map_mul, map_add, h2, Complex.conj_I, map_ofNat]
      ring
    have a2 : amp₁ (fun t => conj (u t)) (fun t => conj (v t)) y = conj (amp₂ u v y) := by
      simp only [amp₁, amp₂, map_div₀, map_mul, map_sub, h1, Complex.conj_I, map_ofNat]
      ring
    have := wronskian_amp u v (fun t => conj (u t)) (fun t => conj (v t)) y
    rw [a1, a2] at this
    rw [modeWronskian, ← this]
    ring
  have hlim := ((hA.mul ((Complex.continuous_conj.tendsto _).comp hA)).sub
    (hB.mul ((Complex.continuous_conj.tendsto _).comp hB))).const_mul (2 * Complex.I)
  rw [Complex.mul_conj, Complex.mul_conj] at hlim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [Iio_mem_atBot (0 : ℝ)] with y hy
  simp only [Function.comp_apply]
  rw [← hconj]
  exact h.modeWronskian_eq isOpen_Iio isPreconnected_Iio hx hy

/-- **Only one solution has a given asymptotic form**: two solutions whose difference tends to zero
at `-∞` agree, together with their derivatives. -/
theorem eqOn_of_asymptotic_form {u' v' : ℝ → ℂ}
    (h : IsOscillatorSolutionOn (fun x => 1 - q x) (Iio 0) u v)
    (h' : IsOscillatorSolutionOn (fun x => 1 - q x) (Iio 0) u' v')
    (hq : ContinuousOn q (Iio 0)) (hi : IntegrableOn q (Iic (-1)))
    (hu : Tendsto (fun x => u x - u' x) atBot (𝓝 0)) : EqOn u u' (Iio 0) ∧ EqOn v v' (Iio 0) := by
  -- a normalized solution that behaves like `e^(-ix)/√2`
  obtain ⟨w, z, hw, h1, h2⟩ := exists_solution_with_asymptotic_form hq hi 1 0
  set c : ℂ := ((√2 : ℝ) : ℂ)⁻¹ with hc
  have hc2 : c * conj c = 1 / 2 := by
    rw [hc, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat, one_div]
  have hW : ∀ x ∈ Iio (0 : ℝ),
      modeWronskian (fun x => c * w x) (fun x => c * z x) x = Complex.I := by
    intro x hx
    have := modeWronskian_of_asymptotic_form hw h1 h2 hx
    rw [map_one, map_zero, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, mul_one,
      modeWronskian] at this
    simp only [modeWronskian, map_mul]
    linear_combination (c * conj c) * this + (2 * Complex.I) * hc2
  refine (hw.const_mul c).eqOn_of_tendsto_sub h h' hW (k := 1) one_ne_zero (b := c)
    (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos))) ?_ hu
  have := h1.const_mul c
  rw [mul_zero] at this
  refine this.congr fun x => ?_
  rw [Complex.ofReal_one, one_mul]
  ring_nf

end PhysicsMath.Mathematics
