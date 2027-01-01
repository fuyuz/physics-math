module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.L2Space
public import PhysicsMath.Mathematics.LinearODEUnique
public import PhysicsMath.Mathematics.PotentialWave

/-!
# Solutions `e^{-iωt} χ(x)` of the wave equation with a potential

`χ'' = (V(x) - ω²) χ` with a real potential `V` and a complex frequency `ω`. Pure analysis; no
physical assumption is used.

## Main definitions
- `IsLineMode V ω χ χ'`
- `IsOutgoingRight ω χ χ'`, `IsOutgoingLeft ω χ χ'`: the leading term is `e^{iω|x|}`

## Main results
- `IsLineMode.current_eq`: the current `Im(χ̄ χ')` is constant if `ω²` is real
- `IsLineMode.isPotentialWave`: `e^{-iωt} χ` solves `∂_t² u - ∂_x² u + V u = 0`
- `IsLineMode.eq_zero_of_memLp`: for `V ≥ 0` and `Im ω ≠ 0` there is no solution with `χ` and `χ'`
  square integrable
- `IsLineMode.im_neg_of_outgoing`: for `V ≥ 0`, not zero, waves that leave at both ends have
  `Im ω < 0`
- `IsLineMode.darboux`: the potentials `W² ∓ W' + β` have the same solutions up to `χ' + W χ`
- `IsLineMode.rescale`
-/

@[expose] public section

open Filter Set MeasureTheory Complex
open scoped Topology ComplexConjugate

namespace PhysicsMath.Mathematics

variable {V W W' : ℝ → ℝ} {ω : ℂ} {χ χ' : ℝ → ℂ}

/-- `χ` solves `χ'' = (V - ω²) χ`, with the derivative `χ'`. -/
structure IsLineMode (V : ℝ → ℝ) (ω : ℂ) (χ χ' : ℝ → ℂ) : Prop where
  /-- `χ'` is the derivative of `χ`. -/
  hasDerivAt : ∀ x, HasDerivAt χ (χ' x) x
  /-- The differential equation. -/
  equation : ∀ x, HasDerivAt χ' (((V x : ℂ) - ω ^ 2) * χ x) x

/-- At `+∞` the leading term is `A e^{iωx}` with `A ≠ 0`: together with `e^{-iωt}`, a wave that
runs to the right. For `Im ω < 0` this does not single out the
solution: a multiple of the decaying incoming wave does not change the leading term. -/
def IsOutgoingRight (ω : ℂ) (χ χ' : ℝ → ℂ) : Prop :=
  ∃ A : ℂ, A ≠ 0 ∧ Tendsto (fun x : ℝ => χ x * exp (-(I * ω * x))) atTop (𝓝 A)
    ∧ Tendsto (fun x : ℝ => χ' x * exp (-(I * ω * x))) atTop (𝓝 (I * ω * A))

/-- At `-∞` the leading term is `B e^{-iωx}` with `B ≠ 0`: a wave that runs to the left. -/
def IsOutgoingLeft (ω : ℂ) (χ χ' : ℝ → ℂ) : Prop :=
  IsOutgoingRight ω (fun x => χ (-x)) fun x => -χ' (-x)

theorem isOutgoingLeft_iff :
    IsOutgoingLeft ω χ χ' ↔ ∃ B : ℂ, B ≠ 0
      ∧ Tendsto (fun x : ℝ => χ x * exp (I * ω * x)) atBot (𝓝 B)
      ∧ Tendsto (fun x : ℝ => χ' x * exp (I * ω * x)) atBot (𝓝 (-(I * ω * B))) := by
  have key : ∀ (f : ℝ → ℂ) (B : ℂ),
      Tendsto (fun x : ℝ => f (-x) * exp (-(I * ω * x))) atTop (𝓝 B)
        ↔ Tendsto (fun x : ℝ => f x * exp (I * ω * x)) atBot (𝓝 B) := fun f B => by
    constructor
    · intro h
      refine (h.comp tendsto_neg_atBot_atTop).congr fun x => ?_
      simp
    · intro h
      refine (h.comp tendsto_neg_atTop_atBot).congr fun x => ?_
      simp
  refine exists_congr fun B => and_congr_right fun _ => and_congr (key χ B) ?_
  rw [← key χ' (-(I * ω * B))]
  constructor
  · intro h
    have := h.neg
    simpa only [neg_mul, neg_neg] using this
  · intro h
    have := h.neg
    simpa only [neg_mul, neg_neg] using this

namespace IsLineMode

theorem continuous (h : IsLineMode V ω χ χ') : Continuous χ :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt x).continuousAt

theorem continuous_deriv (h : IsLineMode V ω χ χ') : Continuous χ' :=
  continuous_iff_continuousAt.2 fun x => (h.equation x).continuousAt

theorem contDiff (h : IsLineMode V ω χ χ') (hV : Continuous V) : ContDiff ℝ 2 χ := by
  have e : deriv χ = χ' := funext fun x => (h.hasDerivAt x).deriv
  have e' : deriv χ' = fun x => ((V x : ℂ) - ω ^ 2) * χ x :=
    funext fun x => (h.equation x).deriv
  have h1 : ContDiff ℝ 1 χ' := by
    refine contDiff_one_iff_deriv.2 ⟨fun x => (h.equation x).differentiableAt, ?_⟩
    rw [e']
    exact ((continuous_ofReal.comp hV).sub continuous_const).mul h.continuous
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun x => (h.hasDerivAt x).differentiableAt, by simp, e ▸ h1⟩

/-- A solution is determined by its value and derivative at one point. -/
theorem ext_of_eq {η η' : ℝ → ℂ} (h : IsLineMode V ω χ χ') (h' : IsLineMode V ω η η')
    (hV : Continuous V) {x₀ : ℝ} (h0 : χ x₀ = η x₀) (h1 : χ' x₀ = η' x₀) :
    χ = η ∧ χ' = η' := by
  set A : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := fun x =>
    (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
      + (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
        ((ContinuousLinearMap.mul ℝ ℂ ((V x : ℂ) - ω ^ 2)).comp
          (ContinuousLinearMap.fst ℝ ℂ ℂ)) with hA
  have hAc : Continuous A := by
    have : Continuous fun x => (V x : ℂ) - ω ^ 2 :=
      (continuous_ofReal.comp hV).sub continuous_const
    fun_prop
  have sol : ∀ {f f' : ℝ → ℂ}, IsLineMode V ω f f' → ∀ x,
      HasDerivAt (fun x => (f (x + x₀), f' (x + x₀)))
        (A (x + x₀) (f (x + x₀), f' (x + x₀))) x := fun hf x => by
    refine (((hf.hasDerivAt _).prodMk (hf.equation _)).comp_add_const x x₀).congr_deriv ?_
    simp [hA, sub_mul]
  have e := eq_of_hasDerivAt_linear (A := fun x => A (x + x₀))
    (hAc.comp (continuous_add_const x₀)) (sol h) (sol h') (by simp [h0, h1])
  have e' : ∀ x, (χ x, χ' x) = (η x, η' x) := fun x => by
    simpa using congrFun e (x - x₀)
  exact ⟨funext fun x => congrArg Prod.fst (e' x), funext fun x => congrArg Prod.snd (e' x)⟩

/-- The complex conjugate belongs to the frequency `-ω̄`. -/
theorem conjugate (h : IsLineMode V ω χ χ') :
    IsLineMode V (-conj ω) (fun x => conj (χ x)) fun x => conj (χ' x) := by
  refine ⟨fun x => (h.hasDerivAt x).star, fun x => (h.equation x).star.congr_deriv ?_⟩
  simp

/-- The mirror image. -/
theorem comp_neg (h : IsLineMode V ω χ χ') :
    IsLineMode (fun x => V (-x)) ω (fun x => χ (-x)) fun x => -χ' (-x) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simpa [Function.comp_def] using (h.hasDerivAt (-x)).scomp x (hasDerivAt_neg x)
  · simpa [Function.comp_def] using ((h.equation (-x)).scomp x (hasDerivAt_neg x)).fun_neg

/-- Stretching by the factor `k` divides the frequency by `k` and the potential by `k²`. -/
theorem rescale (h : IsLineMode V ω χ χ') {k : ℝ} (hk : k ≠ 0) :
    IsLineMode (fun x => V (x / k) / k ^ 2) (ω / k) (fun x => χ (x / k))
      fun x => χ' (x / k) / k := by
  have d : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x / k) k⁻¹ x := fun x => by
    simpa using (hasDerivAt_id x).div_const k
  have hkc : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  refine ⟨fun x => ?_, fun x => ?_⟩
  · refine ((h.hasDerivAt (x / k)).scomp x (d x)).congr_deriv ?_
    rw [real_smul, ofReal_inv, inv_mul_eq_div]
  · refine (((h.equation (x / k)).scomp x (d x)).div_const (k : ℂ)).congr_deriv ?_
    rw [real_smul, ofReal_inv]
    push_cast
    field_simp

/-- **The separated solution**: `u(t, x) = e^{-iωt} χ(x)` solves the wave equation. -/
theorem isPotentialWave (h : IsLineMode V ω χ χ') (hV : Continuous V) :
    IsPotentialWave V fun p : ℝ × ℝ => exp (-(I * ω * p.1)) * χ p.2 := by
  set e : ℝ → ℂ := fun t => exp (-(I * ω * t)) with he
  have de : ∀ t : ℝ, HasDerivAt e (-(I * ω) * e t) t := fun t => by
    have := (((hasDerivAt_id t).ofReal_comp.const_mul (I * ω)).neg).cexp
    refine this.congr_deriv ?_
    simp only [he, id_eq, Pi.neg_apply, ofReal_one]
    ring
  have hec : ContDiff ℝ 2 e :=
    ((contDiff_const.mul ofRealCLM.contDiff).neg).cexp
  have prod : ∀ (a : ℂ) (f : ℝ → ℂ) (t x : ℝ) (f' : ℂ), HasDerivAt f f' x →
      fstDeriv (fun p : ℝ × ℝ => a * e p.1 * f p.2) (t, x) = a * (-(I * ω) * e t) * f x
        ∧ sndDeriv (fun p : ℝ × ℝ => a * e p.1 * f p.2) (t, x) = a * e t * f' := by
    intro a f t x f' hf
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => a * e p.1 * f p.2) (t, x) :=
      (((de t).differentiableAt.comp (t, x) differentiableAt_fst).const_mul a).mul
        (hf.differentiableAt.comp (t, x) differentiableAt_snd)
    exact ⟨(hasDerivAt_fstDeriv hd).unique (((de t).const_mul a).mul_const (f x)),
      (hasDerivAt_sndDeriv hd).unique (hf.const_mul (a * e t))⟩
  have e1 : fstDeriv (fun p : ℝ × ℝ => 1 * e p.1 * χ p.2)
      = fun p => -(I * ω) * e p.1 * χ p.2 := funext fun p => by
    rw [(prod 1 χ p.1 p.2 _ (h.hasDerivAt _)).1]
    ring
  have e2 : sndDeriv (fun p : ℝ × ℝ => 1 * e p.1 * χ p.2)
      = fun p => 1 * e p.1 * χ' p.2 := funext fun p => (prod 1 χ p.1 p.2 _ (h.hasDerivAt _)).2
  have e0 : (fun p : ℝ × ℝ => exp (-(I * ω * p.1)) * χ p.2)
      = fun p : ℝ × ℝ => 1 * e p.1 * χ p.2 := funext fun p => by rw [one_mul]
  rw [e0]
  refine ⟨(contDiff_const.mul (hec.comp contDiff_fst)).mul ((h.contDiff hV).comp contDiff_snd),
    fun p => ?_⟩
  rw [e1, e2, (prod _ χ p.1 p.2 _ (h.hasDerivAt _)).1,
    (prod 1 χ' p.1 p.2 _ (h.equation _)).2, real_smul]
  linear_combination (e p.1 * χ p.2 * ω ^ 2) * I_sq

/-! ### No growing modes -/

/-- `Re(i ω̄ χ̄ χ')` is monotone, and strictly so unless the solution vanishes. -/
private theorem hasDerivAt_flux (h : IsLineMode V ω χ χ') (c : ℂ) (x : ℝ) :
    HasDerivAt (fun x => (c * (starRingEnd ℂ (χ x) * χ' x)).re)
      (c.re * normSq (χ' x) + (c * ((V x : ℂ) - ω ^ 2)).re * normSq (χ x)) x := by
  have d := reCLM.hasFDerivAt.comp_hasDerivAt x
    (((h.hasDerivAt x).star.mul (h.equation x)).const_mul c)
  refine d.congr_deriv ?_
  have e : c * (star (χ' x) * χ' x + star (χ x) * (((V x : ℂ) - ω ^ 2) * χ x))
      = c * (normSq (χ' x) : ℂ) + c * ((V x : ℂ) - ω ^ 2) * (normSq (χ x) : ℂ) := by
    rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self, starRingEnd_apply, starRingEnd_apply]
    ring
  rw [reCLM_apply, e, add_re, re_mul_ofReal, re_mul_ofReal]

/-- **The current `Im(χ̄ χ')` is constant** if `ω²` is real. -/
theorem current_eq (h : IsLineMode V ω χ χ') (hω : (ω ^ 2).im = 0) (x y : ℝ) :
    (starRingEnd ℂ (χ x) * χ' x).im = (starRingEnd ℂ (χ y) * χ' y).im := by
  have e : ∀ z : ℂ, (-I * z).re = z.im := fun z => by simp
  have hd : ∀ x, HasDerivAt (fun x => (starRingEnd ℂ (χ x) * χ' x).im) 0 x := fun x => by
    have d := hasDerivAt_flux h (-I) x
    simp only [e] at d
    refine d.congr_deriv ?_
    rw [sub_im, ofReal_im, hω, neg_re, I_re, neg_zero, zero_mul, sub_zero, zero_mul, add_zero]
  exact is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x y

private theorem eq_zero_of_flux_eq_zero (h : IsLineMode V ω χ χ') (hV0 : ∀ x, 0 ≤ V x)
    (hω : ω.im ≠ 0) (hF : ∀ x, (I * starRingEnd ℂ ω * (starRingEnd ℂ (χ x) * χ' x)).re = 0) :
    χ = 0 := by
  funext x
  have d := hasDerivAt_flux h (I * starRingEnd ℂ ω) x
  have z := d.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall hF))
  have c1 : (I * starRingEnd ℂ ω).re = ω.im := by simp
  have c2 : (I * starRingEnd ℂ ω * ((V x : ℂ) - ω ^ 2)).re = ω.im * (V x + normSq ω) := by
    rw [normSq_apply, pow_two]
    simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, conj_re, conj_im, ofReal_re,
      ofReal_im]
    ring
  rw [c1, c2, mul_assoc, ← mul_add] at z
  have z' := (mul_eq_zero.1 z).resolve_left hω
  have hω0 : 0 < normSq ω := normSq_pos.2 fun e => hω (by rw [e, zero_im])
  have h1 := mul_nonneg (add_nonneg (hV0 x) hω0.le) (normSq_nonneg (χ x))
  have h2 : (V x + normSq ω) * normSq (χ x) = 0 :=
    le_antisymm (by linarith [normSq_nonneg (χ' x)]) h1
  rw [Pi.zero_apply, ← normSq_eq_zero]
  exact (mul_eq_zero.1 h2).resolve_left (add_pos_of_nonneg_of_pos (hV0 x) hω0).ne'

private theorem monotone_flux (h : IsLineMode V ω χ χ') (hV0 : ∀ x, 0 ≤ V x)
    (hω : 0 < ω.im) :
    Monotone fun x => (I * starRingEnd ℂ ω * (starRingEnd ℂ (χ x) * χ' x)).re := by
  refine monotone_of_hasDerivAt_nonneg (fun x => hasDerivAt_flux h _ x) fun x => ?_
  have c1 : (I * starRingEnd ℂ ω).re = ω.im := by simp
  have c2 : (I * starRingEnd ℂ ω * ((V x : ℂ) - ω ^ 2)).re = ω.im * (V x + normSq ω) := by
    rw [normSq_apply, pow_two]
    simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, conj_re, conj_im, ofReal_re,
      ofReal_im]
    ring
  rw [Pi.zero_apply, c1, c2]
  exact add_nonneg (mul_nonneg hω.le (normSq_nonneg _))
    (mul_nonneg (mul_nonneg hω.le (add_nonneg (hV0 x) (normSq_nonneg _))) (normSq_nonneg _))

/-- A monotone integrable function on the line vanishes. -/
private theorem eq_zero_of_monotone_integrable {F : ℝ → ℝ} (hm : Monotone F)
    (hi : Integrable F) (x : ℝ) : F x = 0 := by
  have big : ∀ (s : Set ℝ) (c : ℝ), 0 < c → volume s = ⊤ → (∀ y ∈ s, c ≤ |F y|) →
      False := by
    intro s c hc hs h
    have := (hi.measure_norm_ge_lt_top hc).ne
    refine this (top_le_iff.1 (hs ▸ measure_mono fun y hy => ?_))
    exact h y hy
  rcases lt_trichotomy (F x) 0 with h | h | h
  · refine (big (Iic x) (-F x) (neg_pos.2 h) Real.volume_Iic fun y hy => ?_).elim
    exact (neg_le_neg (hm hy)).trans (neg_le_abs _)
  · exact h
  · exact (big (Ici x) (F x) h Real.volume_Ici fun y hy => (hm hy).trans (le_abs_self _)).elim

/-- **No growing modes**: for `V ≥ 0` and `Im ω ≠ 0` a solution with `χ` and `χ'` square
integrable vanishes. -/
theorem eq_zero_of_memLp (h : IsLineMode V ω χ χ') (hV0 : ∀ x, 0 ≤ V x) (hω : ω.im ≠ 0)
    (h2 : MemLp χ 2) (h2' : MemLp χ' 2) : χ = 0 := by
  have key : ∀ {ω : ℂ} {χ χ' : ℝ → ℂ}, IsLineMode V ω χ χ' → 0 < ω.im → MemLp χ 2 →
      MemLp χ' 2 → χ = 0 := by
    intro ω χ χ' h hω h2 h2'
    refine eq_zero_of_flux_eq_zero h hV0 hω.ne' fun x => ?_
    have hc : MemLp (fun x => starRingEnd ℂ (χ x)) 2 := h2.star
    have hi : Integrable fun x => starRingEnd ℂ (χ x) * χ' x := hc.integrable_mul h2'
    exact eq_zero_of_monotone_integrable (monotone_flux h hV0 hω)
      (hi.const_mul (I * starRingEnd ℂ ω)).re x
  rcases hω.lt_or_gt with hn | hp
  · have hc : χ = fun x => starRingEnd ℂ (starRingEnd ℂ (χ x)) := by simp
    -- the mirror image in time: `t ↦ -t` turns `ω` into `-ω`
    have h' : IsLineMode V (-ω) χ χ' := ⟨h.hasDerivAt, fun x => by rw [neg_sq]; exact h.equation x⟩
    exact key h' (by rw [neg_im]; exact neg_pos.2 hn) h2 h2'
  · exact key h hp h2 h2'

/-- **No growing modes** for boundary values: for `V ≥ 0` and `Im ω > 0`, a solution with
`χ̄ χ' → 0` at both ends vanishes. -/
theorem eq_zero_of_tendsto (h : IsLineMode V ω χ χ') (hV0 : ∀ x, 0 ≤ V x) (hω : 0 < ω.im)
    (hr : Tendsto (fun x => starRingEnd ℂ (χ x) * χ' x) atTop (𝓝 0))
    (hl : Tendsto (fun x => starRingEnd ℂ (χ x) * χ' x) atBot (𝓝 0)) : χ = 0 := by
  have hm := monotone_flux h hV0 hω
  have lim : ∀ l : Filter ℝ, Tendsto (fun x => starRingEnd ℂ (χ x) * χ' x) l (𝓝 0) →
      Tendsto (fun x => (I * starRingEnd ℂ ω * (starRingEnd ℂ (χ x) * χ' x)).re) l (𝓝 0) := by
    intro l hl
    have := (continuous_re.tendsto _).comp (hl.const_mul (I * starRingEnd ℂ ω))
    simpa [Function.comp_def] using this
  refine eq_zero_of_flux_eq_zero h hV0 hω.ne' fun x => ?_
  exact le_antisymm (hm.ge_of_tendsto (lim _ hr) x) (hm.le_of_tendsto (lim _ hl) x)

/-! ### Waves that leave at both ends -/

private theorem tendsto_of_outgoing_of_im_pos (hω : 0 < ω.im) (h : IsOutgoingRight ω χ χ') :
    Tendsto (fun x => starRingEnd ℂ (χ x) * χ' x) atTop (𝓝 0) := by
  obtain ⟨A, -, h1, h2⟩ := h
  have he : Tendsto (fun x : ℝ => exp (I * ω * x)) atTop (𝓝 0) := by
    rw [tendsto_exp_nhds_zero_iff]
    have : (fun x : ℝ => (I * ω * x).re) = fun x => -(ω.im * x) := by
      funext x
      simp [mul_re, mul_im]
    rw [this]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hω)
  have undo : ∀ (f : ℝ → ℂ) (a : ℂ),
      Tendsto (fun x : ℝ => f x * exp (-(I * ω * x))) atTop (𝓝 a) → Tendsto f atTop (𝓝 0) := by
    intro f a hf
    have := hf.mul he
    rw [mul_zero] at this
    refine this.congr fun x => ?_
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have := ((continuous_conj.tendsto 0).comp (undo χ A h1)).mul (undo χ' _ h2)
  simpa [Function.comp_def] using this

private theorem tendsto_current_of_real (hω : ω.im = 0) {A : ℂ}
    (h1 : Tendsto (fun x : ℝ => χ x * exp (-(I * ω * x))) atTop (𝓝 A))
    (h2 : Tendsto (fun x : ℝ => χ' x * exp (-(I * ω * x))) atTop (𝓝 (I * ω * A))) :
    Tendsto (fun x => (starRingEnd ℂ (χ x) * χ' x).im) atTop (𝓝 (ω.re * normSq A)) := by
  have hr : ω = (ω.re : ℂ) := Complex.ext (by simp) (by simpa using hω)
  have hl := (continuous_im.tendsto _).comp
    (((continuous_conj.tendsto _).comp h1).mul h2)
  have e : (starRingEnd ℂ A * (I * ω * A)).im = ω.re * normSq A := by
    rw [hr, ofReal_re, normSq_apply]
    simp only [mul_re, mul_im, I_re, I_im, conj_re, conj_im, ofReal_re, ofReal_im]
    ring
  rw [e] at hl
  refine hl.congr fun x => ?_
  have u : starRingEnd ℂ (exp (-(I * ω * x))) * exp (-(I * ω * x)) = 1 := by
    rw [← exp_conj, ← exp_add, hr]
    simp
  simp only [Function.comp_apply, map_mul]
  congr 1
  linear_combination (starRingEnd ℂ (χ x) * χ' x) * u

/-- **A real frequency `ω ≠ 0` is excluded** for waves that leave at both ends: the current
`Im(χ̄ χ')` is constant and would have to point in both directions. -/
theorem not_outgoing_of_real (h : IsLineMode V ω χ χ') (hω : ω.im = 0) (hω0 : ω ≠ 0)
    (hr : IsOutgoingRight ω χ χ') (hl : IsOutgoingLeft ω χ χ') : False := by
  obtain ⟨A, hA, a1, a2⟩ := hr
  obtain ⟨B, hB, b1, b2⟩ := hl
  have hre : ω.re ≠ 0 := fun e => hω0 (Complex.ext e hω)
  set J : ℝ → ℝ := fun x => (starRingEnd ℂ (χ x) * χ' x).im with hJ
  have hc : ∀ x, J x = J 0 := fun x =>
    h.current_eq (by rw [pow_two, mul_im, hω, mul_zero, zero_mul, add_zero]) x 0
  have t1 := tendsto_current_of_real hω a1 a2
  have t2 := tendsto_current_of_real hω b1 b2
  have c1 : J 0 = ω.re * normSq A :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (hc x).symm) t1
  have c2 : -J 0 = ω.re * normSq B := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun x => ?_) t2
    rw [← hc (-x), hJ]
    simp
  have : ω.re * (normSq A + normSq B) = 0 := by linear_combination -c1 - c2
  have z := (mul_eq_zero.1 this).resolve_left hre
  have := normSq_pos.2 hA
  have := normSq_pos.2 hB
  linarith

private theorem not_outgoing_zero (h : IsLineMode V 0 χ χ') (hV : Continuous V)
    (hV0 : ∀ x, 0 ≤ V x) (hV1 : ∃ x, 0 < V x) (hr : IsOutgoingRight 0 χ χ')
    (hl : IsOutgoingLeft 0 χ χ') : False := by
  obtain ⟨A, hA, a1, a2⟩ := hr
  obtain ⟨B, -, b1, b2⟩ := isOutgoingLeft_iff.1 hl
  simp only [mul_zero, zero_mul, neg_zero, exp_zero, mul_one] at a1 a2 b1 b2
  set F : ℝ → ℝ := fun x => (starRingEnd ℂ (χ x) * χ' x).re with hF
  have eF : F = fun x => (1 * (starRingEnd ℂ (χ x) * χ' x)).re :=
    funext fun x => by rw [hF, one_mul]
  have d : ∀ x, HasDerivAt F (normSq (χ' x) + V x * normSq (χ x)) x := fun x => by
    rw [eF]
    exact (hasDerivAt_flux h 1 x).congr_deriv (by simp)
  have hm : Monotone F := monotone_of_hasDerivAt_nonneg d fun x =>
    add_nonneg (normSq_nonneg _) (mul_nonneg (hV0 x) (normSq_nonneg _))
  have lim : ∀ (l : Filter ℝ) (a : ℂ), Tendsto χ l (𝓝 a) → Tendsto χ' l (𝓝 0) →
      Tendsto F l (𝓝 0) := by
    intro l a h1 h2
    have := (continuous_re.tendsto _).comp (((continuous_conj.tendsto _).comp h1).mul h2)
    rw [mul_zero, zero_re] at this
    exact this
  have F0 : ∀ x, F x = 0 := fun x =>
    le_antisymm (hm.ge_of_tendsto (lim _ A a1 a2) x) (hm.le_of_tendsto (lim _ B b1 b2) x)
  have z : ∀ x, normSq (χ' x) = 0 ∧ V x * normSq (χ x) = 0 := fun x => by
    have := (d x).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall F0))
    exact (add_eq_zero_iff_of_nonneg (normSq_nonneg _)
      (mul_nonneg (hV0 x) (normSq_nonneg _))).1 this
  obtain ⟨x₀, hx₀⟩ := hV1
  have h0 : χ x₀ = 0 := normSq_eq_zero.1 ((mul_eq_zero.1 (z x₀).2).resolve_left hx₀.ne')
  have h1 : χ' x₀ = 0 := normSq_eq_zero.1 (z x₀).1
  have zero : IsLineMode V 0 (fun _ => 0) fun _ => 0 :=
    ⟨fun x => hasDerivAt_const x 0, fun x => by simpa using hasDerivAt_const x (0 : ℂ)⟩
  have e := (h.ext_of_eq zero hV h0 h1).1
  rw [e] at a1
  exact hA (tendsto_nhds_unique a1 tendsto_const_nhds)

/-- **Waves that leave at both ends are damped**: for a potential `V ≥ 0` that is not identically
zero, `Im ω < 0`. -/
theorem im_neg_of_outgoing (h : IsLineMode V ω χ χ') (hV : Continuous V) (hV0 : ∀ x, 0 ≤ V x)
    (hV1 : ∃ x, 0 < V x) (hr : IsOutgoingRight ω χ χ') (hl : IsOutgoingLeft ω χ χ') :
    ω.im < 0 := by
  rcases lt_trichotomy ω.im 0 with hn | h0 | hp
  · exact hn
  · rcases eq_or_ne ω 0 with rfl | hω
    · exact (h.not_outgoing_zero hV hV0 hV1 hr hl).elim
    · exact (h.not_outgoing_of_real h0 hω hr hl).elim
  · have z := h.eq_zero_of_tendsto hV0 hp (tendsto_of_outgoing_of_im_pos hp hr) (by
      have := (tendsto_of_outgoing_of_im_pos hp hl).neg.comp tendsto_neg_atBot_atTop
      simpa [Function.comp_def] using this)
    obtain ⟨A, hA, a1, -⟩ := hr
    rw [z] at a1
    simp only [Pi.zero_apply, zero_mul] at a1
    exact absurd (tendsto_nhds_unique a1 tendsto_const_nhds) hA

/-! ### Potentials with the same frequencies -/

/-- **The transformation of Darboux**: if `χ` solves the equation with `W² - W' + β`, then
`χ' + W χ` solves it with `W² + W' + β`, with the same `ω`. -/
theorem darboux {β : ℝ} (hW : ∀ x, HasDerivAt W (W' x) x)
    (h : IsLineMode (fun x => W x ^ 2 - W' x + β) ω χ χ') :
    IsLineMode (fun x => W x ^ 2 + W' x + β) ω (fun x => χ' x + W x * χ x)
      fun x => ((W x ^ 2 + β : ℝ) - ω ^ 2) * χ x + W x * χ' x := by
  have hWc : ∀ x, HasDerivAt (fun x => (W x : ℂ)) (W' x) x := fun x => (hW x).ofReal_comp
  refine ⟨fun x => ?_, fun x => ?_⟩
  · refine ((h.equation x).fun_add ((hWc x).fun_mul (h.hasDerivAt x))).congr_deriv ?_
    push_cast
    ring
  · have hs : HasDerivAt (fun x => ((W x ^ 2 + β : ℝ) : ℂ) - ω ^ 2)
        (((2 * W x * W' x : ℝ) : ℂ)) x := by
      have := (((hW x).fun_pow 2).add_const β).ofReal_comp.sub_const (ω ^ 2)
      refine this.congr_deriv ?_
      push_cast
      ring
    refine ((hs.fun_mul (h.hasDerivAt x)).fun_add ((hWc x).fun_mul (h.equation x))).congr_deriv
      ?_
    push_cast
    ring

end IsLineMode

end PhysicsMath.Mathematics
