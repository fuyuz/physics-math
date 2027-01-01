module

public import PhysicsMath.Mathematics.TwoPoleTriangle

/-!
# A regulated integral with two poles

The integral of `((x₁+β)² + (x₂+β)²)/((1-x₁)(1-x₂)) - β (1/(1-x₁)² + 1/(1-x₂)²)` over the
region `β ≤ (1-x₁)(1-x₂)`, `(1-x₁) + (1-x₂) ≤ 1 + β`, computed in closed form for
`0 < β ≤ 1`, and its behaviour for `β → 0`. Pure mathematics; no physical assumption is used.

## Main results
- `integral_regulatedTriangle`: the closed form
- `tendsto_regulatedCut_sub_logs`: `ln² β + 3 ln β + 5 - π²/3 + o(1)`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-- The region `β ≤ (1-x₁)(1-x₂)`, `(1-x₁) + (1-x₂) ≤ 1 + β`, with `x₁, x₂ ≤ 1`. -/
def regulatedTriangle (β : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ≤ 1 ∧ x.2 ≤ 1 ∧ β ≤ (1 - x.1) * (1 - x.2) ∧ (1 - x.1) + (1 - x.2) ≤ 1 + β}

/-- `((x₁+β)² + (x₂+β)²)/((1-x₁)(1-x₂)) - β (1/(1-x₁)² + 1/(1-x₂)²)`. -/
noncomputable def regulatedPoles (β : ℝ) (x : ℝ × ℝ) : ℝ :=
  ((x.1 + β) ^ 2 + (x.2 + β) ^ 2) / ((1 - x.1) * (1 - x.2))
    - β * (1 / (1 - x.1) ^ 2 + 1 / (1 - x.2) ^ 2)

/-- The integral of `regulatedPoles β` over `regulatedTriangle β`. -/
noncomputable def regulatedCut (β : ℝ) : ℝ :=
  (1 + β) ^ 2 * log β ^ 2 - 2 * (1 + β) ^ 2 * log (1 + β) * log β
    + (3 + 4 * β + 3 * β ^ 2) * log β + 5 * (1 - β ^ 2)
    + 2 * (1 + β) ^ 2 * (dilog (β / (1 + β)) - dilog (1 / (1 + β)))

theorem isClosed_regulatedTriangle (β : ℝ) : IsClosed (regulatedTriangle β) := by
  simp only [regulatedTriangle, ofPred_and]
  exact (isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le continuous_snd continuous_const).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le (by fun_prop) continuous_const)))

theorem continuousOn_regulatedCut : ContinuousOn regulatedCut (Ioi 0) := by
  have h0 : ∀ β ∈ Ioi (0 : ℝ), β ≠ 0 := fun β hβ => ne_of_gt hβ
  have h1 : ∀ β ∈ Ioi (0 : ℝ), 1 + β ≠ 0 := fun β (hβ : 0 < β) => by positivity
  have hl : ContinuousOn (fun β => log β) (Ioi 0) := continuousOn_id.log h0
  have hl1 : ContinuousOn (fun β => log (1 + β)) (Ioi 0) :=
    ContinuousOn.log (by fun_prop) h1
  have hq : ContinuousOn (fun β : ℝ => dilog (β / (1 + β))) (Ioi 0) := by
    refine continuousOn_dilog.comp (ContinuousOn.div continuousOn_id (by fun_prop) h1)
      fun β (hβ : 0 < β) => ?_
    have h : 0 < 1 + β := by linarith
    exact ⟨(div_pos hβ h).le, (div_le_one h).2 (by linarith)⟩
  have hq1 : ContinuousOn (fun β : ℝ => dilog (1 / (1 + β))) (Ioi 0) := by
    refine continuousOn_dilog.comp (ContinuousOn.div continuousOn_const (by fun_prop) h1)
      fun β (hβ : 0 < β) => ?_
    have h : 0 < 1 + β := by linarith
    exact ⟨(div_pos one_pos h).le, (div_le_one h).2 (by linarith)⟩
  have h2 : ContinuousOn (fun β : ℝ => (1 + β) ^ 2) (Ioi 0) := by fun_prop
  exact (((((h2.mul (hl.pow 2)).sub (((continuousOn_const.mul h2).mul hl1).mul hl)).add
    ((by fun_prop : ContinuousOn (fun β : ℝ => 3 + 4 * β + 3 * β ^ 2) (Ioi 0)).mul hl)).add
    (by fun_prop)).add ((continuousOn_const.mul h2).mul (hq.sub hq1)))

/-- The integrand is not negative in the region. -/
theorem regulatedPoles_nonneg {β : ℝ} (hβ : 0 ≤ β) {x : ℝ × ℝ} (hx : x ∈ regulatedTriangle β) :
    0 ≤ regulatedPoles β x := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  set a := 1 - x.1 with ha
  set b := 1 - x.2 with hb
  have ha0 : 0 ≤ a := sub_nonneg.2 h1
  have hb0 : 0 ≤ b := sub_nonneg.2 h2
  have e1 : x.1 + β = 1 + β - a := by rw [ha]; ring
  have e2 : x.2 + β = 1 + β - b := by rw [hb]; ring
  rw [regulatedPoles, ← ha, ← hb, e1, e2]
  rcases ha0.eq_or_lt with h | ha'
  · rw [← h, zero_mul, div_zero, zero_pow two_ne_zero, div_zero, zero_add, zero_sub,
      neg_nonneg]
    rw [← h, zero_mul] at h3
    have : β = 0 := le_antisymm h3 hβ
    rw [this, zero_mul]
  rcases hb0.eq_or_lt with h | hb'
  · rw [← h, mul_zero, div_zero, zero_pow two_ne_zero, div_zero, add_zero, zero_sub,
      neg_nonneg]
    rw [← h, mul_zero] at h3
    have : β = 0 := le_antisymm h3 hβ
    rw [this, zero_mul]
  have e : ((1 + β - a) ^ 2 + (1 + β - b) ^ 2) / (a * b) - β * (1 / a ^ 2 + 1 / b ^ 2)
      = (a * b * ((1 + β - a) ^ 2 + (1 + β - b) ^ 2) - β * (a ^ 2 + b ^ 2)) / (a * b) ^ 2 := by
    have := ha'.ne'
    have := hb'.ne'
    field_simp
    ring
  rw [e]
  refine div_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (by positivity))
  refine mul_le_mul_of_nonneg_left ?_ hβ
  nlinarith [mul_nonneg (show 0 ≤ 1 + β by linarith) (sub_nonneg.2 h4)]

/-- In the region both variables are smaller than one, so that the integrand has no pole there. -/
theorem lt_one_of_mem_regulatedTriangle {β : ℝ} (hβ : 0 < β) {x : ℝ × ℝ}
    (hx : x ∈ regulatedTriangle β) : x.1 < 1 ∧ x.2 < 1 := by
  obtain ⟨h1, h2, h3, -⟩ := hx
  refine ⟨h1.lt_of_ne fun h => ?_, h2.lt_of_ne fun h => ?_⟩
  · rw [h, sub_self, zero_mul] at h3
    exact absurd h3 (not_le.2 hβ)
  · rw [h, sub_self, mul_zero] at h3
    exact absurd h3 (not_le.2 hβ)

theorem isCompact_regulatedTriangle (β : ℝ) : IsCompact (regulatedTriangle β) := by
  refine (isCompact_Icc (a := (-β, -β)) (b := (1, 1))).of_isClosed_subset
    (isClosed_regulatedTriangle β) fun x hx => ?_
  obtain ⟨h1, h2, -, h4⟩ := hx
  exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, h1, h2⟩

theorem integrableOn_regulatedPoles {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (regulatedPoles β) (regulatedTriangle β) := by
  refine ContinuousOn.integrableOn_compact (isCompact_regulatedTriangle β) ?_
  have h : ∀ x ∈ regulatedTriangle β, 1 - x.1 ≠ 0 ∧ 1 - x.2 ≠ 0 := fun x hx =>
    have := lt_one_of_mem_regulatedTriangle hβ hx
    ⟨(sub_pos.2 this.1).ne', (sub_pos.2 this.2).ne'⟩
  unfold regulatedPoles
  refine (ContinuousOn.div (by fun_prop) (by fun_prop)
    fun x hx => mul_ne_zero (h x hx).1 (h x hx).2).sub (continuousOn_const.mul
    ((ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => pow_ne_zero 2 (h x hx).1).add
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => pow_ne_zero 2 (h x hx).2)))

/-- For `β ≤ 1` both `1 - x₁` and `1 - x₂` lie between `β` and `1` in the region. -/
theorem one_sub_mem_Icc_of_mem_regulatedTriangle {β : ℝ} (hβ1 : β ≤ 1) {x : ℝ × ℝ}
    (hx : x ∈ regulatedTriangle β) : 1 - x.1 ∈ Icc β 1 ∧ 1 - x.2 ∈ Icc β 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have key : ∀ a b : ℝ, 0 ≤ a → β ≤ a * b → a + b ≤ 1 + β → a ∈ Icc β 1 := by
    intro a b ha hab hs
    have h : 0 ≤ (a - β) * (1 - a) := by
      nlinarith [mul_le_mul_of_nonneg_left (show b ≤ 1 + β - a by linarith) ha]
    rcases mul_nonneg_iff.1 h with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> exact ⟨by linarith, by linarith⟩
  exact ⟨key _ _ (sub_nonneg.2 h1) h3 h4,
    key _ _ (sub_nonneg.2 h2) (by rwa [mul_comm]) (by rwa [add_comm])⟩

/-- The bounds of the second variable, in terms of `a = 1 - x₁`. -/
private theorem mem_regulatedTriangle_iff {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (x₁ x₂ : ℝ) :
    (x₁, x₂) ∈ regulatedTriangle β ↔
      x₁ ∈ Icc 0 (1 - β) ∧ x₂ ∈ Icc (1 - x₁ - β) (1 - β / (1 - x₁)) := by
  constructor
  · intro h
    have haI := (one_sub_mem_Icc_of_mem_regulatedTriangle hβ1 h).1
    obtain ⟨-, -, h3, h4⟩ := h
    dsimp only at haI h3 h4
    have hb : β / (1 - x₁) ≤ 1 - x₂ := (div_le_iff₀' (hβ.trans_le haI.1)).2 h3
    exact ⟨⟨by linarith [haI.2], by linarith [haI.1]⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have ha : 0 < 1 - x₁ := by linarith
    have hb : β / (1 - x₁) ≤ 1 - x₂ := by linarith
    have hb0 : 0 ≤ β / (1 - x₁) := div_nonneg hβ.le ha.le
    exact ⟨by dsimp only; linarith, by dsimp only; linarith, (div_le_iff₀' ha).1 hb,
      by dsimp only; linarith⟩

private theorem setIntegral_regulatedTriangle {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (regulatedTriangle β)) :
    ∫ x in regulatedTriangle β, f x
      = ∫ x₁ in (0 : ℝ)..(1 - β), ∫ x₂ in (1 - x₁ - β)..(1 - β / (1 - x₁)), f (x₁, x₂) := by
  have hm : MeasurableSet (regulatedTriangle β) := (isClosed_regulatedTriangle β).measurableSet
  have hi : Integrable ((regulatedTriangle β).indicator f) := hf.integrable_indicator hm
  rw [← MeasureTheory.integral_indicator hm, Measure.volume_eq_prod, integral_prod _ hi,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  by_cases ha : a ∈ Icc 0 (1 - β)
  · have ha0 : 0 < 1 - a := by linarith [ha.2]
    have hle : 1 - a - β ≤ 1 - β / (1 - a) := by
      have h : β / (1 - a) ≤ a + β := by
        rw [div_le_iff₀ ha0]
        nlinarith [mul_nonneg ha.1 (show 0 ≤ 1 - β - a by linarith [ha.2])]
      linarith
    rw [indicator_of_mem ha, intervalIntegral.integral_of_le hle,
      ← integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    have h := mem_regulatedTriangle_iff hβ hβ1 a b
    by_cases hb : b ∈ Icc (1 - a - β) (1 - β / (1 - a))
    · simp only [indicator_of_mem hb, indicator_of_mem (h.2 ⟨ha, hb⟩)]
    · simp only [indicator_of_notMem hb, indicator_of_notMem (fun c => hb (h.1 c).2)]
  · rw [indicator_of_notMem ha]
    refine integral_eq_zero_of_ae (ae_of_all _ fun b => ?_)
    exact indicator_of_notMem (fun c => ha ((mem_regulatedTriangle_iff hβ hβ1 a b).1 c).1) f

/-- The integral over the second variable, as a function of `a = 1 - x₁`. -/
private noncomputable def regulatedInner (β a : ℝ) : ℝ :=
  ((1 + β - a) ^ 2 + (1 + β) ^ 2) / a * (log a + log (1 + β - a) - log β)
    - 2 * (1 + β) * (1 + β - a - β / a) / a + ((1 + β - a) ^ 2 - β ^ 2 / a ^ 2) / (2 * a)
    - β * (1 + β - a - β / a) / a ^ 2 - a + β / (1 + β - a)

private theorem inner_regulatedPoles {β a : ℝ} (hβ : 0 < β) (ha : a ∈ Icc β 1) :
    ∫ x₂ in (a - β)..(1 - β / a), regulatedPoles β (1 - a, x₂) = regulatedInner β a := by
  have ha0 : 0 < a := hβ.trans_le ha.1
  set K := 1 + β with hK
  have hKa : 0 < K - a := by linarith [ha.2]
  have hBa : β / a ≤ K - a := by
    rw [div_le_iff₀ ha0]
    nlinarith [mul_nonneg (sub_nonneg.2 ha.1) (sub_nonneg.2 ha.2)]
  have hle : a - β ≤ 1 - β / a := by linarith
  have hb : ∀ x ∈ uIcc (a - β) (1 - β / a), 0 < 1 - x := fun x hx => by
    rw [uIcc_of_le hle] at hx
    have : 0 < β / a := div_pos hβ ha0
    linarith [hx.2]
  set H : ℝ → ℝ := fun x => -((K - a) ^ 2 + K ^ 2) / a * log (1 - x) + 2 * K * (1 - x) / a
    - (1 - x) ^ 2 / (2 * a) - β * x / a ^ 2 - β / (1 - x) with hH
  have hd : ∀ x ∈ uIcc (a - β) (1 - β / a), HasDerivAt H (regulatedPoles β (1 - a, x)) x := by
    intro x hx
    have h1 := (hb x hx).ne'
    have hs := (hasDerivAt_id x).const_sub 1
    have A := (hs.log h1).const_mul (-((K - a) ^ 2 + K ^ 2) / a)
    have B := (hs.const_mul (2 * K)).div_const a
    have C := (hs.pow 2).div_const (2 * a)
    have D := ((hasDerivAt_id x).const_mul β).div_const (a ^ 2)
    have E := (hasDerivAt_const x β).div hs h1
    refine ((((A.add B).sub C).sub D).sub E).congr_deriv ?_
    simp only [regulatedPoles, id_eq, sub_sub_cancel]
    rw [show 1 - a + β = K - a by rw [hK]; ring, show x + β = K - (1 - x) by rw [hK]; ring]
    push_cast
    have := ha0.ne'
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => regulatedPoles β (1 - a, x)) volume (a - β)
      (1 - β / a) := by
    refine ContinuousOn.intervalIntegrable ?_
    have h1 : ∀ x ∈ uIcc (a - β) (1 - β / a), 1 - x ≠ 0 := fun x hx => (hb x hx).ne'
    simp only [regulatedPoles, sub_sub_cancel]
    refine (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => mul_ne_zero ha0.ne' (h1 x hx)).sub (continuousOn_const.mul
      (continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun x hx => pow_ne_zero 2 (h1 x hx))))
  rw [integral_eq_sub_of_hasDerivAt hd hint]
  have e1 : 1 - (1 - β / a) = β / a := sub_sub_cancel _ _
  have e2 : 1 - (a - β) = K - a := by rw [hK]; ring
  have := ha0.ne'
  have := hKa.ne'
  simp only [hH, e1, e2, log_div hβ.ne' ha0.ne', regulatedInner, ← hK]
  rw [hK]
  field_simp
  ring

/-- **The closed form of the regulated integral**. -/
theorem integral_regulatedTriangle {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∫ x in regulatedTriangle β, regulatedPoles β x = regulatedCut β := by
  set K := 1 + β with hK
  have hK0 : 0 < K := by linarith
  have ha : ∀ a ∈ uIcc β 1, 0 < a ∧ 0 < K - a := fun a ha => by
    rw [uIcc_of_le hβ1] at ha
    exact ⟨hβ.trans_le ha.1, by linarith [ha.2]⟩
  set G : ℝ → ℝ := fun a =>
    2 * K ^ 2 * (log a ^ 2 / 2 - log β * log a + log K * log a - dilog (a / K))
    + (a ^ 2 / 2 * log a - a ^ 2 / 4 - 2 * K * (a * log a - a))
    + ((K - a) ^ 2 / 2 * log (K - a) - (K - a) ^ 2 / 4
      + K * ((K - a) * log (K - a) - (K - a)))
    - log β * (a ^ 2 / 2 - 2 * K * a) + (-(3 * K ^ 2) / 2 + β) * log a - K * β / a
    - β ^ 2 / (4 * a ^ 2) + K * a - a ^ 2 / 4 - β * log (K - a) with hG
  have hd : ∀ a ∈ uIcc β 1, HasDerivAt G (regulatedInner β a) a := by
    intro a h
    obtain ⟨h0, h1⟩ := ha a h
    have hid := hasDerivAt_id a
    have hsub := hid.const_sub K
    have hlog := hasDerivAt_log h0.ne'
    have hlogK := hsub.log h1.ne'
    have hsq := hasDerivAt_pow 2 a
    have hLi : HasDerivAt (fun a => dilog (a / K)) (-(log (K - a) - log K) / a) a := by
      have hw : a / K ∈ Ioo (0 : ℝ) 1 := ⟨div_pos h0 hK0, (div_lt_one hK0).2 (by linarith)⟩
      refine ((hasDerivAt_dilog hw).comp a (hid.div_const K)).congr_deriv ?_
      have := h0.ne'
      rw [one_sub_div hK0.ne', log_div h1.ne' hK0.ne']
      field_simp
    have A := ((((hlog.pow 2).div_const 2).sub (hlog.const_mul (log β))).add
      (hlog.const_mul (log K))).sub hLi |>.const_mul (2 * K ^ 2)
    have B := (((hsq.div_const 2).mul hlog).sub (hsq.div_const 4)).sub
      (((hid.mul hlog).sub hid).const_mul (2 * K))
    have C := ((((hsub.pow 2).div_const 2).mul hlogK).sub ((hsub.pow 2).div_const 4)).add
      (((hsub.mul hlogK).sub hsub).const_mul K)
    have D := ((hsq.div_const 2).sub (hid.const_mul (2 * K))).const_mul (log β)
    have E := hlog.const_mul (-(3 * K ^ 2) / 2 + β)
    have F := (hasDerivAt_const a (K * β)).div hid h0.ne'
    have F' := (hasDerivAt_const a (β ^ 2)).div (hsq.const_mul 4)
      (mul_ne_zero four_ne_zero (pow_ne_zero 2 h0.ne'))
    have total := ((((((((A.add B).add C).sub D).add E).sub F).sub F').add
      (hid.const_mul K)).sub (hsq.div_const 4)).sub (hlogK.const_mul β)
    refine total.congr_deriv ?_
    simp only [regulatedInner, ← hK, id_eq, Pi.pow_apply]
    push_cast
    have := h0.ne'
    have := h1.ne'
    rw [hK]
    rw [hK] at this
    field_simp
    ring
  have hint : IntervalIntegrable (regulatedInner β) volume β 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have h0 : ∀ a ∈ uIcc β 1, a ≠ 0 := fun a h => (ha a h).1.ne'
    have h1 : ∀ a ∈ uIcc β 1, 1 + β - a ≠ 0 := fun a h => (ha a h).2.ne'
    unfold regulatedInner
    have hq : ContinuousOn (fun a => β / a) (uIcc β 1) := continuousOn_const.div continuousOn_id h0
    have hl : ContinuousOn (fun a => log a + log (1 + β - a) - log β) (uIcc β 1) :=
      ((continuousOn_id.log h0).add (ContinuousOn.log (by fun_prop) h1)).sub continuousOn_const
    refine ((((((ContinuousOn.div (by fun_prop) continuousOn_id h0).mul hl).sub
      (ContinuousOn.div (by fun_prop) continuousOn_id h0)).add
      (ContinuousOn.div ((ContinuousOn.sub (by fun_prop)
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun a h => pow_ne_zero 2 (h0 a h))))
        (by fun_prop) fun a h => mul_ne_zero two_ne_zero (h0 a h))).sub
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun a h => pow_ne_zero 2 (h0 a h))).sub
      continuousOn_id).add (ContinuousOn.div (by fun_prop) (by fun_prop) h1)
  have hinner : ∀ x₁ ∈ uIcc 0 (1 - β),
      ∫ x₂ in (1 - x₁ - β)..(1 - β / (1 - x₁)), regulatedPoles β (x₁, x₂)
        = regulatedInner β (1 - x₁) := by
    intro x₁ h
    rw [uIcc_of_le (by linarith)] at h
    have := inner_regulatedPoles (a := 1 - x₁) hβ ⟨by linarith [h.2], by linarith [h.1]⟩
    rwa [sub_sub_cancel] at this
  rw [setIntegral_regulatedTriangle hβ hβ1 (integrableOn_regulatedPoles hβ),
    integral_congr hinner, integral_comp_sub_left (regulatedInner β) 1, sub_sub_cancel, sub_zero,
    integral_eq_sub_of_hasDerivAt hd hint]
  have e1 : K - 1 = β := by rw [hK]; ring
  have e2 : K - β = 1 := by rw [hK]; ring
  simp only [hG, e1, e2, log_one, regulatedCut, ← hK]
  have := hβ.ne'
  rw [hK]
  field_simp
  ring

/-- **The behaviour for a small regulator**: `ln² β + 3 ln β + 5 - π²/3 + o(1)`. -/
theorem tendsto_regulatedCut_sub_logs :
    Tendsto (fun β => regulatedCut β - (log β ^ 2 + 3 * log β + 5 - π ^ 2 / 3))
      (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun β : ℝ => β) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlog : Tendsto (fun β : ℝ => β * log β) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [zero_mul] at this
  have hlog2 : Tendsto (fun β : ℝ => β * log β ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).pow 2
    rw [zero_pow two_ne_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    rw [mul_pow, ← rpow_mul_natCast hβ.le, mul_comm]
    norm_num
  have hK : Tendsto (fun β : ℝ => log (1 + β)) (𝓝[>] 0) (𝓝 0) := by
    have := (hid.const_add 1).log (by norm_num)
    simpa using this
  have hKl : Tendsto (fun β : ℝ => log β * log (1 + β)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun β : ℝ => log (1 + β) / β) (𝓝[>] 0) (𝓝 1) := by
      have h1 : HasDerivAt (fun z : ℝ => log (1 + z)) 1 0 := by
        refine (((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)).congr_deriv ?_
        norm_num
      refine (h1.tendsto_slope.mono_left (nhdsWithin_mono _ fun z hz => ne_of_gt hz)).congr'
        (Eventually.of_forall fun z => ?_)
      rw [slope_def_field, sub_zero, add_zero, log_one, sub_zero]
    have h := hlog.mul h2
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    have := hβ.ne'
    field_simp
  have hq : ∀ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∨ Tendsto f (𝓝[>] 0) (𝓝 1) →
      (∀ᶠ β in 𝓝[>] 0, f β ∈ Icc (0 : ℝ) 1) → ∀ c ∈ Icc (0 : ℝ) 1,
      Tendsto f (𝓝[>] 0) (𝓝 c) → Tendsto (fun β => dilog (f β)) (𝓝[>] 0) (𝓝 (dilog c)) :=
    fun f _ hf c hc h => (continuousOn_dilog c hc).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h, hf⟩)
  have hmem : ∀ᶠ β : ℝ in 𝓝[>] 0, β / (1 + β) ∈ Icc (0 : ℝ) 1
      ∧ 1 / (1 + β) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    have h : 0 < 1 + β := by linarith
    exact ⟨⟨(div_pos hβ h).le, (div_le_one h).2 (by linarith)⟩,
      (div_pos one_pos h).le, (div_le_one h).2 (by linarith)⟩
  have h0 : Tendsto (fun β : ℝ => β / (1 + β)) (𝓝[>] 0) (𝓝 0) := by
    have := hid.div (hid.const_add 1) (by norm_num)
    simpa [Pi.div_def] using this
  have h1 : Tendsto (fun β : ℝ => 1 / (1 + β)) (𝓝[>] 0) (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).div (hid.const_add 1) (by norm_num)
    simpa [Pi.div_def] using this
  have hLi0 := hq _ (Or.inl h0) (hmem.mono fun _ h => h.1) 0 (left_mem_Icc.2 zero_le_one) h0
  have hLi1 := hq _ (Or.inr h1) (hmem.mono fun _ h => h.2) 1 (right_mem_Icc.2 zero_le_one) h1
  rw [dilog_zero] at hLi0
  rw [dilog_one] at hLi1
  have key : Tendsto (fun β => 2 * (β * log β ^ 2) + β * (β * log β ^ 2)
      - 2 * (1 + β) ^ 2 * (log β * log (1 + β)) + 4 * (β * log β) + 3 * β * (β * log β)
      - 5 * β ^ 2 + (2 * (1 + β) ^ 2 * (dilog (β / (1 + β)) - dilog (1 / (1 + β)))
        + π ^ 2 / 3)) (𝓝[>] 0) (𝓝 0) := by
    have hsq := (hid.const_add 1).pow 2 |>.const_mul 2
    have := (((((hlog2.const_mul 2).add (hid.mul hlog2)).sub (hsq.mul hKl)).add
      (hlog.const_mul 4)).add ((hid.const_mul 3).mul hlog)).sub ((hid.pow 2).const_mul 5)
      |>.add ((hsq.mul (hLi0.sub hLi1)).add_const (π ^ 2 / 3))
    convert this using 2
    ring
  refine key.congr fun β => ?_
  rw [regulatedCut]
  ring

end PhysicsMath.Mathematics
