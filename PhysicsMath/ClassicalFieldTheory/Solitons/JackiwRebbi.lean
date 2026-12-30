module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.Mathematics.Tanhc

/-!
# A fermion bound to a kink: the zero mode of Jackiw and Rebbi

A Dirac fermion on a line whose mass depends on the place, with the Hamiltonian
`H = -i σ₂ ∂_x + m(x) σ₁` for a continuous real `m` (`ħ = c = 1`); for a fermion coupled to a
scalar field, `m` is proportional to the field, so it changes sign across a kink. The zero modes
are `ψ₁ = c₁ e^{-∫m}`, `ψ₂ = c₂ e^{∫m}`. If `m` has a positive limit at `+∞` and a negative one
at `-∞`, the square integrable ones form a complex line, whatever `m` is in between; the same holds
for the opposite signs; if the limits have the same sign, there are none. Since `σ₃ H σ₃ = -H`,
the other levels come in pairs `±E`.

## Physical assumptions
The Hamiltonian is an input that describes the system; the field of the kink is prescribed (the
reaction of the fermion on it is neglected).

## Main definitions
- `diracHamiltonian m ψ`: `-i σ₂ ψ' + m σ₁ ψ`
- `IsZeroMode m ψ`, `massPrimitive m x = ∫₀ˣ m`

## Main results
- `isZeroMode_iff`: all solutions of `H ψ = 0`
- `zeroMode_memLp_iff_of_neg_pos`, `zeroMode_memLp_iff_of_pos_neg`: the line of normalizable
  solutions
- `zeroMode_eq_zero_of_same_sign`: none if the mass does not change sign
- `diracHamiltonian_sigmaThree`: the spectrum is symmetric
- `zeroMode_tanh_iff`: the example `m = m₀ tanh x`

## Not covered
The quantization of the fermion and the fermion number `±1/2` of the kink.

## References
- R. Jackiw, C. Rebbi, *Solitons with fermion number ½*, Phys. Rev. D **13**, 3398 (1976)
-/

@[expose] public section

open Real Set Filter MeasureTheory Matrix PhysicsMath.Mathematics Complex
open scoped Topology ENNReal

namespace PhysicsMath.ClassicalFieldTheory.Solitons

variable {m : ℝ → ℝ} {ψ : ℝ → Fin 2 → ℂ} {a b m₀ : ℝ}

/-- The Hamiltonian `H ψ = -i σ₂ ψ' + m σ₁ ψ`. It has its meaning for differentiable `ψ`. -/
noncomputable def diracHamiltonian (m : ℝ → ℝ) (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  -I • (pauliSigma 1 *ᵥ deriv ψ x) + (m x : ℂ) • (pauliSigma 0 *ᵥ ψ x)

/-- A **zero mode**: a differentiable solution of `H ψ = 0`. -/
structure IsZeroMode (m : ℝ → ℝ) (ψ : ℝ → Fin 2 → ℂ) : Prop where
  differentiable : Differentiable ℝ ψ
  eq : ∀ x, diracHamiltonian m ψ x = 0

/-- The primitive `M(x) = ∫₀ˣ m` of the mass. -/
noncomputable def massPrimitive (m : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, m y

theorem hasDerivAt_massPrimitive (hm : Continuous m) (x : ℝ) :
    HasDerivAt (massPrimitive m) (m x) x :=
  (hm.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- The two components of the Hamiltonian: `-ψ₂' + m ψ₂` and `ψ₁' + m ψ₁`. -/
theorem diracHamiltonian_eq (hψ : Differentiable ℝ ψ) (x : ℝ) :
    diracHamiltonian m ψ x
      = ![-deriv (fun y => ψ y 1) x + m x * ψ x 1, deriv (fun y => ψ y 0) x + m x * ψ x 0] := by
  have h : ∀ i, deriv ψ x i = deriv (fun y => ψ y i) x := fun i => by
    rw [deriv_pi fun j => (differentiable_pi.1 hψ j) x]
  funext i
  fin_cases i <;> simp [diracHamiltonian, pauliSigma, dotProduct, Fin.sum_univ_two, h,
    ← mul_assoc, I_mul_I]

/-- The solution of the zero mode equation with the constants `c₁`, `c₂`. -/
noncomputable def jackiwRebbiMode (m : ℝ → ℝ) (c₁ c₂ : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![c₁ * (rexp (-massPrimitive m x) : ℂ), c₂ * (rexp (massPrimitive m x) : ℂ)]

private theorem hasDerivAt_exp_massPrimitive (hm : Continuous m) (s x : ℝ) :
    HasDerivAt (fun y => (rexp (s * massPrimitive m y) : ℂ))
      (s * m x * (rexp (s * massPrimitive m x) : ℂ)) x := by
  refine (((hasDerivAt_massPrimitive hm x).const_mul s).exp.ofReal_comp).congr_deriv ?_
  push_cast
  ring

/-- **All zero modes**: `ψ₁ = c₁ e^{-∫m}`, `ψ₂ = c₂ e^{∫m}`. -/
theorem isZeroMode_iff (hm : Continuous m) :
    IsZeroMode m ψ ↔ ∃ c₁ c₂ : ℂ, ψ = jackiwRebbiMode m c₁ c₂ := by
  have hneg : ∀ x, HasDerivAt (fun y => (rexp (-massPrimitive m y) : ℂ))
      (-(m x) * (rexp (-massPrimitive m x) : ℂ)) x := fun x => by
    simpa only [neg_one_mul, ofReal_neg, ofReal_one] using
      hasDerivAt_exp_massPrimitive hm (-1) x
  have hpos : ∀ x, HasDerivAt (fun y => (rexp (massPrimitive m y) : ℂ))
      (m x * (rexp (massPrimitive m x) : ℂ)) x := fun x => by
    simpa only [one_mul, ofReal_one] using hasDerivAt_exp_massPrimitive hm 1 x
  constructor
  · rintro ⟨hψ, h⟩
    have hd : ∀ i x, HasDerivAt (fun y => ψ y i) (deriv (fun y => ψ y i) x) x := fun i x =>
      ((differentiable_pi.1 hψ i) x).hasDerivAt
    have e : ∀ x, -deriv (fun y => ψ y 1) x + m x * ψ x 1 = 0 ∧
        deriv (fun y => ψ y 0) x + m x * ψ x 0 = 0 := fun x => by
      have h1 := h x
      rw [diracHamiltonian_eq hψ] at h1
      exact ⟨by simpa using congrFun h1 0, by simpa using congrFun h1 1⟩
    have h0 : ∀ x, HasDerivAt (fun y => ψ y 0 * (rexp (massPrimitive m y) : ℂ)) 0 x := fun x => by
      refine ((hd 0 x).mul (hpos x)).congr_deriv ?_
      linear_combination (rexp (massPrimitive m x) : ℂ) * (e x).2
    have h1 : ∀ x, HasDerivAt (fun y => ψ y 1 * (rexp (-massPrimitive m y) : ℂ)) 0 x :=
      fun x => by
        refine ((hd 1 x).mul (hneg x)).congr_deriv ?_
        linear_combination -(rexp (-massPrimitive m x) : ℂ) * (e x).1
    have hc : ∀ f : ℝ → ℂ, (∀ x, HasDerivAt f 0 x) → ∀ x, f x = f 0 := fun f hf x =>
      is_const_of_deriv_eq_zero (fun y => (hf y).differentiableAt) (fun y => (hf y).deriv) x 0
    have hM : massPrimitive m 0 = 0 := intervalIntegral.integral_same
    have hmul : ∀ t : ℝ, (rexp t : ℂ) * (rexp (-t) : ℂ) = 1 := fun t => by
      rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    refine ⟨ψ 0 0, ψ 0 1, funext fun x => funext fun i => ?_⟩
    have a0 := hc _ h0 x
    have a1 := hc _ h1 x
    simp only [hM, neg_zero, Real.exp_zero, ofReal_one, mul_one] at a0 a1
    fin_cases i
    · simp only [jackiwRebbiMode, Fin.zero_eta, cons_val_zero]
      rw [← a0, mul_assoc, hmul, mul_one]
    · simp only [jackiwRebbiMode, Fin.mk_one, cons_val_one, cons_val_fin_one]
      rw [← a1, mul_assoc, mul_comm (rexp _ : ℂ), hmul, mul_one]
  · rintro ⟨c₁, c₂, rfl⟩
    have hdiff : Differentiable ℝ (jackiwRebbiMode m c₁ c₂) := by
      refine differentiable_pi.2 fun i x => ?_
      fin_cases i
      · exact ((hneg x).const_mul c₁).differentiableAt
      · exact ((hpos x).const_mul c₂).differentiableAt
    refine ⟨hdiff, fun x => ?_⟩
    have d0 : deriv (fun y => jackiwRebbiMode m c₁ c₂ y 0) x
        = c₁ * (-(m x) * (rexp (-massPrimitive m x) : ℂ)) := ((hneg x).const_mul c₁).deriv
    have d1 : deriv (fun y => jackiwRebbiMode m c₁ c₂ y 1) x
        = c₂ * (m x * (rexp (massPrimitive m x) : ℂ)) := ((hpos x).const_mul c₂).deriv
    rw [diracHamiltonian_eq hdiff, d0, d1]
    funext i
    fin_cases i <;> simp [jackiwRebbiMode] <;> ring

/-! ### Which of them are square integrable -/

private theorem massPrimitive_sub (hm : Continuous m) (x y : ℝ) :
    massPrimitive m y - massPrimitive m x = ∫ z in x..y, m z :=
  intervalIntegral.integral_interval_sub_left (hm.intervalIntegrable _ _)
    (hm.intervalIntegrable _ _)

/-- If `m ≥ c` on `[R, ∞)`, then `M` grows at least like `c x` there. -/
private theorem massPrimitive_add_le (hm : Continuous m) {c x y : ℝ} (hxy : x ≤ y)
    (h : ∀ z ∈ Icc x y, c ≤ m z) :
    massPrimitive m x + c * (y - x) ≤ massPrimitive m y := by
  have h1 := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (μ := volume))
    (hm.intervalIntegrable x y) h
  rw [intervalIntegral.integral_const, smul_eq_mul, ← massPrimitive_sub hm] at h1
  linarith

private theorem massPrimitive_sub_le (hm : Continuous m) {c x y : ℝ} (hxy : x ≤ y)
    (h : ∀ z ∈ Icc x y, m z ≤ -c) :
    massPrimitive m y ≤ massPrimitive m x - c * (y - x) := by
  have h1 := intervalIntegral.integral_mono_on hxy (hm.intervalIntegrable x y)
    (intervalIntegrable_const (μ := volume)) h
  rw [intervalIntegral.integral_const, smul_eq_mul, ← massPrimitive_sub hm] at h1
  linarith

private theorem not_integrable_of_le_on {g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hv : volume s = ⊤) {C : ℝ} (hC : 0 < C) (h : ∀ x ∈ s, C ≤ g x) : ¬ Integrable g := by
  intro hg
  have hi : IntegrableOn (fun _ : ℝ => C) s := by
    refine hg.integrableOn.mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem hs fun x hx => ?_)
    rw [Real.norm_of_nonneg hC.le]
    exact h x hx
  rcases (integrableOn_const_iff eNorm_ne_top).1 hi with h1 | h1
  · exact hC.ne' (eNorm_eq_zero.1 h1)
  · exact h1.ne hv

/-- `e^{-2M}` is integrable if the mass is positive far to the right and negative far to the
left. -/
private theorem integrable_exp_massPrimitive (hm : Continuous m) (ha : a < 0) (hb : 0 < b)
    (hbot : Tendsto m atBot (𝓝 a)) (htop : Tendsto m atTop (𝓝 b)) :
    Integrable fun x => rexp (-2 * massPrimitive m x) := by
  set c := min (-a) b / 2 with hc
  have hc0 : 0 < c := half_pos (lt_min (neg_pos.2 ha) hb)
  have hca : a < -c := by
    have := min_le_left (-a) b
    linarith
  have hcb : c < b := by
    have := min_le_right (-a) b
    linarith
  obtain ⟨R₁, h1⟩ := eventually_atTop.1 (htop.eventually (lt_mem_nhds hcb))
  obtain ⟨R₂, h2⟩ := eventually_atBot.1 (hbot.eventually (gt_mem_nhds hca))
  set R := max (max R₁ (-R₂)) 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR2 : -R ≤ R₂ := by
    have : -R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hMc : Continuous (massPrimitive m) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_massPrimitive hm x).continuousAt
  have hfc : Continuous fun x => rexp (-2 * massPrimitive m x) :=
    Real.continuous_exp.comp (continuous_const.mul hMc)
  have right : IntegrableOn (fun x => rexp (-2 * massPrimitive m x)) (Ioi R) := by
    refine ((integrableOn_exp_mul_Ioi (a := -(2 * c)) (by linarith) R).const_mul
      (rexp (-2 * massPrimitive m R + 2 * c * R))).mono' hfc.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    have := massPrimitive_add_le hm (le_of_lt (mem_Ioi.1 hx)) (c := c)
      fun z hz => (h1 z (hR1.trans hz.1)).le
    nlinarith
  have left : IntegrableOn (fun x => rexp (-2 * massPrimitive m x)) (Iic (-R)) := by
    refine ((integrableOn_exp_mul_Iic (a := 2 * c) (by linarith) (-R)).const_mul
      (rexp (-2 * massPrimitive m (-R) + 2 * c * R))).mono' hfc.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iic fun x hx => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    have := massPrimitive_sub_le hm (mem_Iic.1 hx) (c := c)
      fun z hz => (h2 z (hz.2.trans hR2)).le
    nlinarith
  have mid : IntegrableOn (fun x => rexp (-2 * massPrimitive m x)) (Ioc (-R) R) :=
    hfc.integrableOn_Ioc
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := -R), ← Ioc_union_Ioi_eq_Ioi (by linarith :
    -R ≤ R)]
  exact left.union (mid.union right)

/-- `e^{2M}` is not integrable if the mass is positive far to the right, or negative far to the
left. -/
private theorem not_integrable_exp_massPrimitive (hm : Continuous m)
    (h : (0 < b ∧ Tendsto m atTop (𝓝 b)) ∨ (b < 0 ∧ Tendsto m atBot (𝓝 b))) :
    ¬ Integrable fun x => rexp (2 * massPrimitive m x) := by
  rcases h with ⟨hb, h⟩ | ⟨hb, h⟩
  · obtain ⟨R, h1⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds hb))
    refine not_integrable_of_le_on measurableSet_Ici (volume_Ici (a := R))
      (Real.exp_pos (2 * massPrimitive m R)) fun x hx => ?_
    have := massPrimitive_add_le hm (mem_Ici.1 hx) (c := 0) fun z hz => (h1 z hz.1).le
    rw [Real.exp_le_exp]
    linarith
  · obtain ⟨R, h1⟩ := eventually_atBot.1 (h.eventually (gt_mem_nhds hb))
    refine not_integrable_of_le_on measurableSet_Iic (volume_Iic (a := R))
      (Real.exp_pos (2 * massPrimitive m R)) fun x hx => ?_
    have := massPrimitive_sub_le hm (mem_Iic.1 hx) (c := 0)
      fun z hz => by rw [neg_zero]; exact (h1 z hz.2).le
    rw [Real.exp_le_exp]
    linarith

/-- `c e^{sM}` is square integrable if and only if `c = 0` or `e^{2sM}` is integrable. -/
private theorem memLp_const_mul_exp_iff (hm : Continuous m) (c : ℂ) (s : ℝ) :
    MemLp (fun x => c * (rexp (s * massPrimitive m x) : ℂ)) 2 volume
      ↔ c = 0 ∨ Integrable fun x => rexp (2 * s * massPrimitive m x) := by
  have hcont : Continuous fun x => c * (rexp (s * massPrimitive m x) : ℂ) :=
    continuous_iff_continuousAt.2 fun x =>
      ((hasDerivAt_exp_massPrimitive hm s x).const_mul c).continuousAt
  have h : ∀ x, ‖c * (rexp (s * massPrimitive m x) : ℂ)‖ ^ 2
      = ‖c‖ ^ 2 * rexp (2 * s * massPrimitive m x) := fun x => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_natCast_mul]
    push_cast
    rw [mul_assoc]
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  simp only [h]
  constructor
  · intro hi
    refine or_iff_not_imp_left.2 fun hc => ?_
    refine (hi.const_mul (‖c‖ ^ 2)⁻¹).congr (Eventually.of_forall fun x => ?_)
    have : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
    simp only [inv_mul_cancel_left₀ this]
  · rintro (rfl | hi)
    · simp
    · exact hi.const_mul _

private theorem memLp_jackiwRebbiMode_iff (hm : Continuous m) (c₁ c₂ : ℂ) :
    MemLp (jackiwRebbiMode m c₁ c₂) 2 volume
      ↔ (c₁ = 0 ∨ Integrable fun x => rexp (-2 * massPrimitive m x)) ∧
        (c₂ = 0 ∨ Integrable fun x => rexp (2 * massPrimitive m x)) := by
  have h1 := memLp_const_mul_exp_iff hm c₁ (-1)
  have h2 := memLp_const_mul_exp_iff hm c₂ 1
  simp only [neg_one_mul, one_mul, mul_neg, mul_one] at h1 h2
  rw [memLp_pi_iff, Fin.forall_fin_two, ← h1, ← h2]
  rfl

/-- **One normalizable zero mode** if the mass goes from a negative to a positive value: the square
integrable solutions of `H ψ = 0` are the multiples of `(e^{-∫m}, 0)`. -/
theorem zeroMode_memLp_iff_of_neg_pos (hm : Continuous m) (ha : a < 0) (hb : 0 < b)
    (hbot : Tendsto m atBot (𝓝 a)) (htop : Tendsto m atTop (𝓝 b)) :
    IsZeroMode m ψ ∧ MemLp ψ 2 volume ↔ ∃ c : ℂ, ψ = c • jackiwRebbiMode m 1 0 := by
  have hsmul : ∀ c : ℂ, c • jackiwRebbiMode m 1 0 = jackiwRebbiMode m c 0 := fun c => by
    funext x i
    fin_cases i <;> simp [jackiwRebbiMode]
  have hgood := integrable_exp_massPrimitive hm ha hb hbot htop
  have hbad := not_integrable_exp_massPrimitive hm (Or.inl ⟨hb, htop⟩)
  rw [isZeroMode_iff hm]
  constructor
  · rintro ⟨⟨c₁, c₂, rfl⟩, h⟩
    refine ⟨c₁, ?_⟩
    rw [hsmul, (((memLp_jackiwRebbiMode_iff hm c₁ c₂).1 h).2).resolve_right hbad]
  · rintro ⟨c, rfl⟩
    rw [hsmul]
    exact ⟨⟨c, 0, rfl⟩, (memLp_jackiwRebbiMode_iff hm c 0).2 ⟨Or.inr hgood, Or.inl rfl⟩⟩

/-- **One normalizable zero mode** also for the opposite signs: the multiples of `(0, e^{∫m})`. -/
theorem zeroMode_memLp_iff_of_pos_neg (hm : Continuous m) (ha : 0 < a) (hb : b < 0)
    (hbot : Tendsto m atBot (𝓝 a)) (htop : Tendsto m atTop (𝓝 b)) :
    IsZeroMode m ψ ∧ MemLp ψ 2 volume ↔ ∃ c : ℂ, ψ = c • jackiwRebbiMode m 0 1 := by
  have hsmul : ∀ c : ℂ, c • jackiwRebbiMode m 0 1 = jackiwRebbiMode m 0 c := fun c => by
    funext x i
    fin_cases i <;> simp [jackiwRebbiMode]
  have hgood : Integrable fun x => rexp (2 * massPrimitive m x) := by
    have h := integrable_exp_massPrimitive (m := fun x => -m x) hm.neg (neg_neg_of_pos ha)
      (neg_pos.2 hb) hbot.neg htop.neg
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [massPrimitive, intervalIntegral.integral_neg, neg_mul_neg]
  have hbad : ¬ Integrable fun x => rexp (-2 * massPrimitive m x) := by
    have h := not_integrable_exp_massPrimitive (m := fun x => -m x) (b := -b) hm.neg
      (Or.inl ⟨neg_pos.2 hb, htop.neg⟩)
    simpa only [massPrimitive, intervalIntegral.integral_neg, mul_neg, ← neg_mul] using h
  rw [isZeroMode_iff hm]
  constructor
  · rintro ⟨⟨c₁, c₂, rfl⟩, h⟩
    refine ⟨c₂, ?_⟩
    rw [hsmul, (((memLp_jackiwRebbiMode_iff hm c₁ c₂).1 h).1).resolve_right hbad]
  · rintro ⟨c, rfl⟩
    rw [hsmul]
    exact ⟨⟨0, c, rfl⟩, (memLp_jackiwRebbiMode_iff hm 0 c).2 ⟨Or.inl rfl, Or.inr hgood⟩⟩

/-- **No normalizable zero mode** if the limits of the mass at both ends have the same sign. -/
theorem zeroMode_eq_zero_of_same_sign (hm : Continuous m) (hab : 0 < a * b)
    (hbot : Tendsto m atBot (𝓝 a)) (htop : Tendsto m atTop (𝓝 b)) (h : IsZeroMode m ψ)
    (hψ : MemLp ψ 2 volume) : ψ = 0 := by
  obtain ⟨c₁, c₂, rfl⟩ := (isZeroMode_iff hm).1 h
  have key : (¬ Integrable fun x => rexp (-2 * massPrimitive m x)) ∧
      ¬ Integrable fun x => rexp (2 * massPrimitive m x) := by
    have neg : ∀ {l : Filter ℝ} {c : ℝ}, 0 < c ∨ c < 0 → Tendsto m l (𝓝 c) →
        Tendsto (fun x => -m x) l (𝓝 (-c)) := fun _ h => h.neg
    have flip : ∀ {d : ℝ}, ((0 < d ∧ Tendsto (fun x => -m x) atTop (𝓝 d)) ∨
        (d < 0 ∧ Tendsto (fun x => -m x) atBot (𝓝 d))) →
        ¬ Integrable fun x => rexp (-2 * massPrimitive m x) := fun hd => by
      have h := not_integrable_exp_massPrimitive (m := fun x => -m x) hm.neg hd
      simpa only [massPrimitive, intervalIntegral.integral_neg, mul_neg, ← neg_mul] using h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨flip (Or.inr ⟨neg_neg_of_pos ha, hbot.neg⟩),
        not_integrable_exp_massPrimitive hm (Or.inl ⟨hb, htop⟩)⟩
    · exact ⟨flip (Or.inl ⟨neg_pos.2 hb, htop.neg⟩),
        not_integrable_exp_massPrimitive hm (Or.inr ⟨ha, hbot⟩)⟩
  obtain ⟨h1, h2⟩ := (memLp_jackiwRebbiMode_iff hm c₁ c₂).1 hψ
  rw [h1.resolve_right key.1, h2.resolve_right key.2]
  funext x i
  fin_cases i <;> simp [jackiwRebbiMode]

/-! ### The symmetry of the spectrum and an example -/

/-- **`σ₃ H σ₃ = -H`**: the Hamiltonian anticommutes with `σ₃`. -/
theorem diracHamiltonian_sigmaThree (m : ℝ → ℝ) (hψ : Differentiable ℝ ψ) (x : ℝ) :
    diracHamiltonian m (fun y => pauliSigma 2 *ᵥ ψ y) x
      = -(pauliSigma 2 *ᵥ diracHamiltonian m ψ x) := by
  have h : (fun y => pauliSigma 2 *ᵥ ψ y) = fun y => ![ψ y 0, -ψ y 1] := by
    funext y i
    fin_cases i <;> simp [pauliSigma, mulVec, dotProduct, Fin.sum_univ_two]
  have hd : Differentiable ℝ fun y => ![ψ y 0, -ψ y 1] := by
    refine differentiable_pi.2 fun i => ?_
    fin_cases i
    · exact differentiable_pi.1 hψ 0
    · exact (differentiable_pi.1 hψ 1).neg
  have d1 : deriv (fun y => -ψ y 1) x = -deriv (fun y => ψ y 1) x := deriv.fun_neg
  rw [h, diracHamiltonian_eq hd, diracHamiltonian_eq hψ]
  funext i
  fin_cases i <;> simp [pauliSigma, d1]
  ring

/-- **The levels come in pairs `±E`**: if `H ψ = E ψ`, then `H (σ₃ψ) = -E σ₃ψ`. -/
theorem diracHamiltonian_sigmaThree_eigen (hψ : Differentiable ℝ ψ) {E : ℂ}
    (h : ∀ x, diracHamiltonian m ψ x = E • ψ x) (x : ℝ) :
    diracHamiltonian m (fun y => pauliSigma 2 *ᵥ ψ y) x = (-E) • (pauliSigma 2 *ᵥ ψ x) := by
  rw [diracHamiltonian_sigmaThree m hψ, h, mulVec_smul, neg_smul]

private theorem massPrimitive_tanh (m₀ x : ℝ) :
    massPrimitive (fun y => m₀ * Real.tanh y) x = m₀ * Real.log (Real.cosh x) := by
  have hd : ∀ y, HasDerivAt (fun y => m₀ * Real.log (Real.cosh y)) (m₀ * Real.tanh y) y :=
    fun y => by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact ((Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne').const_mul m₀
  rw [massPrimitive, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((continuous_const.mul continuous_tanh).intervalIntegrable _ _)]
  simp

/-- **The example** `m = m₀ tanh x`, `m₀ > 0`: the zero mode is `(cosh x)^(-m₀)`. -/
theorem zeroMode_tanh_iff (hm₀ : 0 < m₀) :
    IsZeroMode (fun x => m₀ * Real.tanh x) ψ ∧ MemLp ψ 2 volume
      ↔ ∃ c : ℂ, ψ = fun x => ![c * ((Real.cosh x ^ (-m₀) : ℝ) : ℂ), 0] := by
  have htop : Tendsto (fun x => m₀ * Real.tanh x) atTop (𝓝 m₀) := by
    simpa using tendsto_tanh_atTop.const_mul m₀
  have hbot : Tendsto (fun x => m₀ * Real.tanh x) atBot (𝓝 (-m₀)) := by
    have h := (htop.comp tendsto_neg_atBot_atTop).neg
    refine h.congr fun x => ?_
    simp [Real.tanh_neg]
  have hc : Continuous fun x => m₀ * Real.tanh x := continuous_const.mul continuous_tanh
  rw [zeroMode_memLp_iff_of_neg_pos hc (neg_neg_of_pos hm₀) hm₀ hbot htop]
  have h : ∀ c : ℂ, c • jackiwRebbiMode (fun x => m₀ * Real.tanh x) 1 0
      = fun x => ![c * ((Real.cosh x ^ (-m₀) : ℝ) : ℂ), 0] := fun c => by
    funext x i
    have h1 : rexp (-massPrimitive (fun x => m₀ * Real.tanh x) x) = Real.cosh x ^ (-m₀) := by
      rw [massPrimitive_tanh, rpow_def_of_pos (Real.cosh_pos x)]
      ring_nf
    fin_cases i <;> simp [jackiwRebbiMode, h1]
  simp only [h]

end PhysicsMath.ClassicalFieldTheory.Solitons
