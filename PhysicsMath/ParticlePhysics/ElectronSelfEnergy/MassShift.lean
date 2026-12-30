module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.Loop

/-!
# The shift of the mass of the electron

On a spinor with `p̸ u = W u` the self-energy of `Loop.lean` is the number

`σ(W) = (α/2π) ∫₀¹ dx (2m - x W) log(Δ_Λ(W²)/Δ_M(W²))`.

Its value on the mass shell, `δm = σ(m)`, is the shift of the mass of the electron by its own
field. It is positive and grows only like the logarithm of the heavy mass `Λ`, in proportion to
`m` (Weisskopf 1939): a massless electron stays massless. For a massless photon
`δm = (3α/4π) m (log(Λ²/m²) + 1/2) + o(1)`, so that even for `Λ` equal to Planck's mass `δm` is
less than `m/5`. (The energy of the field of a charged ball of radius `1/Λ` grows like `Λ`.)

## Physical assumptions
Those of `Loop.lean`.

## Main definitions
- `selfEnergyOnShell α m M Λ W = σ(W)`
- `massShift α m M Λ = δm`

## Main results
- `selfEnergyLimit_mulVec`: `Σ(p) u = σ(W) u` if `p̸ u = W u`
- `massShift_eq`, `massShift_pos`
- `tendsto_massShift_sub_log`, `tendsto_massShift_massless`: **Weisskopf's logarithm**
- `massShift_lt_of_planck`

## References
- V. F. Weisskopf, *On the Self-Energy and the Electromagnetic Field of the Electron*,
  Phys. Rev. 56, 72 (1939)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.1
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ElectronSelfEnergy

open Matrix Complex MeasureTheory Set Filter PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped Real Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- **The self-energy on a spinor** with `p̸ u = W u`:
`σ(W) = A(W²) - W B(W²) = (α/2π) ∫ (2m - x W) log(Δ_Λ/Δ_M)`. -/
noncomputable def selfEnergyOnShell (α m M Λ W : ℝ) : ℝ :=
  selfEnergyScalar α m M Λ (W ^ 2) - W * selfEnergyVector α m M Λ (W ^ 2)

/-- **The shift of the mass** of the electron, `δm = σ(m)`. -/
noncomputable def massShift (α m M Λ : ℝ) : ℝ := selfEnergyOnShell α m M Λ m

/-- An eigenvalue of `p̸` squares to `p²`. -/
theorem minkowski_eq_sq_of_slash_mulVec (h : IsClifford γ) {p : FourVector} {W : ℝ} {u : n → ℂ}
    (hu : slash γ p *ᵥ u = (W : ℂ) • u) (hu0 : u ≠ 0) : minkowski p p = W ^ 2 := by
  have h1 : (slash γ p * slash γ p) *ᵥ u = (W : ℂ) • (W : ℂ) • u := by
    rw [← mulVec_mulVec, hu, mulVec_smul, hu]
  rw [h.slash_mul_self, smul_mulVec, one_mulVec, smul_smul] at h1
  have h2 := smul_left_injective ℂ hu0 h1
  rw [sq]
  exact_mod_cast h2

/-- **`Σ(p) u = σ(W) u`** for every spinor with `p̸ u = W u`. -/
theorem selfEnergyLimit_mulVec (h : IsClifford γ) (α m M Λ : ℝ) {p : FourVector} {W : ℝ}
    {u : n → ℂ} (hu : slash γ p *ᵥ u = (W : ℂ) • u) :
    selfEnergyLimit γ α m M Λ p *ᵥ u = (selfEnergyOnShell α m M Λ W : ℂ) • u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  rw [selfEnergyLimit, minkowski_eq_sq_of_slash_mulVec h hu hu0, sub_mulVec, smul_mulVec,
    smul_mulVec, one_mulVec, hu, smul_smul, ← sub_smul, selfEnergyOnShell]
  congr 1
  push_cast
  ring

/-! ### The logarithm -/

/-- On the mass shell `Δ = (1-x)² m² + x M²`. -/
theorem selfEnergyDelta_shell (m M x : ℝ) :
    selfEnergyDelta m M (m ^ 2) x = (1 - x) ^ 2 * m ^ 2 + x * M ^ 2 := by
  unfold selfEnergyDelta
  ring

section

variable {m M Λ : ℝ}

theorem selfEnergyDelta_shell_pos (hm : 0 < m) (M : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < selfEnergyDelta m M (m ^ 2) x := by
  rw [selfEnergyDelta_shell]
  exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos (sub_pos.2 hx.2) 2) (pow_pos hm 2))
    (mul_nonneg hx.1.le (sq_nonneg M))

private theorem selfEnergyDelta_shell_lt (m : ℝ) (hM : 0 ≤ M) (hΛ : M < Λ) {x : ℝ} (hx : 0 < x) :
    selfEnergyDelta m M (m ^ 2) x < selfEnergyDelta m Λ (m ^ 2) x := by
  rw [selfEnergyDelta_shell, selfEnergyDelta_shell]
  have h := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hΛ hM two_ne_zero) hx
  linarith

/-- `σ(W)` as one integral. -/
theorem selfEnergyOnShell_eq_integral (α : ℝ) (hm : 0 < m) (hM : 0 ≤ M) (hΛ : M ≤ Λ) {W : ℝ}
    (hW : W ^ 2 < (m + M) ^ 2 ∨ W ^ 2 = m ^ 2) :
    selfEnergyOnShell α m M Λ W
      = α / (2 * π) * ∫ x in (0 : ℝ)..1, (2 * m - x * W) * selfEnergyLog m M Λ (W ^ 2) x := by
  have h1 := intervalIntegrable_selfEnergyLog hm hM hΛ hW (f := fun _ => 2 * m) continuous_const
  have h2 := intervalIntegrable_selfEnergyLog hm hM hΛ hW (f := fun x => x * W) (by fun_prop)
  have e : (∫ x in (0 : ℝ)..1, (2 * m - x * W) * selfEnergyLog m M Λ (W ^ 2) x)
      = 2 * m * (∫ x in (0 : ℝ)..1, selfEnergyLog m M Λ (W ^ 2) x)
        - W * ∫ x in (0 : ℝ)..1, x * selfEnergyLog m M Λ (W ^ 2) x := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul W]
    congr 2
    funext x
    ring
  rw [e, selfEnergyOnShell, selfEnergyScalar, selfEnergyVector]
  ring

/-- **The shift of the mass**, `δm = (α/2π) m ∫ (2 - x) log(Δ_Λ/Δ_M)`. -/
theorem massShift_eq (α : ℝ) (hm : 0 < m) (hM : 0 ≤ M) (hΛ : M ≤ Λ) :
    massShift α m M Λ
      = α / (2 * π) * m * ∫ x in (0 : ℝ)..1, (2 - x) * selfEnergyLog m M Λ (m ^ 2) x := by
  rw [massShift, selfEnergyOnShell_eq_integral α hm hM hΛ (Or.inr rfl), mul_assoc,
    ← intervalIntegral.integral_const_mul m]
  congr 2
  funext x
  ring

/-- **The shift of the mass is positive.** -/
theorem massShift_pos {α : ℝ} (hα : 0 < α) (hm : 0 < m) (hM : 0 ≤ M) (hΛ : M < Λ) :
    0 < massShift α m M Λ := by
  rw [massShift_eq α hm hM hΛ.le]
  have hi := intervalIntegrable_selfEnergyLog hm hM hΛ.le (p2 := m ^ 2) (Or.inr rfl)
    (f := fun x => 2 - x) (by fun_prop)
  refine mul_pos (mul_pos (div_pos hα (by positivity)) hm)
    (intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun x hx => ?_) zero_lt_one)
  exact mul_pos (by linarith [hx.2]) (sub_pos.2 (Real.log_lt_log
    (selfEnergyDelta_shell_pos hm M hx) (selfEnergyDelta_shell_lt m hM hΛ hx.1)))

/-! ### Weisskopf's logarithm -/

/-- `x ≤ Δ_Λ/Λ² ≤ 1` for `m ≤ Λ`. -/
private theorem selfEnergyDelta_div_sq_mem (hm : 0 < m) (hΛ : m ≤ Λ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    selfEnergyDelta m Λ (m ^ 2) x / Λ ^ 2 ∈ Icc x 1 := by
  have hΛ0 : 0 < Λ ^ 2 := pow_pos (hm.trans_le hΛ) 2
  have hsq : m ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hm.le hΛ 2
  have h1x : 0 ≤ 1 - x := (sub_pos.2 hx.2).le
  have h2 : (1 - x) ^ 2 ≤ 1 - x := by
    rw [sq]
    exact mul_le_of_le_one_left h1x (by linarith [hx.1])
  have h3 := mul_le_mul h2 hsq (sq_nonneg m) h1x
  have h4 := mul_nonneg (sq_nonneg (1 - x)) (sq_nonneg m)
  rw [selfEnergyDelta_shell, mem_Icc, le_div_iff₀ hΛ0, div_le_one hΛ0]
  constructor <;> linarith

private theorem abs_log_selfEnergyDelta_sub_le (hm : 0 < m) (hΛ : m ≤ Λ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |Real.log (selfEnergyDelta m Λ (m ^ 2) x) - Real.log (Λ ^ 2)| ≤ |Real.log x| := by
  have h := selfEnergyDelta_div_sq_mem hm hΛ hx
  have hΛ0 : Λ ^ 2 ≠ 0 := (pow_pos (hm.trans_le hΛ) 2).ne'
  rw [← Real.log_div (selfEnergyDelta_shell_pos hm Λ hx).ne' hΛ0,
    abs_of_nonpos (Real.log_nonpos (hx.1.le.trans h.1) h.2),
    abs_of_nonpos (Real.log_nonpos hx.1.le hx.2.le)]
  exact neg_le_neg (Real.log_le_log hx.1 h.1)

private theorem tendsto_log_selfEnergyDelta_sub (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun Λ => Real.log (selfEnergyDelta m Λ (m ^ 2) x) - Real.log (Λ ^ 2)) atTop
      (𝓝 (Real.log x)) := by
  have h : Tendsto (fun Λ : ℝ => (1 - x) ^ 2 * m ^ 2 * (Λ ^ 2)⁻¹ + x) atTop (𝓝 x) := by
    have := ((tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop.const_mul
      ((1 - x) ^ 2 * m ^ 2)).add_const x
    simpa using this
  refine (h.log hx.1.ne').congr' ?_
  filter_upwards [eventually_ge_atTop m] with Λ hΛ
  have hΛ0 : Λ ^ 2 ≠ 0 := (pow_pos (hm.trans_le hΛ) 2).ne'
  rw [← Real.log_div (selfEnergyDelta_shell_pos hm Λ hx).ne' hΛ0, selfEnergyDelta_shell]
  rw [add_div, div_eq_mul_inv, mul_div_cancel_right₀ _ hΛ0]

theorem ae_Ioo_of_uIoc : ∀ᵐ x : ℝ, x ∈ uIoc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx h
  rw [uIoc_of_le zero_le_one] at h
  exact ⟨h.1, lt_of_le_of_ne h.2 hx⟩

/-- `log Δ_M` on the mass shell, times a continuous function, is integrable. -/
theorem intervalIntegrable_log_selfEnergyDelta (hm : 0 < m) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf : Continuous f) :
    IntervalIntegrable (fun x => f x * Real.log (selfEnergyDelta m M (m ^ 2) x)) volume 0 1 := by
  -- compare with the regulator of the same mass as the electron's mass shell
  have h1 := intervalIntegrable_selfEnergyLog hm hM (le_add_of_nonneg_right hm.le)
    (p2 := m ^ 2) (Or.inr rfl) hf
  have h2 : IntervalIntegrable (fun x => f x * Real.log (selfEnergyDelta m (M + m) (m ^ 2) x))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (hf.continuousOn.mul
      ((continuous_selfEnergyDelta _ _ _).continuousOn.log fun x hx => ?_))
    rw [uIcc_of_le zero_le_one] at hx
    rw [selfEnergyDelta_shell]
    have hMm : 0 < (M + m) ^ 2 := pow_pos (by linarith) 2
    rcases hx.1.eq_or_lt with rfl | h0
    · simpa using hm.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_pos h0 hMm)).ne'
  refine (h2.sub h1).congr fun x _ => ?_
  simp only [selfEnergyLog]
  ring

theorem intervalIntegrable_mul_log {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => f x * Real.log x) volume 0 1 :=
  intervalIntegral.intervalIntegrable_log'.continuousOn_mul hf.continuousOn

/-- `∫ f (log Δ_Λ - log Λ² - log Δ_M) → ∫ f (log x - log Δ_M)`. -/
theorem tendsto_integral_selfEnergyLog_sub (hm : 0 < m) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf : Continuous f) :
    Tendsto (fun Λ => ∫ x in (0 : ℝ)..1,
        f x * (selfEnergyLog m M Λ (m ^ 2) x - Real.log (Λ ^ 2))) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x * (Real.log x - Real.log (selfEnergyDelta m M (m ^ 2) x)))) := by
  have hb : IntervalIntegrable (fun x => |f x| * |Real.log x|
      + |f x * Real.log (selfEnergyDelta m M (m ^ 2) x)|) volume 0 1 := by
    refine IntervalIntegrable.add ?_ (intervalIntegrable_log_selfEnergyDelta hm hM hf).abs
    refine (intervalIntegrable_mul_log hf).abs.congr fun x _ => ?_
    exact abs_mul _ _
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun Λ => ?_) ?_ hb ?_
  · have h : ∀ M', Measurable fun x => Real.log (selfEnergyDelta m M' (m ^ 2) x) := fun M' =>
      (continuous_selfEnergyDelta _ _ _).measurable.log
    exact (hf.measurable.mul (((h Λ).sub (h M)).sub measurable_const)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop m] with Λ hΛ
    filter_upwards [ae_Ioo_of_uIoc] with x hx h
    rw [Real.norm_eq_abs, selfEnergyLog, sub_right_comm, mul_sub]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_log_selfEnergyDelta_sub_le hm hΛ (hx h)) (abs_nonneg _)
  · filter_upwards [ae_Ioo_of_uIoc] with x hx h
    have := ((tendsto_log_selfEnergyDelta_sub hm (hx h)).sub_const
      (Real.log (selfEnergyDelta m M (m ^ 2) x))).const_mul (f x)
    refine this.congr fun Λ => ?_
    simp only [selfEnergyLog]
    ring

/-- **The shift of the mass grows like `(3α/4π) m log Λ²`**, with an explicit finite rest. -/
theorem tendsto_massShift_sub_log (α : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    Tendsto (fun Λ => massShift α m M Λ - 3 * α / (4 * π) * m * Real.log (Λ ^ 2)) atTop
      (𝓝 (α / (2 * π) * m * ∫ x in (0 : ℝ)..1,
        (2 - x) * (Real.log x - Real.log (selfEnergyDelta m M (m ^ 2) x)))) := by
  have h := (tendsto_integral_selfEnergyLog_sub hm hM (f := fun x => 2 - x)
    (by fun_prop)).const_mul (α / (2 * π) * m)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop M] with Λ hΛ
  have hi := intervalIntegrable_selfEnergyLog hm hM hΛ (p2 := m ^ 2) (Or.inr rfl)
    (f := fun x => 2 - x) (by fun_prop)
  have hc : IntervalIntegrable (fun x : ℝ => (2 - x) * Real.log (Λ ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => (2 - x) * Real.log (Λ ^ 2)).intervalIntegrable _ _
  have h32 : ∫ x in (0 : ℝ)..1, (2 - x) = 3 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    norm_num
  rw [massShift_eq α hm hM hΛ]
  simp only [mul_sub (2 - _ : ℝ)]
  rw [intervalIntegral.integral_sub hi hc, intervalIntegral.integral_mul_const, h32]
  ring

private theorem integral_id_mul_log : ∫ x in (0 : ℝ)..1, x * Real.log x = -(1 / 4) := by
  have hc : Continuous fun x : ℝ => x * (x * Real.log x) / 2 - x ^ 2 / 4 :=
    ((continuous_id.mul Real.continuous_mul_log).div_const 2).sub ((continuous_pow 2).div_const 4)
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun x : ℝ => x * (x * Real.log x) / 2 - x ^ 2 / 4) (x * Real.log x) x := by
    intro x hx
    have h1 := ((hasDerivAt_id x).mul (Real.hasDerivAt_mul_log hx.1.ne')).div_const 2
    refine (h1.sub ((hasDerivAt_pow 2 x).div_const 4)).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hd
    (Real.continuous_mul_log.intervalIntegrable 0 1)]
  norm_num

private theorem integral_two_sub_mul_log : ∫ x in (0 : ℝ)..1, (2 - x) * Real.log x = -(7 / 4) := by
  have h1 : IntervalIntegrable (fun x => 2 * Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.const_mul 2
  have h2 := intervalIntegrable_mul_log (f := fun x => x) continuous_id
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul, integral_log,
    integral_id_mul_log]
  norm_num

private theorem integral_two_sub_mul_log_one_sub :
    ∫ x in (0 : ℝ)..1, (2 - x) * Real.log (1 - x) = -(5 / 4) := by
  have h := intervalIntegral.integral_comp_sub_left (fun u => (1 + u) * Real.log u)
    (a := (0 : ℝ)) (b := 1) 1
  rw [sub_self, sub_zero] at h
  have e : (fun x : ℝ => (2 - x) * Real.log (1 - x))
      = fun x => (1 + (1 - x)) * Real.log (1 - x) := by
    funext x
    ring
  rw [e, h]
  have h2 := intervalIntegrable_mul_log (f := fun x => x) continuous_id
  simp only [add_mul, one_mul]
  rw [intervalIntegral.integral_add intervalIntegral.intervalIntegrable_log' h2, integral_log,
    integral_id_mul_log]
  norm_num

private theorem log_selfEnergyDelta_massless (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.log (selfEnergyDelta m 0 (m ^ 2) x) = 2 * Real.log (1 - x) + 2 * Real.log m := by
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  rw [selfEnergyDelta_shell, zero_pow two_ne_zero, mul_zero, add_zero,
    Real.log_mul (pow_ne_zero _ h1) (pow_ne_zero _ hm.ne'), Real.log_pow, Real.log_pow,
    Nat.cast_ofNat]

/-- **Weisskopf's result** for a massless photon:
`δm = (3α/4π) m (log(Λ²/m²) + 1/2) + o(1)`. -/
theorem tendsto_massShift_massless (α : ℝ) (hm : 0 < m) :
    Tendsto (fun Λ => massShift α m 0 Λ
      - 3 * α / (4 * π) * m * (Real.log (Λ ^ 2 / m ^ 2) + 1 / 2)) atTop (𝓝 0) := by
  have hI : ∫ x in (0 : ℝ)..1,
      (2 - x) * (Real.log x - Real.log (selfEnergyDelta m 0 (m ^ 2) x))
      = 3 / 4 - 3 * Real.log m := by
    have e : ∫ x in (0 : ℝ)..1,
        (2 - x) * (Real.log x - Real.log (selfEnergyDelta m 0 (m ^ 2) x))
        = ∫ x in (0 : ℝ)..1, ((2 - x) * Real.log x - 2 * ((2 - x) * Real.log (1 - x))
          - (2 - x) * (2 * Real.log m)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_Ioo_of_uIoc] with x hx h
      rw [log_selfEnergyDelta_massless hm (hx h)]
      ring
    have h1 := intervalIntegrable_mul_log (f := fun x => 2 - x) (by fun_prop)
    have h2 : IntervalIntegrable (fun x => 2 * ((2 - x) * Real.log (1 - x))) volume 0 1 := by
      have : IntervalIntegrable (fun x : ℝ => Real.log (1 - x)) volume 0 1 := by
        have h : IntervalIntegrable Real.log volume 1 0 :=
          intervalIntegral.intervalIntegrable_log'
        simpa using h.comp_sub_left 1
      exact (this.continuousOn_mul (by fun_prop : Continuous fun x : ℝ => 2 - x).continuousOn
        ).const_mul 2
    have h3 : IntervalIntegrable (fun x : ℝ => (2 - x) * (2 * Real.log m)) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ => (2 - x) * (2 * Real.log m)).intervalIntegrable _ _
    have h32 : ∫ x in (0 : ℝ)..1, (2 - x) = 3 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
      norm_num
    rw [e, intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      integral_two_sub_mul_log, integral_two_sub_mul_log_one_sub, h32]
    ring
  have h := (tendsto_massShift_sub_log α hm (M := 0) le_rfl).sub_const
    (α / (2 * π) * m * (3 / 4 - 3 * Real.log m))
  rw [hI, sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Λ hΛ
  rw [Real.log_div (pow_ne_zero _ hΛ.ne') (pow_ne_zero _ hm.ne'), Real.log_pow m,
    Nat.cast_ofNat]
  ring

/-- For a massless photon `δm ≤ (α/2π) m ((3/2) log(Λ²/m²) + 5/2)`, for `m ≤ Λ`. -/
theorem massShift_massless_le {α : ℝ} (hα : 0 ≤ α) (hm : 0 < m) (hΛ : m ≤ Λ) :
    massShift α m 0 Λ
      ≤ α / (2 * π) * m * (3 / 2 * Real.log (Λ ^ 2 / m ^ 2) + 5 / 2) := by
  have hΛ0 : 0 < Λ := hm.trans_le hΛ
  set R : ℝ := Real.log (Λ ^ 2 / m ^ 2) with hR
  rw [massShift_eq α hm le_rfl hΛ0.le]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg hα (by positivity)) hm.le)
  have hi := intervalIntegrable_selfEnergyLog hm le_rfl hΛ0.le (p2 := m ^ 2) (Or.inr rfl)
    (f := fun x => 2 - x) (by fun_prop)
  have hlog : IntervalIntegrable (fun x : ℝ => Real.log (1 - x)) volume 0 1 := by
    have h : IntervalIntegrable Real.log volume 1 0 := intervalIntegral.intervalIntegrable_log'
    simpa using h.comp_sub_left 1
  have h1 : IntervalIntegrable (fun x : ℝ => (2 - x) * R) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => (2 - x) * R).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => 2 * ((2 - x) * Real.log (1 - x))) volume 0 1 :=
    (hlog.continuousOn_mul (by fun_prop : Continuous fun x : ℝ => 2 - x).continuousOn).const_mul 2
  have h32 : ∫ x in (0 : ℝ)..1, (2 - x) = 3 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    norm_num
  have value : ∫ x in (0 : ℝ)..1, ((2 - x) * R - 2 * ((2 - x) * Real.log (1 - x)))
      = 3 / 2 * R + 5 / 2 := by
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, h32, integral_two_sub_mul_log_one_sub]
    ring
  rw [← value]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi (h1.sub h2) fun x hx => ?_
  have h2x : 0 ≤ 2 - x := by linarith [hx.2]
  have hΔ : selfEnergyDelta m Λ (m ^ 2) x ≤ Λ ^ 2 := by
    have := (selfEnergyDelta_div_sq_mem hm hΛ hx).2
    rwa [div_le_one (pow_pos hΛ0 2)] at this
  have hl := Real.log_le_log (selfEnergyDelta_shell_pos hm Λ hx) hΔ
  have h0 := log_selfEnergyDelta_massless hm hx
  have hR' : R = Real.log (Λ ^ 2) - 2 * Real.log m := by
    rw [hR, Real.log_div (pow_ne_zero _ hΛ0.ne') (pow_ne_zero _ hm.ne'), Real.log_pow m,
      Nat.cast_ofNat]
  have h := mul_le_mul_of_nonneg_left (show selfEnergyLog m 0 Λ (m ^ 2) x
      ≤ R - 2 * Real.log (1 - x) by rw [selfEnergyLog, h0, hR']; linarith) h2x
  linarith

/-- **Even for a heavy mass `Λ = 2.4·10²² m`** (Planck's mass) and `α = 1/137.036` the shift of
the mass is less than `m/5`. -/
theorem massShift_lt_of_planck (hm : 0 < m) :
    massShift (1 / 137.036) m 0 (2.4e22 * m) < m / 5 := by
  have hΛ : m ≤ 2.4e22 * m := le_mul_of_one_le_left hm.le (by norm_num)
  refine (massShift_massless_le (by norm_num) hm hΛ).trans_lt ?_
  have e : (2.4e22 * m) ^ 2 / m ^ 2 = (2.4e22 : ℝ) ^ 2 := by
    field_simp
  have hlog : Real.log (2.4e22 : ℝ) ≤ 75 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2.4e22)
      (by norm_num : (2.4e22 : ℝ) ≤ 2 ^ 75)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have h2 := Real.log_two_lt_d9
  have h0 : 0 ≤ Real.log (2.4e22 : ℝ) := Real.log_nonneg (by norm_num)
  have hA : 3 / 2 * Real.log ((2.4e22 : ℝ) ^ 2) + 5 / 2 ≤ 160 := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  have hA0 : 0 ≤ 3 / 2 * Real.log ((2.4e22 : ℝ) ^ 2) + 5 / 2 := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  have hc : (1 / 137.036 : ℝ) / (2 * π) ≤ 1 / 822 := by
    rw [div_le_iff₀ (by positivity)]
    have := Real.pi_gt_three
    linarith
  rw [e]
  have h := mul_le_mul (mul_le_mul_of_nonneg_right hc hm.le) hA hA0
    (mul_nonneg (by norm_num) hm.le)
  refine h.trans_lt ?_
  linarith

end

end PhysicsMath.ParticlePhysics.ElectronSelfEnergy
