module

public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.MassShift

/-!
# The propagator of the electron

The chain of self-energies `S = S₀ + S₀ Σ S`, with `S₀ = (p̸ - m₀)⁻¹` and the self-energy `Σ` of
`Loop.lean`, is the sum of all diagrams in which the electron emits and absorbs one photon at a
time. It has one solution, `S = (p̸ - m₀ - Σ(p))⁻¹`. If `m₀ = m - δm`, with `m` the mass in the
loop, the propagator has a pole at `p̸ = m` with the residue `Z₂ = 1/(1 - Σ'(m))`: `m` is the mass
of the electron. The renormalized self-energy `Σ(W) - δm - Σ'(m)(W - m)` is finite for
`Λ → ∞`, while `δm` and `Σ'(m)` diverge like `log Λ` (`MassShift.lean`). For a photon mass
`M → 0` the mass shift stays finite but `Z₂` diverges: `Σ'(m)/log(m²/M²) → α/2π`.

## Physical assumptions
Those of `Loop.lean`. The equation of the chain (Dyson's sum) is an input that describes the
interaction.

## Main definitions
- `dressedDenominator α m M Λ W = W - m₀ - σ(W)`
- `residueZ2 α m M Λ = 1/(1 - σ'(m))`
- `renormalizedSelfEnergy α m M Λ W`, `renormalizedSelfEnergyLimit α m M W`

## Main results
- `chain_iff`: **the chain has exactly one solution**
- `chain_mulVec`: on spinors it is `1/(W - m₀ - σ(W))`
- `tendsto_residue`: **a pole at `W = m` with the residue `Z₂`**
- `tendsto_renormalizedSelfEnergy`: **the renormalized self-energy is finite**
- `tendsto_massShift_photon`, `tendsto_selfEnergySlope_div_log`: `M → 0`

## References
- F. J. Dyson, *The Radiation Theories of Tomonaga, Schwinger, and Feynman*,
  Phys. Rev. 75, 486 (1949)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.1
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ElectronSelfEnergy

open Matrix Complex MeasureTheory Set Filter PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped Real Topology

/-! ### The chain of self-energies -/

section chain

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- **The chain `S = S₀ + S₀ Σ S` has exactly one solution**, `S = (p̸ - m₀ - Σ(p))⁻¹`, where
`S₀ = (p̸ - m₀)⁻¹` exists and `p̸ - m₀ - Σ(p)` is invertible. -/
theorem chain_iff (α m M Λ m₀ : ℝ) (p : FourVector) (S : Matrix n n ℂ)
    (h₀ : IsUnit (slash γ p - (m₀ : ℂ) • 1).det)
    (h : IsUnit (slash γ p - (m₀ : ℂ) • 1 - selfEnergyLimit γ α m M Λ p).det) :
    S = (slash γ p - (m₀ : ℂ) • 1)⁻¹
          + (slash γ p - (m₀ : ℂ) • 1)⁻¹ * selfEnergyLimit γ α m M Λ p * S
      ↔ S = (slash γ p - (m₀ : ℂ) • 1 - selfEnergyLimit γ α m M Λ p)⁻¹ := by
  set A := slash γ p - (m₀ : ℂ) • 1 with hA
  set B := selfEnergyLimit γ α m M Λ p with hB
  have key : S = A⁻¹ + A⁻¹ * B * S ↔ (A - B) * S = 1 := by
    have e : A⁻¹ + A⁻¹ * B * S = A⁻¹ * (1 + B * S) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    rw [e, Matrix.sub_mul, sub_eq_iff_eq_add]
    constructor
    · intro hS
      have := congrArg (A * ·) hS
      simpa only [mul_nonsing_inv_cancel_left A _ h₀] using this
    · intro hS
      rw [← hS, nonsing_inv_mul_cancel_left A _ h₀]
  rw [key]
  constructor
  · intro hS
    have := congrArg ((A - B)⁻¹ * ·) hS
    simpa only [nonsing_inv_mul_cancel_left (A - B) _ h, Matrix.mul_one] using this
  · intro hS
    rw [hS, mul_nonsing_inv _ h]

/-- **On a spinor with `p̸ u = W u` the propagator is `1/(W - m₀ - σ(W))`.** -/
theorem chain_mulVec (hc : IsClifford γ) (α m M Λ m₀ : ℝ) {p : FourVector} {W : ℝ} {u : n → ℂ}
    (hu : slash γ p *ᵥ u = (W : ℂ) • u)
    (h : IsUnit (slash γ p - (m₀ : ℂ) • 1 - selfEnergyLimit γ α m M Λ p).det) :
    (slash γ p - (m₀ : ℂ) • 1 - selfEnergyLimit γ α m M Λ p)⁻¹ *ᵥ u
      = (((W - m₀ - selfEnergyOnShell α m M Λ W : ℝ) : ℂ))⁻¹ • u := by
  set A := slash γ p - (m₀ : ℂ) • 1 - selfEnergyLimit γ α m M Λ p with hA
  set c : ℂ := ((W - m₀ - selfEnergyOnShell α m M Λ W : ℝ) : ℂ) with hc'
  have h1 : A *ᵥ u = c • u := by
    rw [hA, sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hu,
      selfEnergyLimit_mulVec hc α m M Λ hu, ← sub_smul, ← sub_smul, hc']
    push_cast
    rfl
  have h2 : u = c • (A⁻¹ *ᵥ u) := by
    have := congrArg (A⁻¹ *ᵥ ·) h1
    simpa only [mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec, mulVec_smul] using this
  rcases eq_or_ne c 0 with h0 | h0
  · rw [h0, zero_smul] at h2
    rw [h2, mulVec_zero, smul_zero]
  · exact (eq_inv_smul_iff₀ h0).2 h2.symm

end chain

/-! ### The pole -/

/-- `W - m₀ - σ(W)` with the bare mass `m₀ = m - δm`. -/
noncomputable def dressedDenominator (α m M Λ W : ℝ) : ℝ :=
  W - (m - massShift α m M Λ) - selfEnergyOnShell α m M Λ W

/-- **The residue** `Z₂ = 1/(1 - σ'(m))` of the propagator. -/
noncomputable def residueZ2 (α m M Λ : ℝ) : ℝ := (1 - selfEnergySlope α m M Λ m)⁻¹

theorem dressedDenominator_mass (α m M Λ : ℝ) : dressedDenominator α m M Λ m = 0 := by
  rw [dressedDenominator, massShift]
  ring

variable {m M Λ : ℝ}

private theorem sq_lt_threshold (hm : 0 < m) (hM : 0 < M) : m ^ 2 < (m + M) ^ 2 :=
  pow_lt_pow_left₀ (by linarith) hm.le two_ne_zero

/-- **The propagator has a pole at `W = m` with the residue `Z₂`**, if `σ'(m) ≠ 1`: `m` is the
mass of the electron. -/
theorem tendsto_residue (α : ℝ) (hm : 0 < m) (hM : 0 < M) (hΛ : M ≤ Λ)
    (hZ : selfEnergySlope α m M Λ m ≠ 1) :
    Tendsto (fun W => (W - m) * (dressedDenominator α m M Λ W)⁻¹) (𝓝[≠] m)
      (𝓝 (residueZ2 α m M Λ)) := by
  have hd : HasDerivAt (dressedDenominator α m M Λ) (1 - selfEnergySlope α m M Λ m) m :=
    ((hasDerivAt_id m).sub_const (m - massShift α m M Λ)).sub
      (hasDerivAt_selfEnergyOnShell α hm hM.le hΛ (sq_lt_threshold hm hM))
  have h := (hasDerivAt_iff_tendsto_slope.1 hd).inv₀ (sub_ne_zero.2 hZ.symm)
  refine h.congr fun W => ?_
  rw [slope_def_field, dressedDenominator_mass, sub_zero, inv_div, div_eq_mul_inv]

/-! ### The renormalized self-energy -/

/-- `σ(W) - δm - σ'(m) (W - m)`. -/
noncomputable def renormalizedSelfEnergy (α m M Λ W : ℝ) : ℝ :=
  selfEnergyOnShell α m M Λ W - massShift α m M Λ - selfEnergySlope α m M Λ m * (W - m)

/-- The limit of the renormalized self-energy for `Λ → ∞`:
`-(α/2π) ∫ [(2m - x W) log(Δ_M(W²)/Δ_M(m²)) + (W - m) 2m² (2-x) x (1-x)/Δ_M(m²)]`. -/
noncomputable def renormalizedSelfEnergyLimit (α m M W : ℝ) : ℝ :=
  α / (2 * π) * ∫ x in (0 : ℝ)..1,
    (-((2 * m - x * W) * (Real.log (selfEnergyDelta m M (W ^ 2) x)
        - Real.log (selfEnergyDelta m M (m ^ 2) x)))
      - (W - m) * (2 * m ^ 2 * ((2 - x) * x * (1 - x))) * (selfEnergyDelta m M (m ^ 2) x)⁻¹)

/-- `Δ` has a positive minimum below the threshold, for a massive photon. -/
private theorem exists_le_selfEnergyDelta (hm : 0 < m) (hM : 0 < M) {p2 : ℝ}
    (hp : p2 < (m + M) ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (0 : ℝ) 1, c ≤ selfEnergyDelta m M p2 x := by
  obtain ⟨c, hc, h⟩ := exists_mul_sq_le_selfEnergyDelta hm hM.le (Or.inl hp)
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < selfEnergyDelta m M p2 x := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl | h1
    · simpa [selfEnergyDelta] using pow_pos hM 2
    exact (mul_pos hc (pow_pos (sub_pos.2 h1) 2)).trans_le (h x hx)
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuous_selfEnergyDelta m M p2).continuousOn
  exact ⟨_, hpos y hy, fun x hx => hmin hx⟩

/-- **The renormalized self-energy is finite** for `Λ → ∞`, below the threshold. -/
theorem tendsto_renormalizedSelfEnergy (α : ℝ) (hm : 0 < m) (hM : 0 < M) {W : ℝ}
    (hW : W ^ 2 < (m + M) ^ 2) :
    Tendsto (fun Λ => renormalizedSelfEnergy α m M Λ W) atTop
      (𝓝 (renormalizedSelfEnergyLimit α m M W)) := by
  have hmT := sq_lt_threshold hm hM
  obtain ⟨c₁, hc₁, h₁⟩ := exists_le_selfEnergyDelta hm hM hW
  obtain ⟨c₂, hc₂, h₂⟩ := exists_le_selfEnergyDelta hm hM hmT
  set c : ℝ := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  set E : ℝ := |W ^ 2 - m ^ 2| with hE
  set f : ℝ → ℝ := fun x => 2 * m ^ 2 * ((2 - x) * x * (1 - x)) with hf
  have hfc : Continuous f := by
    rw [hf]
    fun_prop
  -- `Δ` with the mass `Λ` is bounded below, and its change with `W` is bounded
  have hΔ : ∀ Λ, M ≤ Λ → ∀ x ∈ Icc (0 : ℝ) 1,
      c ≤ selfEnergyDelta m Λ (W ^ 2) x ∧ c ≤ selfEnergyDelta m Λ (m ^ 2) x
        ∧ |selfEnergyDelta m Λ (W ^ 2) x - selfEnergyDelta m Λ (m ^ 2) x| ≤ E := by
    intro Λ hΛ x hx
    have hmono : ∀ p2, selfEnergyDelta m M p2 x ≤ selfEnergyDelta m Λ p2 x := fun p2 => by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le hΛ 2) hx.1
      unfold selfEnergyDelta
      linarith
    refine ⟨(min_le_left _ _).trans ((h₁ x hx).trans (hmono _)),
      (min_le_right _ _).trans ((h₂ x hx).trans (hmono _)), ?_⟩
    have e : selfEnergyDelta m Λ (W ^ 2) x - selfEnergyDelta m Λ (m ^ 2) x
        = -(x * (1 - x) * (W ^ 2 - m ^ 2)) := by
      unfold selfEnergyDelta
      ring
    have h0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
    have h1 : x * (1 - x) ≤ 1 :=
      (mul_le_of_le_one_left (sub_nonneg.2 hx.2) hx.2).trans (by linarith [hx.1])
    rw [e, abs_neg, abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  have hlog : ∀ a b : ℝ, c ≤ a → c ≤ b → |a - b| ≤ E → |Real.log a - Real.log b| ≤ E / c := by
    have half : ∀ a b : ℝ, c ≤ a → c ≤ b → |a - b| ≤ E → Real.log a - Real.log b ≤ E / c := by
      intro a b ha hb hab
      have ha0 := hc0.trans_le ha
      have hb0 := hc0.trans_le hb
      have h := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
      rw [Real.log_div ha0.ne' hb0.ne', div_sub_one hb0.ne'] at h
      refine h.trans ?_
      exact div_le_div₀ (abs_nonneg _) ((le_abs_self _).trans hab) hc0 hb
    intro a b ha hb hab
    refine abs_le.2 ⟨?_, half a b ha hb hab⟩
    have := half b a hb ha (by rwa [abs_sub_comm])
    linarith
  -- the terms with `Λ` vanish
  set G : ℝ → ℝ → ℝ := fun Λ x => (2 * m - x * W)
      * (Real.log (selfEnergyDelta m Λ (W ^ 2) x) - Real.log (selfEnergyDelta m Λ (m ^ 2) x))
    + (W - m) * f x * (selfEnergyDelta m Λ (m ^ 2) x)⁻¹ with hG
  have hGm : ∀ Λ, Measurable (G Λ) := by
    intro Λ
    have h : ∀ p2, Measurable fun x => selfEnergyDelta m Λ p2 x := fun p2 =>
      (continuous_selfEnergyDelta _ _ _).measurable
    exact ((by fun_prop : Measurable fun x : ℝ => 2 * m - x * W).mul
      ((h _).log.sub (h _).log)).add
        (((measurable_const.mul hfc.measurable)).mul (h _).inv)
  set bound : ℝ → ℝ := fun x => |2 * m - x * W| * (E / c) + |(W - m) * f x| * c⁻¹ with hbound
  have hbc : Continuous bound := by
    rw [hbound]
    fun_prop
  have hGb : ∀ Λ, M ≤ Λ → ∀ x ∈ Icc (0 : ℝ) 1, ‖G Λ x‖ ≤ bound x := by
    intro Λ hΛ x hx
    obtain ⟨a, b, d⟩ := hΔ Λ hΛ x hx
    rw [Real.norm_eq_abs, hG, hbound]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hlog _ _ a b d) (abs_nonneg _)
    · rw [abs_mul ((W - m) * f x), abs_inv, abs_of_pos (hc0.trans_le b)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hc0 b) (abs_nonneg _)
  have hae : ∀ᵐ x : ℝ, x ∈ uIoc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx h
    rw [uIoc_of_le zero_le_one] at h
    exact ⟨h.1, lt_of_le_of_ne h.2 hx⟩
  have hzero : Tendsto (fun Λ => ∫ x in (0 : ℝ)..1, G Λ x) atTop
      (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun Λ => (hGm Λ).aestronglyMeasurable) ?_
      (hbc.intervalIntegrable _ _) ?_
    · filter_upwards [eventually_ge_atTop M] with Λ hΛ
      filter_upwards [hae] with x hx h
      exact hGb Λ hΛ x (Ioo_subset_Icc_self (hx h))
    · filter_upwards [hae] with x hx h
      have hx0 := hx h
      have hlim : Tendsto (fun Λ => selfEnergyDelta m Λ (m ^ 2) x) atTop atTop := by
        simp only [selfEnergyDelta_shell]
        exact tendsto_atTop_add_const_left _ _
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hx0.1)
      have hinv := hlim.inv_tendsto_atTop
      -- the difference of the logarithms tends to zero
      set e : ℝ := -(x * (1 - x) * (W ^ 2 - m ^ 2)) with he
      have hd : Tendsto (fun Λ => Real.log (selfEnergyDelta m Λ (W ^ 2) x)
          - Real.log (selfEnergyDelta m Λ (m ^ 2) x)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun Λ => 1 + e * (selfEnergyDelta m Λ (m ^ 2) x)⁻¹) atTop (𝓝 1) := by
          simpa using (hinv.const_mul e).const_add 1
        have h2 := h1.log one_ne_zero
        rw [Real.log_one] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop M] with Λ hΛ
        obtain ⟨a, b, _⟩ := hΔ Λ hΛ x (Ioo_subset_Icc_self hx0)
        have ha := (hc0.trans_le a).ne'
        have hb := (hc0.trans_le b).ne'
        rw [← Real.log_div ha hb]
        congr 1
        have es : selfEnergyDelta m Λ (W ^ 2) x = selfEnergyDelta m Λ (m ^ 2) x + e := by
          rw [he]
          unfold selfEnergyDelta
          ring
        rw [es, add_div, div_self hb, div_eq_mul_inv]
      have := (hd.const_mul (2 * m - x * W)).add (hinv.const_mul ((W - m) * f x))
      rw [mul_zero, mul_zero, add_zero] at this
      exact this
  rw [intervalIntegral.integral_zero] at hzero
  -- the rest does not depend on `Λ`
  set R : ℝ → ℝ := fun x => -((2 * m - x * W) * (Real.log (selfEnergyDelta m M (W ^ 2) x)
        - Real.log (selfEnergyDelta m M (m ^ 2) x)))
      - (W - m) * f x * (selfEnergyDelta m M (m ^ 2) x)⁻¹ with hR
  have h := (hzero.const_add (∫ x in (0 : ℝ)..1, R x)).const_mul (α / (2 * π))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop M] with Λ hΛ
  have hlogc : ∀ p2, p2 < (m + M) ^ 2 → ContinuousOn
      (fun x => Real.log (selfEnergyDelta m M p2 x)) (uIcc 0 1) := by
    intro p2 hp
    obtain ⟨d, hd, hd'⟩ := exists_le_selfEnergyDelta hm hM hp
    rw [uIcc_of_le zero_le_one]
    exact (continuous_selfEnergyDelta _ _ _).continuousOn.log fun x hx =>
      (hd.trans_le (hd' x hx)).ne'
  have hinvc : ContinuousOn (fun x => (selfEnergyDelta m M (m ^ 2) x)⁻¹) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuous_selfEnergyDelta _ _ _).continuousOn.inv₀ fun x hx =>
      (hc₂.trans_le (h₂ x hx)).ne'
  have hRi : IntervalIntegrable R volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (((by fun_prop : Continuous fun x : ℝ => 2 * m - x * W).continuousOn.mul
      ((hlogc _ hW).sub (hlogc _ hmT))).neg).sub
        (((continuous_const.mul hfc).continuousOn).mul hinvc)
  have hGi : IntervalIntegrable (G Λ) volume 0 1 := by
    refine (hbc.intervalIntegrable _ _).mono_fun' (hGm Λ).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    exact hGb Λ hΛ x (Ioc_subset_Icc_self hx)
  have hLW := intervalIntegrable_selfEnergyLog hm hM.le hΛ (p2 := W ^ 2) (Or.inl hW)
    (f := fun x => 2 * m - x * W) (by fun_prop)
  have hLm := intervalIntegrable_selfEnergyLog hm hM.le hΛ (p2 := m ^ 2) (Or.inr rfl)
    (f := fun x => 2 * m - x * m) (by fun_prop)
  set H : ℝ → ℝ := fun x => -x * selfEnergyLog m M Λ (m ^ 2) x + f x
    * ((selfEnergyDelta m M (m ^ 2) x)⁻¹ - (selfEnergyDelta m Λ (m ^ 2) x)⁻¹) with hH
  have hHi : IntervalIntegrable H volume 0 1 := by
    refine (intervalIntegrable_selfEnergyLog hm hM.le hΛ (p2 := m ^ 2) (Or.inr rfl)
      (f := fun x => -x) (by fun_prop)).add (ContinuousOn.intervalIntegrable ?_)
    refine hfc.continuousOn.mul (hinvc.sub ?_)
    rw [uIcc_of_le zero_le_one]
    exact (continuous_selfEnergyDelta _ _ _).continuousOn.inv₀ fun x hx =>
      (hc0.trans_le (hΔ Λ hΛ x hx).2.1).ne'
  have hslope : selfEnergySlope α m M Λ m = α / (2 * π) * ∫ x in (0 : ℝ)..1, H x :=
    selfEnergySlope_mass α m M Λ
  have key : (∫ x in (0 : ℝ)..1, R x) + ∫ x in (0 : ℝ)..1, G Λ x
      = (∫ x in (0 : ℝ)..1, (2 * m - x * W) * selfEnergyLog m M Λ (W ^ 2) x)
        - (∫ x in (0 : ℝ)..1, (2 * m - x * m) * selfEnergyLog m M Λ (m ^ 2) x)
        - (W - m) * ∫ x in (0 : ℝ)..1, H x := by
    rw [← intervalIntegral.integral_add hRi hGi, ← intervalIntegral.integral_const_mul (W - m),
      ← intervalIntegral.integral_sub hLW hLm,
      ← intervalIntegral.integral_sub (hLW.sub hLm) (hHi.const_mul _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hR, hG, hH, selfEnergyLog]
    ring
  rw [key, renormalizedSelfEnergy, massShift, selfEnergyOnShell_eq_integral α hm hM.le hΛ
    (Or.inl hW), selfEnergyOnShell_eq_integral α hm hM.le hΛ (Or.inr rfl), hslope]
  ring

/-! ### A photon without mass -/

/-- For `M ≤ m` the logarithm of `Δ_M` on the mass shell has an integrable bound. -/
private theorem abs_log_selfEnergyDelta_le (hm : 0 < m) (hM : 0 ≤ M) (hMm : M ≤ m) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |Real.log (selfEnergyDelta m M (m ^ 2) x)|
      ≤ |Real.log ((1 - x) ^ 2 * m ^ 2)| + |Real.log (2 * m ^ 2)| := by
  have h1x : 0 < 1 - x := sub_pos.2 hx.2
  have hlow : 0 < (1 - x) ^ 2 * m ^ 2 := mul_pos (pow_pos h1x 2) (pow_pos hm 2)
  have h1 : (1 - x) ^ 2 * m ^ 2 ≤ selfEnergyDelta m M (m ^ 2) x := by
    rw [selfEnergyDelta_shell]
    exact le_add_of_nonneg_right (mul_nonneg hx.1.le (sq_nonneg M))
  have h2 : selfEnergyDelta m M (m ^ 2) x ≤ 2 * m ^ 2 := by
    rw [selfEnergyDelta_shell, two_mul]
    refine add_le_add (mul_le_of_le_one_left (sq_nonneg m) ?_) ?_
    · exact pow_le_one₀ h1x.le (by linarith [hx.1])
    · exact (mul_le_of_le_one_left (sq_nonneg M) hx.2.le).trans (pow_le_pow_left₀ hM hMm 2)
  have a := Real.log_le_log hlow h1
  have b := Real.log_le_log (hlow.trans_le h1) h2
  have c1 := neg_abs_le (Real.log ((1 - x) ^ 2 * m ^ 2))
  have c2 := le_abs_self (Real.log (2 * m ^ 2))
  have c3 := abs_nonneg (Real.log ((1 - x) ^ 2 * m ^ 2))
  have c4 := abs_nonneg (Real.log (2 * m ^ 2))
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem intervalIntegrable_log_bound (hm : 0 < m) :
    IntervalIntegrable (fun x => |Real.log ((1 - x) ^ 2 * m ^ 2)| + |Real.log (2 * m ^ 2)|)
      volume 0 1 := by
  refine IntervalIntegrable.add ?_ intervalIntegrable_const
  have h := intervalIntegrable_log_selfEnergyDelta hm (le_refl (0 : ℝ)) (f := fun _ => 1)
    continuous_const
  refine h.abs.congr fun x _ => ?_
  simp only [one_mul, selfEnergyDelta_shell, zero_pow two_ne_zero, mul_zero, add_zero]

private theorem ae_Ioo_uIoc : ∀ᵐ x : ℝ, x ∈ uIoc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx h
  rw [uIoc_of_le zero_le_one] at h
  exact ⟨h.1, lt_of_le_of_ne h.2 hx⟩

/-- `∫ f log Δ_M → ∫ f log Δ_0` for `M → 0+`. -/
private theorem tendsto_integral_log_delta_photon (hm : 0 < m) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun M => ∫ x in (0 : ℝ)..1, f x * Real.log (selfEnergyDelta m M (m ^ 2) x))
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, f x * Real.log (selfEnergyDelta m 0 (m ^ 2) x))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => |f x| * (|Real.log ((1 - x) ^ 2 * m ^ 2)| + |Real.log (2 * m ^ 2)|))
    (Eventually.of_forall fun M => ?_) ?_
    ((intervalIntegrable_log_bound hm).continuousOn_mul hf.abs.continuousOn) ?_
  · exact (hf.measurable.mul
      (continuous_selfEnergyDelta _ _ _).measurable.log).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT hm] with M hM
    filter_upwards [ae_Ioo_uIoc] with x hx h
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_log_selfEnergyDelta_le hm hM.1.le hM.2.le (hx h))
      (abs_nonneg _)
  · filter_upwards [ae_Ioo_uIoc] with x hx h
    have hx0 := hx h
    have hc : Continuous fun M => selfEnergyDelta m M (m ^ 2) x := by
      unfold selfEnergyDelta
      fun_prop
    have hne : selfEnergyDelta m 0 (m ^ 2) x ≠ 0 := by
      rw [selfEnergyDelta_shell, zero_pow two_ne_zero, mul_zero, add_zero]
      exact mul_ne_zero (pow_ne_zero _ (sub_pos.2 hx0.2).ne') (pow_ne_zero _ hm.ne')
    exact (((hc.tendsto 0).log hne).mono_left nhdsWithin_le_nhds).const_mul _

/-- **The shift of the mass has a limit** for a vanishing mass of the photon. -/
theorem tendsto_massShift_photon (α : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    Tendsto (fun M => massShift α m M Λ) (𝓝[>] 0) (𝓝 (massShift α m 0 Λ)) := by
  have hf : Continuous fun x : ℝ => 2 - x := by fun_prop
  have split : ∀ M, 0 ≤ M → M ≤ Λ → massShift α m M Λ = α / (2 * π) * m
      * ((∫ x in (0 : ℝ)..1, (2 - x) * Real.log (selfEnergyDelta m Λ (m ^ 2) x))
        - ∫ x in (0 : ℝ)..1, (2 - x) * Real.log (selfEnergyDelta m M (m ^ 2) x)) := by
    intro M hM hMΛ
    rw [massShift_eq α hm hM hMΛ, ← intervalIntegral.integral_sub
      (intervalIntegrable_log_selfEnergyDelta hm hΛ.le hf)
      (intervalIntegrable_log_selfEnergyDelta hm hM hf)]
    simp only [selfEnergyLog, mul_sub]
  have h := ((tendsto_integral_log_delta_photon hm hf).const_sub
    (∫ x in (0 : ℝ)..1, (2 - x) * Real.log (selfEnergyDelta m Λ (m ^ 2) x))).const_mul
      (α / (2 * π) * m)
  rw [← split 0 le_rfl hΛ.le] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hΛ] with M hM
  exact (split M hM.1.le hM.2.le).symm

/-- `∫₀¹ 2m² (1-x)/((1-x)² m² + M²) dx = log((m² + M²)/M²)`. -/
private theorem integral_infrared (hm : 0 < m) (hM : 0 < M) :
    ∫ x in (0 : ℝ)..1, 2 * m ^ 2 * (1 - x) / ((1 - x) ^ 2 * m ^ 2 + M ^ 2)
      = Real.log ((m ^ 2 + M ^ 2) / M ^ 2) := by
  have hpos : ∀ x : ℝ, 0 < (1 - x) ^ 2 * m ^ 2 + M ^ 2 := fun x =>
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_pos hM 2)
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun x => -Real.log ((1 - x) ^ 2 * m ^ 2 + M ^ 2))
      (2 * m ^ 2 * (1 - x) / ((1 - x) ^ 2 * m ^ 2 + M ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x => (1 - x) ^ 2 * m ^ 2 + M ^ 2) (-(2 * (1 - x) * m ^ 2)) x := by
      refine ((((hasDerivAt_id x).const_sub 1).pow 2).mul_const (m ^ 2)
        |>.add_const (M ^ 2)).congr_deriv ?_
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    refine (h1.log (hpos x).ne').neg.congr_deriv ?_
    ring
  have hc : Continuous fun x : ℝ => 2 * m ^ 2 * (1 - x) / ((1 - x) ^ 2 * m ^ 2 + M ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun x => (hpos x).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
    Real.log_div (add_pos (pow_pos hm 2) (pow_pos hM 2)).ne' (pow_ne_zero _ hM.ne')]
  simp only [sub_self, sub_zero, zero_pow two_ne_zero, zero_mul, zero_add, one_pow, one_mul]
  ring

/-- The integrand of `σ'(m)` with the pole differs from `2m² (1-x)/((1-x)² m² + M²)` by at most
`4`. -/
private theorem abs_pole_sub_le (hm : 0 < m) (hM : 0 < M) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |2 * m ^ 2 * ((2 - x) * x * (1 - x)) * (selfEnergyDelta m M (m ^ 2) x)⁻¹
      - 2 * m ^ 2 * (1 - x) / ((1 - x) ^ 2 * m ^ 2 + M ^ 2)| ≤ 4 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 1 - u := ⟨1 - x, by ring⟩
  have hu0 : 0 < u := by linarith [hx.2]
  have hu1 : u < 1 := by linarith [hx.1]
  rw [selfEnergyDelta_shell, sub_sub_cancel]
  set D : ℝ := u ^ 2 * m ^ 2 + (1 - u) * M ^ 2 with hD
  set D' : ℝ := u ^ 2 * m ^ 2 + M ^ 2 with hD'
  have h1u : 0 ≤ 1 - u := (sub_pos.2 hu1).le
  have hum : 0 < u ^ 2 * m ^ 2 := mul_pos (pow_pos hu0 2) (pow_pos hm 2)
  have hD0 : 0 < D := add_pos_of_pos_of_nonneg hum (mul_nonneg h1u (sq_nonneg M))
  have hD'0 : 0 < D' := add_pos_of_pos_of_nonneg hum (sq_nonneg M)
  have e : 2 * m ^ 2 * ((2 - (1 - u)) * (1 - u) * u) * D⁻¹ - 2 * m ^ 2 * u / D'
      = 2 * (m ^ 2 * u ^ 2 * M ^ 2 * (1 - u)) / (D * D')
        - 2 * (m ^ 4 * u ^ 5) / (D * D') := by
    field_simp
    rw [hD, hD']
    ring
  have hDD : 0 < D * D' := mul_pos hD0 hD'0
  have hDl : u ^ 2 * m ^ 2 ≤ D := le_add_of_nonneg_right (mul_nonneg h1u (sq_nonneg M))
  have hDl' : u ^ 2 * m ^ 2 ≤ D' := le_add_of_nonneg_right (sq_nonneg M)
  have hMl : M ^ 2 ≤ D' := le_add_of_nonneg_left hum.le
  have a : m ^ 2 * u ^ 2 * M ^ 2 * (1 - u) / (D * D') ≤ 1 := by
    rw [div_le_one hDD]
    have h := mul_le_mul hDl hMl (sq_nonneg M) hD0.le
    have h2 := mul_le_of_le_one_right (mul_nonneg hum.le (sq_nonneg M))
      (show 1 - u ≤ 1 by linarith)
    linear_combination h2 + h
  have b : m ^ 4 * u ^ 5 / (D * D') ≤ 1 := by
    rw [div_le_one hDD]
    have h := mul_le_mul hDl hDl' hum.le hD0.le
    have h2 := mul_le_of_le_one_right (mul_nonneg (pow_nonneg hm.le 4) (pow_nonneg hu0.le 4))
      hu1.le
    linear_combination h2 + h
  have a0 : 0 ≤ m ^ 2 * u ^ 2 * M ^ 2 * (1 - u) / (D * D') :=
    div_nonneg (mul_nonneg (by positivity) h1u) hDD.le
  have b0 : 0 ≤ m ^ 4 * u ^ 5 / (D * D') :=
    div_nonneg (mul_nonneg (pow_nonneg hm.le 4) (pow_nonneg hu0.le 5)) hDD.le
  rw [e, mul_div_assoc 2, mul_div_assoc 2]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **For a vanishing mass of the photon `Z₂` diverges**: `σ'(m)/log(m²/M²) → α/2π`. -/
theorem tendsto_selfEnergySlope_div_log (α : ℝ) (hm : 0 < m) (hΛ : 0 < Λ) :
    Tendsto (fun M => selfEnergySlope α m M Λ m / Real.log (m ^ 2 / M ^ 2)) (𝓝[>] 0)
      (𝓝 (α / (2 * π))) := by
  set L : ℝ → ℝ := fun M => Real.log (m ^ 2 / M ^ 2) with hL
  have hLtop : Tendsto L (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun M : ℝ => m ^ 2 * (M⁻¹) ^ 2) (𝓝[>] 0) atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
        (pow_pos hm 2)
    refine (Real.tendsto_log_atTop.comp h1).congr fun M => ?_
    simp only [hL, Function.comp_apply, inv_pow, div_eq_mul_inv]
  set f : ℝ → ℝ := fun x => 2 * m ^ 2 * ((2 - x) * x * (1 - x)) with hf
  have hfc : Continuous f := by
    rw [hf]
    fun_prop
  -- the parts that stay bounded
  set C : ℝ := (∫ x in (0 : ℝ)..1, |Real.log (selfEnergyDelta m Λ (m ^ 2) x)|)
    + (∫ x in (0 : ℝ)..1, |Real.log ((1 - x) ^ 2 * m ^ 2)| + |Real.log (2 * m ^ 2)|)
    + (∫ x in (0 : ℝ)..1, |f x * (selfEnergyDelta m Λ (m ^ 2) x)⁻¹|) + 4 + 1 with hC
  have hΔΛ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < selfEnergyDelta m Λ (m ^ 2) x := by
    intro x hx
    rw [selfEnergyDelta_shell]
    rcases hx.1.eq_or_lt with rfl | h0
    · simpa using pow_pos hm 2
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_pos h0 (pow_pos hΛ 2))
  have hinvΛ : IntervalIntegrable (fun x => f x * (selfEnergyDelta m Λ (m ^ 2) x)⁻¹)
      volume 0 1 := by
    refine (hfc.continuousOn.mul ((continuous_selfEnergyDelta _ _ _).continuousOn.inv₀
      fun x hx => ?_)).intervalIntegrable
    rw [uIcc_of_le zero_le_one] at hx
    exact (hΔΛ x hx).ne'
  have hlogΛ : IntervalIntegrable (fun x => |Real.log (selfEnergyDelta m Λ (m ^ 2) x)|)
      volume 0 1 := by
    have := intervalIntegrable_log_selfEnergyDelta hm hΛ.le (f := fun _ => 1) continuous_const
    simp only [one_mul] at this
    exact this.abs
  have bounded : ∀ M ∈ Ioo (0 : ℝ) (min m Λ),
      |selfEnergySlope α m M Λ m - α / (2 * π) * L M| ≤ |α / (2 * π)| * C := by
    intro M hM
    have hM0 : 0 < M := hM.1
    have hMm : M ≤ m := hM.2.le.trans (min_le_left _ _)
    have hMΛ : M ≤ Λ := hM.2.le.trans (min_le_right _ _)
    set g : ℝ → ℝ := fun x => 2 * m ^ 2 * (1 - x) / ((1 - x) ^ 2 * m ^ 2 + M ^ 2) with hg
    have hgc : Continuous g := Continuous.div (by fun_prop) (by fun_prop) fun x =>
      (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_pos hM0 2)).ne'
    set H : ℝ → ℝ := fun x => -x * selfEnergyLog m M Λ (m ^ 2) x + f x
      * ((selfEnergyDelta m M (m ^ 2) x)⁻¹ - (selfEnergyDelta m Λ (m ^ 2) x)⁻¹) with hH
    have hinvM : IntervalIntegrable (fun x => f x * (selfEnergyDelta m M (m ^ 2) x)⁻¹)
        volume 0 1 := by
      refine (hfc.continuousOn.mul ((continuous_selfEnergyDelta _ _ _).continuousOn.inv₀
        fun x hx => ?_)).intervalIntegrable
      rw [uIcc_of_le zero_le_one] at hx
      rw [selfEnergyDelta_shell]
      rcases hx.1.eq_or_lt with rfl | h0
      · simpa using hm.ne'
      exact (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_pos h0 (pow_pos hM0 2))).ne'
    have hHi : IntervalIntegrable H volume 0 1 := by
      have h := (intervalIntegrable_selfEnergyLog hm hM0.le hMΛ (p2 := m ^ 2) (Or.inr rfl)
        (f := fun x => -x) (by fun_prop)).add (hinvM.sub hinvΛ)
      refine h.congr fun x _ => ?_
      simp only [hH, mul_sub]
    have hslope : selfEnergySlope α m M Λ m = α / (2 * π) * ∫ x in (0 : ℝ)..1, H x :=
      selfEnergySlope_mass α m M Λ
    have hIg : ∫ x in (0 : ℝ)..1, g x = Real.log ((m ^ 2 + M ^ 2) / M ^ 2) :=
      integral_infrared hm hM0
    have hrest : |(∫ x in (0 : ℝ)..1, H x) - ∫ x in (0 : ℝ)..1, g x| ≤ C - 1 := by
      rw [← intervalIntegral.integral_sub hHi (hgc.intervalIntegrable _ _)]
      have hbi : IntervalIntegrable (fun x => |Real.log (selfEnergyDelta m Λ (m ^ 2) x)|
          + (|Real.log ((1 - x) ^ 2 * m ^ 2)| + |Real.log (2 * m ^ 2)|)
          + |f x * (selfEnergyDelta m Λ (m ^ 2) x)⁻¹| + 4) volume 0 1 :=
        ((hlogΛ.add (intervalIntegrable_log_bound hm)).add hinvΛ.abs).add
          intervalIntegrable_const
      have hb := intervalIntegral.norm_integral_le_of_norm_le (f := fun x => H x - g x)
        zero_le_one (by
          filter_upwards [ae_Ioo_uIoc] with x hx h
          rw [← uIoc_of_le (zero_le_one' ℝ)] at h
          have hx0 := hx h
          have h1 := abs_log_selfEnergyDelta_le hm hM0.le hMm hx0
          have h2 := abs_pole_sub_le hm hM0 hx0
          have e : H x - g x
              = -x * Real.log (selfEnergyDelta m Λ (m ^ 2) x)
                + x * Real.log (selfEnergyDelta m M (m ^ 2) x)
                - f x * (selfEnergyDelta m Λ (m ^ 2) x)⁻¹
                + (f x * (selfEnergyDelta m M (m ^ 2) x)⁻¹ - g x) := by
            simp only [hH, selfEnergyLog]
            ring
          have hx1 : |x| ≤ 1 := by
            rw [abs_of_pos hx0.1]
            exact hx0.2.le
          rw [Real.norm_eq_abs, e]
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)) h2)
          · rw [abs_mul, abs_neg]
            exact mul_le_of_le_one_left (abs_nonneg _) hx1
          · rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) hx1).trans h1) hbi
      rw [Real.norm_eq_abs] at hb
      refine hb.trans_eq ?_
      rw [intervalIntegral.integral_add ((hlogΛ.add (intervalIntegrable_log_bound hm)).add
          hinvΛ.abs) intervalIntegrable_const,
        intervalIntegral.integral_add (hlogΛ.add (intervalIntegrable_log_bound hm)) hinvΛ.abs,
        intervalIntegral.integral_add hlogΛ (intervalIntegrable_log_bound hm),
        intervalIntegral.integral_const, hC]
      simp only [sub_zero, one_smul]
      ring
    have hlogs : |Real.log ((m ^ 2 + M ^ 2) / M ^ 2) - L M| ≤ 1 := by
      have hm2 : 0 < m ^ 2 := pow_pos hm 2
      have hM2 : 0 < M ^ 2 := pow_pos hM0 2
      have hs : 0 < m ^ 2 + M ^ 2 := add_pos hm2 hM2
      have e : Real.log ((m ^ 2 + M ^ 2) / M ^ 2) - L M
          = Real.log ((m ^ 2 + M ^ 2) / m ^ 2) := by
        simp only [hL]
        rw [Real.log_div hs.ne' hM2.ne', Real.log_div hm2.ne' hM2.ne',
          Real.log_div hs.ne' hm2.ne']
        ring
      have h1 : 1 ≤ (m ^ 2 + M ^ 2) / m ^ 2 := by
        rw [one_le_div hm2]
        exact le_add_of_nonneg_right hM2.le
      have h2 : (m ^ 2 + M ^ 2) / m ^ 2 - 1 ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hm2]
        have := pow_le_pow_left₀ hM0.le hMm 2
        linarith
      rw [e, abs_of_nonneg (Real.log_nonneg h1)]
      exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)).trans h2
    rw [hslope, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [hIg] at hrest
    have := abs_sub_le (∫ x in (0 : ℝ)..1, H x) (Real.log ((m ^ 2 + M ^ 2) / M ^ 2)) (L M)
    linarith
  have h0 : Tendsto (fun M => (selfEnergySlope α m M Λ m - α / (2 * π) * L M) / L M)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun M => |α / (2 * π)| * C * (L M)⁻¹) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (lt_min hm hΛ), hLtop.eventually_gt_atTop 0] with M hM hLM
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hLM, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (bounded M hM) hLM.le
    · simpa using hLtop.inv_tendsto_atTop.const_mul (|α / (2 * π)| * C)
  have h := h0.add_const (α / (2 * π))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hLtop.eventually_gt_atTop 0] with M hLM
  rw [sub_div, mul_div_assoc, div_self hLM.ne', mul_one, sub_add_cancel]

end PhysicsMath.ParticlePhysics.ElectronSelfEnergy
