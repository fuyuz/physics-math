module

public import PhysicsMath.Mathematics.RegulatedLimits
public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.Slope

/-!
# The propagator of the electron

The chain of self-energies `S = S₀ + S₀ Σ S`, with `S₀ = (p̸ - m₀)⁻¹` and the self-energy `Σ` of
`Loop.lean`, is the sum of all diagrams in which the electron emits and absorbs one photon at a
time. It has one solution, `S = (p̸ - m₀ - Σ(p))⁻¹`. If `m₀ = m - δm`, with `m` the mass in the
loop, the propagator has a pole at `p̸ = m` with the residue `Z₂ = 1/(1 - Σ'(m))`: `m` is the mass
of the electron. The renormalized self-energy `Σ(W) - δm - Σ'(m)(W - m)` is finite for
`Λ → ∞`, while `δm` and `Σ'(m)` diverge like `log Λ` (`MassShift.lean`, `Slope.lean`). The photon
without mass is treated in `MasslessPhoton.lean`.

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

## References
- F. J. Dyson, *The Radiation Theories of Tomonaga, Schwinger, and Feynman*,
  Phys. Rev. 75, 486 (1949)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.1
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ElectronSelfEnergy

open Matrix Complex MeasureTheory Set Filter PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.Mathematics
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
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < selfEnergyDelta m M p2 x := fun x hx =>
    selfEnergyDelta_pos hm hM (Or.inl hp) hx
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuous_selfEnergyDelta m M p2).continuousOn
  exact ⟨_, hpos y hy, fun x hx => hmin hx⟩

/-- The factor `2m² (2 - x) x (1 - x)` of the term that comes from the slope. -/
private noncomputable def vertexNumerator (m x : ℝ) : ℝ := 2 * m ^ 2 * ((2 - x) * x * (1 - x))

/-- The terms of the renormalized integrand that contain the cut-off `Λ`. -/
private noncomputable def cutoffTerms (m W Λ x : ℝ) : ℝ :=
  (2 * m - x * W)
      * (Real.log (selfEnergyDelta m Λ (W ^ 2) x) - Real.log (selfEnergyDelta m Λ (m ^ 2) x))
    + (W - m) * vertexNumerator m x * (selfEnergyDelta m Λ (m ^ 2) x)⁻¹

/-- The terms with the cut-off are integrable, and their integral vanishes as `Λ → ∞`. -/
private theorem tendsto_integral_cutoffTerms (hm : 0 < m) (hM : 0 < M) {W : ℝ}
    (hW : W ^ 2 < (m + M) ^ 2) :
    (∀ Λ, M ≤ Λ → IntervalIntegrable (cutoffTerms m W Λ) volume 0 1) ∧
      Tendsto (fun Λ => ∫ x in (0 : ℝ)..1, cutoffTerms m W Λ x) atTop (𝓝 0) := by
  have hmT := sq_lt_threshold hm hM
  obtain ⟨c₁, hc₁, h₁⟩ := exists_le_selfEnergyDelta hm hM hW
  obtain ⟨c₂, hc₂, h₂⟩ := exists_le_selfEnergyDelta hm hM hmT
  set c : ℝ := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  set E : ℝ := |W ^ 2 - m ^ 2| with hE
  have hfc : Continuous (vertexNumerator m) := by
    unfold vertexNumerator
    fun_prop
  -- `Δ` with the mass `Λ` is bounded below, and its change with `W` is bounded
  have hΔ : ∀ Λ, M ≤ Λ → ∀ x ∈ Icc (0 : ℝ) 1,
      c ≤ selfEnergyDelta m Λ (W ^ 2) x ∧ c ≤ selfEnergyDelta m Λ (m ^ 2) x
        ∧ |selfEnergyDelta m Λ (W ^ 2) x - selfEnergyDelta m Λ (m ^ 2) x| ≤ E := by
    intro Λ hΛ x hx
    have hmono : ∀ p2, selfEnergyDelta m M p2 x ≤ selfEnergyDelta m Λ p2 x := fun p2 =>
      selfEnergyDelta_mono_mass m p2 hM.le hΛ hx.1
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
  have hlog : ∀ a b : ℝ, c ≤ a → c ≤ b → |a - b| ≤ E → |Real.log a - Real.log b| ≤ E / c :=
    fun a b ha hb hab => (abs_log_sub_log_le_div hc0 ha hb).trans
      (div_le_div_of_nonneg_right hab hc0.le)
  -- the terms with `Λ` vanish
  set f : ℝ → ℝ := vertexNumerator m with hf
  set G : ℝ → ℝ → ℝ := fun Λ x => cutoffTerms m W Λ x with hG
  have hGm : ∀ Λ, Measurable (G Λ) := by
    intro Λ
    change Measurable fun x => cutoffTerms m W Λ x
    unfold cutoffTerms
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
    change ‖cutoffTerms m W Λ x‖ ≤ bound x
    rw [Real.norm_eq_abs, hbound, cutoffTerms, ← hf]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hlog _ _ a b d) (abs_nonneg _)
    · rw [abs_mul ((W - m) * f x), abs_inv, abs_of_pos (hc0.trans_le b)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hc0 b) (abs_nonneg _)
  have hzero : Tendsto (fun Λ => ∫ x in (0 : ℝ)..1, G Λ x) atTop
      (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun Λ => (hGm Λ).aestronglyMeasurable) ?_
      (hbc.intervalIntegrable _ _) ?_
    · filter_upwards [eventually_ge_atTop M] with Λ hΛ
      filter_upwards [ae_Ioo_of_uIoc (zero_le_one' ℝ)] with x hx h
      exact hGb Λ hΛ x (Ioo_subset_Icc_self (hx h))
    · filter_upwards [ae_Ioo_of_uIoc (zero_le_one' ℝ)] with x hx h
      have hx0 := hx h
      have hlim := tendsto_selfEnergyDelta_mass_atTop m (m ^ 2) hx0.1
      have hinv := hlim.inv_tendsto_atTop
      -- the difference of the logarithms tends to zero
      have hd : Tendsto (fun Λ => Real.log (selfEnergyDelta m Λ (W ^ 2) x)
          - Real.log (selfEnergyDelta m Λ (m ^ 2) x)) atTop (𝓝 0) := by
        set e : ℝ := -(x * (1 - x) * (W ^ 2 - m ^ 2)) with he
        refine ((Real.tendsto_log_comp_add_sub_log e).comp hlim).congr fun Λ => ?_
        have es : selfEnergyDelta m Λ (W ^ 2) x = selfEnergyDelta m Λ (m ^ 2) x + e := by
          rw [he]
          unfold selfEnergyDelta
          ring
        rw [Function.comp_apply, es]
      have := (hd.const_mul (2 * m - x * W)).add (hinv.const_mul ((W - m) * f x))
      rw [mul_zero, mul_zero, add_zero] at this
      exact this
  rw [intervalIntegral.integral_zero] at hzero
  refine ⟨fun Λ hΛ => ?_, hzero⟩
  refine (hbc.intervalIntegrable _ _).mono_fun' (hGm Λ).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  exact hGb Λ hΛ x (Ioc_subset_Icc_self hx)

/-- The renormalized self-energy with a finite cut-off `Λ ≥ M`, split into the terms that do not
depend on `Λ` and those that do. -/
private theorem renormalizedSelfEnergy_eq_integral (α : ℝ) (hm : 0 < m) (hM : 0 < M) {W : ℝ}
    (hW : W ^ 2 < (m + M) ^ 2) {Λ : ℝ} (hΛ : M ≤ Λ)
    (hGi : IntervalIntegrable (cutoffTerms m W Λ) volume 0 1) :
    renormalizedSelfEnergy α m M Λ W = α / (2 * π) * ((∫ x in (0 : ℝ)..1,
        (-((2 * m - x * W) * (Real.log (selfEnergyDelta m M (W ^ 2) x)
            - Real.log (selfEnergyDelta m M (m ^ 2) x)))
          - (W - m) * vertexNumerator m x * (selfEnergyDelta m M (m ^ 2) x)⁻¹))
      + ∫ x in (0 : ℝ)..1, cutoffTerms m W Λ x) := by
  have hmT := sq_lt_threshold hm hM
  obtain ⟨c₂, hc₂, h₂⟩ := exists_le_selfEnergyDelta hm hM hmT
  set R : ℝ → ℝ := fun x => -((2 * m - x * W) * (Real.log (selfEnergyDelta m M (W ^ 2) x)
        - Real.log (selfEnergyDelta m M (m ^ 2) x)))
      - (W - m) * vertexNumerator m x * (selfEnergyDelta m M (m ^ 2) x)⁻¹ with hR
  set G : ℝ → ℝ := fun x => cutoffTerms m W Λ x with hG
  replace hGi : IntervalIntegrable G volume 0 1 := hGi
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
  have hfc : Continuous (vertexNumerator m) := by
    unfold vertexNumerator
    fun_prop
  have hRi : IntervalIntegrable R volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (((by fun_prop : Continuous fun x : ℝ => 2 * m - x * W).continuousOn.mul
      ((hlogc _ hW).sub (hlogc _ hmT))).neg).sub
        (((continuous_const.mul hfc).continuousOn).mul hinvc)
  have hLW := intervalIntegrable_selfEnergyLog hm hM.le hΛ (p2 := W ^ 2) (Or.inl hW)
    (f := fun x => 2 * m - x * W) (by fun_prop)
  have hLm := intervalIntegrable_selfEnergyLog hm hM.le hΛ (p2 := m ^ 2) (Or.inr rfl)
    (f := fun x => 2 * m - x * m) (by fun_prop)
  set f : ℝ → ℝ := vertexNumerator m with hf
  set H : ℝ → ℝ := fun x => -x * selfEnergyLog m M Λ (m ^ 2) x + f x
    * ((selfEnergyDelta m M (m ^ 2) x)⁻¹ - (selfEnergyDelta m Λ (m ^ 2) x)⁻¹) with hH
  have hHi : IntervalIntegrable H volume 0 1 := by
    refine (intervalIntegrable_selfEnergyLog hm hM.le hΛ (p2 := m ^ 2) (Or.inr rfl)
      (f := fun x => -x) (by fun_prop)).add (ContinuousOn.intervalIntegrable ?_)
    refine hfc.continuousOn.mul (hinvc.sub ?_)
    rw [uIcc_of_le zero_le_one]
    exact (continuous_selfEnergyDelta _ _ _).continuousOn.inv₀ fun x hx =>
      (hc₂.trans_le ((h₂ x hx).trans (selfEnergyDelta_mono_mass m (m ^ 2) hM.le hΛ hx.1))).ne'
  have hslope : selfEnergySlope α m M Λ m = α / (2 * π) * ∫ x in (0 : ℝ)..1, H x :=
    selfEnergySlope_mass α m M Λ
  have key : (∫ x in (0 : ℝ)..1, R x) + ∫ x in (0 : ℝ)..1, G x
      = (∫ x in (0 : ℝ)..1, (2 * m - x * W) * selfEnergyLog m M Λ (W ^ 2) x)
        - (∫ x in (0 : ℝ)..1, (2 * m - x * m) * selfEnergyLog m M Λ (m ^ 2) x)
        - (W - m) * ∫ x in (0 : ℝ)..1, H x := by
    rw [← intervalIntegral.integral_add hRi hGi, ← intervalIntegral.integral_const_mul (W - m),
      ← intervalIntegral.integral_sub hLW hLm,
      ← intervalIntegral.integral_sub (hLW.sub hLm) (hHi.const_mul _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hR, hG, hH, cutoffTerms, selfEnergyLog, ← hf]
    ring
  rw [key, renormalizedSelfEnergy, massShift, selfEnergyOnShell_eq_integral α hm hM.le hΛ
    (Or.inl hW), selfEnergyOnShell_eq_integral α hm hM.le hΛ (Or.inr rfl), hslope]
  ring

/-- **The renormalized self-energy is finite** for `Λ → ∞`, below the threshold. -/
theorem tendsto_renormalizedSelfEnergy (α : ℝ) (hm : 0 < m) (hM : 0 < M) {W : ℝ}
    (hW : W ^ 2 < (m + M) ^ 2) :
    Tendsto (fun Λ => renormalizedSelfEnergy α m M Λ W) atTop
      (𝓝 (renormalizedSelfEnergyLimit α m M W)) := by
  obtain ⟨hGi, hzero⟩ := tendsto_integral_cutoffTerms hm hM hW
  have h := (hzero.const_add (∫ x in (0 : ℝ)..1,
    (-((2 * m - x * W) * (Real.log (selfEnergyDelta m M (W ^ 2) x)
        - Real.log (selfEnergyDelta m M (m ^ 2) x)))
      - (W - m) * vertexNumerator m x * (selfEnergyDelta m M (m ^ 2) x)⁻¹))).const_mul
    (α / (2 * π))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop M] with Λ hΛ
  exact (renormalizedSelfEnergy_eq_integral α hm hM hW hΛ (hGi Λ hΛ)).symm

end PhysicsMath.ParticlePhysics.ElectronSelfEnergy
