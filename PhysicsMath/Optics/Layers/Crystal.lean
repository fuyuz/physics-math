module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.Mathematics.UnimodularBounded
public import PhysicsMath.Optics.Layers.Mirrors

/-!
# A crystal in one dimension

Layers that alternate periodically, `…, L₁, L₂, L₁, L₂, …`, have waves that are bounded on the
whole axis only in bands of frequencies. In the gaps between them the transmission through `N`
periods decreases exponentially with `N`.

## Physical assumptions
Those of `Reflection.lean`; for the transmission both half spaces carry propagating waves.

## Main results
- `exists_boundedCrystalWave_iff`: **bounded waves exist exactly if `|Δ| ≤ 1`**, with
  `Δ = cos φ₁ cos φ₂ - (Y₁/Y₂ + Y₂/Y₁) sin φ₁ sin φ₂/2`
- `eventually_not_boundedCrystalWave`: **there is a gap** around the frequency at which
  `φ₁ = φ₂ = π/2`, whenever `Y₁ ≠ Y₂`
- `exists_norm_transmission_le_geometric`: in a gap, `|t_N| ≤ C ρ^N` with `ρ < 1`

## References
- M. Born, E. Wolf, *Principles of Optics*
- E. Yablonovitch, *Inhibited Spontaneous Emission in Solid-State Physics and Electronics*,
  Phys. Rev. Lett. 58, 2059 (1987)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.Optics.Interfaces Filter
open scoped Matrix Topology ComplexConjugate

namespace PhysicsMath.Optics.Layers

variable {ω q : ℝ}

/-- A wave in the periodic structure: amplitudes `a n` in the layer `L₁` and `b n` in the layer
`L₂` of the `n`-th cell, which begins at `z = n (d₁ + d₂)`, with the postulate at every
interface. -/
structure IsCrystalWave (σ : Polarization) (L₁ L₂ : Layer ω q) (a b : ℤ → ℂ × ℂ) : Prop where
  /-- Between `L₁` and `L₂` of the same cell. -/
  inner : ∀ n : ℤ, InterfaceAt σ (n * (L₁.d + L₂.d) + L₁.d) L₁.toRegion (a n) L₂.toRegion (b n)
  /-- Between the cell `n` and the cell `n + 1`. -/
  outer : ∀ n : ℤ, InterfaceAt σ ((n + 1) * (L₁.d + L₂.d)) L₂.toRegion (b n) L₁.toRegion
    (a (n + 1))

/-- A nonzero wave in the periodic structure whose tangential fields `(u, v)` are bounded on the
whole axis. -/
def HasBoundedCrystalWave (σ : Polarization) (L₁ L₂ : Layer ω q) : Prop :=
  ∃ a b : ℤ → ℂ × ℂ, IsCrystalWave σ L₁ L₂ a b ∧ (∃ n, a n ≠ 0) ∧
    ∃ C, ∀ n : ℤ,
      (∀ z ∈ Set.uIcc (n * (L₁.d + L₂.d)) (n * (L₁.d + L₂.d) + L₁.d),
        ‖state σ L₁.toRegion (a n) z‖ ≤ C) ∧
      ∀ z ∈ Set.uIcc (n * (L₁.d + L₂.d) + L₁.d) ((n + 1) * (L₁.d + L₂.d)),
        ‖state σ L₂.toRegion (b n) z‖ ≤ C

/-- The half trace `Δ` of the matrix of one period. -/
noncomputable def halfTrace (σ : Polarization) (L₁ L₂ : Layer ω q) : ℂ :=
  (stackMatrix σ [L₁, L₂]).trace / 2

/-- `Δ = cos φ₁ cos φ₂ - (Y₁/Y₂ + Y₂/Y₁) sin φ₁ sin φ₂/2`. -/
theorem halfTrace_eq (hω : ω ≠ 0) (σ : Polarization) (L₁ L₂ : Layer ω q) :
    halfTrace σ L₁ L₂ = cos (L₁.p * L₁.d) * cos (L₂.p * L₂.d)
      - (admittance σ L₁.toRegion / admittance σ L₂.toRegion
          + admittance σ L₂.toRegion / admittance σ L₁.toRegion) / 2
        * (sin (L₁.p * L₁.d) * sin (L₂.p * L₂.d)) := by
  have y1 := admittance_ne_zero hω σ L₁.toRegion
  have y2 := admittance_ne_zero hω σ L₂.toRegion
  have h : stackMatrix σ [L₁, L₂] = layerMatrix σ L₁ * layerMatrix σ L₂ := by
    simp [stackMatrix]
  simp only [halfTrace, h, layerMatrix, transferMatrix, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  simp only [I_sq]
  ring

/-- The trace of the matrix of a period is the real number `2 Δ`. -/
private theorem trace_eq_halfTrace (hω : ω ≠ 0) (σ : Polarization) (L₁ L₂ : Layer ω q) :
    (stackMatrix σ [L₁, L₂]).trace = (2 * (halfTrace σ L₁ L₂).re : ℝ) := by
  have h := isLossless_stackMatrix hω σ [L₁, L₂]
  have him : (stackMatrix σ [L₁, L₂]).trace.im = 0 := by
    rw [Matrix.trace_fin_two, add_im, h.im_zero_zero, h.im_one_one, add_zero]
  refine Complex.ext ?_ (by rw [ofReal_im, him])
  rw [ofReal_re, halfTrace, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re]
  ring

/-- The transfer matrices for thicknesses from a bounded interval are uniformly bounded. -/
private theorem exists_norm_transferMatrix_mulVec_le (p Y : ℂ) (a b : ℝ) :
    ∃ C, ∀ t ∈ Set.uIcc a b, ∀ w : Fin 2 → ℂ, ‖transferMatrix (p * t) Y *ᵥ w‖ ≤ C * ‖w‖ := by
  have hc : Continuous fun t : ℝ =>
      (Matrix.toLin' (transferMatrix (p * t) Y)).toContinuousLinearMap := by
    have : Continuous fun t : ℝ => transferMatrix (p * t) Y := by
      unfold transferMatrix
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    exact (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toLin' (R := ℂ) (m := Fin 2) (n := Fin 2)).toLinearMap).continuous_of_finiteDimensional
        |>.comp this
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc.continuousOn (s := Set.uIcc a b)
  refine ⟨C, fun t ht w => ?_⟩
  exact ((Matrix.toLin' (transferMatrix (p * t) Y)).toContinuousLinearMap.le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _))

private theorem state_eq_transferMatrix (hω : ω ≠ 0) (σ : Polarization) (R : Region ω q)
    (c : ℂ × ℂ) (z w : ℝ) :
    state σ R c z = transferMatrix (R.p * (w - z : ℝ)) (admittance σ R) *ᵥ state σ R c w := by
  have h := state_eq_layerMatrix_mulVec hω σ ⟨R, w - z⟩ c z
  rwa [layerMatrix, add_sub_cancel] at h

/-- The recurrence of the pair `(u, v)` at the beginnings of the cells. -/
private theorem crystalWave_recurrence (hω : ω ≠ 0) {σ : Polarization} {L₁ L₂ : Layer ω q}
    {a b : ℤ → ℂ × ℂ} (h : IsCrystalWave σ L₁ L₂ a b) (n : ℤ) :
    state σ L₁.toRegion (a n) (n * (L₁.d + L₂.d))
      = stackMatrix σ [L₁, L₂] *ᵥ
        state σ L₁.toRegion (a (n + 1)) ((n + 1 : ℤ) * (L₁.d + L₂.d)) := by
  have hm : stackMatrix σ [L₁, L₂] = layerMatrix σ L₁ * layerMatrix σ L₂ := by
    simp [stackMatrix]
  have h2 : (n : ℝ) * (L₁.d + L₂.d) + L₁.d + L₂.d = (n + 1) * (L₁.d + L₂.d) := by ring
  rw [hm, ← Matrix.mulVec_mulVec, state_eq_layerMatrix_mulVec hω σ L₁,
    (interfaceAt_iff_state hω).1 (h.inner n), state_eq_layerMatrix_mulVec hω σ L₂, h2,
    (interfaceAt_iff_state hω).1 (h.outer n), Int.cast_add, Int.cast_one]

/-- A solution of the recurrence gives a wave in the structure with these values at the beginnings
of the cells. -/
private theorem exists_crystalWave (hω : ω ≠ 0) (σ : Polarization) (L₁ L₂ : Layer ω q)
    {Ψ : ℤ → Fin 2 → ℂ} (hΨ : ∀ n, Ψ n = stackMatrix σ [L₁, L₂] *ᵥ Ψ (n + 1)) :
    ∃ a b : ℤ → ℂ × ℂ, IsCrystalWave σ L₁ L₂ a b ∧
      ∀ n : ℤ, state σ L₁.toRegion (a n) (n * (L₁.d + L₂.d)) = Ψ n := by
  choose a ha using fun n : ℤ => exists_state_eq hω σ L₁.toRegion (Ψ n) (n * (L₁.d + L₂.d))
  choose b hb using fun n : ℤ => exists_state_eq hω σ L₂.toRegion
    (state σ L₁.toRegion (a n) (n * (L₁.d + L₂.d) + L₁.d)) (n * (L₁.d + L₂.d) + L₁.d)
  refine ⟨a, b, ⟨fun n => (interfaceAt_iff_state hω).2 (hb n).symm, fun n => ?_⟩, ha⟩
  refine (interfaceAt_iff_state hω).2 ?_
  have hm : stackMatrix σ [L₁, L₂] = layerMatrix σ L₁ * layerMatrix σ L₂ := by
    simp [stackMatrix]
  have h2 : (n : ℝ) * (L₁.d + L₂.d) + L₁.d + L₂.d = (n + 1) * (L₁.d + L₂.d) := by ring
  have h3 : state σ L₁.toRegion (a (n + 1)) ((n + 1) * (L₁.d + L₂.d)) = Ψ (n + 1) := by
    exact_mod_cast ha (n + 1)
  have h4 : Ψ n = stackMatrix σ [L₁, L₂] *ᵥ
      state σ L₂.toRegion (b n) ((n + 1) * (L₁.d + L₂.d)) := by
    rw [hm, ← Matrix.mulVec_mulVec, ← h2, ← state_eq_layerMatrix_mulVec hω σ L₂, hb n,
      ← state_eq_layerMatrix_mulVec hω σ L₁, ha n]
  have hdet : (stackMatrix σ [L₁, L₂]).det = 1 :=
    (isLossless_stackMatrix hω σ [L₁, L₂]).det_eq_one
  have hinj := Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (by rw [hdet]; exact isUnit_one))
  rw [h3]
  exact hinj (h4.symm.trans (hΨ n))

/-- **Bands and gaps**: there is a nonzero wave that is bounded on the whole axis exactly if
`|Δ| ≤ 1`. -/
theorem exists_boundedCrystalWave_iff (hω : ω ≠ 0) (σ : Polarization) (L₁ L₂ : Layer ω q) :
    HasBoundedCrystalWave σ L₁ L₂ ↔ |(halfTrace σ L₁ L₂).re| ≤ 1 := by
  have h2 : |(halfTrace σ L₁ L₂).re| ≤ 1 ↔ |2 * (halfTrace σ L₁ L₂).re| ≤ 2 := by
    rw [abs_mul, abs_two]
    constructor <;> intro h <;> linarith
  rw [h2, ← exists_bounded_ne_zero_iff (isLossless_stackMatrix hω σ [L₁, L₂]).det_eq_one
    (trace_eq_halfTrace hω σ L₁ L₂)]
  constructor
  · rintro ⟨a, b, h, ⟨n0, hn0⟩, C, hC⟩
    refine ⟨fun n => state σ L₁.toRegion (a n) (n * (L₁.d + L₂.d)),
      crystalWave_recurrence hω h, ?_, C, fun n => (hC n).1 _ Set.left_mem_uIcc⟩
    -- the wave vanishes in every cell if the values at the beginnings of the cells do
    by_contra hzero
    push Not at hzero
    refine hn0 ?_
    have h0 : state σ L₁.toRegion (a n0) (n0 * (L₁.d + L₂.d)) = 0 := hzero n0
    have hy := admittance_ne_zero hω σ L₁.toRegion
    have e0 := congrFun h0 0
    have e1 := congrFun h0 1
    simp only [state, moved, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.zero_apply, mul_eq_zero, hy, false_or, sub_eq_zero] at e0 e1
    rw [e1, ← two_mul, mul_eq_zero, or_iff_right two_ne_zero] at e0
    rw [e0] at e1
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_right (exp_ne_zero _))
      ((mul_eq_zero.1 e0).resolve_right (exp_ne_zero _))
  · rintro ⟨Ψ, hΨ, ⟨n0, hn0⟩, C, hC⟩
    obtain ⟨a, b, h, ha⟩ := exists_crystalWave hω σ L₁ L₂ hΨ
    obtain ⟨C₁, h₁⟩ := exists_norm_transferMatrix_mulVec_le L₁.p (admittance σ L₁.toRegion)
      (-L₁.d) 0
    obtain ⟨C₂, h₂⟩ := exists_norm_transferMatrix_mulVec_le L₂.p (admittance σ L₂.toRegion)
      (-L₂.d) 0
    obtain ⟨C₃, h₃⟩ := exists_norm_transferMatrix_mulVec_le L₁.p (admittance σ L₁.toRegion)
      (-L₁.d) (-L₁.d)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    refine ⟨a, b, h, ⟨n0, fun h0 => hn0 ?_⟩, |C₁| * C + |C₂| * (|C₃| * C), fun n => ?_⟩
    · rw [← ha n0, h0]
      funext i
      fin_cases i <;> simp [state, moved]
    have key : ∀ {D t x : ℝ}, x ≤ D * t → 0 ≤ t → ∀ {s : ℝ}, t ≤ s → x ≤ |D| * s :=
      fun hx ht _ hs => hx.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) ht).trans
        (mul_le_mul_of_nonneg_left hs (abs_nonneg _)))
    have shift_mem : ∀ {c d z : ℝ}, z ∈ Set.uIcc c (c + d) → c - z ∈ Set.uIcc (-d) 0 := by
      intro c d z hz
      rw [Set.mem_uIcc] at hz ⊢
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith⟩
    have hn : ‖state σ L₁.toRegion (a n) (n * (L₁.d + L₂.d))‖ ≤ C := by
      rw [ha]
      exact hC n
    constructor
    · intro z hz
      rw [state_eq_transferMatrix hω σ _ _ z (n * (L₁.d + L₂.d))]
      refine (key (h₁ _ (shift_mem hz) _) (norm_nonneg _) hn).trans ?_
      exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hC0))
    · intro z hz
      have hz' : z ∈ Set.uIcc (n * (L₁.d + L₂.d) + L₁.d) (n * (L₁.d + L₂.d) + L₁.d + L₂.d) := by
        rwa [show (n : ℝ) * (L₁.d + L₂.d) + L₁.d + L₂.d = (n + 1) * (L₁.d + L₂.d) by ring]
      have hmid : ‖state σ L₂.toRegion (b n) (n * (L₁.d + L₂.d) + L₁.d)‖ ≤ |C₃| * C := by
        rw [← (interfaceAt_iff_state hω).1 (h.inner n),
          state_eq_transferMatrix hω σ _ _ _ (n * (L₁.d + L₂.d))]
        refine key (h₃ _ ?_ _) (norm_nonneg _) hn
        rw [sub_add_cancel_left]
        exact Set.left_mem_uIcc
      rw [state_eq_transferMatrix hω σ _ _ z (n * (L₁.d + L₂.d) + L₁.d)]
      refine (key (h₂ _ (shift_mem hz') _) (norm_nonneg _) hmid).trans ?_
      exact le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hC0)

/-- A propagating wave has `p = √(εμω² - q²)`. -/
private theorem p_eq_sqrt {R : Region ω q} (hR : R.Propagating) :
    R.p = (√(R.M.ε * R.M.μ * ω ^ 2 - q ^ 2) : ℝ) := by
  have h := R.dispersion
  rw [hR.p_eq] at h
  have h' : q ^ 2 + R.p.re ^ 2 = R.M.ε * R.M.μ * ω ^ 2 := by exact_mod_cast h
  rw [← h', add_sub_cancel_left, Real.sqrt_sq hR.re_pos.le]
  exact hR.p_eq

/-- **A gap opens around the frequency of the quarter-wave condition**: if at the frequency `ω₀`
both layers have `p d = π/2` and their admittances differ, then at all frequencies near `ω₀` the
periodic structure with these materials and thicknesses has no bounded wave. -/
theorem eventually_not_boundedCrystalWave {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (σ : Polarization)
    (K₁ K₂ : Layer ω₀ q) (hK₁ : K₁.toRegion.Propagating) (hK₂ : K₂.toRegion.Propagating)
    (h₁ : K₁.p * K₁.d = (Real.pi / 2 : ℝ)) (h₂ : K₂.p * K₂.d = (Real.pi / 2 : ℝ))
    (hY : admittance σ K₁.toRegion ≠ admittance σ K₂.toRegion) :
    ∀ᶠ ω in 𝓝 ω₀, ∀ L₁ L₂ : Layer ω q, L₁.M = K₁.M → L₂.M = K₂.M → L₁.d = K₁.d → L₂.d = K₂.d →
      L₁.toRegion.Propagating → L₂.toRegion.Propagating → ¬HasBoundedCrystalWave σ L₁ L₂ := by
  -- `Δ` as a function of the frequency
  set P : Medium → ℝ → ℝ := fun M w => √(M.ε * M.μ * w ^ 2 - q ^ 2) with hP
  set κ : Medium → ℝ := fun M => match σ with
    | .s => M.μ
    | .p => M.ε with hκ
  set Y : Medium → ℝ → ℝ := fun M w => P M w / (w * κ M) with hYdef
  set G : ℝ → ℝ := fun w => Real.cos (P K₁.M w * K₁.d) * Real.cos (P K₂.M w * K₂.d)
    - (Y K₁.M w / Y K₂.M w + Y K₂.M w / Y K₁.M w) / 2
      * (Real.sin (P K₁.M w * K₁.d) * Real.sin (P K₂.M w * K₂.d)) with hG
  have hκ0 : ∀ M : Medium, κ M ≠ 0 := by
    intro M
    cases σ
    · exact M.μ_pos.ne'
    · exact M.ε_pos.ne'
  have hadm : ∀ {w : ℝ} (R : Region w q), R.Propagating → admittance σ R = (Y R.M w : ℝ) := by
    intro w R hR
    cases σ
    all_goals
      simp only [admittance, hYdef, hκ, hP, ofReal_div, ofReal_mul]
      rw [← p_eq_sqrt hR]
  have hΔ : ∀ {w : ℝ}, w ≠ 0 → ∀ L₁ L₂ : Layer w q, L₁.M = K₁.M → L₂.M = K₂.M → L₁.d = K₁.d →
      L₂.d = K₂.d → L₁.toRegion.Propagating → L₂.toRegion.Propagating →
      halfTrace σ L₁ L₂ = (G w : ℝ) := by
    intro w hw L₁ L₂ m1 m2 d1 d2 r1 r2
    have p1 : L₁.p = (P K₁.M w : ℝ) := by rw [p_eq_sqrt r1, ← m1]
    have p2 : L₂.p = (P K₂.M w : ℝ) := by rw [p_eq_sqrt r2, ← m2]
    rw [halfTrace_eq hw, hadm _ r1, hadm _ r2, p1, p2, m1, m2, d1, d2, hG]
    push_cast
    ring
  -- its value at `ω₀`
  have hP0 : ∀ (K : Layer ω₀ q), K.toRegion.Propagating → 0 < P K.M ω₀ := by
    intro K hK
    have h := p_eq_sqrt hK
    have := hK.re_pos
    rw [h, ofReal_re] at this
    exact this
  have hY0 : ∀ (K : Layer ω₀ q), K.toRegion.Propagating → Y K.M ω₀ ≠ 0 := fun K hK =>
    div_ne_zero (hP0 K hK).ne' (mul_ne_zero hω₀ (hκ0 _))
  have hφ : ∀ (K : Layer ω₀ q), K.toRegion.Propagating → K.p * K.d = (Real.pi / 2 : ℝ) →
      P K.M ω₀ * K.d = Real.pi / 2 := by
    intro K hK hd
    rw [p_eq_sqrt hK, ← ofReal_mul, ofReal_inj] at hd
    exact hd
  have hG0 : 1 < |G ω₀| := by
    set x := Y K₁.M ω₀ / Y K₂.M ω₀ with hx
    have hx0 : x ≠ 0 := div_ne_zero (hY0 K₁ hK₁) (hY0 K₂ hK₂)
    have hx1 : x ≠ 1 := by
      intro h
      apply hY
      rw [hadm _ hK₁, hadm _ hK₂, ofReal_inj]
      exact (div_eq_one_iff_eq (hY0 K₂ hK₂)).1 h
    have e : G ω₀ = -((x + x⁻¹) / 2) := by
      simp only [hG, hφ K₁ hK₁ h₁, hφ K₂ hK₂ h₂, Real.cos_pi_div_two, Real.sin_pi_div_two, hx,
        inv_div]
      ring
    have h2 : 2 < |x + x⁻¹| := by
      have h : 0 < (x - 1) ^ 2 := by
        have := sub_ne_zero.2 hx1
        positivity
      rcases lt_or_gt_of_ne hx0 with hn | hp
      · have : x + x⁻¹ ≤ -2 - 0 := by
          have e : x + x⁻¹ + 2 = (x + 1) ^ 2 / x := by
            field_simp
            ring
          have := div_nonpos_of_nonneg_of_nonpos (sq_nonneg (x + 1)) hn.le
          linarith
        have h3 : x + x⁻¹ ≠ -2 := by
          intro h3
          have : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
          have : (x + 1) ^ 2 = 0 := by linear_combination x * h3 - this
          have hx' : x = -1 := by
            have := pow_eq_zero_iff two_ne_zero |>.1 this
            linarith
          -- `x = -1` is impossible: both admittances have the sign of `ω₀`
          have hpos : 0 < x := by
            have e : x = P K₁.M ω₀ * κ K₂.M / (P K₂.M ω₀ * κ K₁.M) := by
              rw [hx, hYdef]
              have := (hP0 K₂ hK₂).ne'
              have := hκ0 K₁.M
              have := hκ0 K₂.M
              field_simp
            have hκp : ∀ M : Medium, 0 < κ M := by
              intro M
              cases σ
              · exact M.μ_pos
              · exact M.ε_pos
            rw [e]
            exact div_pos (mul_pos (hP0 K₁ hK₁) (hκp _)) (mul_pos (hP0 K₂ hK₂) (hκp _))
          linarith
        have : x + x⁻¹ < -2 := lt_of_le_of_ne (by linarith) h3
        rw [abs_of_neg (by linarith)]
        linarith
      · have e : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by
          field_simp
          ring
        have := div_pos h hp
        rw [abs_of_pos (by linarith)]
        linarith
    rw [e, abs_neg, abs_div, abs_two]
    linarith
  -- continuity
  have hc : ContinuousAt G ω₀ := by
    have hPc : ∀ M, ContinuousAt (P M) ω₀ := fun M => by
      simp only [hP]
      fun_prop
    have hYc : ∀ M, ContinuousAt (Y M) ω₀ := fun M =>
      (hPc M).div (continuousAt_id.mul continuousAt_const) (mul_ne_zero hω₀ (hκ0 M))
    have h1 := (hPc K₁.M).mul_const K₁.d
    have h2 := (hPc K₂.M).mul_const K₂.d
    have hcos : ∀ {f : ℝ → ℝ}, ContinuousAt f ω₀ → ContinuousAt (fun w => Real.cos (f w)) ω₀ :=
      fun hf => Real.continuous_cos.continuousAt.comp hf
    have hsin : ∀ {f : ℝ → ℝ}, ContinuousAt f ω₀ → ContinuousAt (fun w => Real.sin (f w)) ω₀ :=
      fun hf => Real.continuous_sin.continuousAt.comp hf
    exact ((hcos h1).mul (hcos h2)).sub (((((hYc K₁.M).div (hYc K₂.M) (hY0 K₂ hK₂)).add
      ((hYc K₂.M).div (hYc K₁.M) (hY0 K₁ hK₁))).div_const 2).mul ((hsin h1).mul (hsin h2)))
  filter_upwards [hc.abs.eventually_const_lt hG0, eventually_ne_nhds hω₀]
    with w hw hw0 L₁ L₂ m1 m2 d1 d2 r1 r2 hb
  rw [exists_boundedCrystalWave_iff hw0, hΔ hw0 L₁ L₂ m1 m2 d1 d2 r1 r2, ofReal_re] at hb
  exact absurd hb (not_le.2 hw)

/-- **The transmission through `N` periods decreases exponentially** in a gap. -/
theorem exists_norm_transmission_le_geometric (hω : 0 < ω) (σ : Polarization)
    {L₁ L₂ : Layer ω q} {R S : Region ω q} (hR : R.Propagating) (hS : S.Propagating)
    (hgap : 1 < |(halfTrace σ L₁ L₂).re|) :
    ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ N : ℕ, ‖transmissionAmplitude σ (periodic [L₁, L₂] N) R S‖ ≤ C * ρ ^ N := by
  obtain ⟨y0, hy0, e0⟩ := admittance_propagating hω σ hR
  obtain ⟨ys, hys, es⟩ := admittance_propagating hω σ hS
  set M := stackMatrix σ [L₁, L₂] with hM
  have hl := isLossless_stackMatrix hω.ne' σ [L₁, L₂]
  rw [← hM] at hl
  have h2 : 2 < |2 * (halfTrace σ L₁ L₂).re| := by
    rw [abs_mul, abs_two]
    linarith
  have htr := trace_eq_halfTrace hω.ne' σ L₁ L₂
  rw [← hM] at htr
  obtain ⟨l, hl1, hs⟩ := exists_eigenvalues_of_two_lt htr h2
  have hl0 : l ≠ 0 := by
    rintro rfl
    norm_num at hl1
  have hlc : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl0
  have hp : (l : ℂ) * (l : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hlc
  -- the denominators
  set D : ℕ → ℂ := fun N => denominator σ (periodic [L₁, L₂] N) R S with hD
  set F : Matrix (Fin 2) (Fin 2) ℂ → ℂ := fun A => y0 * inputU A ys + inputV A ys with hF
  have hDF : ∀ N, D N = F (M ^ N) := fun N => by
    simp only [hD, hF, denominator, stackMatrix_periodic, e0, es, hM]
  have hF1 : F 1 = y0 + ys := by
    simp [hF, inputU, inputV]
  -- the coefficient of the growing part
  set α : ℂ := F M - (l : ℂ)⁻¹ * F 1 with hα
  set β : ℂ := F M - (l : ℂ) * F 1 with hβ
  have hDN : ∀ N, ((l : ℂ) - (l : ℂ)⁻¹) * D N = (l : ℂ) ^ N * α - ((l : ℂ)⁻¹) ^ N * β := by
    intro N
    have h := sub_smul_pow_eq hl.det_eq_one hs hp N
    have hlin : ∀ (c d : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ),
        F (c • A - d • B) = c * F A - d * F B := by
      intro c d A B
      simp only [hF, inputU, inputV, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have h1 : F (((l : ℂ) - (l : ℂ)⁻¹) • M ^ N) = ((l : ℂ) - (l : ℂ)⁻¹) * F (M ^ N) := by
      simp only [hF, inputU, inputV, Matrix.smul_apply, smul_eq_mul]
      ring
    have h3 : ∀ c : ℂ, F (M - c • 1) = F M - c * F 1 := fun c => by
      have := hlin 1 c M 1
      rwa [one_smul, one_mul] at this
    rw [hDF, ← h1, h, hlin, h3, h3]
  have hα0 : α ≠ 0 := by
    intro h0
    have h00 := hl.im_zero_zero
    have h11 := hl.im_one_one
    have h01 := hl.re_zero_one
    have h10 := hl.re_one_zero
    set a := (M 0 0).re with ha
    set b := (M 0 1).im with hb
    set c := (M 1 0).im with hc
    set d := (M 1 1).re with hd
    have m00 : M 0 0 = a := Complex.ext rfl (by simp [h00])
    have m11 : M 1 1 = d := Complex.ext rfl (by simp [h11])
    have m01 : M 0 1 = b * I := Complex.ext (by simp [h01]) (by simp [hb])
    have m10 : M 1 0 = c * I := Complex.ext (by simp [h10]) (by simp [hc])
    have hdet : a * d + b * c = 1 := by
      have h := hl.det_eq_one
      rw [Matrix.det_fin_two, m00, m11, m01, m10] at h
      have h' : (((a * d + b * c : ℝ)) : ℂ) = 1 := by
        push_cast
        linear_combination h + (b : ℂ) * c * I_sq
      exact_mod_cast h'
    have htrace : a + d = l + l⁻¹ := by
      have h := hs
      rw [Matrix.trace_fin_two, m00, m11] at h
      exact_mod_cast h.symm
    have e : α = (((a - l⁻¹) * y0 + (d - l⁻¹) * ys : ℝ) : ℂ)
        + ((b * y0 * ys + c : ℝ) : ℂ) * I := by
      simp only [hα, hF1]
      simp only [hF, inputU, inputV, m00, m11, m01, m10]
      push_cast
      ring
    rw [e] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im,
      mul_zero, mul_one, add_zero, zero_add, zero_re, zero_im] at hre him
    have hc' : c = -(b * y0 * ys) := by linear_combination him
    have hroot : l⁻¹ ^ 2 - (a + d) * l⁻¹ + 1 = 0 := by
      rw [htrace]
      field_simp
      ring
    have hprod : (a - l⁻¹) * (d - l⁻¹) = b ^ 2 * y0 * ys := by
      linear_combination hroot + hdet - b * hc'
    have hsq : y0 * (a - l⁻¹) ^ 2 + ys * (b ^ 2 * y0 * ys) = 0 := by
      linear_combination (a - l⁻¹) * hre - ys * hprod
    have h1 : 0 ≤ y0 * (a - l⁻¹) ^ 2 := by positivity
    have h3 : 0 ≤ ys * (b ^ 2 * y0 * ys) := by positivity
    have hb0 : b = 0 := by
      have h4 : ys * (b ^ 2 * y0 * ys) = 0 := by linarith
      simpa [hys.ne', hy0.ne'] using h4
    have ha0 : a = l⁻¹ := by
      have h4 : y0 * (a - l⁻¹) ^ 2 = 0 := by linarith
      simpa [hy0.ne', sub_eq_zero] using h4
    have hd0 : d = l⁻¹ := by
      rw [ha0, sub_self, zero_mul, zero_add, mul_eq_zero, or_iff_left hys.ne', sub_eq_zero] at hre
      exact hre
    have : l = l⁻¹ := by linear_combination hd0 + ha0 - htrace
    have h5 : |l| * |l| = 1 := by
      rw [← abs_mul]
      nth_rw 2 [this]
      rw [mul_inv_cancel₀ hl0, abs_one]
    nlinarith
  -- the lower bound `c |l|^N ≤ |D N|`
  set u : ℕ → ℝ := fun N => ‖D N‖ / |l| ^ N with hu
  have hl' : 0 < |l| := by positivity
  have hne : (l : ℂ) - (l : ℂ)⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have h' : l = l⁻¹ := by exact_mod_cast h
    have h5 : |l| * |l| = 1 := by
      rw [← abs_mul]
      nth_rw 2 [h']
      rw [mul_inv_cancel₀ hl0, abs_one]
    nlinarith
  have hupos : ∀ N, 0 < u N := fun N =>
    div_pos (norm_pos_iff.2 (denominator_ne_zero hω σ _ hR hS)) (pow_pos hl' N)
  have hlim : Tendsto u atTop (𝓝 (‖α‖ / ‖(l : ℂ) - (l : ℂ)⁻¹‖)) := by
    have hsmall : Tendsto (fun N : ℕ => (((l : ℂ)⁻¹) ^ 2) ^ N) atTop (𝓝 0) := by
      refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
      rw [norm_pow, norm_inv, norm_real, Real.norm_eq_abs]
      exact pow_lt_one₀ (inv_nonneg.2 hl'.le) (inv_lt_one_of_one_lt₀ hl1) two_ne_zero
    have h : Tendsto (fun N : ℕ => ‖α - (((l : ℂ)⁻¹) ^ 2) ^ N * β‖ / ‖(l : ℂ) - (l : ℂ)⁻¹‖)
        atTop (𝓝 (‖α‖ / ‖(l : ℂ) - (l : ℂ)⁻¹‖)) := by
      have := ((tendsto_const_nhds (x := α)).sub (hsmall.mul_const β)).norm.div_const
        ‖(l : ℂ) - (l : ℂ)⁻¹‖
      simpa using this
    refine h.congr fun N => ?_
    have e : α - (((l : ℂ)⁻¹) ^ 2) ^ N * β = ((l : ℂ) - (l : ℂ)⁻¹) * D N / (l : ℂ) ^ N := by
      rw [hDN, eq_div_iff (pow_ne_zero _ hlc)]
      have : (l : ℂ)⁻¹ ^ N * (l : ℂ) ^ N = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hlc, one_pow]
      rw [← pow_mul, two_mul, pow_add]
      linear_combination (-((l : ℂ)⁻¹ ^ N * β)) * this
    rw [e, norm_div, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, hu]
    rw [mul_div_assoc, mul_div_cancel_left₀ _ (norm_pos_iff.2 hne).ne']
  obtain ⟨c, hc, hcu⟩ : ∃ c, 0 < c ∧ ∀ N, c ≤ u N := by
    have hpos : 0 < ‖α‖ / ‖(l : ℂ) - (l : ℂ)⁻¹‖ :=
      div_pos (norm_pos_iff.2 hα0) (norm_pos_iff.2 hne)
    have hinv : Tendsto (fun N => (u N)⁻¹) atTop (𝓝 (‖α‖ / ‖(l : ℂ) - (l : ℂ)⁻¹‖)⁻¹) :=
      hlim.inv₀ hpos.ne'
    obtain ⟨B, hB⟩ := hinv.bddAbove_range
    have hB0 : 0 < B := (inv_pos.2 (hupos 0)).trans_le (hB ⟨0, rfl⟩)
    refine ⟨B⁻¹, inv_pos.2 hB0, fun N => ?_⟩
    exact inv_le_of_inv_le₀ (hupos N) (hB ⟨N, rfl⟩)
  refine ⟨2 * y0 / c, |l|⁻¹, inv_nonneg.2 hl'.le, inv_lt_one_of_one_lt₀ hl1, fun N => ?_⟩
  have h1 : c * |l| ^ N ≤ ‖D N‖ := (le_div_iff₀ (pow_pos hl' N)).1 (hcu N)
  have h2 : ‖(2 : ℂ) * y0‖ = 2 * y0 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hy0.le, RCLike.norm_ofNat]
  rw [transmissionAmplitude, norm_div, e0, h2]
  refine (div_le_div_of_nonneg_left (mul_nonneg zero_le_two hy0.le)
    (mul_pos hc (pow_pos hl' N)) h1).trans_eq ?_
  rw [inv_pow]
  field_simp

end PhysicsMath.Optics.Layers
