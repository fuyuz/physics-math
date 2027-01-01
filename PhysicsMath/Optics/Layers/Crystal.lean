module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.Mathematics.UnimodularBounded
public import PhysicsMath.Optics.Layers.Mirrors

/-!
# A crystal in one dimension

Layers that alternate periodically, `…, L₁, L₂, L₁, L₂, …`, have waves that are bounded on the
whole axis only in bands of frequencies.

## Physical assumptions
Those of `Reflection.lean`.

## Main results
- `exists_boundedCrystalWave_iff`: **bounded waves exist exactly if `|Δ| ≤ 1`**, with
  `Δ = cos φ₁ cos φ₂ - (Y₁/Y₂ + Y₂/Y₁) sin φ₁ sin φ₂/2`

The gaps and the transmission in them are in `Gap.lean`, the limit of fine layers and layers of
metal in `Optics/Metamaterials/`.

## References
- M. Born, E. Wolf, *Principles of Optics*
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
theorem trace_eq_halfTrace (hω : ω ≠ 0) (σ : Polarization) (L₁ L₂ : Layer ω q) :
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
      (Matrix.toLin' (R := ℂ) (m := Fin 2)
      (n := Fin 2)).toLinearMap).continuous_of_finiteDimensional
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

end PhysicsMath.Optics.Layers
