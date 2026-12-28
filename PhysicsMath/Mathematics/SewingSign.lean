module

public import PhysicsMath.Mathematics.ContinuousLogarithm
public import Mathlib.Topology.Instances.Matrix
public import PhysicsMath.Mathematics.Pfaffian

/-!
# The sign of a loop of unitary matrices with `w(-x) = -w(x)ᵀ`

Such a loop is antisymmetric at `x = 0` and `x = π`. With a continuous square root `s` of `det w`
on `[0, π]` the number `Pf w(0) Pf w(π) / (s(0) s(π))` is `±1`. Pure mathematics; no physical
assumption is used.

## Main definitions
- `IsSewing w`: continuous, of period `2π`, unitary, `w(-x) = -w(x)ᵀ`
- `sewingSign w`

## Main results
- `sewingSign_eq`: every continuous square root of `det w` gives the sign
- `sewingSign_sq`: it is `±1`
- `sewingSign_gauge`: `w ↦ g(-x)† w(x) ḡ(x)` multiplies it by `(-1)^m`, `m` the winding number of
  `det g`
-/

@[expose] public section

open Matrix Complex Set
open scoped Real ComplexConjugate

namespace PhysicsMath.Mathematics

variable {r : ℕ}

/-- The Pfaffian of a matrix that depends continuously on a parameter is continuous. -/
theorem _root_.Continuous.matrix_pfaffian {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ} (hA : Continuous A) :
    Continuous fun x => pfaffian (A x) := by
  unfold pfaffian
  exact continuous_const.mul (continuous_finsetSum _ fun σ _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => hA.matrix_elem _ _))

/-- A loop of unitary matrices with `w(-x) = -w(x)ᵀ`. -/
structure IsSewing (w : ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ) : Prop where
  /-- The loop is continuous. -/
  continuous : Continuous w
  /-- It has the period `2π`. -/
  periodic : Function.Periodic w (2 * π)
  /-- Its values are unitary. -/
  unitary : ∀ x, (w x)ᴴ * w x = 1
  /-- `w(-x) = -w(x)ᵀ`. -/
  neg : ∀ x, w (-x) = -(w x)ᵀ

open Classical in
/-- The **sign of the loop** `Pf w(0) Pf w(π) / (s(0) s(π))`, where `s` is a continuous square
root of `det w` on `[0, π]`. -/
noncomputable def sewingSign (w : ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ) : ℂ :=
  if h : ∃ s : ℝ → ℂ, ContinuousOn s (Icc 0 π) ∧ ∀ x ∈ Icc 0 π, s x ^ 2 = (w x).det then
    pfaffian (w 0) * pfaffian (w π) / (h.choose 0 * h.choose π)
  else 1

namespace IsSewing

variable {w : ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ}

theorem det_ne_zero (hw : IsSewing w) (x : ℝ) : (w x).det ≠ 0 := by
  intro h
  have := congrArg det (hw.unitary x)
  rw [det_mul, h, mul_zero, det_one] at this
  exact zero_ne_one this

theorem isLoop_det (hw : IsSewing w) : IsLoop fun x => (w x).det :=
  ⟨hw.continuous.matrix_det, fun x => by simp only [hw.periodic x], hw.det_ne_zero⟩

/-- `det w` has a continuous square root. -/
theorem exists_sqrt (hw : IsSewing w) :
    ∃ s : ℝ → ℂ, Continuous s ∧ ∀ x, s x ^ 2 = (w x).det := by
  obtain ⟨L, hL, he⟩ := exists_continuous_log hw.isLoop_det.continuous hw.det_ne_zero
  refine ⟨fun x => exp (L x / 2), continuous_exp.comp (hL.div_const _), fun x => ?_⟩
  rw [sq, ← exp_add, add_halves, he]

theorem transpose_zero (hw : IsSewing w) : (w 0)ᵀ = -w 0 := by
  have h := hw.neg 0
  rw [neg_zero] at h
  conv_rhs => rw [h, neg_neg]

theorem transpose_pi (hw : IsSewing w) : (w π)ᵀ = -w π := by
  have h : w (-π) = w π := by
    have := hw.periodic (-π)
    rwa [show -π + 2 * π = π by ring, eq_comm] at this
  have h' := hw.neg π
  rw [h] at h'
  conv_rhs => rw [h', neg_neg]

/-- **Every continuous square root of `det w` on `[0, π]` computes the sign.** -/
theorem sewingSign_eq (hw : IsSewing w) {s : ℝ → ℂ} (hs : ContinuousOn s (Icc 0 π))
    (h2 : ∀ x ∈ Icc 0 π, s x ^ 2 = (w x).det) :
    sewingSign w = pfaffian (w 0) * pfaffian (w π) / (s 0 * s π) := by
  have h : ∃ s : ℝ → ℂ, ContinuousOn s (Icc 0 π) ∧ ∀ x ∈ Icc 0 π, s x ^ 2 = (w x).det :=
    ⟨s, hs, h2⟩
  obtain ⟨ht, ht2⟩ := h.choose_spec
  rw [sewingSign, dite_eq_left h]
  set t := h.choose
  have h0 : ∀ x ∈ Icc 0 π, s x ≠ 0 := fun x hx h0 =>
    hw.det_ne_zero x (by rw [← h2 x hx, h0, zero_pow two_ne_zero])
  have hq : ∀ x ∈ Icc 0 π, t x / s x = t 0 / s 0 := by
    intro x hx
    have hsq : ∀ y ∈ Icc 0 π, (t y / s y) ^ 2 = 1 := fun y hy => by
      rw [div_pow, ht2 y hy, ← h2 y hy, div_self (pow_ne_zero 2 (h0 y hy))]
    have h01 : (0 : ℝ) ∈ Icc 0 π := left_mem_Icc.2 Real.pi_pos.le
    refine isPreconnected_Icc.eq_of_sq_eq (f := fun y => t y / s y) (g := fun _ => t 0 / s 0)
      (ht.div hs h0) continuousOn_const (fun y hy => ?_) (fun {y} _ => ?_) h01 rfl hx
    · simp only [Pi.pow_apply]
      rw [hsq y hy, hsq 0 h01]
    · exact div_ne_zero (fun h => by
        have := hsq 0 h01
        rw [h, zero_div, zero_pow two_ne_zero] at this
        exact zero_ne_one this) (h0 0 h01)
  have hπ : (π : ℝ) ∈ Icc 0 π := right_mem_Icc.2 Real.pi_pos.le
  have h00 : (0 : ℝ) ∈ Icc 0 π := left_mem_Icc.2 Real.pi_pos.le
  have htπ : t π = t 0 / s 0 * s π := by
    rw [← hq π hπ, div_mul_cancel₀ _ (h0 π hπ)]
  have ht0 : t 0 = t 0 / s 0 * s 0 := by rw [div_mul_cancel₀ _ (h0 0 h00)]
  have hc : (t 0 / s 0) ^ 2 = 1 := by
    rw [div_pow, ht2 0 h00, ← h2 0 h00, div_self (pow_ne_zero 2 (h0 0 h00))]
  have : t 0 * t π = s 0 * s π := by
    rw [htπ]
    conv_lhs => arg 1; rw [ht0]
    linear_combination (s 0 * s π) * hc
  rw [this]

/-- **The sign is `±1`.** -/
theorem sewingSign_sq (hw : IsSewing w) : sewingSign w ^ 2 = 1 := by
  obtain ⟨s, hs, h2⟩ := hw.exists_sqrt
  rw [hw.sewingSign_eq hs.continuousOn fun x _ => h2 x, div_pow, mul_pow, mul_pow,
    pfaffian_sq hw.transpose_zero, pfaffian_sq hw.transpose_pi, h2, h2,
    div_self (mul_ne_zero (hw.det_ne_zero _) (hw.det_ne_zero _))]

theorem sewingSign_ne_zero (hw : IsSewing w) : sewingSign w ≠ 0 := fun h => by
  have := hw.sewingSign_sq
  rw [h, zero_pow two_ne_zero] at this
  exact zero_ne_one this

end IsSewing

/-- A change of basis `g` turns `w` into `g(-x)† w(x) ḡ(x)`. -/
def sewingGauge (g w : ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ) (x : ℝ) :
    Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ :=
  (g (-x))ᴴ * w x * (g x).map (starRingEnd ℂ)

variable {g w : ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ}

theorem IsSewing.gauge (hw : IsSewing w) (hg : Continuous g)
    (hp : Function.Periodic g (2 * π)) (hu : ∀ x, (g x)ᴴ * g x = 1) :
    IsSewing (sewingGauge g w) where
  continuous := ((hg.comp continuous_neg).matrix_conjTranspose.matrix_mul hw.continuous).matrix_mul
    (hg.matrix_map continuous_conj)
  periodic x := by
    have h : g (-(x + 2 * π)) = g (-x) := by
      have h := hp (-(x + 2 * π))
      rw [show -(x + 2 * π) + 2 * π = -x by ring] at h
      exact h.symm
    simp only [sewingGauge, h, hp x, hw.periodic x]
  unitary x := by
    have hu' : ∀ x, g x * (g x)ᴴ = 1 := fun x => mul_eq_one_comm.1 (hu x)
    have hc : ((g x).map (starRingEnd ℂ))ᴴ * (g x).map (starRingEnd ℂ) = 1 := by
      have h : ((g x).map (starRingEnd ℂ))ᴴ = ((g x)ᴴ).map (starRingEnd ℂ) := rfl
      rw [h, ← Matrix.map_mul, hu, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [sewingGauge, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g (-x)), hu', Matrix.one_mul, ← Matrix.mul_assoc (w x)ᴴ, hw.unitary,
      Matrix.one_mul, hc]
  neg x := by
    have h1 : (g (-x))ᴴᵀ = (g (-x)).map (starRingEnd ℂ) := rfl
    have h2 : ((g x).map (starRingEnd ℂ))ᵀ = (g x)ᴴ := rfl
    rw [sewingGauge, sewingGauge, neg_neg, transpose_mul, transpose_mul, h1, h2, hw.neg,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- **A change of basis multiplies the sign by `(-1)^m`**, where `m` is the winding number of the
determinant of the change of basis. -/
theorem sewingSign_gauge (hw : IsSewing w) (hg : Continuous g)
    (hp : Function.Periodic g (2 * π)) (hu : ∀ x, (g x)ᴴ * g x = 1) :
    sewingSign (sewingGauge g w)
      = (-1) ^ loopWinding (fun x => (g x).det) * sewingSign w := by
  have hconj : ∀ x, conj (g x).det * (g x).det = 1 := fun x => by
    have h := congrArg det (hu x)
    rwa [det_mul, det_conjTranspose, det_one] at h
  have hδ : IsLoop fun x => (g x).det :=
    ⟨hg.matrix_det, fun x => by simp only [hp x], fun x h => by
      have := hconj x
      rw [h, mul_zero] at this
      exact zero_ne_one this⟩
  obtain ⟨M, hM, he, hper⟩ := hδ.exists_log
  set m := loopWinding (fun x => (g x).det)
  have hce : ∀ x, conj (g x).det = exp (-M x) := fun x => by
    rw [exp_neg, he]
    exact eq_inv_of_mul_eq_one_left (hconj x)
  have hdet : ∀ x, (sewingGauge g w x).det = exp (-M (-x)) * (w x).det * exp (-M x) := by
    intro x
    have h : ((g x).map (starRingEnd ℂ)).det = conj (g x).det :=
      ((starRingEnd ℂ).map_det (g x)).symm
    rw [sewingGauge, det_mul, det_mul, det_conjTranspose, h, ← hce, ← hce, starRingEnd_apply]
    rfl
  obtain ⟨s, hs, h2⟩ := hw.exists_sqrt
  set t : ℝ → ℂ := fun x => s x * exp (-(M (-x) + M x) / 2) with ht
  have htc : Continuous t :=
    hs.mul (continuous_exp.comp (((hM.comp continuous_neg).add hM).neg.div_const _))
  have ht2 : ∀ x, t x ^ 2 = (sewingGauge g w x).det := by
    intro x
    have h : exp (-(M (-x) + M x) / 2) ^ 2 = exp (-M (-x)) * exp (-M x) := by
      rw [sq, ← exp_add, ← exp_add]
      ring_nf
    rw [ht, hdet, mul_pow, h2, h]
    ring
  have hpf : ∀ x, g (-x) = g x → pfaffian (sewingGauge g w x) = exp (-M x) * pfaffian (w x) := by
    intro x hx
    have h : (g x).map (starRingEnd ℂ) = ((g x)ᴴ)ᵀ := rfl
    rw [sewingGauge, hx, h, pfaffian_mul_mul_transpose, det_conjTranspose, ← hce]
    rfl
  have hg0 : g (-0) = g 0 := by rw [neg_zero]
  have hgπ : g (-π) = g π := by
    have := hp (-π)
    rwa [show -π + 2 * π = π by ring, eq_comm] at this
  have hMπ : M π = M (-π) + m * (2 * π * I) := by
    have := hper (-π)
    rwa [show -π + 2 * π = π by ring] at this
  rw [(hw.gauge hg hp hu).sewingSign_eq htc.continuousOn fun x _ => ht2 x,
    hw.sewingSign_eq hs.continuousOn fun x _ => h2 x, hpf 0 hg0, hpf π hgπ]
  have hs0 : ∀ x, s x ≠ 0 := fun x h =>
    hw.det_ne_zero x (by rw [← h2, h, zero_pow two_ne_zero])
  have hsign : (-1 : ℂ) ^ m = exp (-(m * (π * I))) := by
    rw [exp_neg, exp_intCast_mul, exp_pi_mul_I, ← _root_.inv_zpow, inv_neg_one]
  have hexp : exp (-M 0) * exp (-M π)
      = (-1 : ℂ) ^ m * (exp (-(M (-0) + M 0) / 2) * exp (-(M (-π) + M π) / 2)) := by
    rw [hsign, neg_zero, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    linear_combination (-1 / 2 : ℂ) * hMπ
  simp only [ht]
  simp only [neg_div] at hexp ⊢
  have h1 := hs0 0
  have h3 := hs0 π
  field_simp
  linear_combination (pfaffian (w 0) * pfaffian (w π)) * hexp

end PhysicsMath.Mathematics
