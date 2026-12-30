module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Trapping a charged particle: a static field alone fails, a magnetic field added succeeds

A static electric potential in free space solves Laplace's equation. Near its critical point it is
`½ xᵀKx` with `tr K = 0` (charge over mass absorbed in `K`), so it cannot confine (Earnshaw; see
`Electromagnetism/Electrostatics/Uniqueness.lean` for the general theorem). In the **Penning
trap** a magnetic field is added: with `c = qB/m`,

`x'' = -K x + x' × c`.

A normal mode `e^{iωt} ξ` exists exactly if `λ = ω²` is a root of

`λ³ - λ² (tr K + |c|²) + λ (e₂(K) + cᵀKc) - det K`,

where `e₂` is the sum of the principal minors. Since `tr K = 0` for a true potential, the squares
of three different mode frequencies add up to `|c|²`, the square of the free cyclotron frequency,
**whatever the direction of the field and the imperfections of the trap** (the invariance theorem
of Brown and Gabrielse).

## Physical assumptions
- Input: Newton's equation with the Lorentz force for a non-relativistic particle, without
  radiation reaction, in a quadratic electrostatic potential and a uniform magnetic field.

## Not covered
Anharmonic terms of the potential, damping and cooling, collective effects.

## Main definitions
- `IsPenningMotion`, `trapPolynomial`

## Main results
- `exists_quadratic_le_zero`, `exists_unbounded_of_trace_le_zero`: **no static trap**
- `exists_mode_iff`: the frequencies
- `brown_gabrielse`: **the invariance theorem**

## References
- L. S. Brown, G. Gabrielse, *Precision spectroscopy of a charged particle in an imperfect
  Penning trap*, Phys. Rev. A **25**, 2423 (1982)
- L. S. Brown, G. Gabrielse, *Geonium theory: physics of a single electron or ion in a Penning
  trap*, Rev. Mod. Phys. **58**, 233 (1986)
-/

@[expose] public section

open Matrix Real Complex Set

namespace PhysicsMath.AtomicPhysics.IonTraps

/-! ### A static potential alone -/

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {K : Matrix n n ℝ}

private theorem exists_eigenvector_le_zero (hK : K.IsHermitian) (htr : K.trace ≤ 0) :
    ∃ v : n → ℝ, v ≠ 0 ∧ ∃ l ≤ (0 : ℝ), K *ᵥ v = l • v := by
  obtain ⟨i, hi⟩ : ∃ i, hK.eigenvalues i ≤ 0 := by
    by_contra h
    push Not at h
    have hpos : 0 < ∑ i, hK.eigenvalues i :=
      Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
    rw [hK.trace_eq_sum_eigenvalues] at htr
    exact hpos.not_ge (by simpa using htr)
  refine ⟨hK.eigenvectorBasis i, fun h => ?_, _, hi, hK.mulVec_eigenvectorBasis i⟩
  have h0 : hK.eigenvectorBasis i = 0 := PiLp.ext fun j => congrFun h j
  exact hK.eigenvectorBasis.orthonormal.ne_zero i h0

/-- **A quadratic potential with `tr K ≤ 0` does not confine**: in some direction it does not
increase. For a potential that solves Laplace's equation `tr K = 0`. -/
theorem exists_quadratic_le_zero (hK : K.IsHermitian) (htr : K.trace ≤ 0) :
    ∃ v : n → ℝ, v ≠ 0 ∧ v ⬝ᵥ (K *ᵥ v) ≤ 0 := by
  obtain ⟨v, hv, l, hl, h⟩ := exists_eigenvector_le_zero hK htr
  refine ⟨v, hv, ?_⟩
  rw [h, dotProduct_smul, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg hl (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

/-- **Some motion in such a potential runs away**: there is a solution of `x'' = -Kx` that is not
bounded. -/
theorem exists_unbounded_of_trace_le_zero (hK : K.IsHermitian) (htr : K.trace ≤ 0) :
    ∃ x v : ℝ → n → ℝ, (∀ t, HasDerivAt x (v t) t) ∧
      (∀ t, HasDerivAt v (-(K *ᵥ x t)) t) ∧ ∀ C, ∃ t, C < ‖x t‖ := by
  obtain ⟨e, he, l, hl, h⟩ := exists_eigenvector_le_zero hK htr
  have ne : 0 < ‖e‖ := norm_pos_iff.2 he
  have acc : ∀ a : ℝ, -(K *ᵥ (a • e)) = (-l * a) • e := fun a => by
    rw [mulVec_smul, h, smul_smul, ← neg_smul]
    ring_nf
  have unbounded : ∀ (f : ℝ → ℝ), (∀ t, 0 ≤ t → t ≤ f t) → ∀ C, ∃ t, C < ‖f t • e‖ := by
    intro f hf C
    set t := max (C / ‖e‖ + 1) 0 with ht
    have h1 : C / ‖e‖ < f t := lt_of_lt_of_le (lt_of_lt_of_le (lt_add_one _) (le_max_left _ _))
      (hf t (le_max_right _ _))
    refine ⟨t, ?_⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact ((div_lt_iff₀ ne).1 h1).trans_le (mul_le_mul_of_nonneg_right (le_abs_self _) ne.le)
  rcases hl.lt_or_eq with hl | hl
  · set k := √(-l) with hk
    have k0 : 0 < k := sqrt_pos.2 (neg_pos.2 hl)
    have k2 : k ^ 2 = -l := sq_sqrt (neg_pos.2 hl).le
    have lin : ∀ t : ℝ, HasDerivAt (fun t => k * t) k t := fun t => by
      simpa using (hasDerivAt_id t).const_mul k
    refine ⟨fun t => (Real.sinh (k * t) / k) • e, fun t => Real.cosh (k * t) • e,
      fun t => ?_, fun t => ?_, unbounded _ fun t ht => ?_⟩
    · refine ((lin t).sinh.div_const k).smul_const e |>.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ k0.ne']
    · refine ((lin t).cosh.smul_const e).congr_deriv ?_
      rw [acc, ← k2]
      congr 1
      field_simp
    · rw [le_div_iff₀ k0, mul_comm]
      exact Real.self_le_sinh_iff.2 (by positivity)
  · refine ⟨fun t => t • e, fun _ => e, fun t => ?_, fun t => ?_,
      unbounded _ fun t _ => le_rfl⟩
    · simpa using (hasDerivAt_id t).smul_const e
    · rw [acc, hl, neg_zero, zero_mul, zero_smul]
      exact hasDerivAt_const t e

/-! ### The Penning trap -/

/-- A motion in the Penning trap with position `x` and velocity `v`: `x'' = -Kx + x' × c`. The
components may be real, or complex for the normal modes. -/
structure IsPenningMotion {𝕜 : Type*} [RCLike 𝕜] (K : Matrix (Fin 3) (Fin 3) ℝ)
    (c : Fin 3 → ℝ) (x v : ℝ → Fin 3 → 𝕜) : Prop where
  /-- `v` is the velocity. -/
  hasDerivAt_position : ∀ t, HasDerivAt x (v t) t
  /-- Newton's equation with the force of the electric and of the magnetic field. -/
  hasDerivAt_velocity : ∀ t, HasDerivAt v
    (-(K.map (algebraMap ℝ 𝕜) *ᵥ x t) + crossProduct (v t) (fun i => algebraMap ℝ 𝕜 (c i))) t

/-- The polynomial in `λ = ω²` whose roots are the squares of the mode frequencies. -/
def trapPolynomial (K : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ) (l : ℝ) : ℝ :=
  l ^ 3 - l ^ 2 * (K.trace + c ⬝ᵥ c)
    + l * ((K 0 0 * K 1 1 - K 0 1 * K 1 0) + (K 0 0 * K 2 2 - K 0 2 * K 2 0)
      + (K 1 1 * K 2 2 - K 1 2 * K 2 1) + c ⬝ᵥ (K *ᵥ c))
    - K.det

variable {L : Matrix (Fin 3) (Fin 3) ℝ} {c : Fin 3 → ℝ}

/-- The matrix that a mode amplitude must annihilate. -/
private noncomputable def modeMatrix (K : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ) (w : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![K 0 0 - w ^ 2, K 0 1 - I * w * c 2, K 0 2 + I * w * c 1;
    K 1 0 + I * w * c 2, K 1 1 - w ^ 2, K 1 2 - I * w * c 0;
    K 2 0 - I * w * c 1, K 2 1 + I * w * c 0, K 2 2 - w ^ 2]

private theorem det_modeMatrix (hL : L.IsSymm) (w : ℝ) :
    (modeMatrix L c w).det = -(trapPolynomial L c (w ^ 2) : ℂ) := by
  have e1 : L 1 0 = L 0 1 := hL.apply 0 1
  have e2 : L 2 0 = L 0 2 := hL.apply 0 2
  have e3 : L 2 1 = L 1 2 := hL.apply 1 2
  simp only [modeMatrix, det_fin_three, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val, empty_val', cons_val_fin_one, trapPolynomial, trace_fin_three, dotProduct,
    mulVec, Fin.sum_univ_three, e1, e2, e3]
  push_cast
  linear_combination ((w : ℂ) ^ 2 * ((L 0 0 - w ^ 2) * c 0 ^ 2 + (L 1 1 - w ^ 2) * c 1 ^ 2
    + (L 2 2 - w ^ 2) * c 2 ^ 2 + 2 * L 0 1 * c 0 * c 1 + 2 * L 0 2 * c 0 * c 2
    + 2 * L 1 2 * c 1 * c 2)) * I_sq

private theorem modeMatrix_mulVec (w : ℝ) (ξ : Fin 3 → ℂ) :
    modeMatrix L c w *ᵥ ξ = L.map (algebraMap ℝ ℂ) *ᵥ ξ - (w : ℂ) ^ 2 • ξ
      - (I * w) • crossProduct ξ (fun i => algebraMap ℝ ℂ (c i)) := by
  funext i
  fin_cases i <;>
    simp [modeMatrix, mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-- **The normal modes**: `e^{iωt} ξ` with `ξ ≠ 0` is a motion for some `ξ` exactly if `ω²` is
a root of the trap polynomial. -/
theorem exists_mode_iff (hL : L.IsSymm) (w : ℝ) :
    (∃ ξ : Fin 3 → ℂ, ξ ≠ 0 ∧ ∃ v, IsPenningMotion L c (fun t : ℝ => cexp (I * w * t) • ξ) v)
      ↔ trapPolynomial L c (w ^ 2) = 0 := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (I * w * t)) (cexp (I * w * t) * (I * w)) t :=
    fun t => by
      have h : HasDerivAt (fun t : ℝ => I * w * t) (I * w) t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul (I * w)
      exact h.cexp
  -- the equation of motion for the mode is the linear equation for the amplitude
  have key : ∀ (ξ : Fin 3 → ℂ) (t : ℝ),
      (cexp (I * w * t) * (I * w) * (I * w)) • ξ
        = -(L.map (algebraMap ℝ ℂ) *ᵥ (cexp (I * w * t) • ξ))
          + crossProduct ((cexp (I * w * t) * (I * w)) • ξ) (fun i => algebraMap ℝ ℂ (c i))
      ↔ modeMatrix L c w *ᵥ ξ = 0 := by
    intro ξ t
    have e : (cexp (I * w * t) * (I * w) * (I * w)) • ξ
        - (-(L.map (algebraMap ℝ ℂ) *ᵥ (cexp (I * w * t) • ξ))
          + crossProduct ((cexp (I * w * t) * (I * w)) • ξ) (fun i => algebraMap ℝ ℂ (c i)))
        = cexp (I * w * t) • (modeMatrix L c w *ᵥ ξ) := by
      rw [modeMatrix_mulVec, mulVec_smul, map_smul, LinearMap.smul_apply]
      have h : cexp (I * w * t) * (I * w) * (I * w) = cexp (I * w * t) * -(w : ℂ) ^ 2 := by
        linear_combination (cexp (I * w * t) * (w : ℂ) ^ 2) * I_sq
      rw [h]
      module
    rw [← sub_eq_zero, e, smul_eq_zero]
    exact or_iff_right (Complex.exp_ne_zero _)
  rw [← ofReal_eq_zero, ← neg_eq_zero, ← det_modeMatrix hL, ← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨ξ, hξ, v, h⟩
    refine ⟨ξ, hξ, (key ξ 0).1 ?_⟩
    have ev : v = fun t : ℝ => (cexp (I * w * t) * (I * w)) • ξ :=
      funext fun t => (h.hasDerivAt_position t).unique ((d t).smul_const ξ)
    have h2 := h.hasDerivAt_velocity 0
    rw [ev] at h2
    exact (((d 0).mul_const (I * w)).smul_const ξ).unique h2
  · rintro ⟨ξ, hξ, h⟩
    refine ⟨ξ, hξ, fun t => (cexp (I * w * t) * (I * w)) • ξ, fun t => (d t).smul_const ξ,
      fun t => ?_⟩
    exact (((d t).mul_const (I * w)).smul_const ξ).congr_deriv ((key ξ t).2 h)

/-- **The invariance theorem of Brown and Gabrielse**: if `tr K = 0` and there are normal modes
of three frequencies with different squares, then `ω₁² + ω₂² + ω₃² = |c|²`, the square of the
free cyclotron frequency. -/
theorem brown_gabrielse (hL : L.IsSymm) (htr : L.trace = 0) {w : Fin 3 → ℝ}
    (hw : Function.Injective fun i => w i ^ 2)
    (h : ∀ i, ∃ ξ : Fin 3 → ℂ, ξ ≠ 0 ∧
      ∃ v, IsPenningMotion L c (fun t : ℝ => cexp (I * w i * t) • ξ) v) :
    w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = c ⬝ᵥ c := by
  have root := fun i => (exists_mode_iff hL (w i)).1 (h i)
  have ne : ∀ i j, i ≠ j → w i ^ 2 - w j ^ 2 ≠ 0 := fun i j hij =>
    sub_ne_zero.2 fun e => hij (hw e)
  have h0 := root 0
  have h1 := root 1
  have h2 := root 2
  unfold trapPolynomial at h0 h1 h2
  rw [htr, zero_add] at h0 h1 h2
  set x := w 0 ^ 2
  set y := w 1 ^ 2
  set z := w 2 ^ 2
  set T := c ⬝ᵥ c
  set B := (L 0 0 * L 1 1 - L 0 1 * L 1 0) + (L 0 0 * L 2 2 - L 0 2 * L 2 0)
      + (L 1 1 * L 2 2 - L 1 2 * L 2 1) + c ⬝ᵥ (L *ᵥ c)
  have q1 : x ^ 2 + x * y + y ^ 2 - T * (x + y) + B = 0 := by
    refine mul_left_cancel₀ (ne 0 1 (by decide)) ?_
    rw [mul_zero]
    linear_combination h0 - h1
  have q2 : x ^ 2 + x * z + z ^ 2 - T * (x + z) + B = 0 := by
    refine mul_left_cancel₀ (ne 0 2 (by decide)) ?_
    rw [mul_zero]
    linear_combination h0 - h2
  have q3 : x + y + z - T = 0 := by
    refine mul_left_cancel₀ (ne 1 2 (by decide)) ?_
    rw [mul_zero]
    linear_combination q1 - q2
  linarith

end PhysicsMath.AtomicPhysics.IonTraps
