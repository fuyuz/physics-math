module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import PhysicsMath.Mathematics.DampedModes
public import PhysicsMath.Mathematics.LinearODEUnique

/-!
# Modes of `x' = M x` with a real `2 × 2` matrix

The growth rates are the roots of `λ² - (tr M) λ + det M`. With the discriminant
`disc = (tr M)² - 4 det M` the solutions oscillate for `disc < 0`, do not for `disc > 0`, and at
`disc = 0` two rates merge. Pure analysis and algebra; no physical assumption is used.

## Main definitions
- `planeDisc M`, `traceShift M = M - (tr M / 2) 1`

## Main results
- `traceShift_mulVec_mulVec`: `(M - tr M/2)² = (disc/4) 1`
- `hasDerivAt_oscillating`, `hasDerivAt_hyperbolic`, `hasDerivAt_critical`: the solutions
- `exists_mode_iff`: `M v = λ v` with `v ≠ 0` iff `λ² - (tr M) λ + det M = 0`
- `exists_nonreal_rate_iff`: there is a non-real growth rate iff `disc < 0`
- `eigenvector_unique_of_planeDisc_eq_zero`: at `disc = 0` with `M ≠ (tr M/2) 1` there is one
  eigenvector only
- `forall_rate_re_neg_iff`: all growth rates have a negative real part iff `tr M < 0 < det M`
-/

@[expose] public section

open Real Matrix Complex

namespace PhysicsMath.Mathematics

variable {M : Matrix (Fin 2) (Fin 2) ℝ}

/-- The discriminant `(tr M)² - 4 det M` of the characteristic polynomial. -/
def planeDisc (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M.trace ^ 2 - 4 * M.det

/-- The traceless part `M - (tr M / 2) 1`. -/
noncomputable def traceShift (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M - (M.trace / 2) • 1

/-- The discriminant in the entries of the matrix. -/
theorem planeDisc_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    planeDisc M = (M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0) := by
  rw [planeDisc, trace_fin_two, det_fin_two]
  ring

theorem mulVec_eq_traceShift (v : Fin 2 → ℝ) :
    M *ᵥ v = (M.trace / 2) • v + traceShift M *ᵥ v := by
  rw [traceShift, sub_mulVec, smul_mulVec, one_mulVec, add_sub_cancel]

/-- **Cayley–Hamilton**: `(M - tr M/2)² = disc/4`. -/
theorem traceShift_mulVec_mulVec (v : Fin 2 → ℝ) :
    traceShift M *ᵥ (traceShift M *ᵥ v) = (planeDisc M / 4) • v := by
  have h : traceShift M * traceShift M = (planeDisc M / 4) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [traceShift, planeDisc, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two,
        det_fin_two] <;> ring
  rw [mulVec_mulVec, h, smul_mulVec, one_mulVec]

/-- A solution `e^{γt} (f t • v + g t • N v)` with `N = traceShift M`. -/
private theorem hasDerivAt_combination {f g : ℝ → ℝ} {f' g' : ℝ} {t : ℝ} (v : Fin 2 → ℝ)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (h1 : f' = planeDisc M / 4 * g t)
    (h2 : g' = f t) :
    HasDerivAt (fun s => rexp (M.trace / 2 * s) • (f s • v + g s • (traceShift M *ᵥ v)))
      (M *ᵥ (rexp (M.trace / 2 * t) • (f t • v + g t • (traceShift M *ᵥ v)))) t := by
  have he : HasDerivAt (fun s => rexp (M.trace / 2 * s))
      (rexp (M.trace / 2 * t) * (M.trace / 2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (M.trace / 2)).exp
  have h := he.fun_smul ((hf.smul_const v).fun_add (hg.smul_const (traceShift M *ᵥ v)))
  refine h.congr_deriv ?_
  rw [mulVec_eq_traceShift (M := M), mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul,
    traceShift_mulVec_mulVec, h1, h2]
  module

/-- **Oscillating solutions**: for `ω ≠ 0` with `ω² = -disc/4`,
`e^{(tr M) t/2} (cos ωt v + sin ωt/ω (M - tr M/2) v)` solves `x' = M x`. -/
theorem hasDerivAt_oscillating {ω : ℝ} (hω : ω ≠ 0) (h : ω ^ 2 = -(planeDisc M / 4))
    (v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => rexp (M.trace / 2 * s)
        • (Real.cos (ω * s) • v + (Real.sin (ω * s) / ω) • (traceShift M *ᵥ v)))
      (M *ᵥ (rexp (M.trace / 2 * t)
        • (Real.cos (ω * t) • v + (Real.sin (ω * t) / ω) • (traceShift M *ᵥ v)))) t := by
  have hl : HasDerivAt (fun s => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  refine hasDerivAt_combination v hl.cos (hl.sin.div_const ω) ?_ (by field_simp)
  have hd : planeDisc M / 4 = -ω ^ 2 := by rw [h, neg_neg]
  rw [hd]
  field_simp

/-- **Solutions without oscillation**: for `κ ≠ 0` with `κ² = disc/4`. -/
theorem hasDerivAt_hyperbolic {κ : ℝ} (hκ : κ ≠ 0) (h : κ ^ 2 = planeDisc M / 4)
    (v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => rexp (M.trace / 2 * s)
        • (Real.cosh (κ * s) • v + (Real.sinh (κ * s) / κ) • (traceShift M *ᵥ v)))
      (M *ᵥ (rexp (M.trace / 2 * t)
        • (Real.cosh (κ * t) • v + (Real.sinh (κ * t) / κ) • (traceShift M *ᵥ v)))) t := by
  have hl : HasDerivAt (fun s => κ * s) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  refine hasDerivAt_combination v hl.cosh (hl.sinh.div_const κ) ?_ (by field_simp)
  rw [← h]
  field_simp

/-- **Solutions at the coalescence** `disc = 0`: `e^{(tr M) t/2} (v + t (M - tr M/2) v)`. -/
theorem hasDerivAt_critical (h : planeDisc M = 0) (v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => rexp (M.trace / 2 * s) • (v + s • (traceShift M *ᵥ v)))
      (M *ᵥ (rexp (M.trace / 2 * t) • (v + t • (traceShift M *ᵥ v)))) t := by
  have h' := hasDerivAt_combination (M := M) (f := fun _ => 1) (g := id) (f' := 0) (g' := 1)
    (t := t) v (hasDerivAt_const _ _) (hasDerivAt_id _) (by rw [h]; ring) rfl
  simpa only [one_smul, id] using h'

/-- Solutions of `x' = M x` are determined by the initial value. -/
theorem eq_of_hasDerivAt_mulVec {x y : ℝ → Fin 2 → ℝ} (hx : ∀ t, HasDerivAt x (M *ᵥ x t) t)
    (hy : ∀ t, HasDerivAt y (M *ᵥ y t) t) (h0 : x 0 = y 0) : x = y :=
  eq_of_hasDerivAt_linear (A := fun _ => LinearMap.toContinuousLinearMap M.mulVecLin)
    continuous_const (by simpa using hx) (by simpa using hy) h0

/-- **Modes**: there is a complex vector `v ≠ 0` with `M v = λ v` if and only if
`λ² - (tr M) λ + det M = 0`. -/
theorem exists_mode_iff (lam : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M.map ofReal *ᵥ v = lam • v)
      ↔ lam ^ 2 - M.trace * lam + M.det = 0 := by
  have hdet : (M.map ofReal - scalar (Fin 2) lam).det = lam ^ 2 - M.trace * lam + M.det := by
    simp only [det_fin_two, trace_fin_two, Matrix.sub_apply, map_apply, scalar_apply,
      diagonal_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, diagonal_apply_ne, one_ne_zero,
      sub_zero, ofReal_add, ofReal_sub, ofReal_mul]
    ring
  have h : ∀ v : Fin 2 → ℂ, M.map ofReal *ᵥ v = lam • v
      ↔ (M.map ofReal - scalar (Fin 2) lam) *ᵥ v = 0 := fun v => by
    rw [sub_mulVec, sub_eq_zero, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
  simp only [h]
  rw [exists_mulVec_eq_zero_iff, hdet]

/-- For a growth rate `λ` with eigenvector `v`, the mode `e^{λt} v` solves `x' = M x`. -/
theorem hasDerivAt_mode {lam : ℂ} {v : Fin 2 → ℂ} (hv : M.map ofReal *ᵥ v = lam • v) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (lam * s) • v)
      (M.map ofReal *ᵥ (cexp (lam * t) • v)) t := by
  have h : HasDerivAt (fun s : ℝ => cexp (lam * s)) (cexp (lam * t) * lam) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp).const_mul lam).cexp
  refine (h.smul_const v).congr_deriv ?_
  rw [mulVec_smul, hv, smul_smul]

/-- The real and imaginary parts of the characteristic equation. -/
private theorem rate_parts {τ d : ℝ} {z : ℂ} (h : z ^ 2 - τ * z + d = 0) :
    (z.re - τ / 2) ^ 2 - z.im ^ 2 = (τ ^ 2 - 4 * d) / 4 ∧ z.im * (2 * z.re - τ) = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [sq, add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_re, add_im, sub_im, mul_im,
    zero_im] at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- **Oscillation**: some growth rate is not real if and only if `disc < 0`. -/
theorem exists_nonreal_rate_iff :
    (∃ lam : ℂ, lam ^ 2 - M.trace * lam + M.det = 0 ∧ lam.im ≠ 0) ↔ planeDisc M < 0 := by
  constructor
  · rintro ⟨z, hz, him⟩
    obtain ⟨h1, h2⟩ := rate_parts hz
    have h3 : z.re - M.trace / 2 = 0 := by
      have := (mul_eq_zero.1 h2).resolve_left him
      linarith
    have h4 : 0 < z.im ^ 2 := by positivity
    rw [h3] at h1
    unfold planeDisc
    linarith
  · intro h
    have hr : 0 < -planeDisc M / 4 := by linarith
    refine ⟨⟨M.trace / 2, √(-planeDisc M / 4)⟩, ?_, (Real.sqrt_pos.2 hr).ne'⟩
    have hs := Real.sq_sqrt hr.le
    unfold planeDisc at hs ⊢
    apply Complex.ext
    · simp only [sq (⟨_, _⟩ : ℂ), add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_re]
      linear_combination -hs
    · simp only [sq (⟨_, _⟩ : ℂ), add_im, sub_im, mul_im, ofReal_re, ofReal_im, zero_im]
      ring

/-- At `disc = 0` every real eigenvalue is `tr M / 2`. -/
theorem traceShift_mulVec_eq_zero_of_eigenvector (h : planeDisc M = 0) {lam : ℝ}
    {v : Fin 2 → ℝ} (hv0 : v ≠ 0) (hv : M *ᵥ v = lam • v) : traceShift M *ᵥ v = 0 := by
  have h1 : traceShift M *ᵥ v = (lam - M.trace / 2) • v := by
    rw [traceShift, sub_mulVec, smul_mulVec, one_mulVec, hv, sub_smul]
  have h2 := traceShift_mulVec_mulVec (M := M) v
  rw [h1, mulVec_smul, h1, h, smul_smul, zero_div, zero_smul] at h2
  rw [h1, mul_self_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv0), zero_smul]

/-- **Coalescence**: at `disc = 0`, if `M` is not a multiple of `1`, all eigenvectors are
proportional, so `M` has no basis of eigenvectors. -/
theorem eigenvector_unique_of_planeDisc_eq_zero (h : planeDisc M = 0) (hM : traceShift M ≠ 0)
    {lam mu : ℝ} {v w : Fin 2 → ℝ} (hv0 : v ≠ 0) (hv' : M *ᵥ v = lam • v) (hw0 : w ≠ 0)
    (hw' : M *ᵥ w = mu • w) : ∃ c : ℝ, w = c • v := by
  have hv := traceShift_mulVec_eq_zero_of_eigenvector h hv0 hv'
  have hw := traceShift_mulVec_eq_zero_of_eigenvector h hw0 hw'
  have hdet : v 0 * w 1 - v 1 * w 0 = 0 := by
    by_contra hne
    refine hM ?_
    have key : ∀ i, traceShift M i 0 * v 0 + traceShift M i 1 * v 1 = 0
        ∧ traceShift M i 0 * w 0 + traceShift M i 1 * w 1 = 0 := by
      intro i
      have a := congrFun hv i
      have b := congrFun hw i
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at a b
      exact ⟨a, b⟩
    ext i j
    obtain ⟨a, b⟩ := key i
    refine (mul_eq_zero.1 (?_ : traceShift M i j * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hne
    fin_cases j
    · simp only [Fin.zero_eta]
      linear_combination w 1 * a - v 1 * b
    · simp only [Fin.mk_one]
      linear_combination v 0 * b - w 0 * a
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hv0 (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
  rcases hv' with h0 | h1
  · refine ⟨w 0 / v 0, funext fun i => ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul] <;> field_simp
    linear_combination hdet
  · refine ⟨w 1 / v 1, funext fun i => ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul] <;> field_simp
    linear_combination -hdet

/-- **Stability**: every growth rate has a negative real part if and only if `tr M < 0` and
`0 < det M`. -/
theorem forall_rate_re_neg_iff :
    (∀ lam : ℂ, lam ^ 2 - M.trace * lam + M.det = 0 → lam.re < 0) ↔ M.trace < 0 ∧ 0 < M.det := by
  have key : M.trace < 0 → ((∀ lam : ℂ, lam ^ 2 - M.trace * lam + M.det = 0 → lam.re < 0)
      ↔ 0 < M.det) := by
    intro ht
    have h := forall_root_re_neg_iff_of_complex (a := -M.trace) (neg_pos.2 ht) (M.det : ℂ)
    simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg, ofReal_im, ofReal_re, neg_sq, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    rw [h, mul_pos_iff_of_pos_left (sq_pos_of_neg ht)]
  constructor
  · intro h
    have ht : M.trace < 0 := by
      obtain ⟨z, hz⟩ := exists_root_of_damped (-M.trace) (M.det : ℂ)
      simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at hz
      have h2 : ((M.trace : ℂ) - z) ^ 2 - M.trace * (M.trace - z) + M.det = 0 := by
        linear_combination hz
      have a := h z hz
      have b := h _ h2
      rw [sub_re, ofReal_re] at b
      linarith
    exact ⟨ht, (key ht).1 h⟩
  · rintro ⟨ht, hd⟩
    exact (key ht).2 hd

end PhysicsMath.Mathematics
