module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The energy estimate for `e'' + L e = τ`

A solution of an oscillator equation with a small right-hand side that starts at rest stays small.
Pure analysis; no physical assumption is used.

## Main results
- `sqrt_energy_le`: `√(‖e'‖² + ⟪e, L e⟫) ≤ δ t` if `‖e'' + L e‖ ≤ δ`, `L` is symmetric and
  nonnegative, and `e` and `e'` vanish at `t = 0`
- `norm_le_of_energy_estimate`: then `‖e t‖ ≤ δ t² / 2`
- `exists_oscillator_solution`: `e'' + L e = 0` has a solution for all initial data
-/

@[expose] public section

open Set
open scoped InnerProductSpace Topology

namespace PhysicsMath.Mathematics

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : V →L[ℝ] V} {e e' e'' : ℝ → V} {δ T : ℝ}

/-- **Energy estimate**: the energy norm of the solution of `e'' + L e = τ`, `‖τ‖ ≤ δ`, with
vanishing initial data grows at most like `δ t`. -/
theorem sqrt_energy_le (hsym : ∀ x y, ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ) (hpos : ∀ x, 0 ≤ ⟪x, L x⟫_ℝ)
    (he : ∀ t, HasDerivAt e (e' t) t) (he' : ∀ t, HasDerivAt e' (e'' t) t)
    (hτ : ∀ t ∈ Icc 0 T, ‖e'' t + L (e t)‖ ≤ δ) (h0 : e 0 = 0) (h0' : e' 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    √(‖e' t‖ ^ 2 + ⟪e t, L (e t)⟫_ℝ) ≤ δ * t := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hτ 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  set E : ℝ → ℝ := fun s => ‖e' s‖ ^ 2 + ⟪e s, L (e s)⟫_ℝ with hE
  have hE0 : ∀ s, 0 ≤ E s := fun s => add_nonneg (sq_nonneg _) (hpos _)
  have hdE : ∀ s, HasDerivAt E (2 * ⟪e' s, e'' s + L (e s)⟫_ℝ) s := by
    intro s
    have h1 := (he' s).norm_sq
    have h2 := (he s).inner ℝ (L.hasFDerivAt.comp_hasDerivAt s (he s))
    have h := h1.add h2
    have eq : 2 * ⟪e' s, e'' s⟫_ℝ + (⟪e s, L (e' s)⟫_ℝ + ⟪e' s, L (e s)⟫_ℝ)
        = 2 * ⟪e' s, e'' s + L (e s)⟫_ℝ := by
      rw [inner_add_right, ← hsym (e s), real_inner_comm (e' s) (L (e s))]
      ring
    rw [← eq]
    exact h
  have key : ∀ ε > 0, √(E t + ε) ≤ √(E 0 + ε) + δ * t := by
    intro ε hε
    have hd : ∀ s, HasDerivAt (fun r => √(E r + ε) - δ * r)
        (2 * ⟪e' s, e'' s + L (e s)⟫_ℝ / (2 * √(E s + ε)) - δ) s := by
      intro s
      have h := (((hdE s).add_const ε).sqrt (by linarith [hE0 s])).sub
        ((hasDerivAt_id s).const_mul δ)
      rw [mul_one] at h
      exact h
    have hanti : AntitoneOn (fun r => √(E r + ε) - δ * r) (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).hasDerivWithinAt) fun s hs => ?_
      have hs' := interior_subset hs
      have hsq : 0 < √(E s + ε) := Real.sqrt_pos.2 (by linarith [hE0 s])
      rw [sub_nonpos, div_le_iff₀ (by positivity)]
      have h1 : ‖e' s‖ ≤ √(E s + ε) := by
        refine Real.le_sqrt_of_sq_le ?_
        have := hpos (e s)
        simp only [hE]
        linarith
      have h2 := (real_inner_le_norm (e' s) (e'' s + L (e s))).trans
        (mul_le_mul h1 (hτ s hs') (norm_nonneg _) (Real.sqrt_nonneg _))
      nlinarith
    have h := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    simp only [mul_zero, sub_zero] at h
    linarith
  have hz : E 0 = 0 := by simp [hE, h0, h0']
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h := key (η ^ 2) (by positivity)
  rw [hz, zero_add, Real.sqrt_sq hη.le] at h
  refine le_trans (Real.sqrt_le_sqrt ?_) (h.trans_eq (add_comm _ _))
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Under the assumptions of the energy estimate, `‖e t‖ ≤ δ t² / 2`. -/
theorem norm_le_of_energy_estimate (hsym : ∀ x y, ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, L x⟫_ℝ)
    (he : ∀ t, HasDerivAt e (e' t) t) (he' : ∀ t, HasDerivAt e' (e'' t) t)
    (hτ : ∀ t ∈ Icc 0 T, ‖e'' t + L (e t)‖ ≤ δ) (h0 : e 0 = 0) (h0' : e' 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖e t‖ ≤ δ * t ^ 2 / 2 := by
  have hv : ∀ s ∈ Icc 0 T, ‖e' s‖ ≤ δ * s := by
    intro s hs
    refine le_trans (Real.le_sqrt_of_sq_le ?_)
      (sqrt_energy_le hsym hpos he he' hτ h0 h0' hs)
    exact le_add_of_nonneg_right (hpos _)
  have hB : ∀ s, HasDerivAt (fun r => δ * r ^ 2 / 2) (δ * s) s := by
    intro s
    have h := ((hasDerivAt_pow 2 s).const_mul δ).div_const 2
    have eq : δ * (((2 : ℕ) : ℝ) * s ^ (2 - 1)) / 2 = δ * s := by
      push_cast
      ring
    rwa [eq] at h
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := T)
    (B := fun r => δ * r ^ 2 / 2) (B' := fun s => δ * s)
    (fun s _ => (he s).continuousAt.continuousWithinAt) (fun s _ => (he s).hasDerivWithinAt)
    (by simp [h0]) hB (fun s hs => hv s (Ico_subset_Icc_self hs)) ht

/-- In a Banach space the equation `e'' = -L e` has a solution for all initial data. -/
theorem exists_oscillator_solution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (L : V →L[ℝ] V) (x₀ v₀ : V) :
    ∃ e e' : ℝ → V, (∀ t, HasDerivAt e (e' t) t) ∧ (∀ t, HasDerivAt e' (-L (e t)) t)
      ∧ e 0 = x₀ ∧ e' 0 = v₀ := by
  let A : V × V →L[ℝ] V × V :=
    (ContinuousLinearMap.snd ℝ V V).prod (-(L.comp (ContinuousLinearMap.fst ℝ V V)))
  set y : ℝ → V × V := fun t => NormedSpace.exp (t • A) (x₀, v₀) with hy
  have h : ∀ t, HasDerivAt y (A (y t)) t := fun t =>
    (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t (x₀, v₀))
      |>.congr_deriv (by simp [hy])
  refine ⟨fun t => (y t).1, fun t => (y t).2, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · exact (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t (h t)
  · exact (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt t (h t)
  · simp [hy]
  · simp [hy]

end PhysicsMath.Mathematics
