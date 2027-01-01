module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Growth of a norm from its first two derivatives and a conserved energy

Let `I` be the square of a norm along a motion, `J = I'`, and `J' = 2K - 2U`, where `K ≥ 0` is a
kinetic and `U` a potential energy with `K + U = E` constant and `J² ≤ 4 I K` (Cauchy–Schwarz). If
`U ≥ 0` then `√I` grows at most linearly. If `E ≤ 0` then `log I` is convex, and `I` grows at least
exponentially once `J > 0`. Pure analysis; no physical assumption is used.

## Main results
- `sqrt_le_of_nonneg_potential`
- `mul_exp_le_of_nonpos_energy`
- `add_mul_sq_le_of_nonpos_energy`
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Mathematics

variable {I J K U : ℝ → ℝ} {E Γ τ t : ℝ}

/-- **At most linear growth**: with a nonnegative potential energy `√I(t) ≤ √I(0) + √E t`. -/
theorem sqrt_le_of_nonneg_potential (hI : ∀ t, HasDerivAt I (J t) t) (hI0 : ∀ t, 0 ≤ I t)
    (hK : ∀ t, 0 ≤ K t) (hU : ∀ t, 0 ≤ U t) (hE : ∀ t, K t + U t = E)
    (hJ : ∀ t, J t ^ 2 ≤ 4 * I t * K t) (ht : 0 ≤ t) : √(I t) ≤ √(I 0) + √E * t := by
  have hE0 : 0 ≤ E := (add_nonneg (hK 0) (hU 0)).trans_eq (hE 0)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε ^ 2 with hδ
  have hpos : ∀ s, 0 < I s + δ := fun s => add_pos_of_nonneg_of_pos (hI0 s) (pow_pos hε 2)
  have hd : ∀ s, HasDerivAt (fun s => √(I s + δ) - √E * s) (J s / (2 * √(I s + δ)) - √E) s :=
    fun s => (((hI s).add_const δ).sqrt (hpos s).ne').sub
      (((hasDerivAt_id' s).const_mul (√E)).congr_deriv (mul_one _))
  have hanti : Antitone fun s => √(I s + δ) - √E * s := by
    refine antitone_of_hasDerivAt_nonpos hd fun s => sub_nonpos.2 ?_
    have hs : 0 < √(I s + δ) := sqrt_pos.2 (hpos s)
    rw [div_le_iff₀ (mul_pos two_pos hs)]
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, mul_pow, sq_sqrt hE0, sq_sqrt (hpos s).le]
    have h1 : K s ≤ E := (le_add_of_nonneg_right (hU s)).trans_eq (hE s)
    have h2 : I s * K s ≤ (I s + δ) * E :=
      mul_le_mul (le_add_of_nonneg_right (sq_nonneg _)) h1 (hK s) (hpos s).le
    linear_combination hJ s + 4 * h2
  have h := hanti ht
  simp only [mul_zero, sub_zero] at h
  have h1 : √(I t) ≤ √(I t + δ) := sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : √(I 0 + δ) ≤ √(I 0) + ε := by
    rw [sqrt_le_left (add_nonneg (sqrt_nonneg _) hε.le)]
    have := mul_nonneg (sqrt_nonneg (I 0)) hε.le
    linear_combination 2 * this - sq_sqrt (hI0 0)
  linarith

/-- **At least exponential growth**: if the total energy is not positive and `I'(τ) ≥ 2Γ I(τ) ≥ 0`
with `I(τ) > 0`, then `I(t) ≥ I(τ) e^{2Γ(t - τ)}` afterwards. -/
theorem mul_exp_le_of_nonpos_energy (hI : ∀ t, HasDerivAt I (J t) t)
    (hJ' : ∀ t, HasDerivAt J (2 * K t - 2 * U t) t) (hK : ∀ t, 0 ≤ K t)
    (hE : ∀ t, K t + U t = E) (hE0 : E ≤ 0) (hJ : ∀ t, J t ^ 2 ≤ 4 * I t * K t)
    (hΓ : 0 ≤ Γ) (hτ : 0 < I τ) (hτJ : 2 * Γ * I τ ≤ J τ) (ht : τ ≤ t) :
    I τ * exp (2 * Γ * (t - τ)) ≤ I t := by
  have hJ4 : ∀ s, 4 * K s ≤ 2 * K s - 2 * U s := fun s => by linarith [hE s]
  have hJm : Monotone J :=
    monotone_of_hasDerivAt_nonneg hJ' fun s => (mul_nonneg (by norm_num) (hK s)).trans (hJ4 s)
  have hJ0 : ∀ s, τ ≤ s → 0 ≤ J s := fun s hs =>
    ((mul_nonneg (mul_nonneg two_pos.le hΓ) hτ.le).trans hτJ).trans (hJm hs)
  have hIm : MonotoneOn I (Ici τ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := J) (convex_Ici τ)
      (fun s _ => (hI s).continuousAt.continuousWithinAt)
      (fun s _ => (hI s).hasDerivWithinAt) fun s hs => hJ0 s ?_
    rw [interior_Ici] at hs
    exact le_of_lt hs
  have hpos : ∀ s, τ ≤ s → 0 < I s := fun s hs => hτ.trans_le (hIm self_mem_Ici hs hs)
  -- `J / I` does not decrease
  have hq : MonotoneOn (fun s => J s / I s) (Ici τ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici τ)
      (f' := fun s => ((2 * K s - 2 * U s) * I s - J s * J s) / I s ^ 2)
      (fun s hs => ((hJ' s).continuousAt.div (hI s).continuousAt
        (hpos s hs).ne').continuousWithinAt)
      (fun s hs => ?_) fun s hs => ?_
    · exact ((hJ' s).div (hI s) (hpos s (interior_subset hs)).ne').hasDerivWithinAt
    · have h0 := hpos s (interior_subset hs)
      refine div_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
      have := mul_le_mul_of_nonneg_right (hJ4 s) h0.le
      linear_combination hJ s + this
  have hlog : MonotoneOn (fun s => log (I s) - 2 * Γ * s) (Ici τ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici τ)
      (f' := fun s => J s / I s - 2 * Γ)
      (fun s hs => (((hI s).continuousAt.log (hpos s hs).ne').sub
        (continuous_const.mul continuous_id).continuousAt).continuousWithinAt)
      (fun s hs => ?_) fun s hs => sub_nonneg.2 ?_
    · exact (((hI s).log (hpos s (interior_subset hs)).ne').sub
        (((hasDerivAt_id' s).const_mul (2 * Γ)).congr_deriv (mul_one _))).hasDerivWithinAt
    · have hs' : τ ≤ s := interior_subset hs
      exact ((le_div_iff₀ hτ).2 hτJ).trans (hq self_mem_Ici hs' hs')
  have h := hlog self_mem_Ici ht ht
  rw [← log_le_log_iff (mul_pos hτ (exp_pos _)) (hpos t ht), log_mul hτ.ne' (exp_pos _).ne',
    log_exp]
  linear_combination h

/-- With a total energy `E ≤ 0` and a start at rest, `I(t) ≥ I(0) - E t²`. -/
theorem add_mul_sq_le_of_nonpos_energy (hI : ∀ t, HasDerivAt I (J t) t)
    (hJ' : ∀ t, HasDerivAt J (2 * K t - 2 * U t) t) (hK : ∀ t, 0 ≤ K t)
    (hE : ∀ t, K t + U t = E) (h0 : 0 ≤ J 0) (ht : 0 ≤ t) :
    I 0 - E * t ^ 2 ≤ I t ∧ -(2 * E) * t ≤ J t := by
  have hJm : Monotone fun s => J s - -(2 * E) * s := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun s => 2 * K s - 2 * U s - -(2 * E))
      (fun s => (hJ' s).sub (((hasDerivAt_id' s).const_mul _).congr_deriv (mul_one _)))
      fun s => ?_
    show (0 : ℝ) ≤ 2 * K s - 2 * U s - -(2 * E)
    linarith [hE s, hK s]
  have hJt : ∀ s, 0 ≤ s → -(2 * E) * s ≤ J s := by
    intro s hs
    have h := hJm hs
    simp only [mul_zero, sub_zero] at h
    linarith
  have hIm : MonotoneOn (fun s => I s + E * s ^ 2) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun s => J s + E * (2 * s))
      (fun s _ => ((hI s).continuousAt.add
        (continuous_const.mul (continuous_id.pow 2)).continuousAt).continuousWithinAt)
      (fun s _ => ?_) fun s hs => ?_
    · refine ((hI s).add (((hasDerivAt_pow 2 s).const_mul E).congr_deriv ?_)).hasDerivWithinAt
      push_cast
      ring
    · rw [interior_Ici] at hs
      linear_combination hJt s (le_of_lt hs)
  have h := hIm self_mem_Ici ht ht
  exact ⟨by linear_combination h, hJt t ht⟩

end PhysicsMath.Mathematics
