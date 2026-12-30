module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Expectations

/-!
# A jump process with small jumps follows a differential equation

Let a jump process with finitely many states have an observable `X` with values in a Euclidean
space. Its **drift** `F̂(i) = ∑ⱼ rᵢⱼ (Xⱼ - Xᵢ)` is the mean change per time, its **dispersion**
`D(i) = ∑ⱼ rᵢⱼ |Xⱼ - Xᵢ|²` the mean square change per time. If `F̂` is close to `F ∘ X`, the
dispersion is small and `X` starts close to `x(0)`, then `X` stays close to the solution of
`x' = F(x)` in mean square (Kurtz). No measure on paths is needed: the mean square distance obeys a
differential inequality by the master equation.

## Physical assumptions
The system is a Markov jump process with rates that do not depend on time
(`StochasticThermodynamics/Postulates.lean`).

## Main definitions
- `drift`, `dispersion`

## Main results
- `meanSquare_error_le`: `E|X - x(t)|² ≤ (E|X - x(0)|² + t (ε² + η)) e^{(2L+1) t}`
- `meanSquare_error_le_div`: if drift, dispersion and initial error are of order `1/V`, so is the
  error on a finite time interval
- `probability_error_le`: the probability of a deviation of at least `δ` (Chebyshev)

Not covered: bounds on the largest deviation during a time interval, infinitely many states.

## References
- T. G. Kurtz, *Solutions of ordinary differential equations as limits of pure jump Markov
  processes*, J. Appl. Probab. **7**, 49 (1970)
-/

@[expose] public section

open Finset Set Real
open scoped RealInnerProductSpace
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.PopulationProcesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {r : ι → ι → ℝ} {p : ℝ → ι → ℝ} {X : ι → E} {F : E → E} {x : ℝ → E}
  {T L ε η t δ : ℝ}

/-- The **drift** of the observable `X` in the state `i`: its mean change per time. -/
def drift (r : ι → ι → ℝ) (X : ι → E) (i : ι) : E := ∑ j, r i j • (X j - X i)

/-- The **dispersion** of the observable `X` in the state `i`: its mean square change per time. -/
def dispersion (r : ι → ι → ℝ) (X : ι → E) (i : ι) : ℝ := ∑ j, r i j * ‖X j - X i‖ ^ 2

omit [DecidableEq ι] [InnerProductSpace ℝ E] in
theorem dispersion_nonneg (hr : IsRateMatrix r) (X : ι → E) (i : ι) : 0 ≤ dispersion r X i :=
  sum_nonneg fun j _ => by
    rcases eq_or_ne i j with rfl | hij
    · simp
    · exact mul_nonneg (hr i j hij) (sq_nonneg _)

omit [DecidableEq ι] in
/-- The mean square distance changes by the drift towards or away from `y`, and the
dispersion. -/
private theorem sum_mul_normSq_sub (r : ι → ι → ℝ) (X : ι → E) (y : E) (i : ι) :
    ∑ j, r i j * (‖X j - y‖ ^ 2 - ‖X i - y‖ ^ 2)
      = 2 * ⟪X i - y, drift r X i⟫ + dispersion r X i := by
  rw [drift, dispersion, inner_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : X j - y = (X i - y) + (X j - X i) := by abel
  rw [h, norm_add_sq_real, inner_smul_right]
  ring

/-- **The mean square error of the law of large numbers**: if the drift differs from `F ∘ X` by at
most `ε`, the dispersion is at most `η` and `F` satisfies a one-sided Lipschitz condition with the
constant `L` towards the solution `x` of `x' = F x`, then
`E|X - x(t)|² ≤ (E|X - x(0)|² + t (ε² + η)) e^{(2L+1) t}`. -/
theorem meanSquare_error_le (hr : IsRateMatrix r)
    (h : SolvesMasterEquation (fun _ => r) p (Icc 0 T)) (h0 : IsDistribution (p 0))
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t)
    (hdrift : ∀ i, ‖drift r X i - F (X i)‖ ≤ ε) (hdisp : ∀ i, dispersion r X i ≤ η)
    (hL : ∀ t ∈ Icc 0 T, ∀ i, ⟪X i - x t, F (X i) - F (x t)⟫ ≤ L * ‖X i - x t‖ ^ 2)
    (hL0 : 0 ≤ 2 * L + 1) (ht : t ∈ Icc 0 T) :
    ∑ i, p t i * ‖X i - x t‖ ^ 2
      ≤ (∑ i, p 0 i * ‖X i - x 0‖ ^ 2 + t * (ε ^ 2 + η)) * exp ((2 * L + 1) * t) := by
  set K : ℝ := 2 * L + 1 with hK
  set b : ℝ := ε ^ 2 + η with hb
  set u : ℝ → ℝ := fun s => ∑ i, p s i * ‖X i - x s‖ ^ 2 with hu
  have hdist : ∀ s ∈ Icc 0 T, IsDistribution (p s) := fun s hs =>
    isDistribution_of_solves (r := fun _ => r) (fun _ _ => continuousOn_const) (fun _ _ => hr) h
      h0 s hs
  have hb0 : 0 ≤ b := by
    obtain ⟨i, -, -⟩ := exists_ne_zero_of_sum_ne_zero
      (h0.sum_eq_one.symm ▸ one_ne_zero : ∑ i, p 0 i ≠ 0)
    exact add_nonneg (sq_nonneg _) ((dispersion_nonneg hr X i).trans (hdisp i))
  -- the rate of change of the mean square error
  set u' : ℝ → ℝ := fun s => ∑ i, p s i
    * (2 * ⟪X i - x s, drift r X i - F (x s)⟫ + dispersion r X i) with hu'
  have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (u' s) (Icc 0 T) s := fun s hs => by
    have hsq : ∀ i, HasDerivWithinAt (fun v => ‖X i - x v‖ ^ 2)
        (2 * ⟪X i - x s, -F (x s)⟫) (Icc 0 T) s := fun i =>
      ((hx s hs).const_sub (X i)).norm_sq
    refine (HasDerivWithinAt.fun_sum fun i _ => (h s hs i).mul (hsq i)).congr_deriv ?_
    rw [sum_add_distrib, sum_masterRHS_mul_eq]
    have hflux : ∀ i, ∑ j, flux r (p s) i j * (‖X j - x s‖ ^ 2 - ‖X i - x s‖ ^ 2)
        = p s i * (2 * ⟪X i - x s, drift r X i⟫ + dispersion r X i) := fun i => by
      rw [← sum_mul_normSq_sub, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold flux
      split_ifs with hij
      · simp [hij]
      · rw [mul_assoc]
    rw [sum_congr rfl fun i _ => hflux i, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sub_right, inner_neg_right]
    ring
  have hbound : ∀ s ∈ Icc 0 T, u' s ≤ K * u s + b := fun s hs => by
    have hterm : ∀ i, 2 * ⟪X i - x s, drift r X i - F (x s)⟫ + dispersion r X i
        ≤ K * ‖X i - x s‖ ^ 2 + b := fun i => by
      have h1 : ⟪X i - x s, drift r X i - F (X i)⟫ ≤ ‖X i - x s‖ * ε :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hdrift i) (norm_nonneg _))
      have h2 := hL s hs i
      have h3 : drift r X i - F (x s) = (drift r X i - F (X i)) + (F (X i) - F (x s)) := by abel
      have h4 := two_mul_le_add_sq ‖X i - x s‖ ε
      have h5 := hdisp i
      rw [h3, inner_add_right, hK, hb]
      linarith
    refine (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hterm i) ((hdist s hs).nonneg i)).trans_eq ?_
    simp only [mul_add, sum_add_distrib, ← sum_mul, (hdist s hs).sum_eq_one, one_mul, hu, mul_sum]
    exact congrArg (· + b) (sum_congr rfl fun i _ => by ring)
  -- Grönwall
  set w : ℝ → ℝ := fun s => exp (-K * s) * u s - b * s with hw
  have hdw : ∀ s ∈ Icc 0 T, HasDerivWithinAt w
      (exp (-K * s) * (u' s - K * u s) - b) (Icc 0 T) s := fun s hs => by
    have he : HasDerivAt (fun s => exp (-K * s)) (exp (-K * s) * -K) s := by
      simpa using ((hasDerivAt_id s).const_mul (-K)).exp
    refine ((he.hasDerivWithinAt.mul (hd s hs)).sub
      ((hasDerivAt_id s).const_mul b).hasDerivWithinAt).congr_deriv ?_
    ring
  have hanti : AntitoneOn w (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs => (hdw s hs).continuousWithinAt)
      (fun s hs => (hdw s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    have hs' := interior_subset hs
    have h1 : exp (-K * s) ≤ 1 := exp_le_one_iff.2 <| by
      rw [neg_mul, neg_nonpos]
      exact mul_nonneg hL0 hs'.1
    have h2 : exp (-K * s) * (u' s - K * u s) ≤ exp (-K * s) * b :=
      mul_le_mul_of_nonneg_left (by linarith [hbound s hs']) (exp_pos _).le
    have h3 := mul_le_of_le_one_left hb0 h1
    linarith
  have key := hanti (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only [hw, mul_zero, exp_zero, one_mul, sub_zero] at key
  have h1 : exp (-K * t) * u t ≤ u 0 + t * b := by
    rw [mul_comm t]
    linarith
  rwa [neg_mul, exp_neg, inv_mul_eq_div, div_le_iff₀ (exp_pos _)] at h1

/-- **Errors of order `1/V` stay of order `1/V`**: if for `V ≥ 1` the drift differs from `F ∘ X`
by at most `C₁/V`, the dispersion is at most `C₂/V` and the mean square error is at most `C₀/V` at
the start, then it is at most `(C₀ + T (C₁² + C₂)) e^{(2L+1) T} / V` on `[0, T]`. -/
theorem meanSquare_error_le_div (hr : IsRateMatrix r)
    (h : SolvesMasterEquation (fun _ => r) p (Icc 0 T)) (h0 : IsDistribution (p 0))
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t) {C₀ C₁ C₂ V : ℝ} (hV : 1 ≤ V)
    (hdrift : ∀ i, ‖drift r X i - F (X i)‖ ≤ C₁ / V) (hdisp : ∀ i, dispersion r X i ≤ C₂ / V)
    (hinit : ∑ i, p 0 i * ‖X i - x 0‖ ^ 2 ≤ C₀ / V)
    (hL : ∀ t ∈ Icc 0 T, ∀ i, ⟪X i - x t, F (X i) - F (x t)⟫ ≤ L * ‖X i - x t‖ ^ 2)
    (hL0 : 0 ≤ 2 * L + 1) (ht : t ∈ Icc 0 T) :
    ∑ i, p t i * ‖X i - x t‖ ^ 2 ≤ (C₀ + T * (C₁ ^ 2 + C₂)) * exp ((2 * L + 1) * T) / V := by
  have hV0 : 0 < V := one_pos.trans_le hV
  have hη : 0 ≤ C₂ / V := by
    obtain ⟨i, -, -⟩ := exists_ne_zero_of_sum_ne_zero
      (h0.sum_eq_one.symm ▸ one_ne_zero : ∑ i, p 0 i ≠ 0)
    exact (dispersion_nonneg hr X i).trans (hdisp i)
  have hsum : (C₁ / V) ^ 2 + C₂ / V ≤ (C₁ ^ 2 + C₂) / V := by
    rw [add_div, div_pow]
    exact add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) hV0 (le_self_pow₀ hV two_ne_zero))
      le_rfl
  have hb : 0 ≤ (C₁ / V) ^ 2 + C₂ / V := add_nonneg (sq_nonneg _) hη
  have htot : ∑ i, p 0 i * ‖X i - x 0‖ ^ 2 + t * ((C₁ / V) ^ 2 + C₂ / V)
      ≤ (C₀ + T * (C₁ ^ 2 + C₂)) / V := by
    rw [add_div, mul_div_assoc]
    exact add_le_add hinit (mul_le_mul ht.2 hsum hb (ht.1.trans ht.2))
  have h00 : 0 ≤ ∑ i, p 0 i * ‖X i - x 0‖ ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (h0.nonneg i) (sq_nonneg _)
  refine (meanSquare_error_le hr h h0 hx hdrift hdisp hL hL0 ht).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul htot (exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hL0)) (exp_pos _).le
    ((add_nonneg h00 (mul_nonneg ht.1 hb)).trans htot)

omit [DecidableEq ι] [InnerProductSpace ℝ E] in
/-- **Chebyshev**: the probability that the observable differs from `y` by at least `δ` is at most
the mean square distance divided by `δ²`. -/
theorem probability_error_le {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (X : ι → E) (y : E) (hδ : 0 < δ) :
    ∑ i with δ ≤ ‖X i - y‖, q i ≤ (∑ i, q i * ‖X i - y‖ ^ 2) / δ ^ 2 := by
  rw [le_div_iff₀ (pow_pos hδ 2), sum_mul]
  refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hδ.le (mem_filter.1 hi).2 2) (hq i)).trans ?_
  exact sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hq i) (sq_nonneg _)

end PhysicsMath.StatisticalMechanics.PopulationProcesses
