module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Fisher information of finite distributions and the inequality of Cramér and Rao

A family of distributions `p θ` on a finite set is considered at one value of the parameter. Only
the distribution `p` and its derivative `dp` there enter; a term of the Fisher information with
`p x = 0` is zero, and `dp x = 0` there because `p · x` has a minimum. No physical assumption is
used.

## Main definitions
- `IsFisherTangent p dp`: a distribution together with the derivative of a family at a point
- `fisherInformation p dp`: `∑ x, dp x ^ 2 / p x`
- `outcomeMean p T`, `outcomeVariance p T`

## Main results
- `isFisherTangent_of_hasDerivAt`
- `IsFisherTangent.sq_sum_le`: `(d⟨T⟩/dθ)² ≤ Var T · I`, with equality as in
  `IsFisherTangent.sq_sum_eq_iff`
- `IsFisherTangent.inv_fisherInformation_le_variance`: `Var T ≥ 1/I` for an unbiased estimate
- `IsFisherTangent.fisherInformation_prod`, `IsFisherTangent.fisherInformation_pi`: additivity
- `IsFisherTangent.fisherInformation_push_le`: processing of the outcomes does not increase `I`
- `fisherInformation_mix_le`: convexity
- `inv_sum_fisherInformation_le_variance`: estimates of the parameter from independent systems
- `fisherInformation_smul`: change of the parameter

## References
- R. A. Fisher, *On the mathematical foundations of theoretical statistics*,
  Phil. Trans. R. Soc. Lond. A 222, 309 (1922)
- H. Cramér, *Mathematical Methods of Statistics* (Princeton University Press, 1946)
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A distribution `p` on a finite set together with a derivative `dp` of a family of
distributions through it. -/
structure IsFisherTangent (p dp : X → ℝ) : Prop where
  /-- Probabilities are not negative. -/
  nonneg : ∀ x, 0 ≤ p x
  /-- Probabilities add up to one. -/
  sum_eq_one : ∑ x, p x = 1
  /-- The total probability does not change. -/
  sum_deriv : ∑ x, dp x = 0
  /-- A vanishing probability is a minimum, so its derivative vanishes. -/
  deriv_eq_zero : ∀ x, p x = 0 → dp x = 0

/-- The **Fisher information** `∑ (∂p)²/p`; a term with `p = 0` is zero. -/
noncomputable def fisherInformation (p dp : X → ℝ) : ℝ := ∑ x, dp x ^ 2 / p x

/-- The mean value `∑ p x T x`. -/
def outcomeMean (p T : X → ℝ) : ℝ := ∑ x, p x * T x

/-- The variance `∑ p x (T x - ⟨T⟩)²`. -/
def outcomeVariance (p T : X → ℝ) : ℝ := ∑ x, p x * (T x - outcomeMean p T) ^ 2

/-- A differentiable family of distributions gives a tangent at each point of the parameter. -/
theorem isFisherTangent_of_hasDerivAt {p : ℝ → X → ℝ} {dp : X → ℝ} {θ : ℝ}
    (hpos : ∀ᶠ t in 𝓝 θ, ∀ x, 0 ≤ p t x) (hsum : ∀ᶠ t in 𝓝 θ, ∑ x, p t x = 1)
    (hd : ∀ x, HasDerivAt (fun t => p t x) (dp x) θ) : IsFisherTangent (p θ) dp where
  nonneg := hpos.self_of_nhds
  sum_eq_one := hsum.self_of_nhds
  sum_deriv := by
    have h1 := HasDerivAt.fun_sum (u := univ) fun x _ => hd x
    exact h1.unique ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq hsum)
  deriv_eq_zero x hx := by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (hd x)
    filter_upwards [hpos] with t ht
    rw [hx]
    exact ht x

theorem fisherInformation_nonneg {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (dp : X → ℝ) :
    0 ≤ fisherInformation p dp :=
  sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hp x)

/-- **Change of the parameter**: if the new parameter moves the old one with the speed `c`, the
information is multiplied by `c²`. -/
theorem fisherInformation_smul (p dp : X → ℝ) (c : ℝ) :
    fisherInformation p (fun x => c * dp x) = c ^ 2 * fisherInformation p dp := by
  simp only [fisherInformation, mul_sum, mul_pow, mul_div_assoc]

theorem outcomeVariance_nonneg {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (T : X → ℝ) :
    0 ≤ outcomeVariance p T :=
  sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)

/-- The Cauchy–Schwarz inequality `(∑ a)² ≤ (∑ w) ∑ a²/w`, where `a` vanishes with `w`. -/
theorem sq_sum_le_sum_mul_sum_sq_div {w a : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (ha : ∀ x, w x = 0 → a x = 0) : (∑ x, a x) ^ 2 ≤ (∑ x, w x) * ∑ x, a x ^ 2 / w x := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ => hw x)
    (fun x _ => div_nonneg (sq_nonneg _) (hw x)) fun x _ => ?_
  rcases eq_or_ne (w x) 0 with h | h
  · simp [ha x h]
  · rw [mul_div_cancel₀ _ h]

namespace IsFisherTangent

variable {p dp : X → ℝ} (h : IsFisherTangent p dp)
include h

/-- The derivative of the mean only depends on the deviations from the mean. -/
theorem sum_mul_sub (T : X → ℝ) (c : ℝ) : ∑ x, (T x - c) * dp x = ∑ x, T x * dp x := by
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, h.sum_deriv, mul_zero, sub_zero]

/-- **The inequality of Cramér and Rao**: `(d⟨T⟩/dθ)² ≤ Var T · I`. -/
theorem sq_sum_le (T : X → ℝ) :
    (∑ x, T x * dp x) ^ 2 ≤ outcomeVariance p T * fisherInformation p dp := by
  rw [← h.sum_mul_sub T (outcomeMean p T)]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun x _ => mul_nonneg (h.nonneg x) (sq_nonneg _))
    (fun x _ => div_nonneg (sq_nonneg _) (h.nonneg x)) fun x _ => le_of_eq ?_
  rcases eq_or_ne (p x) 0 with hx | hx
  · simp [h.deriv_eq_zero x hx, hx]
  · field_simp

/-- **Equality in the inequality of Cramér and Rao**, for a function that fluctuates: the
derivative of the distribution is a multiple of `(T - ⟨T⟩) p`. -/
theorem sq_sum_eq_iff {T : X → ℝ} (hV : 0 < outcomeVariance p T) :
    (∑ x, T x * dp x) ^ 2 = outcomeVariance p T * fisherInformation p dp
      ↔ ∃ c : ℝ, ∀ x, dp x = c * (T x - outcomeMean p T) * p x := by
  set m := outcomeMean p T with hm
  set V := outcomeVariance p T with hVdef
  have hS := h.sum_mul_sub T m
  have hVsum : ∑ x, p x * (T x - m) ^ 2 = V := rfl
  have key : ∀ c : ℝ, ∑ x, (dp x - c * (T x - m) * p x) ^ 2 / p x
      = fisherInformation p dp - 2 * c * (∑ x, T x * dp x) + c ^ 2 * V := by
    intro c
    rw [← hS, ← hVsum, fisherInformation, mul_sum, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases eq_or_ne (p x) 0 with hx | hx
    · simp [h.deriv_eq_zero x hx, hx]
    · field_simp
      ring
  constructor
  · intro heq
    refine ⟨(∑ x, T x * dp x) / V, fun x => ?_⟩
    have h0 : ∑ x, (dp x - (∑ x, T x * dp x) / V * (T x - m) * p x) ^ 2 / p x = 0 := by
      rw [key]
      have := hV.ne'
      field_simp
      linear_combination -heq
    have h1 := (sum_eq_zero_iff_of_nonneg fun y _ => div_nonneg (sq_nonneg _)
      (h.nonneg y)).mp h0 x (mem_univ x)
    rcases eq_or_ne (p x) 0 with hx | hx
    · simp [h.deriv_eq_zero x hx, hx]
    · rw [div_eq_zero_iff, or_iff_left hx, sq_eq_zero_iff, sub_eq_zero] at h1
      exact h1
  · rintro ⟨c, hc⟩
    have h1 : ∑ x, T x * dp x = c * V := by
      rw [← hS, ← hVsum, mul_sum]
      exact sum_congr rfl fun x _ => by rw [hc x]; ring
    have h2 : ∑ x, (dp x - c * (T x - m) * p x) ^ 2 / p x = 0 :=
      sum_eq_zero fun x _ => by rw [← hc x, sub_self, zero_pow two_ne_zero, zero_div]
    rw [key, h1] at h2
    rw [h1]
    linear_combination -V * h2

/-- **The Cramér–Rao bound** `Var T ≥ 1/I` for an estimate that is unbiased to first order,
`d⟨T⟩/dθ = 1`. Then `I > 0`. -/
theorem one_le_variance_mul {T : X → ℝ} (hT : ∑ x, T x * dp x = 1) :
    1 ≤ outcomeVariance p T * fisherInformation p dp := by
  simpa [hT] using h.sq_sum_le T

theorem fisherInformation_pos {T : X → ℝ} (hT : ∑ x, T x * dp x = 1) :
    0 < fisherInformation p dp :=
  pos_of_mul_pos_right (one_pos.trans_le (h.one_le_variance_mul hT))
    (outcomeVariance_nonneg h.nonneg T)

theorem inv_fisherInformation_le_variance {T : X → ℝ} (hT : ∑ x, T x * dp x = 1) :
    (fisherInformation p dp)⁻¹ ≤ outcomeVariance p T := by
  rw [inv_le_iff_one_le_mul₀ (h.fisherInformation_pos hT)]
  exact h.one_le_variance_mul hT

/-! ### Independent systems -/

section Prod

variable {q dq : Y → ℝ} (h' : IsFisherTangent q dq)
include h'

/-- Two independent systems. -/
theorem prod : IsFisherTangent (fun z : X × Y => p z.1 * q z.2)
    (fun z => dp z.1 * q z.2 + p z.1 * dq z.2) where
  nonneg z := mul_nonneg (h.nonneg _) (h'.nonneg _)
  sum_eq_one := by
    simp only [Fintype.sum_prod_type, ← mul_sum, h'.sum_eq_one, mul_one, h.sum_eq_one]
  sum_deriv := by
    simp only [Fintype.sum_prod_type, sum_add_distrib, ← mul_sum, h'.sum_eq_one, h'.sum_deriv,
      mul_one, mul_zero, sum_const_zero, add_zero, h.sum_deriv]
  deriv_eq_zero z hz := by
    rcases mul_eq_zero.mp hz with h0 | h0
    · simp [h.deriv_eq_zero _ h0, h0]
    · simp [h'.deriv_eq_zero _ h0, h0]

/-- **The Fisher information of independent systems adds up.** -/
theorem fisherInformation_prod :
    fisherInformation (fun z : X × Y => p z.1 * q z.2)
        (fun z => dp z.1 * q z.2 + p z.1 * dq z.2)
      = fisherInformation p dp + fisherInformation q dq := by
  have hterm : ∀ x y, (dp x * q y + p x * dq y) ^ 2 / (p x * q y)
      = dp x ^ 2 / p x * q y + 2 * (dp x * dq y) + p x * (dq y ^ 2 / q y) := by
    intro x y
    rcases eq_or_ne (p x) 0 with hx | hx
    · simp [h.deriv_eq_zero x hx, hx]
    rcases eq_or_ne (q y) 0 with hy | hy
    · simp [h'.deriv_eq_zero y hy, hy]
    field_simp
    ring
  simp only [fisherInformation, Fintype.sum_prod_type, hterm, sum_add_distrib, ← mul_sum,
    ← sum_mul, h'.sum_eq_one, h'.sum_deriv, h.sum_eq_one, mul_zero, sum_const_zero, mul_one,
    add_zero, one_mul]

end Prod

/-! ### Processing of the outcomes -/

/-- The outcomes processed by a stochastic matrix `W x y`, the probability that the outcome `x` is
turned into `y`. -/
theorem push {W : X → Y → ℝ} (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1) :
    IsFisherTangent (fun y => ∑ x, p x * W x y) (fun y => ∑ x, dp x * W x y) where
  nonneg y := sum_nonneg fun x _ => mul_nonneg (h.nonneg x) (hW x y)
  sum_eq_one := by
    rw [sum_comm]
    simp only [← mul_sum, hW1, mul_one, h.sum_eq_one]
  sum_deriv := by
    rw [sum_comm]
    simp only [← mul_sum, hW1, mul_one, h.sum_deriv]
  deriv_eq_zero y hy := by
    refine sum_eq_zero fun x hx => ?_
    have h0 := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (h.nonneg x) (hW x y)).mp hy x hx
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rw [h.deriv_eq_zero x h1, zero_mul]
    · rw [h1, mul_zero]

/-- **Processing the outcomes does not increase the Fisher information.** -/
theorem fisherInformation_push_le {W : X → Y → ℝ} (hW : ∀ x y, 0 ≤ W x y)
    (hW1 : ∀ x, ∑ y, W x y = 1) :
    fisherInformation (fun y => ∑ x, p x * W x y) (fun y => ∑ x, dp x * W x y)
      ≤ fisherInformation p dp := by
  have hstep : ∀ y, (∑ x, dp x * W x y) ^ 2 / (∑ x, p x * W x y)
      ≤ ∑ x, dp x ^ 2 / p x * W x y := by
    intro y
    have hpos : ∀ x, 0 ≤ p x * W x y := fun x => mul_nonneg (h.nonneg x) (hW x y)
    have hcs := sq_sum_le_sum_mul_sum_sq_div (a := fun x => dp x * W x y) hpos fun x hx => by
      rcases mul_eq_zero.mp hx with h1 | h1
      · rw [h.deriv_eq_zero x h1, zero_mul]
      · rw [h1, mul_zero]
    have he : ∑ x, (dp x * W x y) ^ 2 / (p x * W x y) = ∑ x, dp x ^ 2 / p x * W x y := by
      refine sum_congr rfl fun x _ => ?_
      rcases eq_or_ne (W x y) 0 with h1 | h1
      · simp [h1]
      · rw [mul_pow, mul_div_assoc, sq (W x y), mul_div_assoc, div_mul_cancel_right₀ h1]
        rw [← div_eq_mul_inv]
        field_simp
    rw [he] at hcs
    rcases (sum_nonneg fun x _ => hpos x : 0 ≤ ∑ x, p x * W x y).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact sum_nonneg fun x _ => mul_nonneg (div_nonneg (sq_nonneg _) (h.nonneg x)) (hW x y)
    · rwa [div_le_iff₀' h0]
  refine (sum_le_sum fun y _ => hstep y).trans_eq ?_
  rw [sum_comm]
  simp only [← mul_sum, hW1, mul_one, fisherInformation]

end IsFisherTangent

/-- **The Fisher information is jointly convex** in the distribution and its derivative. -/
theorem fisherInformation_mix_le {K : Type*} [Fintype K] {w : K → ℝ} (hw : ∀ k, 0 ≤ w k)
    {p dp : K → X → ℝ} (h : ∀ k, IsFisherTangent (p k) (dp k)) :
    fisherInformation (fun x => ∑ k, w k * p k x) (fun x => ∑ k, w k * dp k x)
      ≤ ∑ k, w k * fisherInformation (p k) (dp k) := by
  have hstep : ∀ x, (∑ k, w k * dp k x) ^ 2 / (∑ k, w k * p k x)
      ≤ ∑ k, w k * (dp k x ^ 2 / p k x) := by
    intro x
    have hpos : ∀ k, 0 ≤ w k * p k x := fun k => mul_nonneg (hw k) ((h k).nonneg x)
    have hcs := sq_sum_le_sum_mul_sum_sq_div (a := fun k => w k * dp k x) hpos fun k hk => by
      rcases mul_eq_zero.mp hk with h1 | h1
      · rw [h1, zero_mul]
      · rw [(h k).deriv_eq_zero x h1, mul_zero]
    have he : ∑ k, (w k * dp k x) ^ 2 / (w k * p k x) = ∑ k, w k * (dp k x ^ 2 / p k x) := by
      refine sum_congr rfl fun k _ => ?_
      rcases eq_or_ne (w k) 0 with h1 | h1
      · simp [h1]
      · field_simp
    rw [he] at hcs
    rcases (sum_nonneg fun k _ => hpos k : 0 ≤ ∑ k, w k * p k x).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact sum_nonneg fun k _ => mul_nonneg (hw k)
        (div_nonneg (sq_nonneg _) ((h k).nonneg x))
    · rwa [div_le_iff₀' h0]
  refine (sum_le_sum fun x _ => hstep x).trans_eq ?_
  rw [sum_comm]
  simp only [← mul_sum, fisherInformation]

/-! ### Many independent systems -/

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A function of one of several independent outcomes. -/
theorem sum_prod_mul_apply {p : ι → X → ℝ} (hp : ∀ i, ∑ x, p i x = 1) (i : ι) (f : X → ℝ) :
    ∑ x : ι → X, (∏ k, p k (x k)) * f (x i) = ∑ y, p i y * f y := by
  have h : ∀ x : ι → X, (∏ k, p k (x k)) * f (x i)
      = ∏ k, p k (x k) * Function.update (fun _ : ι => (1 : X → ℝ)) i f k (x k) := by
    intro x
    have hf : ∏ k, Function.update (fun _ : ι => (1 : X → ℝ)) i f k (x k) = f (x i) := by
      rw [Fintype.prod_eq_single i]
      · rw [Function.update_self]
      · intro k hk
        rw [Function.update_of_ne hk, Pi.one_apply]
    rw [prod_mul_distrib, hf]
  simp only [h]
  rw [← Fintype.prod_sum fun k y => p k y * Function.update (fun _ : ι => (1 : X → ℝ)) i f k y,
    Fintype.prod_eq_single i]
  · simp only [Function.update_self]
  · intro k hk
    simp only [Function.update_of_ne hk, Pi.one_apply, mul_one, hp]

/-- Functions of two different independent outcomes are uncorrelated. -/
theorem sum_prod_mul_apply_mul_apply {p : ι → X → ℝ} (hp : ∀ i, ∑ x, p i x = 1) {i j : ι}
    (hij : i ≠ j) (f g : X → ℝ) :
    ∑ x : ι → X, (∏ k, p k (x k)) * (f (x i) * g (x j))
      = (∑ y, p i y * f y) * ∑ y, p j y * g y := by
  set F := Function.update (Function.update (fun _ : ι => (1 : X → ℝ)) i f) j g with hF
  have hFi : F i = f := by rw [hF, Function.update_of_ne hij, Function.update_self]
  have hFj : F j = g := by rw [hF, Function.update_self]
  have hF1 : ∀ k, k ≠ i ∧ k ≠ j → F k = 1 := fun k hk => by
    rw [hF, Function.update_of_ne hk.2, Function.update_of_ne hk.1]
  have h : ∀ x : ι → X, (∏ k, p k (x k)) * (f (x i) * g (x j)) = ∏ k, p k (x k) * F k (x k) := by
    intro x
    have hf : ∏ k, F k (x k) = f (x i) * g (x j) := by
      rw [Fintype.prod_eq_mul i j hij fun k hk => by rw [hF1 k hk, Pi.one_apply], hFi, hFj]
    rw [prod_mul_distrib, hf]
  simp only [h]
  rw [← Fintype.prod_sum fun k y => p k y * F k y, Fintype.prod_eq_mul i j hij, hFi, hFj]
  intro k hk
  simp only [hF1 k hk, Pi.one_apply, mul_one, hp]

/-- The variance of a sum of functions of independent outcomes is the sum of the variances; here
for functions with mean zero. -/
theorem sum_prod_mul_sq_sum {p : ι → X → ℝ} (hp : ∀ i, ∑ x, p i x = 1) {f : ι → X → ℝ}
    (hf : ∀ i, ∑ x, p i x * f i x = 0) :
    ∑ x : ι → X, (∏ k, p k (x k)) * (∑ i, f i (x i)) ^ 2 = ∑ i, ∑ y, p i y * f i y ^ 2 := by
  have h : ∀ x : ι → X, (∏ k, p k (x k)) * (∑ i, f i (x i)) ^ 2
      = ∑ i, ∑ j, (∏ k, p k (x k)) * (f i (x i) * f j (x j)) := by
    intro x
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => mul_sum _ _ _
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, Fintype.sum_eq_single i]
  · simp only [← sq]
    exact sum_prod_mul_apply hp i fun y => f i y ^ 2
  · intro j hj
    rw [sum_prod_mul_apply_mul_apply hp hj.symm, hf i, zero_mul]

variable {p dp : ι → X → ℝ} (h : ∀ i, IsFisherTangent (p i) (dp i))
include h

/-- The derivative of a product distribution is the distribution times the sum of the logarithmic
derivatives, also where probabilities vanish. -/
theorem sum_mul_prod_erase_eq (x : ι → X) :
    ∑ i, dp i (x i) * ∏ k ∈ univ.erase i, p k (x k)
      = (∏ k, p k (x k)) * ∑ i, dp i (x i) / p i (x i) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases eq_or_ne (p i (x i)) 0 with hx | hx
  · simp [(h i).deriv_eq_zero _ hx]
  · rw [← mul_prod_erase univ (fun k => p k (x k)) (mem_univ i)]
    field_simp

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_mul_logDeriv (i : ι) : ∑ y, p i y * (dp i y / p i y) = 0 := by
  rw [← (h i).sum_deriv]
  refine sum_congr rfl fun y _ => ?_
  rcases eq_or_ne (p i y) 0 with hy | hy
  · rw [hy, (h i).deriv_eq_zero y hy, zero_mul]
  · rw [mul_div_cancel₀ _ hy]

/-- Several independent systems. -/
theorem IsFisherTangent.pi : IsFisherTangent (fun x : ι → X => ∏ i, p i (x i))
    (fun x => ∑ i, dp i (x i) * ∏ k ∈ univ.erase i, p k (x k)) where
  nonneg x := prod_nonneg fun i _ => (h i).nonneg _
  sum_eq_one := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => (h i).sum_eq_one
  sum_deriv := by
    simp only [sum_mul_prod_erase_eq h, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [sum_prod_mul_apply (fun k => (h k).sum_eq_one) i fun y => dp i y / p i y]
    exact sum_mul_logDeriv h i
  deriv_eq_zero x hx := by rw [sum_mul_prod_erase_eq h, hx, zero_mul]

/-- **The Fisher information of independent systems adds up.** -/
theorem IsFisherTangent.fisherInformation_pi :
    fisherInformation (fun x : ι → X => ∏ i, p i (x i))
        (fun x => ∑ i, dp i (x i) * ∏ k ∈ univ.erase i, p k (x k))
      = ∑ i, fisherInformation (p i) (dp i) := by
  have hterm : ∀ x : ι → X, (∑ i, dp i (x i) * ∏ k ∈ univ.erase i, p k (x k)) ^ 2
        / ∏ i, p i (x i)
      = (∏ k, p k (x k)) * (∑ i, dp i (x i) / p i (x i)) ^ 2 := by
    intro x
    rw [sum_mul_prod_erase_eq h]
    rcases eq_or_ne (∏ i, p i (x i)) 0 with hx | hx
    · simp [hx]
    · field_simp
  simp only [fisherInformation, hterm]
  rw [sum_prod_mul_sq_sum (f := fun i y => dp i y / p i y) (fun k => (h k).sum_eq_one)
    (sum_mul_logDeriv h)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
  rcases eq_or_ne (p i y) 0 with hy | hy
  · simp [hy]
  · field_simp

end Pi

/-! ### Estimates of the parameter -/

/-- The mean of an estimate that is unbiased near `θ` has the derivative one. -/
theorem sum_mul_deriv_eq_one {q : ℝ → X → ℝ} {dq T : X → ℝ} {θ : ℝ}
    (hd : ∀ x, HasDerivAt (fun t => q t x) (dq x) θ)
    (hT : ∀ᶠ t in 𝓝 θ, ∑ x, q t x * T x = t) : ∑ x, T x * dq x = 1 := by
  have h := HasDerivAt.fun_sum (u := univ) fun x _ => (hd x).mul_const (T x)
  refine Eq.trans (sum_congr rfl fun x _ => mul_comm _ _)
    (h.unique ((hasDerivAt_id θ).congr_of_eventuallyEq hT))

/-- **The Cramér–Rao bound for independent systems**: every estimate of the parameter that is
unbiased near `θ` has a variance of at least the inverse of the summed Fisher informations. -/
theorem inv_sum_fisherInformation_le_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ → ι → X → ℝ} {dp : ι → X → ℝ} {θ : ℝ} (h : ∀ i, IsFisherTangent (p θ i) (dp i))
    (hd : ∀ i x, HasDerivAt (fun t => p t i x) (dp i x) θ) {T : (ι → X) → ℝ}
    (hT : ∀ᶠ t in 𝓝 θ, ∑ x, (∏ i, p t i (x i)) * T x = t) :
    0 < ∑ i, fisherInformation (p θ i) (dp i) ∧
      (∑ i, fisherInformation (p θ i) (dp i))⁻¹
        ≤ outcomeVariance (fun x => ∏ i, p θ i (x i)) T := by
  have hN := IsFisherTangent.pi h
  have h1 : ∑ x, T x * ∑ i, dp i (x i) * ∏ k ∈ univ.erase i, p θ k (x k) = 1 := by
    refine sum_mul_deriv_eq_one (q := fun t x => ∏ i, p t i (x i)) (fun x => ?_) hT
    refine (HasDerivAt.fun_finsetProd (u := univ) fun i _ => hd i (x i)).congr_deriv ?_
    exact sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [← IsFisherTangent.fisherInformation_pi h]
  exact ⟨hN.fisherInformation_pos h1, hN.inv_fisherInformation_le_variance h1⟩

end PhysicsMath.Mathematics
