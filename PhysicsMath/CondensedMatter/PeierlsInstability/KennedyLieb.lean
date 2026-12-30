module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.CondensedMatter.Electrons.AlternatingChain
public import PhysicsMath.CondensedMatter.PeierlsInstability.Ring
public import PhysicsMath.Mathematics.EigenvalueAbsSum

/-!
# Peierls's instability: the theorem of Kennedy and Lieb

For a ring of even length `N` every configuration of the hoppings that minimizes the energy
`E(w) = (κ/2) ∑ (w_i - b)² - ∑_λ |λ(T_w)|` of `Ring.lean` has period two,

`w_i = x + (-1)^i δ`,

and a minimizer exists. The energy of such a chain is

`(N κ/2) ((x - b)² + δ²) - ∑_k 2 √(x² cos² k + δ² sin² k)`, `k = 2π n/N`,

with the two bands `±2√(x² cos² k + δ² sin² k)`, which are those of the chain with the
alternating hoppings `x + δ` and `x - δ` (`Electrons/AlternatingChain.lean`). The distance of the
bands is `4 min(|x|, |δ|)` for the momenta `k` of an infinite chain. If `N` is a multiple of `4`,
the momentum `π/2` occurs, and the minimizer is never the undistorted chain: `δ ≠ 0` for every
stiffness `κ`.

The proof compares a configuration with the chain of period two that has the same means of `w_i²`
and `w_i w_{i+1}`. For plane waves `φ_k` the norm `‖T_w φ_k‖` depends only on these two means, so
`∑ |λ|` is at most `∑_k ‖T_w φ_k‖`, which is the value for that chain.

## Physical assumptions
Those of `PeierlsInstability/Ring.lean`; `κ, b > 0`.

## Main results
- `exists_alternating_le`: **some chain of period two has at most the energy of `w`**
- `eq_alternating_of_isMinimizer`: **every minimizer has period two**
- `exists_isMinimizer`: a minimizer exists
- `peierlsEnergy_alternating`: the energy of the chain `x + (-1)^i δ`
- `isLeast_bandGap`: its band gap
- `apply_zero_ne_apply_one_of_isMinimizer`: **for `4 ∣ N` the chain is dimerized**

## Not covered
Rings of odd length, the motion of the nuclei, the interaction of the electrons, temperature.

## References
- T. Kennedy, E. H. Lieb, Phys. Rev. Lett. **59**, 1309 (1987)
- W. P. Su, J. R. Schrieffer, A. J. Heeger, Phys. Rev. Lett. **42**, 1698 (1979)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.PeierlsInstability

open Matrix Finset Filter
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.Electrons
open scoped Real ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- A configuration of the hoppings minimizes the energy of the ring. -/
def IsMinimizer (κ b : ℝ) (w : ZMod N → ℝ) : Prop :=
  ∀ w' : ZMod N → ℝ, peierlsEnergy κ b w ≤ peierlsEnergy κ b w'

/-- **The chain of period two** `w_i = x + (-1)^i δ`. -/
def alternating (x δ : ℝ) (i : ZMod N) : ℝ := x + altSign i * δ

/-! ### Plane waves -/

/-- The momentum `2π k/N`. -/
noncomputable def momentum (k : ZMod N) : ℝ := 2 * π * k.val / N

/-- The plane wave `e^{2πi kj/N} / √N`. -/
noncomputable def planeState (k : ZMod N) : EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 fun j => ZMod.stdAddChar (k * j) / (√(N : ℝ) : ℂ)

private theorem stdAddChar_eq_exp (k : ZMod N) :
    ZMod.stdAddChar k = Complex.exp (momentum k * Complex.I) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, momentum]
  congr 1
  push_cast
  ring

private theorem norm_stdAddChar (k : ZMod N) : ‖(ZMod.stdAddChar k : ℂ)‖ = 1 := by
  rw [stdAddChar_eq_exp, Complex.norm_exp_ofReal_mul_I]

omit [NeZero N] in
private theorem sqrt_mul_sqrt_natCast : ((√(N : ℝ) : ℂ)) * (√(N : ℝ) : ℂ) = N := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]

theorem orthonormal_planeState : Orthonormal ℂ (planeState (N := N)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine orthonormal_iff_ite.2 fun k l => ?_
  have h : ∀ j : ZMod N, inner ℂ ((planeState k).ofLp j) ((planeState l).ofLp j)
      = ZMod.stdAddChar (j * (l - k)) / N := by
    intro j
    have hc : conj (ZMod.stdAddChar (k * j) : ℂ) = ZMod.stdAddChar (-(k * j)) := by
      rw [AddChar.map_neg_eq_conj]
    simp only [planeState, RCLike.inner_apply, map_div₀, Complex.conj_ofReal, hc]
    rw [div_mul_div_comm, sqrt_mul_sqrt_natCast, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [PiLp.inner_apply, sum_congr rfl fun j _ => h j, ← sum_div,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  simp only [sub_eq_zero, eq_comm (a := l)]
  split_ifs
  · rw [div_self hN]
  · rw [Nat.cast_zero, zero_div]

/-- The orthonormal basis of the plane waves. -/
noncomputable def planeBasis (N : ℕ) [NeZero N] :
    OrthonormalBasis (ZMod N) ℂ (EuclideanSpace ℂ (ZMod N)) :=
  OrthonormalBasis.mk orthonormal_planeState
    (orthonormal_planeState.linearIndependent.span_eq_top_of_card_eq_finrank
      (finrank_euclideanSpace (𝕜 := ℂ) (ι := ZMod N)).symm).ge

@[simp] theorem planeBasis_apply (k : ZMod N) : planeBasis N k = planeState k := by
  rw [planeBasis, OrthonormalBasis.coe_mk]

private theorem planeState_add (k j a : ZMod N) :
    (planeState k).ofLp (j + a) = (planeState k).ofLp j * ZMod.stdAddChar (k * a) := by
  simp only [planeState, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem ringHopping_planeState (w : ZMod N → ℝ) (k i : ZMod N) :
    (ringHopping w *ᵥ (planeState k).ofLp) i = (planeState k).ofLp i
      * (w i * ZMod.stdAddChar k + w (i - 1) * ZMod.stdAddChar (-k)) := by
  rw [ringHopping_mulVec, planeState_add, sub_eq_add_neg i, planeState_add, mul_one, mul_neg_one,
    ← sub_eq_add_neg]
  ring

private theorem norm_sq_planeState (k i : ZMod N) : ‖(planeState k).ofLp i‖ ^ 2 = (N : ℝ)⁻¹ := by
  simp only [planeState, norm_div, norm_stdAddChar, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-! ### Means of the hoppings -/

/-- The mean `N⁻¹ ∑ w_i`. -/
noncomputable def meanHop (w : ZMod N → ℝ) : ℝ := (∑ i, w i) / N

/-- The mean `N⁻¹ ∑ w_i²`. -/
noncomputable def meanSq (w : ZMod N → ℝ) : ℝ := (∑ i, w i ^ 2) / N

/-- The mean `N⁻¹ ∑ w_i w_{i+1}`. -/
noncomputable def meanProd (w : ZMod N → ℝ) : ℝ := (∑ i, w i * w (i + 1)) / N

private theorem sum_shift (f : ZMod N → ℝ) (a : ZMod N) : ∑ i, f (i + a) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight a) f

/-- `‖T_w φ_k‖² = 2y + 2z cos 2k` depends only on the means `y` of `w_i²` and `z` of
`w_i w_{i+1}`. -/
theorem norm_sq_ringHopping_planeState (w : ZMod N → ℝ) (k : ZMod N) :
    ‖toEuclideanLin (ringHopping w) (planeState k)‖ ^ 2
      = 2 * meanSq w + 2 * meanProd w * Real.cos (2 * momentum k) := by
  have h : ∀ i, ‖(toEuclideanLin (ringHopping w) (planeState k)).ofLp i‖ ^ 2
      = (N : ℝ)⁻¹ * (w i ^ 2 + w (i - 1) ^ 2
        + 2 * (w i * w (i - 1)) * Real.cos (2 * momentum k)) := by
    intro i
    rw [ofLp_toLpLin, ringHopping_planeState, norm_mul, mul_pow,
      norm_sq_planeState]
    congr 1
    have hn : (ZMod.stdAddChar (-k) : ℂ) = conj (ZMod.stdAddChar k : ℂ) := by
      rw [AddChar.map_neg_eq_conj]
    rw [hn, stdAddChar_eq_exp, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    rw [Real.cos_two_mul']
    linear_combination (w i ^ 2 + w (i - 1) ^ 2)
      * Real.sin_sq_add_cos_sq (momentum k)
  have h1 : ∑ i, w (i - 1) ^ 2 = ∑ i, w i ^ 2 := by
    simp only [sub_eq_add_neg]
    exact sum_shift (fun i => w i ^ 2) (-1)
  have h2 : ∑ i, w i * w (i - 1) = ∑ i, w i * w (i + 1) := by
    rw [← sum_shift (fun i => w i * w (i - 1)) 1]
    exact sum_congr rfl fun i _ => by rw [add_sub_cancel_right, mul_comm]
  rw [EuclideanSpace.norm_sq_eq, sum_congr rfl fun i _ => h i, ← mul_sum, sum_add_distrib,
    sum_add_distrib, h1, ← sum_mul, ← mul_sum, h2, meanSq, meanProd]
  ring

theorem meanHop_alternating (hN : Even N) (x δ : ℝ) :
    meanHop (alternating x δ : ZMod N → ℝ) = x := by
  have h : ∑ i : ZMod N, altSign i = 0 := by
    have h1 := sum_shift (altSign (N := N)) 1
    simp only [altSign_add_one hN, sum_neg_distrib] at h1
    linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  simp only [meanHop, alternating, sum_add_distrib, ← sum_mul, h, zero_mul, add_zero, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

theorem meanSq_alternating (hN : Even N) (x δ : ℝ) :
    meanSq (alternating x δ : ZMod N → ℝ) = x ^ 2 + δ ^ 2 := by
  have h : ∀ i : ZMod N, alternating x δ i ^ 2 = alternating (x ^ 2 + δ ^ 2) (2 * x * δ) i := by
    intro i
    simp only [alternating]
    linear_combination δ ^ 2 * altSign_mul_self i
  rw [meanSq, sum_congr rfl fun i _ => h i]
  exact meanHop_alternating hN _ _

private theorem alternating_mul_succ (hN : Even N) (x δ : ℝ) (i : ZMod N) :
    alternating x δ i * alternating x δ (i + 1) = x ^ 2 - δ ^ 2 := by
  simp only [alternating, altSign_add_one hN]
  linear_combination (-δ ^ 2) * altSign_mul_self i

theorem meanProd_alternating (hN : Even N) (x δ : ℝ) :
    meanProd (alternating x δ : ZMod N → ℝ) = x ^ 2 - δ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [meanProd, sum_congr rfl fun i _ => alternating_mul_succ hN x δ i, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  field_simp

/-! ### The chain of period two -/

/-- Half of the upper band of the chain `x + (-1)^i δ`: `√(x² cos² k + δ² sin² k)`. -/
noncomputable def bandEnergy (x δ k : ℝ) : ℝ := √(x ^ 2 * Real.cos k ^ 2 + δ ^ 2 * Real.sin k ^ 2)

private theorem four_mul_sq_bandEnergy (x δ k : ℝ) :
    (2 * bandEnergy x δ k) ^ 2
      = 2 * (x ^ 2 + δ ^ 2) + 2 * (x ^ 2 - δ ^ 2) * Real.cos (2 * k) := by
  rw [mul_pow, bandEnergy, Real.sq_sqrt (by positivity), Real.cos_two_mul']
  linear_combination (2 * (x ^ 2 + δ ^ 2)) * Real.sin_sq_add_cos_sq k

private theorem norm_alternating_planeState (hN : Even N) (x δ : ℝ) (k : ZMod N) :
    ‖toEuclideanLin (ringHopping (alternating x δ)) (planeState k)‖
      = 2 * bandEnergy x δ (momentum k) := by
  have h0 : 0 ≤ 2 * bandEnergy x δ (momentum k) := mul_nonneg two_pos.le (Real.sqrt_nonneg _)
  refine (sq_eq_sq₀ (norm_nonneg _) h0).1 ?_
  rw [norm_sq_ringHopping_planeState, meanSq_alternating hN, meanProd_alternating hN,
    four_mul_sq_bandEnergy]

/-- The plane waves are eigenvectors of `T²` for a chain of period two. -/
private theorem alternating_sq_planeState (hN : Even N) (x δ : ℝ) (k : ZMod N) :
    toEuclideanLin (ringHopping (alternating x δ))
        (toEuclideanLin (ringHopping (alternating x δ)) (planeState k))
      = (((2 * bandEnergy x δ (momentum k)) ^ 2 : ℝ) : ℂ) • planeState k := by
  set v : ZMod N → ℝ := alternating x δ with hv
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  have hsq : ∀ j, (v j : ℂ) * v j + v (j - 1) * v (j - 1) = 2 * (x ^ 2 + δ ^ 2 : ℂ) := by
    intro j
    have h : v (j - 1) = x - altSign j * δ := by
      have h := altSign_add_one hN (j - 1)
      rw [sub_add_cancel] at h
      rw [hv, alternating, h]
      ring
    have hr : v j * v j + v (j - 1) * v (j - 1) = 2 * (x ^ 2 + δ ^ 2) := by
      rw [h, hv, alternating]
      linear_combination (2 * δ ^ 2) * altSign_mul_self j
    exact_mod_cast hr
  have hprod : ∀ j, (v j : ℂ) * v (j + 1) = (x ^ 2 - δ ^ 2 : ℂ) := fun j => by
    exact_mod_cast alternating_mul_succ hN x δ j
  have hprod' : (v (i - 1) : ℂ) * v (i - 1 - 1) = (x ^ 2 - δ ^ 2 : ℂ) := by
    have h := hprod (i - 1 - 1)
    rwa [sub_add_cancel, mul_comm] at h
  have hcos : (ZMod.stdAddChar k : ℂ) * ZMod.stdAddChar k
      + ZMod.stdAddChar (-k) * ZMod.stdAddChar (-k) = 2 * Real.cos (2 * momentum k) := by
    have hn : (ZMod.stdAddChar (-k) : ℂ) = Complex.exp (-(momentum k * Complex.I)) := by
      rw [AddChar.map_neg_eq_inv, stdAddChar_eq_exp, Complex.exp_neg]
    rw [hn, stdAddChar_eq_exp, ← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_cos,
      Complex.two_cos]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  have hee : (ZMod.stdAddChar k : ℂ) * ZMod.stdAddChar (-k) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h1 : (planeState k).ofLp (i + 1) = (planeState k).ofLp i * ZMod.stdAddChar k := by
    rw [planeState_add, mul_one]
  have h2 : (planeState k).ofLp (i - 1) = (planeState k).ofLp i * ZMod.stdAddChar (-k) := by
    rw [sub_eq_add_neg, planeState_add, mul_neg_one]
  simp only [ofLp_toLpLin, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [ringHopping_mulVec, ringHopping_planeState, ringHopping_planeState, add_sub_cancel_right,
    h1, h2, four_mul_sq_bandEnergy]
  push_cast at hcos ⊢
  linear_combination ((planeState k).ofLp i * (ZMod.stdAddChar k * ZMod.stdAddChar k))
      * hprod i
    + ((planeState k).ofLp i * (ZMod.stdAddChar (-k) * ZMod.stdAddChar (-k))) * hprod'
    + ((planeState k).ofLp i * (ZMod.stdAddChar k * ZMod.stdAddChar (-k))) * hsq i
    + ((planeState k).ofLp i * (x ^ 2 - δ ^ 2 : ℂ)) * hcos
    + ((planeState k).ofLp i * (2 * (x ^ 2 + δ ^ 2 : ℂ))) * hee

/-- **The levels of the chain of period two**: `∑ |λ| = ∑_k 2 √(x² cos² k + δ² sin² k)`. -/
theorem levelSum_alternating (hN : Even N) (x δ : ℝ) :
    levelSum (alternating x δ : ZMod N → ℝ) = ∑ k : ZMod N, 2 * bandEnergy x δ (momentum k) := by
  refine (sum_abs_eigenvalues_eq (isHermitian_ringHopping _) (planeBasis N)
    (fun k => (2 * bandEnergy x δ (momentum k)) ^ 2) fun k => ?_).trans ?_
  · rw [planeBasis_apply]
    exact alternating_sq_planeState hN x δ k
  · simp only [planeBasis_apply, norm_alternating_planeState hN]

/-- The energy `(N κ/2) ((x - b)² + δ²) - ∑_k 2 √(x² cos² k + δ² sin² k)`. -/
noncomputable def chainEnergy (N : ℕ) [NeZero N] (κ b x δ : ℝ) : ℝ :=
  N * (κ / 2 * ((x - b) ^ 2 + δ ^ 2)) - ∑ k : ZMod N, 2 * bandEnergy x δ (momentum k)

private theorem elasticEnergy_eq (κ b : ℝ) (w : ZMod N → ℝ) :
    elasticEnergy κ b w = N * (κ / 2 * (meanSq w - 2 * b * meanHop w + b ^ 2)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h : ∑ i, (w i - b) ^ 2 = ∑ i, w i ^ 2 - 2 * b * ∑ i, w i + N * b ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_sum]
    congr 2
    exact sum_congr rfl fun i _ => by ring
  rw [elasticEnergy, h, meanSq, meanHop]
  field_simp

/-- **The energy of the chain `x + (-1)^i δ`.** -/
theorem peierlsEnergy_alternating (hN : Even N) (κ b x δ : ℝ) :
    peierlsEnergy κ b (alternating x δ : ZMod N → ℝ) = chainEnergy N κ b x δ := by
  rw [peierlsEnergy, elasticEnergy_eq, levelSum_alternating hN, meanSq_alternating hN,
    meanHop_alternating hN, chainEnergy]
  ring

/-! ### The theorem of Kennedy and Lieb -/

private theorem sum_sq_add_succ (w : ZMod N → ℝ) (c : ℝ) :
    ∑ i, (w i + w (i + 1) - 2 * c) ^ 2
      = 4 * N * ((meanSq w + meanProd w) / 2 - 2 * c * meanHop w + c ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h : ∀ i, (w i + w (i + 1) - 2 * c) ^ 2 = w i ^ 2 + w (i + 1) ^ 2
      + 2 * (w i * w (i + 1)) - 4 * c * w i - 4 * c * w (i + 1) + 4 * c ^ 2 := fun i => by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, sum_shift (fun i => w i ^ 2), sum_shift w]
  rw [meanSq, meanProd, meanHop]
  field_simp
  ring

private theorem meanSq_add_meanProd_nonneg (w : ZMod N → ℝ) : 0 ≤ meanSq w + meanProd w := by
  have h := sum_sq_add_succ w 0
  have h0 : 0 ≤ ∑ i, (w i + w (i + 1) - 2 * 0) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [h, mul_zero, zero_mul, sub_zero, sq, mul_zero, add_zero] at h0
  have hN0 : (0 : ℝ) < 4 * N :=
    mul_pos four_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  linarith [nonneg_of_mul_nonneg_right h0 hN0]

private theorem meanSq_sub_meanProd_nonneg (w : ZMod N → ℝ) : 0 ≤ meanSq w - meanProd w := by
  have h : ∑ i, (w i - w (i + 1)) ^ 2 = 2 * ∑ i, w i ^ 2 - 2 * ∑ i, w i * w (i + 1) := by
    have e : ∀ i, (w i - w (i + 1)) ^ 2
        = w i ^ 2 + w (i + 1) ^ 2 - 2 * (w i * w (i + 1)) := fun i => by ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_shift (fun i => w i ^ 2)]
    ring
  have h0 : 0 ≤ ∑ i, (w i - w (i + 1)) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [meanSq, meanProd, ← sub_div]
  exact div_nonneg (by linarith) (Nat.cast_nonneg N)

/-- The chain of period two with the same means of `w_i²` and `w_i w_{i+1}` has at most the energy
of `w`, by the amount `N κ b (x - N⁻¹ ∑ w_i)`. -/
private theorem chainEnergy_add_le (κ b : ℝ) (w : ZMod N → ℝ) :
    chainEnergy N κ b (√((meanSq w + meanProd w) / 2)) (√((meanSq w - meanProd w) / 2))
      + N * (κ * b * (√((meanSq w + meanProd w) / 2) - meanHop w)) ≤ peierlsEnergy κ b w := by
  set x := √((meanSq w + meanProd w) / 2) with hx
  set δ := √((meanSq w - meanProd w) / 2) with hδ
  have hx2 : x ^ 2 = (meanSq w + meanProd w) / 2 :=
    Real.sq_sqrt (div_nonneg (meanSq_add_meanProd_nonneg w) two_pos.le)
  have hδ2 : δ ^ 2 = (meanSq w - meanProd w) / 2 :=
    Real.sq_sqrt (div_nonneg (meanSq_sub_meanProd_nonneg w) two_pos.le)
  have hlevel : levelSum w ≤ ∑ k : ZMod N, 2 * bandEnergy x δ (momentum k) := by
    refine (sum_abs_eigenvalues_le (isHermitian_ringHopping w) (planeBasis N)).trans
      (le_of_eq (sum_congr rfl fun k _ => ?_))
    have h0 : 0 ≤ 2 * bandEnergy x δ (momentum k) := mul_nonneg two_pos.le (Real.sqrt_nonneg _)
    rw [planeBasis_apply]
    refine (sq_eq_sq₀ (norm_nonneg _) h0).1 ?_
    rw [norm_sq_ringHopping_planeState, four_mul_sq_bandEnergy, hx2, hδ2]
    ring
  have hy : meanSq w = x ^ 2 + δ ^ 2 := by
    rw [hx2, hδ2]
    ring
  rw [peierlsEnergy, elasticEnergy_eq, chainEnergy, hy]
  linear_combination hlevel

private theorem meanHop_le (w : ZMod N → ℝ) : meanHop w ≤ √((meanSq w + meanProd w) / 2) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have h := sum_sq_add_succ w (meanHop w)
  have h0 : 0 ≤ ∑ i, (w i + w (i + 1) - 2 * meanHop w) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hN0 : (0 : ℝ) < 4 * N :=
    mul_pos four_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  rw [h] at h0
  linarith [nonneg_of_mul_nonneg_right h0 hN0]

variable {κ b : ℝ}

/-- **Some chain of period two has at most the energy of `w`.** -/
theorem exists_alternating_le (hN : Even N) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (w : ZMod N → ℝ) :
    ∃ x δ, peierlsEnergy κ b (alternating x δ : ZMod N → ℝ) ≤ peierlsEnergy κ b w := by
  refine ⟨√((meanSq w + meanProd w) / 2), √((meanSq w - meanProd w) / 2), ?_⟩
  rw [peierlsEnergy_alternating hN]
  refine le_trans (le_add_of_nonneg_right ?_) (chainEnergy_add_le κ b w)
  exact mul_nonneg (Nat.cast_nonneg N)
    (mul_nonneg (mul_nonneg hκ hb) (sub_nonneg.2 (meanHop_le w)))

/-- **The theorem of Kennedy and Lieb**: every configuration that minimizes the energy of a ring
of even length has period two. -/
theorem eq_alternating_of_isMinimizer (hN : Even N) (hκ : 0 < κ) (hb : 0 < b)
    {w : ZMod N → ℝ} (hw : IsMinimizer κ b w) : ∃ x δ, w = alternating x δ := by
  set m := meanHop w with hm
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  -- the mean of `w` is the square root of `(y + z)/2`
  have hx : √((meanSq w + meanProd w) / 2) = m := by
    refine le_antisymm ?_ (meanHop_le w)
    have h1 := hw (alternating (√((meanSq w + meanProd w) / 2))
      (√((meanSq w - meanProd w) / 2)))
    rw [peierlsEnergy_alternating hN] at h1
    have h2 := chainEnergy_add_le κ b w
    have h3 : N * (κ * b * (√((meanSq w + meanProd w) / 2) - meanHop w)) ≤ 0 := by linarith
    have h4 := nonpos_of_mul_nonpos_right h3 hN0
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_right h4 (mul_pos hκ hb))
  -- hence `w_i + w_{i+1}` is constant
  have hsum : ∀ i, w i + w (i + 1) = 2 * m := by
    intro i
    have h := sum_sq_add_succ w m
    have h2 : (meanSq w + meanProd w) / 2 = m ^ 2 := by
      rw [← hx, Real.sq_sqrt (div_nonneg (meanSq_add_meanProd_nonneg w) two_pos.le)]
    have h0 : ∑ i, (w i + w (i + 1) - 2 * m) ^ 2 = 0 := by
      rw [h, h2, ← hm]
      ring
    have h3 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h0 i (mem_univ i)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  refine ⟨m, w 0 - m, funext fun i => ?_⟩
  have h : ∀ n : ℕ, w n = alternating m (w 0 - m) (n : ZMod N) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, alternating, altSign_zero]
      ring
    | succ n ih =>
      have h1 := hsum n
      rw [ih] at h1
      rw [Nat.cast_succ, alternating, altSign_add_one hN]
      rw [alternating] at h1
      linear_combination h1
  simpa only [ZMod.natCast_zmod_val] using h i.val

/-! ### Existence of a minimizer -/

theorem bandEnergy_nonneg (x δ k : ℝ) : 0 ≤ bandEnergy x δ k := Real.sqrt_nonneg _

theorem bandEnergy_le (x δ k : ℝ) : bandEnergy x δ k ≤ |x| + |δ| := by
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  have h1 := mul_le_of_le_one_right (sq_nonneg x) (Real.cos_sq_le_one k)
  have h2 := mul_le_of_le_one_right (sq_nonneg δ) (Real.sin_sq_le_one k)
  nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg δ), sq_abs x, sq_abs δ]

theorem continuous_bandEnergy (k : ℝ) : Continuous fun p : ℝ × ℝ => bandEnergy p.1 p.2 k := by
  unfold bandEnergy
  fun_prop

/-- Where the elastic energy does not exceed the bound `2 (|x| + |δ|)` of the electrons, the
hoppings are bounded. -/
theorem le_of_elastic_le (hκ : 0 < κ) (hb : 0 ≤ b) {x δ : ℝ}
    (h : κ / 2 * ((x - b) ^ 2 + δ ^ 2) ≤ 2 * (|x| + |δ|)) :
    max |x| |δ| ≤ 2 * b + 32 / κ := by
  set r := max |x| |δ| with hr
  by_contra hc
  rw [not_le] at hc
  have h32 : 0 < 32 / κ := div_pos (by norm_num) hκ
  have hsq : (r - b) ^ 2 ≤ (x - b) ^ 2 + δ ^ 2 := by
    rcases max_cases |x| |δ| with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [← hr] at h1
    · have h2 : |r - b| ≤ |x - b| := by
        rw [abs_of_nonneg (by linarith), h1]
        exact (le_abs_self _).trans (by simpa [abs_of_nonneg hb] using abs_abs_sub_abs_le x b)
      nlinarith [sq_le_sq.2 h2, sq_nonneg δ]
    · have h2 : (r - b) ^ 2 ≤ δ ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (by linarith), ← h1]
        linarith
      nlinarith [sq_nonneg (x - b)]
  have hsum : |x| + |δ| ≤ 2 * r := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h1 : (r / 2) ^ 2 ≤ (r - b) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : κ / 2 * (r / 2) ^ 2 ≤ 4 * r := by
    have h3 := mul_le_mul_of_nonneg_left (h1.trans hsq) (half_pos hκ).le
    linarith
  have h3 : 32 < κ * r := by
    have h4 : 32 / κ < r := by linarith
    rwa [div_lt_iff₀' hκ] at h4
  nlinarith [show 0 < r by linarith]

theorem exists_forall_chainEnergy_le (hκ : 0 < κ) (hb : 0 ≤ b) :
    ∃ x δ, ∀ x' δ', chainEnergy N κ b x δ ≤ chainEnergy N κ b x' δ' := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hc : Continuous fun p : ℝ × ℝ => chainEnergy N κ b p.1 p.2 := by
    unfold chainEnergy
    have := fun k => continuous_bandEnergy k
    fun_prop
  have h0 : chainEnergy N κ b b 0 ≤ 0 := by
    rw [chainEnergy, sub_self, sq, mul_zero, add_zero, mul_zero, mul_zero, zero_sub, neg_nonpos]
    exact sum_nonneg fun k _ => mul_nonneg two_pos.le (bandEnergy_nonneg _ _ _)
  have h := hc.exists_forall_le' (b, 0) (by
    filter_upwards [(isCompact_closedBall (0 : ℝ × ℝ) (2 * b + 32 / κ)).compl_mem_cocompact]
      with p hp
    by_contra hcon
    rw [not_le] at hcon
    refine hp (mem_closedBall_zero_iff.2 (le_of_elastic_le hκ hb ?_))
    have h1 : ∑ k : ZMod N, 2 * bandEnergy p.1 p.2 (momentum k)
        ≤ N * (2 * (|p.1| + |p.2|)) := by
      refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bandEnergy_le _ _ _)
        two_pos.le).trans_eq ?_
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have h2 := hcon.trans_le h0
    rw [chainEnergy] at h2
    exact le_of_mul_le_mul_left (by linarith) hN0)
  obtain ⟨p, hp⟩ := h
  exact ⟨p.1, p.2, fun x δ => hp (x, δ)⟩

/-- **A minimizer exists.** -/
theorem exists_isMinimizer (hN : Even N) (hκ : 0 < κ) (hb : 0 ≤ b) :
    ∃ x δ, IsMinimizer κ b (alternating x δ : ZMod N → ℝ) := by
  obtain ⟨x, δ, h⟩ := exists_forall_chainEnergy_le (N := N) hκ hb
  refine ⟨x, δ, fun w => ?_⟩
  obtain ⟨x', δ', h'⟩ := exists_alternating_le hN hκ.le hb w
  rw [peierlsEnergy_alternating hN] at h' ⊢
  exact (h x' δ').trans h'

/-! ### The gap -/

/-- The bands of the chain `x + (-1)^i δ` are those of the chain with the alternating hoppings
`x + δ` and `x - δ`, with the momentum `2k` of the cell of two sites. -/
theorem norm_chainFactor_eq (x δ k : ℝ) :
    ‖chainFactor (x + δ) (x - δ) (2 * k)‖ = 2 * bandEnergy x δ k := by
  have h0 : 0 ≤ 2 * bandEnergy x δ k := mul_nonneg two_pos.le (bandEnergy_nonneg _ _ _)
  refine (sq_eq_sq₀ (norm_nonneg _) h0).1 ?_
  rw [four_mul_sq_bandEnergy, chainFactor, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination (x - δ) ^ 2 * Real.sin_sq_add_cos_sq (2 * k)

/-- **The band gap** of the chain `x + (-1)^i δ`: the bands `±2 √(x² cos² k + δ² sin² k)` come as
close as `4 min(|x|, |δ|)`. -/
theorem isLeast_bandGap (x δ : ℝ) :
    IsLeast (Set.range fun k => 2 * (2 * bandEnergy x δ k)) (4 * min |x| |δ|) := by
  have h := isLeast_norm_chainFactor (x + δ) (x - δ)
  have he : |(|x + δ| - |x - δ|)| = 2 * min |x| |δ| := by
    refine (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg two_pos.le
      (le_min (abs_nonneg _) (abs_nonneg _)))).1 ?_
    have hprod : |x + δ| * |x - δ| = |x ^ 2 - δ ^ 2| := by
      rw [← abs_mul]
      congr 1
      ring
    have e : (|x + δ| - |x - δ|) ^ 2 = 2 * x ^ 2 + 2 * δ ^ 2 - 2 * |x ^ 2 - δ ^ 2| := by
      rw [sub_sq, sq_abs, sq_abs, mul_assoc, hprod]
      ring
    rw [sq_abs, e]
    rcases le_total |δ| |x| with h | h
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 (sq_le_sq.2 h)), mul_pow, sq_abs]
      ring
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 (sq_le_sq.2 h)), mul_pow, sq_abs]
      ring
  have e : 4 * min |x| |δ| = 2 * |(|x + δ| - |x - δ|)| := by
    rw [he]
    ring
  rw [e]
  constructor
  · obtain ⟨θ, hθ⟩ := h.1
    refine ⟨θ / 2, ?_⟩
    dsimp only at hθ ⊢
    rw [← norm_chainFactor_eq, mul_div_cancel₀ θ two_ne_zero, hθ]
  · rintro _ ⟨k, rfl⟩
    dsimp only
    rw [← norm_chainFactor_eq]
    exact mul_le_mul_of_nonneg_left (h.2 ⟨_, rfl⟩) two_pos.le

/-! ### The distortion -/

/-- If `4 ∣ N`, the momenta `π/2` and `3π/2` occur, and their levels gain `4 |δ|`. -/
private theorem four_mul_abs_le (hN : 4 ∣ N) (x δ : ℝ) :
    4 * |δ| ≤ ∑ k : ZMod N, 2 * bandEnergy x δ (momentum k)
      - ∑ k : ZMod N, 2 * bandEnergy x 0 (momentum k) := by
  obtain ⟨n, hn⟩ := hN
  have hN0 := NeZero.ne N
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  have hmom : ∀ j : ℕ, j < 4 → momentum ((j * n : ℕ) : ZMod N) = j * (π / 2) := by
    intro j hj
    have hlt : j * n < N := by
      rw [hn]
      exact Nat.mul_lt_mul_of_pos_right hj (by lia)
    rw [momentum, ZMod.val_natCast_of_lt hlt, hn]
    push_cast
    field_simp
    ring
  set f : ZMod N → ℝ := fun k =>
    2 * bandEnergy x δ (momentum k) - 2 * bandEnergy x 0 (momentum k) with hf
  have hf0 : ∀ k, 0 ≤ f k := by
    intro k
    refine sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) two_pos.le)
    have := mul_nonneg (sq_nonneg δ) (sq_nonneg (Real.sin (momentum k)))
    linarith
  have hval : ∀ k : ZMod N, Real.cos (momentum k) = 0 → Real.sin (momentum k) ^ 2 = 1 →
      f k = 2 * |δ| := by
    intro k hc hs
    simp [hf, bandEnergy, hc, hs, Real.sqrt_sq_eq_abs]
  have hne : ((1 * n : ℕ) : ZMod N) ≠ ((3 * n : ℕ) : ZMod N) := by
    intro h
    have h' := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by lia), ZMod.val_natCast_of_lt (by lia)] at h'
    lia
  have h1 : f ((1 * n : ℕ) : ZMod N) = 2 * |δ| := by
    have h : momentum ((1 * n : ℕ) : ZMod N) = π / 2 :=
      (hmom 1 (by norm_num)).trans (by rw [Nat.cast_one, one_mul])
    exact hval _ (by rw [h, Real.cos_pi_div_two]) (by rw [h, Real.sin_pi_div_two, one_pow])
  have h3 : f ((3 * n : ℕ) : ZMod N) = 2 * |δ| := by
    have h := hmom 3 (by norm_num)
    have e : ((3 : ℕ) : ℝ) * (π / 2) = π / 2 + π := by
      push_cast
      ring
    rw [e] at h
    refine hval _ (by rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]) ?_
    rw [h, Real.sin_add_pi, Real.sin_pi_div_two, neg_one_sq]
  have h := sum_le_univ_sum_of_nonneg (s := {((1 * n : ℕ) : ZMod N), ((3 * n : ℕ) : ZMod N)}) hf0
  rw [sum_pair hne, h1, h3, hf, sum_sub_distrib] at h
  linarith

/-- **For `4 ∣ N` the chain is dimerized**: whatever the stiffness, a minimizer is not uniform. -/
theorem apply_zero_ne_apply_one_of_isMinimizer (hN : 4 ∣ N) (hκ : 0 < κ) (hb : 0 < b)
    {w : ZMod N → ℝ} (hw : IsMinimizer κ b w) : w 0 ≠ w 1 := by
  have heven : Even N := even_iff_two_dvd.2 ((by norm_num : (2 : ℕ) ∣ 4).trans hN)
  obtain ⟨x, δ, rfl⟩ := eq_alternating_of_isMinimizer heven hκ hb hw
  intro h
  have h1 : altSign (1 : ZMod N) = -1 := by
    have h := altSign_add_one heven (0 : ZMod N)
    rwa [zero_add, altSign_zero] at h
  have hδ : δ = 0 := by
    simp only [alternating, altSign_zero, h1] at h
    linarith
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  set d := 4 / (κ * N) with hd
  have hd0 : 0 < d := by positivity
  have h2 := hw (alternating x d)
  rw [peierlsEnergy_alternating heven, peierlsEnergy_alternating heven, hδ, chainEnergy,
    chainEnergy] at h2
  have h3 := four_mul_abs_le hN x d
  rw [abs_of_pos hd0] at h3
  have h4 : (N : ℝ) * (κ / 2 * d ^ 2) = 2 * d := by
    rw [hd]
    field_simp
    ring
  have e : (N : ℝ) * (κ / 2 * ((x - b) ^ 2 + d ^ 2))
      = N * (κ / 2 * ((x - b) ^ 2 + 0 ^ 2)) + N * (κ / 2 * d ^ 2) := by ring
  rw [e, h4] at h2
  linarith

end PhysicsMath.CondensedMatter.PeierlsInstability
