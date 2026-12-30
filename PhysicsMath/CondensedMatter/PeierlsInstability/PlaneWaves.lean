module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.CondensedMatter.PeierlsInstability.Ring
public import PhysicsMath.Mathematics.EigenvalueAbsSum

/-!
# Plane waves on a ring and the chain of period two

For the ring of `Ring.lean` and the plane waves `φ_k` the norm `‖T_w φ_k‖` depends only on the
means of `w_i²` and `w_i w_{i+1}`:

`‖T_w φ_k‖² = 2y + 2z cos 2k`.

For the chain of period two `w_i = x + (-1)^i δ` the plane waves are eigenvectors of `T²`, so that
the energy of the ring is

`(N κ/2) ((x - b)² + δ²) - ∑_k 2 √(x² cos² k + δ² sin² k)`, `k = 2π n/N`.

The chain of period two with the same means `y`, `z` has at most the energy of `w`.

## Physical assumptions
Those of `PeierlsInstability/Ring.lean`.

## Main results
- `norm_sq_ringHopping_planeState`: `‖T_w φ_k‖² = 2y + 2z cos 2k`
- `levelSum_alternating`: the levels of the chain of period two
- `peierlsEnergy_alternating`: its energy
- `chainEnergy_add_le`: it has at most the energy of `w`

## References
- T. Kennedy, E. H. Lieb, Phys. Rev. Lett. **59**, 1309 (1987)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.PeierlsInstability

open Matrix Finset
open PhysicsMath.Mathematics
open scoped Real ComplexConjugate

variable {N : ℕ} [NeZero N]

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

theorem sum_add_shift (f : ZMod N → ℝ) (a : ZMod N) : ∑ i, f (i + a) = ∑ i, f i :=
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
    exact sum_add_shift (fun i => w i ^ 2) (-1)
  have h2 : ∑ i, w i * w (i - 1) = ∑ i, w i * w (i + 1) := by
    rw [← sum_add_shift (fun i => w i * w (i - 1)) 1]
    exact sum_congr rfl fun i _ => by rw [add_sub_cancel_right, mul_comm]
  rw [EuclideanSpace.norm_sq_eq, sum_congr rfl fun i _ => h i, ← mul_sum, sum_add_distrib,
    sum_add_distrib, h1, ← sum_mul, ← mul_sum, h2, meanSq, meanProd]
  ring

theorem meanHop_alternating (hN : Even N) (x δ : ℝ) :
    meanHop (alternating x δ : ZMod N → ℝ) = x := by
  have h : ∑ i : ZMod N, altSign i = 0 := by
    have h1 := sum_add_shift (altSign (N := N)) 1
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

theorem four_mul_sq_bandEnergy (x δ k : ℝ) :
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

theorem elasticEnergy_eq (κ b : ℝ) (w : ZMod N → ℝ) :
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

end PhysicsMath.CondensedMatter.PeierlsInstability
