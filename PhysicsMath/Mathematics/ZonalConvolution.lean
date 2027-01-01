module

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Complex.Basic

/-!
# The convolution of zonal polynomials

For polynomials `f`, `g` and unit vectors `a`, `b` of `ℝᴺ` the average of `f(n·a) g(n·b)` over the
unit vectors `n` is a polynomial in `t = a·b`. This file defines this polynomial `f ⋆ g` by its
values on the powers of `1 + t`, for every real `δ = (N - 1)/2 > 0`:

`(1+t)ᵐ ⋆ (1+t)ⁿ = (δ)ₘ (δ)ₙ / (2δ)ₘ₊ₙ · ∑ₖ C(m,k) C(n,k) k! / (δ)ₖ · 2ᵐ⁺ⁿ⁻ᵏ (1+t)ᵏ`.

It is characterized by `1 ⋆ 1 = 1` and two recursions for the powers of `t`, which express that
the integral of a divergence over the sphere vanishes (`IsZonalPairing`). Pure mathematics; no
physical assumption is used. That `f ⋆ g` is the average over the sphere is in
`SphereZonalConvolution.lean`.

## Main definitions
- `zonalConv δ`: the convolution, a bilinear map on `ℝ[X]`
- `IsZonalPairing δ t E`: the recursions that characterize `(f ⋆ g)(t)`

## Main results
- `zonalConv_pow_pow`: the values on the powers of `1 + X`
- `zonalConv_comm`, `zonalConv_one_one`, `zonalConv_one_pow`
- `isZonalPairing_zonalConv`, `IsZonalPairing.eq_zonalConv`: the characterization
- `derivative_zonalConv`: **the derivative raises the dimension by two**,
  `(f ⋆ g)' = f' ⋆ g' / (2δ + 1)` with the convolution for `δ + 1` on the right

## References
- T. S. Tomar, *Positive correlation of bond energies in the O(3) and O(4) models*, preprint
  (November 2026, version 5), Lemma 4.7,
  https://www.alphaxiv.org/abs/2612.bond-energy-correlation-o3-o4
-/

@[expose] public section

open Polynomial Finset
open scoped Nat

namespace PhysicsMath.Mathematics

/-- The rising factorial `(δ)ₖ = δ (δ+1) ⋯ (δ+k-1)` of a real number. -/
noncomputable def risingFactorial (δ : ℝ) (k : ℕ) : ℝ := (ascPochhammer ℝ k).eval δ

@[simp]
theorem risingFactorial_zero (δ : ℝ) : risingFactorial δ 0 = 1 := by simp [risingFactorial]

theorem risingFactorial_succ (δ : ℝ) (k : ℕ) :
    risingFactorial δ (k + 1) = risingFactorial δ k * (δ + k) :=
  ascPochhammer_succ_eval k δ

theorem risingFactorial_succ' (δ : ℝ) (k : ℕ) :
    risingFactorial δ (k + 1) = δ * risingFactorial (δ + 1) k := by
  simp [risingFactorial, ascPochhammer_succ_left]

theorem risingFactorial_pos {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : 0 < risingFactorial δ k :=
  ascPochhammer_pos k δ hδ

theorem risingFactorial_one (k : ℕ) : risingFactorial 1 k = k ! := by
  rw [risingFactorial, ascPochhammer_eval_one]

theorem risingFactorial_two (k : ℕ) : risingFactorial 2 k = (k + 1)! := by
  have h := risingFactorial_succ' 1 k
  rw [risingFactorial_one, one_mul, one_add_one_eq_two] at h
  exact h.symm

/-- The coefficient of `(1+t)ᵏ` in `(1+t)ᵐ ⋆ (1+t)ⁿ`. -/
noncomputable def zonalCoeff (δ : ℝ) (m n k : ℕ) : ℝ :=
  risingFactorial δ m * risingFactorial δ n / risingFactorial (2 * δ) (m + n)
    * (m.choose k * n.choose k * (k ! / risingFactorial δ k) * (2 ^ (m + n) / 2 ^ k))

theorem zonalCoeff_comm (δ : ℝ) (m n k : ℕ) : zonalCoeff δ m n k = zonalCoeff δ n m k := by
  rw [zonalCoeff, zonalCoeff, add_comm n m]
  ring

theorem zonalCoeff_of_lt_left (δ : ℝ) {m k : ℕ} (n : ℕ) (h : m < k) : zonalCoeff δ m n k = 0 := by
  simp [zonalCoeff, Nat.choose_eq_zero_of_lt h]

theorem zonalCoeff_of_lt_right (δ : ℝ) {n k : ℕ} (m : ℕ) (h : n < k) :
    zonalCoeff δ m n k = 0 := by
  rw [zonalCoeff_comm, zonalCoeff_of_lt_left δ m h]

theorem zonalCoeff_nonneg {δ : ℝ} (hδ : 0 < δ) (m n k : ℕ) : 0 ≤ zonalCoeff δ m n k := by
  have h1 := risingFactorial_pos hδ
  have h2 := risingFactorial_pos (δ := 2 * δ) (by positivity) (m + n)
  have := h1 m; have := h1 n; have := h1 k
  unfold zonalCoeff
  positivity

theorem zonalCoeff_zero_pos {δ : ℝ} (hδ : 0 < δ) (m n : ℕ) : 0 < zonalCoeff δ m n 0 := by
  have h1 := risingFactorial_pos hδ
  have h2 := risingFactorial_pos (δ := 2 * δ) (by positivity) (m + n)
  have := h1 m; have := h1 n
  simp only [zonalCoeff, Nat.choose_zero_right, Nat.cast_one, risingFactorial_zero]
  positivity

/-- The polynomial `(1+t)ᵐ ⋆ (1+t)ⁿ` in the variable `1 + t`. -/
noncomputable def zonalKernel (δ : ℝ) (m n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (min m n + 1), C (zonalCoeff δ m n k) * X ^ k

theorem coeff_zonalKernel (δ : ℝ) (m n k : ℕ) :
    (zonalKernel δ m n).coeff k = zonalCoeff δ m n k := by
  simp only [zonalKernel, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq, ite_eq_left_iff]
  intro h
  rw [mem_range, Nat.lt_succ_iff, le_min_iff, not_and_or, not_le, not_le] at h
  exact (h.elim (zonalCoeff_of_lt_left δ n) (zonalCoeff_of_lt_right δ m)).symm

theorem zonalKernel_comm (δ : ℝ) (m n : ℕ) : zonalKernel δ m n = zonalKernel δ n m := by
  ext k
  rw [coeff_zonalKernel, coeff_zonalKernel, zonalCoeff_comm]

/-- **The convolution of zonal polynomials** for the sphere of `ℝᴺ` with `δ = (N - 1)/2`: the
bilinear map with `(1+t)ᵐ ⋆ (1+t)ⁿ = ∑ₖ zonalCoeff δ m n k (1+t)ᵏ`. -/
noncomputable def zonalConv (δ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (((basisMonomials ℝ).constr ℝ fun m => (basisMonomials ℝ).constr ℝ fun n =>
    zonalKernel δ m n).compl₁₂ (taylor (-1)) (taylor (-1))).compr₂ (taylor 1)

theorem taylor_neg_one_one_add_X_pow (m : ℕ) :
    taylor (-1 : ℝ) ((1 + X) ^ m) = basisMonomials ℝ m := by
  simp [taylor_apply, coe_basisMonomials, monomial_one_right_eq_X_pow]

/-- The values of the convolution on the powers of `1 + X`. -/
theorem zonalConv_pow_pow (δ : ℝ) (m n : ℕ) : zonalConv δ ((1 + X) ^ m) ((1 + X) ^ n)
    = ∑ k ∈ range (min m n + 1), C (zonalCoeff δ m n k) * (1 + X) ^ k := by
  rw [zonalConv, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, taylor_neg_one_one_add_X_pow,
    taylor_neg_one_one_add_X_pow, Module.Basis.constr_basis, Module.Basis.constr_basis,
    zonalKernel, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [taylor_apply]
  simp [add_comm]

/-- Two linear maps on `ℝ[X]` are equal if they agree on the powers of `1 + X`. -/
theorem lhom_ext_one_add_X {V : Type*} [AddCommMonoid V] [Module ℝ V] {φ ψ : ℝ[X] →ₗ[ℝ] V}
    (h : ∀ m : ℕ, φ ((1 + X) ^ m) = ψ ((1 + X) ^ m)) : φ = ψ := by
  have h1 : φ ∘ₗ taylor 1 = ψ ∘ₗ taylor 1 := lhom_ext' fun m => LinearMap.ext_ring (by
    have e : taylor (1 : ℝ) (monomial m 1) = (1 + X) ^ m := by
      rw [monomial_one_right_eq_X_pow, taylor_apply]
      simp [add_comm]
    simp only [LinearMap.comp_apply, e, h])
  refine LinearMap.ext fun f => ?_
  have h2 := LinearMap.congr_fun h1 (taylor (-1) f)
  simpa [taylor_taylor] using h2

/-- Two bilinear maps on `ℝ[X]` are equal if they agree on the powers of `1 + X`. -/
theorem lhom_ext₂_one_add_X {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {φ ψ : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] V}
    (h : ∀ m n : ℕ, φ ((1 + X) ^ m) ((1 + X) ^ n) = ψ ((1 + X) ^ m) ((1 + X) ^ n)) : φ = ψ :=
  lhom_ext_one_add_X fun m => lhom_ext_one_add_X fun n => h m n

theorem zonalConv_comm (δ : ℝ) (f g : ℝ[X]) : zonalConv δ f g = zonalConv δ g f := by
  have h : zonalConv δ = (zonalConv δ).flip := lhom_ext₂_one_add_X fun m n => by
    rw [LinearMap.flip_apply, zonalConv_pow_pow, zonalConv_pow_pow, min_comm]
    exact sum_congr rfl fun k _ => by rw [zonalCoeff_comm]
  conv_lhs => rw [h, LinearMap.flip_apply]

/-- `1 ⋆ (1+t)ⁿ` is the constant `(δ)ₙ / (2δ)ₙ · 2ⁿ`, the average of `(1 + n·b)ⁿ`. -/
theorem zonalConv_one_pow (δ : ℝ) (n : ℕ) : zonalConv δ 1 ((1 + X) ^ n)
    = C (risingFactorial δ n / risingFactorial (2 * δ) n * 2 ^ n) := by
  have h := zonalConv_pow_pow δ 0 n
  rw [pow_zero] at h
  rw [h]
  simp [zonalCoeff]

@[simp]
theorem zonalConv_one_one (δ : ℝ) : zonalConv δ 1 1 = 1 := by
  simpa using zonalConv_one_pow δ 0

/-! ## The recursions -/

/-- The recursion for the coefficients that corresponds to the integral of a divergence. -/
private theorem zonalCoeff_rec {δ : ℝ} (hδ : 0 < δ) (m n k : ℕ) :
    (2 * δ + m + n + 1) * zonalCoeff δ (m + 1) (n + 1) k
      = (2 * δ + 2 * m + n + 1) * zonalCoeff δ m (n + 1) k
        + (n + 1) * zonalCoeff δ (m + 1) n k - (n + 1) * (2 * zonalCoeff δ m n k
          - if k = 0 then 0 else zonalCoeff δ m n (k - 1)) := by
  have h1 := (risingFactorial_pos hδ m).ne'
  have h2 := (risingFactorial_pos hδ n).ne'
  have h3 := (risingFactorial_pos (δ := 2 * δ) (by positivity) (m + n)).ne'
  have h4 : 2 * δ + (m + n) ≠ 0 := by positivity
  have h5 : 2 * δ + (m + n + 1) ≠ 0 := by positivity
  cases k with
  | zero =>
    simp only [zonalCoeff, Nat.choose_zero_right, risingFactorial_succ,
      show m + 1 + (n + 1) = m + n + 1 + 1 by ring, show m + (n + 1) = m + n + 1 by ring,
      show m + 1 + n = m + n + 1 by ring, ite_true]
    push_cast
    field_simp
    ring
  | succ k =>
    have h6 := (risingFactorial_pos hδ k).ne'
    have h7 : δ + k ≠ 0 := by positivity
    have h8 : (k : ℝ) + 1 ≠ 0 := by positivity
    have e : ∀ m : ℕ, (m.choose (k + 1) : ℝ) = m.choose k * (m - k) / (k + 1) := fun m => by
      rw [eq_div_iff h8]
      rcases le_or_gt k m with h | h
      · rw [← Nat.cast_sub h]
        exact_mod_cast Nat.choose_succ_right_eq m k
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    have e' : ∀ m : ℕ, ((m + 1).choose (k + 1) : ℝ) = m.choose k * (m + 1) / (k + 1) :=
      fun m => by
        rw [eq_div_iff h8, mul_comm (m.choose k : ℝ)]
        exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
    simp only [zonalCoeff, risingFactorial_succ, e', e,
      show m + 1 + (n + 1) = m + n + 1 + 1 by ring, show m + (n + 1) = m + n + 1 by ring,
      show m + 1 + n = m + n + 1 by ring, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring

private theorem zonalCoeff_rec_zero {δ : ℝ} (hδ : 0 < δ) (m k : ℕ) :
    (2 * δ + m) * zonalCoeff δ (m + 1) 0 k = (2 * δ + 2 * m) * zonalCoeff δ m 0 k := by
  cases k with
  | zero =>
    have h3 := (risingFactorial_pos (δ := 2 * δ) (by positivity) m).ne'
    have h4 : 2 * δ + m ≠ 0 := by positivity
    simp only [zonalCoeff, Nat.choose_zero_right, risingFactorial_succ, add_zero]
    push_cast
    field_simp
    ring
  | succ k => rw [zonalCoeff_of_lt_right δ _ k.succ_pos, zonalCoeff_of_lt_right δ _ k.succ_pos,
      mul_zero, mul_zero]

/-- The recursion for the values on the powers of `1 + X`. -/
private theorem zonalConv_rec {δ : ℝ} (hδ : 0 < δ) (m n : ℕ) :
    (2 * δ + m + n) • zonalConv δ ((1 + X) ^ (m + 1)) ((1 + X) ^ n)
      = (2 * δ + 2 * m + n) • zonalConv δ ((1 + X) ^ m) ((1 + X) ^ n)
        + (n : ℝ) • (zonalConv δ ((1 + X) ^ (m + 1)) ((1 + X) ^ (n - 1))
          - (1 - X) * zonalConv δ ((1 + X) ^ m) ((1 + X) ^ (n - 1))) := by
  have e : ∀ m n, zonalConv δ ((1 + X) ^ m) ((1 + X) ^ n) = taylor 1 (zonalKernel δ m n) := by
    intro m n
    rw [zonalConv, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      taylor_neg_one_one_add_X_pow, taylor_neg_one_one_add_X_pow, Module.Basis.constr_basis,
      Module.Basis.constr_basis]
  have e2 : (1 - X : ℝ[X]) = taylor 1 (C 2 - X) := by
    rw [map_sub, taylor_C, taylor_X, show (2 : ℝ) = 1 + 1 by norm_num, C_add, C_1]
    ring
  simp only [e, e2, ← taylor_mul, ← map_smul, ← map_sub, ← map_add]
  congr 1
  ext k
  cases n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, zero_smul, smul_eq_C_mul, coeff_C_mul, coeff_zonalKernel]
    exact zonalCoeff_rec_zero hδ m k
  | succ n =>
    have h := zonalCoeff_rec hδ m n k
    simp only [Nat.add_sub_cancel, smul_eq_C_mul, coeff_C_mul, coeff_add, coeff_sub, sub_mul,
      coeff_zonalKernel]
    push_cast
    cases k with
    | zero =>
      simp only [ite_true, coeff_X_mul_zero] at h ⊢
      linear_combination h
    | succ k =>
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, coeff_X_mul,
        coeff_zonalKernel] at h ⊢
      linear_combination h

/-- The recursions that characterize the values `E f g = (f ⋆ g)(t)`. They say that the integral
of a divergence over the sphere vanishes: `E (Xⁱ) (Xʲ)` is the average of `(n·a)ⁱ (n·b)ʲ`. -/
structure IsZonalPairing (δ : ℝ) (t : ℂ) (E : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℂ) : Prop where
  /-- The measure is normalized. -/
  one : E 1 1 = 1
  /-- The divergence in the direction of `a`. -/
  left (i j : ℕ) : (2 * δ + i + j : ℂ) * E (X ^ (i + 1)) (X ^ j)
    = i * E (X ^ (i - 1)) (X ^ j) + j * t * E (X ^ i) (X ^ (j - 1))
  /-- The divergence in the direction of `b`. -/
  right (i j : ℕ) : (2 * δ + i + j : ℂ) * E (X ^ i) (X ^ (j + 1))
    = j * E (X ^ i) (X ^ (j - 1)) + i * t * E (X ^ (i - 1)) (X ^ j)

/-- The recursions have only one solution. -/
theorem IsZonalPairing.unique {δ : ℝ} (hδ : 0 < δ) {t : ℂ} {E E' : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℂ}
    (h : IsZonalPairing δ t E) (h' : IsZonalPairing δ t E') : E = E' := by
  have hne : ∀ i j : ℕ, (2 * δ + i + j : ℂ) ≠ 0 := fun i j => by
    have : 2 * δ + i + j ≠ 0 := by positivity
    exact_mod_cast this
  have key : ∀ N i j : ℕ, i + j = N → E (X ^ i) (X ^ j) = E' (X ^ i) (X ^ j) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro i j hij
      have ih' : ∀ i' j', i' + j' < i + j → E (X ^ i') (X ^ j') = E' (X ^ i') (X ^ j') :=
        fun i' j' hlt => ih _ (hij ▸ hlt) i' j' rfl
      rcases i with _ | i
      · rcases j with _ | j
        · rw [pow_zero, h.one, h'.one]
        · refine mul_left_cancel₀ (hne 0 j) ?_
          rw [h.right, h'.right, ih' 0 (j - 1) (by omega)]
          simp
      · refine mul_left_cancel₀ (hne i j) ?_
        rw [h.left, h'.left, ih' (i - 1) j (by omega), ih' i (j - 1) (by omega)]
  refine lhom_ext' fun i => LinearMap.ext_ring (lhom_ext' fun j => LinearMap.ext_ring ?_)
  simpa only [LinearMap.comp_apply, monomial_one_right_eq_X_pow] using key _ i j rfl

/-- The divergence relation for all polynomials. -/
private theorem zonalConv_divergence {δ : ℝ} (hδ : 0 < δ) (f g : ℝ[X]) :
    (2 * δ) • zonalConv δ (X * f) g + zonalConv δ (X * (X * derivative f)) g
        + zonalConv δ (X * f) (X * derivative g)
      = zonalConv δ (derivative f) g + X * zonalConv δ f (derivative g) := by
  set P : ℝ[X] →ₗ[ℝ] ℝ[X] := LinearMap.mulLeft ℝ X with hP
  set D : ℝ[X] →ₗ[ℝ] ℝ[X] := derivative with hD
  have h : (2 * δ) • (zonalConv δ ∘ₗ P) + zonalConv δ ∘ₗ P ∘ₗ P ∘ₗ D
      + (zonalConv δ ∘ₗ P).compl₂ (P ∘ₗ D)
      = zonalConv δ ∘ₗ D + ((zonalConv δ).compl₂ D).compr₂ P := by
    refine lhom_ext₂_one_add_X fun m n => ?_
    have hd : ∀ m : ℕ, derivative ((1 + X : ℝ[X]) ^ m) = (m : ℝ) • (1 + X) ^ (m - 1) := fun m => by
      rw [derivative_pow, derivative_add, derivative_one, derivative_X, zero_add, mul_one,
        smul_eq_C_mul]
    have hx : ∀ m : ℕ, X * (1 + X : ℝ[X]) ^ m = (1 + X) ^ (m + 1) - (1 + X) ^ m := fun m => by ring
    have hxd : ∀ m : ℕ, X * ((m : ℝ) • (1 + X : ℝ[X]) ^ (m - 1))
        = (m : ℝ) • ((1 + X) ^ m - (1 + X) ^ (m - 1)) := fun m => by
      rcases m with _ | m
      · simp
      · rw [mul_smul_comm, Nat.add_sub_cancel, hx]
    have hxxd : X * ((m : ℝ) • ((1 + X : ℝ[X]) ^ m - (1 + X) ^ (m - 1)))
        = (m : ℝ) • ((1 + X) ^ (m + 1) - (2 : ℝ) • (1 + X) ^ m + (1 + X) ^ (m - 1)) := by
      rw [mul_smul_comm, mul_sub, hx, two_smul]
      rcases m with _ | m
      · simp
      · rw [Nat.add_sub_cancel, hx]
        congr 1
        ring
    have hrec := zonalConv_rec hδ m n
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.compl₂_apply, LinearMap.compr₂_apply, hP, hD, LinearMap.mulLeft_apply, hd, hxd,
      hxxd]
    simp only [hx, map_smul, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply]
    simp only [smul_eq_C_mul, C_add, C_mul, map_natCast, map_ofNat] at hrec ⊢
    linear_combination hrec
  have h2 := LinearMap.congr_fun (LinearMap.congr_fun h f) g
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.compl₂_apply, LinearMap.compr₂_apply, hP, hD, LinearMap.mulLeft_apply] using h2

/-- **The convolution satisfies the recursions**: `(f ⋆ g)(t)` at every complex `t`. -/
theorem isZonalPairing_zonalConv {δ : ℝ} (hδ : 0 < δ) (t : ℂ) :
    IsZonalPairing δ t ((zonalConv δ).compr₂ (aeval t).toLinearMap) := by
  have hX : ∀ i : ℕ, X * derivative (X ^ i : ℝ[X]) = (i : ℝ) • X ^ i := fun i => by
    rw [derivative_X_pow, smul_eq_C_mul]
    rcases i with _ | i
    · simp
    · rw [Nat.add_sub_cancel]; ring
  have hd : ∀ i : ℕ, derivative (X ^ i : ℝ[X]) = (i : ℝ) • X ^ (i - 1) := fun i => by
    rw [derivative_X_pow, smul_eq_C_mul]
  have left : ∀ i j : ℕ, (2 * δ + i + j : ℂ) * aeval t (zonalConv δ (X ^ (i + 1)) (X ^ j))
      = i * aeval t (zonalConv δ (X ^ (i - 1)) (X ^ j))
        + j * t * aeval t (zonalConv δ (X ^ i) (X ^ (j - 1))) := by
    intro i j
    have h := congrArg (aeval t) (zonalConv_divergence hδ (X ^ i) (X ^ j))
    rw [hX, hX, hd, hd, mul_smul_comm, ← pow_succ'] at h
    simp only [map_smul, LinearMap.smul_apply, map_add, map_mul, aeval_X,
      Complex.real_smul] at h
    push_cast at h
    linear_combination h
  refine ⟨by simp, left, fun i j => ?_⟩
  simp only [LinearMap.compr₂_apply, AlgHom.toLinearMap_apply]
  rw [zonalConv_comm, zonalConv_comm δ _ (X ^ (j - 1)), zonalConv_comm δ _ (X ^ j), ← left]
  ring

/-- **The characterization**: a solution of the recursions is the value of the convolution. -/
theorem IsZonalPairing.eq_zonalConv {δ : ℝ} (hδ : 0 < δ) {t : ℂ}
    {E : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℂ} (h : IsZonalPairing δ t E) (f g : ℝ[X]) :
    E f g = aeval t (zonalConv δ f g) := by
  rw [h.unique hδ (isZonalPairing_zonalConv hδ t), LinearMap.compr₂_apply,
    AlgHom.toLinearMap_apply]

/-! ## The derivative -/

/-- **The derivative raises the dimension by two**: `(f ⋆ g)' = f' ⋆ g' / (2δ + 1)`, with the
convolution for `δ + 1` on the right. Here `2δ + 1` is the number `N` of components. -/
theorem derivative_zonalConv {δ : ℝ} (hδ : 0 < δ) (f g : ℝ[X]) :
    derivative (zonalConv δ f g)
      = (2 * δ + 1)⁻¹ • zonalConv (δ + 1) (derivative f) (derivative g) := by
  have h : (zonalConv δ).compr₂ derivative
      = (2 * δ + 1)⁻¹ • (zonalConv (δ + 1)).compl₁₂ derivative derivative := by
    refine lhom_ext₂_one_add_X fun m n => ?_
    have hd : ∀ m : ℕ, derivative ((1 + X : ℝ[X]) ^ m) = (m : ℝ) • (1 + X) ^ (m - 1) := fun m => by
      rw [derivative_pow, derivative_add, derivative_one, derivative_X, zero_add, mul_one,
        smul_eq_C_mul]
    simp only [LinearMap.compr₂_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply, hd, map_smul,
      zonalConv_pow_pow, derivative_sum, derivative_C_mul]
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_smul, mul_zero, add_zero]
    rcases m with _ | m
    · simp
    rcases n with _ | n
    · simp
    simp only [Nat.add_sub_cancel, Nat.succ_min_succ, smul_sum, smul_eq_C_mul, ← mul_assoc, ← C_mul]
    refine sum_congr rfl fun k _ => ?_
    congr 2
    have h1 := (risingFactorial_pos (δ := δ + 1) (by positivity) k).ne'
    have h2 := (risingFactorial_pos (δ := 2 * δ + 1 + 1) (by positivity) (m + n)).ne'
    have h3 : 2 * δ + 1 ≠ 0 := by positivity
    have e : ∀ m : ℕ, ((m + 1).choose (k + 1) : ℝ) = m.choose k * (m + 1) / (k + 1) :=
      fun m => by
        rw [eq_div_iff (by positivity), mul_comm (m.choose k : ℝ)]
        exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
    simp only [zonalCoeff, show m + 1 + (n + 1) = m + n + 1 + 1 by ring, risingFactorial_succ', e,
      Nat.factorial_succ, show 2 * (δ + 1) = 2 * δ + 1 + 1 by ring]
    push_cast
    field_simp
    ring
  exact LinearMap.congr_fun (LinearMap.congr_fun h f) g

end PhysicsMath.Mathematics
