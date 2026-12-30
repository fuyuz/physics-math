module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.Mathematics.CooperativeSystem
public import PhysicsMath.Mathematics.CycleSteps

/-!
# The walk on the ring `ℤ/N`

The distribution `q_τ(k) = N⁻¹ ∑_m χ(mk) e^{-τ(1 - γ Re χ(m))}` of a walk on the cycle that jumps
to each neighbour at rate `γ/2` and leaves a site at rate `1`, its Fourier transform, and its
diffusive spreading. Pure analysis; no physical assumption is used.

## Main definitions
- `ringKernel N γ τ k`

## Main results
- `ringKernel_time_zero`, `hasDerivAt_ringKernel`
- `ringKernel_nonneg`, `sum_ringKernel_mul_re`, `sum_ringKernel`
- `sum_ringKernel_mul_sq_le`: the mean square distance is at most `π² τ/4`
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.Mathematics

variable {N : ℕ} [NeZero N]

/-- The distribution `q_τ(k)` of the walk on the ring that satisfies `q' = -q + (γ/2)(q(k-1) +
q(k+1))` and starts at `0`. -/
noncomputable def ringKernel (N : ℕ) [NeZero N] (γ τ : ℝ) (k : ZMod N) : ℝ :=
  (∑ m : ZMod N, (ZMod.stdAddChar (m * k)).re
    * exp (-τ * (1 - γ * (ZMod.stdAddChar m).re))) / N

theorem ringKernel_time_zero (γ : ℝ) (k : ZMod N) :
    ringKernel N γ 0 k = if k = 0 then 1 else 0 := by
  have h := AddChar.sum_mulShift k (ZMod.isPrimitive_stdAddChar N)
  unfold ringKernel
  simp only [neg_zero, zero_mul, exp_zero, mul_one]
  rw [← Complex.re_sum, h, ZMod.card]
  split_ifs
  · rw [Complex.natCast_re, div_self (Nat.cast_ne_zero.2 (NeZero.ne N))]
  · simp

theorem re_stdAddChar_neighbours (a b : ZMod N) :
    (ZMod.stdAddChar (a - b)).re + (ZMod.stdAddChar (a + b)).re
      = 2 * (ZMod.stdAddChar b).re * (ZMod.stdAddChar a).re := by
  have hconj : ZMod.stdAddChar (-b) = (starRingEnd ℂ) (ZMod.stdAddChar b) :=
    AddChar.map_neg_eq_conj _ _
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hconj, Complex.mul_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem hasDerivAt_ringKernel (γ τ : ℝ) (k : ZMod N) :
    HasDerivAt (fun τ => ringKernel N γ τ k)
      (-ringKernel N γ τ k + γ / 2 * (ringKernel N γ τ (k - 1) + ringKernel N γ τ (k + 1))) τ := by
  have h : ∀ m : ZMod N, HasDerivAt
      (fun τ => (ZMod.stdAddChar (m * k)).re * exp (-τ * (1 - γ * (ZMod.stdAddChar m).re)))
      ((ZMod.stdAddChar (m * k)).re * (exp (-τ * (1 - γ * (ZMod.stdAddChar m).re))
        * -(1 - γ * (ZMod.stdAddChar m).re))) τ := fun m => by
    have he := (((hasDerivAt_id τ).neg).mul_const (1 - γ * (ZMod.stdAddChar m).re)).exp
    simp only [id, Pi.neg_apply, neg_one_mul] at he
    exact he.const_mul _
  unfold ringKernel
  refine ((HasDerivAt.fun_sum fun m _ => h m).div_const _).congr_deriv ?_
  simp only [← add_div, mul_div_assoc', ← neg_div]
  congr 1
  rw [← sum_add_distrib, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have hn := re_stdAddChar_neighbours (m * k) m
  rw [show m * (k - 1) = m * k - m by ring, show m * (k + 1) = m * k + m by ring]
  linear_combination (-(γ / 2) * exp (-τ * (1 - γ * (ZMod.stdAddChar m).re))) * hn

theorem re_stdAddChar_intCast (z : ℤ) :
    (ZMod.stdAddChar (z : ZMod N)).re = cos (2 * π * z / N) := by
  rw [ZMod.stdAddChar_coe]
  have e : 2 * (π : ℂ) * Complex.I * z / N = ((2 * π * z / N : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_ofReal_mul_I_re]

theorem re_stdAddChar (m : ZMod N) : (ZMod.stdAddChar m).re = cos (2 * π * m.val / N) := by
  have h := re_stdAddChar_intCast (N := N) (m.val : ℤ)
  rwa [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h

theorem ringKernel_neg (γ τ : ℝ) (k : ZMod N) : ringKernel N γ τ (-k) = ringKernel N γ τ k := by
  unfold ringKernel
  refine congrArg (· / (N : ℝ)) (sum_congr rfl fun m _ => ?_)
  rw [mul_neg, AddChar.map_neg_eq_conj, Complex.conj_re]

theorem ringKernel_nonneg {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (k : ZMod N) :
    0 ≤ ringKernel N γ τ k := by
  refine nonneg_of_cooperative (K := fun _ => cycleMatrix 1 (γ / 2))
    (q := fun u k => ringKernel N γ u k) (τ := τ) (fun _ _ => continuousOn_const)
    (fun _ _ i j hij => cycleMatrix_nonneg (by positivity) hij) (fun u _ i => ?_) (fun i => ?_)
    τ ⟨hτ, le_rfl⟩ k
  · refine (hasDerivAt_ringKernel γ u i).hasDerivWithinAt.congr_deriv ?_
    rw [sum_cycleMatrix_mul]
    ring
  · rw [ringKernel_time_zero]
    split_ifs <;> norm_num

/-- The Fourier transform of the walk on the ring. -/
theorem sum_ringKernel_mul_re (γ τ : ℝ) (l : ZMod N) :
    ∑ k, ringKernel N γ τ k * (ZMod.stdAddChar (l * k)).re
      = exp (-τ * (1 - γ * (ZMod.stdAddChar l).re)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have horth : ∀ a : ZMod N, ∑ k, (ZMod.stdAddChar (a * k)).re = if a = 0 then (N : ℝ) else 0 := by
    intro a
    have h := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar N)
    rw [ZMod.card] at h
    simp only [← Complex.re_sum, mul_comm a, h]
    split_ifs <;> simp
  have hprod : ∀ m k : ZMod N, (ZMod.stdAddChar (m * k)).re * (ZMod.stdAddChar (l * k)).re
      = ((ZMod.stdAddChar ((m - l) * k)).re + (ZMod.stdAddChar ((m + l) * k)).re) / 2 := by
    intro m k
    rw [sub_mul, add_mul, re_stdAddChar_neighbours]
    ring
  set e : ZMod N → ℝ := fun m => exp (-τ * (1 - γ * (ZMod.stdAddChar m).re)) with he
  have h1 : ∑ k, ringKernel N γ τ k * (ZMod.stdAddChar (l * k)).re
      = (∑ m, e m * ∑ k, (ZMod.stdAddChar (m * k)).re * (ZMod.stdAddChar (l * k)).re) / N := by
    simp only [ringKernel, div_mul_eq_mul_div, ← sum_div, sum_mul, mul_sum]
    rw [sum_comm]
    refine congrArg (· / (N : ℝ)) (sum_congr rfl fun m _ => sum_congr rfl fun k _ => ?_)
    simp only [he]
    ring
  have hneg : e (-l) = e l := by
    simp only [he, AddChar.map_neg_eq_conj, Complex.conj_re]
  simp only [h1, hprod, ← sum_div, sum_add_distrib, horth, sub_eq_zero, add_eq_zero_iff_eq_neg,
    mul_div_assoc', mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', Finset.mem_univ,
    ite_true, hneg]
  simp only [he]
  field_simp
  ring

theorem sum_ringKernel (τ : ℝ) : ∑ k, ringKernel N 1 τ k = 1 := by
  have h := sum_ringKernel_mul_re (N := N) 1 τ 0
  simpa using h

theorem ringKernel_le_one {τ : ℝ} (hτ : 0 ≤ τ) (k : ZMod N) : ringKernel N 1 τ k ≤ 1 :=
  (single_le_sum (fun k _ => ringKernel_nonneg zero_le_one hτ k) (mem_univ k)).trans_eq
    (sum_ringKernel τ)

/-- Integers that lie closer together than `N` are distinct modulo `N`. -/
theorem injOn_intCast_zmod {N : ℕ} {s : Finset ℤ} (h : ∀ a ∈ s, ∀ b ∈ s, |b - a| < N) :
    Set.InjOn (fun j : ℤ => (j : ZMod N)) s := by
  intro a ha b hb hab
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).1 hab
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (h a ha b hb)
  omega

/-- The walk on the ring spreads diffusively, uniformly in the size of the ring. -/
theorem sum_ringKernel_mul_sq_le {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ k : ZMod N, ringKernel N 1 τ k * (k.valMinAbs : ℝ) ^ 2 ≤ π ^ 2 * τ / 4 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_neZero N)
  have hcos : ∀ k : ZMod N, (ZMod.stdAddChar (1 * k)).re = cos (2 * π * k.valMinAbs / N) := by
    intro k
    rw [one_mul, ← re_stdAddChar_intCast, ZMod.coe_valMinAbs]
  have hlow : ∀ k : ZMod N, 8 * (k.valMinAbs : ℝ) ^ 2 / N ^ 2
      ≤ 1 - cos (2 * π * k.valMinAbs / N) := by
    intro k
    have hb : |(k.valMinAbs : ℝ)| * 2 ≤ N := by
      have h := k.natAbs_valMinAbs_le
      have h2 : k.valMinAbs.natAbs * 2 ≤ N := by omega
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast h2
    have hx : |2 * π * k.valMinAbs / N| ≤ π := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_of_pos hN,
        div_le_iff₀ hN]
      nlinarith [pi_pos]
    have h := cos_le_one_sub_mul_cos_sq hx
    have e : 2 / π ^ 2 * (2 * π * k.valMinAbs / N) ^ 2 = 8 * (k.valMinAbs : ℝ) ^ 2 / N ^ 2 := by
      have := pi_pos.ne'
      field_simp
      ring
    rw [e] at h
    linarith
  have h1 : ∑ k : ZMod N, ringKernel N 1 τ k * (8 * (k.valMinAbs : ℝ) ^ 2 / N ^ 2)
      ≤ 1 - exp (-τ * (1 - cos (2 * π / N))) := by
    refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hlow k)
      (ringKernel_nonneg zero_le_one hτ k)).trans_eq ?_
    simp only [← hcos, mul_sub, mul_one, sum_sub_distrib]
    rw [sum_ringKernel, sum_ringKernel_mul_re, one_mul]
    have h := re_stdAddChar_intCast (N := N) 1
    rw [Int.cast_one, Int.cast_one, mul_one] at h
    rw [h]
    ring_nf
  have h2 : 1 - exp (-τ * (1 - cos (2 * π / N))) ≤ τ * ((2 * π / N) ^ 2 / 2) := by
    have h3 := add_one_le_exp (-τ * (1 - cos (2 * π / N)))
    have h4 := one_sub_sq_div_two_le_cos (x := 2 * π / N)
    have h5 := mul_le_mul_of_nonneg_left (show 1 - cos (2 * π / N) ≤ (2 * π / N) ^ 2 / 2 by
      linarith) hτ
    linarith
  have e : ∑ k : ZMod N, ringKernel N 1 τ k * (8 * (k.valMinAbs : ℝ) ^ 2 / N ^ 2)
      = 8 / N ^ 2 * ∑ k : ZMod N, ringKernel N 1 τ k * (k.valMinAbs : ℝ) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have e2 : τ * ((2 * π / N) ^ 2 / 2) = 8 / N ^ 2 * (π ^ 2 * τ / 4) := by
    field_simp
    ring
  have h := h1.trans h2
  rw [e, e2] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- **The walk on the ring stays near the start**, uniformly in the size of the ring: a sum over
the ring, with weights of absolute value at most `1`, differs from the sum over the window
`|j| ≤ K` by at most `π² τ / (4 (K + 1))`. -/
theorem abs_sum_ringKernel_sub_window_le {τ : ℝ} (hτ : 0 ≤ τ) {g : ZMod N → ℝ}
    (hg : ∀ k, |g k| ≤ 1) {K : ℕ} (hK : 2 * K + 1 ≤ N) :
    |(∑ k, ringKernel N 1 τ k * g k)
        - ∑ j ∈ Finset.Icc (-(K : ℤ)) K, ringKernel N 1 τ j * g j|
      ≤ π ^ 2 * τ / 4 / (K + 1) := by
  set S := (Finset.Icc (-(K : ℤ)) K).image (fun j : ℤ => (j : ZMod N)) with hS
  have hinj : Set.InjOn (fun j : ℤ => (j : ZMod N)) (Finset.Icc (-(K : ℤ)) K) :=
    injOn_intCast_zmod fun a ha b hb => by
      rw [Finset.mem_Icc] at ha hb
      rw [abs_lt]
      omega
  have hWS : ∑ j ∈ Finset.Icc (-(K : ℤ)) K, ringKernel N 1 τ j * g j
      = ∑ k ∈ S, ringKernel N 1 τ k * g k :=
    (sum_image (f := fun k => ringKernel N 1 τ k * g k) hinj).symm
  have hfar : ∀ k ∈ Finset.univ \ S, ((K : ℝ) + 1) ≤ (k.valMinAbs : ℝ) ^ 2 := by
    intro k hk
    have h : (K : ℤ) + 1 ≤ |k.valMinAbs| := by
      by_contra hc
      have hc' := abs_le.1 (show |k.valMinAbs| ≤ K by omega)
      exact (Finset.mem_sdiff.1 hk).2 (Finset.mem_image.2
        ⟨k.valMinAbs, Finset.mem_Icc.2 hc', ZMod.coe_valMinAbs k⟩)
    have h2 : (K : ℤ) + 1 ≤ k.valMinAbs ^ 2 := by
      rw [← sq_abs]
      exact h.trans (le_self_pow₀ (by omega) two_ne_zero)
    exact_mod_cast h2
  rw [hWS, ← sum_sdiff_eq_sub (Finset.subset_univ S), le_div_iff₀ (by positivity)]
  refine le_trans ?_ (sum_ringKernel_mul_sq_le (N := N) hτ)
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
    fun k _ _ => mul_nonneg (ringKernel_nonneg zero_le_one hτ k) (sq_nonneg _))
  rw [abs_mul, abs_of_nonneg (ringKernel_nonneg zero_le_one hτ k)]
  exact mul_le_mul (mul_le_of_le_one_right (ringKernel_nonneg zero_le_one hτ k) (hg k))
    (hfar k hk) (by positivity) (ringKernel_nonneg zero_le_one hτ k)

end PhysicsMath.Mathematics
