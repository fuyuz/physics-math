module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Doubling on the circle: separation of orbits and relaxation of densities

The map `x ↦ 2x` on the circle of length one doubles small distances at every step. The same
stretching removes every smooth initial uncertainty: a Lipschitz density on `[0, 1]` approaches
the uniform one like `2^{-n}`, at the rate at which neighbouring points separate.

## Physical assumptions
The map is a model, not derived from mechanics. Time is discrete. It is not invertible; the chain
of baker's maps (`StatisticalMechanics/Irreversibility/Multibaker.lean`) is a reversible
extension of it.

## Main definitions
- `doublingTransfer`: the density after one step, `Pρ(x) = (ρ(x/2) + ρ((x+1)/2))/2`

## Main results
- `dist_iterate_doubling`: distances are multiplied by `2^n` while they stay small
- `integral_comp_two_mul`: `Pρ` is the density of `2x mod 1`
- `iterate_doublingTransfer`: the density after `n` steps
- `abs_iterate_doublingTransfer_sub_le`: **exponential relaxation** to the uniform density

## References
- R. M. May, *Simple mathematical models with very complicated dynamics*, Nature **261**, 459
  (1976)
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped NNReal

namespace PhysicsMath.ClassicalMechanics.Chaos

/-- **Sensitive dependence**: the distance of two orbits is multiplied by `2^n` as long as the
product stays at most `1/2`. -/
theorem dist_iterate_doubling (n : ℕ) {x y : UnitAddCircle} (h : 2 ^ n * dist x y ≤ 1 / 2) :
    dist ((fun z : UnitAddCircle => 2 • z)^[n] x) ((fun z : UnitAddCircle => 2 • z)^[n] y)
      = 2 ^ n * dist x y := by
  have hit : ∀ z : UnitAddCircle, (fun z : UnitAddCircle => 2 • z)^[n] z = 2 ^ n • z :=
    fun z => by rw [smul_iterate]
  rw [hit, hit, dist_eq_norm, dist_eq_norm, ← smul_sub]
  rw [dist_eq_norm] at h
  generalize x - y = u at h ⊢
  -- a representative of the difference of smallest size
  obtain ⟨a, rfl, ha⟩ : ∃ a : ℝ, (a : UnitAddCircle) = u ∧ ‖u‖ = |a| := by
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective u
    refine ⟨b - round b, ?_, ?_⟩
    · have hr : ((round b : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff 1).2 ⟨round b, by simp⟩
      rw [AddCircle.coe_sub, hr, sub_zero]
    · rw [UnitAddCircle.norm_eq]
  rw [ha] at h ⊢
  have h2 : |2 ^ n * a| = 2 ^ n * |a| := by rw [abs_mul, abs_pow, abs_two]
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← h2,
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rwa [h2, abs_one])]

/-- The density of `2x mod 1` when `x` has the density `ρ`. -/
noncomputable def doublingTransfer (ρ : ℝ → ℝ) (x : ℝ) : ℝ := (ρ (x / 2) + ρ ((x + 1) / 2)) / 2

/-- **The transfer operator** gives the density after one step: the mean of a periodic function
of the new state is its integral against `Pρ`. -/
theorem integral_comp_two_mul {ρ g : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 1)) (hg : Continuous g)
    (hper : g.Periodic 1) :
    ∫ x in (0 : ℝ)..1, g (2 * x) * ρ x = ∫ x in (0 : ℝ)..1, g x * doublingTransfer ρ x := by
  have hc : ContinuousOn (fun x => g (2 * x) * ρ x) (Icc 0 1) :=
    (hg.comp (continuous_const.mul continuous_id)).continuousOn.mul hρ
  have hi : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun x => g (2 * x) * ρ x) volume a b := fun a b ha hb =>
    (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hL : ∫ x in (0 : ℝ)..1 / 2, g (2 * x) * ρ x
      = ∫ y in (0 : ℝ)..1, g y * ρ (y / 2) / 2 := by
    have e : (fun x => g (2 * x) * ρ x) = fun x => (fun y => g y * ρ (y / 2)) (2 * x) := by
      funext x
      simp only [mul_div_cancel_left₀ x (two_ne_zero' ℝ)]
    rw [e, intervalIntegral.integral_comp_mul_left (fun y => g y * ρ (y / 2)) two_ne_zero,
      intervalIntegral.integral_div, mul_zero, mul_one_div_cancel (two_ne_zero' ℝ), smul_eq_mul,
      inv_mul_eq_div]
  have hR : ∫ x in (1 / 2 : ℝ)..1, g (2 * x) * ρ x
      = ∫ y in (0 : ℝ)..1, g y * ρ ((y + 1) / 2) / 2 := by
    have e : (fun x => g (2 * x) * ρ x)
        = fun x => (fun y => g y * ρ ((y + 1) / 2)) (2 * x - 1) := by
      funext x
      have h2 : g (2 * x - 1) = g (2 * x) := hper.sub_eq _
      simp only [sub_add_cancel, mul_div_cancel_left₀ x (two_ne_zero' ℝ), h2]
    rw [e, intervalIntegral.integral_comp_mul_sub (fun y => g y * ρ ((y + 1) / 2)) two_ne_zero,
      intervalIntegral.integral_div, mul_one_div_cancel (two_ne_zero' ℝ), mul_one, sub_self,
      smul_eq_mul, inv_mul_eq_div]
    norm_num
  have hρ' : ∀ f : ℝ → ℝ, Continuous f → MapsTo f (Icc 0 1) (Icc 0 1) →
      IntervalIntegrable (fun y => g y * ρ (f y) / 2) volume 0 1 := fun f hf hm =>
    ((hg.continuousOn.mul (hρ.comp hf.continuousOn hm)).div_const 2).intervalIntegrable_of_Icc
      zero_le_one
  have i1 := hρ' (fun y => y / 2) (by fun_prop) fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have i2 := hρ' (fun y => (y + 1) / 2) (by fun_prop) fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 _ h0 hh) (hi _ 1 hh h1), hL, hR,
    ← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [doublingTransfer]
  ring

/-- **The density after `n` steps** is the mean over the `2^n` preimages. -/
theorem iterate_doublingTransfer (n : ℕ) (ρ : ℝ → ℝ) (x : ℝ) :
    doublingTransfer^[n] ρ x = (∑ k ∈ range (2 ^ n), ρ ((x + k) / 2 ^ n)) / 2 ^ n := by
  induction n generalizing ρ with
  | zero => simp
  | succ n ih =>
    have h : ∀ k : ℕ, doublingTransfer ρ ((x + k) / 2 ^ n)
        = (ρ ((x + k) / 2 ^ (n + 1)) + ρ ((x + (2 ^ n + k : ℕ)) / 2 ^ (n + 1))) / 2 := by
      intro k
      have h1 : (x + k) / 2 ^ n / 2 = (x + k) / 2 ^ (n + 1) := by rw [pow_succ, div_div]
      have h2 : ((x + k) / 2 ^ n + 1) / 2 = (x + (2 ^ n + k : ℕ)) / 2 ^ (n + 1) := by
        push_cast
        field_simp
        ring
      rw [doublingTransfer, h1, h2]
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
    rw [Function.iterate_succ_apply, ih]
    simp only [h]
    rw [← sum_div, sum_add_distrib, div_div, ← pow_succ']
    conv_rhs => rw [h2, sum_range_add]

/-- **Exponential loss of memory**: for a density with Lipschitz constant `L` on `[0, 1]`, after
`n` steps the density differs from the uniform one (with the same total mass) by at most
`L 2^{-n}`. -/
theorem abs_iterate_doublingTransfer_sub_le {ρ : ℝ → ℝ} {L : ℝ≥0}
    (hρ : LipschitzOnWith L ρ (Icc 0 1)) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |doublingTransfer^[n] ρ x - ∫ y in (0 : ℝ)..1, ρ y| ≤ L / 2 ^ n := by
  set N : ℝ := 2 ^ n with hN
  have hN0 : 0 < N := by positivity
  have hmem : ∀ k : ℕ, k < 2 ^ n → ∀ y ∈ Icc (0 : ℝ) 1, (y + k) / N ∈ Icc (0 : ℝ) 1 := by
    intro k hk y hy
    have hk' : (k : ℝ) + 1 ≤ N := by
      rw [hN]
      exact_mod_cast hk
    refine ⟨div_nonneg (add_nonneg hy.1 k.cast_nonneg) hN0.le, (div_le_one hN0).2 ?_⟩
    linarith [hy.2]
  have hcell : ∀ k : ℕ, k < 2 ^ n → IntervalIntegrable ρ volume (k / N) ((k + 1 : ℕ) / N) := by
    intro k hk
    have h1 := hmem k hk 0 (by norm_num)
    have h2 := hmem k hk 1 (by norm_num)
    rw [zero_add] at h1
    rw [add_comm, ← Nat.cast_add_one] at h2
    exact (hρ.continuousOn.mono (uIcc_subset_Icc h1 h2)).intervalIntegrable
  have hsum : ∫ y in (0 : ℝ)..1, ρ y
      = ∑ k ∈ range (2 ^ n), ∫ y in (k / N : ℝ)..((k + 1 : ℕ) / N), ρ y := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / N) hcell,
      Nat.cast_zero, zero_div, Nat.cast_pow, Nat.cast_ofNat, ← hN, div_self hN0.ne']
  have hterm : ∀ k ∈ range (2 ^ n),
      |ρ ((x + k) / N) / N - ∫ y in (k / N : ℝ)..((k + 1 : ℕ) / N), ρ y| ≤ L / N / N := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hlen : ((k + 1 : ℕ) : ℝ) / N - k / N = 1 / N := by
      rw [Nat.cast_add_one]
      ring
    have hconst : ρ ((x + k) / N) / N
        = ∫ _ in (k / N : ℝ)..((k + 1 : ℕ) / N), ρ ((x + k) / N) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul, one_div_mul_eq_div]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hcell k hk),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L / N) fun y hy => ?_).trans_eq
      ?_
    · have hle : (k : ℝ) / N ≤ (k + 1 : ℕ) / N := by
        gcongr
        exact k.le_succ
      rw [uIoc_of_le hle] at hy
      have h1 := (div_lt_iff₀ hN0).1 hy.1
      have h2 := (le_div_iff₀ hN0).1 hy.2
      rw [Nat.cast_add_one] at h2
      have hz : y * N - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hy' := hmem k hk _ hz
      rw [sub_add_cancel, mul_div_cancel_right₀ _ hN0.ne'] at hy'
      refine (hρ.norm_sub_le (hmem k hk x hx) hy').trans ?_
      rw [div_eq_mul_one_div (L : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
      have h3 : (x + k) / N - y = (x - (y * N - k)) / N := by
        field_simp
        ring
      rw [h3, Real.norm_eq_abs, abs_div, abs_of_pos hN0]
      gcongr
      exact abs_le.2 ⟨by linarith [hx.1, hz.2], by linarith [hx.2, hz.1]⟩
    · rw [hlen, abs_of_pos (by positivity), mul_one_div]
  rw [iterate_doublingTransfer, ← hN, hsum, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← hN,
    mul_div_cancel₀ _ hN0.ne']

end PhysicsMath.ClassicalMechanics.Chaos
