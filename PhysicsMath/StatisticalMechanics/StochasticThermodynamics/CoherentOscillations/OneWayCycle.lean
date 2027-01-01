module

public import PhysicsMath.Mathematics.CyclicSums
public import PhysicsMath.Mathematics.CyclicTridiagonal
public import PhysicsMath.Mathematics.ProductOnRay
public import PhysicsMath.Mathematics.ZModCharacters
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.ModeWave

/-!
# A ring without backward jumps

`N ≥ 3` states are arranged in a ring, and the system can only jump from `i` to `i + 1`, with an
arbitrary rate `a i > 0`. This is the limit of an infinite driving force; the entropy production is
infinite. The mean time for one round is `∑ 1/a i`, and the stationary current is its inverse,
`J = (∑ 1/a i)⁻¹`. Let `-λ_R ± i λ_I` be the exponent of an arbitrary oscillating mode that turns
`W` times, and `X = arctan (λ_R / λ_I)`. Then

* **`λ_R ≥ 2π |W| (sin² X / X) J`**,
* **`λ_R ≥ 2N sin² (π/N) J`**,

for every number of states and without a condition on the mode. For equal rates the mode that turns
`k` times has `λ_R = 2N sin² (πk/N) J`, so there is equality in the second bound for `k = 1`: among
all sequences of `N` irreversible steps with a given mean duration of a round the oscillations decay
most slowly if all steps take the same mean time.

The equation of the mode gives `∏ (1 + λ / a i) = 1`. All factors lie on one ray that starts at `1`,
and an inequality for a single number on the ray is added up (`Mathematics/ProductOnRay.lean`). For
rings with backward jumps the same bounds hold, with the factor `coth (A/4)`
(`SharpFormEveryMode.lean`).

## Physical assumptions
The system is a Markov jump process, described by the master equation of `Postulates.lean`. The
rates are an input.

## Main definitions
- `OneWayCycle N`, `OneWayCycle.rates`, `OneWayCycle.current`

## Main results
- `OneWayCycle.stationary_mul_eq`: **the stationary current is the inverse of the mean time of a
  round**; `OneWayCycle.isStationaryDistribution_div`: the stationary distribution
- `OneWayCycle.prod_one_add_eq_one`: the equation for the exponents
- `OneWayCycle.sum_arg_eq`: `∑ arg (1 + λ / a i) = -2π W`
- `OneWayCycle.winding_mul_sin_sq_div_le`: **the bound with the angle `X`**
- `OneWayCycle.sharp_form`: **`2N sin² (π/N) J ≤ λ_R` for every oscillating mode**
- `OneWayCycle.isRelaxationMode_uniform`, `OneWayCycle.uniform_eq`: the plane waves for equal rates,
  with **equality** in the sharp form for the wave that turns once

## References
- A. C. Barato, U. Seifert, *Coherence of biochemical oscillations is bounded by driving force and
  network topology*, Phys. Rev. E **95**, 062409 (2017)
-/

@[expose] public section

open Complex Finset
open scoped ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations

open Canonical Mathematics

/-- A ring of `N ≥ 3` states with the positive rates `a i` of the jumps `i → i + 1` and without
jumps in the other direction. -/
structure OneWayCycle (N : ℕ) where
  /-- The rate of the jump `i → i + 1`. -/
  a : ZMod N → ℝ
  /-- There are at least three states. -/
  three_le : 3 ≤ N
  /-- Every jump forward is possible. -/
  a_pos : ∀ i, 0 < a i

namespace OneWayCycle

variable {N : ℕ} (S : OneWayCycle N)

/-- The matrix of the rates: `a i` from `i` to `i + 1`. -/
def rates (i j : ZMod N) : ℝ := if j = i + 1 then S.a i else 0

theorem isRateMatrix : IsRateMatrix S.rates := fun i j _ => by
  unfold rates
  split_ifs
  exacts [(S.a_pos i).le, le_rfl]

variable [NeZero N]

/-- **The master equation of the ring**: gain from the state before, loss to the next one. -/
theorem masterRHS_rates (p : ZMod N → ℝ) (i : ZMod N) :
    masterRHS S.rates p i = p (i - 1) * S.a (i - 1) - p i * S.a i := by
  have hne : ∀ j : ZMod N, j + 1 ≠ j := cyclic_add_one_ne S.three_le
  have h1 : ∀ j, flux S.rates p j i = if j = i - 1 then p (i - 1) * S.a (i - 1) else 0 :=
    fun j => by
      rw [flux, rates]
      by_cases h : j = i - 1
      · have h2 : j ≠ i := fun h0 => hne j (by rw [h, sub_add_cancel, ← h, h0])
        rw [ite_eq_right h2, ite_eq_left h, ite_eq_left (by rw [h, sub_add_cancel]), h]
      · rw [ite_eq_right h, ite_eq_right fun h0 : i = j + 1 => h (by rw [h0, add_sub_cancel_right]),
          mul_zero, ite_self]
  have h2 : ∀ j, flux S.rates p i j = if j = i + 1 then p i * S.a i else 0 := fun j => by
    rw [flux, rates]
    by_cases h : j = i + 1
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right fun h0 => hne i (by rw [← h, ← h0])]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, ite_self]
  rw [masterRHS, sum_sub_distrib, sum_congr rfl fun j _ => h1 j, sum_congr rfl fun j _ => h2 j,
    sum_ite_eq' univ, sum_ite_eq' univ, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]

/-- The **stationary current** of the ring: the inverse of the mean time `∑ 1/a i` of a round. By
`stationary_mul_eq` it is the number of jumps per time over every bond in the stationary state. -/
noncomputable def current : ℝ := (∑ i, (S.a i)⁻¹)⁻¹

theorem current_pos : 0 < S.current :=
  inv_pos.2 (sum_pos (fun i _ => inv_pos.2 (S.a_pos i)) univ_nonempty)

/-- The stationary distribution: a state is occupied in proportion to its mean waiting time. -/
theorem isStationaryDistribution_div :
    IsDistribution (fun i => S.current / S.a i)
      ∧ IsStationaryDistribution S.rates fun i => S.current / S.a i := by
  refine ⟨⟨fun i => (div_pos S.current_pos (S.a_pos i)).le, ?_⟩, fun i => ?_⟩
  · simp only [div_eq_mul_inv]
    rw [← mul_sum, current, inv_mul_cancel₀ (inv_pos.1 S.current_pos).ne']
  · rw [S.masterRHS_rates, div_mul_cancel₀ _ (S.a_pos _).ne', div_mul_cancel₀ _ (S.a_pos _).ne',
      sub_self]

/-- **In every stationary distribution the same current flows over every bond**, and it is the
inverse of the mean time of a round. -/
theorem stationary_mul_eq {p : ZMod N → ℝ} (hp : IsDistribution p)
    (h : IsStationaryDistribution S.rates p) (i : ZMod N) : p i * S.a i = S.current := by
  have h1 : ∀ i, p i * S.a i = p 0 * S.a 0 := forall_of_cyclic_step (i₀ := 0) rfl fun i ih => by
    have h2 := h (i + 1)
    rw [S.masterRHS_rates, add_sub_cancel_right] at h2
    linarith
  have h2 : p 0 * S.a 0 * ∑ i, (S.a i)⁻¹ = 1 := by
    rw [mul_sum, ← hp.sum_eq_one]
    exact sum_congr rfl fun i _ => by rw [← h1 i, mul_inv_cancel_right₀ (S.a_pos i).ne']
  rw [h1, current]
  exact eq_inv_of_mul_eq_one_left h2

variable {S} {lam : ℂ} {v : ZMod N → ℂ}

/-- The equation for a mode at the site `i + 1`. -/
theorem mode_eq (h : IsRelaxationMode S.rates lam v) (i : ZMod N) :
    v i * S.a i - v (i + 1) * S.a (i + 1) = lam * v (i + 1) := by
  have h1 := h.masterRHS_re (i + 1)
  have h2 := h.masterRHS_im (i + 1)
  rw [S.masterRHS_rates, add_sub_cancel_right] at h1 h2
  apply Complex.ext
  · rw [← h1]
    simp only [sub_re, re_mul_ofReal]
  · rw [← h2]
    simp only [sub_im, im_mul_ofReal]

/-- The flux of a mode into the site `i + 1` is `1 + λ / a (i+1)` times the flux out of it. -/
private theorem flux_eq (h : IsRelaxationMode S.rates lam v) (i : ZMod N) :
    v i * S.a i = (1 + ((S.a (i + 1))⁻¹ : ℝ) * lam) * (v (i + 1) * S.a (i + 1)) := by
  have h1 : (S.a (i + 1) : ℂ) ≠ 0 := ofReal_ne_zero.2 (S.a_pos _).ne'
  push_cast
  field_simp
  linear_combination mode_eq h i

/-- A mode has no zero. -/
theorem mode_ne_zero (h : IsRelaxationMode S.rates lam v) (i : ZMod N) : v i ≠ 0 := fun h0 => by
  have h1 : ∀ j, v j * S.a j = 0 := forall_of_cyclic_step_back (i₀ := i) (by rw [h0, zero_mul])
    fun j hj => by rw [flux_eq h, hj, mul_zero]
  exact h.ne_zero (funext fun j => (mul_eq_zero.1 (h1 j)).resolve_right
    (ofReal_ne_zero.2 (S.a_pos j).ne'))

/-- **The equation for the exponents**: `∏ (1 + λ / a i) = 1`. -/
theorem prod_one_add_eq_one (h : IsRelaxationMode S.rates lam v) :
    ∏ i, (1 + ((S.a i)⁻¹ : ℝ) * lam) = 1 := by
  have h0 : ∏ i, v i * S.a i ≠ 0 := prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (mode_ne_zero h i) (ofReal_ne_zero.2 (S.a_pos i).ne')
  have h1 := prod_congr rfl fun i (_ : i ∈ univ) => flux_eq h i
  rw [prod_mul_distrib (f := fun i => 1 + ((S.a (i + 1))⁻¹ : ℝ) * lam),
    prod_cyclic_succ fun i => 1 + ((S.a i)⁻¹ : ℝ) * lam,
    prod_cyclic_succ fun i => v i * S.a i] at h1
  exact (mul_eq_right₀ h0).1 h1.symm

/-- An oscillating mode decays. -/
theorem re_neg (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) : lam.re < 0 := by
  rcases him.lt_or_gt with h1 | h1
  · have h2 := re_neg_of_norm_prod_eq_one (by rw [conj_im]; exact neg_pos.2 h1)
      (fun i => inv_pos.2 (S.a_pos i)) (by rw [prod_one_add_eq_one h.conj, norm_one])
    rwa [conj_re] at h2
  · exact re_neg_of_norm_prod_eq_one h1 (fun i => inv_pos.2 (S.a_pos i))
      (by rw [prod_one_add_eq_one h, norm_one])

/-- **The winding number of a mode follows from its exponent**: `∑ arg (1 + λ / a i) = -2π W`. -/
theorem sum_arg_eq (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im) :
    ∑ i, arg (1 + ((S.a i)⁻¹ : ℝ) * lam) = -(2 * Real.pi * windingNumber v) := by
  rw [windingNumber, mul_div_cancel₀ _ Real.two_pi_pos.ne', ← sum_neg_distrib,
    ← sum_cyclic_succ fun i => arg (1 + ((S.a i)⁻¹ : ℝ) * lam)]
  refine sum_congr rfl fun i _ => ?_
  have h1 := mode_ne_zero h i
  have h2 := mode_ne_zero h (i + 1)
  have h3 : (S.a i : ℂ) ≠ 0 := ofReal_ne_zero.2 (S.a_pos i).ne'
  have h4 : (S.a (i + 1) : ℂ) ≠ 0 := ofReal_ne_zero.2 (S.a_pos (i + 1)).ne'
  have h5 : 1 + ((S.a (i + 1))⁻¹ : ℝ) * lam
      = (S.a i / S.a (i + 1) : ℝ) * (v (i + 1) / v i)⁻¹ := by
    have := flux_eq h i
    push_cast at this ⊢
    field_simp at this ⊢
    linear_combination -this
  have h6 : (1 + ((S.a (i + 1))⁻¹ : ℝ) * lam).im = (S.a (i + 1))⁻¹ * lam.im := by
    rw [add_im, one_im, zero_add, im_ofReal_mul]
  rw [h5, arg_ofReal_mul (div_pos (S.a_pos _) (S.a_pos _)), arg_inv, ite_eq_right]
  intro h7
  have h8 := (arg_eq_pi_iff.1 h7).2
  rw [h5, im_ofReal_mul, inv_im, h8, neg_zero, zero_div, mul_zero] at h6
  exact (mul_pos (inv_pos.2 (S.a_pos _)) him).ne h6

/-- Conjugation reverses the winding number. -/
private theorem abs_windingNumber_conj (h : IsRelaxationMode S.rates lam v) (him : lam.im < 0) :
    |windingNumber fun i => conj (v i)| = |windingNumber v| := by
  have harg : ∀ i, arg (v (i + 1) / v i) ≠ Real.pi := fun i h0 => by
    have h1 := (arg_eq_pi_iff.1 h0).2
    have h2 := flux_eq h i
    have h3 := mode_ne_zero h i
    have h4 := mode_ne_zero h (i + 1)
    have h5 : (S.a (i + 1) : ℂ) ≠ 0 := ofReal_ne_zero.2 (S.a_pos _).ne'
    have h6 : (1 + ((S.a (i + 1))⁻¹ : ℝ) * lam) * (v (i + 1) / v i)
        = (S.a i / S.a (i + 1) : ℝ) := by
      push_cast at h2 ⊢
      field_simp at h2 ⊢
      linear_combination -h2
    have h7 := congrArg im h6
    rw [mul_im, h1, mul_zero, zero_add, ofReal_im, add_im, one_im, zero_add, im_ofReal_mul] at h7
    exact (mul_ne_zero (mul_ne_zero (inv_pos.2 (S.a_pos _)).ne' him.ne)
      (arg_eq_pi_iff.1 h0).1.ne) h7
  rw [windingNumber, windingNumber, ← abs_neg, ← neg_div, ← sum_neg_distrib]
  exact congrArg (|· / _|) (sum_congr rfl fun i _ => by
    rw [← map_div₀, arg_conj, ite_eq_right (harg i), neg_neg])

/-- A statement about `λ` and `|W|` that is symmetric under conjugation may be proved for
`Im λ > 0` only. -/
private theorem of_pos_im {P : ℂ → ℝ → Prop} (hP : ∀ lam W, P (conj lam) W → P lam W)
    (h : ∀ {lam : ℂ} {v : ZMod N → ℂ}, IsRelaxationMode S.rates lam v → 0 < lam.im →
      P lam |windingNumber v|)
    (hv : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) : P lam |windingNumber v| := by
  rcases him.lt_or_gt with h1 | h1
  · have h2 := h hv.conj (by rw [conj_im]; exact neg_pos.2 h1)
    rw [abs_windingNumber_conj hv h1] at h2
    exact hP _ _ h2
  · exact h hv h1

/-- **The price of a clock without backward jumps**: `λ_R ≥ 2π |W| (sin² X / X) J` with
`X = arctan (λ_R / λ_I)`, for every oscillating mode. -/
theorem winding_mul_sin_sq_div_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    2 * Real.pi * |windingNumber v| * (Real.sin (decayAngle lam) ^ 2 / decayAngle lam)
      * S.current ≤ -lam.re := by
  refine of_pos_im (S := S) (P := fun lam W => 2 * Real.pi * W
    * (Real.sin (decayAngle lam) ^ 2 / decayAngle lam) * S.current ≤ -lam.re)
    (fun lam W h1 => ?_) (fun {lam v} h him => ?_) h him
  · rwa [decayAngle_conj, conj_re] at h1
  have h0 : ∀ i, 0 < (S.a i)⁻¹ := fun i => inv_pos.2 (S.a_pos i)
  have h1 := sum_arg_mul_le (re_neg h him.ne') him (fun i => (h0 i).le)
    (by rw [prod_one_add_eq_one h, norm_one])
  have h2 : 2 * Real.pi * |windingNumber v| = ∑ i, arg (1 + ((S.a i)⁻¹ : ℝ) * lam) := by
    have h3 := two_pi_le_sum_arg him (fun i => (h0 i).le) (prod_one_add_eq_one h)
      ⟨0, (h0 0).ne'⟩
    rw [sum_arg_eq h him, ← mul_neg] at h3 ⊢
    have h4 := pos_of_mul_pos_right (Real.two_pi_pos.trans_le h3) Real.two_pi_pos.le
    rw [abs_of_neg (neg_pos.1 h4)]
  rw [h2, current, mul_inv_le_iff₀ (sum_pos (fun i _ => h0 i) univ_nonempty), mul_comm (∑ i, _)]
  exact h1

/-- **The sharp price of a clock without backward jumps**: `λ_R ≥ 2N sin² (π/N) · J` for every
oscillating mode and every choice of the `N` rates. -/
theorem sharp_form (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    2 * N * Real.sin (Real.pi / N) ^ 2 * S.current ≤ -lam.re := by
  refine of_pos_im (S := S) (P := fun lam _ =>
    2 * N * Real.sin (Real.pi / N) ^ 2 * S.current ≤ -lam.re)
    (fun lam _ h1 => ?_) (fun {lam v} h him => ?_) h him
  · rwa [conj_re] at h1
  have h0 : ∀ i, 0 < (S.a i)⁻¹ := fun i => inv_pos.2 (S.a_pos i)
  have h1 := two_mul_card_mul_sin_sq_le him
    (by rw [ZMod.card]; exact S.three_le) h0 (prod_one_add_eq_one h)
  rw [ZMod.card] at h1
  rw [current, mul_inv_le_iff₀ (sum_pos (fun i _ => h0 i) univ_nonempty)]
  exact h1

section uniform

variable {a : ℝ} (hN : 3 ≤ N) (ha : 0 < a)

/-- The ring with equal rates. -/
def uniform (hN : 3 ≤ N) (ha : 0 < a) : OneWayCycle N := ⟨fun _ => a, hN, fun _ => ha⟩

/-- **The plane waves are modes** of the ring with equal rates. -/
theorem isRelaxationMode_uniform (k : ZMod N) :
    IsRelaxationMode (uniform hN ha).rates (a * (ZMod.stdAddChar k - 1))
      fun i => ZMod.stdAddChar (-(i * k)) := by
  have key : ∀ i : ZMod N, ZMod.stdAddChar (-((i - 1) * k)) * a - ZMod.stdAddChar (-(i * k)) * a
      = a * (ZMod.stdAddChar k - 1) * ZMod.stdAddChar (-(i * k)) := fun i => by
    rw [show -((i - 1) * k) = k + -(i * k) by ring, AddChar.map_add_eq_mul]
    ring
  refine ⟨fun h => ?_, fun i => ?_, fun i => ?_⟩
  · have h1 := congrFun h 0
    simp at h1
  · rw [masterRHS_rates, ← key i]
    simp [uniform]
  · rw [masterRHS_rates, ← key i]
    simp [uniform]

/-- **Equality for equal rates**: `λ_R = 2N sin² (πk/N) · J` for the plane wave that turns `k`
times. For `k = 1` this is the sharp bound. -/
theorem uniform_eq (k : ZMod N) : 2 * N * Real.sin (Real.pi * k.val / N) ^ 2
    * (uniform hN ha).current = -(a * (ZMod.stdAddChar k - 1) : ℂ).re := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 : (ZMod.stdAddChar k : ℂ).re = Real.cos (2 * (Real.pi * k.val / N)) := by
    rw [stdAddChar_eq_exp, exp_ofReal_mul_I_re]
    congr 1
    ring
  rw [re_ofReal_mul, sub_re, one_re, h1, Real.cos_two_mul', Real.cos_sq', current]
  simp only [uniform, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  ring

end uniform

end OneWayCycle

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations
