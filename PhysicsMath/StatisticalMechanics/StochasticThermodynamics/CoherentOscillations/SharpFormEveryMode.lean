module

public import PhysicsMath.Mathematics.ProductOnRay
public import PhysicsMath.Mathematics.SinSqDiv
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.CurrentFormula
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SharpUniformRing
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.WindingAntiperiodic

/-!
# The price of a clock for every mode, with the number of states

A ring of `N` states has the stationary current `J` and the affinity `A`. Let `-λ_R ± i λ_I` be the
exponent of an arbitrary oscillating mode that turns `W` times, and `X = arctan (λ_R / λ_I)`. Then

  **`λ_R ≥ 2π |W| · (sin² X / X) · J coth (A / 4)`**,

for every number of states. There is no condition on the mode. Three consequences:

* **`λ_R ≥ 2N sin² (π/N) · J coth (A / 4)`** for every oscillating mode of every ring. For large `A`
  this is the sharp form of `SharpCurrentForm.lean`, and `2N sin² (π/N)` is the best constant for
  each `N`: uniform rings come as close to equality as one likes if they are driven strongly.
* **`λ_R ≥ 4 J coth (A / 4)`** for every mode with `λ_R ≥ λ_I`, for any number of states.
* So every oscillating mode satisfies
  `λ_R ≥ J min (4 coth (A / 4), 2N sin² (π/N) coth (A / 2N))`. If the second number is the smaller
  one, which is the case for `N ≥ 5` and strong driving, the sharp form holds for all modes of the
  ring without a condition.

The exponents of the modes are determined by the zeros `-μ j` of `D(x) + 2 √(PQ)`, where `D` is the
discriminant of the ring: `∏ (1 + λ/μ j) = 1`, `∑ arg (1 + λ/μ j) = 2π |W|` and
`J ∑ 1/μ j = tanh (A/4)`. This is the same problem as for a ring without backward jumps, where the
numbers `1/μ j` are the mean waiting times (`OneWayCycle.lean`), and an inequality for a single
number solves it (`Mathematics/ProductOnRay.lean`).

For weak driving the bound with `27` in `UnconditionalBound.lean` is better than those of this file.
The best bound for given `N`, `A` and `J` is `λ_R ≥ 2k sin² (π/k) J coth (A / 2k)` for some `k` with
`3 ≤ k ≤ N` (`SharpBoundEveryRing.lean`). It does not contain the number of turns.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main results
- `SingleCycle.abs_current_mul_sum_inv_mu`: `|J| ∑ 1/μ j = tanh (|A| / 4)`
- `SingleCycle.winding_mul_sin_sq_div_le`: **the bound with the angle `X`**
- `SingleCycle.pi_mul_winding_div_le_decayAngle`: `π |W| / N ≤ X`
- `SingleCycle.min_mul_current_le`: `min (4 |W|) (2N sin² (π|W|/N)) J / tanh (A / 4) ≤ λ_R`
- `SingleCycle.sharp_form_every_mode`: **`2N sin² (π/N) J / tanh (A / 4) ≤ λ_R`**
- `SingleCycle.four_mul_current_le`: **`4 |W| J / tanh (A / 4) ≤ λ_R` if `λ_I ≤ λ_R`**
- `SingleCycle.min_sharp_form_le`, `SingleCycle.sharp_form_of_strong_driving`: **the sharp form
  without a condition on the mode**
- `SingleCycle.exists_slowestMode_lt`: **the constant `2N sin² (π/N)` is the best one**

## References
- A. Kolchinsky, N. Ohga, S. Ito, *Cycle affinity and winding localize eigenvalues of Markov
  generators*, arXiv:2605.15884 (2026)
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

section general

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- A statement about `λ` and `|W|` that is symmetric under conjugation may be proved for
`Im λ > 0` only. -/
private theorem of_pos_im {P : ℂ → ℝ → Prop} (hP : ∀ lam W, P (starRingEnd ℂ lam) W → P lam W)
    (h : ∀ {lam : ℂ} {v : ZMod N → ℂ}, IsRelaxationMode S.rates lam v → 0 < lam.im →
      P lam |windingNumber v|)
    (hv : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) : P lam |windingNumber v| := by
  rcases him.lt_or_gt with h1 | h1
  · have h2 := h hv.conj (by rw [Complex.conj_im]; exact neg_pos.2 h1)
    rw [S.windingNumber_conj hv h1, abs_neg] at h2
    exact hP _ _ h2
  · exact h hv h1

/-- `∑ arg (1 + λ / μ j) = 2π |W|`. -/
private theorem sum_arg_one_add (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im) :
    ∑ j, Complex.arg (1 + ((S.mu j)⁻¹ : ℝ) * lam) = 2 * Real.pi * |windingNumber v| := by
  rw [← S.sum_arg_add_mu h him]
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.arg_ofReal_mul (S.mu_pos j)]
  congr 1
  have h1 : (S.mu j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (S.mu_pos j).ne'
  push_cast
  field_simp
  ring

private theorem tanh_div_four_pos (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    0 < Real.tanh (|S.affinity| / 4) := by
  rw [← Real.tanh_zero]
  exact strictMono_tanh (div_pos (abs_pos.2 (S.affinity_ne_zero h him)) four_pos)

/-- `|J| ∑ 1/μ j = tanh (|A| / 4)`. -/
theorem abs_current_mul_sum_inv_mu :
    |S.current| * ∑ j, (S.mu j)⁻¹ = Real.tanh (|S.affinity| / 4) := by
  rcases le_or_gt 0 S.affinity with hA | hA
  · have hJ : 0 ≤ S.current := not_lt.1 fun hJ => by
      have h3 := S.current_mul_sum_inv_mu
      have h4 := mul_neg_of_neg_of_pos hJ
        (sum_pos (fun j _ => inv_pos.2 (S.mu_pos j)) univ_nonempty)
      rw [h3, ← Real.tanh_zero] at h4
      linarith [strictMono_tanh.lt_iff_lt.1 h4]
    rw [abs_of_nonneg hA, abs_of_nonneg hJ, S.current_mul_sum_inv_mu]
  · have hJ : S.current ≤ 0 := not_lt.1 fun hJ => hA.not_gt (S.current_pos_iff.1 hJ)
    rw [abs_of_neg hA, abs_of_nonpos hJ, neg_mul, S.current_mul_sum_inv_mu, neg_div,
      Real.tanh_neg]

private theorem decayAngle_pos' (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    0 < decayAngle lam :=
  Real.arctan_pos.2 (div_pos (neg_pos.2 (S.re_neg h him)) (abs_pos.2 him))

/-- **The price of a clock for every mode**: `λ_R ≥ 2π |W| (sin² X / X) J coth (A/4)` with
`X = arctan (λ_R / λ_I)`, for every oscillating mode of every ring. -/
theorem winding_mul_sin_sq_div_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    2 * Real.pi * |windingNumber v| * (Real.sin (decayAngle lam) ^ 2 / decayAngle lam)
      * (S.current / Real.tanh (S.affinity / 4)) ≤ -lam.re := by
  refine S.of_pos_im (P := fun lam W => 2 * Real.pi * W
    * (Real.sin (decayAngle lam) ^ 2 / decayAngle lam)
      * (S.current / Real.tanh (S.affinity / 4)) ≤ -lam.re) (fun lam W h1 => ?_)
    (fun {lam v} h him => ?_) h him
  · rwa [decayAngle_conj, Complex.conj_re] at h1
  have h1 := sum_arg_mul_le (S.re_neg h him.ne') him (x := fun j => (S.mu j)⁻¹)
    (fun j => (inv_pos.2 (S.mu_pos j)).le) (by rw [S.prod_one_add_div_mu h, norm_one])
  have hT := S.tanh_div_four_pos h him.ne'
  rw [S.sum_arg_one_add h him] at h1
  rw [S.current_div_tanh, ← mul_div_assoc, div_le_iff₀ hT,
    ← S.abs_current_mul_sum_inv_mu]
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg S.current)
  linarith

/-- The angle `X` is at least `π |W| / N`. -/
theorem pi_mul_winding_div_le_decayAngle (h : IsRelaxationMode S.rates lam v)
    (him : lam.im ≠ 0) : Real.pi * |windingNumber v| / N ≤ decayAngle lam := by
  refine S.of_pos_im (P := fun lam W => Real.pi * W / N ≤ decayAngle lam) (fun lam W h1 => ?_)
    (fun {lam v} h him => ?_) h him
  · rwa [decayAngle_conj] at h1
  have h1 := sum_arg_le (S.re_neg h him.ne') him (x := fun j => (S.mu j)⁻¹)
    (fun j => (inv_pos.2 (S.mu_pos j)).le) (by rw [S.prod_one_add_div_mu h, norm_one])
  rw [S.sum_arg_one_add h him, ZMod.card] at h1
  rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos N))]
  linarith

/-- The bound with a number `w ≤ |W|` in the place of the winding number. -/
private theorem min_mul_le {w : ℝ} (hw : 0 < w) (h : IsRelaxationMode S.rates lam v)
    (him : lam.im ≠ 0) (hwW : w ≤ |windingNumber v|) :
    min (4 * w) (2 * N * Real.sin (Real.pi * w / N) ^ 2)
      * (S.current / Real.tanh (S.affinity / 4)) ≤ -lam.re := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hπ := Real.pi_pos
  have h0 : 0 < Real.pi * w / N := by positivity
  have hX := S.decayAngle_pos' h him
  have h1 := min_le_sin_sq_div h0 (le_trans (by gcongr) (S.pi_mul_winding_div_le_decayAngle h him))
    (decayAngle_lt (lam := lam)).le
  refine le_trans ?_ (S.winding_mul_sin_sq_div_le h him)
  rw [S.current_div_tanh]
  refine mul_le_mul_of_nonneg_right ?_
    (div_nonneg (abs_nonneg _) (S.tanh_div_four_pos h him).le)
  calc min (4 * w) (2 * N * Real.sin (Real.pi * w / N) ^ 2)
      = 2 * Real.pi * w
          * min (2 / Real.pi) (Real.sin (Real.pi * w / N) ^ 2 / (Real.pi * w / N)) := by
        rw [mul_min_of_nonneg _ _ (by positivity)]
        congr 1 <;> field_simp
        norm_num
    _ ≤ 2 * Real.pi * w * (Real.sin (decayAngle lam) ^ 2 / decayAngle lam) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := by gcongr

/-- **The bound with the winding number**:
`λ_R ≥ min (4 |W|) (2N sin² (π|W|/N)) · J coth (A/4)` for every oscillating mode. -/
theorem min_mul_current_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    min (4 * |windingNumber v|) (2 * N * Real.sin (Real.pi * |windingNumber v| / N) ^ 2)
      * (S.current / Real.tanh (S.affinity / 4)) ≤ -lam.re :=
  S.min_mul_le (one_pos.trans_le (S.one_le_abs_windingNumber h him)) h him le_rfl

/-- **A mode that decays faster than it oscillates**: `λ_R ≥ 4 |W| J coth (A/4)` if `λ_R ≥ λ_I`, for
any number of states. -/
theorem four_mul_current_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hρ : |lam.im| ≤ -lam.re) :
    4 * |windingNumber v| * (S.current / Real.tanh (S.affinity / 4)) ≤ -lam.re := by
  have hπ := Real.pi_pos
  have hX : Real.pi / 4 ≤ decayAngle lam := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono.monotone ((one_le_div (abs_pos.2 him)).2 hρ)
  refine le_trans ?_ (S.winding_mul_sin_sq_div_le h him)
  rw [S.current_div_tanh]
  refine mul_le_mul_of_nonneg_right ?_
    (div_nonneg (abs_nonneg _) (S.tanh_div_four_pos h him).le)
  calc 4 * |windingNumber v| = 2 * Real.pi * |windingNumber v| * (2 / Real.pi) := by
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (two_div_pi_le_sin_sq_div hX decayAngle_lt.le)
        (by positivity)

/-- **The price of a clock for every mode of a ring with `N` states**:
`λ_R ≥ 2N sin² (π/N) · J coth (A/4)`, without a condition on the mode. -/
theorem sharp_form_every_mode (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    2 * N * Real.sin (Real.pi / N) ^ 2 * (S.current / Real.tanh (S.affinity / 4)) ≤ -lam.re := by
  refine S.of_pos_im (P := fun lam _ => 2 * N * Real.sin (Real.pi / N) ^ 2
    * (S.current / Real.tanh (S.affinity / 4)) ≤ -lam.re) (fun lam _ h1 => ?_)
    (fun {lam v} h him => ?_) h him
  · rwa [Complex.conj_re] at h1
  have h1 := two_mul_card_mul_sin_sq_le him (x := fun j => (S.mu j)⁻¹)
    (by rw [ZMod.card]; exact S.three_le) (fun j => inv_pos.2 (S.mu_pos j))
    (S.prod_one_add_div_mu h)
  rw [ZMod.card] at h1
  rw [S.current_div_tanh, ← mul_div_assoc, div_le_iff₀ (S.tanh_div_four_pos h him.ne'),
    ← S.abs_current_mul_sum_inv_mu]
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg S.current)
  linarith

/-- **Every oscillating mode of every ring** satisfies the sharp form or `λ_R ≥ 4 J coth (A/4)`. -/
theorem min_sharp_form_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    min (4 * (S.current / Real.tanh (S.affinity / 4)))
      (2 * N * Real.sin (Real.pi / N) ^ 2 * (S.current / Real.tanh (S.affinity / (2 * N))))
        ≤ -lam.re := by
  rcases le_total |lam.im| (-lam.re) with hρ | hρ
  · refine (min_le_left _ _).trans (le_trans ?_ (S.four_mul_current_le h him hρ))
    refine mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right four_pos.le (S.one_le_abs_windingNumber h him)) ?_
    rw [S.current_div_tanh]
    exact div_nonneg (abs_nonneg _) (S.tanh_div_four_pos h him).le
  · exact (min_le_right _ _).trans (S.sharp_current_form_once h him hρ)

/-- **The sharp form without a condition on the mode**: if
`2N sin² (π/N) coth (|A|/2N) ≤ 4`, a condition on the ring that holds for `N ≥ 5` and strong
driving, then `λ_R ≥ 2N sin² (π/N) · J coth (A/2N)` for every oscillating mode. Uniform rates give
equality. -/
theorem sharp_form_of_strong_driving (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hA : 2 * N * Real.sin (Real.pi / N) ^ 2 ≤ 4 * Real.tanh (|S.affinity| / (2 * N))) :
    2 * N * Real.sin (Real.pi / N) ^ 2 * (S.current / Real.tanh (S.affinity / (2 * N)))
      ≤ -lam.re := by
  have h1 := S.min_sharp_form_le h him
  rwa [min_eq_right] at h1
  have hT := S.tanh_div_four_pos h him
  rw [S.current_div_tanh, S.current_div_tanh, ← mul_div_assoc,
    div_le_iff₀ (S.tanh_abs_affinity_pos h him)]
  calc 2 * N * Real.sin (Real.pi / N) ^ 2 * |S.current|
      ≤ 4 * Real.tanh (|S.affinity| / (2 * N)) * |S.current| :=
        mul_le_mul_of_nonneg_right hA (abs_nonneg _)
    _ = 4 * (|S.current| / 1) * Real.tanh (|S.affinity| / (2 * N)) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ four_pos.le)
        (S.tanh_abs_affinity_pos h him).le
      exact div_le_div_of_nonneg_left (abs_nonneg _) hT (Real.tanh_lt_one _).le

end general

/-- **The constant `2N sin² (π/N)` is the best one for every `N`**: there are rings of `N` states
whose slowest mode oscillates and has `λ_R < (2N sin² (π/N) + ε) J`. They have uniform rates and are
strongly driven. -/
theorem exists_slowestMode_lt {N : ℕ} [NeZero N] (hN : 3 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : SingleCycle N) (lam : ℂ) (v : ZMod N → ℂ), IsSlowestMode S.rates lam v ∧ lam.im ≠ 0
      ∧ -lam.re < (2 * N * Real.sin (Real.pi / N) ^ 2 + ε) * S.current := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set δ := ε / (ε + 8 * N) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hδ2 : δ * (ε + 8 * N) = ε := div_mul_cancel₀ _ (by positivity)
  have hθ : 0 < Real.pi / N := by positivity
  have hsin : 0 < Real.sin (2 * Real.pi / N) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hN0]
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [mul_le_mul_of_nonneg_left h3 Real.pi_pos.le, Real.pi_pos]
  refine ⟨_, _, _, isSlowestMode_uniform hN one_pos hδ0, ?_, ?_⟩
  · rw [waveExponent]
    exact mul_ne_zero (sub_pos.2 hδ1).ne' hsin.ne'
  · rw [current_uniform, mul_div_assoc, waveExponent_two_mul, neg_neg, ← mul_div_assoc,
      lt_div_iff₀ hN0]
    have h1 : Real.sin (Real.pi / N) ^ 2 * (δ * N) ≤ 1 * (δ * N) :=
      mul_le_mul_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)
    have h2 : 0 < δ * N := by positivity
    linarith

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
