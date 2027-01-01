module

public import PhysicsMath.Mathematics.SlopeCycleCalculus
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.Modes
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.Ring

/-!
# The driving force bounds the coherence of a single cycle

An oscillating mode of a single cycle is a wave that runs around the ring in the direction of the
current. Its phase turns by `2πW` in one round, with an integer `W ≥ 1`. The affinity `A` has to be
large enough for this: `λ_R |A| ≥ 2πW λ_I`. So a clock with `𝒩` coherent periods needs the
thermodynamic force `|A| ≥ 4π² W 𝒩`, and without a current no mode oscillates.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates.

## Main definitions
- `windingNumber v`: the number of turns of the phase of `v` around the ring

## Main results
- `SingleCycle.mode_eq`: the equation for the modes of a ring
- `SingleCycle.current_ne_zero`: without a current no mode oscillates
- `SingleCycle.mode_turns`: an oscillating mode is a wave that runs with the current
- `SingleCycle.exists_slopeCycle`: **an oscillating mode as a closed polygon**, described by the
  slopes of `Mathematics/SlopeCycle.lean`; its phase turns by `2πW` with an integer `W ≥ 1`
- `SingleCycle.two_pi_mul_winding_le`: `2πW λ_I ≤ λ_R |A|`
- `SingleCycle.coherentPeriods_le_affinity`: **`4π² 𝒩 ≤ |A|`**

The bound `4π² 𝒩 ≤ |A|` follows from the sharper `λ_I/λ_R ≤ tanh(|A|/2N) cot(π/N)`, which was
conjectured by Barato and Seifert and proved by Ohga, Ito and Kolchinsky. Not covered: this sharper
form.

## References
- A. C. Barato, U. Seifert, *Coherence of biochemical oscillations is bounded by driving force and
  network topology*, Phys. Rev. E **95**, 062409 (2017)
- N. Ohga, S. Ito, A. Kolchinsky, *Thermodynamic bound on the asymmetry of cross-correlations*,
  Phys. Rev. Lett. **131**, 077101 (2023)
-/

@[expose] public section

open Complex Finset
open scoped ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations

open Mathematics

variable {N : ℕ} [NeZero N]

/-- The **winding number** of a mode: the number of turns of its phase on one way around the ring,
in the direction of growing `i`. -/
noncomputable def windingNumber (v : ZMod N → ℂ) : ℝ :=
  (∑ i, arg (v (i + 1) / v i)) / (2 * Real.pi)

namespace SingleCycle

variable (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}

/-- The equation for a mode of the ring at the site `i + 1`. -/
theorem mode_eq (h : IsRelaxationMode S.rates lam v) (i : ZMod N) :
    (v i * S.a i - v (i + 1) * S.b i) - (v (i + 1) * S.a (i + 1) - v (i + 1 + 1) * S.b (i + 1))
      = lam * v (i + 1) := by
  have h1 := h.masterRHS_re (i + 1)
  have h2 := h.masterRHS_im (i + 1)
  rw [S.masterRHS_rates, add_sub_cancel_right] at h1 h2
  apply Complex.ext
  · rw [← h1]
    simp only [sub_re, re_mul_ofReal]
  · rw [← h2]
    simp only [sub_im, im_mul_ofReal]

/-- The equation for `v / π`, where `π` is the stationary distribution. -/
theorem density_eq (h : IsRelaxationMode S.rates lam v) (i : ZMod N) :
    (S.stationary i * S.a i : ℝ) * (v i / S.stationary i - v (i + 1) / S.stationary (i + 1))
        + (S.stationary (i + 1 + 1) * S.b (i + 1) : ℝ)
          * (v (i + 1 + 1) / S.stationary (i + 1 + 1) - v (i + 1) / S.stationary (i + 1))
      = lam * S.stationary (i + 1) * (v (i + 1) / S.stationary (i + 1)) := by
  have hp : ∀ j, (S.stationary j : ℂ) ≠ 0 := fun j => ofReal_ne_zero.2 (S.stationary_pos j).ne'
  have h1 := S.mode_eq h i
  have h2 : (S.stationary i * S.a i - S.stationary (i + 1) * S.b i : ℂ)
      = S.stationary (i + 1) * S.a (i + 1) - S.stationary (i + 1 + 1) * S.b (i + 1) := by
    exact_mod_cast (S.stationary_mul_sub i).trans (S.stationary_mul_sub (i + 1)).symm
  have h3 := hp i
  have h4 := hp (i + 1)
  have h5 := hp (i + 1 + 1)
  push_cast
  field_simp
  linear_combination (S.stationary (i + 1) : ℂ) * h1 - v (i + 1) * h2

/-- Without a current no mode oscillates. -/
theorem current_ne_zero (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    S.current ≠ 0 := fun hJ => by
  set u : ZMod N → ℂ := fun i => v i / S.stationary i with hu
  have hF : ∀ i, S.stationary (i + 1) * S.b i = S.stationary i * S.a i := fun i => by
    linarith [S.stationary_mul_sub i]
  have h1 : ∀ i, S.stationary (i + 1) * S.a (i + 1) * (conj (u (i + 1)) * u (i + 1 + 1)).im
      - S.stationary i * S.a i * (conj (u i) * u (i + 1)).im
      = lam.im * (S.stationary (i + 1) * normSq (u (i + 1))) := fun i => by
    have h2 := S.density_eq h i
    rw [hF (i + 1)] at h2
    have hr := congrArg re h2
    have hi := congrArg im h2
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_zero, mul_zero] at hr hi
    simp only [mul_im, conj_re, conj_im, normSq_apply, hu] at hr hi ⊢
    linear_combination (v (i + 1) / S.stationary (i + 1)).re * hi
      - (v (i + 1) / S.stationary (i + 1)).im * hr
  have h2 := sum_congr rfl fun i (_ : i ∈ univ) => h1 i
  rw [sum_sub_distrib, sum_cyclic_succ fun i => S.stationary i * S.a i
    * (conj (u i) * u (i + 1)).im, sub_self, ← mul_sum,
    sum_cyclic_succ fun i => S.stationary i * normSq (u i)] at h2
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h.ne_zero
  have h3 : 0 < ∑ i, S.stationary i * normSq (u i) :=
    sum_pos' (fun i _ => mul_nonneg (S.stationary_pos i).le (normSq_nonneg _))
      ⟨k, mem_univ k, mul_pos (S.stationary_pos k) (normSq_pos.2
        (div_ne_zero hk (ofReal_ne_zero.2 (S.stationary_pos k).ne')))⟩
  exact (mul_ne_zero him h3.ne') h2.symm

/-- For a negative current `v / π` is a cyclic wave. -/
private theorem isCyclicWave_of_neg (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im)
    (hJ : S.current < 0) :
    IsCyclicWave (fun i => S.stationary (i + 1) * S.b i) (fun i => S.stationary i * S.a i)
      S.stationary (-S.current) lam fun i => v i / S.stationary i where
  F_pos i := mul_pos (S.stationary_pos _) (S.b_pos i)
  G_pos i := mul_pos (S.stationary_pos i) (S.a_pos i)
  m_pos := S.stationary_pos
  J_pos := neg_pos.2 hJ
  sub_eq i := by
    rw [← S.stationary_mul_sub i]
    ring
  im_pos := him
  ne_zero h0 := h.ne_zero (funext fun i => (div_eq_zero_iff.1 (congrFun h0 i)).resolve_right
    (ofReal_ne_zero.2 (S.stationary_pos i).ne'))
  eq i := by
    rw [← S.density_eq h i]
    ring

/-- For a positive current `v / π` is a cyclic wave in the opposite direction. -/
private theorem isCyclicWave_of_pos (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im)
    (hJ : 0 < S.current) :
    IsCyclicWave (fun i => S.stationary (-1 - i) * S.a (-1 - i))
      (fun i => S.stationary (-1 - i + 1) * S.b (-1 - i))
      (fun i => S.stationary (-i)) S.current lam fun i => v (-i) / S.stationary (-i) where
  F_pos i := mul_pos (S.stationary_pos _) (S.a_pos _)
  G_pos i := mul_pos (S.stationary_pos _) (S.b_pos _)
  m_pos i := S.stationary_pos _
  J_pos := hJ
  sub_eq i := S.stationary_mul_sub _
  im_pos := him
  ne_zero h0 := h.ne_zero (funext fun i => by
    have h1 := congrFun h0 (-i)
    simp only [neg_neg] at h1
    exact (div_eq_zero_iff.1 h1).resolve_right (ofReal_ne_zero.2 (S.stationary_pos i).ne'))
  eq i := by
    have h1 := S.density_eq h (-1 - (i + 1))
    have e1 : -1 - (i + 1) + 1 = -(i + 1) := by ring
    have e2 : -(i + 1) + 1 = -i := by ring
    have e3 : -(i + 1 + 1) = -1 - (i + 1) := by ring
    have e4 : -1 - i = -(i + 1) := by ring
    rw [e1, e2] at h1
    rw [e3, e4, e2, ← h1]
    ring

/-- The phases of `v` and of `v / π` agree. -/
private theorem arg_div_stationary (i : ZMod N) :
    arg (v (i + 1) / S.stationary (i + 1) / (v i / S.stationary i)) = arg (v (i + 1) / v i) := by
  have h1 := S.stationary_pos i
  have h2 := S.stationary_pos (i + 1)
  rw [← arg_ofReal_mul (div_pos h1 h2) (v (i + 1) / v i)]
  congr 1
  have h3 := ofReal_ne_zero.2 h1.ne'
  have h4 := ofReal_ne_zero.2 h2.ne'
  push_cast
  field_simp

/-- An oscillating mode has no zero, and **its phase decreases in the direction of the current on
every bond**: the wave `e^{λt} v` with `Im λ > 0` runs with the current. -/
theorem mode_turns (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im) :
    (∀ i, v i ≠ 0) ∧ ∀ i, S.current * (v (i + 1) / v i).im < 0 := by
  have hratio : ∀ i, v (i + 1) / S.stationary (i + 1) / (v i / S.stationary i)
      = (S.stationary i / S.stationary (i + 1) : ℝ) * (v (i + 1) / v i) := fun i => by
    have h3 := ofReal_ne_zero.2 (S.stationary_pos i).ne'
    have h4 := ofReal_ne_zero.2 (S.stationary_pos (i + 1)).ne'
    push_cast
    field_simp
  have hpos : ∀ i, 0 < S.stationary i / S.stationary (i + 1) := fun i =>
    div_pos (S.stationary_pos i) (S.stationary_pos _)
  rcases lt_or_gt_of_ne (S.current_ne_zero h him.ne') with hJ | hJ
  · have hw := S.isCyclicWave_of_neg h him hJ
    refine ⟨fun i h0 => hw.ne_zero_apply i (by rw [h0, zero_div]), fun i => ?_⟩
    have h1 := hw.bondRatio_im_pos i
    rw [bondRatio, hratio, im_ofReal_mul] at h1
    exact mul_neg_of_neg_of_pos hJ ((pos_iff_pos_of_mul_pos h1).1 (hpos i))
  · have hw := S.isCyclicWave_of_pos h him hJ
    refine ⟨fun i h0 => hw.ne_zero_apply (-i) (by rw [neg_neg, h0, zero_div]), fun i => ?_⟩
    have h1 := hw.bondRatio_im_pos (-(i + 1))
    have e2 : -(-(i + 1) + 1) = i := by ring
    rw [bondRatio, e2, neg_neg, ← inv_div, hratio, inv_im, neg_div, neg_pos] at h1
    have h2 := ((div_neg_iff.1 h1).resolve_left fun h3 => h3.2.not_ge (normSq_nonneg _)).1
    rw [im_ofReal_mul] at h2
    exact mul_neg_of_pos_of_neg hJ (neg_of_mul_neg_right h2 (hpos i).le)

/-- **An oscillating mode is a closed polygon.** In the variables of `IsSlopeCycle`, with
`ρ = λ_R / λ_I` and the total angle `2π |W|`, the affinity and the frequency are sums over the
bonds. The winding number `W` is a nonzero integer, and the wave runs in the direction of the
current. -/
theorem exists_slopeCycle (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im) :
    (∃ W : ℕ, 1 ≤ W ∧ |windingNumber v| = W) ∧ windingNumber v * S.current < 0 ∧
      ∃ p e w : ZMod N → ℝ, IsSlopeCycle (-lam.re / lam.im) (2 * Real.pi * |windingNumber v|) p e w
        ∧ ∑ i, Real.log (e i / p i) = |S.affinity|
        ∧ lam.im = |S.current| * ∑ i, (w i / p i - w (i + 1) / e i) := by
  have h2π := Real.two_pi_pos
  rcases lt_or_gt_of_ne (S.current_ne_zero h him.ne') with hJ | hJ
  · have hw := S.isCyclicWave_of_neg h him hJ
    obtain ⟨W, hW1, hW⟩ := hw.exists_sum_arg_eq
    have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
    have hv : windingNumber v = W := by
      rw [windingNumber, ← sum_congr rfl fun i _ => S.arg_div_stationary i, div_eq_iff h2π.ne',
        mul_comm]
      exact hW
    have hA : S.affinity ≤ 0 := not_lt.1 fun h0 => hJ.not_gt (S.current_pos_iff.2 h0)
    refine ⟨⟨W, hW1, by rw [hv, abs_of_pos hW0]⟩, by rw [hv]; exact mul_neg_of_pos_of_neg hW0 hJ,
      startSlope lam fun i => v i / S.stationary i, endSlope lam fun i => v i / S.stationary i,
      slopeWeight (fun i => S.stationary (i + 1) * S.b i) (-S.current) lam
        fun i => v i / S.stationary i, ?_, ?_, ?_⟩
    · rw [hv, abs_of_pos hW0, ← hW]
      exact hw.isSlopeCycle
    · rw [← hw.sum_log_eq, abs_of_nonpos hA, S.affinity_eq_sum_log_flux, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [← Real.log_inv, inv_div]
    · rw [abs_of_neg hJ, ← hw.im_mul_sum_eq, S.isDistribution_stationary.sum_eq_one, mul_one]
  · have hw := S.isCyclicWave_of_pos h him hJ
    obtain ⟨W, hW1, hW⟩ := hw.exists_sum_arg_eq
    have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
    have hv : windingNumber v = -W := by
      have key : ∀ i : ZMod N, arg (v (-1 - i + 1) / v (-1 - i))
          = -arg (bondRatio (fun i => v (-i) / S.stationary (-i)) i) := fun i => by
        have h1 := hw.bondRatio_im_pos i
        have h2 : arg (bondRatio (fun i => v (-i) / S.stationary (-i)) i) ≠ Real.pi := fun h3 =>
          h1.ne' (arg_eq_pi_iff.1 h3).2
        have e1 : -1 - i = -(i + 1) := by ring
        rw [← S.arg_div_stationary, bondRatio, ← inv_div, arg_inv]
        rw [bondRatio] at h2
        have e2 : -(i + 1) + 1 = -i := by ring
        rw [e1, e2, ite_eq_right h2]
      rw [windingNumber, div_eq_iff h2π.ne',
        ← Equiv.sum_comp (Equiv.subLeft (-1 : ZMod N)) fun i => arg (v (i + 1) / v i)]
      simp only [Equiv.subLeft_apply]
      rw [sum_congr rfl fun i _ => key i, sum_neg_distrib, hW]
      ring
    have hA := S.current_pos_iff.1 hJ
    refine ⟨⟨W, hW1, by rw [hv, abs_neg, abs_of_pos hW0]⟩, by
      rw [hv]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.2 hW0) hJ,
      startSlope lam fun i => v (-i) / S.stationary (-i),
      endSlope lam fun i => v (-i) / S.stationary (-i),
      slopeWeight (fun i => S.stationary (-1 - i) * S.a (-1 - i)) S.current lam
        fun i => v (-i) / S.stationary (-i), ?_, ?_, ?_⟩
    · rw [hv, abs_neg, abs_of_pos hW0, ← hW]
      exact hw.isSlopeCycle
    · rw [← hw.sum_log_eq, abs_of_pos hA, S.affinity_eq_sum_log_flux]
      exact Equiv.sum_comp (Equiv.subLeft (-1 : ZMod N)) fun i =>
        Real.log (S.stationary i * S.a i / (S.stationary (i + 1) * S.b i))
    · have h1 : ∑ i, S.stationary (-i) = ∑ i, S.stationary i :=
        Equiv.sum_comp (Equiv.neg (ZMod N)) S.stationary
      rw [abs_of_pos hJ, ← hw.im_mul_sum_eq, h1, S.isDistribution_stationary.sum_eq_one, mul_one]

/-- **An oscillating mode decays.** -/
theorem re_neg (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) : lam.re < 0 := by
  have key : ∀ {lam : ℂ} {v : ZMod N → ℂ}, IsRelaxationMode S.rates lam v → 0 < lam.im →
      lam.re < 0 := fun h him => by
    obtain ⟨-, -, p, e, w, hs, -⟩ := S.exists_slopeCycle h him
    exact neg_pos.1 ((div_pos_iff_of_pos_right him).1 hs.rho_pos)
  rcases lt_or_gt_of_ne him with h1 | h1
  · have := key h.conj (by rw [conj_im]; exact neg_pos.2 h1)
    rwa [conj_re] at this
  · exact key h h1

/-- **The driving force bounds the coherence of every mode**: `2π |W| λ_I ≤ λ_R |A|` for a mode
with the winding number `W`. -/
theorem two_pi_mul_winding_le (h : IsRelaxationMode S.rates lam v) (him : 0 < lam.im) :
    2 * Real.pi * |windingNumber v| * lam.im ≤ -lam.re * |S.affinity| := by
  obtain ⟨-, -, p, e, w, hs, hA, -⟩ := S.exists_slopeCycle h him
  have h1 := hs.angle_le
  rwa [hA, div_mul_eq_mul_div, le_div_iff₀ him] at h1

/-- **A clock with `𝒩` coherent periods needs the force `|A| ≥ 4π² 𝒩`.** -/
theorem coherentPeriods_le_affinity (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    4 * Real.pi ^ 2 * coherentPeriods lam ≤ |S.affinity| := by
  have key : ∀ {lam : ℂ} {v : ZMod N → ℂ}, IsRelaxationMode S.rates lam v → 0 < lam.im →
      4 * Real.pi ^ 2 * coherentPeriods lam ≤ |S.affinity| := fun {lam v} h him => by
    obtain ⟨⟨W, hW1, hW⟩, -⟩ := S.exists_slopeCycle h him
    have h1 := S.two_pi_mul_winding_le h him
    have h2 := S.re_neg h him.ne'
    have h3 : (1 : ℝ) ≤ W := by exact_mod_cast hW1
    have h4 : 2 * Real.pi * lam.im ≤ -lam.re * |S.affinity| := by
      refine le_trans ?_ h1
      rw [hW, mul_right_comm (2 * Real.pi)]
      exact le_mul_of_one_le_right (mul_pos Real.two_pi_pos him).le h3
    have h5 : 4 * Real.pi ^ 2 * coherentPeriods lam = 2 * Real.pi * lam.im / -lam.re := by
      rw [coherentPeriods, abs_of_pos him]
      have := Real.pi_pos
      field_simp
      ring
    rw [h5, div_le_iff₀ (neg_pos.2 h2), mul_comm |S.affinity|]
    exact h4
  rcases lt_or_gt_of_ne him with h1 | h1
  · have := key h.conj (by rw [conj_im]; exact neg_pos.2 h1)
    rwa [coherentPeriods, conj_re, conj_im, abs_neg] at this
  · exact key h h1

/-- Without a driving force no mode oscillates. -/
theorem affinity_ne_zero (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    S.affinity ≠ 0 := fun h0 => by
  have h1 := S.coherentPeriods_le_affinity h him
  have h3 : 0 < coherentPeriods lam :=
    div_pos (abs_pos.2 him) (mul_pos Real.two_pi_pos (neg_pos.2 (S.re_neg h him)))
  rw [h0, abs_zero] at h1
  exact (mul_pos (mul_pos four_pos (pow_pos Real.pi_pos 2)) h3).not_ge h1

end SingleCycle

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations
