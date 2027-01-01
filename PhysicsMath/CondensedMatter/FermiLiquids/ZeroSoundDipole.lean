module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.CondensedMatter.FermiLiquids.DispersionRelations

/-!
# Zero sound with `F₀` and `F₁`: longitudinal and transverse waves

With `F(x) = F₀ + F₁ x`, `F₁ > -3` and `g = F₁/(1 + F₁/3)`, a longitudinal wave with
`s = ω/(k v_F) > 1` solves `(F₀ + g s²) I(s²) = 1`. It exists iff `F₀ + g > 0`, is unique, and is
**always faster than first sound**: `s² > (1 + F₀)(1 + F₁/3)/3`. A transverse wave solves
`F₁ T(s²) = 1`, and `T(s²) < 1/6` for `s > 1`: **transverse zero sound needs `F₁ > 6`**, and then
it exists.

## Physical assumptions
- Those of `DispersionRelations.lean`.

## Main results
- `exists_longitudinal_iff_relation`, `exists_transverse_iff_relation`: the relations for `s > 1`
- `exists_longitudinal_iff`: a root `s > 1` exists iff `F₀ + F₁/(1 + F₁/3) > 0`
- `longitudinal_unique`
- `firstSound_lt_of_longitudinal`: zero sound is faster than first sound
- `exists_transverse_iff`: **iff `F₁ > 6`**, and `transverse_unique`

## Not covered
Waves with `s` in `[-1, 1]` (damped by the excitation of pairs).

## References
- L. D. Landau, *Oscillations in a Fermi liquid*, Sov. Phys. JETP **5**, 101 (1957)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FermiLiquids

open Real MeasureTheory Set Matrix Filter
open PhysicsMath.Mathematics
open scoped Real Topology

variable {F₀ F₁ g r s : ℝ}

/-! ### The relations for real phase velocities -/

private theorem off_of_one_lt (hs : 1 < s) : ∀ x ∈ Icc (-1 : ℝ) 1, (s : ℂ) ≠ x := by
  intro x hx h
  rw [Complex.ofReal_inj] at h
  linarith [hx.2]

/-- `T(r) = (I₁(r) - I₂(r))/2` for `r > 1`. -/
noncomputable def transverseReal (r : ℝ) : ℝ := (resonance 1 r - resonance 2 r) / 2

private theorem transverseResonance_ofReal (r : ℝ) :
    transverseResonance r = (transverseReal r : ℂ) := by
  rw [transverseResonance, transverseReal, resonanceIntegral_ofReal, resonanceIntegral_ofReal]
  push_cast
  rfl

/-- **The two relations for `s > 1`**: there is a mode iff `s` is a longitudinal or a transverse
root. -/
theorem exists_mode_iff_of_one_lt (hF : 1 + F₁ / 3 ≠ 0) (hs : 1 < s) {a : Space3}
    (ha : a ⬝ᵥ a = 1) :
    (∃ u, IsCollisionlessMode (fun x => F₀ + F₁ * x) (s : ℂ) a u)
      ↔ (F₀ + F₁ / (1 + F₁ / 3) * s ^ 2) * resonance 1 (s ^ 2) = 1
        ∨ F₁ * transverseReal (s ^ 2) = 1 := by
  rw [exists_isCollisionlessMode_iff hF (off_of_one_lt hs) ha, ← Complex.ofReal_pow,
    resonanceIntegral_ofReal, transverseResonance_ofReal]
  refine or_congr ?_ ?_
  · rw [mul_comm ((s ^ 2 : ℝ) : ℂ)]
    exact_mod_cast Iff.rfl
  · exact_mod_cast Iff.rfl

/-! ### Longitudinal waves -/

/-- `∫ x²(F₀ + g x²)/(r - x²)` is `(F₀ + g r) I₁ - g/3`. -/
private theorem combination_eq (hr : 1 < r) :
    (F₀ + g * r) * resonance 1 r = F₀ * resonance 1 r + g * resonance 2 r + g / 3 := by
  have h := mul_resonance hr 1
  norm_num at h
  linear_combination g * h

private theorem integral_combination (hr : 1 < r) :
    ∫ x in (0 : ℝ)..1, (F₀ * (x ^ (2 * 1) / (r - x ^ 2)) + g * (x ^ (2 * 2) / (r - x ^ 2)))
      = F₀ * resonance 1 r + g * resonance 2 r := by
  rw [intervalIntegral.integral_add ((intervalIntegrable_resonance hr 1).const_mul _)
    ((intervalIntegrable_resonance hr 2).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, resonance, resonance]

/-- A root of the longitudinal relation exists only if `F₀ + g > 0`. -/
private theorem pos_of_relation (hg : g < 3) (hr : 1 < r)
    (h : (F₀ + g * r) * resonance 1 r = 1) : 0 < F₀ + g := by
  by_contra hcon
  push Not at hcon
  have hR := resonance_pos hr 1
  rcases le_or_gt g 0 with hg0 | hg0
  · have h1 : F₀ + g * r ≤ 0 := by nlinarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 hR.le]
  · have h1 : F₀ * resonance 1 r + g * resonance 2 r ≤ 0 := by
      rw [← integral_combination hr]
      have h2 := intervalIntegral.integral_mono_on zero_le_one
        (((intervalIntegrable_resonance hr 1).const_mul F₀).add
          ((intervalIntegrable_resonance hr 2).const_mul g))
        (intervalIntegrable_const (μ := volume) (c := (0 : ℝ))) fun x hx => by
          have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
          have e : F₀ * (x ^ (2 * 1) / (r - x ^ 2)) + g * (x ^ (2 * 2) / (r - x ^ 2))
              = x ^ 2 * (F₀ + g * x ^ 2) / (r - x ^ 2) := by ring
          rw [e]
          refine div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) ?_) (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left hx2 hg0.le]
      simpa using h2
    rw [combination_eq hr] at h
    linarith

/-- The longitudinal relation has at most one root above the cut. -/
private theorem relation_unique (hg : g < 3) {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (h₁ : (F₀ + g * p) * resonance 1 p = 1) (h₂ : (F₀ + g * q) * resonance 1 q = 1) : p = q := by
  wlog hpq : p ≤ q generalizing p q
  · exact (this hq hp h₂ h₁ (le_of_not_ge hpq)).symm
  rcases hpq.lt_or_eq with hlt | h
  swap
  · exact h
  exfalso
  have hA := pos_of_relation hg hp h₁
  have hp' : F₀ * resonance 1 p + g * resonance 2 p = 1 - g / 3 := by
    rw [combination_eq hp] at h₁
    linarith
  have hq' : F₀ * resonance 1 q + g * resonance 2 q = 1 - g / 3 := by
    rw [combination_eq hq] at h₂
    linarith
  have den : ∀ {r : ℝ}, 1 < r → ∀ x ∈ Icc (0 : ℝ) 1, 0 < r - x ^ 2 := fun hr x hx => by
    have : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
    linarith
  set h : ℝ → ℝ → ℝ := fun r x => F₀ * (x ^ (2 * 1) / (r - x ^ 2))
    + g * (x ^ (2 * 2) / (r - x ^ 2)) with hh
  have he : ∀ r x, h r x = x ^ 2 * (F₀ + g * x ^ 2) / (r - x ^ 2) := fun r x => by
    rw [hh]
    ring
  have hc : ∀ r, 1 < r → ContinuousOn (h r) (Icc 0 1) := fun r hr =>
    (continuousOn_const.mul (continuousOn_resonance_real hr 1)).add
      (continuousOn_const.mul (continuousOn_resonance_real hr 2))
  have hi : ∀ r, 1 < r → IntervalIntegrable (h r) volume 0 1 := fun r hr =>
    (hc r hr).intervalIntegrable_of_Icc zero_le_one
  have hint : ∀ r, 1 < r → ∫ x in (0 : ℝ)..1, h r x = F₀ * resonance 1 r + g * resonance 2 r :=
    fun r hr => integral_combination hr
  have hdiff : ∫ x in (0 : ℝ)..1, (h p x - h q x) = 0 := by
    rw [intervalIntegral.integral_sub (hi p hp) (hi q hq), hint p hp, hint q hq, hp', hq',
      sub_self]
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, h p x - h q x = (q - p) * (h p x / (q - x ^ 2)) := by
    intro x hx
    have a1 := (den hp x hx).ne'
    have a2 := (den hq x hx).ne'
    rw [he, he]
    field_simp
    ring
  rcases le_or_gt 0 F₀ with hF | hF
  · -- the integrand is nonnegative
    have hnum : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ F₀ + g * x ^ 2 := by
      intro x hx
      have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
      rcases le_or_gt 0 g with hg0 | hg0
      · exact add_nonneg hF (mul_nonneg hg0 (sq_nonneg x))
      · nlinarith [mul_le_mul_of_nonpos_left hx2 hg0.le]
    refine (intervalIntegral.integral_pos zero_lt_one ((hc p hp).sub (hc q hq))
      (fun x hx => ?_) ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩).ne' hdiff
    · have hx' := Ioc_subset_Icc_self hx
      rw [Pi.sub_apply, hd x hx', he]
      exact mul_nonneg (sub_nonneg.2 hlt.le) (div_nonneg
        (div_nonneg (mul_nonneg (sq_nonneg x) (hnum x hx')) (den hp x hx').le) (den hq x hx').le)
    · have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      rw [Pi.sub_apply, hd 1 h1, he, one_pow, one_mul, mul_one]
      have hp1 := (den hp 1 h1).trans_eq (by rw [one_pow])
      have hq1 := (den hq 1 h1).trans_eq (by rw [one_pow])
      exact mul_pos (sub_pos.2 hlt) (div_pos (div_pos hA hp1) hq1)
  · -- the integrand changes sign once, and the weight `1/(q - x²)` increases
    have hg0 : 0 < g := by linarith
    set x₀ := √(-F₀ / g) with hx₀
    have hx2 : x₀ ^ 2 = -F₀ / g := sq_sqrt (div_nonneg (by linarith) hg0.le)
    have hx1 : x₀ ^ 2 < 1 := by
      rw [hx2, div_lt_one hg0]
      linarith
    have hq0 : 0 < q - x₀ ^ 2 := by linarith
    have hge : ∀ x ∈ Icc (0 : ℝ) 1, h p x / (q - x₀ ^ 2) ≤ h p x / (q - x ^ 2) := by
      intro x hx
      rw [← sub_nonneg]
      have a1 := (den hp x hx).ne'
      have a2 := (den hq x hx).ne'
      have hF0 : F₀ = -(g * x₀ ^ 2) := by
        rw [hx2]
        field_simp
      have e : h p x / (q - x ^ 2) - h p x / (q - x₀ ^ 2)
          = g * x ^ 2 * (x ^ 2 - x₀ ^ 2) ^ 2 / ((p - x ^ 2) * (q - x ^ 2) * (q - x₀ ^ 2)) := by
        rw [he, hF0]
        field_simp
        ring
      rw [e]
      exact div_nonneg (mul_nonneg (mul_nonneg hg0.le (sq_nonneg x)) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (den hp x hx).le (den hq x hx).le) hq0.le)
    have hi2 : IntervalIntegrable (fun x => h p x / (q - x ^ 2)) volume 0 1 :=
      ((hc p hp).div (continuousOn_const.sub (continuousOn_pow 2))
        fun x hx => (den hq x hx).ne').intervalIntegrable_of_Icc zero_le_one
    have hmono := intervalIntegral.integral_mono_on zero_le_one ((hi p hp).div_const _) hi2 hge
    rw [intervalIntegral.integral_div, hint p hp, hp'] at hmono
    have hpos : 0 < ∫ x in (0 : ℝ)..1, h p x / (q - x ^ 2) :=
      (div_pos (by linarith) hq0).trans_le hmono
    rw [intervalIntegral.integral_congr (g := fun x => (q - p) * (h p x / (q - x ^ 2)))
      (fun x hx => hd x (by rwa [uIcc_of_le zero_le_one] at hx)),
      intervalIntegral.integral_const_mul] at hdiff
    exact (mul_pos (sub_pos.2 hlt) hpos).ne' hdiff

/-- If `F₀ + g > 0` the longitudinal relation has a root above the cut. -/
private theorem exists_relation (hg : g < 3) (h : 0 < F₀ + g) :
    ∃ r, 1 < r ∧ (F₀ + g * r) * resonance 1 r = 1 := by
  set φ : ℝ → ℝ := fun r => (F₀ + g * r) * resonance 1 r with hφ
  have hnear : Tendsto φ (𝓝[>] 1) atTop := by
    have h1 : Tendsto (fun r : ℝ => F₀ + g * r) (𝓝[>] 1) (𝓝 (F₀ + g)) := by
      have hc : Continuous fun r : ℝ => F₀ + g * r := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    exact h1.pos_mul_atTop h tendsto_resonance_one_nhdsGT
  have hfar : Tendsto φ atTop (𝓝 (g / 3)) := by
    have h1 := (tendsto_resonance_one_atTop.const_mul F₀).add
      (tendsto_mul_resonance_one.const_mul g)
    rw [mul_zero, zero_add, mul_one_div] at h1
    exact h1.congr fun r => by
      rw [hφ]
      ring
  obtain ⟨p, hp1, hp⟩ := ((hnear.eventually_ge_atTop 1).and self_mem_nhdsWithin).exists
  have hp' : 1 < p := hp
  obtain ⟨q, hq1, hpq⟩ := ((hfar.eventually_le_const (u := 1) (by linarith)).and
    (eventually_gt_atTop p)).exists
  have hsub : Icc p q ⊆ Ioi 1 := fun x hx => hp'.trans_le hx.1
  have hcont : ContinuousOn φ (Icc p q) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
      (continuousOn_resonance_one.mono hsub)
  obtain ⟨r, hr, hr1⟩ := intermediate_value_Icc' hpq.le hcont ⟨hq1, hp1⟩
  exact ⟨r, hsub hr, hr1⟩

private theorem slope_lt_three (hF : -3 < F₁) : F₁ / (1 + F₁ / 3) < 3 := by
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- **Longitudinal zero sound exists iff `F₀ + F₁/(1 + F₁/3) > 0`.** -/
theorem exists_longitudinal_iff (hF : -3 < F₁) :
    (∃ s : ℝ, 1 < s ∧ (F₀ + F₁ / (1 + F₁ / 3) * s ^ 2) * resonance 1 (s ^ 2) = 1)
      ↔ 0 < F₀ + F₁ / (1 + F₁ / 3) := by
  constructor
  · rintro ⟨s, hs, h⟩
    exact pos_of_relation (slope_lt_three hF) (one_lt_pow₀ hs two_ne_zero) h
  · intro h
    obtain ⟨r, hr, h1⟩ := exists_relation (slope_lt_three hF) h
    have hs : 1 < √r := by
      rw [lt_sqrt zero_le_one, one_pow]
      exact hr
    exact ⟨√r, hs, by rwa [sq_sqrt (by linarith)]⟩

/-- The longitudinal velocity is unique. -/
theorem longitudinal_unique (hF : -3 < F₁) {s t : ℝ} (hs : 1 < s) (ht : 1 < t)
    (h₁ : (F₀ + F₁ / (1 + F₁ / 3) * s ^ 2) * resonance 1 (s ^ 2) = 1)
    (h₂ : (F₀ + F₁ / (1 + F₁ / 3) * t ^ 2) * resonance 1 (t ^ 2) = 1) : s = t := by
  have h := relation_unique (slope_lt_three hF) (one_lt_pow₀ hs two_ne_zero)
    (one_lt_pow₀ ht two_ne_zero) h₁ h₂
  exact (sq_eq_sq₀ (by linarith) (by linarith)).1 h

/-- `I₂ > I₁/3`: above the cut the weight `1/(r - x²)` favours large `x`. -/
private theorem resonance_one_lt_three_mul (hr : 1 < r) :
    resonance 1 r < 3 * resonance 2 r := by
  have h13 : (0 : ℝ) < r - 1 / 3 := by linarith
  have hi := fun k => intervalIntegrable_resonance hr k
  have key : ∫ x in (0 : ℝ)..1, (x ^ 4 - x ^ 2 / 3) / (r - 1 / 3)
      ≤ ∫ x in (0 : ℝ)..1, (x ^ (2 * 2) / (r - x ^ 2) - x ^ (2 * 1) / (r - x ^ 2) / 3) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) ((hi 2).sub ((hi 1).div_const _))
      fun x hx => ?_
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h0 : 0 < r - x ^ 2 := by linarith
    rw [← sub_nonneg]
    have e : x ^ (2 * 2) / (r - x ^ 2) - x ^ (2 * 1) / (r - x ^ 2) / 3
        - (x ^ 4 - x ^ 2 / 3) / (r - 1 / 3)
        = x ^ 2 * (x ^ 2 - 1 / 3) ^ 2 / ((r - x ^ 2) * (r - 1 / 3)) := by
      rw [show x ^ (2 * 2) / (r - x ^ 2) - x ^ (2 * 1) / (r - x ^ 2) / 3
          = x ^ 2 * (x ^ 2 - 1 / 3) / (r - x ^ 2) by ring,
        show x ^ 4 - x ^ 2 / 3 = x ^ 2 * (x ^ 2 - 1 / 3) by ring,
        div_sub_div _ _ h0.ne' h13.ne']
      congr 1
      ring
    rw [e]
    positivity
  have hl : ∫ x in (0 : ℝ)..1, (x ^ 4 - x ^ 2 / 3) / (r - 1 / 3) = 4 / 45 / (r - 1 / 3) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
      integral_pow, integral_pow]
    norm_num
  rw [hl, intervalIntegral.integral_sub (hi 2) ((hi 1).div_const _),
    intervalIntegral.integral_div] at key
  have : (0 : ℝ) < 4 / 45 / (r - 1 / 3) := div_pos (by norm_num) h13
  unfold resonance
  linarith

/-- **Zero sound is faster than first sound**: every longitudinal root has
`s² > (1 + F₀)(1 + F₁/3)/3 = c₁²/v_F²`. -/
theorem firstSound_lt_of_longitudinal (hF : -3 < F₁) (hs : 1 < s)
    (h : (F₀ + F₁ / (1 + F₁ / 3) * s ^ 2) * resonance 1 (s ^ 2) = 1) :
    (1 + F₀) * (1 + F₁ / 3) / 3 < s ^ 2 := by
  set r := s ^ 2 with hrs
  set g := F₁ / (1 + F₁ / 3) with hg
  have hr : 1 < r := one_lt_pow₀ hs two_ne_zero
  have hm : (0 : ℝ) < 1 + F₁ / 3 := by linarith
  have hR := resonance_pos hr 1
  have hG : 0 < F₀ + g * r := pos_of_mul_pos_left (h ▸ one_pos) hR.le
  have hrec := mul_resonance hr 1
  norm_num at hrec
  have h3 := mul_pos hG (sub_pos.2 (resonance_one_lt_three_mul hr))
  have e : (F₀ + g * r) * (3 * resonance 2 r - resonance 1 r) = 3 * r - (F₀ + g * r) - 1 := by
    linear_combination (3 * r - 1) * h - 3 * (F₀ + g * r) * hrec
  rw [e] at h3
  have hgm : g * (1 + F₁ / 3) = F₁ := div_mul_cancel₀ F₁ hm.ne'
  have h4 := mul_pos h3 hm
  have e2 : (3 * r - (F₀ + g * r) - 1) * (1 + F₁ / 3) = 3 * r - (1 + F₀) * (1 + F₁ / 3) := by
    linear_combination -r * hgm
  rw [e2] at h4
  linarith

/-! ### Transverse waves -/

/-- `T(r) = 1/6 - (r - 1) I₁(r)/2`. -/
private theorem transverseReal_eq (hr : 1 < r) :
    transverseReal r = 1 / 6 - (r - 1) * resonance 1 r / 2 := by
  have h := mul_resonance hr 1
  norm_num at h
  rw [transverseReal]
  linear_combination (1 / 2 : ℝ) * h

private theorem transverseReal_lt (hr : 1 < r) : transverseReal r < 1 / 6 := by
  rw [transverseReal_eq hr]
  have := mul_pos (sub_pos.2 hr) (resonance_pos hr 1)
  linarith

private theorem transverseReal_integral (hr : 1 < r) :
    transverseReal r = ∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x ^ 2) / (r - x ^ 2) / 2 := by
  rw [transverseReal, resonance, resonance, ← intervalIntegral.integral_sub
    (intervalIntegrable_resonance hr 1) (intervalIntegrable_resonance hr 2),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

private theorem strictAntiOn_transverseReal : StrictAntiOn transverseReal (Ioi 1) := by
  intro p (hp : 1 < p) q (hq : 1 < q) hpq
  have den : ∀ {r : ℝ}, 1 < r → ∀ x ∈ Icc (0 : ℝ) 1, 0 < r - x ^ 2 := fun hr x hx => by
    have : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
    linarith
  have hc : ∀ r : ℝ, 1 < r →
      ContinuousOn (fun x : ℝ => x ^ 2 * (1 - x ^ 2) / (r - x ^ 2) / 2) (Icc 0 1) := fun r hr =>
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (den hr x hx).ne').div_const _
  have hnum : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ x ^ 2 * (1 - x ^ 2) := fun x hx =>
    mul_nonneg (sq_nonneg x) (sub_nonneg.2 (pow_le_one₀ hx.1 hx.2))
  rw [transverseReal_integral hp, transverseReal_integral hq]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (hc q hq) (hc p hp) (fun x hx => ?_) ⟨1 / 2, by norm_num, ?_⟩
  · have hx' := Ioc_subset_Icc_self hx
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (hnum x hx') (den hp x hx')
      (by linarith)) zero_le_two
  · have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    refine div_lt_div_of_pos_right (div_lt_div_of_pos_left ?_ (den hp _ h2) (by linarith))
      two_pos
    norm_num

/-- At the edge of the cut `T → 1/6`. -/
private theorem tendsto_transverseReal : Tendsto transverseReal (𝓝[>] 1) (𝓝 (1 / 6)) := by
  have h0 : Tendsto (fun r => (r - 1) * resonance 1 r) (𝓝[>] 1) (𝓝 0) := by
    have hb : Tendsto (fun r : ℝ => √(r * (r - 1))) (𝓝[>] 1) (𝓝 0) := by
      have hc : Continuous fun r : ℝ => √(r * (r - 1)) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
      exact mul_nonneg (by linarith) (resonance_pos hr 1).le
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    have h1 : 0 < r - 1 := sub_pos.2 hr
    have hs : 1 < √r := by
      rw [lt_sqrt zero_le_one, one_pow]
      exact hr
    have h := resonance_one_sq hs
    rw [sq_sqrt (by linarith)] at h
    -- `log t ≤ t - 1` at `t = (√r + 1)/(√r - 1)`, refined with `√t`
    set t := (√r + 1) / (√r - 1) with ht
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : 1 ≤ t := by
      rw [ht, one_le_div (by linarith)]
      linarith
    have hlog : log t ≤ √t - (√t)⁻¹ := by
      have hu : 1 ≤ √t := by
        rw [le_sqrt zero_le_one ht0.le, one_pow]
        exact ht1
      have h2 := self_le_sinh_iff.2 (log_nonneg hu)
      rw [sinh_log (by linarith), log_sqrt ht0.le] at h2
      linarith
    have hsq : √t - (√t)⁻¹ = 2 / √(r - 1) := by
      have hst : 0 < √t := sqrt_pos.2 ht0
      have e : t = (√r + 1) ^ 2 / (r - 1) := by
        have : √r - 1 ≠ 0 := by linarith
        rw [ht, div_eq_div_iff this h1.ne']
        linear_combination (√r + 1) * (-sq_sqrt (show (0 : ℝ) ≤ r by linarith))
      have e2 : √t = (√r + 1) / √(r - 1) := by
        rw [e, sqrt_div (sq_nonneg _), sqrt_sq (by positivity)]
      have h3 : √(r - 1) ≠ 0 := (sqrt_pos.2 h1).ne'
      have h4 : √r + 1 ≠ 0 := by positivity
      rw [e2, inv_div]
      field_simp
      linear_combination sq_sqrt (show (0 : ℝ) ≤ r by linarith) - sq_sqrt h1.le
    rw [h]
    have h5 : √r / 2 * log t - 1 ≤ √r / √(r - 1) := by
      have h6 := mul_le_mul_of_nonneg_left (hlog.trans_eq hsq) (show 0 ≤ √r / 2 by positivity)
      have e : √r / 2 * (2 / √(r - 1)) = √r / √(r - 1) := by ring
      linarith
    refine (mul_le_mul_of_nonneg_left h5 h1.le).trans_eq ?_
    rw [sqrt_mul (by linarith), mul_div_left_comm, div_sqrt]
  have h := (h0.div_const 2).const_sub (1 / 6)
  rw [zero_div, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
  rw [transverseReal_eq hr]

/-- **Transverse zero sound exists iff `F₁ > 6`.** -/
theorem exists_transverse_iff :
    (∃ s : ℝ, 1 < s ∧ F₁ * transverseReal (s ^ 2) = 1) ↔ 6 < F₁ := by
  constructor
  · rintro ⟨s, hs, h⟩
    have hr : 1 < s ^ 2 := one_lt_pow₀ hs two_ne_zero
    have h1 := transverseReal_lt hr
    have h2 : 0 ≤ transverseReal (s ^ 2) := by
      rw [transverseReal_integral hr]
      refine intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_
      have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
      exact div_nonneg (div_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by linarith))
        zero_le_two
    have hF : 0 < F₁ := pos_of_mul_pos_left (h ▸ one_pos) h2
    nlinarith [mul_lt_mul_of_pos_left h1 hF]
  · intro hF
    have hF0 : 0 < F₁ := by linarith
    have hy : F₁⁻¹ < 1 / 6 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) hF
    obtain ⟨p, hp1, hp⟩ := ((tendsto_transverseReal.eventually_const_le hy).and
      self_mem_nhdsWithin).exists
    have hp' : 1 < p := hp
    have hfar : Tendsto transverseReal atTop (𝓝 0) := by
      have h2 : Tendsto (resonance 2) atTop (𝓝 0) := by
        have h := (tendsto_mul_resonance_one.sub_const (1 / 3))
        rw [sub_self] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop 1] with r hr
        have := mul_resonance hr 1
        norm_num at this
        linarith
      have h := (tendsto_resonance_one_atTop.sub h2).div_const 2
      rwa [sub_zero, zero_div] at h
    obtain ⟨q, hq1, hpq⟩ := ((hfar.eventually_le_const (inv_pos.2 hF0)).and
      (eventually_gt_atTop p)).exists
    have hsub : Icc p q ⊆ Ioi 1 := fun x hx => hp'.trans_le hx.1
    have h2 : ContinuousOn (resonance 2) (Ioi 1) := by
      have h : ContinuousOn (fun r => r * resonance 1 r - 1 / 3) (Ioi 1) :=
        (continuousOn_id.mul continuousOn_resonance_one).sub continuousOn_const
      refine h.congr fun r (hr : 1 < r) => ?_
      have := mul_resonance hr 1
      norm_num at this
      linarith
    have hcont : ContinuousOn transverseReal (Icc p q) :=
      ((continuousOn_resonance_one.sub h2).div_const 2).mono hsub
    obtain ⟨r, hr, hr1⟩ := intermediate_value_Icc' hpq.le hcont ⟨hq1, hp1⟩
    have hr' : 1 < r := hsub hr
    have hs : 1 < √r := by
      rw [lt_sqrt zero_le_one, one_pow]
      exact hr'
    refine ⟨√r, hs, ?_⟩
    rw [sq_sqrt (by linarith), hr1, mul_inv_cancel₀ hF0.ne']

/-- The transverse velocity is unique. -/
theorem transverse_unique {s t : ℝ} (hs : 1 < s) (ht : 1 < t)
    (h₁ : F₁ * transverseReal (s ^ 2) = 1) (h₂ : F₁ * transverseReal (t ^ 2) = 1) : s = t := by
  have hF : F₁ ≠ 0 := left_ne_zero_of_mul_eq_one h₁
  have h : transverseReal (s ^ 2) = transverseReal (t ^ 2) :=
    mul_left_cancel₀ hF (h₁.trans h₂.symm)
  have h' := strictAntiOn_transverseReal.injOn (one_lt_pow₀ hs two_ne_zero)
    (one_lt_pow₀ ht two_ne_zero) h
  exact (sq_eq_sq₀ (by linarith) (by linarith)).1 h'

end PhysicsMath.CondensedMatter.FermiLiquids
