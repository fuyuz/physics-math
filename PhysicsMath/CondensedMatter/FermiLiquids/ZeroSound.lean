module

public import PhysicsMath.CondensedMatter.FermiLiquids.DispersionRelations

/-!
# Zero sound

With the isotropic parameter `F₀` alone, a collisionless mode with `s = ω/(k v_F)` outside
`[-1, 1]` exists iff `F₀ I(s²) = 1`, where for `s > 1`

`I(s²) = (s/2) log((s+1)/(s-1)) - 1`.

This classifies all such modes of the complex plane:

- `F₀ > 0`: two real ones, `s = ±s₀` with `s₀ > 1`, the **zero sound**. `s₀` increases with `F₀`,
  with `s₀²/F₀ → 1/3` for strong and `s₀ - 1 ∼ 2 e^{-2-2/F₀}` for weak repulsion.
- `-1 ≤ F₀ ≤ 0`: none.
- `F₀ < -1`: `s = ±iσ` with `1/|F₀| = 1 - σ arctan(1/σ)`: exactly one mode grows. This is the
  dynamical side of Pomeranchuk's instability.

## Physical assumptions
- Those of `Collisionless.lean`, with `F_l = 0` for `l ≥ 1`.

## Main definitions
- `zeroSoundSpeed F₀`

## Main results
- `exists_mode_iff_monopole`
- `exists_mode_iff_of_pos`, `not_exists_mode_of_mem_Icc`, `exists_mode_iff_of_lt_neg_one`
- `exists_zeroSound_iff`: **real `s > 1` exists iff `F₀ > 0`**, and `eq_zeroSoundSpeed`
- `strictMonoOn_zeroSoundSpeed`
- `tendsto_zeroSoundSpeed_sq_div`, `tendsto_zeroSoundSpeed_sub_one`

## Not covered
Damping by collisions, and the crossover to first sound as the frequency is lowered.

## References
- L. D. Landau, *Oscillations in a Fermi liquid*, Sov. Phys. JETP **5**, 101 (1957)
- W. R. Abel, A. C. Anderson, J. C. Wheatley, *Propagation of zero sound in liquid He³ at low
  temperatures*, Phys. Rev. Lett. **17**, 74 (1966)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FermiLiquids

open Real MeasureTheory Set Matrix Filter
open PhysicsMath.Mathematics
open scoped Real Topology

variable {F₀ s σ : ℝ} {a : Space3}

/-- **The dispersion relation for `F₀` alone**: `F₀ I(s²) = 1`. -/
theorem exists_mode_iff_monopole {s : ℂ} (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) (ha : a ⬝ᵥ a = 1)
    (F₀ : ℝ) :
    (∃ u, IsCollisionlessMode (fun _ => F₀) s a u)
      ↔ F₀ * resonanceIntegral 1 (s ^ 2) = 1 := by
  have h := exists_isCollisionlessMode_iff (F₀ := F₀) (F₁ := 0) (by norm_num) hs ha
  simpa using h

private theorem off_of_one_lt (hs : 1 < s) : ∀ x ∈ Icc (-1 : ℝ) 1, (s : ℂ) ≠ x := by
  intro x hx h
  rw [Complex.ofReal_inj] at h
  linarith [hx.2]

/-- For a real `s > 1` the dispersion relation is `F₀ I(s²) = 1`. -/
theorem exists_zeroSound_mode_iff (hs : 1 < s) (ha : a ⬝ᵥ a = 1) (F₀ : ℝ) :
    (∃ u, IsCollisionlessMode (fun _ => F₀) (s : ℂ) a u) ↔ F₀ * resonance 1 (s ^ 2) = 1 := by
  rw [exists_mode_iff_monopole (off_of_one_lt hs) ha, ← Complex.ofReal_pow,
    resonanceIntegral_ofReal]
  exact_mod_cast Iff.rfl

/-- In closed form: `F₀ ((s/2) log((s+1)/(s-1)) - 1) = 1`. -/
theorem exists_zeroSound_mode_iff_log (hs : 1 < s) (ha : a ⬝ᵥ a = 1) (F₀ : ℝ) :
    (∃ u, IsCollisionlessMode (fun _ => F₀) (s : ℂ) a u)
      ↔ F₀ * (s / 2 * log ((s + 1) / (s - 1)) - 1) = 1 := by
  rw [exists_zeroSound_mode_iff hs ha, resonance_one_sq hs]

private theorem one_lt_sq_of_one_lt (hs : 1 < s) : 1 < s ^ 2 := one_lt_pow₀ hs two_ne_zero

private theorem existsUnique_speed (hF : 0 < F₀) :
    ∃! s : ℝ, 1 < s ∧ F₀ * resonance 1 (s ^ 2) = 1 := by
  obtain ⟨r, ⟨hr, h⟩, huniq⟩ := existsUnique_resonance_one_eq (inv_pos.2 hF)
  have hs : 1 < √r := by
    rw [lt_sqrt zero_le_one, one_pow]
    exact hr
  refine ⟨√r, ⟨hs, by rw [sq_sqrt (by linarith), h, mul_inv_cancel₀ hF.ne']⟩, ?_⟩
  rintro s ⟨hs1, h1⟩
  have h2 : s ^ 2 = r := huniq _ ⟨one_lt_sq_of_one_lt hs1, eq_inv_of_mul_eq_one_right h1⟩
  rw [← h2, sqrt_sq (by linarith)]

/-- **Zero sound exists iff the interaction repels**: there is a mode with a real `s > 1` iff
`F₀ > 0`. -/
theorem exists_zeroSound_iff (ha : a ⬝ᵥ a = 1) :
    (∃ s : ℝ, 1 < s ∧ ∃ u, IsCollisionlessMode (fun _ => F₀) (s : ℂ) a u) ↔ 0 < F₀ := by
  constructor
  · rintro ⟨s, hs, h⟩
    rw [exists_zeroSound_mode_iff hs ha] at h
    exact pos_of_mul_pos_left (h ▸ one_pos) (resonance_pos (one_lt_sq_of_one_lt hs) 1).le
  · intro hF
    obtain ⟨s, ⟨hs, h⟩, -⟩ := existsUnique_speed hF
    exact ⟨s, hs, (exists_zeroSound_mode_iff hs ha F₀).2 h⟩

open Classical in
/-- **The velocity of zero sound** in units of `v_F`: the root `s > 1` of `F₀ I(s²) = 1`. -/
noncomputable def zeroSoundSpeed (F₀ : ℝ) : ℝ :=
  epsilon fun s : ℝ => 1 < s ∧ F₀ * resonance 1 (s ^ 2) = 1

theorem zeroSoundSpeed_spec (hF : 0 < F₀) :
    1 < zeroSoundSpeed F₀ ∧ F₀ * resonance 1 (zeroSoundSpeed F₀ ^ 2) = 1 :=
  Classical.epsilon_spec (existsUnique_speed hF).exists

/-- The zero sound mode is unique. -/
theorem eq_zeroSoundSpeed (hs : 1 < s) (ha : a ⬝ᵥ a = 1)
    (h : ∃ u, IsCollisionlessMode (fun _ => F₀) (s : ℂ) a u) : s = zeroSoundSpeed F₀ := by
  have hF : 0 < F₀ := (exists_zeroSound_iff ha).1 ⟨s, hs, h⟩
  exact (existsUnique_speed hF).unique ⟨hs, (exists_zeroSound_mode_iff hs ha F₀).1 h⟩
    (zeroSoundSpeed_spec hF)

private theorem resonance_speed (hF : 0 < F₀) : resonance 1 (zeroSoundSpeed F₀ ^ 2) = F₀⁻¹ :=
  eq_inv_of_mul_eq_one_right (zeroSoundSpeed_spec hF).2

/-- **Zero sound becomes faster with stronger repulsion.** -/
theorem strictMonoOn_zeroSoundSpeed : StrictMonoOn zeroSoundSpeed (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have h1 := (zeroSoundSpeed_spec hx).1
  have h2 := (zeroSoundSpeed_spec hy).1
  have h : resonance 1 (zeroSoundSpeed y ^ 2) < resonance 1 (zeroSoundSpeed x ^ 2) := by
    rw [resonance_speed hx, resonance_speed hy]
    exact inv_strictAnti₀ hx hxy
  have h3 := ((strictAntiOn_resonance 1).lt_iff_gt (one_lt_sq_of_one_lt h2)
    (one_lt_sq_of_one_lt h1)).1 h
  exact (sq_lt_sq₀ (by linarith) (by linarith)).1 h3

/-- **Strong repulsion**: `s₀²/F₀ → 1/3`. -/
theorem tendsto_zeroSoundSpeed_sq_div :
    Tendsto (fun F₀ => zeroSoundSpeed F₀ ^ 2 / F₀) atTop (𝓝 (1 / 3)) := by
  have hr : Tendsto (fun F₀ => zeroSoundSpeed F₀ ^ 2) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    have h2 : (1 : ℝ) < max M 2 := lt_max_of_lt_right one_lt_two
    have hR := resonance_pos h2 1
    filter_upwards [eventually_gt_atTop (resonance 1 (max M 2))⁻¹] with F hF
    have hF0 : 0 < F := (inv_pos.2 hR).trans hF
    refine (le_max_left M 2).trans (le_of_lt ?_)
    refine ((strictAntiOn_resonance 1).lt_iff_gt
      (one_lt_sq_of_one_lt (zeroSoundSpeed_spec hF0).1) h2).1 ?_
    rw [resonance_speed hF0]
    exact inv_lt_of_inv_lt₀ hR hF
  refine (tendsto_mul_resonance_one.comp hr).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with F hF
  rw [Function.comp_apply, resonance_speed hF, div_eq_mul_inv]

private theorem tendsto_zeroSoundSpeed_one : Tendsto zeroSoundSpeed (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with F (hF : 0 < F)
    exact hb.trans (zeroSoundSpeed_spec hF).1
  · have hb2 : 1 < b ^ 2 := one_lt_sq_of_one_lt hb
    have hR := resonance_pos hb2 1
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hR)] with F hF
    have h1 := (zeroSoundSpeed_spec hF.1).1
    have h : resonance 1 (b ^ 2) < resonance 1 (zeroSoundSpeed F ^ 2) := by
      rw [resonance_speed hF.1]
      exact lt_inv_of_lt_inv₀ hF.1 hF.2
    have h3 := ((strictAntiOn_resonance 1).lt_iff_gt hb2 (one_lt_sq_of_one_lt h1)).1 h
    exact (sq_lt_sq₀ (by linarith) (by linarith)).1 h3

/-- **Weak repulsion**: `s₀ - 1 ∼ 2 e^{-2 - 2/F₀}`, exponentially close to the Fermi velocity. -/
theorem tendsto_zeroSoundSpeed_sub_one :
    Tendsto (fun F₀ => (zeroSoundSpeed F₀ - 1) / (2 * exp (-2 - 2 / F₀))) (𝓝[>] 0) (𝓝 1) := by
  -- the dispersion relation solved for `s - 1`
  have solve : ∀ F : ℝ, 0 < F → zeroSoundSpeed F - 1
      = (zeroSoundSpeed F + 1) * exp (-(2 * (1 + F⁻¹) / zeroSoundSpeed F)) := by
    intro F hF
    obtain ⟨h1, h2⟩ := zeroSoundSpeed_spec hF
    set s := zeroSoundSpeed F with hs
    have hm : 0 < s - 1 := by linarith
    have hp : 0 < s + 1 := by linarith
    have hlog : log ((s + 1) / (s - 1)) = 2 * (1 + F⁻¹) / s := by
      have h := resonance_speed hF
      rw [← hs, resonance_one_sq h1] at h
      rw [← h]
      have : s ≠ 0 := by linarith
      field_simp
      ring
    rw [exp_neg, ← hlog, exp_log (div_pos hp hm), inv_div]
    field_simp
  have hs := tendsto_zeroSoundSpeed_one
  have hsmall : Tendsto (fun F => (zeroSoundSpeed F - 1) / F) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun F : ℝ => 3 * (F⁻¹ ^ 1 * exp (-F⁻¹))) (𝓝[>] 0) (𝓝 (3 * 0)) :=
      ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_inv_nhdsGT_zero).const_mul 3
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with F (hF : 0 < F)
      exact div_nonneg (by linarith [(zeroSoundSpeed_spec hF).1]) hF.le
    · filter_upwards [self_mem_nhdsWithin, hs.eventually_le_const one_lt_two]
        with F (hF : 0 < F) h2
      have h1 := (zeroSoundSpeed_spec hF).1
      have hexp : exp (-(2 * (1 + F⁻¹) / zeroSoundSpeed F)) ≤ exp (-F⁻¹) := by
        refine exp_le_exp.2 (neg_le_neg ?_)
        rw [le_div_iff₀ (by linarith)]
        have := inv_pos.2 hF
        nlinarith
      rw [pow_one, div_eq_inv_mul, solve F hF]
      have h3 : (zeroSoundSpeed F + 1) * exp (-(2 * (1 + F⁻¹) / zeroSoundSpeed F))
          ≤ 3 * exp (-F⁻¹) := mul_le_mul (by linarith) hexp (exp_pos _).le (by norm_num)
      exact (mul_le_mul_of_nonneg_left h3 (inv_pos.2 hF).le).trans_eq (by ring)
  have hexp : Tendsto (fun F => 2 * (1 + F⁻¹) * (zeroSoundSpeed F - 1) / zeroSoundSpeed F)
      (𝓝[>] 0) (𝓝 0) := by
    have h := (((hs.sub_const 1).add hsmall).const_mul 2).div hs one_ne_zero
    rw [sub_self, add_zero, mul_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with F (hF : 0 < F)
    simp only [Pi.div_apply]
    field_simp
  have h := ((hs.add_const 1).div_const 2).mul ((continuous_exp.tendsto 0).comp hexp)
  rw [exp_zero, mul_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with F (hF : 0 < F)
  have h1 := (zeroSoundSpeed_spec hF).1
  have e : exp (2 * (1 + F⁻¹) * (zeroSoundSpeed F - 1) / zeroSoundSpeed F)
      = exp (-(2 * (1 + F⁻¹) / zeroSoundSpeed F)) / exp (-2 - 2 / F) := by
    rw [← exp_sub]
    congr 1
    have : zeroSoundSpeed F ≠ 0 := by linarith
    field_simp
    ring
  rw [Function.comp_apply, e]
  conv_rhs => rw [solve F hF]
  ring

/-! ### The whole complex plane -/

/-- A solution of `F₀ I(s²) = 1` off `[-1, 1]` has a real square: above `1` for repulsion, below
`0` for an attraction stronger than `-1`. -/
private theorem cases_of_relation {s : ℂ} (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x)
    (h : (F₀ : ℂ) * resonanceIntegral 1 (s ^ 2) = 1) :
    ∃ r : ℝ, s ^ 2 = r ∧ F₀ * resonance 1 r = 1 ∧ (0 < F₀ ∧ 1 < r ∨ F₀ < -1 ∧ r < 0) := by
  have him := im_eq_zero_of_resonanceIntegral_combination (sq_ne_sq_of_off_interval hs) h
  set r := (s ^ 2).re with hr
  have e : s ^ 2 = r := Complex.ext (by simp [hr]) (by simpa using him)
  have hrel : F₀ * resonance 1 r = 1 := by
    rw [e, resonanceIntegral_ofReal] at h
    exact_mod_cast h
  refine ⟨r, e, hrel, ?_⟩
  have hout : r < 0 ∨ 1 < r := by
    by_contra hcon
    push Not at hcon
    refine sq_ne_sq_of_off_interval hs (√r) ⟨sqrt_nonneg _, (sqrt_le_one).2 hcon.2⟩ ?_
    rw [e, ← Complex.ofReal_pow, sq_sqrt hcon.1]
  rcases hout with h0 | h1
  · refine Or.inr ⟨?_, h0⟩
    set σ := √(-r) with hσ
    have hσ0 : 0 < σ := sqrt_pos.2 (neg_pos.2 h0)
    have hr' : r = -σ ^ 2 := by
      rw [hσ, sq_sqrt (neg_pos.2 h0).le, neg_neg]
    rw [hr', resonance_one_neg_sq hσ0.ne'] at hrel
    have h1 : σ * arctan σ⁻¹ < 1 := by
      have h2 : arctan σ⁻¹ < σ⁻¹ := by
        have h3 := lt_tan (arctan_pos.2 (inv_pos.2 hσ0)) (arctan_lt_pi_div_two _)
        rwa [tan_arctan] at h3
      exact (mul_lt_mul_of_pos_left h2 hσ0).trans_eq (mul_inv_cancel₀ hσ0.ne')
    have h4 : 0 < σ * arctan σ⁻¹ := mul_pos hσ0 (arctan_pos.2 (inv_pos.2 hσ0))
    by_contra hcon
    push Not at hcon
    rcases le_or_gt F₀ 0 with hF | hF
    · nlinarith [mul_le_mul_of_nonneg_right hcon (sub_pos.2 h1).le]
    · nlinarith [mul_pos hF (sub_pos.2 h1)]
  · exact Or.inl ⟨pos_of_mul_pos_left (hrel ▸ one_pos) (resonance_pos h1 1).le, h1⟩

/-- **Repulsion**: the only modes off `[-1, 1]` are the two of zero sound, `s = ±s₀`. -/
theorem exists_mode_iff_of_pos (hF : 0 < F₀) (ha : a ⬝ᵥ a = 1) {s : ℂ}
    (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) :
    (∃ u, IsCollisionlessMode (fun _ => F₀) s a u)
      ↔ s = zeroSoundSpeed F₀ ∨ s = -zeroSoundSpeed F₀ := by
  obtain ⟨h1, h2⟩ := zeroSoundSpeed_spec hF
  rw [exists_mode_iff_monopole hs ha, ← sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · intro h
    obtain ⟨r, e, hrel, ⟨-, hr⟩ | ⟨hF', -⟩⟩ := cases_of_relation hs h
    · have hs1 : 1 < √r := by
        rw [lt_sqrt zero_le_one, one_pow]
        exact hr
      have h3 : √r = zeroSoundSpeed F₀ := (existsUnique_speed hF).unique
        ⟨hs1, by rwa [sq_sqrt (by linarith)]⟩ ⟨h1, h2⟩
      rw [e, ← h3, ← Complex.ofReal_pow, sq_sqrt (by linarith)]
    · linarith
  · intro h
    rw [h, ← Complex.ofReal_pow, resonanceIntegral_ofReal]
    exact_mod_cast h2

/-- **A weak attraction** `-1 ≤ F₀ ≤ 0` supports no mode off `[-1, 1]`, neither undamped nor
growing. -/
theorem not_exists_mode_of_mem_Icc (hF : F₀ ∈ Icc (-1 : ℝ) 0) (ha : a ⬝ᵥ a = 1) {s : ℂ}
    (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) :
    ¬∃ u, IsCollisionlessMode (fun _ => F₀) s a u := by
  rw [exists_mode_iff_monopole hs ha]
  intro h
  obtain ⟨r, -, -, ⟨h0, -⟩ | ⟨h1, -⟩⟩ := cases_of_relation hs h
  · exact h0.not_ge hF.2
  · exact h1.not_ge hF.1

private theorem existsUnique_growth (hF : F₀ < -1) :
    ∃! σ : ℝ, 0 < σ ∧ 1 - σ * arctan σ⁻¹ = (-F₀)⁻¹ := by
  set y := (-F₀)⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 (by linarith)
  have hy1 : y < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hval : ∀ σ : ℝ, 0 < σ → 1 - σ * arctan σ⁻¹ = -resonance 1 (-σ ^ 2) := fun σ hσ => by
    rw [resonance_one_neg_sq hσ.ne']
    ring
  -- `1 - σ arctan(1/σ) = ∫ x²/(x² + σ²)` decreases
  have hanti : StrictAntiOn (fun σ : ℝ => 1 - σ * arctan σ⁻¹) (Ioi 0) := by
    intro p (hp : 0 < p) q (hq : 0 < q) hpq
    have hc : ∀ σ : ℝ, 0 < σ → Continuous fun x : ℝ => x ^ 2 / (x ^ 2 + σ ^ 2) := fun σ hσ =>
      (continuous_pow 2).div ((continuous_pow 2).add continuous_const) fun x => by positivity
    have hint : ∀ σ : ℝ, 0 < σ →
        1 - σ * arctan σ⁻¹ = ∫ x in (0 : ℝ)..1, x ^ 2 / (x ^ 2 + σ ^ 2) := fun σ hσ => by
      rw [hval σ hσ, resonance, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [mul_one, show -σ ^ 2 - x ^ 2 = -(x ^ 2 + σ ^ 2) by ring, div_neg, neg_neg]
    have key : ∀ x : ℝ, x ^ 2 / (x ^ 2 + q ^ 2) ≤ x ^ 2 / (x ^ 2 + p ^ 2) := fun x =>
      div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
        (by linarith [pow_le_pow_left₀ hp.le hpq.le 2])
    simp only [hint p hp, hint q hq]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (hc q hq).continuousOn (hc p hp).continuousOn (fun x _ => key x)
      ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
    exact div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by linarith [pow_lt_pow_left₀ hpq hp.le two_ne_zero])
  have hcont : ContinuousOn (fun σ : ℝ => 1 - σ * arctan σ⁻¹) (Ioi 0) :=
    continuousOn_const.sub (continuousOn_id.mul
      (continuous_arctan.comp_continuousOn (continuousOn_inv₀.mono fun x hx => ne_of_gt hx)))
  -- a small `σ` and a large one
  set p := min ((1 - y) / 2) 1 with hp
  have hp0 : 0 < p := lt_min (by linarith) one_pos
  have hfp : y ≤ 1 - p * arctan p⁻¹ := by
    have h1 : p * arctan p⁻¹ ≤ p * 2 := mul_le_mul_of_nonneg_left
      ((arctan_lt_pi_div_two _).le.trans (by linarith [pi_le_four])) hp0.le
    have h2 : p ≤ (1 - y) / 2 := min_le_left _ _
    linarith
  set q := max (y⁻¹) 1 with hq
  have hq1 : 1 ≤ q := le_max_right _ _
  have hq0 : 0 < q := one_pos.trans_le hq1
  have hfq : 1 - q * arctan q⁻¹ ≤ y := by
    have h1 : q⁻¹ / (1 + q⁻¹ ^ 2) ≤ arctan q⁻¹ := by
      have hmono : MonotoneOn (fun x : ℝ => arctan x - x / (1 + x ^ 2)) (Ici 0) := by
        have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => arctan x - x / (1 + x ^ 2))
            (2 * x ^ 2 / (1 + x ^ 2) ^ 2) x := fun x => by
          have h0 : 1 + x ^ 2 ≠ 0 := by positivity
          refine ((hasDerivAt_arctan x).sub ((hasDerivAt_id' x).div
            ((hasDerivAt_pow 2 x).const_add 1) h0)).congr_deriv ?_
          field_simp
          ring
        exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).hasDerivWithinAt) fun x _ => by positivity
      have h := hmono self_mem_Ici (inv_pos.2 hq0).le (inv_pos.2 hq0).le
      simp only [arctan_zero, zero_div, sub_zero] at h
      exact sub_nonneg.1 h
    have h2 : q * (q⁻¹ / (1 + q⁻¹ ^ 2)) = q ^ 2 / (q ^ 2 + 1) := by
      field_simp
    have h3 : q ^ 2 / (q ^ 2 + 1) ≤ q * arctan q⁻¹ :=
      h2 ▸ mul_le_mul_of_nonneg_left h1 hq0.le
    have h4 : 1 - q ^ 2 / (q ^ 2 + 1) = (q ^ 2 + 1)⁻¹ := by
      field_simp
      ring
    have h5 : (q ^ 2 + 1)⁻¹ ≤ y := by
      refine inv_le_of_inv_le₀ hy0 ?_
      have : y⁻¹ ≤ q := le_max_left _ _
      nlinarith
    linarith
  have hpq : p ≤ q := (min_le_right _ _).trans hq1
  obtain ⟨σ, hσ, h⟩ := intermediate_value_Icc' hpq
    (hcont.mono fun x hx => hp0.trans_le hx.1) ⟨hfq, hfp⟩
  have hσ0 : 0 < σ := hp0.trans_le hσ.1
  exact ⟨σ, ⟨hσ0, h⟩, fun τ hτ => hanti.injOn hτ.1 hσ0 (hτ.2.trans h.symm)⟩

/-- **A strong attraction** `F₀ < -1`: there is exactly one `σ > 0` with
`1/|F₀| = 1 - σ arctan(1/σ)`, and the modes off `[-1, 1]` are `s = ±iσ`. The mode `iσ` grows as
`e^{σ k v_F t}`. -/
theorem exists_mode_iff_of_lt_neg_one (hF : F₀ < -1) (ha : a ⬝ᵥ a = 1) :
    ∃ σ : ℝ, 0 < σ ∧ 1 - σ * arctan σ⁻¹ = (-F₀)⁻¹ ∧
      (∀ τ : ℝ, 0 < τ → 1 - τ * arctan τ⁻¹ = (-F₀)⁻¹ → τ = σ) ∧
      ∀ s : ℂ, (∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) →
        ((∃ u, IsCollisionlessMode (fun _ => F₀) s a u)
          ↔ s = Complex.I * σ ∨ s = -(Complex.I * σ)) := by
  obtain ⟨σ, ⟨hσ, h⟩, huniq⟩ := existsUnique_growth hF
  have hF0 : -F₀ ≠ 0 := by linarith
  have rel : ∀ τ : ℝ, τ ≠ 0 →
      (F₀ * resonance 1 (-τ ^ 2) = 1 ↔ 1 - τ * arctan τ⁻¹ = (-F₀)⁻¹) := by
    intro τ hτ
    rw [resonance_one_neg_sq hτ]
    constructor
    · intro h
      exact eq_inv_of_mul_eq_one_right (by linear_combination h)
    · intro h
      have h1 := mul_inv_cancel₀ hF0
      rw [← h] at h1
      linear_combination h1
  have hsq : (Complex.I * σ) ^ 2 = ((-σ ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  refine ⟨σ, hσ, h, fun τ hτ hτ' => huniq τ ⟨hτ, hτ'⟩, fun s hs => ?_⟩
  rw [exists_mode_iff_monopole hs ha, ← sq_eq_sq_iff_eq_or_eq_neg, hsq]
  constructor
  · intro hr
    obtain ⟨r, e, hrel, ⟨hF', -⟩ | ⟨-, h0⟩⟩ := cases_of_relation hs hr
    · linarith
    have hτ : 0 < √(-r) := sqrt_pos.2 (neg_pos.2 h0)
    have hr' : r = -√(-r) ^ 2 := by rw [sq_sqrt (neg_pos.2 h0).le, neg_neg]
    rw [hr'] at hrel e
    rw [e, huniq _ ⟨hτ, (rel _ hτ.ne').1 hrel⟩]
  · intro e
    rw [e, resonanceIntegral_ofReal]
    exact_mod_cast (rel σ hσ.ne').2 h

end PhysicsMath.CondensedMatter.FermiLiquids
