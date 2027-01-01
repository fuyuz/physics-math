module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.NearEquilibrium
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SharpCurrentForm

/-!
# Uniform rates relax most slowly

For a ring with the same rate `a` for all jumps forward and the same rate `b ≠ a` for all jumps
backward, the inequalities of `TwoPointBound.lean` and `SharpCurrentForm.lean` are equalities for
all modes, whatever the ratio of the decay rate and the frequency is. So among all rings with the
same number of states, the same affinity and the same current, and among the modes with the same
number `W` of turns and with `λ_R ≤ λ_I`, the mode of the uniform ring decays most slowly.

That uniform rates give the largest coherence for a given affinity was conjectured by Barato and
Seifert; Kolchinsky, Ohga and Ito have the form with the winding number. The comparison of the decay
rates at a given current was not found in the literature in a search in January 2027.

## Physical assumptions
The system is a Markov jump process on a single cycle with positive rates, in its stationary state.

## Main results
- `SingleCycle.tanh_affinity_uniform`: `tanh (A / 2N) = (a - b) / (a + b)`
- `SingleCycle.windingNumber_uniform`: the plane wave with the wave number `2πk/N < π` turns `k`
  times
- `SingleCycle.uniform_sector_eq`, `SingleCycle.uniform_two_point_eq`,
  `SingleCycle.uniform_sharp_eq`: **the three equalities**
- `SingleCycle.exists_uniform_slower`: **the uniform ring with the same current and the same
  affinity has a mode with the same number of turns that does not decay faster**

## References
- A. C. Barato, U. Seifert, *Coherence of biochemical oscillations is bounded by driving force and
  network topology*, Phys. Rev. E **95**, 062409 (2017)
- A. Kolchinsky, N. Ohga, S. Ito, *Cycle affinity and winding localize eigenvalues of Markov
  generators*, arXiv:2605.15884 (2026)
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] {a b : ℝ} (hN : 3 ≤ N) (ha : 0 < a) (hb : 0 < b)

/-- The mean force per bond of a uniform ring. -/
theorem tanh_affinity_uniform :
    tanh ((uniform hN ha hb).affinity / (2 * N)) = (a - b) / (a + b) := by
  have h := sub_cyclicGeomMean (N := N) (fun _ => ha) fun _ => hb
  rw [cyclicGeomMean_const ha, cyclicGeomMean_const hb] at h
  have h1 : (uniform hN ha hb).affinity = ∑ _ : ZMod N, log (a / b) := by
    simp only [affinity, uniform]
  rw [h1, h, mul_div_cancel_left₀ _ (add_pos ha hb).ne']

omit [NeZero N] in
/-- The exponent of the wave with the wave number `2θ`. -/
theorem waveExponent_two_mul (a b θ : ℝ) : waveExponent a b (2 * θ)
    = ⟨-((a + b) * (2 * sin θ ^ 2)), (a - b) * (2 * (sin θ * cos θ))⟩ := by
  rw [waveExponent, cos_two_mul_eq_one_sub, sin_two_mul, sub_sub_cancel, mul_assoc]

/-- **The plane wave with the wave number `2πk/N < π` turns `k` times**, in the direction opposite
to that in which the numbers of the states grow. -/
theorem windingNumber_uniform {k : ℕ} (hk : 2 * k < N) :
    windingNumber (fun i : ZMod N => ZMod.stdAddChar (-(i * (k : ZMod N)))) = -k := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hπ := pi_pos
  have hk' : 2 * (k : ℝ) < N := by exact_mod_cast hk
  have h1 : ∀ i : ZMod N, ZMod.stdAddChar (-((i + 1) * (k : ZMod N)))
      / ZMod.stdAddChar (-(i * (k : ZMod N)))
        = Complex.cos ((-(2 * π * k / N) : ℝ) : ℂ)
          + Complex.sin ((-(2 * π * k / N) : ℝ) : ℂ) * Complex.I := fun i => by
    rw [← AddChar.map_sub_eq_div, show -((i + 1) * (k : ZMod N)) - -(i * k) = -(k : ZMod N) by ring,
      AddChar.map_neg_eq_conj, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ← Complex.exp_mul_I,
      ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast,
      Complex.conj_ofNat]
    push_cast
    ring
  have h2 : -(2 * π * k / N) ∈ Set.Ioc (-π) π := by
    have h3 : 2 * π * k / N < π := by
      rw [div_lt_iff₀ hN0]
      nlinarith
    exact ⟨neg_lt_neg h3, (neg_nonpos.2 (by positivity)).trans hπ.le⟩
  rw [windingNumber, sum_congr rfl fun i _ => by rw [h1 i, Complex.arg_cos_add_sin_mul_I h2],
    sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

/-- **Equality in the sector**: `λ_I tan θ = λ_R tanh (A / 2N)` for the wave number `2θ`. -/
theorem uniform_sector_eq {θ : ℝ} (hθ : cos θ ≠ 0) :
    tan θ * (waveExponent a b (2 * θ)).im
      = -(waveExponent a b (2 * θ)).re * tanh ((uniform hN ha hb).affinity / (2 * N)) := by
  have := (add_pos ha hb).ne'
  rw [tanh_affinity_uniform, waveExponent_two_mul, tan_eq_sin_div_cos]
  field_simp

/-- **Equality in the inequality for two points**, for the wave number `2θ`. -/
theorem uniform_two_point_eq (hab : a ≠ b) {θ : ℝ} (hθ : cos θ ≠ 0) :
    2 * N * tan θ * (sin θ ^ 2 / tanh ((uniform hN ha hb).affinity / (2 * N)) ^ 2 + cos θ ^ 2)
        * ((uniform hN ha hb).current * (waveExponent a b (2 * θ)).im)
      = Complex.normSq (waveExponent a b (2 * θ)) := by
  have := (add_pos ha hb).ne'
  have := sub_ne_zero.2 hab
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [tanh_affinity_uniform, current_uniform, waveExponent_two_mul, tan_eq_sin_div_cos,
    Complex.normSq_mk]
  field_simp

/-- **Equality in the sharp price of a clock**, for the wave number `2θ`, without any condition on
`λ_R / λ_I`. -/
theorem uniform_sharp_eq (hab : a ≠ b) (θ : ℝ) :
    2 * N * sin θ ^ 2 * ((uniform hN ha hb).current / tanh ((uniform hN ha hb).affinity / (2 * N)))
      = -(waveExponent a b (2 * θ)).re := by
  have := (add_pos ha hb).ne'
  have := sub_ne_zero.2 hab
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [tanh_affinity_uniform, current_uniform, waveExponent_two_mul]
  field_simp

/-- **Uniform rates relax most slowly.** For a mode with `λ_R tan θ ≤ λ_I tanh (|A| / 2N)`, in
particular for every mode with `λ_R ≤ λ_I`, the uniform ring with the same number of states, the
same affinity and the same current has a mode that turns equally often and does not decay faster. -/
theorem exists_uniform_slower (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ}
    (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) {θ : ℝ}
    (hθ : θ = π * |windingNumber v| / N)
    (hρ : -lam.re * tan θ ≤ |lam.im| * tanh (|S.affinity| / (2 * N))) :
    ∃ (a b : ℝ) (ha : 0 < a) (hb : 0 < b), (uniform S.three_le ha hb).affinity = S.affinity
      ∧ (uniform S.three_le ha hb).current = S.current
      ∧ ∃ (mu : ℂ) (x : ZMod N → ℂ), IsRelaxationMode (uniform S.three_le ha hb).rates mu x
        ∧ |windingNumber x| = |windingNumber v| ∧ mu.im ≠ 0 ∧ lam.re ≤ mu.re := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hA := S.affinity_ne_zero h him
  have hJ := S.current_ne_zero h him
  have hsign := S.current_pos_iff
  set q := exp (S.affinity / N) with hq
  have hq0 : 0 < q := exp_pos _
  have hb : 0 < N * S.current / (q - 1) := by
    rcases lt_or_gt_of_ne hA with h1 | h1
    · refine div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hN0 (lt_of_le_of_ne (not_lt.1 fun h0 =>
        h1.not_gt (hsign.1 h0)) hJ)) (sub_neg.2 (exp_lt_one_iff.2 (div_neg_of_neg_of_pos h1 hN0)))
    · exact div_pos (mul_pos hN0 (hsign.2 h1)) (sub_pos.2 (one_lt_exp_iff.2 (div_pos h1 hN0)))
  have hq1 : q - 1 ≠ 0 := fun h0 => by simp [h0] at hb
  set b := N * S.current / (q - 1) with hbdef
  have ha : 0 < b * q := mul_pos hb hq0
  have hab : b * q - b = N * S.current := by
    rw [hbdef]
    field_simp
  have hne : b * q ≠ b := fun h0 => mul_ne_zero hN0.ne' hJ (by rw [← hab, h0, sub_self])
  have hA' : (uniform S.three_le ha hb).affinity = S.affinity := by
    rw [affinity_uniform, mul_div_cancel_left₀ _ hb.ne', hq, log_exp]
    field_simp
  have hJ' : (uniform S.three_le ha hb).current = S.current := by
    rw [current_uniform, hab]
    field_simp
  refine ⟨b * q, b, ha, hb, hA', hJ', ?_⟩
  -- the winding number of the mode is an integer below `N/2`
  obtain ⟨W, hW⟩ : ∃ W : ℕ, |windingNumber v| = W := by
    rcases lt_or_gt_of_ne him with h1 | h1
    · obtain ⟨⟨W, -, hW⟩, -⟩ :=
        S.exists_slopeCycle h.conj (by rw [Complex.conj_im]; exact neg_pos.2 h1)
      exact ⟨W, by rwa [S.windingNumber_conj h h1, abs_neg] at hW⟩
    · obtain ⟨⟨W, -, hW⟩, -⟩ := S.exists_slopeCycle h h1
      exact ⟨W, hW⟩
  obtain ⟨h1, h2⟩ := S.halfAngle_mem h him hθ
  rw [hW] at hθ ⊢
  have hWN : 2 * W < N := by
    rw [hθ, div_lt_iff₀ hN0] at h2
    have h3 : 2 * (W : ℝ) < N := by
      refine lt_of_mul_lt_mul_left ?_ pi_pos.le
      linarith
    exact_mod_cast h3
  have hval : ((W : ZMod N)).val = W := ZMod.val_natCast_of_lt (by omega)
  have h3 := isRelaxationMode_uniform S.three_le ha hb (W : ZMod N)
  have e1 : 2 * π * ((W : ZMod N).val : ℝ) / N = 2 * θ := by
    rw [hval, hθ]
    ring
  rw [e1] at h3
  refine ⟨_, _, h3, by rw [windingNumber_uniform hWN, abs_neg, Nat.abs_cast], ?_, ?_⟩
  · rw [waveExponent_two_mul]
    have hs := sin_pos_of_pos_of_lt_pi h1 (by linarith [pi_pos])
    have hc := cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
    exact mul_ne_zero (sub_ne_zero.2 hne) (by positivity)
  · have h4 := uniform_sharp_eq S.three_le ha hb hne θ
    have h5 := S.sharp_current_form h him (by rw [hW]; exact hθ) hρ
    rw [hA', hJ'] at h4
    linarith

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
