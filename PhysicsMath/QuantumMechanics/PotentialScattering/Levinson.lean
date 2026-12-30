module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import PhysicsMath.QuantumMechanics.PotentialScattering.EffectiveRange
public import PhysicsMath.QuantumMechanics.PotentialScattering.Oscillation

/-!
# Levinson's theorem for the s-wave

Let `n` be the number of bound s-states. The continuous phase shift satisfies

`δ(k) → nπ` for `k → 0`

if there is no resonance at zero energy, and `δ(k) → (n + 1/2)π` if there is one. Since
`δ(k) → 0` for `k → ∞` (`ContinuousPhase.lean`), the change of the phase over all energies
counts the bound states.

## Physical assumptions
Those of `RegularSolution.lean`.

## Main results
- `levinson`, `levinson_resonance`

## Not covered
Levinson's theorem in higher angular momenta.

## References
- N. Levinson, *On the uniqueness of the potential in a Schrödinger equation for a given
  asymptotic phase*, Danske Vid. Selsk. Mat.-Fys. Medd. **25**, no. 9 (1949)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §132
-/

@[expose] public section

open Set Real Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

namespace ShortRangePotential

variable (P : ShortRangePotential)

/-! ### Levinson's theorem -/

private theorem tendsto_u_du :
    Tendsto (fun k => P.u (k ^ 2) P.range) (𝓝[>] 0) (𝓝 (P.u 0 P.range))
      ∧ Tendsto (fun k => P.du (k ^ 2) P.range) (𝓝[>] 0) (𝓝 (P.du 0 P.range)) :=
  ⟨((P.continuous_u_range (continuous_pow 2)).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds,
    ((P.continuous_du_range (continuous_pow 2)).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds⟩

/-- `tan θ = k u/u'` at the edge, in the form without quotients. -/
private theorem sin_angle_mul {k : ℝ} (hk : 0 < k) :
    sin (P.angle k P.range) * (P.du (k ^ 2) P.range / k)
      = cos (P.angle k P.range) * P.u (k ^ 2) P.range := by
  obtain ⟨σ, -, pu, pv⟩ := P.exists_polar_angle hk P.range_mem_Icc
  rw [pu, pv]
  ring

/-- The angle of zero energy lies within a quarter turn of `nπ`, if there is no resonance. -/
private theorem slopeAngle_zero_near (hc : ¬P.IsZeroEnergyResonance) :
    ∃ ρ > 0, P.du 0 P.range = ρ * cos (P.slopeAngle 0 P.range)
      ∧ |P.slopeAngle 0 P.range - {r | 0 < r ∧ P.u 0 r = 0}.ncard * π| < π / 2 := by
  obtain ⟨N, t, ρ, hρ, ht, hφ, hu, hv, hN⟩ := P.zero_energy_data
  have en := P.ncard_zeros_eq_add hρ ht hu hv hN
  have ht2 : t ≠ π / 2 := fun h => by
    rw [h, cos_pi_div_two, mul_zero, mul_zero] at hv
    exact hc hv
  refine ⟨ρ, hρ, by rw [hv, hφ, add_comm, cos_add_nat_mul_pi], ?_⟩
  rw [en, hφ, abs_lt]
  have hπ := pi_pos
  split_ifs with h
  · push_cast
    exact ⟨by linarith, by linarith [ht.2]⟩
  · rw [add_zero]
    have := lt_of_le_of_ne (not_lt.1 h) ht2
    exact ⟨by linarith [ht.1], by linarith⟩

/-- Without a resonance, the sign of `u'(a)` at zero energy is that of `(-1)ⁿ`. -/
private theorem neg_one_pow_mul_du_pos (hc : ¬P.IsZeroEnergyResonance) :
    0 < (-1) ^ {r | 0 < r ∧ P.u 0 r = 0}.ncard * P.du 0 P.range := by
  obtain ⟨ρ, hρ, hv, hnear⟩ := P.slopeAngle_zero_near hc
  set n := {r | 0 < r ∧ P.u 0 r = 0}.ncard
  have h2 := cos_pos_of_mem_Ioo (abs_lt.1 hnear)
  have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [cos_sub_nat_mul_pi] at h2
  rw [hv, mul_left_comm]
  exact mul_pos hρ h2

/-- If `u'(k², a)` has the sign `(-1)ⁿ` and Prüfer's angle of `(u', u)` is within half a turn of
`nπ`, then the angle of the continuous phase is within a quarter turn of `nπ`. -/
private theorem abs_angle_sub_lt {k : ℝ} (hk : 0 < k) {n : ℕ}
    (hs : 0 < (-1) ^ n * P.du (k ^ 2) P.range)
    (hz : |P.slopeAngle (k ^ 2) P.range - n * π| < π) :
    |P.angle k P.range - n * π| < π / 2 := by
  obtain ⟨σ, hσ, -, pv⟩ := P.exists_polar_angle hk P.range_mem_Icc
  have hθ0 := (P.angle_range_pos hk).le
  have hφ0 := (P.ncard_zeros_eq (k ^ 2)).1.le
  set θ := P.angle k P.range
  set φ := P.slopeAngle (k ^ 2) P.range with hφ
  have hcos : 0 < cos (θ - n * π) := by
    have e : (-1) ^ n * P.du (k ^ 2) P.range = σ * k * ((-1) ^ n * cos θ) := by
      rw [div_eq_iff hk.ne'] at pv
      rw [pv]
      ring
    rw [e] at hs
    rw [cos_sub_nat_mul_pi]
    exact pos_of_mul_pos_right hs (mul_pos hσ hk).le
  -- both angles lie in the same half turn
  have m1 := natFloor_div_pi_mul_le hθ0
  have m2 := lt_natFloor_div_pi_add_one_mul θ
  have s1 := natFloor_div_pi_mul_le hφ0
  have s2 := lt_natFloor_div_pi_add_one_mul φ
  rw [hφ, ← P.floor_angle_eq hk] at s1 s2
  set M := ⌊θ / π⌋₊
  rw [abs_lt] at hz
  have u1 : M < n + 1 := by
    have : (M : ℝ) * π < (n + 1) * π := by linarith [hz.2]
    exact_mod_cast lt_of_mul_lt_mul_right this pi_pos.le
  have u2 : n < M + 2 := by
    have : (n : ℝ) * π < (M + 2) * π := by linarith [hz.1]
    exact_mod_cast lt_of_mul_lt_mul_right this pi_pos.le
  have hle : |θ - n * π| ≤ π := by
    rw [abs_le]
    rcases (by lia : n = M ∨ n = M + 1) with h | h
    · rw [h]
      constructor <;> linarith [pi_pos]
    · rw [h]
      push_cast
      constructor <;> linarith [pi_pos]
  by_contra h
  rw [← cos_abs] at hcos
  exact not_le.2 hcos (cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h)
    (hle.trans (by linarith [pi_pos])))

/-- The angle of the continuous phase at the edge tends to `nπ`. -/
private theorem tendsto_angle (hc : ¬P.IsZeroEnergyResonance) :
    Tendsto (fun k => P.angle k P.range) (𝓝[>] 0)
      (𝓝 ({r | 0 < r ∧ P.u 0 r = 0}.ncard * π)) := by
  obtain ⟨ρ, hρ, hv, hnear⟩ := P.slopeAngle_zero_near hc
  have hsgn := P.neg_one_pow_mul_du_pos hc
  set n := {r | 0 < r ∧ P.u 0 r = 0}.ncard
  obtain ⟨hu, hdu⟩ := P.tendsto_u_du
  have hc0 : P.du 0 P.range ≠ 0 := hc
  -- for small `k` the slope keeps its sign and the number of zeros is `n - 1` or `n`
  have h1 : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < (-1) ^ n * P.du (k ^ 2) P.range :=
    (hdu.const_mul _).eventually_const_lt hsgn
  have h2 : ∀ᶠ k in 𝓝[>] (0 : ℝ), |P.slopeAngle (k ^ 2) P.range - n * π| < π := by
    have hcont : Tendsto (fun k => |P.slopeAngle (k ^ 2) P.range - n * π|) (𝓝 0)
        (𝓝 |P.slopeAngle 0 P.range - n * π|) :=
      ((P.continuous_slopeAngle.comp (continuous_pow 2)).sub continuous_const).abs.tendsto' 0 _
        (by simp)
    exact (hcont.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (hnear.trans (half_lt_self pi_pos))
  have key : ∀ᶠ k in 𝓝[>] (0 : ℝ), |P.angle k P.range - n * π| ≤ π / 2
      ∧ |sin (P.angle k P.range - n * π)| ≤ |k * P.u (k ^ 2) P.range / P.du (k ^ 2) P.range| := by
    filter_upwards [h1, h2, self_mem_nhdsWithin] with k hs hz (hk : 0 < k)
    refine ⟨(P.abs_angle_sub_lt hk hs hz).le, ?_⟩
    have hdu0 : P.du (k ^ 2) P.range ≠ 0 := fun h => by
      rw [h, mul_zero] at hs
      exact lt_irrefl _ hs
    have htan : sin (P.angle k P.range) * P.du (k ^ 2) P.range
        = cos (P.angle k P.range) * (k * P.u (k ^ 2) P.range) := by
      have h := P.sin_angle_mul hk
      field_simp at h
      linear_combination h
    rw [sin_sub_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
      le_div_iff₀ (abs_pos.2 hdu0), ← abs_mul, htan, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  have hsin : Tendsto (fun k => sin (P.angle k P.range - n * π)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun k => |k * P.u (k ^ 2) P.range / P.du (k ^ 2) P.range|) (𝓝[>] 0)
        (𝓝 0) := by
      have := (((tendsto_id.mono_left nhdsWithin_le_nhds).mul hu).div hdu hc0).abs
      simpa using this
    exact squeeze_zero_norm' (key.mono fun k hk => hk.2) h0
  simpa using (tendsto_zero_of_tendsto_sin (key.mono fun k hk => hk.1) hsin).add_const (n * π)

/-- **Levinson's theorem**: without a resonance at zero energy the phase shift at low energies is
`nπ`, where `n` is the number of zeros of the zero-energy solution, that is the number of bound
s-states. -/
theorem levinson (hc : ¬P.IsZeroEnergyResonance) :
    Tendsto P.phase (𝓝[>] 0) (𝓝 ({κ | P.IsBoundState κ}.ncard * π)) := by
  rw [P.ncard_isBoundState.2]
  have h := (P.tendsto_angle hc).sub
    ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul_const P.range)
  rw [zero_mul, sub_zero] at h
  exact h

/-- **Levinson's theorem at a zero-energy resonance**: the phase shift at low energies is
`(n + 1/2)π`. -/
theorem levinson_resonance (hc : P.IsZeroEnergyResonance) :
    Tendsto P.phase (𝓝[>] 0) (𝓝 (({κ | P.IsBoundState κ}.ncard + 1 / 2) * π)) := by
  rw [P.ncard_isBoundState.2]
  obtain ⟨N, t, ρ, hρ, ht, hφ, hu, hv, hN⟩ := P.zero_energy_data
  have hu0 : P.u 0 P.range ≠ 0 := (P.u_du_ne_zero 0 P.range).resolve_right (not_not.2 hc)
  have htπ : t = π / 2 := by
    have h0 : cos t = 0 := by
      have h := hv
      rw [show P.du 0 P.range = 0 from hc, eq_comm, mul_eq_zero, mul_eq_zero] at h
      exact (h.resolve_left hρ.ne').resolve_left (pow_ne_zero _ (by norm_num))
    have h1 := arccos_cos ht.1 ht.2.le
    rw [h0, arccos_zero] at h1
    exact h1.symm
  have en : {r | 0 < r ∧ P.u 0 r = 0}.ncard = N := by
    rw [P.ncard_zeros_eq_add hρ ht hu hv hN, htπ]
    simp
  rw [en]
  obtain ⟨hlu, -⟩ := P.tendsto_u_du
  have hdu := P.tendsto_du_div_of_resonance hc
  have hfl : ∀ᶠ k in 𝓝[>] (0 : ℝ), ⌊P.angle k P.range / π⌋₊ = N := by
    have hcont : Tendsto (fun k => P.slopeAngle (k ^ 2) P.range / π) (𝓝 0) (𝓝 (N + 1 / 2)) := by
      refine ((P.continuous_slopeAngle.comp (continuous_pow 2)).div_const π).tendsto' 0 _ ?_
      simp only [Function.comp_apply, zero_pow two_ne_zero, hφ, htπ]
      field_simp
    have h1 : ∀ᶠ k in 𝓝 (0 : ℝ), P.slopeAngle (k ^ 2) P.range / π ∈ Ioo (N : ℝ) (N + 1) :=
      hcont.eventually_mem (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with k h (hk : 0 < k)
    rw [P.floor_angle_eq hk]
    exact Nat.floor_eq_on_Ico N _ (Ioo_subset_Ico_self h)
  have key : ∀ᶠ k in 𝓝[>] (0 : ℝ), P.angle k P.range - N * π ∈ Icc 0 π
      ∧ |cos (P.angle k P.range - N * π)|
        ≤ |P.du (k ^ 2) P.range / k / P.u (k ^ 2) P.range| := by
    filter_upwards [hfl, hlu.eventually_ne hu0, self_mem_nhdsWithin] with k hf hne (hk : 0 < k)
    have hθ0 := (P.angle_range_pos hk).le
    have m1 : (N : ℝ) * π ≤ P.angle k P.range := hf ▸ natFloor_div_pi_mul_le hθ0
    have m2 : P.angle k P.range < (N + 1) * π :=
      hf ▸ lt_natFloor_div_pi_add_one_mul (P.angle k P.range)
    refine ⟨⟨sub_nonneg.2 m1, by linarith⟩, ?_⟩
    rw [cos_sub_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_div (P.du (k ^ 2) P.range / k), le_div_iff₀ (abs_pos.2 hne), ← abs_mul,
      ← P.sin_angle_mul hk, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  have hcos : Tendsto (fun k => cos (P.angle k P.range - N * π)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun k => |P.du (k ^ 2) P.range / k / P.u (k ^ 2) P.range|) (𝓝[>] 0)
        (𝓝 0) := by
      have := (hdu.div hlu hu0).abs
      simpa using this
    exact squeeze_zero_norm' (key.mono fun k hk => hk.2) h0
  have harc := (continuous_arccos.tendsto 0).comp hcos
  rw [arccos_zero] at harc
  have hlim : Tendsto (fun k => P.angle k P.range - N * π) (𝓝[>] 0) (𝓝 (π / 2)) :=
    harc.congr' (key.mono fun k hk => arccos_cos hk.1.1 hk.1.2)
  have h := (hlim.add_const (N * π)).sub
    ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul_const P.range)
  have e : (N + 1 / 2) * π = π / 2 + N * π - 0 * P.range := by ring
  rw [e]
  refine h.congr fun k => ?_
  simp only [phase, id_eq, sub_add_cancel]

end ShortRangePotential

end PhysicsMath.QuantumMechanics.PotentialScattering
