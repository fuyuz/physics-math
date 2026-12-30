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
      ∧ Tendsto (fun k => P.du (k ^ 2) P.range) (𝓝[>] 0) (𝓝 (P.du 0 P.range)) := by
  have h := P.continuousOn_u_du.comp_continuous (f := fun k : ℝ => (k ^ 2, P.range))
    (by fun_prop) fun _ => ⟨mem_univ _, P.range_mem_Icc⟩
  have h1 : Continuous fun k => P.u (k ^ 2) P.range := h.fst
  have h2 : Continuous fun k => P.du (k ^ 2) P.range := h.snd
  exact ⟨(h1.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds,
    (h2.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds⟩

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

/-- The angle of the continuous phase at the edge tends to `nπ`. -/
private theorem tendsto_angle (hc : ¬P.IsZeroEnergyResonance) :
    Tendsto (fun k => P.angle k P.range) (𝓝[>] 0)
      (𝓝 ({r | 0 < r ∧ P.u 0 r = 0}.ncard * π)) := by
  obtain ⟨ρ, hρ, hv, hnear⟩ := P.slopeAngle_zero_near hc
  set n := {r | 0 < r ∧ P.u 0 r = 0}.ncard
  obtain ⟨hu, hdu⟩ := P.tendsto_u_du
  have hc0 : P.du 0 P.range ≠ 0 := hc
  have hsgn : 0 < (-1) ^ n * P.du 0 P.range := by
    have e : cos (P.slopeAngle 0 P.range)
        = (-1) ^ n * cos (P.slopeAngle 0 P.range - n * π) := by
      conv_lhs => rw [← sub_add_cancel (P.slopeAngle 0 P.range) (n * π), cos_add_nat_mul_pi]
    have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have h2 := cos_pos_of_mem_Ioo (abs_lt.1 hnear)
    have e2 : (-1) ^ n * P.du 0 P.range = ρ * cos (P.slopeAngle 0 P.range - n * π) := by
      rw [hv, e]
      linear_combination ρ * cos (P.slopeAngle 0 P.range - n * π) * h1
    rw [e2]
    exact mul_pos hρ h2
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
  have key : ∀ᶠ k in 𝓝[>] (0 : ℝ), |P.angle k P.range - n * π| < π / 2
      ∧ |sin (P.angle k P.range - n * π)| ≤ |k * P.u (k ^ 2) P.range / P.du (k ^ 2) P.range| := by
    filter_upwards [h1, h2, self_mem_nhdsWithin] with k hs hz (hk : 0 < k)
    obtain ⟨σ, hσ, pu, pv⟩ := P.exists_polar_angle hk P.range_mem_Icc
    set θ := P.angle k P.range with hθ
    have hθ0 : 0 ≤ θ := by
      have : 0 < θ := by
        refine (ncard_sin_eq_zero (P.hasDerivAt_angle hk) (fun r _ h => ?_) (P.angle_zero k)
          P.range_pos).1
        have h3 := sin_sq_add_cos_sq (P.angle k r)
        rw [h, zero_pow two_ne_zero, zero_add] at h3
        rw [h, h3]
        simpa using hk
      exact this.le
    have hdu0 : P.du (k ^ 2) P.range ≠ 0 := fun h => by
      rw [h, mul_zero] at hs
      exact lt_irrefl _ hs
    have hcos : 0 < (-1) ^ n * cos θ := by
      have e : (-1) ^ n * P.du (k ^ 2) P.range = σ * k * ((-1) ^ n * cos θ) := by
        rw [div_eq_iff hk.ne'] at pv
        rw [pv]
        ring
      rw [e] at hs
      exact pos_of_mul_pos_right hs (mul_pos hσ hk).le
    refine ⟨?_, ?_⟩
    · set M := ⌊θ / π⌋₊ with hM
      have m1 : (M : ℝ) * π ≤ θ :=
        (le_div_iff₀ pi_pos).1 (Nat.floor_le (div_nonneg hθ0 pi_pos.le))
      have m2 : θ < (M + 1) * π := (div_lt_iff₀ pi_pos).1 (Nat.lt_floor_add_one _)
      have hM' : M = ⌊P.slopeAngle (k ^ 2) P.range / π⌋₊ := P.floor_angle_eq hk
      have hφ0 := (P.ncard_zeros_eq (k ^ 2)).1
      have s1 : (⌊P.slopeAngle (k ^ 2) P.range / π⌋₊ : ℝ) * π ≤ P.slopeAngle (k ^ 2) P.range :=
        (le_div_iff₀ pi_pos).1 (Nat.floor_le (div_nonneg hφ0.le pi_pos.le))
      have s2 : P.slopeAngle (k ^ 2) P.range
          < (⌊P.slopeAngle (k ^ 2) P.range / π⌋₊ + 1) * π :=
        (div_lt_iff₀ pi_pos).1 (Nat.lt_floor_add_one _)
      rw [← hM'] at s1 s2
      rw [abs_lt] at hz
      have u1 : M < n + 1 := by
        have : (M : ℝ) * π < (n + 1) * π := by linarith [hz.2]
        exact_mod_cast lt_of_mul_lt_mul_right this pi_pos.le
      have u2 : n < M + 2 := by
        have : (n : ℝ) * π < (M + 2) * π := by linarith [hz.1]
        exact_mod_cast lt_of_mul_lt_mul_right this pi_pos.le
      set τ := θ - M * π with hτ
      have τ0 : 0 ≤ τ := sub_nonneg.2 m1
      have τ1 : τ < π := by linarith
      have eθ : θ = τ + M * π := by rw [hτ]; ring
      have hcθ : cos θ = (-1) ^ M * cos τ := by rw [eθ, cos_add_nat_mul_pi]
      have hsq : ∀ j : ℕ, ((-1 : ℝ) ^ j) ^ 2 = 1 := fun j => by
        rw [← pow_mul, mul_comm, pow_mul]
        simp
      rcases (by lia : n = M ∨ n = M + 1) with h | h
      · rw [h, ← hτ]
        have hc' : 0 < cos τ := by
          have e : (-1) ^ n * cos θ = cos τ := by
            rw [hcθ, h]
            linear_combination cos τ * hsq M
          rwa [e] at hcos
        rw [abs_of_nonneg τ0]
        by_contra h3
        exact not_le.2 hc' (cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h3)
          (by linarith [pi_pos]))
      · have e1 : θ - n * π = τ - π := by
          rw [h, eθ]
          push_cast
          ring
        have hc' : cos τ < 0 := by
          have e : (-1) ^ n * cos θ = -cos τ := by
            rw [hcθ, h, pow_succ]
            linear_combination -cos τ * hsq M
          rw [e] at hcos
          exact neg_pos.1 hcos
        have h3 : π / 2 < τ := by
          by_contra h3
          exact not_le.2 hc' (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], not_lt.1 h3⟩)
        rw [e1, abs_of_neg (sub_neg.2 τ1)]
        linarith
    · have hsin : sin (θ - n * π) = (-1) ^ n * sin θ := sin_sub_nat_mul_pi θ n
      have htan : sin θ * P.du (k ^ 2) P.range = cos θ * (k * P.u (k ^ 2) P.range) := by
        rw [div_eq_iff hk.ne'] at pv
        rw [pu, pv]
        ring
      rw [hsin, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
        le_div_iff₀ (abs_pos.2 hdu0), ← abs_mul, htan, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
  have hsin : Tendsto (fun k => sin (P.angle k P.range - n * π)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun k => |k * P.u (k ^ 2) P.range / P.du (k ^ 2) P.range|) (𝓝[>] 0)
        (𝓝 0) := by
      have := (((tendsto_id.mono_left nhdsWithin_le_nhds).mul hu).div hdu hc0).abs
      simpa using this
    exact squeeze_zero_norm' (key.mono fun k hk => hk.2) h0
  have harc := (continuous_arcsin.tendsto 0).comp hsin
  rw [arcsin_zero] at harc
  have hlim : Tendsto (fun k => P.angle k P.range - n * π) (𝓝[>] 0) (𝓝 0) := by
    refine harc.congr' (key.mono fun k hk => ?_)
    have := abs_lt.1 hk.1
    exact arcsin_sin this.1.le this.2.le
  simpa using hlim.add_const (n * π)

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
    obtain ⟨σ, hσ, pu, pv⟩ := P.exists_polar_angle hk P.range_mem_Icc
    set θ := P.angle k P.range with hθ
    have hθ0 : 0 < θ := by
      refine (ncard_sin_eq_zero (P.hasDerivAt_angle hk) (fun r _ h => ?_) (P.angle_zero k)
        P.range_pos).1
      have h3 := sin_sq_add_cos_sq (P.angle k r)
      rw [h, zero_pow two_ne_zero, zero_add] at h3
      rw [h, h3]
      simpa using hk
    have m1 : (N : ℝ) * π ≤ θ := by
      rw [← hf]
      exact (le_div_iff₀ pi_pos).1 (Nat.floor_le (div_nonneg hθ0.le pi_pos.le))
    have m2 : θ < (N + 1) * π := by
      rw [← hf]
      exact (div_lt_iff₀ pi_pos).1 (Nat.lt_floor_add_one _)
    refine ⟨⟨sub_nonneg.2 m1, by linarith⟩, ?_⟩
    have hcos : cos (θ - N * π) = (-1) ^ N * cos θ := cos_sub_nat_mul_pi θ N
    have hcot : cos θ * P.u (k ^ 2) P.range = sin θ * (P.du (k ^ 2) P.range / k) := by
      rw [pu, pv]
      ring
    rw [hcos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_div (P.du (k ^ 2) P.range / k), le_div_iff₀ (abs_pos.2 hne), ← abs_mul, hcot, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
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
