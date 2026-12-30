module

public import PhysicsMath.FluidDynamics.Sound.OneDimension
public import PhysicsMath.Mathematics.OscillatorInterval

/-!
# The string and the pipe: standing waves

A stretched string obeys `μ ∂_t² y = τ ∂_x² y`, the wave equation with `c² = τ/μ`; the pressure in
a pipe obeys the same equation with the speed of sound. On `[0, L]` with both ends held (a string
with fixed ends, or a pipe with two open ends, for the pressure) or both free (two closed ends)
standing waves exist exactly for the frequencies `ω = πnc/L`. With one end free and one held (a
pipe closed at one end) they exist exactly for `ω = π(2n - 1)c/(2L)`: only the odd overtones, and
the lowest tone is an octave lower.

## Physical assumptions
- **Ideal string** (`IsString`): small transverse motion under a constant tension `τ` with the
  mass `μ` per length. Constant tension and small slopes are an **approximation**.
- **Pipes**: the wave equation for the pressure (`Acoustics.lean`), with fields that depend on the
  coordinate along the pipe only, an approximation for thin pipes. At a closed end the velocity
  vanishes, so `∂_x p = 0`; at an open end the pressure is that outside, `p = 0`, which neglects
  the radiation from the end (an approximation).

## Main definitions
- `IsString μ τ L y`, `IsStandingWave c ω L X`: `X(x) cos ωt` solves the wave equation inside
  `(0, L)`

## Main results
- `isString_of_isWave1D`, `IsString.wave_eq`
- `exists_standingWave_held_iff`, `exists_standingWave_free_iff`: `ω = πnc/L`
- `exists_standingWave_closed_open_iff`: `ω = π(2n - 1)c/(2L)`

## Not covered
The stiffness of a string, the correction of the length of an open pipe, damping.

## References
- H. von Helmholtz, *Theorie der Luftschwingungen in Röhren mit offenen Enden*, J. reine angew.
  Math. **57**, 1 (1860), doi 10.1515/crll.1860.57.1
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics

namespace PhysicsMath.FluidDynamics.Sound

/-- **An ideal string** of the length `L` with the mass `μ` per length under the tension `τ`: its
transverse displacement `y t x` obeys `μ ∂_t² y = τ ∂_x² y` for `0 < x < L`. -/
structure IsString (μ τ L : ℝ) (y : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 ↿y
  /-- Newton's law for a small piece of the string. -/
  eq : ∀ t, ∀ x ∈ Ioo 0 L,
    μ * deriv (deriv fun s => y s x) t = τ * deriv (deriv (y t)) x

/-- A solution of the wave equation with `c² = τ/μ` is a motion of a string. -/
theorem isString_of_isWave1D {μ τ L c : ℝ} {y : ℝ → ℝ → ℝ} (h : IsWave1D c y)
    (hc : μ * c ^ 2 = τ) : IsString μ τ L y :=
  ⟨h.contDiff, fun t x _ => by rw [h.eq, ← mul_assoc, hc]⟩

/-- **The equation of the string is the wave equation** with the speed `c = √(τ/μ)`. -/
theorem IsString.wave_eq {μ τ L t x : ℝ} {y : ℝ → ℝ → ℝ} (h : IsString μ τ L y) (hμ : 0 < μ)
    (hτ : 0 ≤ τ) (hx : x ∈ Ioo 0 L) :
    deriv (deriv fun s => y s x) t = √(τ / μ) ^ 2 * deriv (deriv (y t)) x := by
  rw [sq_sqrt (div_nonneg hτ hμ.le), div_mul_eq_mul_div, eq_div_iff hμ.ne', mul_comm]
  exact h.eq t x hx

/-- `X(x) cos ωt` is a **standing wave** of the speed `c` in `(0, L)`. -/
structure IsStandingWave (c ω L : ℝ) (X : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 X
  /-- The wave equation inside the interval. -/
  eq : ∀ t, ∀ x ∈ Ioo 0 L, deriv (deriv fun s => X x * cos (ω * s)) t
    = c ^ 2 * deriv (deriv fun y => X y * cos (ω * t)) x

variable {c ω L : ℝ} {X : ℝ → ℝ}

private theorem deriv_deriv_cos (a ω t : ℝ) :
    deriv (deriv fun s => a * cos (ω * s)) t = -ω ^ 2 * (a * cos (ω * t)) := by
  have h : ∀ s, HasDerivAt (fun s => ω * s) ω s := fun s => by
    simpa using (hasDerivAt_id' s).const_mul ω
  have e : (deriv fun s => a * cos (ω * s)) = fun s => -(a * ω) * sin (ω * s) :=
    funext fun s => (((h s).cos.const_mul a).congr_deriv (by ring)).deriv
  rw [e, ((h t).sin.const_mul _).deriv]
  ring

/-- A standing wave is a profile with `X'' = -(ω/c)² X`. -/
theorem isStandingWave_iff (hc : c ≠ 0) :
    IsStandingWave c ω L X ↔
      ContDiff ℝ 2 X ∧ ∀ x ∈ Ioo 0 L, deriv (deriv X) x = -(ω / c) ^ 2 * X x := by
  have hsp : ContDiff ℝ 2 X → ∀ t x, deriv (deriv fun y => X y * cos (ω * t)) x
      = deriv (deriv X) x * cos (ω * t) := by
    intro hX t x
    have e : (deriv fun y => X y * cos (ω * t)) = fun y => deriv X y * cos (ω * t) :=
      funext fun y => deriv_mul_const (hX.differentiable two_ne_zero y) _
    rw [e, deriv_mul_const ((hX.deriv' (n := 1)).differentiable one_ne_zero x)]
  constructor
  · intro h
    refine ⟨h.contDiff, fun x hx => ?_⟩
    have h0 := h.eq 0 x hx
    rw [deriv_deriv_cos, hsp h.contDiff] at h0
    simp only [mul_zero, cos_zero, mul_one] at h0
    rw [div_pow, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff (pow_ne_zero 2 hc)]
    linear_combination -h0
  · rintro ⟨hX, h⟩
    refine ⟨hX, fun t x hx => ?_⟩
    rw [deriv_deriv_cos, hsp hX, h x hx]
    field_simp

/-- The form of a standing wave with `ω > 0`. -/
theorem IsStandingWave.eqOn (h : IsStandingWave c ω L X) (hc : 0 < c) (hω : 0 < ω) (hL : 0 < L) :
    EqOn X (fun x => X 0 * cos (ω / c * x) + deriv X 0 / (ω / c) * sin (ω / c * x)) (Icc 0 L) ∧
      EqOn (deriv X)
        (fun x => -(X 0 * (ω / c)) * sin (ω / c * x) + deriv X 0 * cos (ω / c * x)) (Icc 0 L) :=
  eqOn_cos_add_sin (div_pos hω hc).ne' hL h.contDiff ((isStandingWave_iff hc.ne').1 h).2

private theorem isStandingWave_cos_add_sin (hc : c ≠ 0) (a b : ℝ) :
    IsStandingWave c ω L fun x => a * cos (ω / c * x) + b * sin (ω / c * x) := by
  refine (isStandingWave_iff hc).2 ⟨by fun_prop, fun x _ => ?_⟩
  have e : (deriv fun x => a * cos (ω / c * x) + b * sin (ω / c * x))
      = fun x => b * (ω / c) * cos (ω / c * x) + -(a * (ω / c)) * sin (ω / c * x) := by
    funext y
    rw [(hasDerivAt_cos_add_sin _ _ _ _).deriv]
    ring
  rw [e, (hasDerivAt_cos_add_sin _ _ _ _).deriv]
  ring

/-- **Both ends held** (a string with fixed ends; a pipe open at both ends, for the pressure): a
standing wave that is not zero exists exactly for `ω = πnc/L`, `n ≥ 1`. -/
theorem exists_standingWave_held_iff (hc : 0 < c) (hω : 0 < ω) (hL : 0 < L) :
    (∃ X, IsStandingWave c ω L X ∧ X 0 = 0 ∧ X L = 0 ∧ ∃ x ∈ Icc 0 L, X x ≠ 0) ↔
      ∃ n : ℕ, 1 ≤ n ∧ ω = π * n * c / L := by
  have hk : 0 < ω / c := div_pos hω hc
  constructor
  · rintro ⟨X, h, h0, h1, x, hx, hne⟩
    obtain ⟨e, -⟩ := h.eqOn hc hω hL
    have hb : deriv X 0 / (ω / c) ≠ 0 := fun hb => hne (by rw [e hx]; simp [h0, hb])
    have hs : sin (ω / c * L) = 0 := by
      have := e (right_mem_Icc.2 hL.le)
      simp only [h0, h1, zero_mul, zero_add] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hb
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := pos_of_mul_pos_left (hn ▸ mul_pos hk hL) pi_pos.le
      exact_mod_cast this
    lift n to ℕ using hn0.le
    refine ⟨n, by omega, ?_⟩
    have hn' : (n : ℝ) * π = ω / c * L := by exact_mod_cast hn
    have hcne := hc.ne'
    field_simp at hn' ⊢
    linear_combination -hn'
  · rintro ⟨n, hn, rfl⟩
    have ek : π * n * c / L / c = n * π / L := by field_simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun x => 0 * cos (π * n * c / L / c * x) + 1 * sin (π * n * c / L / c * x),
      isStandingWave_cos_add_sin hc.ne' 0 1, by simp, ?_, L / (2 * n), ⟨by positivity, ?_⟩, ?_⟩
    · simp only [zero_mul, zero_add, one_mul, ek, div_mul_cancel₀ _ hL.ne', sin_nat_mul_pi]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_le_self hL.le (by linarith)
    · have e : n * π / L * (L / (2 * n)) = π / 2 := by
        have := hn0.ne'
        field_simp
      simp only [zero_mul, zero_add, one_mul, ek, e, sin_pi_div_two]
      exact one_ne_zero

/-- **Both ends free** (a pipe closed at both ends, for the pressure): the same frequencies
`ω = πnc/L`, `n ≥ 1`. -/
theorem exists_standingWave_free_iff (hc : 0 < c) (hω : 0 < ω) (hL : 0 < L) :
    (∃ X, IsStandingWave c ω L X ∧ deriv X 0 = 0 ∧ deriv X L = 0 ∧ ∃ x ∈ Icc 0 L, X x ≠ 0) ↔
      ∃ n : ℕ, 1 ≤ n ∧ ω = π * n * c / L := by
  have hk : 0 < ω / c := div_pos hω hc
  constructor
  · rintro ⟨X, h, h0, h1, x, hx, hne⟩
    obtain ⟨e, e'⟩ := h.eqOn hc hω hL
    have ha : X 0 ≠ 0 := fun ha => hne (by rw [e hx]; simp [h0, ha])
    have hs : sin (ω / c * L) = 0 := by
      have := e' (right_mem_Icc.2 hL.le)
      simp only [h0, h1, zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (neg_ne_zero.2 (mul_ne_zero ha hk.ne'))
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := pos_of_mul_pos_left (hn ▸ mul_pos hk hL) pi_pos.le
      exact_mod_cast this
    lift n to ℕ using hn0.le
    refine ⟨n, by omega, ?_⟩
    have hn' : (n : ℝ) * π = ω / c * L := by exact_mod_cast hn
    have hcne := hc.ne'
    field_simp at hn' ⊢
    linear_combination -hn'
  · rintro ⟨n, hn, rfl⟩
    have ek : π * n * c / L / c = n * π / L := by field_simp
    refine ⟨fun x => 1 * cos (π * n * c / L / c * x) + 0 * sin (π * n * c / L / c * x),
      isStandingWave_cos_add_sin hc.ne' 1 0, ?_, ?_, 0, left_mem_Icc.2 hL.le, by simp⟩
    · rw [(hasDerivAt_cos_add_sin _ _ _ _).deriv]
      simp
    · rw [(hasDerivAt_cos_add_sin _ _ _ _).deriv, ek, div_mul_cancel₀ _ hL.ne', sin_nat_mul_pi]
      ring

/-- **One end closed and one open** (for the pressure `X' 0 = 0`, `X L = 0`): standing waves exist
exactly for `ω = π(2n - 1)c/(2L)`, `n ≥ 1`: only the odd multiples of `πc/(2L)`, which is half the
lowest frequency of the pipe with two equal ends. -/
theorem exists_standingWave_closed_open_iff (hc : 0 < c) (hω : 0 < ω) (hL : 0 < L) :
    (∃ X, IsStandingWave c ω L X ∧ deriv X 0 = 0 ∧ X L = 0 ∧ ∃ x ∈ Icc 0 L, X x ≠ 0) ↔
      ∃ n : ℕ, 1 ≤ n ∧ ω = π * (2 * n - 1) * c / (2 * L) := by
  have hk : 0 < ω / c := div_pos hω hc
  constructor
  · rintro ⟨X, h, h0, h1, x, hx, hne⟩
    obtain ⟨e, -⟩ := h.eqOn hc hω hL
    have ha : X 0 ≠ 0 := fun ha => hne (by rw [e hx]; simp [h0, ha])
    have hs : cos (ω / c * L) = 0 := by
      have := e (right_mem_Icc.2 hL.le)
      simp only [h0, h1, zero_div, zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left ha
    obtain ⟨m, hm⟩ := cos_eq_zero_iff.1 hs
    have hm0 : 0 ≤ m := by
      have h2 : (0 : ℝ) < (2 * m + 1) * π := by
        have := mul_pos hk hL
        linarith [hm]
      have h3 : (0 : ℝ) < 2 * m + 1 := pos_of_mul_pos_left h2 pi_pos.le
      have h4 : 0 < 2 * m + 1 := by exact_mod_cast h3
      omega
    lift m to ℕ using hm0
    refine ⟨m + 1, by omega, ?_⟩
    have hm' : ω / c * L = (2 * (m : ℝ) + 1) * π / 2 := by exact_mod_cast hm
    have hcne := hc.ne'
    push_cast
    field_simp at hm' ⊢
    linear_combination hm'
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ek : π * (2 * ((m + 1 : ℕ) : ℝ) - 1) * c / (2 * L) / c * L = (2 * m + 1) * π / 2 := by
      push_cast
      field_simp
      ring
    have hz : cos ((2 * (m : ℝ) + 1) * π / 2) = 0 :=
      cos_eq_zero_iff.2 ⟨m, by push_cast; ring⟩
    refine ⟨fun x => 1 * cos (π * (2 * ((m + 1 : ℕ) : ℝ) - 1) * c / (2 * L) / c * x)
        + 0 * sin (π * (2 * ((m + 1 : ℕ) : ℝ) - 1) * c / (2 * L) / c * x),
      isStandingWave_cos_add_sin hc.ne' 1 0, ?_, ?_, 0, left_mem_Icc.2 hL.le, by simp⟩
    · rw [(hasDerivAt_cos_add_sin _ _ _ _).deriv]
      simp
    · simp only [ek, hz, mul_zero, zero_mul, add_zero]

end PhysicsMath.FluidDynamics.Sound
