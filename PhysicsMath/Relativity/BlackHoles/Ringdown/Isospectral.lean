module

public import PhysicsMath.Mathematics.LineScattering
public import PhysicsMath.Relativity.BlackHoles.Ringdown.Potentials

/-!
# The two parities of a gravitational perturbation scatter alike

A gravitational perturbation of angular momentum `l ≥ 2` of the Schwarzschild black hole has two
parities. The axial one obeys the equation of Regge and Wheeler, the polar one the equation of
Zerilli, with a different and longer potential. With `n = (l-1)(l+2)/2`, `k = 2n(n+1)/(3 r_s)` and

`W = 3 r_s (r - r_s) / (r² (2nr + 3 r_s)) + k`

the two potentials are `W² ∓ dW/dr* - k²` (Chandrasekhar and Detweiler). So `χ ↦ χ' + W χ` maps
solutions of the first equation to solutions of the second at the same `ω`, and `χ ↦ χ' - W χ` maps
them back; the composition is multiplication by `-(ω² + k²)`. It maps scattering waves to
scattering waves. So **at every real frequency the two parities have the same transmission
coefficient, and reflection coefficients that differ by the phase `(k + iω)/(k - iω)`**. The phase
has its only pole at `ω = -ik`: this is why the characteristic frequencies, the poles of these
coefficients continued to complex `ω`, are the same. That continuation is not formalized here. The
Zerilli potential is positive, so the polar perturbations are stable as well.

## Physical assumptions
Inputs: the equations of Regge–Wheeler and of Zerilli for linear gravitational perturbations; they
are not derived from Einstein's equation. Units with `c = 1`.

## Main definitions
- `zerilliPotential`, `ringZerilliPotential`, `superpotential`

## Main results
- `ringPotential_two_eq`, `ringZerilliPotential_eq`
- `isLineScatteringWave_zerilli`, `isLineScatteringWave_reggeWheeler`, `scattering_parities`
- `ringZerilliPotential_pos`, `eq_zero_of_memLp_zerilli`, `im_neg_of_outgoing_zerilli`

## Not covered
Characteristic frequencies as such: far from the black hole the potential falls off like `1/x²`,
and for `Im ω < 0` the behaviour on the real line does not single out an outgoing wave
(`QuasinormalModes.lean`). Existence of scattering waves.

## References
- T. Regge, J. A. Wheeler, *Stability of a Schwarzschild singularity*, Phys. Rev. 108, 1063 (1957)
- F. J. Zerilli, *Effective potential for even-parity Regge-Wheeler gravitational perturbation
  equations*, Phys. Rev. Lett. 24, 737 (1970)
- S. Chandrasekhar, S. Detweiler, *The quasi-normal modes of the Schwarzschild black hole*,
  Proc. R. Soc. Lond. A 344, 441 (1975)
-/

@[expose] public section

open Filter Set Complex MeasureTheory PhysicsMath.Mathematics
open scoped Topology ComplexConjugate

namespace PhysicsMath.Relativity.BlackHoles

variable {rs r x : ℝ} {l : ℕ} {ω : ℂ} {χ χ' : ℝ → ℂ}

/-- `n = (l-1)(l+2)/2`. -/
noncomputable def zerilliIndex (l : ℕ) : ℝ := ((l : ℝ) - 1) * (l + 2) / 2

/-- The potential of Zerilli for the polar gravitational perturbations. -/
noncomputable def zerilliPotential (rs : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  (1 - rs / r) * (2 * zerilliIndex l ^ 2 * (zerilliIndex l + 1) * r ^ 3
      + 3 * zerilliIndex l ^ 2 * rs * r ^ 2 + 9 / 2 * zerilliIndex l * rs ^ 2 * r
      + 9 / 4 * rs ^ 3) / (r ^ 3 * (zerilliIndex l * r + 3 / 2 * rs) ^ 2)

/-- The potential of Zerilli as a function of the tortoise coordinate. -/
noncomputable def ringZerilliPotential (rs : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  zerilliPotential rs l (tortoiseRadius rs x)

/-- `k = 2n(n+1)/(3 r_s)`; `ω = -ik` is the algebraically special frequency. -/
noncomputable def specialRate (rs : ℝ) (l : ℕ) : ℝ :=
  2 * zerilliIndex l * (zerilliIndex l + 1) / (3 * rs)

/-- The function `W` of Chandrasekhar and Detweiler. -/
noncomputable def superpotential (rs : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  3 * rs * (tortoiseRadius rs x - rs)
      / (tortoiseRadius rs x ^ 2 * (2 * zerilliIndex l * tortoiseRadius rs x + 3 * rs))
    + specialRate rs l

/-- `dW/dr*`. -/
noncomputable def superpotentialDeriv (rs : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  (1 - rs / tortoiseRadius rs x)
    * (3 * rs * (tortoiseRadius rs x ^ 2 * (2 * zerilliIndex l * tortoiseRadius rs x + 3 * rs)
        - (tortoiseRadius rs x - rs)
          * (6 * zerilliIndex l * tortoiseRadius rs x ^ 2 + 6 * rs * tortoiseRadius rs x))
      / (tortoiseRadius rs x ^ 2 * (2 * zerilliIndex l * tortoiseRadius rs x + 3 * rs)) ^ 2)

theorem two_le_zerilliIndex (hl : 2 ≤ l) : 2 ≤ zerilliIndex l := by
  have h : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have := mul_le_mul (show (1 : ℝ) ≤ l - 1 by linarith) (show (4 : ℝ) ≤ l + 2 by linarith)
    (by norm_num) (by linarith)
  rw [zerilliIndex]
  linarith

theorem specialRate_pos (hrs : 0 < rs) (hl : 2 ≤ l) : 0 < specialRate rs l := by
  have h := two_le_zerilliIndex hl
  exact div_pos (mul_pos (mul_pos two_pos (by linarith)) (by linarith))
    (mul_pos three_pos hrs)

private theorem denominator_pos (hrs : 0 < rs) (hl : 2 ≤ l) (hr : 0 < r) :
    0 < 2 * zerilliIndex l * r + 3 * rs := by
  have h := two_le_zerilliIndex hl
  have := mul_pos (show 0 < 2 * zerilliIndex l by linarith) hr
  linarith

theorem hasDerivAt_superpotential (hrs : 0 < rs) (hl : 2 ≤ l) (x : ℝ) :
    HasDerivAt (superpotential rs l) (superpotentialDeriv rs l x) x := by
  have hρ := hasDerivAt_tortoiseRadius hrs x
  have h0 := tortoiseRadius_pos hrs x
  have hd := mul_ne_zero (pow_ne_zero 2 h0.ne') (denominator_pos hrs hl h0).ne'
  have hnum := (hρ.sub_const rs).const_mul (3 * rs)
  have hden := (hρ.fun_pow 2).fun_mul ((hρ.const_mul (2 * zerilliIndex l)).add_const (3 * rs))
  refine ((hnum.fun_div hden hd).add_const (specialRate rs l)).congr_deriv ?_
  rw [superpotentialDeriv]
  push_cast
  ring

/-- The algebraic identity behind isospectrality; `d = 2nr + 3r_s` and `σ = ∓1`. -/
private theorem algebra {n d : ℝ} (hr : r ≠ 0) (hrs : rs ≠ 0) (hd : d ≠ 0)
    (σ : ℝ) :
    (3 * rs * (r - rs) / (r ^ 2 * d) + 2 * n * (n + 1) / (3 * rs)) ^ 2
        + σ * ((1 - rs / r) * (3 * rs * (r ^ 2 * d - (r - rs) * (6 * n * r ^ 2 + 6 * rs * r))
          / (r ^ 2 * d) ^ 2))
        + -(2 * n * (n + 1) / (3 * rs)) ^ 2
      = (1 - rs / r) * (9 * rs ^ 2 * (r - rs) * r + 4 * n * (n + 1) * r ^ 3 * d
          + σ * (3 * rs * (r * d - (r - rs) * (6 * n * r + 6 * rs)) * r))
          / (r ^ 4 * d ^ 2) := by
  have h : (1 - rs / r) = (r - rs) / r := by field_simp
  rw [h]
  field_simp
  ring

/-- The potential of Regge and Wheeler for `s = 2` is `W² - dW/dr* - k²`. -/
theorem ringPotential_two_eq (hrs : 0 < rs) (hl : 2 ≤ l) :
    ringPotential rs 2 l = fun x => superpotential rs l x ^ 2 - superpotentialDeriv rs l x
      + -specialRate rs l ^ 2 := by
  funext x
  have h0 := tortoiseRadius_pos hrs x
  have hd := (denominator_pos hrs hl h0).ne'
  have hL : (l : ℝ) * (l + 1) = 2 * zerilliIndex l + 2 := by
    rw [zerilliIndex]
    ring
  rw [ringPotential, reggeWheelerPotential, superpotential, superpotentialDeriv, specialRate, hL,
    sub_eq_add_neg (_ ^ 2), ← neg_one_mul (_ * _),
    algebra h0.ne' hrs.ne' hd (-1)]
  set n := zerilliIndex l
  set ρ := tortoiseRadius rs x
  set d := 2 * n * ρ + 3 * rs with e
  have h1 := h0.ne'
  push_cast
  field_simp
  rw [e]
  ring

/-- The potential of Zerilli is `W² + dW/dr* - k²`. -/
theorem ringZerilliPotential_eq (hrs : 0 < rs) (hl : 2 ≤ l) :
    ringZerilliPotential rs l = fun x => superpotential rs l x ^ 2 + superpotentialDeriv rs l x
      + -specialRate rs l ^ 2 := by
  funext x
  have h0 := tortoiseRadius_pos hrs x
  have hd := (denominator_pos hrs hl h0).ne'
  rw [ringZerilliPotential, zerilliPotential, superpotential, superpotentialDeriv, specialRate,
    ← one_mul (_ * (_ / _)), algebra h0.ne' hrs.ne' hd 1]
  set n := zerilliIndex l
  set ρ := tortoiseRadius rs x
  have e : n * ρ + 3 / 2 * rs = (2 * n * ρ + 3 * rs) / 2 := by ring
  rw [e]
  set d := 2 * n * ρ + 3 * rs with e'
  have h1 := h0.ne'
  field_simp
  rw [e']
  ring

/-- The potential of Zerilli is positive. -/
theorem ringZerilliPotential_pos (hrs : 0 < rs) (hl : 2 ≤ l) (x : ℝ) :
    0 < ringZerilliPotential rs l x := by
  have hr := lt_tortoiseRadius hrs x
  have h0 := hrs.trans hr
  have hn : 0 < zerilliIndex l := two_pos.trans_le (two_le_zerilliIndex hl)
  refine div_pos (mul_pos (sub_pos.2 ((div_lt_one h0).2 hr)) ?_) (mul_pos (pow_pos h0 3)
    (pow_pos (add_pos (mul_pos hn h0) (mul_pos (by norm_num) hrs)) 2))
  have hn1 : 0 < zerilliIndex l + 1 := add_pos hn one_pos
  positivity

theorem continuous_ringZerilliPotential (hrs : 0 < rs) (hl : 2 ≤ l) :
    Continuous (ringZerilliPotential rs l) := by
  have hρ := continuous_tortoiseRadius hrs
  have h0 : ∀ x, tortoiseRadius rs x ≠ 0 := fun x => (tortoiseRadius_pos hrs x).ne'
  have hn : 0 < zerilliIndex l := two_pos.trans_le (two_le_zerilliIndex hl)
  have hd : ∀ x, tortoiseRadius rs x ^ 3
      * (zerilliIndex l * tortoiseRadius rs x + 3 / 2 * rs) ^ 2 ≠ 0 := fun x =>
    mul_ne_zero (pow_ne_zero 3 (h0 x)) (pow_ne_zero 2 (add_pos
      (mul_pos hn (tortoiseRadius_pos hrs x)) (mul_pos (by norm_num) hrs)).ne')
  refine Continuous.div ?_ (by fun_prop) hd
  exact (continuous_const.sub (continuous_const.div hρ h0)).mul (by fun_prop)

/-! ### The transformation between the parities -/

/-- A solution of the axial equation gives the solution `χ' + W χ` of the polar equation. -/
theorem isLineMode_zerilli_of_reggeWheeler (hrs : 0 < rs) (hl : 2 ≤ l)
    (h : IsLineMode (ringPotential rs 2 l) ω χ χ') :
    IsLineMode (ringZerilliPotential rs l) ω
      (fun x => χ' x + superpotential rs l x * χ x)
      fun x => ((superpotential rs l x ^ 2 + -specialRate rs l ^ 2 : ℝ) - ω ^ 2) * χ x
        + superpotential rs l x * χ' x := by
  rw [ringPotential_two_eq hrs hl] at h
  rw [ringZerilliPotential_eq hrs hl]
  exact h.darboux (hasDerivAt_superpotential hrs hl)

/-- A solution of the polar equation gives the solution `χ' - W χ` of the axial equation. -/
theorem isLineMode_reggeWheeler_of_zerilli (hrs : 0 < rs) (hl : 2 ≤ l)
    (h : IsLineMode (ringZerilliPotential rs l) ω χ χ') :
    IsLineMode (ringPotential rs 2 l) ω
      (fun x => χ' x + (-superpotential rs l x : ℝ) * χ x)
      fun x => (((-superpotential rs l x) ^ 2 + -specialRate rs l ^ 2 : ℝ) - ω ^ 2) * χ x
        + (-superpotential rs l x : ℝ) * χ' x := by
  have e1 : ringZerilliPotential rs l = fun x => (-superpotential rs l x) ^ 2
      - (-superpotentialDeriv rs l x) + -specialRate rs l ^ 2 := by
    rw [ringZerilliPotential_eq hrs hl]
    funext x
    ring
  have e2 : ringPotential rs 2 l = fun x => (-superpotential rs l x) ^ 2
      + (-superpotentialDeriv rs l x) + -specialRate rs l ^ 2 := by
    rw [ringPotential_two_eq hrs hl]
    funext x
    ring
  rw [e1] at h
  rw [e2]
  exact h.darboux (W := fun x => -superpotential rs l x)
    (W' := fun x => -superpotentialDeriv rs l x)
    fun x => (hasDerivAt_superpotential hrs hl x).fun_neg

private theorem tendsto_superpotential_atBot (hrs : 0 < rs) (hl : 2 ≤ l) :
    Tendsto (superpotential rs l) atBot (𝓝 (specialRate rs l)) := by
  have hρ := tendsto_tortoiseRadius_atBot hrs
  have hd := (mul_pos (pow_pos hrs 2) (denominator_pos hrs hl hrs)).ne'
  have c : ContinuousAt (fun r => 3 * rs * (r - rs)
      / (r ^ 2 * (2 * zerilliIndex l * r + 3 * rs)) + specialRate rs l) rs := by
    refine ContinuousAt.add (ContinuousAt.div ?_ ?_ hd) continuousAt_const
    · fun_prop
    · fun_prop
  have := c.tendsto.comp hρ
  rwa [sub_self, mul_zero, zero_div, zero_add] at this

private theorem tendsto_superpotential_atTop (hrs : 0 < rs) (hl : 2 ≤ l) :
    Tendsto (superpotential rs l) atTop (𝓝 (specialRate rs l)) := by
  have hρ := tendsto_tortoiseRadius_atTop hrs
  have hn : 0 < zerilliIndex l := two_pos.trans_le (two_le_zerilliIndex hl)
  have hu : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have c : ContinuousAt (fun u : ℝ => 3 * rs * (u ^ 2 * (1 - rs * u))
      / (2 * zerilliIndex l + 3 * rs * u)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hn.ne')
  have h := (c.tendsto.comp hu).add_const (specialRate rs l)
  have e : (3 * rs * ((0 : ℝ) ^ 2 * (1 - rs * 0)) / (2 * zerilliIndex l + 3 * rs * 0))
      + specialRate rs l = specialRate rs l := by simp
  rw [e] at h
  refine (h.comp hρ).congr' (Eventually.of_forall fun x => ?_)
  have h0 := (tortoiseRadius_pos hrs x).ne'
  have hd := (denominator_pos hrs hl (tortoiseRadius_pos hrs x)).ne'
  simp only [Function.comp_apply, superpotential]
  congr 1
  field_simp

/-- **No growing polar mode**: a square integrable mode with `Im ω ≠ 0` vanishes. -/
theorem eq_zero_of_memLp_zerilli (hrs : 0 < rs) (hl : 2 ≤ l)
    (h : IsLineMode (ringZerilliPotential rs l) ω χ χ') (hω : ω.im ≠ 0) (hχ : MemLp χ 2)
    (hχ' : MemLp χ' 2) : χ = 0 :=
  h.eq_zero_of_memLp (fun x => (ringZerilliPotential_pos hrs hl x).le) hω hχ hχ'

/-- A polar mode that leaves the black hole at both ends decays. -/
theorem im_neg_of_outgoing_zerilli (hrs : 0 < rs) (hl : 2 ≤ l)
    (h : IsLineMode (ringZerilliPotential rs l) ω χ χ') (hr : IsOutgoingRight ω χ χ')
    (hlft : IsOutgoingLeft ω χ χ') : ω.im < 0 :=
  h.im_neg_of_outgoing (continuous_ringZerilliPotential hrs hl)
    (fun x => (ringZerilliPotential_pos hrs hl x).le) ⟨0, ringZerilliPotential_pos hrs hl 0⟩
    hr hlft

/-! ### Both parities scatter alike -/

/-- **An axial scattering wave gives a polar one** with the same incoming and transmitted amplitude
and the reflected amplitude multiplied by the phase `(k + iω)/(k - iω)`. -/
theorem isLineScatteringWave_zerilli (hrs : 0 < rs) (hl : 2 ≤ l) {ω : ℝ} {A R T : ℂ}
    (h : IsLineScatteringWave (ringPotential rs 2 l) ω χ χ' A R T) :
    ∃ η η', IsLineScatteringWave (ringZerilliPotential rs l) ω η η' A
      (R * ((specialRate rs l + I * ω) / (specialRate rs l - I * ω))) T := by
  have hk : (specialRate rs l : ℂ) - I * ω ≠ 0 := fun e => by
    have := congrArg Complex.re e
    simp [(specialRate_pos hrs hl).ne'] at this
  rw [ringPotential_two_eq hrs hl] at h
  have d := (h.darboux (hasDerivAt_superpotential hrs hl) (tendsto_superpotential_atTop hrs hl)
    (tendsto_superpotential_atBot hrs hl)).const_mul ((specialRate rs l : ℂ) - I * ω)⁻¹
  rw [← ringZerilliPotential_eq hrs hl, inv_mul_cancel_left₀ hk, inv_mul_cancel_left₀ hk] at d
  have e : ((specialRate rs l : ℂ) - I * ω)⁻¹ * ((specialRate rs l + I * ω) * R)
      = R * ((specialRate rs l + I * ω) / (specialRate rs l - I * ω)) := by ring
  rw [e] at d
  exact ⟨_, _, d⟩

/-- **A polar scattering wave gives an axial one**, with the inverse phase. -/
theorem isLineScatteringWave_reggeWheeler (hrs : 0 < rs) (hl : 2 ≤ l) {ω : ℝ} {A R T : ℂ}
    (h : IsLineScatteringWave (ringZerilliPotential rs l) ω χ χ' A R T) :
    ∃ η η', IsLineScatteringWave (ringPotential rs 2 l) ω η η' A
      (R * ((specialRate rs l - I * ω) / (specialRate rs l + I * ω))) T := by
  have hk : -(specialRate rs l : ℂ) - I * ω ≠ 0 := fun e => by
    have := congrArg Complex.re e
    simp [(specialRate_pos hrs hl).ne'] at this
  have e1 : ringZerilliPotential rs l = fun x => (-superpotential rs l x) ^ 2
      - (-superpotentialDeriv rs l x) + -(-specialRate rs l) ^ 2 := by
    rw [ringZerilliPotential_eq hrs hl]
    funext x
    ring
  have e2 : (fun x => (-superpotential rs l x) ^ 2 + (-superpotentialDeriv rs l x)
      + -(-specialRate rs l) ^ 2) = ringPotential rs 2 l := by
    rw [ringPotential_two_eq hrs hl]
    funext x
    ring
  rw [e1] at h
  have d := (h.darboux (W := fun x => -superpotential rs l x)
    (fun x => (hasDerivAt_superpotential hrs hl x).fun_neg)
    (tendsto_superpotential_atTop hrs hl).neg
    (tendsto_superpotential_atBot hrs hl).neg).const_mul (-(specialRate rs l : ℂ) - I * ω)⁻¹
  rw [e2, ofReal_neg, inv_mul_cancel_left₀ hk, inv_mul_cancel_left₀ hk] at d
  have e : (-(specialRate rs l : ℂ) - I * ω)⁻¹ * ((-specialRate rs l + I * ω) * R)
      = R * ((specialRate rs l - I * ω) / (specialRate rs l + I * ω)) := by
    have : -(specialRate rs l : ℂ) - I * ω = -(specialRate rs l + I * ω) := by ring
    rw [this, inv_neg]
    ring
  rw [e] at d
  exact ⟨_, _, d⟩

/-- **Isospectrality**: at every real frequency `ω ≠ 0` the two parities have the same
transmission coefficient and reflection coefficients of the same size. -/
theorem scattering_parities (hrs : 0 < rs) (hl : 2 ≤ l) {ω : ℝ} (hω : ω ≠ 0)
    {η η' : ℝ → ℂ} {A R T R' T' : ℂ}
    (axial : IsLineScatteringWave (ringPotential rs 2 l) ω χ χ' A R T)
    (polar : IsLineScatteringWave (ringZerilliPotential rs l) ω η η' A R' T') :
    R' = R * ((specialRate rs l + I * ω) / (specialRate rs l - I * ω)) ∧ T' = T
      ∧ ‖R'‖ = ‖R‖ := by
  obtain ⟨ζ, ζ', h⟩ := isLineScatteringWave_zerilli hrs hl axial
  obtain ⟨hR, hT⟩ := polar.unique h hω
  refine ⟨hR, hT, ?_⟩
  have e : (specialRate rs l : ℂ) + I * ω = conj (specialRate rs l - I * ω : ℂ) := by
    rw [map_sub, map_mul, conj_I, conj_ofReal, conj_ofReal, neg_mul, sub_neg_eq_add]
  have hk : (specialRate rs l : ℂ) - I * ω ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [(specialRate_pos hrs hl).ne'] at this
  rw [hR, norm_mul, norm_div, e, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 hk), mul_one]

end PhysicsMath.Relativity.BlackHoles
