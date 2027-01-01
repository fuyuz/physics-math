module

public import PhysicsMath.Mathematics.LineModes
public import PhysicsMath.Relativity.BlackHoles.Ringdown.Potentials

/-!
# The two parities of a gravitational perturbation ring at the same frequencies

A gravitational perturbation of angular momentum `l ≥ 2` of the Schwarzschild black hole has two
parities. The axial one obeys the equation of Regge and Wheeler, the polar one the equation of
Zerilli, with a different and longer potential. With `n = (l-1)(l+2)/2`, `k = 2n(n+1)/(3 r_s)` and

`W = 3 r_s (r - r_s) / (r² (2nr + 3 r_s)) + k`

the two potentials are `W² ∓ dW/dr* - k²` (Chandrasekhar and Detweiler). So `χ ↦ χ' + W χ` maps
solutions of the first equation to solutions of the second at the same `ω`, and `χ ↦ χ' - W χ` maps
them back; the composition is multiplication by `-(ω² + k²)`. Waves that leave at both ends stay
such waves. Hence, except possibly at `ω = -ik` on the negative imaginary axis, **the two parities
have the same frequencies**. The Zerilli potential is positive, so the polar perturbations are
stable as well.

## Physical assumptions
Inputs: the equations of Regge–Wheeler and of Zerilli for linear gravitational perturbations; they
are not derived from Einstein's equation. Units with `c = 1`.

## Main definitions
- `zerilliPotential`, `ringZerilliPotential`, `superpotential`
- `HasOutgoingMode V ω`

## Main results
- `ringPotential_two_eq`, `ringZerilliPotential_eq`
- `hasOutgoingMode_zerilli_iff`: the same frequencies
- `ringZerilliPotential_pos`, `eq_zero_of_memLp_zerilli`, `im_neg_of_outgoing_zerilli`

## Not covered
What happens at `ω = -ik`, the algebraically special frequency. Existence of the frequencies.

## References
- T. Regge, J. A. Wheeler, *Stability of a Schwarzschild singularity*, Phys. Rev. 108, 1063 (1957)
- F. J. Zerilli, *Effective potential for even-parity Regge-Wheeler gravitational perturbation
  equations*, Phys. Rev. Lett. 24, 737 (1970)
- S. Chandrasekhar, S. Detweiler, *The quasi-normal modes of the Schwarzschild black hole*,
  Proc. R. Soc. Lond. A 344, 441 (1975)
-/

@[expose] public section

open Filter Set Complex MeasureTheory PhysicsMath.Mathematics
open scoped Topology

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

/-- The transformation `χ ↦ χ' + cWχ` keeps a wave that leaves to the right, if `iω + ck ≠ 0`. -/
private theorem outgoing_transform {ψ ψ' : ℝ → ℂ} {W : ℝ → ℝ} {k c : ℝ} (hc : c ^ 2 = 1)
    (hW : Tendsto W atTop (𝓝 k)) (h : IsOutgoingRight ω ψ ψ') (hne : I * ω + c * k ≠ 0) :
    IsOutgoingRight ω (fun x => ψ' x + (c * W x : ℝ) * ψ x)
      fun x => (((c * W x) ^ 2 + -k ^ 2 : ℝ) - ω ^ 2) * ψ x + (c * W x : ℝ) * ψ' x := by
  obtain ⟨A, hA, h1, h2⟩ := h
  have hcW : Tendsto (fun x => ((c * W x : ℝ) : ℂ)) atTop (𝓝 (c * k : ℝ)) :=
    (continuous_ofReal.tendsto _).comp (hW.const_mul c)
  have hq : Tendsto (fun x => (((c * W x) ^ 2 + -k ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto _).comp (((hW.const_mul c).pow 2).add_const (-k ^ 2))
    have e : (c * k) ^ 2 + -k ^ 2 = 0 := by
      rw [mul_pow, hc, one_mul, add_neg_cancel]
    rwa [e, ofReal_zero] at this
  refine ⟨(I * ω + (c * k : ℝ)) * A, mul_ne_zero (by rwa [ofReal_mul]) hA, ?_, ?_⟩
  · have := h2.add (hcW.mul h1)
    rw [← add_mul] at this
    exact this.congr fun x => by ring
  · have := ((hq.sub_const (ω ^ 2)).mul h1).add (hcW.mul h2)
    have e : (0 - ω ^ 2) * A + ((c * k : ℝ) : ℂ) * (I * ω * A)
        = I * ω * ((I * ω + (c * k : ℝ)) * A) := by
      linear_combination (-(ω ^ 2 * A)) * I_sq
    rw [e] at this
    exact this.congr fun x => by ring

/-- `V` has a solution at the frequency `ω` that leaves at both ends. -/
def HasOutgoingMode (V : ℝ → ℝ) (ω : ℂ) : Prop :=
  ∃ χ χ' : ℝ → ℂ, IsLineMode V ω χ χ' ∧ IsOutgoingRight ω χ χ' ∧ IsOutgoingLeft ω χ χ'

/-- **No growing polar mode**: a square integrable mode with `Im ω ≠ 0` vanishes. -/
theorem eq_zero_of_memLp_zerilli (hrs : 0 < rs) (hl : 2 ≤ l)
    (h : IsLineMode (ringZerilliPotential rs l) ω χ χ') (hω : ω.im ≠ 0) (hχ : MemLp χ 2)
    (hχ' : MemLp χ' 2) : χ = 0 :=
  h.eq_zero_of_memLp (fun x => (ringZerilliPotential_pos hrs hl x).le) hω hχ hχ'

/-- A polar mode that leaves the black hole at both ends decays. -/
theorem im_neg_of_outgoing_zerilli (hrs : 0 < rs) (hl : 2 ≤ l)
    (h : HasOutgoingMode (ringZerilliPotential rs l) ω) : ω.im < 0 := by
  obtain ⟨χ, χ', h, hr, hlft⟩ := h
  exact h.im_neg_of_outgoing (continuous_ringZerilliPotential hrs hl)
    (fun x => (ringZerilliPotential_pos hrs hl x).le) ⟨0, ringZerilliPotential_pos hrs hl 0⟩
    hr hlft

private theorem im_neg_of_outgoing_axial (hrs : 0 < rs) (hl : 2 ≤ l)
    (h : HasOutgoingMode (ringPotential rs 2 l) ω) : ω.im < 0 := by
  obtain ⟨χ, χ', h, hr, hlft⟩ := h
  exact h.im_neg_of_outgoing (continuous_ringPotential hrs 2 l)
    (fun x => (ringPotential_pos hrs hl x).le) ⟨0, ringPotential_pos hrs hl 0⟩ hr hlft

/-- **Isospectrality**: away from `ω = -ik` the axial and the polar equation have outgoing modes at
the same frequencies. -/
theorem hasOutgoingMode_zerilli_iff (hrs : 0 < rs) (hl : 2 ≤ l)
    (hω : ω ≠ -(I * specialRate rs l)) :
    HasOutgoingMode (ringPotential rs 2 l) ω
      ↔ HasOutgoingMode (ringZerilliPotential rs l) ω := by
  set k := specialRate rs l with hk
  have hk0 : 0 < k := specialRate_pos hrs hl
  have key : ω.im < 0 → I * ω + k ≠ 0 ∧ I * ω - k ≠ 0 := by
    intro him
    constructor
    · intro e
      have e' : ω = I * k := by linear_combination (-I) * e + ω * I_sq
      rw [e', I_mul_im, ofReal_re] at him
      exact hk0.not_gt him
    · intro e
      exact hω (by linear_combination (-I) * e + ω * I_sq)
  have bot := tendsto_superpotential_atBot hrs hl
  have top := tendsto_superpotential_atTop hrs hl
  rw [← hk] at bot top
  -- the step in one direction, for the sign `c` of `W`
  have step : ∀ (c : ℝ), c ^ 2 = 1 → ω.im < 0 → ∀ χ χ' : ℝ → ℂ, IsOutgoingRight ω χ χ' →
      IsOutgoingLeft ω χ χ' →
      IsOutgoingRight ω (fun x => χ' x + (c * superpotential rs l x : ℝ) * χ x)
          (fun x => (((c * superpotential rs l x) ^ 2 + -k ^ 2 : ℝ) - ω ^ 2) * χ x
            + (c * superpotential rs l x : ℝ) * χ' x)
        ∧ IsOutgoingLeft ω (fun x => χ' x + (c * superpotential rs l x : ℝ) * χ x)
          (fun x => (((c * superpotential rs l x) ^ 2 + -k ^ 2 : ℝ) - ω ^ 2) * χ x
            + (c * superpotential rs l x : ℝ) * χ' x) := by
    intro c hc him χ χ' hr hlft
    have hc' : c = 1 ∨ c = -1 := sq_eq_one_iff.1 hc
    have n1 : I * ω + c * k ≠ 0 := by
      rcases hc' with rfl | rfl
      · simpa using (key him).1
      · simpa [sub_eq_add_neg] using (key him).2
    have n2 : I * ω + (-c : ℝ) * k ≠ 0 := by
      rcases hc' with rfl | rfl
      · simpa [sub_eq_add_neg] using (key him).2
      · simpa using (key him).1
    refine ⟨outgoing_transform hc top hr n1, ?_⟩
    have m := outgoing_transform (c := -c) (W := fun x => superpotential rs l (-x))
      (by rw [neg_sq, hc]) (bot.comp tendsto_neg_atTop_atBot) hlft n2
    have e1 : (fun x => -χ' (-x) + ((-c * superpotential rs l (-x) : ℝ) : ℂ) * χ (-x))
        = fun x => -(χ' (-x) + (c * superpotential rs l (-x) : ℝ) * χ (-x)) := funext fun x => by
      push_cast
      ring
    have e2 : (fun x => ((((-c * superpotential rs l (-x)) ^ 2 + -k ^ 2 : ℝ) : ℂ) - ω ^ 2)
          * χ (-x) + ((-c * superpotential rs l (-x) : ℝ) : ℂ) * -χ' (-x))
        = fun x => (((c * superpotential rs l (-x)) ^ 2 + -k ^ 2 : ℝ) - ω ^ 2) * χ (-x)
          + (c * superpotential rs l (-x) : ℝ) * χ' (-x) := funext fun x => by
      push_cast
      ring
    rw [e1, e2] at m
    -- an overall sign does not matter
    obtain ⟨A, hA, h1, h2⟩ := m
    refine ⟨-A, neg_ne_zero.2 hA, ?_, ?_⟩
    · exact h1.neg.congr fun x => by ring
    · rw [mul_neg]
      exact h2.neg.congr fun x => by ring
  constructor
  · intro H
    have him := im_neg_of_outgoing_axial hrs hl H
    obtain ⟨χ, χ', h, hr, hlft⟩ := H
    obtain ⟨a, b⟩ := step 1 (one_pow 2) him χ χ' hr hlft
    simp only [one_mul] at a b
    exact ⟨_, _, isLineMode_zerilli_of_reggeWheeler hrs hl h, a, b⟩
  · intro H
    have him := im_neg_of_outgoing_zerilli hrs hl H
    obtain ⟨χ, χ', h, hr, hlft⟩ := H
    obtain ⟨a, b⟩ := step (-1) (by norm_num) him χ χ' hr hlft
    simp only [neg_one_mul] at a b
    exact ⟨_, _, isLineMode_reggeWheeler_of_zerilli hrs hl h, a, b⟩

end PhysicsMath.Relativity.BlackHoles
