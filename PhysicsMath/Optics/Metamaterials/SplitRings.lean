module

public import PhysicsMath.Electromagnetism.Circuits.Impedance

/-!
# Artificial magnetism: rings with a slit

A conducting ring with a slit is a loop with an inductance `L`, a capacitance `C` (the slit) and
a resistance `R`. A magnetic field `H ∝ e^{-iωt}` along its axis induces a current, and `N` such
rings per volume have a magnetization. The result is the permeability
`μ(ω) = 1 + Fω²/(ω₀² - ω² - iΓω)` with `F = N(πr²)²/L`, `ω₀² = 1/(LC)` and `Γ = R/L`, although
no part of the material is magnetic. Without losses, and for
`0 < F < 1`, `μ < 0` for `ω₀ < ω < ω₀/√(1-F)`.

Heaviside–Lorentz units with `c = 1`.

## Physical assumptions
- **Concentrated elements** as in `Electromagnetism/Circuits/`: the ring is one loop with `L`,
  `R`, `C`, which describe it.
- **The law of induction** for the circuit: the electromotive force is minus the rate of change of
  the flux `πr²H` (`IsRingMotion`). The field in the ring is the **applied** field `H`: the
  interaction of the rings with each other is neglected, as is their size compared with the
  wavelength.
- The magnetization is the density `N I πr²` of the magnetic moments, and `B = H + M`.

## Main definitions
- `IsRingMotion`, `ringPermeability`, `losslessPermeability`

## Main results
- `isRingMotion_phasor_iff`: the oscillation of the current
- `induction_eq_ringPermeability_mul`: `B = μ(ω) H`
- `exists_isRingMotion`
- `losslessPermeability_neg_iff`: `μ < 0` exactly for `ω₀ < ω < ω₀/√(1-F)`
- `im_ringPermeability_nonneg`: with losses `Im μ ≥ 0`

## References
- J. B. Pendry, A. J. Holden, D. J. Robbins, W. J. Stewart, *Magnetism from conductors and enhanced
  nonlinear phenomena*, IEEE Trans. Microw. Theory Tech. **47**, 2075 (1999)
-/

@[expose] public section

open Complex PhysicsMath.Electromagnetism.Circuits

namespace PhysicsMath.Optics.Metamaterials

variable {L R C r N ω : ℝ} {h q₀ I₀ : ℂ}

/-- A ring of radius `r` in the magnetic field `Re (h e^{-iωt})` along its axis: the loop with the
electromotive force given by the law of induction, `-d(πr²H)/dt`. -/
def IsRingMotion (L R C r ω : ℝ) (h : ℂ) (q I : ℝ → ℝ) : Prop :=
  IsLoopMotion L R C (fun t => -deriv (fun s => Real.pi * r ^ 2 * phasor h ω s) t) q I

/-- The electromotive force has the amplitude `iω πr² h`. -/
theorem neg_deriv_flux (r ω : ℝ) (h : ℂ) :
    (fun t => -deriv (fun s => Real.pi * r ^ 2 * phasor h ω s) t)
      = phasor (I * ω * ((Real.pi * r ^ 2 : ℝ) : ℂ) * h) ω := by
  funext t
  rw [((hasDerivAt_phasor h ω t).const_mul _).deriv]
  simp only [phasor]
  rw [← re_ofReal_mul, ← neg_re]
  congr 1
  ring

/-- A real oscillation determines its complex amplitude. -/
private theorem phasor_injective (hω : ω ≠ 0) {A B : ℂ} (h : phasor A ω = phasor B ω) :
    A = B := by
  have h0 := congrFun h 0
  have h1 := congrFun h (Real.pi / 2 / ω)
  have hx : I * (ω : ℂ) * ((Real.pi / 2 / ω : ℝ) : ℂ) = (Real.pi / 2 : ℝ) * I := by
    have : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
    push_cast
    field_simp
  have he : exp (-(I * ω * ((Real.pi / 2 / ω : ℝ) : ℂ))) = -I := by
    rw [hx, ← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  refine Complex.ext ?_ ?_
  · simpa [phasor] using h0
  · simp only [phasor, he] at h1
    simpa using h1

/-- **The oscillation of the ring**: charge `Re (q₀ e^{-iωt})` and current `Re (I₀ e^{-iωt})`
solve the equations of the ring exactly if `q₀ = i I₀/ω` and `Z I₀ = iω πr² h`. -/
theorem isRingMotion_phasor_iff (hL : L ≠ 0) (hC : C ≠ 0) (hω : ω ≠ 0) :
    IsRingMotion L R C r ω h (phasor q₀ ω) (phasor I₀ ω) ↔
      q₀ = I / ω * I₀ ∧
        impedance L R C ω * I₀ = I * ω * ((Real.pi * r ^ 2 : ℝ) : ℂ) * h := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  unfold IsRingMotion
  rw [neg_deriv_flux]
  set U := I * ω * ((Real.pi * r ^ 2 : ℝ) : ℂ) * h
  constructor
  · intro hm
    have hq : -(I * ω) * q₀ = I₀ := by
      refine phasor_injective hω (funext fun t => ?_)
      exact (hasDerivAt_phasor q₀ ω t).unique (hm.charge t)
    have hq' : q₀ = I / ω * I₀ := by
      rw [← hq]
      field_simp
      rw [I_sq]
      ring
    refine ⟨hq', ?_⟩
    have hv : -(I * ω) * I₀ = (U - R * I₀ - q₀ / C) / L := by
      refine phasor_injective hω (funext fun t => ?_)
      refine (hasDerivAt_phasor I₀ ω t).unique ((hm.voltage t).congr_deriv ?_)
      simp only [phasor]
      rw [div_mul_eq_mul_div, div_ofReal_re, sub_mul, sub_mul, sub_re, sub_re, mul_assoc (R : ℂ),
        re_ofReal_mul, div_mul_eq_mul_div q₀, div_ofReal_re]
    have hC' : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 hC
    have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL
    rw [hq', eq_div_iff hL'] at hv
    have e : impedance L R C ω * I₀ = -(I * ω) * I₀ * L + R * I₀ + I / ω * I₀ / C := by
      rw [impedance]
      field_simp
      ring
    rw [e, hv]
    ring
  · rintro ⟨rfl, hZ⟩
    exact isLoopMotion_phasor hL hC hω hZ

/-- The permeability `1 + Fω²/(ω₀² - ω² - iΓω)` of the material made of rings. -/
noncomputable def ringPermeability (F ω₀ Γ ω : ℝ) : ℂ :=
  1 + F * ω ^ 2 / (ω₀ ^ 2 - ω ^ 2 - I * Γ * ω)

/-- The denominator of the permeability is `-iω Z/L`. -/
private theorem denominator_eq (hL : 0 < L) (hC : 0 < C) (hω : ω ≠ 0) :
    ((√(L * C)⁻¹ : ℝ) : ℂ) ^ 2 - ω ^ 2 - I * ((R / L : ℝ) : ℂ) * ω
      = -(I * ω) * impedance L R C ω / L := by
  have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
  have hC' : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 hC.ne'
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  rw [← ofReal_pow, Real.sq_sqrt (inv_nonneg.2 (mul_pos hL hC).le), impedance]
  push_cast
  field_simp
  linear_combination (1 - (L : ℂ) * C * ω ^ 2) * I_sq

/-- **The permeability of the rings**: with the magnetization `M = N I πr²` of `N` rings per
volume, `B = H + M` is `μ(ω) H`, with `F = N(πr²)²/L`, `ω₀² = 1/(LC)` and `Γ = R/L`. -/
theorem induction_eq_ringPermeability_mul (hL : 0 < L) (hC : 0 < C) (hω : ω ≠ 0)
    (hZ : impedance L R C ω ≠ 0) (hm : IsRingMotion L R C r ω h (phasor q₀ ω) (phasor I₀ ω)) :
    h + N * I₀ * ((Real.pi * r ^ 2 : ℝ) : ℂ)
      = ringPermeability (N * (Real.pi * r ^ 2) ^ 2 / L) √(L * C)⁻¹ (R / L) ω * h := by
  have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hI := ((isRingMotion_phasor_iff hL.ne' hC.ne' hω).1 hm).2
  rw [mul_comm, ← eq_div_iff hZ] at hI
  rw [ringPermeability, denominator_eq hL hC hω, hI]
  generalize impedance L R C ω = Z at hZ ⊢
  push_cast
  field_simp
  linear_combination h * (N : ℂ) * ω * (Real.pi : ℂ) ^ 2 * (r : ℂ) ^ 4 * I_sq

/-- The oscillation exists. -/
theorem exists_isRingMotion (hL : L ≠ 0) (hC : C ≠ 0) (hω : ω ≠ 0)
    (hZ : impedance L R C ω ≠ 0) (h : ℂ) :
    ∃ q₀ I₀ : ℂ, IsRingMotion L R C r ω h (phasor q₀ ω) (phasor I₀ ω) :=
  ⟨_, _, (isRingMotion_phasor_iff hL hC hω).2 ⟨rfl, mul_div_cancel₀ _ hZ⟩⟩

/-- The permeability without losses, `Γ = 0`. -/
noncomputable def losslessPermeability (F ω₀ ω : ℝ) : ℝ :=
  1 + F * ω ^ 2 / (ω₀ ^ 2 - ω ^ 2)

theorem ringPermeability_zero (F ω₀ ω : ℝ) :
    ringPermeability F ω₀ 0 ω = losslessPermeability F ω₀ ω := by
  simp [ringPermeability, losslessPermeability]

/-- **The band of negative permeability**: for `0 < F < 1` and `ω > 0`, `μ < 0` exactly for
`ω₀ < ω < ω₀/√(1-F)`. (At `ω = ω₀`, where `μ` has a pole, the quotient is set to zero.) -/
theorem losslessPermeability_neg_iff {F ω₀ : ℝ} (hF : 0 < F) (hF1 : F < 1) (h0 : 0 < ω₀)
    (hω : 0 < ω) :
    losslessPermeability F ω₀ ω < 0 ↔ ω₀ < ω ∧ ω < ω₀ / √(1 - F) := by
  have hs : 0 < √(1 - F) := Real.sqrt_pos.2 (sub_pos.2 hF1)
  have hiff : ω < ω₀ / √(1 - F) ↔ (1 - F) * ω ^ 2 < ω₀ ^ 2 := by
    rw [lt_div_iff₀ hs, ← pow_lt_pow_iff_left₀ (mul_nonneg hω.le hs.le) h0.le two_ne_zero,
      mul_pow, Real.sq_sqrt (sub_pos.2 hF1).le, mul_comm]
  rw [hiff, losslessPermeability]
  rcases lt_trichotomy ω ω₀ with h | h | h
  · have hd : 0 < ω₀ ^ 2 - ω ^ 2 := sub_pos.2 (pow_lt_pow_left₀ h hω.le two_ne_zero)
    have : 0 ≤ F * ω ^ 2 / (ω₀ ^ 2 - ω ^ 2) :=
      div_nonneg (mul_nonneg hF.le (sq_nonneg _)) hd.le
    exact iff_of_false (by linarith) fun h' => h.asymm h'.1
  · subst h
    simp
  · have hd : ω₀ ^ 2 - ω ^ 2 < 0 := sub_neg.2 (pow_lt_pow_left₀ h h0.le two_ne_zero)
    have e : 1 + F * ω ^ 2 / (ω₀ ^ 2 - ω ^ 2)
        = (ω₀ ^ 2 - (1 - F) * ω ^ 2) / (ω₀ ^ 2 - ω ^ 2) := by
      rw [eq_div_iff hd.ne, add_mul, div_mul_cancel₀ _ hd.ne]
      ring
    rw [e, div_neg_iff]
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact ⟨h, sub_pos.1 h1⟩
      · exact absurd h2 hd.asymm
    · exact fun h' => Or.inl ⟨sub_pos.2 h'.2, hd⟩

/-- **With losses `Im μ ≥ 0`**: the material takes energy from the field. -/
theorem im_ringPermeability_nonneg {F ω₀ Γ : ℝ} (hF : 0 ≤ F) (hΓ : 0 ≤ Γ) (hω : 0 ≤ ω) :
    0 ≤ (ringPermeability F ω₀ Γ ω).im := by
  have e : ringPermeability F ω₀ Γ ω
      = 1 + ((F * ω ^ 2 : ℝ) : ℂ) / (((ω₀ ^ 2 - ω ^ 2 : ℝ) : ℂ) - ((Γ * ω : ℝ) : ℂ) * I) := by
    rw [ringPermeability]
    push_cast
    ring
  rw [e, add_im, one_im, zero_add, div_im]
  simp only [ofReal_im, ofReal_re, sub_im, mul_im, I_re, I_im, mul_zero, mul_one, zero_mul,
    zero_div, zero_sub, add_zero]
  rw [mul_neg, neg_div, neg_neg]
  exact div_nonneg (mul_nonneg (mul_nonneg hF (sq_nonneg _)) (mul_nonneg hΓ hω)) (normSq_nonneg _)

end PhysicsMath.Optics.Metamaterials
