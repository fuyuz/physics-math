module

public import PhysicsMath.Mathematics.LineModes
public import PhysicsMath.Mathematics.PotentialWaveBounds
public import PhysicsMath.Relativity.BlackHoles.Ringdown.Potentials

/-!
# A black hole is stable against scalar, electromagnetic and axial perturbations

A perturbation of spin `s` and angular momentum `l ≥ s` of the Schwarzschild black hole obeys
`∂_t² ψ - ∂_x² ψ + V ψ = 0` on the line of the tortoise coordinate `x`, with the positive potential
of `Potentials.lean` (units with `c = 1`). For solutions with compactly supported data:

- the energy is constant;
- `ψ² ≤ C (1 + |x|) E` for all times, so the field `ψ/r` satisfies `(ψ/r)² ≤ C E / r` on
  `r ≥ r₀ > r_s`: it stays bounded and small far away;
- the time derivative of a `C³` solution is bounded everywhere, up to the horizon, by two energies.

And there is no mode growing in time. A mode that leaves at both ends has `Im ω < 0`.

A single energy cannot bound `ψ` uniformly in `x`: a bump of height `√X` and width `X` near `x = X`
has bounded energy, because `V ~ l(l+1)/X²` there.

## Physical assumptions
Inputs: the equation of the perturbations with the potentials of Regge and Wheeler (for `s = 0`
it follows from the wave equation on the Schwarzschild metric, `WaveEquation.lean`; for `s = 1, 2`
it is not derived here). Linear perturbations only.

## Main results
- `waveEnergy_ringPotential_eq`
- `exists_sq_le_ringPotential`, `exists_field_sq_le`
- `sq_timeDeriv_le_ringPotential`
- `eq_zero_of_memLp_ringPotential`, `im_neg_of_outgoing_ringPotential`

## Not covered
Existence of a solution with given data, decay in time, data that reach the horizon or infinity,
the sum over `l`, the Kerr black hole, and the nonlinear stability.

## References
- C. V. Vishveshwara, *Scattering of gravitational radiation by a Schwarzschild black-hole*,
  Nature 227, 936 (1970)
- B. S. Kay, R. M. Wald, *Linear stability of Schwarzschild under perturbations which are
  non-vanishing on the bifurcation 2-sphere*, Class. Quantum Grav. 4, 893 (1987)
-/

@[expose] public section

open Set MeasureTheory PhysicsMath.Mathematics

namespace PhysicsMath.Relativity.BlackHoles

variable {rs R : ℝ} {s l : ℕ} {u : ℝ × ℝ → ℝ}

/-- The energy of a perturbation is constant. -/
theorem waveEnergy_ringPotential_eq (hrs : 0 < rs) (hsl : s ≤ l)
    (hu : IsPotentialWave (ringPotential rs s l) u) (hR : HasCompactData u R) (t : ℝ) :
    waveEnergy (ringPotential rs s l) u t = waveEnergy (ringPotential rs s l) u 0 :=
  hu.waveEnergy_eq (continuous_ringPotential hrs s l) (fun x => (ringPotential_pos hrs hsl x).le)
    hR t

/-- **Perturbations stay bounded for all times**: `ψ² ≤ C (1 + |x|) E`, with `C` depending only on
the black hole and `s`, `l`. -/
theorem exists_sq_le_ringPotential (hrs : 0 < rs) (hsl : s ≤ l) :
    ∃ C > 0, ∀ (u : ℝ × ℝ → ℝ) (R : ℝ), IsPotentialWave (ringPotential rs s l) u →
      HasCompactData u R → ∀ t x,
        u (t, x) ^ 2 ≤ C * (1 + |x|) * waveEnergy (ringPotential rs s l) u 0 := by
  obtain ⟨y, -, hy⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuous_ringPotential hrs s l).continuousOn
  have hv := ringPotential_pos hrs hsl y
  refine ⟨4 / ringPotential rs s l y + 4, add_pos (div_pos four_pos hv) four_pos,
    fun u R hu hR t x => ?_⟩
  exact hu.sq_le_energy (continuous_ringPotential hrs s l)
    (fun x => (ringPotential_pos hrs hsl x).le) hv (fun x hx => hy hx) hR t x

/-- **The field `ψ/r` outside a sphere `r = r₀ > r_s`** is bounded for all times and falls off:
`(ψ/r)² ≤ C E / r`. -/
theorem exists_field_sq_le (hrs : 0 < rs) (hsl : s ≤ l) {r₀ : ℝ} (hr₀ : rs < r₀) :
    ∃ C > 0, ∀ (u : ℝ × ℝ → ℝ) (R : ℝ), IsPotentialWave (ringPotential rs s l) u →
      HasCompactData u R → ∀ t r, r₀ ≤ r →
        (u (t, tortoise rs r) / r) ^ 2 ≤ C * waveEnergy (ringPotential rs s l) u 0 / r := by
  obtain ⟨C, hC, h⟩ := exists_sq_le_ringPotential hrs hsl
  have h0 := hrs.trans hr₀
  set K := (1 + |tortoise rs r₀|) / r₀ + 2 with hK
  have hK0 : 0 < K := add_pos_of_nonneg_of_pos
    (div_nonneg (add_nonneg zero_le_one (abs_nonneg _)) h0.le) two_pos
  refine ⟨C * K, mul_pos hC hK0, fun u R hu hR t r hr => ?_⟩
  have hr0 := h0.trans_le hr
  have hx : 1 + |tortoise rs r| ≤ K * r := by
    have hle := tortoise_le hrs (hr₀.trans_le hr)
    have hmono := (strictMonoOn_tortoise hrs).monotoneOn hr₀ (hr₀.trans_le hr) hr
    have habs : |tortoise rs r| ≤ |tortoise rs r₀| + 2 * r := by
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith [neg_abs_le (tortoise rs r₀)]
      · linarith [abs_nonneg (tortoise rs r₀)]
    have h1 : 1 + |tortoise rs r₀| ≤ (1 + |tortoise rs r₀|) / r₀ * r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h0]
      exact mul_le_mul_of_nonneg_left hr (add_nonneg zero_le_one (abs_nonneg _))
    rw [hK, add_mul]
    linarith
  have hE : 0 ≤ waveEnergy (ringPotential rs s l) u 0 :=
    integral_nonneg fun y => waveDensity_nonneg (fun x => (ringPotential_pos hrs hsl x).le) _
  have key := (h u R hu hR t (tortoise rs r)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hC.le) hE)
  rw [div_pow, div_le_div_iff₀ (pow_pos hr0 2) hr0]
  exact (mul_le_mul_of_nonneg_right key hr0.le).trans_eq (by ring)

/-- **A bound up to the horizon** from two energies: for a `C³` solution
`(∂_t ψ)² ≤ 2 (E[ψ] + E[∂_t ψ])` at every time and place. -/
theorem sq_timeDeriv_le_ringPotential (hrs : 0 < rs) (hsl : s ≤ l)
    (hu : IsPotentialWave (ringPotential rs s l) u) (h3 : ContDiff ℝ 3 u)
    (hR : HasCompactData u R) (t x : ℝ) :
    fstDeriv u (t, x) ^ 2 ≤ 2 * (waveEnergy (ringPotential rs s l) u 0
      + waveEnergy (ringPotential rs s l) (fstDeriv u) 0) :=
  hu.sq_timeDeriv_le_energy h3 (continuous_ringPotential hrs s l)
    (fun x => (ringPotential_pos hrs hsl x).le) hR t x

/-- **No growing mode**: a square integrable mode with `Im ω ≠ 0` vanishes. -/
theorem eq_zero_of_memLp_ringPotential (hrs : 0 < rs) (hsl : s ≤ l) {ω : ℂ} {χ χ' : ℝ → ℂ}
    (h : IsLineMode (ringPotential rs s l) ω χ χ') (hω : ω.im ≠ 0) (hχ : MemLp χ 2)
    (hχ' : MemLp χ' 2) : χ = 0 :=
  h.eq_zero_of_memLp (fun x => (ringPotential_pos hrs hsl x).le) hω hχ hχ'

/-- **A mode that leaves the black hole at both ends decays**: `Im ω < 0`. -/
theorem im_neg_of_outgoing_ringPotential (hrs : 0 < rs) (hsl : s ≤ l) {ω : ℂ} {χ χ' : ℝ → ℂ}
    (h : IsLineMode (ringPotential rs s l) ω χ χ') (hr : IsOutgoingRight ω χ χ')
    (hl : IsOutgoingLeft ω χ χ') : ω.im < 0 :=
  h.im_neg_of_outgoing (continuous_ringPotential hrs s l)
    (fun x => (ringPotential_pos hrs hsl x).le) ⟨0, ringPotential_pos hrs hsl 0⟩ hr hl

end PhysicsMath.Relativity.BlackHoles
