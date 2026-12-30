module

public import PhysicsMath.Mathematics.FermiMonotone

/-!
# Light and two bands with different chemical potentials: the condition for a laser

Two states of the energies `ε₂ - ε₁ = ħω > 0`, the upper one in the conduction band and the lower
one in the valence band, are occupied according to Fermi's function, but with **different** chemical
potentials `μ_c` and `μ_v`, as in a semiconductor that is pumped. A mode with `N` photons is
absorbed at the rate `A N f_v (1 - f_c)` and emitted at the rate `A (N + 1) f_c (1 - f_v)`.

The net emission is stationary at `N = 1/(e^{(ħω - Δμ)/T} - 1)` with `Δμ = μ_c - μ_v < ħω`:
**Planck's law with the chemical potential `Δμ`** (Würfel), for `Δμ = 0` Planck's law. Stimulated
emission exceeds absorption exactly if `Δμ > ħω` (Bernard and Duraffourg), so a laser needs
`Δμ > E_g`.

## Physical assumptions
- Fermi's golden rule for the rates of absorption and emission (an input), with the same constant
  `A` for both; a two-level transition.
- Each band is in equilibrium in itself, with its own chemical potential (quasi-equilibrium): an
  input that describes the pumped crystal.

## Main results
- `netEmission_eq_zero_iff`: **the stationary photon number**
- `absorption_lt_stimulatedEmission_iff`: **the condition of Bernard and Duraffourg**
- `gap_lt_of_inversion`

## References
- M. G. A. Bernard, G. Duraffourg, *Laser Conditions in Semiconductors*, Phys. Status Solidi
  **1**, 699 (1961)
- P. Würfel, *The chemical potential of radiation*, J. Phys. C **15**, 3967 (1982)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real PhysicsMath.Mathematics

/-- The rate of absorption `A N f_v (1 - f_c)`: the lower state is occupied, the upper one
empty. -/
def absorptionRate (A N fc fv : ℝ) : ℝ := A * N * (fv * (1 - fc))

/-- The rate of stimulated emission `A N f_c (1 - f_v)`. -/
def stimulatedEmissionRate (A N fc fv : ℝ) : ℝ := A * N * (fc * (1 - fv))

/-- The rate of emission, stimulated and spontaneous, `A (N + 1) f_c (1 - f_v)`. -/
def emissionRate (A N fc fv : ℝ) : ℝ := A * (N + 1) * (fc * (1 - fv))

/-- The occupation of a state of energy `ε` in a band with the chemical potential `μ`. -/
noncomputable def bandOccupation (ε μ T : ℝ) : ℝ := fermi ((ε - μ) / T)

private theorem fermi_lt_one (x : ℝ) : fermi x < 1 :=
  inv_lt_one_of_one_lt₀ (lt_add_of_pos_left _ (exp_pos x))

/-- `f(x) (1 - f(y)) = e^{y - x} f(y) (1 - f(x))`. -/
private theorem fermi_mul_one_sub (x y : ℝ) :
    fermi x * (1 - fermi y) = exp (y - x) * (fermi y * (1 - fermi x)) := by
  have h1 : exp x + 1 ≠ 0 := by positivity
  have h2 : exp y + 1 ≠ 0 := by positivity
  unfold fermi
  rw [exp_sub]
  field_simp
  ring

variable {A N ε1 ε2 μc μv T : ℝ}

/-- **The stationary number of photons** is Planck's with the chemical potential `Δμ = μ_c - μ_v`,
`N = 1/(e^{(ħω - Δμ)/T} - 1)`, for `Δμ < ħω = ε₂ - ε₁`. -/
theorem netEmission_eq_zero_iff (hA : A ≠ 0) (hT : 0 < T) (h : μc - μv < ε2 - ε1) :
    emissionRate A N (bandOccupation ε2 μc T) (bandOccupation ε1 μv T)
        - absorptionRate A N (bandOccupation ε2 μc T) (bandOccupation ε1 μv T) = 0
      ↔ N = 1 / (exp ((ε2 - ε1 - (μc - μv)) / T) - 1) := by
  set x := (ε2 - ε1 - (μc - μv)) / T with hx
  have x0 : 0 < x := div_pos (by linarith) hT
  have e1 : exp x - 1 ≠ 0 := (sub_pos.2 (one_lt_exp_iff.2 x0)).ne'
  set B := fermi ((ε1 - μv) / T) * (1 - fermi ((ε2 - μc) / T)) with hB
  have B0 : 0 < B := mul_pos (fermi_pos _) (sub_pos.2 (fermi_lt_one _))
  have key : fermi ((ε2 - μc) / T) * (1 - fermi ((ε1 - μv) / T)) = exp (-x) * B := by
    rw [fermi_mul_one_sub, hB, hx]
    ring_nf
  have net : emissionRate A N (bandOccupation ε2 μc T) (bandOccupation ε1 μv T)
      - absorptionRate A N (bandOccupation ε2 μc T) (bandOccupation ε1 μv T)
      = A * B * (exp x)⁻¹ * (1 - N * (exp x - 1)) := by
    unfold emissionRate absorptionRate bandOccupation
    rw [key, ← hB, exp_neg]
    have := (exp_pos x).ne'
    field_simp
    ring
  rw [net, mul_eq_zero, or_iff_right (mul_ne_zero (mul_ne_zero hA B0.ne')
    (inv_ne_zero (exp_pos x).ne')), sub_eq_zero, eq_div_iff e1, eq_comm]

/-- The occupation of the upper state exceeds that of the lower one exactly if
`Δμ > ε₂ - ε₁`. -/
theorem bandOccupation_lt_iff (hT : 0 < T) :
    bandOccupation ε1 μv T < bandOccupation ε2 μc T ↔ ε2 - ε1 < μc - μv := by
  unfold bandOccupation
  rw [strictAnti_fermi.lt_iff_gt, div_lt_div_iff_of_pos_right hT]
  constructor <;> intro h <;> linarith

/-- **Stimulated emission exceeds absorption exactly if `Δμ > ħω`** (Bernard and
Duraffourg). -/
theorem absorption_lt_stimulatedEmission_iff (hA : 0 < A) (hN : 0 < N) (hT : 0 < T) :
    absorptionRate A N (bandOccupation ε2 μc T) (bandOccupation ε1 μv T)
        < stimulatedEmissionRate A N (bandOccupation ε2 μc T) (bandOccupation ε1 μv T)
      ↔ ε2 - ε1 < μc - μv := by
  rw [← bandOccupation_lt_iff hT, absorptionRate, stimulatedEmissionRate,
    mul_lt_mul_iff_right₀ (mul_pos hA hN)]
  constructor <;> intro h <;> linarith

/-- **A laser needs `Δμ > E_g`**: inversion between a state above the gap and one below it. -/
theorem gap_lt_of_inversion (hA : 0 < A) (hN : 0 < N) (hT : 0 < T) {Ec Ev : ℝ} (h2 : Ec ≤ ε2)
    (h1 : ε1 ≤ Ev)
    (h : absorptionRate A N (bandOccupation ε2 μc T) (bandOccupation ε1 μv T)
      < stimulatedEmissionRate A N (bandOccupation ε2 μc T) (bandOccupation ε1 μv T)) :
    Ec - Ev < μc - μv := by
  have := (absorption_lt_stimulatedEmission_iff hA hN hT).1 h
  linarith

end PhysicsMath.CondensedMatter.Semiconductors
