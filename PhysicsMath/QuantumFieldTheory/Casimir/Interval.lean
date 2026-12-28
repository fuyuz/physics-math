module

public import PhysicsMath.Mathematics.ExponentialSeriesAsymptotics
public import PhysicsMath.QuantumFieldTheory.Casimir.Modes

/-!
# The Casimir effect in one space dimension

A massless field on a line that vanishes at walls (`ħ = c = 1`). The vacuum energy of an
interval is the sum of the zero-point energies `ω/2` of its modes. It diverges; with the factor
`e^{-εω}` it is finite, and it behaves like `a/(2πε²) - π/(24a)` as `ε → 0⁺`. For a box `[0, L]`
with a wall at `a` the divergent terms cancel in `E(a) + E(L - a) - E(L)`, and a finite
attraction remains.

## Physical assumptions
- Each mode of frequency `ω` contributes the ground state energy `ω/2` of a harmonic oscillator.
- Ideal walls (Dirichlet condition at all frequencies), removed from the sum by the exponential
  cutoff `e^{-εω}`.

## Main definitions
- `intervalEnergy ε a`

## Main results
- `tendsto_intervalEnergy_sub`
- `tendsto_intervalEnergy_box`
- `tendsto_intervalBoxEnergy_atTop`, `neg_deriv_intervalCasimirEnergy`

## Not covered
Other cutoff functions; walls of real materials.

## References
- H. B. G. Casimir, *On the attraction between two perfectly conducting plates*,
  Proc. K. Ned. Akad. Wet. **51**, 793 (1948)
-/

@[expose] public noncomputable section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.QuantumFieldTheory.Casimir

variable {a L ε : ℝ}

/-- The vacuum energy of the interval `[0, a]` with the cutoff `e^{-εω}`. -/
def intervalEnergy (ε a : ℝ) : ℝ :=
  ∑' ω : dirichletFrequencies a, (ω : ℝ) / 2 * exp (-ε * ω)

private theorem hasSum_intervalEnergy (hε : 0 < ε) (ha : 0 < a) :
    HasSum (fun ω : dirichletFrequencies a => (ω : ℝ) / 2 * exp (-ε * ω))
      (π / (2 * a) * (1 / (2 * (cosh (ε * π / a) - 1)))) := by
  have hinj : Function.Injective fun n : ℕ => π * (n + 1) / a := by
    intro m n h
    rw [div_left_inj₀ ha.ne', mul_right_inj' pi_ne_zero] at h
    exact_mod_cast add_right_cancel h
  have h := (hasSum_mul_exp_neg (x := ε * π / a) (div_pos (mul_pos hε pi_pos) ha)).mul_left
    (π / (2 * a))
  rw [dirichletFrequencies_eq ha, ← (Equiv.ofInjective _ hinj).hasSum_iff]
  refine h.congr_fun fun n => ?_
  have e : -ε * (π * (n + 1) / a) = -(((n : ℝ) + 1) * (ε * π / a)) := by ring
  rw [Function.comp_apply, Equiv.ofInjective_apply, e]
  ring

/-- The regularized energy is a convergent sum. -/
theorem summable_intervalEnergy (hε : 0 < ε) (ha : 0 < a) :
    Summable fun ω : dirichletFrequencies a => (ω : ℝ) / 2 * exp (-ε * ω) :=
  (hasSum_intervalEnergy hε ha).summable

/-- **The regularized vacuum energy** of an interval is `a/(2πε²) - π/(24a) + o(1)`. -/
theorem tendsto_intervalEnergy_sub (ha : 0 < a) :
    Tendsto (fun ε => intervalEnergy ε a - a / (2 * π * ε ^ 2)) (𝓝[>] 0)
      (𝓝 (-(π / (24 * a)))) := by
  have hx : Tendsto (fun ε : ℝ => ε * π / a) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun ε : ℝ => ε * π / a := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (div_pos (mul_pos hε pi_pos) ha).ne'
  have h := (tendsto_inv_two_cosh_sub_one.comp hx).const_mul (π / (2 * a))
  have e : π / (2 * a) * -(1 / 12) = -(π / (24 * a)) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Function.comp_apply, intervalEnergy, (hasSum_intervalEnergy hε ha).tsum_eq, mul_sub]
  congr 1
  have := pi_ne_zero
  have := ha.ne'
  have := hε.ne'
  field_simp

/-- The energy of an interval of length `a` that is left after the cutoff is removed. -/
def intervalCasimirEnergy (a : ℝ) : ℝ := -(π / (24 * a))

/-- **The Casimir energy of a wall at `a` in a box `[0, L]`**: the divergent terms cancel, and
the limit is finite. -/
theorem tendsto_intervalEnergy_box (ha : 0 < a) (haL : a < L) :
    Tendsto (fun ε => intervalEnergy ε a + intervalEnergy ε (L - a) - intervalEnergy ε L)
      (𝓝[>] 0) (𝓝 (intervalCasimirEnergy a + intervalCasimirEnergy (L - a)
        - intervalCasimirEnergy L)) := by
  refine (((tendsto_intervalEnergy_sub ha).add
    (tendsto_intervalEnergy_sub (sub_pos.2 haL))).sub
    (tendsto_intervalEnergy_sub (ha.trans haL))).congr fun ε => ?_
  ring

/-- In a large box only the energy of the small interval depends on the position of the wall. -/
theorem tendsto_intervalBoxEnergy_atTop (a : ℝ) :
    Tendsto (fun L => intervalCasimirEnergy a + intervalCasimirEnergy (L - a)
      - intervalCasimirEnergy L) atTop (𝓝 (intervalCasimirEnergy a)) := by
  have h : Tendsto intervalCasimirEnergy atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.const_mul (-(π / 24)))
    rw [mul_zero] at h
    exact h.congr fun L => by rw [intervalCasimirEnergy]; ring
  have h1 := h.comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id)
  have h2 := (h1.const_add (intervalCasimirEnergy a)).sub h
  rwa [add_zero, sub_zero] at h2

/-- **The force on the wall** is `-π/(24a²)`: the walls attract each other. -/
theorem neg_deriv_intervalCasimirEnergy (ha : a ≠ 0) :
    -deriv intervalCasimirEnergy a = -(π / (24 * a ^ 2)) := by
  have e : intervalCasimirEnergy = fun x => -(π / 24) * x⁻¹ := by
    funext x
    rw [intervalCasimirEnergy]
    ring
  rw [e, ((hasDerivAt_inv ha).const_mul (-(π / 24))).deriv]
  ring

end PhysicsMath.QuantumFieldTheory.Casimir
