module

public import Mathlib.Analysis.Complex.Trigonometric
public import PhysicsMath.Mathematics.TorusTranslation

/-!
# Uncoupled oscillators: time averages without exploring the energy surface

`d` uncoupled harmonic oscillators with frequencies `ω i` move on a torus of phases,
`θ ↦ θ + tω`. If there is no integer relation between the frequencies, the time average of every
continuous function of the phases tends to its mean, for **every** initial state (Weyl).
Nevertheless the motion does not explore the energy surface for `d ≥ 2`, because the energy of
every single oscillator is conserved.

## Physical assumptions
The oscillators are uncoupled and harmonic; time is continuous. The state of the oscillator `i` is
the complex amplitude `z i`, which turns with the frequency `ω i` (cycles per unit time):
`z i(t) = e^{2πi ω i t} z i(0)`, the solution of `z' = 2πi ω z`. Its energy is proportional to
`‖z i‖²`; with the units chosen such that the factor is `ω i`, the total energy is
`∑ ω i ‖z i‖²`.

## Main definitions
- `phaseFlow`: the motion of the phases
- `oscillatorMotion`: the motion of the amplitudes

## Main results
- `tendsto_timeAverage_phaseFlow`: time averages are averages over the torus
- `norm_oscillatorMotion`: every single energy is conserved
- `exists_energy_eq_forall_le_dist`: states of equal energy that are never approached

## References
- J. v. Neumann, *Proof of the quasi-ergodic hypothesis*, Proc. Natl. Acad. Sci. **18**, 70 (1932)
-/

@[expose] public section

open MeasureTheory Filter UnitAddTorus PhysicsMath.Mathematics
open scoped Topology Real

namespace PhysicsMath.StatisticalMechanics.Irreversibility

variable {d : Type*} [Fintype d]

/-- The motion of the phases of uncoupled oscillators with frequencies `ω`. -/
noncomputable def phaseFlow (ω : d → ℝ) (t : ℝ) (θ : UnitAddTorus d) : UnitAddTorus d :=
  θ + fun i => ((t * ω i : ℝ) : UnitAddCircle)

/-- **Time averages are averages over the torus**, for every initial state, if the frequencies
have no integer relation. -/
theorem tendsto_timeAverage_phaseFlow {ω : d → ℝ}
    (hω : ∀ n : d → ℤ, n ≠ 0 → ∑ i, (n i : ℝ) * ω i ≠ 0) (f : C(UnitAddTorus d, ℂ))
    (θ : UnitAddTorus d) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t, f (phaseFlow ω s θ))
      atTop (𝓝 (∫ x, f x)) :=
  tendsto_average_torus_translation hω f θ

/-- The motion of the complex amplitudes of the oscillators. -/
noncomputable def oscillatorMotion (ω : d → ℝ) (z : d → ℂ) (t : ℝ) (i : d) : ℂ :=
  Complex.exp ((2 * π * ω i * t : ℝ) * Complex.I) * z i

omit [Fintype d] in
/-- The amplitudes solve the equation of motion `z' = 2πi ω z`. -/
theorem hasDerivAt_oscillatorMotion (ω : d → ℝ) (z : d → ℂ) (t : ℝ) (i : d) :
    HasDerivAt (fun s => oscillatorMotion ω z s i)
      (2 * π * ω i * Complex.I * oscillatorMotion ω z t i) t := by
  have h : HasDerivAt (fun s : ℝ => ((2 * π * ω i * s : ℝ) : ℂ) * Complex.I)
      (((2 * π * ω i : ℝ) : ℂ) * Complex.I) t := by
    have := (((hasDerivAt_id t).const_mul (2 * π * ω i)).ofReal_comp).mul_const Complex.I
    rwa [mul_one] at this
  refine (h.cexp.mul_const (z i)).congr_deriv ?_
  rw [oscillatorMotion]
  push_cast
  ring

omit [Fintype d] in
/-- **The energy of every single oscillator is conserved.** -/
theorem norm_oscillatorMotion (ω : d → ℝ) (z : d → ℂ) (t : ℝ) (i : d) :
    ‖oscillatorMotion ω z t i‖ = ‖z i‖ := by
  rw [oscillatorMotion, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **The motion does not explore the energy surface**: for two or more oscillators and every
positive energy there are two states of that energy such that the orbit of the first stays away
from the second. -/
theorem exists_energy_eq_forall_le_dist {ω : d → ℝ} {i j : d} (hi : 0 < ω i) (hj : 0 < ω j)
    (hij : i ≠ j) {En : ℝ} (hE : 0 < En) :
    ∃ z w : d → ℂ, ∑ k, ω k * ‖z k‖ ^ 2 = En ∧ ∑ k, ω k * ‖w k‖ ^ 2 = En
      ∧ ∃ δ > 0, ∀ t, δ ≤ dist (oscillatorMotion ω z t) w := by
  classical
  -- all the energy in one oscillator
  set one : d → d → ℂ := fun k => Pi.single k (√(En / ω k) : ℂ) with hone
  have hnorm : ∀ k, ‖one k k‖ = √(En / ω k) := by
    intro k
    simp only [hone, Pi.single_eq_same]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have henergy : ∀ k, 0 < ω k → ∑ l, ω l * ‖one k l‖ ^ 2 = En := by
    intro k hk
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [hone, hl]) (by simp), hnorm,
      Real.sq_sqrt (div_pos hE hk).le, mul_div_cancel₀ _ hk.ne']
  refine ⟨one i, one j, henergy i hi, henergy j hj, √(En / ω j), Real.sqrt_pos.2 (div_pos hE hj),
    fun t => ?_⟩
  refine le_trans (le_of_eq ?_) (dist_le_pi_dist _ _ j)
  have h0 : oscillatorMotion ω (one i) t j = 0 := by
    simp only [oscillatorMotion, hone, Pi.single_eq_of_ne hij.symm, mul_zero]
  rw [h0, dist_zero_left, hnorm]

end PhysicsMath.StatisticalMechanics.Irreversibility
