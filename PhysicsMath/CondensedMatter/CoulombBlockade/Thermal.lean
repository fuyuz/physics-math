module

public import PhysicsMath.CondensedMatter.CoulombBlockade.Island
public import PhysicsMath.Mathematics.DiscreteGaussianMean

/-!
# The number of electrons of an island at a temperature

In thermal equilibrium the island with the charging energy `E(n) = E_C (n - n_g)²` holds `n`
additional electrons with a probability proportional to `e^{-E(n)/T}` (`k_B = 1`). The mean number
`⟨n⟩` is a smoothed staircase.

## Physical assumptions
- The charging energy of `Island.lean`; the island exchanges electrons with electrodes whose
  potentials enter only through `n_g` (no bias between them).
- Canonical probabilities for the number of electrons. The energies of the single electron states
  are neglected (a metallic island with a dense spectrum).

## Main results
- `thermalNumber_add_one`: `⟨n⟩(n_g + 1) = ⟨n⟩(n_g) + 1`; `thermalNumber_neg`: it is odd
- `monotone_thermalNumber`
- `thermalNumber_intCast`, `thermalNumber_add_half`: `⟨n⟩ = n_g` for integer and half-integer `n_g`
- `tendsto_thermalNumber_zero_temperature`: for `T → 0` it tends to the integer nearest to `n_g`

## References
- D. V. Averin, K. K. Likharev, *Coulomb blockade of single-electron tunneling, and coherent
  oscillations in small tunnel junctions*, J. Low Temp. Phys. **62**, 345 (1986), doi
  10.1007/BF00683469
- C. W. J. Beenakker, *Theory of Coulomb-blockade oscillations in the conductance of a quantum dot*,
  Phys. Rev. B **44**, 1646 (1991), doi 10.1103/PhysRevB.44.1646
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.CoulombBlockade

variable {EC T ng : ℝ}

/-- The mean number of additional electrons at the temperature `T`,
`∑ n e^{-E(n)/T} / ∑ e^{-E(n)/T}`. -/
noncomputable def thermalNumber (EC T ng : ℝ) : ℝ :=
  (∑' n : ℤ, n * exp (-chargingEnergy EC ng n / T)) / ∑' n : ℤ, exp (-chargingEnergy EC ng n / T)

/-- The Boltzmann factors can be summed. -/
theorem summable_boltzmann_chargingEnergy (hEC : 0 < EC) (hT : 0 < T) (ng : ℝ) :
    Summable (fun n : ℤ => exp (-chargingEnergy EC ng n / T)) ∧
      Summable fun n : ℤ => n * exp (-chargingEnergy EC ng n / T) := by
  have h : ∀ n : ℤ, exp (-chargingEnergy EC ng n / T) = discreteGaussianWeight (EC / T) ng n :=
    fun n => by
      rw [chargingEnergy, discreteGaussianWeight]
      congr 1
      ring
  simp only [h]
  exact ⟨summable_discreteGaussianWeight (div_pos hEC hT) ng,
    summable_int_mul_discreteGaussianWeight (div_pos hEC hT) ng⟩

theorem thermalNumber_eq (EC T ng : ℝ) :
    thermalNumber EC T ng = discreteGaussianMean (EC / T) ng := by
  have h : ∀ n : ℤ, exp (-chargingEnergy EC ng n / T) = discreteGaussianWeight (EC / T) ng n :=
    fun n => by
      rw [chargingEnergy, discreteGaussianWeight]
      congr 1
      ring
  simp only [thermalNumber, discreteGaussianMean, h]

/-- **One more unit of gate charge is one more electron.** -/
theorem thermalNumber_add_one (hEC : 0 < EC) (hT : 0 < T) (ng : ℝ) :
    thermalNumber EC T (ng + 1) = thermalNumber EC T ng + 1 := by
  simp only [thermalNumber_eq, discreteGaussianMean_add_one (div_pos hEC hT)]

theorem thermalNumber_neg (EC T ng : ℝ) : thermalNumber EC T (-ng) = -thermalNumber EC T ng := by
  simp only [thermalNumber_eq, discreteGaussianMean_neg]

/-- The mean number grows with the gate charge. -/
theorem monotone_thermalNumber (hEC : 0 < EC) (hT : 0 < T) : Monotone (thermalNumber EC T) := by
  have h : thermalNumber EC T = discreteGaussianMean (EC / T) := funext (thermalNumber_eq EC T)
  rw [h]
  exact monotone_discreteGaussianMean (div_pos hEC hT)

theorem thermalNumber_intCast (hEC : 0 < EC) (hT : 0 < T) (k : ℤ) : thermalNumber EC T k = k := by
  rw [thermalNumber_eq, discreteGaussianMean_intCast (div_pos hEC hT)]

theorem thermalNumber_add_half (hEC : 0 < EC) (hT : 0 < T) (k : ℤ) :
    thermalNumber EC T (k + 1 / 2) = k + 1 / 2 := by
  rw [thermalNumber_eq, discreteGaussianMean_add_half (div_pos hEC hT)]

/-- **The staircase at zero temperature**: away from the half-integers the mean number tends to
the number of lowest energy. -/
theorem tendsto_thermalNumber_zero_temperature (hEC : 0 < EC) (hng : |ng - round ng| < 1 / 2) :
    Tendsto (fun T => thermalNumber EC T ng) (𝓝[>] 0) (𝓝 (round ng)) := by
  have h : Tendsto (fun T : ℝ => EC / T) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hEC tendsto_inv_nhdsGT_zero
  simpa only [thermalNumber_eq, Function.comp_def] using
    (tendsto_discreteGaussianMean_atTop hng).comp h

end PhysicsMath.CondensedMatter.CoulombBlockade
