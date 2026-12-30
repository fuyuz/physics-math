module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ElectronScattering

/-!
# The elastic scattering of an electron on a parton

An electron scatters elastically on a particle without mass and of charge `e_q` (in units of `e`)
by the exchange of one photon, at the squared centre of momentum energy `s`. With `Q²` the negative
square of the momentum transferred, the rates are

`dσ/dQ² = (2πα² e_q²/Q⁴) (1 + (1 - y)²)` for a parton of spin ½,
`dσ/dQ² = (4πα² e_q²/Q⁴) (1 - y)` for a parton of spin 0, `y = Q²/s`.

The cross sections follow in `PartonCrossSection.lean`.

## Physical assumptions
The free Dirac equation; the exchange of one photon (input): for spin ½ the amplitude
`(e² e_q/t) [ū(k') γ^α u(k)] [ū(P') γ_α u(P)]`, for spin 0 the amplitude
`(e² e_q/t) ū(k') (P̸ + P̸') u(k)`, `t = (k - k')²`. The mass of the electron is neglected.

## Main definitions
- `diracPartonRate`, `scalarPartonRate`: `dσ/dQ²`

## Main results
- `sum_diracPartonAmplitude`, `sum_scalarPartonAmplitude`: the sums over the spins
- `sum_normSq_slashCurrent`: the square of a current `ū' K̸ u`

## References
- J. D. Bjorken, E. A. Paschos, *Inelastic Electron-Proton and γ-Proton Scattering and the
  Structure of the Nucleon*, Phys. Rev. 185, 1975 (1969)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open Matrix Complex MeasureTheory Set Filter Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Topology RealInnerProductSpace ComplexConjugate

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ}

/-- `dσ/dQ²` of an electron on a parton of spin ½ and charge `eq` at the squared energy `s`. -/
noncomputable def diracPartonRate (α eq s Q2 : ℝ) : ℝ :=
  2 * π * α ^ 2 * eq ^ 2 / Q2 ^ 2 * (1 + (1 - Q2 / s) ^ 2)

/-- `dσ/dQ²` of an electron on a parton of spin 0 and charge `eq` at the squared energy `s`. -/
noncomputable def scalarPartonRate (α eq s Q2 : ℝ) : ℝ :=
  4 * π * α ^ 2 * eq ^ 2 / Q2 ^ 2 * (1 - Q2 / s)

/-! ### The sums over the spins -/

/-- **Spin ½**: `¼ ∑ |amplitude|² = 2 e⁴ e_q² (s² + u²)/t²`. The momenta are those of the electron
before and after, `k₁`, `k₃`, and of the parton before and after, `k₂`, `k₄`. -/
theorem sum_diracPartonAmplitude (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (e eq : ℝ)
    {k₁ k₂ k₃ k₄ : Momentum} {s t u : ℝ}
    (h12 : minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₂) = s / 2)
    (h34 : minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₄) = s / 2)
    (h14 : minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₄) = -u / 2)
    (h23 : minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₂) = -u / 2)
    {u₁ u₂ u₃ u₄ : Fin 2 → m → ℂ} (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k₁) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 k₂) u₂)
    (h₃ : IsSpinorPair γ 0 (fourMomentum 0 k₃) u₃)
    (h₄ : IsSpinorPair γ 0 (fourMomentum 0 k₄) u₄) :
    4⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d,
        normSq (photonAmplitude γ (e ^ 2 * eq / t) (u₃ c) (u₁ a) (u₄ d) (u₂ b))
      = 2 * e ^ 4 * eq ^ 2 * (s ^ 2 + u ^ 2) / t ^ 2 := by
  have e0 : ∀ x y z w : m → ℂ, photonAmplitude γ (e ^ 2 * eq / t) x y z w
      = exchangeAmplitude γ (e ^ 2 * eq / t) 0 y w x z := by
    intro x y z w
    simp [exchangeAmplitude, photonAmplitude]
  simp only [e0]
  rw [sum_normSq_exchangeAmplitude h hcard _ _ h₁ h₂ h₃ h₄, h12, h34, h14, h23]
  ring

/-- **The square of a current `ū' K̸ u`**, summed over both spins:
`4 (2 (K·k)(K·k') - K² (k·k'))`. -/
theorem sum_normSq_slashCurrent (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (K : FourVector) {k k' : Momentum} {u u' : Fin 2 → m → ℂ}
    (hu : IsSpinorPair γ 0 (fourMomentum 0 k) u)
    (hu' : IsSpinorPair γ 0 (fourMomentum 0 k') u') :
    ∑ a, ∑ c, normSq (diracBar γ (u' c) (slash γ K) (u a))
      = 4 * (2 * minkowski K (fourMomentum 0 k) * minkowski K (fourMomentum 0 k')
        - minkowski K K * minkowski (fourMomentum 0 k) (fourMomentum 0 k')) := by
  have hK : diracAdjoint γ (slash γ K) = slash γ K := by
    rw [diracAdjoint, conjTranspose_slash h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      h.gamma_zero_mul_self, Matrix.one_mul, Matrix.mul_assoc, h.gamma_zero_mul_self,
      Matrix.mul_one]
  apply ofReal_injective
  rw [Finset.sum_comm]
  simp only [ofReal_sum, ← mul_conj]
  rw [sum_diracBar_mul_star h, hK, spinSum_massless h hcard hu, spinSum_massless h hcard hu',
    trace_four_slash h.toIsClifford hcard]
  congr 1
  rw [minkowski_comm (fourMomentum 0 k) K]
  ring

/-- **Spin 0**: the average over the spins of the electron is `-4 e⁴ e_q² s u/t²`. -/
theorem sum_scalarPartonAmplitude (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (e eq : ℝ)
    {k k' P P' : Momentum} {s t u : ℝ} (hstu : s + t + u = 0)
    (h12 : minkowski (fourMomentum 0 k) (fourMomentum 0 P) = s / 2)
    (h34 : minkowski (fourMomentum 0 k') (fourMomentum 0 P') = s / 2)
    (h14 : minkowski (fourMomentum 0 k) (fourMomentum 0 P') = -u / 2)
    (h23 : minkowski (fourMomentum 0 k') (fourMomentum 0 P) = -u / 2)
    (hPP : minkowski (fourMomentum 0 P) (fourMomentum 0 P') = -t / 2)
    (hkk : minkowski (fourMomentum 0 k) (fourMomentum 0 k') = -t / 2)
    {u₁ u₃ : Fin 2 → m → ℂ} (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k) u₁)
    (h₃ : IsSpinorPair γ 0 (fourMomentum 0 k') u₃) :
    2⁻¹ * ∑ a, ∑ c, normSq ((e ^ 2 * eq / t : ℝ)
        * diracBar γ (u₃ c) (slash γ (fourMomentum 0 P + fourMomentum 0 P')) (u₁ a))
      = -4 * e ^ 4 * eq ^ 2 * (s * u) / t ^ 2 := by
  simp only [normSq_mul, normSq_ofReal, ← Finset.mul_sum]
  rw [sum_normSq_slashCurrent h hcard _ h₁ h₃]
  have self : ∀ x : Momentum, minkowski (fourMomentum 0 x) (fourMomentum 0 x) = 0 := fun x => by
    rw [minkowski_fourMomentum_self, zero_pow two_ne_zero]
  have e1 : minkowski (fourMomentum 0 P + fourMomentum 0 P') (fourMomentum 0 k)
      = (s - u) / 2 := by
    rw [map_add, LinearMap.add_apply, minkowski_comm (fourMomentum 0 P),
      minkowski_comm (fourMomentum 0 P'), h12, h14]
    ring
  have e2 : minkowski (fourMomentum 0 P + fourMomentum 0 P') (fourMomentum 0 k')
      = (s - u) / 2 := by
    rw [map_add, LinearMap.add_apply, minkowski_comm (fourMomentum 0 P),
      minkowski_comm (fourMomentum 0 P'), h23, h34]
    ring
  have e3 : minkowski (fourMomentum 0 P + fourMomentum 0 P')
      (fourMomentum 0 P + fourMomentum 0 P') = -t := by
    simp only [map_add, LinearMap.add_apply, self,
      minkowski_comm (fourMomentum 0 P') (fourMomentum 0 P), hPP]
    ring
  rw [e1, e2, e3, hkk]
  have ht : t = -(s + u) := by linear_combination hstu
  rcases eq_or_ne t 0 with h0 | h0
  · simp [h0]
  field_simp
  rw [ht]
  ring

end PhysicsMath.ParticlePhysics.Partons
