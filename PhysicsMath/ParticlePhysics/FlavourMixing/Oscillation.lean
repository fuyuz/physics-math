module

public import PhysicsMath.Mathematics.SqrtExpansion
public import PhysicsMath.ParticlePhysics.FlavourMixing.Probability
public import PhysicsMath.QuantumMechanics.Foundations.BasisMeasurement
public import PhysicsMath.QuantumMechanics.Foundations.Eigenvectors
public import PhysicsMath.QuantumMechanics.Foundations.NormConservation

/-!
# Neutrino oscillations

The states `ν_i` of definite mass form an orthonormal basis of eigenstates of the Hamiltonian with
energies `E_i`. A neutrino is produced and detected in a state of definite flavour,
`ν_α = ∑_i U*_αi ν_i`, with a unitary matrix `U`. The Schrödinger equation and the Born rule give
the probability `|∑_i U*_αi U_βi e^{-i E_i t/ħ}|²` to detect the flavour `β`. For the momentum `p`
and `E_i = √(p² + m_i²)` the phases are `m_i² t/(2 p ħ)` up to a common phase and a bounded error
(units with `c = 1`).

## Physical assumptions
The postulates of quantum mechanics (`IsSchrodingerEvolution`, `IsBornDistribution`).

That the states of definite flavour are superpositions of states of definite mass with the same
momentum is the description of the system, an input. The wave packets of the particles are not
described.

## Main results
- `flavourBasis`: the flavour states form an orthonormal basis
- `inner_massState_evolution`: each mass state only changes its phase
- `born_eq_probability`: the oscillation probability
- `isSchrodingerEvolution_flavour`: the solution exists
- `abs_phase_sub_le`: the ultrarelativistic limit with an error bound

## References
- Z. Maki, M. Nakagawa, S. Sakata, *Remarks on the unified model of elementary particles*,
  Prog. Theor. Phys. 28, 870 (1962)
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate InnerProductSpace

namespace PhysicsMath.ParticlePhysics.FlavourMixing

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}

/-- The state `ν_α = ∑_i U*_αi ν_i` of flavour `α`, for the states `m i` of definite mass. -/
noncomputable def flavourState (m : OrthonormalBasis ι ℂ H) (U : Matrix ι ι ℂ) (α : ι) : H :=
  ∑ i, conj (U α i) • m i

omit [DecidableEq ι] in
theorem inner_massState_flavourState (m : OrthonormalBasis ι ℂ H) (α i : ι) :
    ⟪m i, flavourState m U α⟫_ℂ = conj (U α i) :=
  m.orthonormal.inner_right_fintype _ i

theorem orthonormal_flavourState (m : OrthonormalBasis ι ℂ H) (hU : U ∈ unitaryGroup ι ℂ) :
    Orthonormal ℂ (flavourState m U) := by
  rw [orthonormal_iff_ite]
  intro α β
  rw [flavourState, sum_inner, ← sum_row_mul_conj hU α β]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, conj_conj, inner_massState_flavourState]

variable [FiniteDimensional ℂ H]

/-- The flavour states form an orthonormal basis. -/
noncomputable def flavourBasis (m : OrthonormalBasis ι ℂ H) (hU : U ∈ unitaryGroup ι ℂ) :
    OrthonormalBasis ι ℂ H :=
  OrthonormalBasis.mk (orthonormal_flavourState m hU)
    ((orthonormal_flavourState m hU).linearIndependent.span_eq_top_of_card_eq_finrank'
      (Module.finrank_eq_card_basis m.toBasis).symm).ge

theorem flavourBasis_apply (m : OrthonormalBasis ι ℂ H) (hU : U ∈ unitaryGroup ι ℂ) (α : ι) :
    flavourBasis m hU α = flavourState m U α := by
  rw [flavourBasis, OrthonormalBasis.coe_mk]

variable [CompleteSpace H] {ħ : ℝ} {Ham : Observable H} {ψ : ℝ → H} {m : OrthonormalBasis ι ℂ H}
  {E : ι → ℝ}

omit [DecidableEq ι] [FiniteDimensional ℂ H] in
/-- **Each mass state only changes its phase**: `⟪ν_i, ψ t⟫ = e^{-i E_i t/ħ} ⟪ν_i, ψ 0⟫`. -/
theorem inner_massState_evolution (h : IsSchrodingerEvolution ħ Ham ψ)
    (hE : ∀ i, (Ham : H →L[ℂ] H) (m i) = (E i : ℂ) • m i) (i : ι) (t : ℝ) :
    ⟪m i, ψ t⟫_ℂ = exp (-(I * (E i * t / ħ : ℝ))) * ⟪m i, ψ 0⟫_ℂ :=
  h.inner_eigenvector (hE i) t

omit [DecidableEq ι] [FiniteDimensional ℂ H] in
/-- The amplitude to find the flavour `β` at time `t`. -/
theorem inner_flavourState_evolution (h : IsSchrodingerEvolution ħ Ham ψ)
    (hE : ∀ i, (Ham : H →L[ℂ] H) (m i) = (E i : ℂ) • m i) {α : ι}
    (h0 : ψ 0 = flavourState m U α) (β : ι) (t : ℝ) :
    ⟪flavourState m U β, ψ t⟫_ℂ = amplitude U (fun i => E i * t / ħ) α β := by
  rw [flavourState, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, conj_conj, inner_massState_evolution h hE, h0,
    inner_massState_flavourState]
  ring

/-- **Neutrino oscillations**: a neutrino produced with the flavour `α` is detected at time `t`
with the flavour `β` with the probability `|∑_i U*_αi U_βi e^{-i E_i t/ħ}|²`. -/
theorem born_eq_probability (h : IsSchrodingerEvolution ħ Ham ψ)
    (hE : ∀ i, (Ham : H →L[ℂ] H) (m i) = (E i : ℂ) • m i) (hU : U ∈ unitaryGroup ι ℂ) {α : ι}
    (h0 : ψ 0 = flavourState m U α) {t : ℝ} {χ : State H} (hχ : χ.vec = ψ t) {p : ι → ℝ}
    (hp : IsBornDistribution (ProjectiveMeasurement.ofBasis (flavourBasis m hU)) χ p) (β : ι) :
    p β = probability U (fun i => E i * t / ħ) α β := by
  rw [hp.born β, hχ, ProjectiveMeasurement.norm_sq_ofBasis_proj, flavourBasis_apply,
    inner_flavourState_evolution h hE h0, probability, normSq_eq_norm_sq]

omit [DecidableEq ι] [FiniteDimensional ℂ H] in
/-- The Schrödinger equation has this solution: the hypotheses can be satisfied. -/
theorem isSchrodingerEvolution_flavour (hħ : 0 < ħ)
    (hE : ∀ i, (Ham : H →L[ℂ] H) (m i) = (E i : ℂ) • m i) (U : Matrix ι ι ℂ) (α : ι) :
    IsSchrodingerEvolution ħ Ham
      (fun t => ∑ i, (exp (-(I * (E i * t / ħ : ℝ))) * conj (U α i)) • m i) :=
  isSchrodingerEvolution_sum_eigenvectors hħ hE fun i => conj (U α i)

/-! ### The ultrarelativistic limit -/

/-- **The phase difference** of two mass states is `(m_i² - m_j²) t/(2 p ħ)` up to an error of
at most `max(m_i⁴, m_j⁴) t/(8 p³ ħ)`. -/
theorem abs_phase_sub_le {p t ħ : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (hħ : 0 < ħ) (m₁ m₂ : ℝ) :
    |(√(p ^ 2 + m₁ ^ 2) * t / ħ - √(p ^ 2 + m₂ ^ 2) * t / ħ)
        - (m₁ ^ 2 - m₂ ^ 2) * t / (2 * p * ħ)|
      ≤ max (m₁ ^ 4) (m₂ ^ 4) * t / (8 * p ^ 3 * ħ) := by
  have h1 := sqrt_sq_add_sq_sub_bounds hp m₁
  have h2 := sqrt_sq_add_sq_sub_bounds hp m₂
  set d₁ := √(p ^ 2 + m₁ ^ 2) - (p + m₁ ^ 2 / (2 * p)) with hd₁
  set d₂ := √(p ^ 2 + m₂ ^ 2) - (p + m₂ ^ 2 / (2 * p)) with hd₂
  have key : (√(p ^ 2 + m₁ ^ 2) * t / ħ - √(p ^ 2 + m₂ ^ 2) * t / ħ)
      - (m₁ ^ 2 - m₂ ^ 2) * t / (2 * p * ħ) = (d₁ - d₂) * (t / ħ) := by
    rw [hd₁, hd₂]
    field_simp
    ring
  have hb : max (m₁ ^ 4) (m₂ ^ 4) * t / (8 * p ^ 3 * ħ)
      = max (m₁ ^ 4) (m₂ ^ 4) / (8 * p ^ 3) * (t / ħ) := by
    field_simp
  rw [key, hb, abs_mul, abs_of_nonneg (div_nonneg ht hħ.le)]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg ht hħ.le)
  have hm₁ : m₁ ^ 4 / (8 * p ^ 3) ≤ max (m₁ ^ 4) (m₂ ^ 4) / (8 * p ^ 3) :=
    div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hm₂ : m₂ ^ 4 / (8 * p ^ 3) ≤ max (m₁ ^ 4) (m₂ ^ 4) / (8 * p ^ 3) :=
    div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end PhysicsMath.ParticlePhysics.FlavourMixing
