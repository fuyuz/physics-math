module

public import PhysicsMath.ParticlePhysics.FlavourMixing.Probability
public import PhysicsMath.QuantumMechanics.Foundations.NormConservation
public import PhysicsMath.QuantumMechanics.Information.Examples.OrthogonalStates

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
- `abs_energy_sub_le`, `abs_phase_sub_le`: the ultrarelativistic limit with an error bound

## References
- Z. Maki, M. Nakagawa, S. Sakata, *Remarks on the unified model of elementary particles*,
  Prog. Theor. Phys. 28, 870 (1962)
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate InnerProductSpace

namespace PhysicsMath.ParticlePhysics.FlavourMixing

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.Information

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
    ⟪m i, ψ t⟫_ℂ = exp (-(I * (E i * t / ħ : ℝ))) * ⟪m i, ψ 0⟫_ℂ := by
  have hħ : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hbar_pos.ne'
  set f : ℝ → ℂ := fun s => exp (I * (E i / ħ : ℝ) * s) * ⟪m i, ψ s⟫_ℂ with hf
  have hd : ∀ s, HasDerivAt f 0 s := by
    intro s
    have hc : HasDerivAt (fun r => ⟪m i, ψ r⟫_ℂ) ⟪m i, deriv ψ s⟫_ℂ s := by
      simpa only [inner_zero_left, add_zero] using
        (hasDerivAt_const s (m i)).inner ℂ (h.differentiable s).hasDerivAt
    have hs : (I * ħ) * ⟪m i, deriv ψ s⟫_ℂ = E i * ⟪m i, ψ s⟫_ℂ := by
      have hsymm : ⟪m i, (Ham : H →L[ℂ] H) (ψ s)⟫_ℂ = ⟪(Ham : H →L[ℂ] H) (m i), ψ s⟫_ℂ :=
        (Ham.2.isSymmetric (m i) (ψ s)).symm
      rw [← inner_smul_right, h.schrodinger s, hsymm, hE, inner_smul_left, conj_ofReal]
    have he : HasDerivAt (fun r : ℝ => exp (I * (E i / ħ : ℝ) * r))
        (exp (I * (E i / ħ : ℝ) * s) * (I * (E i / ħ : ℝ))) s := by
      have hlin := ((hasDerivAt_id s).ofReal_comp).const_mul (I * (E i / ħ : ℝ))
      simpa only [id_eq, ofReal_one, mul_one] using hlin.cexp
    refine (he.mul hc).congr_deriv ?_
    have hz : I * (E i / ħ : ℝ) * ⟪m i, ψ s⟫_ℂ + ⟪m i, deriv ψ s⟫_ℂ = 0 := by
      rw [ofReal_div]
      field_simp
      linear_combination (-I) * hs + (ħ : ℂ) * ⟪m i, deriv ψ s⟫_ℂ * I_sq
    linear_combination exp (I * (E i / ħ : ℝ) * s) * hz
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [hf, ofReal_zero, mul_zero, exp_zero, one_mul] at hconst
  rw [← hconst, ← mul_assoc, ← exp_add]
  have hzero : -(I * (E i * t / ħ : ℝ)) + I * (E i / ħ : ℝ) * t = 0 := by
    push_cast
    ring
  rw [hzero, exp_zero, one_mul]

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
    (hp : IsBornDistribution (basisMeasurement (flavourBasis m hU)) χ p) (β : ι) :
    p β = probability U (fun i => E i * t / ħ) α β := by
  rw [hp.born β, hχ]
  change ‖InnerProductSpace.rankOne ℂ (flavourBasis m hU β) (flavourBasis m hU β) (ψ t)‖ ^ 2 = _
  rw [InnerProductSpace.rankOne_apply, norm_smul, (flavourBasis m hU).norm_eq_one, mul_one,
    flavourBasis_apply, inner_flavourState_evolution h hE h0, probability, normSq_eq_norm_sq]

omit [DecidableEq ι] [FiniteDimensional ℂ H] in
/-- The Schrödinger equation has this solution: the hypotheses can be satisfied. -/
theorem isSchrodingerEvolution_flavour (hħ : 0 < ħ)
    (hE : ∀ i, (Ham : H →L[ℂ] H) (m i) = (E i : ℂ) • m i) (U : Matrix ι ι ℂ) (α : ι) :
    IsSchrodingerEvolution ħ Ham
      (fun t => ∑ i, (exp (-(I * (E i * t / ħ : ℝ))) * conj (U α i)) • m i) := by
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => ∑ i, (exp (-(I * (E i * t / ħ : ℝ))) * conj (U α i)) • m i)
      (∑ i, (exp (-(I * (E i * t / ħ : ℝ))) * -(I * (E i / ħ : ℝ)) * conj (U α i)) • m i)
      t := by
    intro t
    refine HasDerivAt.fun_sum fun i _ => (HasDerivAt.mul_const ?_ _).smul_const _
    have hfun : (fun s : ℝ => exp (-(I * (E i * s / ħ : ℝ))))
        = fun s : ℝ => exp (-(I * (E i / ħ : ℝ)) * s) := by
      funext s
      congr 1
      push_cast
      ring
    have he : -(I * (E i * t / ħ : ℝ)) = -(I * (E i / ħ : ℝ)) * t := by
      push_cast
      ring
    rw [hfun, he]
    have hlin := ((hasDerivAt_id t).ofReal_comp).const_mul (-(I * (E i / ħ : ℝ)))
    simpa only [id_eq, ofReal_one, mul_one] using hlin.cexp
  refine ⟨hħ, fun t => (hd t).differentiableAt, fun t => ?_⟩
  rw [(hd t).deriv, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hE, smul_smul, smul_smul]
  congr 1
  have hI : I * ħ * -(I * (E i / ħ : ℝ)) = E i := by
    rw [ofReal_div]
    field_simp
    rw [I_sq, neg_one_mul, neg_neg]
  linear_combination (exp (-(I * (E i * t / ħ : ℝ))) * conj (U α i)) * hI

/-! ### The ultrarelativistic limit -/

/-- `√(p² + m²)` differs from `p + m²/(2p)` by at most `m⁴/(8p³)`, and is not larger. -/
theorem energy_sub_bounds {p : ℝ} (hp : 0 < p) (mass : ℝ) :
    -(mass ^ 4 / (8 * p ^ 3)) ≤ √(p ^ 2 + mass ^ 2) - (p + mass ^ 2 / (2 * p)) ∧
      √(p ^ 2 + mass ^ 2) - (p + mass ^ 2 / (2 * p)) ≤ 0 := by
  set e := √(p ^ 2 + mass ^ 2) with he
  have hsq : e ^ 2 = p ^ 2 + mass ^ 2 := Real.sq_sqrt (by positivity)
  have hpe : p ≤ e := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg mass))
  have hm : mass ^ 2 = (e - p) * (e + p) := by linear_combination -hsq
  have key : e - (p + mass ^ 2 / (2 * p)) = -((e - p) ^ 2 / (2 * p)) := by
    rw [hm]
    field_simp
    ring
  have h4 : mass ^ 4 = (e - p) ^ 2 * (e + p) ^ 2 := by
    rw [← mul_pow, ← hm, ← pow_mul]
  rw [key]
  refine ⟨?_, neg_nonpos.2 (by positivity)⟩
  have h8 : (8 : ℝ) * p ^ 3 = 2 * p * (2 * p) ^ 2 := by ring
  rw [neg_le_neg_iff, h4, h8, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsum : (2 * p) ^ 2 ≤ (e + p) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have := mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (sq_nonneg (e - p)) (by positivity : (0 : ℝ) ≤ 2 * p))
  linear_combination this

/-- **The phase difference** of two mass states is `(m_i² - m_j²) t/(2 p ħ)` up to an error of
at most `max(m_i⁴, m_j⁴) t/(8 p³ ħ)`. -/
theorem abs_phase_sub_le {p t ħ : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (hħ : 0 < ħ) (m₁ m₂ : ℝ) :
    |(√(p ^ 2 + m₁ ^ 2) * t / ħ - √(p ^ 2 + m₂ ^ 2) * t / ħ)
        - (m₁ ^ 2 - m₂ ^ 2) * t / (2 * p * ħ)|
      ≤ max (m₁ ^ 4) (m₂ ^ 4) * t / (8 * p ^ 3 * ħ) := by
  have h1 := energy_sub_bounds hp m₁
  have h2 := energy_sub_bounds hp m₂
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
