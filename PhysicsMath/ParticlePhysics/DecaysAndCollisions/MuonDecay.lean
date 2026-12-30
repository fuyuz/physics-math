module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Kinematics
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.VMinusA

/-!
# The amplitude of the decay of the muon, `μ⁻ → e⁻ ν̄_e ν_μ`

Fermi's coupling of two `V - A` currents gives the amplitude

`(G/√2) [ū(k) γ^α (1-γ⁵) u(p)] [ū(q) γ_α (1-γ⁵) v(k')]`,

where `p` is the momentum of the muon, `q` that of the electron, `k` of the neutrino `ν_μ` and
`k'` of the antineutrino `ν̄_e`. The sum of its square over all spins is `128 G² (p·k')(q·k)`,
also for a massive electron. For a muon at rest it depends on the energies of the final particles
only.

## Physical assumptions
The free Dirac equation for the four particles, of which the neutrinos have no mass. The
amplitude `muonAmplitude`, Fermi's `V - A` coupling, is an input; the normalization of the states
and the average over the spin of the muon belong to the golden rule (`Postulates.lean`).

## Main definitions
- `muonAmplitude`, `muonSquare`

## Main results
- `sum_normSq_muonAmplitude`: **`∑ |amplitude|² = 128 G² (p·k')(q·k)`**
- `muonSquare_eq`: at rest `32 G² M E₁ ((E₂+E₃)² - E₁² - m_e²)`

## Not covered
The structure of the coupling in the exchange of the W boson. Polarized muons and the angle of the
electron with the spin are in `PolarizedMuonRate.lean`.

## References
- R. P. Feynman, M. Gell-Mann, *Theory of the Fermi interaction*, Phys. Rev. **109**, 193 (1958)
- L. Michel, *Interaction between four half-spin particles and the decay of the μ-meson*,
  Proc. Phys. Soc. A **63**, 514 (1950)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex Real PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped ComplexConjugate RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The amplitude of the decay of the muon, with the spinors `uν` of `ν_μ`, `uμ` of the muon,
`ue` of the electron and `v` of `ν̄_e`. -/
noncomputable def muonAmplitude (γ : Fin 4 → Matrix n n ℂ) (G : ℝ) (uν uμ ue v : n → ℂ) : ℂ :=
  ((G / √2 : ℝ) : ℂ) * ∑ α, (metricSign α : ℂ) * diracBar γ uν (γ α * (1 - gamma5 γ)) uμ
    * diracBar γ ue (γ α * (1 - gamma5 γ)) v

/-- **The sum over all spins**: `∑ |amplitude|² = 128 G² (p·k')(q·k)`. -/
theorem sum_normSq_muonAmplitude (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (G M me : ℝ) (p k q k' : Momentum) {uμ uν ue v : Fin 2 → n → ℂ}
    (hμ : IsSpinorPair γ M (fourMomentum M p) uμ) (hν : IsSpinorPair γ 0 (fourMomentum 0 k) uν)
    (he : IsSpinorPair γ me (fourMomentum me q) ue)
    (hv : IsSpinorPair γ 0 (fourMomentum 0 k') v) :
    ∑ a, ∑ b, ∑ c, ∑ d, normSq (muonAmplitude γ G (uν a) (uμ b) (ue c) (v d))
      = 128 * G ^ 2 * (minkowski (fourMomentum M p) (fourMomentum 0 k')
          * minkowski (fourMomentum me q) (fourMomentum 0 k)) := by
  set P := fourMomentum M p with hP
  set K := fourMomentum 0 k with hK
  set Q := fourMomentum me q with hQ
  set K' := fourMomentum 0 k' with hK'
  set S : ℝ := ∑ a, ∑ b, ∑ c, ∑ d, normSq (∑ α, (metricSign α : ℂ)
    * diracBar γ (uν a) (γ α * (1 - gamma5 γ)) (uμ b)
    * diracBar γ (ue c) (γ α * (1 - gamma5 γ)) (v d)) with hS
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, normSq (muonAmplitude γ G (uν a) (uμ b) (ue c) (v d))
      = G ^ 2 / 2 * S := by
    have hg : ∀ z : ℂ, normSq (((G / √2 : ℝ) : ℂ) * z) = G ^ 2 / 2 * normSq z := fun z => by
      rw [normSq_mul, normSq_ofReal, ← sq, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [muonAmplitude, hg]
    simp only [hS, Finset.mul_sum]
  have h2 : S = 256 * (minkowski P K' * minkowski K Q) := by
    apply ofReal_injective
    rw [hS, sum_normSq_current_mul_current h]
    have eμ := spinSum_fourMomentum h hcard (by rfl) hμ
    have eν := spinSum_fourMomentum h hcard (by rfl) hν
    have ee := spinSum_fourMomentum h hcard (by rfl) he
    have ev := spinSum_fourMomentum h hcard (by rfl) hv
    rw [← hP] at eμ
    rw [← hK] at eν
    rw [← hQ] at ee
    rw [← hK'] at ev
    rw [← contract_chiral P K Q K']
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hm : ∀ ν : Fin 4, metricSign ν * metricSign ν = 1 := fun ν => by
      fin_cases ν <;> simp [metricSign]
    have key : ∀ c X Y : ℂ, c * c = 1 → c * (c * X) * (c * Y) = c * X * Y :=
      fun c X Y hc => by linear_combination (c * X * Y) * hc
    have hab : ((metricSign α * metricSign β : ℝ) : ℂ)
        * ((metricSign α * metricSign β : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, mul_mul_mul_comm, hm, hm, one_mul, ofReal_one]
    have hvertex : ∀ (x y : FourVector) (M M' : ℂ),
        (γ α * (1 - gamma5 γ) * (slash γ x + M • 1) * diracAdjoint γ (γ β * (1 - gamma5 γ))
          * (slash γ y + M' • 1)).trace
        = ((metricSign α * metricSign β : ℝ) : ℂ)
          * (slash γ (unitFour α) * (1 - gamma5 γ) * (slash γ x + M • 1)
            * (slash γ (unitFour β) * (1 - gamma5 γ)) * (slash γ y + M' • 1)).trace := by
      intro x y M M'
      rw [diracAdjoint_gamma_chiral h, gamma_eq_smul_slash (γ := γ) α,
        gamma_eq_smul_slash (γ := γ) β, unitFour, unitFour]
      simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, ofReal_mul]
      ring
    rw [eμ, eν, ee, ev, hvertex, hvertex, trace_chiral_current h.toIsClifford hcard,
      trace_chiral_current h.toIsClifford hcard]
    exact key _ _ _ hab
  rw [h1, h2, minkowski_comm K Q]
  ring

/-- The square of the amplitude, averaged over the spin of the muon and summed over those of the
final particles, for the momenta `p` of `ν̄_e` and `q` of the electron; the neutrino `ν_μ` has
the momentum `-p - q`. -/
noncomputable def muonSquare (γ : Fin 4 → Matrix n n ℂ) (G : ℝ) (uμ : Fin 2 → n → ℂ)
    (uν ue v : Momentum → Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  2⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d,
    normSq (muonAmplitude γ G (uν (-p - q) a) (uμ b) (ue q c) (v p d))

theorem muonSquare_nonneg (G : ℝ) (uμ : Fin 2 → n → ℂ) (uν ue v : Momentum → Fin 2 → n → ℂ)
    (p q : Momentum) : 0 ≤ muonSquare γ G uμ uν ue v p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _)

/-- For a muon at rest `q·k = ((E₂+E₃)² - E₁² - m_e²)/2`. -/
theorem minkowski_electron_neutrino (me : ℝ) (p q : Momentum) :
    minkowski (fourMomentum me q) (fourMomentum 0 (-p - q))
      = ((particleEnergy me q + particleEnergy 0 (-p - q)) ^ 2 - particleEnergy 0 p ^ 2
          - me ^ 2) / 2 := by
  have hE : ∀ x : Momentum, particleEnergy 0 x = ‖x‖ := fun x =>
    shellEnergy_zero_left (norm_nonneg _)
  have hq : particleEnergy me q ^ 2 = ‖q‖ ^ 2 + me ^ 2 := shellEnergy_sq _ _
  have hn : ‖-p - q‖ = ‖p + q‖ := by rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm]
  have h1 : ‖p‖ ^ 2 = ‖p + q‖ ^ 2 - 2 * ⟪p + q, q⟫ + ‖q‖ ^ 2 := by
    rw [← norm_sub_sq_real, add_sub_cancel_right]
  have h2 : ⟪q, -p - q⟫ = -⟪p + q, q⟫ := by
    rw [real_inner_comm, ← neg_add', inner_neg_left]
  rw [minkowski_fourMomentum, h2, hE, hE, hn]
  linear_combination (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * hq

/-- **The squared amplitude of a muon at rest**, as a function of the energies
`E₁` of `ν̄_e`, `E₂` of the electron and `E₃` of `ν_μ`:
`32 G² M E₁ ((E₂+E₃)² - E₁² - m_e²)`. -/
theorem muonSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (G M me : ℝ)
    (hM : 0 ≤ M) {uμ : Fin 2 → n → ℂ} {uν ue v : Momentum → Fin 2 → n → ℂ}
    (hμ : IsSpinorPair γ M (fourMomentum M 0) uμ)
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ me (fourMomentum me q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) (p q : Momentum) :
    muonSquare γ G uμ uν ue v p q
      = 32 * G ^ 2 * M * particleEnergy 0 p
        * ((particleEnergy me q + particleEnergy 0 (-p - q)) ^ 2 - particleEnergy 0 p ^ 2
          - me ^ 2) := by
  have h1 : minkowski (fourMomentum M 0) (fourMomentum 0 p) = M * particleEnergy 0 p := by
    have h2 : particleEnergy M 0 = M := by
      rw [particleEnergy, norm_zero, shellEnergy, zero_pow two_ne_zero, zero_add, sqrt_sq hM]
    rw [minkowski_fourMomentum, inner_zero_left, sub_zero, h2]
  rw [muonSquare, sum_normSq_muonAmplitude h hcard G M me 0 (-p - q) q p hμ (hν _) (he _) (hv _),
    h1, minkowski_electron_neutrino]
  ring

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
