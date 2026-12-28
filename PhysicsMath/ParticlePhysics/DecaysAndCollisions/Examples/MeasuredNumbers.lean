module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.MuonLifetime
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.PionDecay
public import PhysicsMath.ParticlePhysics.DiracEquation.Representations

/-!
# The measured numbers: the lifetime of the muon and the decay of the pion

With the measured Fermi constant and masses, the lowest order gives a lifetime of the muon between
`2.187` and `2.188 μs` (measured: `2.197 μs`), and a ratio `Γ(π → eν)/Γ(π → μν)` between
`1.28·10⁻⁴` and `1.29·10⁻⁴` (measured: `1.23·10⁻⁴`). The rest of the difference is mostly due to
radiative corrections, which are not covered. The numbers are data, not results.

That the hypotheses can be satisfied is shown with Dirac's matrices: spinors and a rate exist.

## Main results
- `muon_lifetime`, `pion_electron_muon_ratio`
- `exists_muon_decayRate`
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions.Examples

open Matrix Real Set PhysicsMath.ParticlePhysics.DiracEquation

/-- Fermi's constant in `GeV⁻²`, a measured number. -/
def fermiConstant : ℝ := 1.1663788e-5

/-- The mass of the muon in `GeV`, a measured number. -/
def muonMass : ℝ := 0.1056583755

/-- `ħ` in `GeV s`. -/
def hbar : ℝ := 6.582119569e-25

/-- The mass of the electron in `MeV`, a measured number. -/
def electronMassMeV : ℝ := 0.51099895

/-- The mass of the muon in `MeV`, a measured number. -/
def muonMassMeV : ℝ := 105.6583755

/-- The mass of the charged pion in `MeV`, a measured number. -/
def pionMassMeV : ℝ := 139.57039

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- **The lifetime of the muon**, `ħ/Γ`, is between `2.187` and `2.188` microseconds. -/
theorem muon_lifetime (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {Γ : ℝ}
    {uμ : Fin 2 → n → ℂ} {uν ue v : Momentum → Fin 2 → n → ℂ}
    (hμ : IsSpinorPair γ muonMass (fourMomentum muonMass 0) uμ)
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k))
    (hΓ : IsDecayRate₃ muonMass 0 0 0 (muonSquare γ fermiConstant uμ uν ue v) Γ) :
    hbar / Γ ∈ Ioo 2.187e-6 2.188e-6 := by
  have hm : 0 < muonMass := by norm_num [muonMass]
  rw [isDecayRate_muon_iff h hcard _ hm hμ hν he hv] at hΓ
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  have h3 : (3.141592 : ℝ) ^ 3 < π ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) three_ne_zero
  have h4 : π ^ 3 < (3.141593 : ℝ) ^ 3 := pow_lt_pow_left₀ h2 pi_pos.le three_ne_zero
  have h5 : hbar / Γ = hbar * 192 / (fermiConstant ^ 2 * muonMass ^ 5) * π ^ 3 := by
    rw [hΓ]
    have := pi_ne_zero
    field_simp
  have h6 : 0 < hbar * 192 / (fermiConstant ^ 2 * muonMass ^ 5) := by
    norm_num [hbar, fermiConstant, muonMass]
  rw [h5]
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_left h3 h6)
    norm_num [hbar, fermiConstant, muonMass]
  · refine (mul_lt_mul_of_pos_left h4 h6).trans ?_
    norm_num [hbar, fermiConstant, muonMass]

/-- **The pion prefers the muon**: `Γ(π → eν)/Γ(π → μν)` is between `1.28·10⁻⁴` and
`1.29·10⁻⁴`. -/
theorem pion_electron_muon_ratio (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {G fV Γe Γμ : ℝ} (hG : G ≠ 0) (hfV : fV ≠ 0) {ue uμ v : Momentum → Fin 2 → n → ℂ}
    (hue : ∀ p, IsSpinorPair γ electronMassMeV (fourMomentum electronMassMeV p) (ue p))
    (huμ : ∀ p, IsSpinorPair γ muonMassMeV (fourMomentum muonMassMeV p) (uμ p))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k))
    (he : IsDecayRate₂ pionMassMeV electronMassMeV 0
      (pionSquare γ G fV electronMassMeV ue v) Γe)
    (hμ : IsDecayRate₂ pionMassMeV muonMassMeV 0 (pionSquare γ G fV muonMassMeV uμ v) Γμ) :
    Γe / Γμ ∈ Ioo 1.28e-4 1.29e-4 := by
  rw [pion_ratio h hcard hG hfV (by norm_num [electronMassMeV]) (by norm_num [muonMassMeV])
    (by norm_num [electronMassMeV, pionMassMeV]) (by norm_num [muonMassMeV, pionMassMeV])
    hue huμ hv he hμ]
  norm_num [electronMassMeV, muonMassMeV, pionMassMeV]

/-- **The rule can be satisfied**: with Dirac's matrices there are spinors for all momenta, and
the golden rule holds for the rate `G² m⁵/(192π³)`. -/
theorem exists_muon_decayRate (G : ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ (uμ : Fin 2 → SpinorIndex → ℂ) (uν ue v : Momentum → Fin 2 → SpinorIndex → ℂ),
      IsSpinorPair diracGamma M (fourMomentum M 0) uμ ∧
      (∀ k, IsSpinorPair diracGamma 0 (fourMomentum 0 k) (uν k)) ∧
      (∀ q, IsSpinorPair diracGamma 0 (fourMomentum 0 q) (ue q)) ∧
      (∀ k, IsSpinorPair diracGamma 0 (fourMomentum 0 k) (v k)) ∧
      IsDecayRate₃ M 0 0 0 (muonSquare diracGamma G uμ uν ue v)
        (G ^ 2 * M ^ 5 / (192 * π ^ 3)) := by
  have hcard : Fintype.card SpinorIndex = 4 := by simp
  have hcl := isGammaFamily_diracGamma.toIsClifford
  obtain ⟨uμ, hμ⟩ := exists_spinorFamily hcl hcard (m := M) (M := M) rfl
  obtain ⟨u0, h0⟩ := exists_spinorFamily hcl hcard (m := 0) (M := 0) rfl
  exact ⟨uμ 0, u0, u0, u0, hμ 0, h0, h0, h0,
    (isDecayRate_muon_iff isGammaFamily_diracGamma hcard G hM (hμ 0) h0 h0 h0).2 rfl⟩

end PhysicsMath.ParticlePhysics.DecaysAndCollisions.Examples
