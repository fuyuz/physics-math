module

public import PhysicsMath.ParticlePhysics.FlavourMixing.Probability
public import PhysicsMath.ParticlePhysics.WeakBosons.FermionDecays

/-!
# The widths of the W and Z bosons

The Z boson decays into neutrinos, which are not seen, and into charged leptons. In the ratio of the
widths of one neutrino and of one charged lepton,

`Γ_ν/Γ_ℓ = 2/(1 + (1 - 4 sin²θ_W)²)`,

Fermi's constant and the mass of the Z boson cancel. The number of light neutrinos is the measured
invisible width divided by `Γ_ν`; the comparison with the measurement is in
`Examples/MeasuredNumbers.lean`. For three families without the top quark, massless fermions and
three colours, the total width of the W boson is `9 Γ(W → ℓν)` if the mixing matrix is unitary.

## Physical assumptions
The golden rule; the free Dirac equation for the fermions, taken without mass; the amplitudes of
`FermionDecays.lean`. Inputs: the three families, the three colours of the quarks, the charges, the
unitarity of the mixing matrix, and that a pair of quarks ends in hadrons.

## Main results
- `zRatio_neutrino_lepton`: **`Γ_ν/Γ_ℓ = 2/(1 + (1 - 4 sin²θ_W)²)`**
- `neutrinoRatio_mem_Icc`: it is between `1.9` and `2` for `0.2 ≤ sin²θ_W ≤ 0.3`
- `wWidth_three_families`: **`Γ_W = 9 Γ(W → ℓν)`**
- `zWidth_three_families`: the total width of the Z boson

## Not covered
The top quark, which is heavier than both bosons; the masses of the other fermions; radiative
corrections, among them the factor `1 + α_s/π` of the quarks; they change the ratio
`Γ_ν/Γ_ℓ` by about two parts in a thousand.

## References
- The ALEPH, DELPHI, L3, OPAL and SLD Collaborations and others, *Precision electroweak
  measurements on the Z resonance*, Phys. Rep. **427**, 257 (2006)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.WeakBosons

open Matrix Complex Real Set PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.Electroweak PhysicsMath.ParticlePhysics.FlavourMixing

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- **The ratio of the widths of the Z boson into one neutrino and into one charged lepton**:
`Γ_ν/Γ_ℓ = 2/(1 + (1 - 4 sin²θ_W)²)`. -/
theorem zRatio_neutrino_lepton (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {g g' v : ℝ} (hg : g ≠ 0) (hv : 0 < v) {Γν Γℓ : ℝ} {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum (zMass g g' v) 0) (zMass g g' v) ε)
    {u w : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hw : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (w k))
    (hν : IsDecayRate₂ (zMass g g' v) 0 0 (vectorFermionSquare γ
      (neutralCoupling g g' (1 / 2) (-1 / 2)) (neutralCoupling g g' 0 0) ε u w) Γν)
    (hℓ : IsDecayRate₂ (zMass g g' v) 0 0 (vectorFermionSquare γ
      (neutralCoupling g g' (-1 / 2) (-1 / 2)) (neutralCoupling g g' 0 (-1)) ε u w) Γℓ) :
    Γν / Γℓ = 2 / (1 + (1 - 4 * sinWeinberg g g' ^ 2) ^ 2) := by
  have hν' := (isDecayRate_zFermion_iff h hcard hg hv (1 / 2) 0 1 hε hu hw).1 (by
    rw [show (0 : ℝ) - 1 / 2 = -1 / 2 by ring]
    simpa only [one_mul] using hν)
  have hℓ' := (isDecayRate_zFermion_iff h hcard hg hv (-1 / 2) (-1) 1 hε hu hw).1 (by
    rw [show (-1 : ℝ) - -1 / 2 = -1 / 2 by ring]
    simpa only [one_mul] using hℓ)
  have h0 : 0 < g ^ 2 + g' ^ 2 := add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  have hm : zMass g g' v ≠ 0 := (div_pos (mul_pos hv (sqrt_pos.2 h0)) two_pos).ne'
  have hG : fermiCouplingOfW g v ≠ 0 := by
    rw [fermiCouplingOfW_eq hg]
    exact div_ne_zero one_ne_zero
      (mul_ne_zero (sqrt_pos.2 two_pos).ne' (pow_ne_zero 2 hv.ne'))
  set s := sinWeinberg g g' ^ 2 with hs
  have h1 : (0 : ℝ) < (-1 / 2 - -1 * s) ^ 2 + (-1 * s) ^ 2 := by
    nlinarith [sq_nonneg (s - 1 / 4)]
  have h2 : (0 : ℝ) < 1 + (1 - 4 * s) ^ 2 := by positivity
  have := pi_ne_zero
  have : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
  have h3 : (1 : ℝ) * (fermiCouplingOfW g v * zMass g g' v ^ 3 / (3 * √2 * π)
      * ((-1 / 2 - -1 * s) ^ 2 + (-1 * s) ^ 2)) ≠ 0 :=
    mul_ne_zero one_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hG (pow_ne_zero 3 hm))
      (by positivity)) h1.ne')
  rw [hν', hℓ', div_eq_div_iff h3 h2.ne']
  ring

/-- **The ratio is almost independent of the angle**: for `0.2 ≤ x ≤ 0.3`, `x = sin²θ_W`, it
is between `1.9` and `2`. -/
theorem neutrinoRatio_mem_Icc {x : ℝ} (hx : x ∈ Icc (0.2 : ℝ) 0.3) :
    2 / (1 + (1 - 4 * x) ^ 2) ∈ Icc (1.9 : ℝ) 2 := by
  have h1 : (1 - 4 * x) ^ 2 ≤ 0.04 := by
    have h2 : |1 - 4 * x| ≤ 0.2 := abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at this
    exact this.trans_eq (by norm_num)
  have h0 : (0 : ℝ) < 1 + (1 - 4 * x) ^ 2 := by positivity
  constructor
  · rw [le_div_iff₀ h0]
    linarith
  · rw [div_le_iff₀ h0]
    linarith [sq_nonneg (1 - 4 * x)]

/-- **The width of the W boson**: three lepton channels `W → ℓν` and the quark channels
`W → u_i d̄_j` for `u_i = u, c`, with three colours and the mixing element `U i j`, add up to
`9 Γ(W → ℓν) = 3 G m_W³/(2√2 π)` if `U` is unitary (as `kmMatrix` is). -/
theorem wWidth_three_families (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {g v : ℝ}
    (hg : 0 < g) (hv : 0 < v) {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    {Γℓ : ℝ} {Γq : Fin 2 → Fin 3 → ℝ} {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum (wMass g v) 0) (wMass g v) ε)
    {u w : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hw : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (w k))
    (hℓ : IsDecayRate₂ (wMass g v) 0 0 (vectorFermionSquare γ (g / √2) 0 ε u w) Γℓ)
    (hq : ∀ i j, IsDecayRate₂ (wMass g v) 0 0 (fun p q => 3 * normSq (U i.castSucc j)
      * vectorFermionSquare γ (g / √2) 0 ε u w p q) (Γq i j)) :
    3 * Γℓ + ∑ i, ∑ j, Γq i j = 9 * Γℓ
      ∧ 9 * Γℓ = 3 * fermiCouplingOfW g v * wMass g v ^ 3 / (2 * √2 * π) := by
  have hℓ' := (isDecayRate_wLepton_iff h hcard hg hv 1 hε hu hw).1
    (by simpa only [one_mul] using hℓ)
  rw [one_mul] at hℓ'
  have hq' : ∀ i j, Γq i j = 3 * normSq (U i.castSucc j) * Γℓ := fun i j => by
    rw [hℓ']
    exact (isDecayRate_wLepton_iff h hcard hg hv _ hε hu hw).1 (hq i j)
  have hrow : ∀ i : Fin 3, ∑ j, normSq (U i j) = 1 := fun i => by
    have h1 := sum_row_mul_conj hU i i
    simp only [mul_conj, ite_true] at h1
    exact_mod_cast h1
  have hsum : ∑ i, ∑ j, Γq i j = 6 * Γℓ := by
    simp only [hq', ← Finset.sum_mul, ← Finset.mul_sum, hrow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨by rw [hsum]; ring, ?_⟩
  have := pi_ne_zero
  have : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
  rw [hℓ']
  field_simp
  ring

/-- **The width of the Z boson** into three neutrinos, three charged leptons, the quarks `u, c`
and the quarks `d, s, b`, the quarks in three colours. With `x = sin²θ_W`,
`Γ_Z = (G m_Z³/(3√2 π)) (21/4 - 10 x + (40/3) x²)`. -/
theorem zWidth_three_families (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {g g' v : ℝ} (hg : g ≠ 0) (hv : 0 < v) {Γν Γℓ Γu Γd : ℝ} {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum (zMass g g' v) 0) (zMass g g' v) ε)
    {u w : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hw : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (w k))
    (hν : IsDecayRate₂ (zMass g g' v) 0 0 (vectorFermionSquare γ
      (neutralCoupling g g' (1 / 2) (-1 / 2)) (neutralCoupling g g' 0 0) ε u w) Γν)
    (hℓ : IsDecayRate₂ (zMass g g' v) 0 0 (vectorFermionSquare γ
      (neutralCoupling g g' (-1 / 2) (-1 / 2)) (neutralCoupling g g' 0 (-1)) ε u w) Γℓ)
    (hup : IsDecayRate₂ (zMass g g' v) 0 0 (fun p q => 3 * vectorFermionSquare γ
      (neutralCoupling g g' (1 / 2) (1 / 6)) (neutralCoupling g g' 0 (2 / 3)) ε u w p q) Γu)
    (hd : IsDecayRate₂ (zMass g g' v) 0 0 (fun p q => 3 * vectorFermionSquare γ
      (neutralCoupling g g' (-1 / 2) (1 / 6)) (neutralCoupling g g' 0 (-1 / 3)) ε u w p q) Γd) :
    3 * Γν + 3 * Γℓ + 2 * Γu + 3 * Γd
      = fermiCouplingOfW g v * zMass g g' v ^ 3 / (3 * √2 * π)
        * (21 / 4 - 10 * sinWeinberg g g' ^ 2 + 40 / 3 * (sinWeinberg g g' ^ 2) ^ 2) := by
  have hν' := (isDecayRate_zFermion_iff h hcard hg hv (1 / 2) 0 1 hε hu hw).1 (by
    rw [show (0 : ℝ) - 1 / 2 = -1 / 2 by ring]
    simpa only [one_mul] using hν)
  have hℓ' := (isDecayRate_zFermion_iff h hcard hg hv (-1 / 2) (-1) 1 hε hu hw).1 (by
    rw [show (-1 : ℝ) - -1 / 2 = -1 / 2 by ring]
    simpa only [one_mul] using hℓ)
  have hup' := (isDecayRate_zFermion_iff h hcard hg hv (1 / 2) (2 / 3) 3 hε hu hw).1 (by
    rw [show (2 / 3 : ℝ) - 1 / 2 = 1 / 6 by ring]
    exact hup)
  have hd' := (isDecayRate_zFermion_iff h hcard hg hv (-1 / 2) (-1 / 3) 3 hε hu hw).1 (by
    rw [show (-1 / 3 : ℝ) - -1 / 2 = 1 / 6 by ring]
    exact hd)
  rw [hν', hℓ', hup', hd']
  ring

end PhysicsMath.ParticlePhysics.WeakBosons
