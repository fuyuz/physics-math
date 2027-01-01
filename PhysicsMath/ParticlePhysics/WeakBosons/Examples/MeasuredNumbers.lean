module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.ParticlePhysics.DiracEquation.Representations
public import PhysicsMath.ParticlePhysics.WeakBosons.HiggsDecays
public import PhysicsMath.ParticlePhysics.WeakBosons.HiggsMassBound
public import PhysicsMath.ParticlePhysics.WeakBosons.TopDecay
public import PhysicsMath.ParticlePhysics.WeakBosons.TotalWidths
public import PhysicsMath.ParticlePhysics.WeakBosons.ZResonance

/-!
# The measured numbers: widths, the number of neutrinos and the limits of unitarity

With the measured Fermi constant and masses the lowest order gives `Γ(W → ℓν) ≈ 227 MeV`, `Γ(Z →
νν̄) ≈ 165.9 MeV`, `Γ(t → bW) ≈ 1.49 GeV` (with `|V_tb| = 1`) with about `70%` longitudinal W
bosons, `Γ(H → ττ) ≈ 0.26 MeV` and `Γ(H → bb̄) ≈ 1.93 MeV`: the Higgs boson prefers heavy fermions.
Fermi's theory breaks down below `618 GeV`; the bound on the mass of the Higgs boson is `1008 GeV`.
The measured ratio of the invisible width of the Z boson to the width into one charged lepton,
`5.943 ± 0.016`, excludes two and four light neutrinos by far. The numbers are data, not results.
All energies are in `GeV`.

For `0.2 ≤ sin²θ_W ≤ 0.3` the ratio `N Γ_ν/Γ_ℓ` of lowest order is at most `4` for two
neutrinos and at least `7.6` for four, so that a tolerance of `1`, more than sixty standard
deviations, leaves only three. With `sin²θ_W = 0.2312` three neutrinos give `5.966`, within two
standard deviations of the measured number but not within one; the small rest is of the size of the
radiative corrections, which change the ratio `Γ_ν/Γ_ℓ` by about two parts in a thousand, and of
the error.

## Main results
- `three_light_neutrinos`, `three_neutrinos_lowest_order`, `three_neutrinos_rates`,
  `exists_three_neutrinos`
- `width_w_lepton`, `width_z_neutrino`, `width_top`, `top_fraction`, `higgs_prefers_heavy`
- `fermi_breakdown`, `higgs_mass_below`, `higgs_partialWave_small`
- `exists_wDecayRate`: the hypotheses can be satisfied

## References
- The ALEPH, DELPHI, L3, OPAL and SLD Collaborations and others, *Precision electroweak
  measurements on the Z resonance*, Phys. Rep. **427**, 257 (2006): the ratio `5.943 ± 0.016`
- Particle Data Group, *Review of Particle Physics*: the other measured numbers, rounded
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.WeakBosons.Examples

open Matrix Real Set PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions PhysicsMath.ParticlePhysics.Electroweak
  PhysicsMath.SpaceTime.Minkowski

/-- Fermi's constant in `GeV⁻²`, a measured number. -/
def fermiConstantGeV : ℝ := 1.16638e-5

/-- The mass of the W boson in `GeV`, a measured number. -/
def wBosonMass : ℝ := 80.377

/-- The mass of the Z boson in `GeV`, a measured number. -/
def zBosonMass : ℝ := 91.1876

/-- The mass of the top quark in `GeV`, a measured number. -/
def topMass : ℝ := 172.7

/-- The mass of the Higgs boson in `GeV`, a measured number. -/
def higgsBosonMass : ℝ := 125.2

/-- The mass of the τ lepton in `GeV`, a measured number. -/
def tauMass : ℝ := 1.777

/-- The running mass of the bottom quark at the scale of the mass of the Higgs boson in `GeV`, an
input. -/
def bottomMassAtHiggs : ℝ := 2.8

/-- The invisible width of the Z boson divided by the width into one charged lepton, a measured
number. -/
def invisibleRatio : ℝ := 5.943

/-- Its standard deviation. -/
def invisibleRatioError : ℝ := 0.016

private theorem sqrt_two_mul_pi_bounds : 4.4428 < √2 * π ∧ √2 * π < 4.443 := by
  have h1 : (1.41421 : ℝ) < √2 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √2 < 1.41422 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 := pi_gt_d6
  have h4 := pi_lt_d6
  constructor
  · calc (4.4428 : ℝ) < 1.41421 * 3.141592 := by norm_num
      _ < √2 * π := mul_lt_mul'' h1 h3 (by norm_num) (by norm_num)
  · calc √2 * π < 1.41422 * 3.141593 := mul_lt_mul'' h2 h4 (sqrt_nonneg _) pi_pos.le
      _ < 4.443 := by norm_num

private theorem sqrt_two_div_pi_mem : √2 / π ∈ Ioo (0.45015 : ℝ) 0.45017 := by
  have h1 : (1.41421 : ℝ) < √2 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √2 < 1.414214 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 := pi_gt_d6
  have h4 := pi_lt_d6
  exact ⟨(lt_div_iff₀ pi_pos).2 (by linarith), (div_lt_iff₀ pi_pos).2 (by linarith)⟩

/-- The phase space factor `β³ = (1 - x)^{3/2}` lies between `(1 - x)²` and `1 - x`. -/
private theorem sqrt_one_sub_pow_three_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    √(1 - x) ^ 3 ∈ Icc ((1 - x) ^ 2) (1 - x) := by
  have hy : 0 ≤ 1 - x := sub_nonneg.2 h1
  have hs : √(1 - x) ^ 2 = 1 - x := sq_sqrt hy
  have hs1 : √(1 - x) ≤ 1 := sqrt_le_one.2 (by linarith)
  have hsx : 1 - x ≤ √(1 - x) := by nlinarith [sqrt_nonneg (1 - x)]
  rw [pow_succ _ 2, hs]
  exact ⟨by nlinarith, mul_le_of_le_one_right hy hs1⟩

/-- The measured value of `G` is not zero, so neither are `g` and `v`. -/
private theorem ne_zero_of_fermiCoupling {g v : ℝ}
    (hG : fermiCouplingOfW g v = fermiConstantGeV) : g ≠ 0 ∧ v ≠ 0 := by
  have h : fermiConstantGeV ≠ 0 := by norm_num [fermiConstantGeV]
  refine ⟨fun h0 => h ?_, fun h0 => h ?_⟩ <;> simp [← hG, h0, fermiCouplingOfW, wMass]

/-- A number `C/(k √2 π)` lies between `a` and `b` if `a k·4.443 ≤ C ≤ b k·4.4428`. -/
private theorem div_mem {C k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (h1 : a * (k * 4.443) ≤ C) (h2 : C ≤ b * (k * 4.4428)) : C / (k * (√2 * π)) ∈ Ioo a b := by
  obtain ⟨l, u⟩ := sqrt_two_mul_pi_bounds
  have h0 : 0 < k * (√2 * π) := mul_pos hk (lt_trans (by norm_num) l)
  refine ⟨(lt_div_iff₀ h0).2 (lt_of_lt_of_le ?_ h1), (div_lt_iff₀ h0).2 (lt_of_le_of_lt h2 ?_)⟩
  · exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left u hk) ha
  · exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left l hk) hb

/-! ### The number of light neutrinos -/

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- **There are three light neutrinos.** If the invisible width of the Z boson is that of `N`
neutrinos, `Γ_inv = N Γ_ν`, with `Γ_ν`, `Γ_ℓ` of lowest order and `0.2 ≤ sin²θ_W ≤ 0.3`, and if
`Γ_inv/Γ_ℓ` differs from the measured `5.943` by at most `1`, then `N = 3`. -/
theorem three_light_neutrinos (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {g g' v : ℝ} (hg : g ≠ 0) (hv : 0 < v)
    (hθ : sinWeinberg g g' ^ 2 ∈ Icc (0.2 : ℝ) 0.3) {Γν Γℓ Γinv : ℝ} {N : ℕ}
    {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum (zMass g g' v) 0) (zMass g g' v) ε)
    {u w : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hw : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (w k))
    (hν : IsDecayRate₂ (zMass g g' v) 0 0 (vectorFermionSquare γ
      (neutralCoupling g g' (1 / 2) (-1 / 2)) (neutralCoupling g g' 0 0) ε u w) Γν)
    (hℓ : IsDecayRate₂ (zMass g g' v) 0 0 (vectorFermionSquare γ
      (neutralCoupling g g' (-1 / 2) (-1 / 2)) (neutralCoupling g g' 0 (-1)) ε u w) Γℓ)
    (hN : Γinv = N * Γν) (hm : |Γinv / Γℓ - invisibleRatio| ≤ 1) :
    N = 3 := by
  have h1 := neutrinoRatio_mem_Icc hθ
  rw [← zRatio_neutrino_lepton h hcard hg hv hε hu hw hν hℓ] at h1
  rw [hN, mul_div_assoc, abs_le, invisibleRatio] at hm
  set r := Γν / Γℓ
  have hlo : 2 < N := by
    by_contra hc
    have : (N : ℝ) ≤ 2 := by exact_mod_cast not_lt.1 hc
    have := mul_le_mul this h1.2 (le_trans (by norm_num) h1.1) zero_le_two
    linarith [hm.1]
  have hhi : N < 4 := by
    by_contra hc
    have : (4 : ℝ) ≤ N := by exact_mod_cast not_lt.1 hc
    have := mul_le_mul this h1.1 (by norm_num) (Nat.cast_nonneg N)
    linarith [hm.2]
  omega

/-- **Three neutrinos at lowest order** with `sin²θ_W = 0.2312`: `3 Γ_ν/Γ_ℓ` is between `5.96`
and `5.97`, which differs from the measured number by more than one and less than two standard
deviations. -/
theorem three_neutrinos_lowest_order :
    3 * (2 / (1 + (1 - 4 * 0.2312) ^ 2)) ∈ Ioo (5.96 : ℝ) 5.97
      ∧ invisibleRatioError < |3 * (2 / (1 + (1 - 4 * 0.2312) ^ 2)) - invisibleRatio|
      ∧ |3 * (2 / (1 + (1 - 4 * 0.2312) ^ 2)) - invisibleRatio| < 2 * invisibleRatioError := by
  have h : (3 * (2 / (1 + (1 - 4 * 0.2312) ^ 2)) : ℝ) ∈ Ioo (5.966 : ℝ) 5.967 := by
    norm_num
  refine ⟨⟨lt_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩, ?_, ?_⟩
  · rw [invisibleRatioError, invisibleRatio,
      abs_of_nonneg (by linarith [h.1])]
    linarith [h.1]
  · rw [invisibleRatioError, invisibleRatio,
      abs_of_nonneg (by linarith [h.1])]
    linarith [h.2]

/-- **Three neutrinos agree with the measurement**: with `sin²θ_W = 0.2312` the rates of lowest
order give `3 Γ_ν/Γ_ℓ` within two standard deviations of the measured number. -/
theorem three_neutrinos_rates (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {g g' v : ℝ} (hg : g ≠ 0) (hv : 0 < v) (hθ : sinWeinberg g g' ^ 2 = 0.2312) {Γν Γℓ : ℝ}
    {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum (zMass g g' v) 0) (zMass g g' v) ε)
    {u w : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hw : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (w k))
    (hν : IsDecayRate₂ (zMass g g' v) 0 0 (vectorFermionSquare γ
      (neutralCoupling g g' (1 / 2) (-1 / 2)) (neutralCoupling g g' 0 0) ε u w) Γν)
    (hℓ : IsDecayRate₂ (zMass g g' v) 0 0 (vectorFermionSquare γ
      (neutralCoupling g g' (-1 / 2) (-1 / 2)) (neutralCoupling g g' 0 (-1)) ε u w) Γℓ) :
    |3 * Γν / Γℓ - invisibleRatio| < 2 * invisibleRatioError := by
  rw [mul_div_assoc, zRatio_neutrino_lepton h hcard hg hv hε hu hw hν hℓ, hθ]
  exact three_neutrinos_lowest_order.2.2

/-- **The hypotheses on the number of neutrinos can be satisfied**, with Dirac's matrices and
`sin²θ_W = 0.2312`. -/
theorem exists_three_neutrinos :
    ∃ (g g' v : ℝ) (ε : Fin 3 → FourVector) (u : Momentum → Fin 2 → SpinorIndex → ℂ)
      (Γν Γℓ : ℝ), g ≠ 0 ∧ 0 < v ∧ sinWeinberg g g' ^ 2 = 0.2312 ∧
      IsPolarizationTriple (fourMomentum (zMass g g' v) 0) (zMass g g' v) ε ∧
      (∀ p, IsSpinorPair diracGamma 0 (fourMomentum 0 p) (u p)) ∧
      IsDecayRate₂ (zMass g g' v) 0 0 (vectorFermionSquare diracGamma
        (neutralCoupling g g' (1 / 2) (-1 / 2)) (neutralCoupling g g' 0 0) ε u u) Γν ∧
      IsDecayRate₂ (zMass g g' v) 0 0 (vectorFermionSquare diracGamma
        (neutralCoupling g g' (-1 / 2) (-1 / 2)) (neutralCoupling g g' 0 (-1)) ε u u) Γℓ ∧
      |3 * Γν / Γℓ - invisibleRatio| < 2 * invisibleRatioError := by
  obtain ⟨g, hg0, hg2⟩ : ∃ g : ℝ, 0 < g ∧ g ^ 2 = 0.7688 :=
    ⟨√0.7688, sqrt_pos.2 (by norm_num), sq_sqrt (by norm_num)⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ, g' ^ 2 = 0.2312 := ⟨√0.2312, sq_sqrt (by norm_num)⟩
  have hsum : g ^ 2 + g' ^ 2 = 1 := by
    rw [hg2, hg']
    norm_num
  have hθ : sinWeinberg g g' ^ 2 = 0.2312 := by
    rw [sinWeinberg, hsum, sqrt_one, div_one, hg']
  have hM : 0 < zMass g g' 1 := by
    rw [zMass, hsum, sqrt_one]
    norm_num
  have hcard : Fintype.card SpinorIndex = 4 := by simp
  obtain ⟨u, hu⟩ := exists_spinorFamily isGammaFamily_diracGamma.toIsClifford hcard (m := 0)
    (M := 0) rfl
  obtain ⟨ε, hε⟩ := exists_isPolarizationTriple hM (minkowski_fourMomentum_self _ 0)
  have rate := fun T₃ Q : ℝ => (isDecayRate_zFermion_iff isGammaFamily_diracGamma hcard
    hg0.ne' one_pos T₃ Q 1 hε hu hu).2 rfl
  simp only [one_mul] at rate
  have hν := rate (1 / 2) 0
  have hℓ := rate (-1 / 2) (-1)
  rw [show (0 : ℝ) - 1 / 2 = -1 / 2 by ring] at hν
  rw [show (-1 : ℝ) - -1 / 2 = -1 / 2 by ring] at hℓ
  exact ⟨g, g', 1, ε, u, _, _, hg0.ne', one_pos, hθ, hε, hu, hν, hℓ,
    three_neutrinos_rates isGammaFamily_diracGamma hcard hg0.ne' one_pos hθ hε hu hu hν hℓ⟩

/-! ### The widths -/

/-- **`Γ(W → ℓν) ≈ 227 MeV`.** -/
theorem width_w_lepton (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {g v Γ : ℝ}
    (hg : 0 < g) (hv : 0 < v) (hm : wMass g v = wBosonMass)
    (hG : fermiCouplingOfW g v = fermiConstantGeV) {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum (wMass g v) 0) (wMass g v) ε)
    {u w : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hw : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (w k))
    (hΓ : IsDecayRate₂ (wMass g v) 0 0 (vectorFermionSquare γ (g / √2) 0 ε u w) Γ) :
    Γ ∈ Ioo 0.227 0.228 := by
  have h1 := (isDecayRate_wLepton_iff h hcard hg hv 1 hε hu hw).1 (by simpa only [one_mul] using hΓ)
  rw [one_mul, hm, hG, show 6 * √2 * π = 6 * (√2 * π) by ring] at h1
  rw [h1]
  refine div_mem (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  all_goals norm_num [fermiConstantGeV, wBosonMass]

/-- **`Γ(Z → νν̄) ≈ 165.9 MeV`.** -/
theorem width_z_neutrino (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {g g' v Γ : ℝ}
    (hm : zMass g g' v = zBosonMass)
    (hG : fermiCouplingOfW g v = fermiConstantGeV) {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum (zMass g g' v) 0) (zMass g g' v) ε)
    {u w : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hw : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (w k))
    (hΓ : IsDecayRate₂ (zMass g g' v) 0 0 (vectorFermionSquare γ
      (neutralCoupling g g' (1 / 2) (-1 / 2)) (neutralCoupling g g' 0 0) ε u w) Γ) :
    Γ ∈ Ioo 0.1658 0.166 := by
  have hg := (ne_zero_of_fermiCoupling hG).1
  have hv : 0 < v := by
    have h0 : 0 < zMass g g' v := by
      rw [hm]
      norm_num [zBosonMass]
    exact pos_of_mul_pos_left (pos_of_mul_pos_left h0 (by positivity)) (sqrt_nonneg _)
  have h1 := (isDecayRate_zFermion_iff h hcard hg hv (1 / 2) 0 1 hε hu hw).1 (by
    rw [show (0 : ℝ) - 1 / 2 = -1 / 2 by ring]
    simpa only [one_mul] using hΓ)
  have e : fermiConstantGeV * zBosonMass ^ 3 / (3 * √2 * π)
        * ((1 / 2 - 0 * sinWeinberg g g' ^ 2) ^ 2 + (0 * sinWeinberg g g' ^ 2) ^ 2)
      = fermiConstantGeV * zBosonMass ^ 3 / (12 * (√2 * π)) := by
    ring
  rw [one_mul, hm, hG, e] at h1
  rw [h1]
  refine div_mem (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  all_goals norm_num [fermiConstantGeV, zBosonMass]

/-- **`Γ(t → bW) ≈ 1.49 GeV`** for `|V_tb| = 1`. -/
theorem width_top (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {g v Γ : ℝ}
    (hm : wMass g v = wBosonMass)
    (hG : fermiCouplingOfW g v = fermiConstantGeV) {V : ℂ} (hV : Complex.normSq V = 1)
    {ε : Momentum → Fin 3 → FourVector}
    (hε : ∀ q, IsPolarizationTriple (fourMomentum (wMass g v) q) (wMass g v) (ε q))
    {ub : Momentum → Fin 2 → n → ℂ} (hb : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (ub p))
    {ut : Fin 2 → n → ℂ} (ht : IsSpinorPair γ topMass (fourMomentum topMass 0) ut)
    (hΓ : IsDecayRate₂ topMass 0 (wMass g v) (topSquare γ g V ε ub ut) Γ) :
    Γ ∈ Ioo 1.48 1.49 := by
  have h0 : 0 < wMass g v := by
    rw [hm]
    norm_num [wBosonMass]
  have h1 : wMass g v < topMass := by
    rw [hm]
    norm_num [wBosonMass, topMass]
  have h2 := (isDecayRate_top_fermi_iff h hcard h0 V h1 hε hb ht).1 hΓ
  have e : fermiConstantGeV * topMass ^ 3 / (8 * √2 * π) * 1
        * (1 - wBosonMass ^ 2 / topMass ^ 2) ^ 2 * (1 + 2 * (wBosonMass ^ 2 / topMass ^ 2))
      = fermiConstantGeV * topMass ^ 3 * ((1 - wBosonMass ^ 2 / topMass ^ 2) ^ 2
          * (1 + 2 * (wBosonMass ^ 2 / topMass ^ 2))) / (8 * (√2 * π)) := by
    ring
  rw [hm, hG, hV, e] at h2
  rw [h2]
  refine div_mem (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  all_goals norm_num [fermiConstantGeV, wBosonMass, topMass]

/-- **About `70%` of the W bosons from top decays are longitudinal.** -/
theorem top_fraction :
    1 / (1 + 2 * (wBosonMass ^ 2 / topMass ^ 2)) ∈ Ioo (0.69 : ℝ) 0.7 := by
  norm_num [wBosonMass, topMass]

/-- **The Higgs boson prefers heavy fermions**: `Γ(H → ττ) ≈ 0.26 MeV`, `Γ(H → bb̄) ≈ 1.93 MeV`
with three colours, and their ratio is about `7.4`. -/
theorem higgs_prefers_heavy (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {g v Γτ Γb : ℝ}
    (hG : fermiCouplingOfW g v = fermiConstantGeV)
    {uτ wτ ub wb : Momentum → Fin 2 → n → ℂ}
    (huτ : ∀ p, IsSpinorPair γ tauMass (fourMomentum tauMass p) (uτ p))
    (hwτ : ∀ q, IsSpinorPair γ (-tauMass) (fourMomentum tauMass q) (wτ q))
    (hub : ∀ p, IsSpinorPair γ bottomMassAtHiggs (fourMomentum bottomMassAtHiggs p) (ub p))
    (hwb : ∀ q, IsSpinorPair γ (-bottomMassAtHiggs) (fourMomentum bottomMassAtHiggs q) (wb q))
    (hτ : IsDecayRate₂ higgsBosonMass tauMass tauMass
      (higgsFermionSquare γ tauMass v uτ wτ) Γτ)
    (hb : IsDecayRate₂ higgsBosonMass bottomMassAtHiggs bottomMassAtHiggs
      (fun p q => 3 * higgsFermionSquare γ bottomMassAtHiggs v ub wb p q) Γb) :
    Γτ ∈ Ioo 0.000259 0.00026 ∧ Γb ∈ Ioo 0.00192 0.00193 ∧ Γb / Γτ ∈ Ioo 7.4 7.5 := by
  obtain ⟨hg, hv⟩ := ne_zero_of_fermiCoupling hG
  have hr := sqrt_two_div_pi_mem
  have hv2 : 1 / v ^ 2 = √2 * fermiConstantGeV := by
    have : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
    rw [← hG, fermiCouplingOfW_eq hg]
    field_simp
  -- the rate for a fermion of mass `m` with `K` colours
  have rate : ∀ K m : ℝ, K * (m ^ 2 * higgsBosonMass / (8 * π * v ^ 2)
        * √(1 - 4 * m ^ 2 / higgsBosonMass ^ 2) ^ 3)
      = K * m ^ 2 * higgsBosonMass * fermiConstantGeV / 8 * (√2 / π)
        * √(1 - 4 * m ^ 2 / higgsBosonMass ^ 2) ^ 3 := by
    intro K m
    rw [show m ^ 2 * higgsBosonMass / (8 * π * v ^ 2)
      = m ^ 2 * higgsBosonMass / (8 * π) * (1 / v ^ 2) by ring, hv2]
    ring
  have h1 := (isDecayRate_higgsFermion_iff h hcard (m := tauMass) (M := higgsBosonMass)
    (by norm_num [tauMass]) (by norm_num [tauMass, higgsBosonMass]) 1 huτ hwτ).1
    (by simpa only [one_mul] using hτ)
  have h2 := (isDecayRate_higgsFermion_iff h hcard (m := bottomMassAtHiggs)
    (M := higgsBosonMass) (by norm_num [bottomMassAtHiggs])
    (by norm_num [bottomMassAtHiggs, higgsBosonMass]) 3 hub hwb).1 hb
  rw [rate] at h1 h2
  have b1 := sqrt_one_sub_pow_three_mem (x := 4 * tauMass ^ 2 / higgsBosonMass ^ 2)
    (by norm_num [tauMass, higgsBosonMass]) (by norm_num [tauMass, higgsBosonMass])
  have b2 := sqrt_one_sub_pow_three_mem (x := 4 * bottomMassAtHiggs ^ 2 / higgsBosonMass ^ 2)
    (by norm_num [bottomMassAtHiggs, higgsBosonMass])
    (by norm_num [bottomMassAtHiggs, higgsBosonMass])
  set β₁ := √(1 - 4 * tauMass ^ 2 / higgsBosonMass ^ 2) ^ 3
  set β₂ := √(1 - 4 * bottomMassAtHiggs ^ 2 / higgsBosonMass ^ 2) ^ 3
  have c1 : β₁ ∈ Icc (0.9983 : ℝ) 0.9992 :=
    ⟨le_trans (by norm_num [tauMass, higgsBosonMass]) b1.1,
      b1.2.trans (by norm_num [tauMass, higgsBosonMass])⟩
  have c2 : β₂ ∈ Icc (0.996 : ℝ) 0.998 :=
    ⟨le_trans (by norm_num [bottomMassAtHiggs, higgsBosonMass]) b2.1,
      b2.2.trans (by norm_num [bottomMassAtHiggs, higgsBosonMass])⟩
  have prod : ∀ {β a b : ℝ}, 0 < a → β ∈ Icc a b →
      √2 / π * β ∈ Ioo (0.45015 * a) (0.45017 * b) := by
    intro β a b ha hβ
    have hβ0 : 0 < β := ha.trans_le hβ.1
    have hr0 : 0 < √2 / π := lt_trans (by norm_num) hr.1
    exact ⟨mul_lt_mul hr.1 hβ.1 ha hr0.le,
      mul_lt_mul hr.2 hβ.2 hβ0 (by norm_num)⟩
  have p1 := prod (by norm_num) c1
  have p2 := prod (by norm_num) c2
  rw [mul_assoc] at h1 h2
  have e1 : Γτ ∈ Ioo 0.000259 0.0002593 := by
    rw [h1]
    norm_num only [tauMass, higgsBosonMass, fermiConstantGeV] at p1 ⊢
    constructor <;> linarith [p1.1, p1.2]
  have e2 : Γb ∈ Ioo 0.001924 0.001929 := by
    rw [h2]
    norm_num only [bottomMassAtHiggs, higgsBosonMass, fermiConstantGeV] at p2 ⊢
    constructor <;> linarith [p2.1, p2.2]
  have h0 : 0 < Γτ := lt_trans (by norm_num) e1.1
  refine ⟨⟨e1.1, e1.2.trans (by norm_num)⟩,
    ⟨lt_trans (by norm_num) e2.1, e2.2.trans (by norm_num)⟩,
    (lt_div_iff₀ h0).2 ?_, (div_lt_iff₀ h0).2 ?_⟩
  · linarith [e1.2, e2.1]
  · linarith [e1.1, e2.2]

/-! ### The limits of unitarity -/

/-- **Fermi's theory fails below `618 GeV`**: conservation of probability allows the lowest order
only for `√s < 618`. -/
theorem fermi_breakdown {s : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Matrix ι ι ℂ}
    (hS : 1 + (2 * Complex.I) • a ∈ unitaryGroup ι ℂ) {f i : ι} (hfi : f ≠ i)
    (ha : IsSWave (fun _ => 4 * √2 * fermiConstantGeV * s) ‖a f i‖) : s < 618 ^ 2 := by
  have hG : 0 < fermiConstantGeV := by norm_num [fermiConstantGeV]
  refine (fermi_unitarity_bound hG hS hfi ha).trans_lt ((div_lt_iff₀ hG).2 ?_)
  refine sqrt_two_mul_pi_bounds.2.trans ?_
  norm_num [fermiConstantGeV]

/-- **The bound of Lee, Quigg and Thacker is below `1008 GeV`.** -/
theorem higgs_mass_below {g v lam mH : ℝ}
    (hG : fermiCouplingOfW g v = fermiConstantGeV) (hm : mH ^ 2 = 2 * lam * v ^ 2)
    (hu : |singletState ⬝ᵥ channelMatrix lam *ᵥ singletState| ≤ 1) : mH ^ 2 < 1008 ^ 2 := by
  obtain ⟨hg, hv⟩ := ne_zero_of_fermiCoupling hG
  have h := higgs_mass_bound hg hv hm hu
  rw [hG, show 8 * √2 * π = 8 * (√2 * π) by ring] at h
  have h0 : 0 < 3 * fermiConstantGeV := by norm_num [fermiConstantGeV]
  refine h.trans_lt ((div_lt_iff₀ h0).2 ?_)
  refine (mul_lt_mul_of_pos_left sqrt_two_mul_pi_bounds.2 (by norm_num)).trans ?_
  norm_num [fermiConstantGeV]

/-- **The measured mass is far inside the bound**: `|a₀| < 0.016` for `m_H = 125.2`. -/
theorem higgs_partialWave_small {g v lam : ℝ}
    (hG : fermiCouplingOfW g v = fermiConstantGeV)
    (hm : higgsBosonMass ^ 2 = 2 * lam * v ^ 2) :
    |singletState ⬝ᵥ channelMatrix lam *ᵥ singletState| < 0.016 := by
  obtain ⟨hg, hv⟩ := ne_zero_of_fermiCoupling hG
  have h0 : 0 < 3 * fermiConstantGeV * higgsBosonMass ^ 2 := by
    norm_num [fermiConstantGeV, higgsBosonMass]
  have h1 : 3 * fermiConstantGeV * higgsBosonMass ^ 2 / (8 * √2 * π) < 0.016 := by
    have l := sqrt_two_mul_pi_bounds.1
    rw [show 8 * √2 * π = 8 * (√2 * π) by ring, div_lt_iff₀ (by positivity)]
    refine lt_trans ?_ (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left l (by norm_num))
      (by norm_num))
    norm_num [fermiConstantGeV, higgsBosonMass]
  rw [expectation_singletState, abs_neg, singlet_eq_fermi hg hv hm, hG,
    abs_of_nonneg (div_nonneg h0.le (by positivity))]
  exact h1

/-! ### The hypotheses can be satisfied -/

/-- With Dirac's matrices there are spinors and polarizations, and the golden rule holds for the
rate of the decay into two fermions. -/
theorem exists_wDecayRate (cL cR : ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ (ε : Fin 3 → FourVector) (u w : Momentum → Fin 2 → SpinorIndex → ℂ),
      IsPolarizationTriple (fourMomentum M 0) M ε ∧
      (∀ p, IsSpinorPair diracGamma 0 (fourMomentum 0 p) (u p)) ∧
      (∀ k, IsSpinorPair diracGamma 0 (fourMomentum 0 k) (w k)) ∧
      IsDecayRate₂ M 0 0 (vectorFermionSquare diracGamma cL cR ε u w)
        (M * (cL ^ 2 + cR ^ 2) / (24 * π)) := by
  have hcard : Fintype.card SpinorIndex = 4 := by simp
  obtain ⟨u, hu⟩ := exists_spinorFamily isGammaFamily_diracGamma.toIsClifford hcard (m := 0)
    (M := 0) rfl
  obtain ⟨ε, hε⟩ := exists_isPolarizationTriple hM (minkowski_fourMomentum_self M 0)
  refine ⟨ε, u, u, hε, hu, hu, ?_⟩
  have h := (isDecayRate_vectorFermion_iff isGammaFamily_diracGamma hcard cL cR 1 hM hε hu
    hu).2 rfl
  simpa only [one_mul] using h

end PhysicsMath.ParticlePhysics.WeakBosons.Examples
