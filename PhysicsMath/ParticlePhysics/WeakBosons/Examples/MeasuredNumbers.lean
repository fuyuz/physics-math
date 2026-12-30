module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.ParticlePhysics.DiracEquation.Representations
public import PhysicsMath.ParticlePhysics.WeakBosons.HiggsMassBound
public import PhysicsMath.ParticlePhysics.WeakBosons.TopDecay
public import PhysicsMath.ParticlePhysics.WeakBosons.TotalWidths
public import PhysicsMath.ParticlePhysics.WeakBosons.ZResonance

/-!
# The measured numbers: widths, the number of neutrinos and the limits of unitarity

With the measured Fermi constant and masses the lowest order gives
`Γ(W → ℓν) ≈ 227 MeV`, `Γ(Z → νν̄) ≈ 165.9 MeV`, `Γ(t → bW) ≈ 1.49 GeV` (with `|V_tb| = 1`) with
about `70%` longitudinal W bosons. Fermi's theory breaks down below `618 GeV`; the bound on the
mass of the Higgs boson is `1008 GeV`. The measured ratio of the invisible width of the Z boson to
the width into one charged lepton, `5.943 ± 0.016`, admits only three light neutrinos. The numbers
are data, not results. All energies are in `GeV`.

The measured ratio is one of the inputs: at lowest order with `sin²θ_W = 0.2312` three neutrinos
give `5.966`, which is within two standard deviations but not within one; radiative corrections
change the ratio `Γ_ν/Γ_ℓ` by about two parts in a thousand.

## Main results
- `three_light_neutrinos`, `three_neutrinos_lowest_order`
- `width_w_lepton`, `width_z_neutrino`, `width_top`, `top_fraction`
- `fermi_breakdown`, `higgs_mass_below`, `higgs_partialWave_small`
- `exists_wDecayRate`: the hypotheses can be satisfied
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
`Γ_inv/Γ_ℓ` lies within one standard deviation of the measured `5.943`, then `N = 3`. -/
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
    (hN : Γinv = N * Γν) (hm : |Γinv / Γℓ - invisibleRatio| ≤ invisibleRatioError) :
    N = 3 := by
  have h1 := neutrinoRatio_mem_Icc hθ
  rw [← zRatio_neutrino_lepton h hcard hg hv hε hu hw hν hℓ] at h1
  rw [hN, mul_div_assoc, abs_le, invisibleRatio, invisibleRatioError] at hm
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
    (hg : g ≠ 0) (hv : 0 < v) (hm : zMass g g' v = zBosonMass)
    (hG : fermiCouplingOfW g v = fermiConstantGeV) {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum (zMass g g' v) 0) (zMass g g' v) ε)
    {u w : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hw : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (w k))
    (hΓ : IsDecayRate₂ (zMass g g' v) 0 0 (vectorFermionSquare γ
      (neutralCoupling g g' (1 / 2) (-1 / 2)) (neutralCoupling g g' 0 0) ε u w) Γ) :
    Γ ∈ Ioo 0.1658 0.166 := by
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
    (hg : g ≠ 0) (hm : wMass g v = wBosonMass)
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
  have h2 := (isDecayRate_top_fermi_iff h hcard hg h0 V h1 hε hb ht).1 hΓ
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

/-! ### The limits of unitarity -/

/-- **Fermi's theory fails below `618 GeV`**: conservation of probability allows the lowest order
only for `√s < 618`. -/
theorem fermi_breakdown {s : ℝ} {a : ℂ} (hu : IsElasticUnitary a)
    (ha : IsSWave (fun _ => 4 * √2 * fermiConstantGeV * s) a.re) : s < 618 ^ 2 := by
  have hG : 0 < fermiConstantGeV := by norm_num [fermiConstantGeV]
  refine (fermi_unitarity_bound hG hu ha).trans_lt ((div_lt_iff₀ hG).2 ?_)
  refine sqrt_two_mul_pi_bounds.2.trans ?_
  norm_num [fermiConstantGeV]

/-- **The bound of Lee, Quigg and Thacker is below `1008 GeV`.** -/
theorem higgs_mass_below {g v lam mH : ℝ} (hg : g ≠ 0) (hv : v ≠ 0)
    (hG : fermiCouplingOfW g v = fermiConstantGeV) (hm : mH ^ 2 = 2 * lam * v ^ 2)
    (hu : |singletState ⬝ᵥ channelMatrix lam *ᵥ singletState| ≤ 1) : mH ^ 2 < 1008 ^ 2 := by
  have h := higgs_mass_bound hg hv hm hu
  rw [hG, show 8 * √2 * π = 8 * (√2 * π) by ring] at h
  have h0 : 0 < 3 * fermiConstantGeV := by norm_num [fermiConstantGeV]
  refine h.trans_lt ((div_lt_iff₀ h0).2 ?_)
  refine (mul_lt_mul_of_pos_left sqrt_two_mul_pi_bounds.2 (by norm_num)).trans ?_
  norm_num [fermiConstantGeV]

/-- **The measured mass is far inside the bound**: `|a₀| < 0.016` for `m_H = 125.2`. -/
theorem higgs_partialWave_small {g v lam : ℝ} (hg : g ≠ 0) (hv : v ≠ 0)
    (hG : fermiCouplingOfW g v = fermiConstantGeV)
    (hm : higgsBosonMass ^ 2 = 2 * lam * v ^ 2) :
    |singletState ⬝ᵥ channelMatrix lam *ᵥ singletState| < 0.016 := by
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
