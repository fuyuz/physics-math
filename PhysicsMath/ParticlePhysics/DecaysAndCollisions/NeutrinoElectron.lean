module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.MasslessCrossSection
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.MuonLifetime
public import PhysicsMath.ParticlePhysics.Electroweak.Masses

/-!
# Neutrino–electron scattering and the W boson

`ν_μ e⁻ → μ⁻ ν_e` with all masses neglected. With Fermi's coupling of four fields the cross
section is `σ = G² s/π` and grows without limit; no probability conserving theory allows that for
a single partial wave. With the propagator of the W boson, `G → G M²/(M² - t)`,

`σ = G² s M²/(π (s + M²)) → G² M²/π`.

The exchange of a W boson of coupling `g` between the two currents gives at small momentum
transfer `G/√2 = g²/(8 M_W²) = 1/(2 v²)`, so that the vacuum value `v` of the Higgs field follows
from the lifetime of the muon.

## Physical assumptions
The free Dirac equation; the amplitudes `muonAmplitude` and `wPropagator`, inputs; the golden
rule. The masses of the electron and the muon are neglected in the scattering. For `v`: the mass
`M_W = g v/2` of `Electroweak/Masses.lean`.

## Main definitions
- `chargedSquare γ G uμ uν uνe ue p q`, `wPropagator M k p`, `fermiCouplingOfW g v`

## Main results
- `isCrossSection_fermi_iff`: **`σ = G² s/π`**
- `tendsto_fermiCrossSection_mul_atTop`: `σ s → ∞`
- `isCrossSection_wExchange_iff`: **`σ = G² s M²/(π (s + M²))`**
- `tendsto_wCrossSection_atTop`, `tendsto_wCrossSection_heavy`: its limits
- `fermiCouplingOfW_eq`: `G = 1/(√2 v²)`
- `vacuum_value_of_muon_lifetime`: **`v⁴ = m⁵/(384 π³ Γ)`**

## Not covered
The bound of unitarity on a partial wave, and with it the energy at which Fermi's theory fails.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex MeasureTheory Set Filter Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.Electroweak
open scoped Topology RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The square of the amplitude of `ν_μ e⁻ → μ⁻ ν_e`, averaged over the spin of the electron and
summed over those of the other particles, in the centre of momentum frame: the neutrino comes in
with momentum `k`, the electron with `-k`; the muon leaves with `p`, `ν_e` with `q`. -/
noncomputable def chargedSquare (γ : Fin 4 → Matrix n n ℂ) (G : ℝ)
    (uμ : Momentum → Fin 2 → n → ℂ) (uν : Fin 2 → n → ℂ) (uνe : Momentum → Fin 2 → n → ℂ)
    (ue : Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  2⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d, normSq (muonAmplitude γ G (uμ p a) (uν b) (uνe q c) (ue d))

/-- The factor `M²/(M² - t)` by which the propagator of the W boson of mass `M` changes the
amplitude, `t` the square of the momentum transferred from the neutrino of momentum `k` to the
muon of momentum `p`. -/
noncomputable def wPropagator (M : ℝ) (k p : Momentum) : ℝ :=
  M ^ 2 / (M ^ 2 - minkowski (fourMomentum 0 k - fourMomentum 0 p)
    (fourMomentum 0 k - fourMomentum 0 p))

/-- For particles without mass `-t = 2 (|k||p| - k·p)`. -/
theorem minkowski_transfer (k p : Momentum) :
    minkowski (fourMomentum 0 k - fourMomentum 0 p) (fourMomentum 0 k - fourMomentum 0 p)
      = -(2 * (‖k‖ * ‖p‖ - ⟪k, p⟫)) := by
  have h : ∀ x : Momentum, particleEnergy 0 x = ‖x‖ := fun x =>
    shellEnergy_zero_left (norm_nonneg _)
  simp only [map_sub, LinearMap.sub_apply, minkowski_fourMomentum, h, real_inner_self_eq_norm_sq,
    real_inner_comm k p]
  ring

/-- **The squared amplitude in the centre of momentum frame** does not depend on the angle. -/
theorem chargedSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (G : ℝ)
    (k p : Momentum) {uμ uνe : Momentum → Fin 2 → n → ℂ} {uν ue : Fin 2 → n → ℂ}
    (hμ : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uμ p))
    (hν : IsSpinorPair γ 0 (fourMomentum 0 k) uν)
    (hνe : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (uνe q))
    (he : IsSpinorPair γ 0 (fourMomentum 0 (-k)) ue) :
    chargedSquare γ G uμ uν uνe ue p (-p) = 256 * G ^ 2 * ‖k‖ ^ 2 * ‖p‖ ^ 2 := by
  have hE : ∀ x : Momentum, particleEnergy 0 x = ‖x‖ := fun x =>
    shellEnergy_zero_left (norm_nonneg _)
  have hself : ∀ x : Momentum,
      minkowski (fourMomentum 0 x) (fourMomentum 0 (-x)) = 2 * ‖x‖ ^ 2 := fun x => by
    rw [minkowski_fourMomentum, inner_neg_right, hE, hE, norm_neg, real_inner_self_eq_norm_sq]
    ring
  have h1 := sum_normSq_muonAmplitude h hcard G 0 0 k p (-p) (-k) hν (hμ p) (hνe (-p)) he
  have h2 : minkowski (fourMomentum 0 (-p)) (fourMomentum 0 p) = 2 * ‖p‖ ^ 2 := by
    rw [minkowski_comm, hself]
  rw [chargedSquare, h1, hself, h2]
  ring

/-- **The cross section with Fermi's coupling**: `σ = G² s/π`. -/
theorem isCrossSection_fermi_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (G : ℝ)
    {s σ : ℝ} (hs : 0 < s) {k : Momentum} (hk : ‖k‖ = √s / 2)
    {uμ uνe : Momentum → Fin 2 → n → ℂ} {uν ue : Fin 2 → n → ℂ}
    (hμ : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uμ p))
    (hν : IsSpinorPair γ 0 (fourMomentum 0 k) uν)
    (hνe : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (uνe q))
    (he : IsSpinorPair γ 0 (fourMomentum 0 (-k)) ue) :
    IsCrossSection s 0 0 (chargedSquare γ G uμ uν uνe ue) σ ↔ σ = G ^ 2 * s / π := by
  have hk0 : 0 < ‖k‖ := hk ▸ div_pos (sqrt_pos.2 hs) two_pos
  set u : Momentum := ‖k‖⁻¹ • k with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk0.ne']
  have hks : ‖k‖ ^ 2 = s / 4 := by
    rw [hk, div_pow, sq_sqrt hs.le]
    ring
  rw [isCrossSection_massless_angle_iff hs hu1 (g := fun _ _ => 16 * G ^ 2 * s)
    measurable_const (fun ρ => ⟨ρ ^ 2 * |16 * G ^ 2 * s|, fun r z h0 hr _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le hr 2) (abs_nonneg _)⟩)
    (fun p hp => ?_) (by fun_prop)]
  · rw [intervalIntegral.integral_const, smul_eq_mul,
      show (1 - -1) * (16 * G ^ 2 * s) / (32 * π) = G ^ 2 * s / π by
        have := pi_ne_zero
        field_simp
        ring]
  · have := norm_ne_zero_iff.2 hp
    rw [chargedSquare_eq h hcard G k p hμ hν hνe he, hks]
    field_simp
    ring

/-- **Fermi's cross section grows without limit**: even `σ s` tends to infinity, whereas the
cross section of a single partial wave is at most a constant divided by `s`. -/
theorem tendsto_fermiCrossSection_mul_atTop {G : ℝ} (hG : G ≠ 0) :
    Tendsto (fun s : ℝ => G ^ 2 * s / π * s) atTop atTop := by
  have h : (fun s : ℝ => G ^ 2 * s / π * s) = fun s => G ^ 2 / π * s ^ 2 := by
    funext s
    ring
  rw [h]
  exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop (div_pos (by positivity) pi_pos)

/-- **The cross section with the exchange of a W boson**: `σ = G² s M²/(π (s + M²))`. -/
theorem isCrossSection_wExchange_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (G : ℝ)
    {s M σ : ℝ} (hs : 0 < s) (hM : 0 < M) {k : Momentum} (hk : ‖k‖ = √s / 2)
    {uμ uνe : Momentum → Fin 2 → n → ℂ} {uν ue : Fin 2 → n → ℂ}
    (hμ : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uμ p))
    (hν : IsSpinorPair γ 0 (fourMomentum 0 k) uν)
    (hνe : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (uνe q))
    (he : IsSpinorPair γ 0 (fourMomentum 0 (-k)) ue) :
    IsCrossSection s 0 0 (fun p q => wPropagator M k p ^ 2
        * chargedSquare γ G uμ uν uνe ue p q) σ
      ↔ σ = G ^ 2 * s * M ^ 2 / (π * (s + M ^ 2)) := by
  have hrt : 0 < √s := sqrt_pos.2 hs
  have hk0 : 0 < ‖k‖ := hk ▸ div_pos hrt two_pos
  have hM2 : 0 < M ^ 2 := pow_pos hM 2
  set u : Momentum := ‖k‖⁻¹ • k with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk0.ne']
  have hks : ‖k‖ ^ 2 = s / 4 := by
    rw [hk, div_pow, sq_sqrt hs.le]
    ring
  set g : ℝ → ℝ → ℝ := fun r z =>
    16 * G ^ 2 * s * (M ^ 2 / max (M ^ 2 + 2 * ‖k‖ * r * (1 - z)) (M ^ 2)) ^ 2 with hg
  have hgc : Continuous (Function.uncurry g) := by
    have h1 : Continuous fun v : ℝ × ℝ =>
        M ^ 2 / max (M ^ 2 + 2 * ‖k‖ * v.1 * (1 - v.2)) (M ^ 2) :=
      continuous_const.div (by fun_prop) fun v => (hM2.trans_le (le_max_right _ _)).ne'
    exact continuous_const.mul (h1.pow 2)
  have hg1 : ∀ r z, |g r z| ≤ 16 * G ^ 2 * s := by
    intro r z
    have h1 : 0 ≤ M ^ 2 / max (M ^ 2 + 2 * ‖k‖ * r * (1 - z)) (M ^ 2) :=
      div_nonneg hM2.le (hM2.le.trans (le_max_right _ _))
    have h2 : M ^ 2 / max (M ^ 2 + 2 * ‖k‖ * r * (1 - z)) (M ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (le_max_right _ _) (hM2.le.trans (le_max_right _ _))
    have h3 : 0 ≤ 16 * G ^ 2 * s := by positivity
    rw [abs_of_nonneg (mul_nonneg h3 (sq_nonneg _))]
    exact mul_le_of_le_one_right h3 (pow_le_one₀ h1 h2)
  have hcont : Continuous fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z :=
    (continuous_pow 2).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc _ _)
  rw [isCrossSection_massless_angle_iff hs hu1 (g := g) hgc.measurable
    (fun ρ => ⟨ρ ^ 2 * (16 * G ^ 2 * s), fun r z h0 hr _ =>
      mul_le_mul (pow_le_pow_left₀ h0.le hr 2) (hg1 r z) (abs_nonneg _) (sq_nonneg _)⟩)
    (fun p hp => ?_) hcont.continuousAt]
  · have hint : ∫ z in (-1 : ℝ)..1, g (√s / 2) z = 32 * G ^ 2 * s * M ^ 2 / (s + M ^ 2) := by
      have hpos : ∀ z ∈ uIcc (-1 : ℝ) 1, 0 < M ^ 2 + s / 2 * (1 - z) := by
        intro z hz
        rw [uIcc_of_le (by norm_num)] at hz
        exact add_pos_of_pos_of_nonneg hM2
          (mul_nonneg (div_nonneg hs.le two_pos.le) (sub_nonneg.2 hz.2))
      have heq : EqOn (g (√s / 2))
          (fun z => 16 * G ^ 2 * s * M ^ 4 * ((M ^ 2 + s / 2 * (1 - z)) ^ 2)⁻¹)
          (uIcc (-1) 1) := by
        intro z hz
        have h1 : 2 * ‖k‖ * (√s / 2) = s / 2 := by
          rw [hk]
          linear_combination (1 / 2 : ℝ) * sq_sqrt hs.le
        have h2 : M ^ 2 ≤ M ^ 2 + s / 2 * (1 - z) := by
          rw [uIcc_of_le (by norm_num)] at hz
          exact le_add_of_nonneg_right
            (mul_nonneg (div_nonneg hs.le two_pos.le) (sub_nonneg.2 hz.2))
        simp only [hg, h1, max_eq_left h2]
        rw [div_pow, ← pow_mul]
        ring
      have hd : ∀ z ∈ uIcc (-1 : ℝ) 1, HasDerivAt
          (fun z => 16 * G ^ 2 * s * M ^ 4 * (2 / s) * (M ^ 2 + s / 2 * (1 - z))⁻¹)
          (16 * G ^ 2 * s * M ^ 4 * ((M ^ 2 + s / 2 * (1 - z)) ^ 2)⁻¹) z := by
        intro z hz
        have h1 : HasDerivAt (fun z => M ^ 2 + s / 2 * (1 - z)) (-(s / 2)) z := by
          simpa using (((hasDerivAt_id' z).const_sub 1).const_mul (s / 2)).const_add (M ^ 2)
        refine ((h1.fun_inv (hpos z hz).ne').const_mul
          (16 * G ^ 2 * s * M ^ 4 * (2 / s))).congr_deriv ?_
        have := hs.ne'
        have := (hpos z hz).ne'
        field_simp
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
      · have e1 : M ^ 2 + s / 2 * (1 - 1) = M ^ 2 := by ring
        have e2 : M ^ 2 + s / 2 * (1 - -1) = s + M ^ 2 := by ring
        have h3 : (s + M ^ 2) ≠ 0 := (add_pos hs hM2).ne'
        have := hs.ne'
        have := hM.ne'
        rw [e1, e2]
        field_simp
        ring
      · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
          (ContinuousOn.inv₀ (by fun_prop) fun z hz => ?_))
        exact pow_ne_zero 2 (hpos z hz).ne'
    rw [hint, show 32 * G ^ 2 * s * M ^ 2 / (s + M ^ 2) / (32 * π)
        = G ^ 2 * s * M ^ 2 / (π * (s + M ^ 2)) by
      have := pi_ne_zero
      have : s + M ^ 2 ≠ 0 := (add_pos hs hM2).ne'
      field_simp]
  · have hp0 := norm_ne_zero_iff.2 hp
    have hz : ⟪u, p⟫ / ‖p‖ ≤ 1 := by
      refine (div_le_one (norm_pos_iff.2 hp)).2 ((real_inner_le_norm u p).trans ?_)
      rw [hu1, one_mul]
    have ht : M ^ 2 - minkowski (fourMomentum 0 k - fourMomentum 0 p)
          (fourMomentum 0 k - fourMomentum 0 p)
        = M ^ 2 + 2 * ‖k‖ * ‖p‖ * (1 - ⟪u, p⟫ / ‖p‖) := by
      rw [minkowski_transfer, hu, real_inner_smul_left]
      have := hk0.ne'
      field_simp
      ring
    have hmax : M ^ 2 ≤ M ^ 2 + 2 * ‖k‖ * ‖p‖ * (1 - ⟪u, p⟫ / ‖p‖) :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.2 hz))
    simp only [chargedSquare_eq h hcard G k p hμ hν hνe he, wPropagator, ht, hg,
      max_eq_left hmax, hks]
    field_simp
    ring

/-- **At high energies** the cross section tends to `G² M²/π`. -/
theorem tendsto_wCrossSection_atTop (G M : ℝ) :
    Tendsto (fun s : ℝ => G ^ 2 * s * M ^ 2 / (π * (s + M ^ 2))) atTop
      (𝓝 (G ^ 2 * M ^ 2 / π)) := by
  have h : Tendsto (fun s : ℝ => G ^ 2 * M ^ 2 / π * (1 - M ^ 2 * (s + M ^ 2)⁻¹)) atTop
      (𝓝 (G ^ 2 * M ^ 2 / π * (1 - M ^ 2 * 0))) :=
    ((((tendsto_atTop_add_const_right _ _ tendsto_id).inv_tendsto_atTop).const_mul _).const_sub
      _).const_mul _
  rw [mul_zero, sub_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have : s + M ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hs (sq_nonneg _)).ne'
  have := pi_ne_zero
  field_simp
  ring

/-- **For a heavy boson** the cross section is that of Fermi's theory. -/
theorem tendsto_wCrossSection_heavy (G s : ℝ) :
    Tendsto (fun M : ℝ => G ^ 2 * s * M ^ 2 / (π * (s + M ^ 2))) atTop
      (𝓝 (G ^ 2 * s / π)) := by
  have hM : Tendsto (fun M : ℝ => s + M ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have h : Tendsto (fun M : ℝ => G ^ 2 * s / π * (1 - s * (s + M ^ 2)⁻¹)) atTop
      (𝓝 (G ^ 2 * s / π * (1 - s * 0))) :=
    ((hM.inv_tendsto_atTop.const_mul _).const_sub _).const_mul _
  rw [mul_zero, sub_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hM.eventually_gt_atTop 0] with M hM0
  have := hM0.ne'
  have := pi_ne_zero
  field_simp
  ring

/-! ### The vacuum value of the Higgs field -/

/-- Fermi's constant from the exchange of a W boson of coupling `g` at small momentum transfer:
`G/√2 = g²/(8 M_W²)`. -/
noncomputable def fermiCouplingOfW (g v : ℝ) : ℝ := √2 * (g ^ 2 / (8 * wMass g v ^ 2))

/-- **`G = 1/(√2 v²)`**, independent of the coupling. -/
theorem fermiCouplingOfW_eq {g : ℝ} (hg : g ≠ 0) (v : ℝ) :
    fermiCouplingOfW g v = 1 / (√2 * v ^ 2) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have h0 : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
  rcases eq_or_ne v 0 with hv | hv
  · simp [fermiCouplingOfW, wMass, hv]
  rw [fermiCouplingOfW, wMass]
  field_simp
  linear_combination (4 : ℝ) * h2

/-- **The vacuum value of the Higgs field from the lifetime of the muon**: if the decay
`μ⁻ → e⁻ ν̄ ν` through a W boson has the rate `Γ`, then `v⁴ = m⁵/(384 π³ Γ)`. -/
theorem vacuum_value_of_muon_lifetime (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {g v M Γ : ℝ} (hg : g ≠ 0) (hv0 : v ≠ 0) (hM : 0 < M) {uμ : Fin 2 → n → ℂ}
    {uν ue w : Momentum → Fin 2 → n → ℂ} (hμ : IsSpinorPair γ M (fourMomentum M 0) uμ)
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue q))
    (hw : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (w k))
    (hΓ : IsDecayRate₃ M 0 0 0 (muonSquare γ (fermiCouplingOfW g v) uμ uν ue w) Γ) :
    v ^ 4 = M ^ 5 / (384 * π ^ 3 * Γ) := by
  rw [isDecayRate_muon_iff h hcard _ hM hμ hν he hw, fermiCouplingOfW_eq hg] at hΓ
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have := pi_ne_zero
  have := hM.ne'
  have : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
  rw [hΓ]
  field_simp
  rw [h2]
  ring

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
