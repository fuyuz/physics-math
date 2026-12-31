module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PhysicsMath.Mathematics.ArtanhTail
public import PhysicsMath.ParticlePhysics.PairProcesses.AnnihilationCrossSection

/-!
# Pair creation by two photons, `γ γ → e⁻ e⁺`

Two photons with the energies `ω₁`, `ω₂` whose directions make the angle `θ` can turn into an
electron and a positron exactly if `ω₁ω₂(1 - cos θ) ≥ 2m²`; one photon alone cannot. The golden
rule gives the cross section of Breit and Wheeler, with `β` the speed of each particle in the
centre of momentum frame, `s = 4m²/(1 - β²)`:

`σ = (πα²/2m²) (1 - β²) [(3 - β⁴) ln((1 + β)/(1 - β)) - 2β(2 - β²)]`.

It is `2β²` times the cross section of the annihilation (detailed balance), vanishes at the
threshold and for `β → 1`, and is below `0.26` of Thomson's cross section `8πα²/3m²`.

## Physical assumptions
The golden rule (`DecaysAndCollisions/Postulates.lean`), the free Dirac equation, and as the square
of the amplitude of `γ γ → e⁻ e⁺` that of the reversed process, `annihilationSquare`, an input
(the amplitude of the reversed process is the complex conjugate). Lowest order; no Coulomb
attraction between the outgoing particles.

## Main definitions
- `pairCreationCrossSection`, `pairCreationSquare`

## Main results
- `exists_pair_iff`: **the threshold**
- `not_exists_pair_of_one_photon`: a single photon cannot make a pair, nor a pair a single photon
- `exists_pair_cosmicBackground`: the threshold on a photon of the cosmic background
- `isCrossSection_pairCreation_iff`: **the cross section of Breit and Wheeler**
- `pairCreationCrossSection_eq_annihilation`: detailed balance
- `tendsto_pairCreationCrossSection_zero`, `tendsto_pairCreationCrossSection_one`,
  `pairCreationCrossSection_lt_thomson`

## References
- G. Breit, J. A. Wheeler, *Collision of Two Light Quanta*, Phys. Rev. **46**, 1087 (1934)
- R. J. Gould, G. P. Schréder, *Pair Production in Photon-Photon Collisions*, Phys. Rev. **155**,
  1404 (1967)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.PairProcesses

open Matrix Complex MeasureTheory Set Filter Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Topology RealInnerProductSpace

/-! ### The threshold -/

/-- A vector of length one that is perpendicular to a given momentum. -/
private theorem exists_unit_orthogonal (P : Momentum) : ∃ e : Momentum, ‖e‖ = 1 ∧ ⟪P, e⟫ = 0 := by
  have h : (ℝ ∙ P)ᗮ ≠ ⊥ := by
    intro h0
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ P)
    have h2 := finrank_span_le_card (R := ℝ) ({P} : Set Momentum)
    rw [h0, finrank_bot, finrank_euclideanSpace_fin] at h1
    simp only [Set.toFinset_singleton, Finset.card_singleton] at h2
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm (𝕜 := ℝ) hv0, ?_⟩
  rw [real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv, mul_zero]

/-- **The threshold of pair creation**: two photons with the momenta `k₁`, `k₂` can turn into two
particles of mass `m` exactly if `ω₁ω₂ - k₁·k₂ = ω₁ω₂(1 - cos θ) ≥ 2m²`. -/
theorem exists_pair_iff (m : ℝ) (k₁ k₂ : Momentum) :
    (∃ p q : Momentum, p + q = k₁ + k₂ ∧ particleEnergy m p + particleEnergy m q = ‖k₁‖ + ‖k₂‖)
      ↔ 2 * m ^ 2 ≤ ‖k₁‖ * ‖k₂‖ - ⟪k₁, k₂⟫ := by
  have hsq : (‖k₁‖ + ‖k₂‖) ^ 2 - ‖k₁ + k₂‖ ^ 2 = 2 * (‖k₁‖ * ‖k₂‖ - ⟪k₁, k₂⟫) := by
    rw [norm_add_sq_real]
    ring
  constructor
  · rintro ⟨p, q, hmom, hE⟩
    have h1 := sq_mass_le_minkowski_fourMomentum m p q
    rw [minkowski_fourMomentum] at h1
    have h2 : ∀ r : Momentum, particleEnergy m r ^ 2 = ‖r‖ ^ 2 + m ^ 2 := fun r =>
      shellEnergy_sq m ‖r‖
    have h3 : (particleEnergy m p + particleEnergy m q) ^ 2 - ‖p + q‖ ^ 2
        = 2 * m ^ 2 + 2 * (particleEnergy m p * particleEnergy m q - ⟪p, q⟫) := by
      rw [norm_add_sq_real]
      linear_combination h2 p + h2 q
    rw [hmom, hE, hsq] at h3
    linarith
  · intro h
    set P := k₁ + k₂ with hP
    set E := ‖k₁‖ + ‖k₂‖ with hE
    have hE0 : 0 ≤ E := by positivity
    have hr : 0 ≤ (E ^ 2 - ‖P‖ ^ 2) / 4 - m ^ 2 := by
      linarith
    obtain ⟨e, he, hPe⟩ := exists_unit_orthogonal P
    set ρ := √((E ^ 2 - ‖P‖ ^ 2) / 4 - m ^ 2) with hρ
    have hρ2 : ρ ^ 2 = (E ^ 2 - ‖P‖ ^ 2) / 4 - m ^ 2 := sq_sqrt hr
    have hen : ∀ s : ℝ, s ^ 2 = ρ ^ 2 →
        particleEnergy m ((2⁻¹ : ℝ) • P + s • e) = E / 2 := by
      intro s hs
      have h1 : ‖(2⁻¹ : ℝ) • P + s • e‖ ^ 2 + m ^ 2 = (E / 2) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hPe, he,
          hs, hρ2]
        ring
      rw [particleEnergy, shellEnergy, h1, sqrt_sq (by positivity)]
    refine ⟨(2⁻¹ : ℝ) • P + ρ • e, (2⁻¹ : ℝ) • P + (-ρ) • e, by module, ?_⟩
    rw [hen ρ rfl, hen (-ρ) (neg_sq ρ), add_halves]

/-- **One photon cannot turn into a pair of massive particles**, nor such a pair into one
photon. -/
theorem not_exists_pair_of_one_photon {m : ℝ} (hm : m ≠ 0) (k : Momentum) :
    ¬∃ p q : Momentum, p + q = k ∧ particleEnergy m p + particleEnergy m q = ‖k‖ := by
  intro h
  have h1 := (exists_pair_iff m k 0).1 (by simpa using h)
  rw [norm_zero, mul_zero, inner_zero_right, sub_zero] at h1
  have := pow_two_pos_of_ne_zero hm
  linarith

/-- **The threshold on the cosmic background**, head on, with energies in eV: a photon of at least
`4.2·10¹⁴ eV` can make a pair with a photon of the energy `6.34·10⁻⁴ eV`, one of at most
`4.1·10¹⁴ eV` cannot. -/
theorem exists_pair_cosmicBackground {u : Momentum} (hu : ‖u‖ = 1) {ω : ℝ} (hω : 0 ≤ ω) :
    (4.2e14 ≤ ω → ∃ p q : Momentum, p + q = ω • u + (-(6.34e-4 : ℝ)) • u ∧
      particleEnergy 510998.95 p + particleEnergy 510998.95 q
        = ‖ω • u‖ + ‖(-(6.34e-4 : ℝ)) • u‖) ∧
    (ω ≤ 4.1e14 → ¬∃ p q : Momentum, p + q = ω • u + (-(6.34e-4 : ℝ)) • u ∧
      particleEnergy 510998.95 p + particleEnergy 510998.95 q
        = ‖ω • u‖ + ‖(-(6.34e-4 : ℝ)) • u‖) := by
  have h : ‖ω • u‖ * ‖(-(6.34e-4 : ℝ)) • u‖ - ⟪ω • u, (-(6.34e-4 : ℝ)) • u⟫
      = 2 * (ω * 6.34e-4) := by
    rw [norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, Real.norm_of_nonneg hω, norm_neg,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6.34e-4)]
    ring
  constructor
  · intro h1
    refine (exists_pair_iff _ _ _).2 ?_
    rw [h]
    norm_num
    linarith
  · intro h1 h2
    have h3 := (exists_pair_iff _ _ _).1 h2
    rw [h] at h3
    norm_num at h3
    linarith

/-! ### The cross section -/

/-- The cross section of Breit and Wheeler for the fine structure constant `α`, the mass `m` and
the speed `β` of each of the two particles in the centre of momentum frame. -/
noncomputable def pairCreationCrossSection (α m β : ℝ) : ℝ :=
  π * α ^ 2 / (2 * m ^ 2) * (1 - β ^ 2)
    * ((3 - β ^ 4) * Real.log ((1 + β) / (1 - β)) - 2 * β * (2 - β ^ 2))

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The square of the amplitude of `γ γ → e⁻ e⁺` in the centre of momentum frame, averaged over
the polarizations of the photons and summed over the spins of the pair: that of the reversed
process. The photons have the momenta `k` and `-k`, the electron `p` (spinors `u p`), the
positron `q` (spinors `v q`). -/
noncomputable def pairCreationSquare (γ : Fin 4 → Matrix n n ℂ) (e m : ℝ) (k : Momentum)
    (u v : Momentum → Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  annihilationSquare γ e m (fourMomentum m p) (fourMomentum 0 k) (fourMomentum 0 (-k)) (v q) (u p)

/-- The density of states as a function of the length `r` of the momentum of the electron and of
its cosine `z` with the momentum of a photon of energy `ω`. -/
private noncomputable def pairDensity (e m ω r z : ℝ) : ℝ :=
  -comptonPoly e m (-(ω * (shellEnergy m r - r * z))) (ω * (shellEnergy m r + r * z))
      (-(2 * ω ^ 2)) (-(shellEnergy m r ^ 2 + r ^ 2)) (ω * (shellEnergy m r + r * z))
      (-(ω * (shellEnergy m r - r * z)))
    / (4 * shellEnergy m r ^ 2)

private theorem shellEnergy_add_pos {m r z : ℝ} (hm : 0 < m) (hz : z ∈ Icc (-1 : ℝ) 1) :
    0 < shellEnergy m r - r * z ∧ 0 < shellEnergy m r + r * z := by
  have h1 : |r| < shellEnergy m r := by
    refine (pow_lt_pow_iff_left₀ (abs_nonneg r) (shellEnergy_nonneg m r) two_ne_zero).1 ?_
    rw [sq_abs, shellEnergy_sq]
    exact lt_add_of_pos_right _ (pow_pos hm 2)
  have h2 : |r * z| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (abs_le.2 hz)
  have h3 := abs_lt.1 (h2.trans_lt h1)
  exact ⟨by linarith, by linarith⟩

private theorem continuousOn_pairDensity (e : ℝ) {m ω ρ : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    ContinuousOn (fun v : ℝ × ℝ => v.1 ^ 2 * pairDensity e m ω v.1 v.2)
      (Icc (-1) ρ ×ˢ Icc (-1 : ℝ) 1) := by
  have h1 : ∀ v ∈ Icc (-1) ρ ×ˢ Icc (-1 : ℝ) 1,
      2 * -(ω * (shellEnergy m v.1 - v.1 * v.2)) ≠ 0 := fun v hv =>
    mul_ne_zero two_ne_zero (neg_ne_zero.2 (mul_pos hω (shellEnergy_add_pos hm hv.2).1).ne')
  have h2 : ∀ v ∈ Icc (-1) ρ ×ˢ Icc (-1 : ℝ) 1,
      2 * (ω * (shellEnergy m v.1 + v.1 * v.2)) ≠ 0 := fun v hv =>
    mul_ne_zero two_ne_zero (mul_pos hω (shellEnergy_add_pos hm hv.2).2).ne'
  have h3 : ∀ v ∈ Icc (-1) ρ ×ˢ Icc (-1 : ℝ) 1, 4 * shellEnergy m v.1 ^ 2 ≠ 0 := fun v _ => by
    have : 0 < shellEnergy m v.1 := by
      rw [shellEnergy]
      exact sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hm 2))
    positivity
  unfold pairDensity comptonPoly
  fun_prop (disch := assumption)

private theorem measurable_pairDensity (e m ω : ℝ) :
    Measurable (Function.uncurry (pairDensity e m ω)) := by
  unfold Function.uncurry pairDensity comptonPoly
  fun_prop

/-- The density of states of `γ γ → e⁻ e⁺` in polar coordinates around the momentum of a
photon. -/
private theorem pairCreationSquare_div_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e : ℝ) {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) {k : Momentum} (hk : ‖k‖ = ω)
    {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ m (fourMomentum m p) (u p))
    (hv : ∀ q, IsSpinorPair γ (-m) (fourMomentum m q) (v q)) {p : Momentum} (hp : p ≠ 0) :
    pairCreationSquare γ e m k u v p (-p) / (4 * particleEnergy m p * particleEnergy m (-p))
      = pairDensity e m ω ‖p‖ (⟪ω⁻¹ • k, p⟫ / ‖p‖) := by
  set r := ‖p‖ with hr
  set z := ⟪ω⁻¹ • k, p⟫ / r with hz
  set E := shellEnergy m r with hE
  have hr0 : 0 < r := norm_pos_iff.2 hp
  have hkp : ⟪k, p⟫ = ω * r * z := by
    rw [hz, real_inner_smul_left]
    have := hω.ne'
    have := hr0.ne'
    field_simp
  have hEp : particleEnergy m p = E := by rw [particleEnergy, ← hr, hE]
  have hEp' : particleEnergy m (-p) = E := by rw [particleEnergy_neg, hEp]
  have hEk : particleEnergy 0 k = ω := by rw [particleEnergy_massless, hk]
  have hEk' : particleEnergy 0 (-k) = ω := by rw [particleEnergy_neg, hEk]
  have h1 := annihilationSquare_eq_poly (e := e) h hcard hm (a := fourMomentum m p)
    (k₁ := fourMomentum 0 k) (k₂ := fourMomentum 0 (-k)) (fourMomentum m (-p))
    (minkowski_fourMomentum_self _ _)
    (by rw [minkowski_fourMomentum_self, zero_pow two_ne_zero])
    (by rw [minkowski_fourMomentum_self, zero_pow two_ne_zero])
    (spinSum_fourMomentum h hcard rfl (hu p))
    (by
      rw [spinSum_fourMomentum h hcard (neg_sq m) (hv (-p)), ofReal_neg, neg_smul,
        ← sub_eq_add_neg])
  have m1 : minkowski (fourMomentum m p) (fourMomentum 0 k) = ω * (E - r * z) := by
    rw [minkowski_fourMomentum, hEp, hEk, real_inner_comm, hkp]
    ring
  have m2 : minkowski (fourMomentum m p) (fourMomentum 0 (-k)) = ω * (E + r * z) := by
    rw [minkowski_fourMomentum, hEp, hEk', inner_neg_right, real_inner_comm, hkp]
    ring
  have m3 : minkowski (fourMomentum 0 k) (fourMomentum 0 (-k)) = 2 * ω ^ 2 := by
    rw [minkowski_fourMomentum, hEk, hEk', inner_neg_right, real_inner_self_eq_norm_sq, hk]
    ring
  have m4 : minkowski (fourMomentum m p) (fourMomentum m (-p)) = E ^ 2 + r ^ 2 := by
    rw [minkowski_fourMomentum, hEp, hEp', inner_neg_right, real_inner_self_eq_norm_sq, ← hr]
    ring
  have m5 : minkowski (fourMomentum 0 k) (fourMomentum m (-p)) = ω * (E + r * z) := by
    rw [minkowski_fourMomentum, hEk, hEp', inner_neg_right, hkp]
    ring
  have m6 : minkowski (fourMomentum 0 (-k)) (fourMomentum m (-p)) = ω * (E - r * z) := by
    rw [minkowski_fourMomentum, hEk', hEp', inner_neg_neg, hkp]
    ring
  rw [pairCreationSquare, h1, m1, m2, m3, m4, m5, m6, hEp, hEp', pairDensity, mul_assoc, ← sq]

/-- **The cross section of Breit and Wheeler**: for two photons that collide with the energy
`m/√(1 - β²)` each,
`σ = (πα²/2m²) (1 - β²) [(3 - β⁴) ln((1 + β)/(1 - β)) - 2β(2 - β²)]`, `α = e²/(4π)`. -/
theorem isCrossSection_pairCreation_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e : ℝ) {m β σ : ℝ} (hm : 0 < m) (h0 : 0 < β) (h1 : β < 1) {k : Momentum}
    (hk : ‖k‖ = m / √(1 - β ^ 2)) {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ m (fourMomentum m p) (u p))
    (hv : ∀ q, IsSpinorPair γ (-m) (fourMomentum m q) (v q)) :
    IsCrossSection (4 * m ^ 2 / (1 - β ^ 2)) m m (pairCreationSquare γ e m k u v) σ
      ↔ σ = pairCreationCrossSection (e ^ 2 / (4 * π)) m β := by
  have hμ : 0 < 1 - β ^ 2 := by
    have := pow_lt_one₀ h0.le h1 two_ne_zero
    linarith
  obtain ⟨ω, hω⟩ : ∃ ω, ω = m / √(1 - β ^ 2) := ⟨_, rfl⟩
  have hω0 : 0 < ω := hω ▸ div_pos hm (sqrt_pos.2 hμ)
  have hmω : m ^ 2 = ω ^ 2 * (1 - β ^ 2) := by
    rw [hω, div_pow, sq_sqrt hμ.le, div_mul_cancel₀ _ hμ.ne']
  rw [← hω] at hk
  have hs : 4 * m ^ 2 / (1 - β ^ 2) = 4 * ω ^ 2 := by
    rw [hmω]
    have := hμ.ne'
    field_simp
  have hrs : √(4 * ω ^ 2) = 2 * ω := by
    rw [show 4 * ω ^ 2 = (2 * ω) ^ 2 by ring, sqrt_sq (by positivity)]
  have hR : √(4 * ω ^ 2 / 4 - m ^ 2) = β * ω := by
    have h2 : 4 * ω ^ 2 / 4 - m ^ 2 = (β * ω) ^ 2 := by
      rw [hmω]
      ring
    rw [h2, sqrt_sq (by positivity)]
  have hq0 : 0 < β * ω := mul_pos h0 hω0
  have hsh : shellEnergy m (β * ω) = ω := by
    have h2 : (β * ω) ^ 2 + m ^ 2 = ω ^ 2 := by
      rw [hmω]
      ring
    rw [shellEnergy, h2, sqrt_sq hω0.le]
  set w : Momentum := ω⁻¹ • k with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_smul, hk, norm_inv, Real.norm_of_nonneg hω0.le, inv_mul_cancel₀ hω0.ne']
  have hgC : ∀ ρ, ∃ C, ∀ r z, 0 < r → r ≤ ρ → z ∈ Icc (-1 : ℝ) 1 →
      r ^ 2 * |pairDensity e m ω r z| ≤ C := by
    intro ρ
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := ρ)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (continuousOn_pairDensity e (ρ := ρ) hm hω0)
    refine ⟨C, fun r z hr hrρ hz => ?_⟩
    have h3 := hC (r, z) ⟨⟨by linarith, hrρ⟩, hz⟩
    rwa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)] at h3
  have hshell : ∫ z in (-1 : ℝ)..1, pairDensity e m ω (β * ω) z = e ^ 4 / (2 * ω ^ 2)
      * (2 * ((3 - β ^ 4) / β * Real.log ((1 + β) / (1 - β)) - 2 * (2 - β ^ 2))) := by
    rw [← integral_annihilationAngular h0 h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by norm_num)] at hz
    simp only [pairDensity, hsh]
    rw [annihilationPoly_shell e hω0 h0.le h1 hmω hz]
    ring
  have hcont : ContinuousAt (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, pairDensity e m ω r z)
      (β * ω) := by
    have h2 := continuousAt_intervalIntegral_of_continuousOn_prod (r := β * ω)
      (by norm_num : (-1 : ℝ) ≤ 1) ⟨by linarith, lt_add_one (β * ω)⟩
      (continuousOn_pairDensity e (ρ := β * ω + 1) hm hω0)
    simpa only [intervalIntegral.integral_const_mul] using h2
  have hms : 4 * m ^ 2 < 4 * ω ^ 2 := by
    have h2 : 4 * ω ^ 2 - 4 * m ^ 2 = 4 * (β * ω) ^ 2 := by
      rw [hmω]
      ring
    have := pow_pos hq0 2
    linarith
  rw [hs, isCrossSection_equalMass_angle_iff hm.le hms hw1 (g := pairDensity e m ω)
    (measurable_pairDensity e m ω) hgC
    (fun p hp => pairCreationSquare_div_eq h hcard e hm hω0 hk hu hv hp)
    (by rw [hR]; exact hcont), hR, hrs, hshell]
  refine Eq.congr_right ?_
  rw [pairCreationCrossSection, hmω]
  have := pi_ne_zero
  have := hω0.ne'
  have := h0.ne'
  have := hμ.ne'
  field_simp

/-! ### Properties -/

/-- **Detailed balance**: the cross section of pair creation is `2β²` times that of the
annihilation. -/
theorem pairCreationCrossSection_eq_annihilation (α m : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    pairCreationCrossSection α m β = 2 * β ^ 2 * annihilationCrossSection α m β := by
  rw [pairCreationCrossSection, annihilationCrossSection]
  field_simp
  ring

/-- The cross section vanishes at the threshold, `β → 0`. -/
theorem tendsto_pairCreationCrossSection_zero (α m : ℝ) :
    Tendsto (pairCreationCrossSection α m) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (pairCreationCrossSection α m) 0 := by
    have h1 : ContinuousAt (fun β : ℝ => Real.log ((1 + β) / (1 - β))) 0 :=
      (hasDerivAt_log_one_add_div_one_sub (by norm_num) one_pos).continuousAt
    unfold pairCreationCrossSection
    fun_prop
  have e : pairCreationCrossSection α m 0 = 0 := by simp [pairCreationCrossSection]
  simpa only [e] using h.tendsto

/-- The cross section vanishes for high energies, `β → 1`. -/
theorem tendsto_pairCreationCrossSection_one (α m : ℝ) :
    Tendsto (pairCreationCrossSection α m) (𝓝[<] 1) (𝓝 0) := by
  set f : ℝ → ℝ := fun β => π * α ^ 2 / (2 * m ^ 2)
    * ((3 - β ^ 4) * ((1 - β ^ 2) * Real.log (1 + β) - (1 + β) * ((1 - β) * Real.log (1 - β)))
      - 2 * β * (2 - β ^ 2) * (1 - β ^ 2)) with hf
  have h1 : ContinuousAt (fun β : ℝ => (1 - β) * Real.log (1 - β)) 1 :=
    (Real.continuous_mul_log.comp (continuous_sub_left 1)).continuousAt
  have h2 : ContinuousAt (fun β : ℝ => Real.log (1 + β)) 1 :=
    (continuousAt_const.add continuousAt_id).log (by norm_num)
  have h3 : ContinuousAt f 1 := by
    rw [hf]
    fun_prop
  have e : f 1 = 0 := by norm_num [hf]
  have h4 : Tendsto f (𝓝[<] 1) (𝓝 0) := e ▸ h3.tendsto.mono_left nhdsWithin_le_nhds
  refine h4.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with β hβ
  have hp : (1 : ℝ) + β ≠ 0 := by linarith [hβ.1]
  have hm : (1 : ℝ) - β ≠ 0 := (sub_pos.2 hβ.2).ne'
  rw [hf, pairCreationCrossSection, Real.log_div hp hm]
  ring

/-- A polynomial inequality on `[0, 1]`, proved with Bernstein's form on three intervals. -/
private theorem pairBound_poly {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ 277 / 200 - 2 * x - 2 * x ^ 3 + 24 / 5 * x ^ 5 - 104 / 105 * x ^ 7
      - 4 / 15 * x ^ 9 - 4 / 35 * x ^ 11 := by
  rcases le_or_gt x (1/2) with hb0 | ha0
  · have u : 0 ≤ x - 0 := by linarith
    have v : 0 ≤ 1/2 - x := by linarith
    have key : 0 ≤ 70912/25 * (x - 0) ^ 0 * (1/2 - x) ^ 11 +
        728832/25 * (x - 0) ^ 1 * (1/2 - x) ^ 10 +
        677632/5 * (x - 0) ^ 2 * (1/2 - x) ^ 9 +
        1876736/5 * (x - 0) ^ 3 * (1/2 - x) ^ 8 +
        3430912/5 * (x - 0) ^ 4 * (1/2 - x) ^ 7 +
        21658624/25 * (x - 0) ^ 5 * (1/2 - x) ^ 6 +
        19188224/25 * (x - 0) ^ 6 * (1/2 - x) ^ 5 +
        49844608/105 * (x - 0) ^ 7 * (1/2 - x) ^ 4 +
        4193024/21 * (x - 0) ^ 8 * (1/2 - x) ^ 3 +
        5672336/105 * (x - 0) ^ 9 * (1/2 - x) ^ 2 +
        4411552/525 * (x - 0) ^ 10 * (1/2 - x) ^ 1 +
        99164/175 * (x - 0) ^ 11 * (1/2 - x) ^ 0 := by
      positivity
    linear_combination key
  rcases le_or_gt x (3/4) with hb1 | ha1
  · have u : 0 ≤ x - 1/2 := by linarith
    have v : 0 ≤ 3/4 - x := by linarith
    have key : 0 ≤ 203087872/175 * (x - 1/2) ^ 0 * (3/4 - x) ^ 11 +
        5535420416/525 * (x - 1/2) ^ 1 * (3/4 - x) ^ 10 +
        4431222784/105 * (x - 1/2) ^ 2 * (3/4 - x) ^ 9 +
        1459844096/15 * (x - 1/2) ^ 3 * (3/4 - x) ^ 8 +
        14876816384/105 * (x - 1/2) ^ 4 * (3/4 - x) ^ 7 +
        3342346752/25 * (x - 1/2) ^ 5 * (3/4 - x) ^ 6 +
        2006473472/25 * (x - 1/2) ^ 6 * (3/4 - x) ^ 5 +
        996907136/35 * (x - 1/2) ^ 7 * (3/4 - x) ^ 4 +
        180030688/35 * (x - 1/2) ^ 8 * (3/4 - x) ^ 3 +
        23607536/35 * (x - 1/2) ^ 9 * (3/4 - x) ^ 2 +
        9157176/25 * (x - 1/2) ^ 10 * (3/4 - x) ^ 1 +
        17065892/175 * (x - 1/2) ^ 11 * (3/4 - x) ^ 0 := by
      positivity
    linear_combination key
  · have u : 0 ≤ x - 3/4 := by linarith
    have v : 0 ≤ 1 - x := by linarith
    have key : 0 ≤ 17065892/175 * (x - 3/4) ^ 0 * (1 - x) ^ 11 +
        311349392/175 * (x - 3/4) ^ 1 * (1 - x) ^ 10 +
        518105856/35 * (x - 3/4) ^ 2 * (1 - x) ^ 9 +
        2442692096/35 * (x - 3/4) ^ 3 * (1 - x) ^ 8 +
        1446047744/7 * (x - 3/4) ^ 4 * (1 - x) ^ 7 +
        10166812672/25 * (x - 3/4) ^ 5 * (1 - x) ^ 6 +
        13706985472/25 * (x - 3/4) ^ 6 * (1 - x) ^ 5 +
        53539766272/105 * (x - 3/4) ^ 7 * (1 - x) ^ 4 +
        33840037888/105 * (x - 3/4) ^ 8 * (1 - x) ^ 3 +
        13896777728/105 * (x - 3/4) ^ 9 * (1 - x) ^ 2 +
        16728457216/525 * (x - 3/4) ^ 10 * (1 - x) ^ 1 +
        597164032/175 * (x - 3/4) ^ 11 * (1 - x) ^ 0 := by
      positivity
    linear_combination key

/-- **The cross section of pair creation is below `0.26` of Thomson's** `8πα²/(3m²)`. -/
theorem pairCreationCrossSection_lt_thomson {α m β : ℝ} (hα : α ≠ 0) (hm : m ≠ 0) (h0 : 0 < β)
    (h1 : β < 1) :
    pairCreationCrossSection α m β < 0.26 * (8 * π * α ^ 2 / (3 * m ^ 2)) := by
  have hμ : 0 < 1 - β ^ 2 := by
    have := pow_lt_one₀ h0.le h1 two_ne_zero
    linarith
  have hL := half_log_div_le_sum_range_add_div h0.le h1 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at hL
  have h4 : 0 ≤ 3 - β ^ 4 := by
    have := pow_le_one₀ h0.le h1.le (n := 4)
    linarith
  have h2 : (1 - β ^ 2) * Real.log ((1 + β) / (1 - β))
      ≤ 2 * ((1 - β ^ 2) * (β + β ^ 3 / 3 + β ^ 5 / 5) + β ^ 7 / 7) := by
    have h3 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * (1 - β ^ 2))
    have e1 : 2 * (1 - β ^ 2) * (1 / 2 * Real.log ((1 + β) / (1 - β)))
        = (1 - β ^ 2) * Real.log ((1 + β) / (1 - β)) := by ring
    rw [e1] at h3
    refine h3.trans (le_of_eq ?_)
    have := hμ.ne'
    field_simp
    ring
  have h5 : (1 - β ^ 2) * ((3 - β ^ 4) * Real.log ((1 + β) / (1 - β)) - 2 * β * (2 - β ^ 2))
      < 104 / 75 := by
    have h6 := mul_le_mul_of_nonneg_left h2 h4
    have h7 := pairBound_poly h0.le h1.le
    linarith
  have hA : 0 < π * α ^ 2 / (2 * m ^ 2) := by
    have := pow_two_pos_of_ne_zero hα
    have := pow_two_pos_of_ne_zero hm
    positivity
  have e : 0.26 * (8 * π * α ^ 2 / (3 * m ^ 2)) = π * α ^ 2 / (2 * m ^ 2) * (104 / 75) := by
    have := hm
    field_simp
    ring
  rw [pairCreationCrossSection, e, mul_assoc]
  exact mul_lt_mul_of_pos_left h5 hA

end PhysicsMath.ParticlePhysics.PairProcesses
