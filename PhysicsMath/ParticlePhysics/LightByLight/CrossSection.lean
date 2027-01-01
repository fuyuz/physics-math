module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.GoldenRuleFrames
public import PhysicsMath.ParticlePhysics.LightByLight.CentreOfMomentum
public import PhysicsMath.ParticlePhysics.StrongFields.VacuumBirefringence

/-!
# The cross section of light by light

In the centre of momentum frame two photons of energy `ω` collide. Averaged over the helicities
of the incoming and summed over those of the outgoing photons, with the factor `½` for the two
identical photons in the total cross section, the golden rule gives

`dσ/dΩ = (1/4)∑|M|²/(64π² s)`, `s = 4ω²`,

and with `K = 3c₁² - 2c₁c₂ + 3c₂²`: `σ = 7Kω⁶/(20π)`. For the loop of the electron this is
`dσ/dΩ = (139 α⁴/(180π)²)(ω⁶/m⁸)(3 + cos²θ)²` and `σ = (973/(10125π)) α⁴ω⁶/m⁸`
(Euler, Kockel; Karplus, Neuman). For visible light (`ω = 1 eV`) the cross section is between
`7·10⁻⁶⁶` and `7.5·10⁻⁶⁶ cm²`: two beams of visible light practically never notice each other.

## Physical assumptions
The golden rule (`DecaysAndCollisions/Postulates.lean`), and the inputs of `Amplitude.lean`: the
Lagrangian of fourth order and its amplitude of first order. The result holds for `ω ≪ m` only, as
far as the Lagrangian describes the loop of the electron.

## Main definitions
- `OutgoingPolarizations`, `scatteringSquare`, `lightCrossSection`,
  `lightDifferentialCrossSection`

## Main results
- `isCrossSection_lightByLight_iff`: **the cross section from the golden rule**
- `sum_normSq_cmAmplitude_div`: the differential cross section
- `lightCrossSection_eq_integral`: `σ = ½ ∫ (dσ/dΩ) dΩ`
- `lightDifferentialCrossSection_electron`, `lightCrossSection_electron`: **139 and 973**
- `lightCrossSection_visible`: **the number for visible light**

## Not covered
The amplitude of one loop at energies comparable to `m` or above, which is needed for the
measurements at the Large Hadron Collider (the scattering was observed by ATLAS and CMS).

## References
- H. Euler, B. Kockel, *Über die Streuung von Licht an Licht nach der Diracschen Theorie*,
  Naturwissenschaften **23**, 246 (1935)
- R. Karplus, M. Neuman, *The scattering of light by light*, Phys. Rev. **83**, 776 (1951)
- ATLAS Collaboration, *Observation of light-by-light scattering in ultraperipheral Pb+Pb
  collisions with the ATLAS detector*, Phys. Rev. Lett. **123**, 052001 (2019)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.LightByLight

open Matrix Complex MeasureTheory Set Filter Metric Real PhysicsMath.Mathematics
  PhysicsMath.Electromagnetism.Electrostatics PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.StrongFields
open scoped Topology RealInnerProductSpace

/-- Polarizations of both helicities for an outgoing photon of every momentum `p`, as an incoming
photon of energy `-|p|` and momentum `-p`. -/
def OutgoingPolarizations (δ : Momentum → Fin 2 → Fin 3 → ℂ) : Prop :=
  ∀ p, p ≠ 0 → ∀ a, IsCircularPhoton (-‖p‖) (-p.ofLp) (helicitySign a) (δ p a)

/-- **The squared amplitude of the collision** for the golden rule: incoming photons of energy `ω`
and momenta `±ωn` with the polarizations `α`, `β`, outgoing momenta `p`, `q`; averaged over the
four helicity states of the incoming photons, summed over those of the outgoing ones, times `½`
for two identical photons. -/
noncomputable def scatteringSquare (c₁ c₂ ω : ℝ) (n : Space) (α β : Fin 2 → Fin 3 → ℂ)
    (δ : Momentum → Fin 2 → Fin 3 → ℂ) (p q : Momentum) : ℝ :=
  1 / 8 * ∑ a, ∑ b, ∑ c, ∑ d,
    ‖fourPhotonAmplitude c₁ c₂ (photonField ω (ω • n) (α a)) (photonField ω (-(ω • n)) (β b))
      (photonField (-‖p‖) (-p.ofLp) (δ p c)) (photonField (-‖q‖) (-q.ofLp) (δ q d))‖ ^ 2

/-- The total cross section `7(3c₁² - 2c₁c₂ + 3c₂²) ω⁶/(20π)`. -/
noncomputable def lightCrossSection (c₁ c₂ ω : ℝ) : ℝ :=
  7 * (3 * c₁ ^ 2 - 2 * c₁ * c₂ + 3 * c₂ ^ 2) * ω ^ 6 / (20 * π)

/-- The differential cross section as a function of `z = cos θ`. -/
noncomputable def lightDifferentialCrossSection (c₁ c₂ ω z : ℝ) : ℝ :=
  (3 * c₁ ^ 2 - 2 * c₁ * c₂ + 3 * c₂ ^ 2) * ω ^ 6 * (3 + z ^ 2) ^ 2 / (64 * π ^ 2)

variable {c₁ c₂ ω σ : ℝ} {n m : Space} {α β : Fin 2 → Fin 3 → ℂ}
  {δ : Momentum → Fin 2 → Fin 3 → ℂ}

/-- The squared amplitude on the momenta `p`, `-p`. -/
private theorem scatteringSquare_eq (c₁ c₂ : ℝ)
    (hα : ∀ a, IsCircularPhoton ω (ω • n) (helicitySign a) (α a))
    (hβ : ∀ a, IsCircularPhoton ω (-(ω • n)) (helicitySign a) (β a))
    (hδ : OutgoingPolarizations δ) {p : Momentum} (hp : p ≠ 0) :
    scatteringSquare c₁ c₂ ω n α β δ p (-p)
      = 2 * (3 * c₁ ^ 2 - 2 * c₁ * c₂ + 3 * c₂ ^ 2) * ω ^ 4 * ‖p‖ ^ 4
        * (3 + (⟪(WithLp.toLp 2 n : Momentum), p⟫ / ‖p‖) ^ 2) ^ 2 := by
  have hr : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  set m : Space := ‖p‖⁻¹ • p.ofLp with hm
  have hpm : (p.ofLp : Space) = ‖p‖ • m := by rw [hm, smul_smul, mul_inv_cancel₀ hr, one_smul]
  have hnm : ⟪(WithLp.toLp 2 n : Momentum), p⟫ / ‖p‖ = n ⬝ᵥ m := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hm, dotProduct_smul,
      smul_eq_mul, dotProduct_comm n, div_eq_inv_mul]
  have hneg : (-p).ofLp = -p.ofLp := rfl
  have hpol : IsCMPolarization ω ‖p‖ n m ![α, β, δ p, δ (-p)] := by
    intro i a
    fin_cases i
    · exact hα a
    · exact hβ a
    · have := hδ p hp a
      rw [hpm] at this
      exact this
    · have := hδ (-p) (neg_ne_zero.2 hp) a
      rw [norm_neg, hneg, neg_neg, hpm] at this
      exact this
  have h := sum_normSq_cmAmplitude c₁ c₂ hpol
  simp only [cons_val_zero, cons_val_one, cons_val, cmAmplitude, ← hpm] at h
  rw [scatteringSquare, hnm, norm_neg, hneg, neg_neg, h]
  ring

/-- `∫_{-1}^{1} (3 + z²)² dz = 112/5`. -/
private theorem integral_three_add_sq_sq :
    ∫ z in (-1 : ℝ)..1, (3 + z ^ 2) ^ 2 = 112 / 5 := by
  have e : (fun z : ℝ => (3 + z ^ 2) ^ 2) = fun z => 9 + 6 * z ^ 2 + z ^ 4 := by
    funext z
    ring
  have i1 : IntervalIntegrable (fun z : ℝ => 9 + 6 * z ^ 2) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun z : ℝ => 6 * z ^ 2) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [e, intervalIntegral.integral_add i1 (intervalIntegral.intervalIntegrable_pow 4),
    intervalIntegral.integral_add intervalIntegrable_const i2,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- **The cross section of the scattering of light by light**: the golden rule holds for the
squared amplitude and `σ` exactly if `σ = 7(3c₁² - 2c₁c₂ + 3c₂²) ω⁶/(20π)`. -/
theorem isCrossSection_lightByLight_iff (c₁ c₂ : ℝ) (hω : 0 < ω)
    (hα : ∀ a, IsCircularPhoton ω (ω • n) (helicitySign a) (α a))
    (hβ : ∀ a, IsCircularPhoton ω (-(ω • n)) (helicitySign a) (β a))
    (hδ : OutgoingPolarizations δ) :
    IsCrossSection (4 * ω ^ 2) 0 0 (scatteringSquare c₁ c₂ ω n α β δ) σ
      ↔ σ = lightCrossSection c₁ c₂ ω := by
  have hn : n ⬝ᵥ n = 1 := by
    have := (hα 0).vec.unit_dir
    rwa [smul_smul, inv_mul_cancel₀ hω.ne', one_smul] at this
  set K := 3 * c₁ ^ 2 - 2 * c₁ * c₂ + 3 * c₂ ^ 2 with hK
  set u : Momentum := WithLp.toLp 2 n with hu
  have hu1 : ‖u‖ = 1 := by
    have h : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hu, EuclideanSpace.inner_toLp_toLp, star_trivial, hn]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  set g : ℝ → ℝ → ℝ := fun r z => K * ω ^ 4 * r ^ 2 * (3 + z ^ 2) ^ 2 / 2 with hg
  have hint : ∀ r, ∫ z in (-1 : ℝ)..1, g r z = K * ω ^ 4 * r ^ 2 / 2 * (112 / 5) := by
    intro r
    rw [← integral_three_add_sq_sq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [hg]
    ring
  have hgm : Measurable (Function.uncurry g) := by
    unfold Function.uncurry
    fun_prop
  have hgC : ∀ ρ, ∃ C, ∀ r z, 0 < r → r ≤ ρ → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * |g r z| ≤ C := by
    intro ρ
    refine ⟨ρ ^ 2 * (|K| * ω ^ 4 * ρ ^ 2 * 4 ^ 2 / 2), fun r z hr hrρ hz => ?_⟩
    have hz2 : z ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one z).2 (abs_le.2 hz)
    have hrr : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr.le hrρ 2
    have h3 : (3 + z ^ 2) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have e : |g r z| = |K| * ω ^ 4 * r ^ 2 * (3 + z ^ 2) ^ 2 / 2 := by
      simp only [hg, abs_div, abs_mul, abs_pow, sq_abs, abs_two]
      rw [(by decide : Even 4).pow_abs]
    rw [e]
    gcongr
  have hrad : ∀ E : ℝ, {p : Momentum | particleEnergy 0 p + particleEnergy 0 (-p) ≤ E}
      = closedBall 0 (E / 2) := fun E => by
    ext p
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, particleEnergy_massless, particleEnergy_massless,
      norm_neg, le_div_iff₀ two_pos, mul_two]
  have hE : √(4 * ω ^ 2) = 2 * ω := by
    rw [show 4 * ω ^ 2 = (2 * ω) ^ 2 by ring, sqrt_sq (by positivity)]
  have hd : ∀ p : Momentum, p ≠ 0 →
      scatteringSquare c₁ c₂ ω n α β δ p (-p)
          / (4 * particleEnergy 0 p * particleEnergy 0 (-p))
        = g ‖p‖ (⟪u, p⟫ / ‖p‖) := by
    intro p hp
    have hr : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
    rw [scatteringSquare_eq c₁ c₂ hα hβ hδ hp, particleEnergy_massless,
      particleEnergy_massless, norm_neg]
    simp only [hg, ← hK, ← hu]
    field_simp
    ring
  have key := isGoldenRate_two_body_angle (F := 2 * (4 * ω ^ 2)) (E₀ := 2 * ω) (R' := 1 / 2)
    (total := fun p : Momentum => particleEnergy 0 p + particleEnergy 0 (-p))
    (density := fun p => scatteringSquare c₁ c₂ ω n α β δ p (-p)
      / (4 * particleEnergy 0 p * particleEnergy 0 (-p)))
    (g := g) (R := fun E => E / 2) hu1 hgm hgC hd
    (by simp only [hint]; fun_prop) ((hasDerivAt_id _).div_const 2) (by simpa using hω)
    (Eventually.of_forall hrad) (fun E => ⟨E / 2, (hrad E).subset⟩)
  rw [IsCrossSection, hE, IsGoldenRate.iff_eq key, show 2 * ω / 2 = ω by ring, hint,
    lightCrossSection, ← hK]
  refine Eq.congr_right ?_
  have := hω.ne'
  have := pi_ne_zero
  field_simp
  ring

/-- **The differential cross section** `dσ/dΩ = (1/4)∑|M|²/(64π² s)` in the centre of momentum
frame, for the angle `θ` between `n` and `m`. -/
theorem sum_normSq_cmAmplitude_div (c₁ c₂ : ℝ) {ε : Fin 4 → Fin 2 → Fin 3 → ℂ}
    (h : IsCMPolarization ω ω n m ε) :
    (1 / 4 * ∑ a, ∑ b, ∑ c, ∑ d,
        ‖cmAmplitude c₁ c₂ ω ω n m (ε 0 a) (ε 1 b) (ε 2 c) (ε 3 d)‖ ^ 2)
        / (64 * π ^ 2 * (4 * ω ^ 2))
      = lightDifferentialCrossSection c₁ c₂ ω (n ⬝ᵥ m) := by
  have hω : ω ≠ 0 := (h 0 0).energy_ne
  rw [sum_normSq_cmAmplitude c₁ c₂ h, lightDifferentialCrossSection]
  field_simp
  ring

/-- **The total cross section** is the integral of the differential one over the sphere, halved
for identical photons: `σ = ½ · 2π ∫_{-1}^{1} (dσ/dΩ) d cos θ`. -/
theorem lightCrossSection_eq_integral (c₁ c₂ ω : ℝ) :
    lightCrossSection c₁ c₂ ω
      = 1 / 2 * (2 * π * ∫ z in (-1 : ℝ)..1, lightDifferentialCrossSection c₁ c₂ ω z) := by
  have e : ∫ z in (-1 : ℝ)..1, lightDifferentialCrossSection c₁ c₂ ω z
      = (3 * c₁ ^ 2 - 2 * c₁ * c₂ + 3 * c₂ ^ 2) * ω ^ 6 / (64 * π ^ 2) * (112 / 5) := by
    rw [← integral_three_add_sq_sq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [lightDifferentialCrossSection]
    ring
  rw [e, lightCrossSection]
  have := pi_ne_zero
  field_simp
  ring

/-! ### The loop of the electron -/

/-- **`dσ/dΩ = (139 α⁴/(180π)²)(ω⁶/m⁸)(3 + cos²θ)²`**. -/
theorem lightDifferentialCrossSection_electron (α m ω z : ℝ) :
    lightDifferentialCrossSection (4 * weakFieldCoefficient α m) (7 * weakFieldCoefficient α m)
        ω z
      = 139 * α ^ 4 / (180 * π) ^ 2 * (ω ^ 6 / m ^ 8) * (3 + z ^ 2) ^ 2 := by
  rw [lightDifferentialCrossSection, weakFieldCoefficient]
  ring

/-- **The sum over all helicities for the electron**: `∑|M|² = (139/2) κ² (s⁴ + t⁴ + u⁴)`. -/
theorem sum_normSq_cmAmplitude_electron {α m ω s t u : ℝ} {n k : Space}
    {ε : Fin 4 → Fin 2 → Fin 3 → ℂ} (h : IsCMPolarization ω ω n k ε) (hs : s = 4 * ω ^ 2)
    (ht : t = -(2 * ω ^ 2 * (1 - n ⬝ᵥ k))) (hu : u = -(2 * ω ^ 2 * (1 + n ⬝ᵥ k))) :
    ∑ a, ∑ b, ∑ c, ∑ d, ‖cmAmplitude (4 * weakFieldCoefficient α m)
        (7 * weakFieldCoefficient α m) ω ω n k (ε 0 a) (ε 1 b) (ε 2 c) (ε 3 d)‖ ^ 2
      = 139 / 2 * weakFieldCoefficient α m ^ 2 * (s ^ 4 + t ^ 4 + u ^ 4) := by
  rw [sum_normSq_cmAmplitude_mandelstam _ _ h hs ht hu]
  ring

/-- **`σ = (973/(10125π)) α⁴ω⁶/m⁸`** (Euler, Kockel). -/
theorem lightCrossSection_electron (α m ω : ℝ) :
    lightCrossSection (4 * weakFieldCoefficient α m) (7 * weakFieldCoefficient α m) ω
      = 973 / (10125 * π) * α ^ 4 * ω ^ 6 / m ^ 8 := by
  rw [lightCrossSection, weakFieldCoefficient]
  ring

/-- **Visible light**: for `ω = 1 eV` the cross section, turned into an area with
`ħc = 1.97327·10⁻⁵ eV cm`, is between `7·10⁻⁶⁶` and `7.5·10⁻⁶⁶ cm²`. -/
theorem lightCrossSection_visible {α m ω ħc : ℝ} (hα : α = 1 / 137.036) (hm : m = 510999)
    (hω : ω = 1) (hħc : ħc = 1.97327e-5) :
    lightCrossSection (4 * weakFieldCoefficient α m) (7 * weakFieldCoefficient α m) ω * ħc ^ 2
      ∈ Set.Ioo 7e-66 7.5e-66 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have e : lightCrossSection (4 * weakFieldCoefficient α m) (7 * weakFieldCoefficient α m) ω
      * ħc ^ 2 = 973 / 10125 * α ^ 4 * ω ^ 6 / m ^ 8 * ħc ^ 2 / π := by
    rw [lightCrossSection_electron]
    ring
  rw [e, hα, hm, hω, hħc, Set.mem_Ioo, lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
  constructor
  · refine (mul_lt_mul_of_pos_left h2 (by norm_num)).trans ?_
    norm_num
  · refine lt_trans ?_ (mul_lt_mul_of_pos_left h1 (by norm_num))
    norm_num

/-- **Polarizations of the outgoing photons exist** for all momenta. -/
theorem exists_outgoingPolarizations : ∃ δ, OutgoingPolarizations δ := by
  have h : ∀ (p : Momentum) (a : Fin 2), ∃ ε : Fin 3 → ℂ,
      p ≠ 0 → IsCircularPhoton (-‖p‖) (-p.ofLp) (helicitySign a) ε := by
    intro p a
    by_cases hp : p = 0
    · exact ⟨0, fun h => absurd hp h⟩
    have hr : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
    have hunit : (‖p‖⁻¹ • p.ofLp) ⬝ᵥ (‖p‖⁻¹ • p.ofLp) = 1 := by
      have e : p.ofLp ⬝ᵥ p.ofLp = ‖p‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [smul_dotProduct, dotProduct_smul, e, smul_eq_mul, smul_eq_mul]
      field_simp
    obtain ⟨ε, hε⟩ := exists_isCircularVec hunit (helicitySign_sq a)
    refine ⟨ε, fun _ => ?_⟩
    have := IsCircularPhoton.of_dir (neg_ne_zero.2 hr) hε
    rwa [neg_smul, smul_smul, mul_inv_cancel₀ hr, one_smul] at this
  choose δ hδ using h
  exact ⟨δ, fun p hp a => hδ p a hp⟩

end PhysicsMath.ParticlePhysics.LightByLight
