module

public import PhysicsMath.Mathematics.LorentzianAngleIntegrals
public import PhysicsMath.Mathematics.ParametricIntervalContinuity
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.TwoBodyPhaseSpace
public import PhysicsMath.ParticlePhysics.PairProcesses.Annihilation

/-!
# The cross section of `e⁻ e⁺ → γ γ`

In the centre of momentum frame the electron and the positron move with the speed `β`, so that
`s = 4m²/(1 - β²)`. The golden rule, with the factor `½` for the two identical photons, gives

`σ = (πα²/4m²) ((1 - β²)/β) [((3 - β⁴)/β) ln((1 + β)/(1 - β)) - 2(2 - β²)]`.

This is Dirac's formula in the frame in which the electron is at rest, and for slow pairs
`2βσ → πα²/m²`, where `2β` is the relative speed.

The final states are restricted to photon momenta `|p| ≥ c` for some `0 < c < E`, where `E` is the
energy of the electron. On the energy shell `|p| = E`, so the restriction changes nothing there; it
excludes the states far off the shell at `p → 0`, where the two denominators of the amplitude
vanish and the square of the amplitude is not integrable.

## Physical assumptions
The golden rule (`DecaysAndCollisions/Postulates.lean`), the free Dirac equation and the amplitude
`annihilationAmplitude`, an input. Lowest order; no Coulomb attraction between the incoming
particles.

## Main definitions
- `annihilationCrossSection`, `annihilationSquareOn`

## Main results
- `isCrossSection_annihilation_iff`: **the cross section**
- `annihilationCrossSection_eq_dirac`: **Dirac's form** in the rest frame of the electron
- `tendsto_two_mul_annihilationCrossSection`: **`2βσ → πα²/m²`**

## References
- P. A. M. Dirac, *On the Annihilation of Electrons and Protons*, Proc. Camb. Phil. Soc. **26**,
  361 (1930)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.PairProcesses

open Matrix Complex MeasureTheory Set Filter Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Topology RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The cross section of `e⁻ e⁺ → γ γ` for the fine structure constant `α`, the mass `m` and the
speed `β` of each of the two particles in the centre of momentum frame. -/
noncomputable def annihilationCrossSection (α m β : ℝ) : ℝ :=
  π * α ^ 2 / (4 * m ^ 2) * ((1 - β ^ 2) / β)
    * ((3 - β ^ 4) / β * Real.log ((1 + β) / (1 - β)) - 2 * (2 - β ^ 2))

/-- The square of the amplitude for `e⁻ e⁺ → γ γ` in the centre of momentum frame, with the factor
`½` for the two identical photons, restricted to photon momenta of length at least `c`: the
electron has the momentum `k` (spinors `u`), the positron `-k` (spinors `v`), the photons `p`
and `q`. -/
noncomputable def annihilationSquareOn (m e c : ℝ) (γ : Fin 4 → Matrix n n ℂ) (k : Momentum)
    (u v : Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  if c ≤ ‖p‖ then
    2⁻¹ * annihilationSquare γ e m (fourMomentum m k) (fourMomentum 0 p) (fourMomentum 0 q) v u
  else 0

/-- The density of states as a function of the length `r` of the momentum of a photon and of its
cosine `z` with the momentum of the electron, of energy `E` and momentum `q`. -/
private noncomputable def annihilationDensity (e m E q r z : ℝ) : ℝ :=
  2⁻¹ * -comptonPoly e m (-(r * (E - q * z))) (r * (E + q * z)) (-(2 * r ^ 2))
    (-(E ^ 2 + q ^ 2)) (r * (E + q * z)) (-(r * (E - q * z))) / (4 * r ^ 2)

private theorem mul_add_pos {E q r z : ℝ} (hq : 0 ≤ q) (hqE : q < E) (hr : 0 < r)
    (hz : z ∈ Icc (-1 : ℝ) 1) : 0 < r * (E - q * z) ∧ 0 < r * (E + q * z) := by
  have h1 := mul_le_mul_of_nonneg_left hz.2 hq
  have h2 := mul_le_mul_of_nonneg_left hz.1 hq
  exact ⟨mul_pos hr (by linarith), mul_pos hr (by linarith)⟩

private theorem continuousOn_annihilationDensity (e m : ℝ) {E q c ρ : ℝ} (hq : 0 ≤ q)
    (hqE : q < E) (hc : 0 < c) :
    ContinuousOn (fun v : ℝ × ℝ => v.1 ^ 2 * annihilationDensity e m E q v.1 v.2)
      (Icc c ρ ×ˢ Icc (-1 : ℝ) 1) := by
  have h1 : ∀ v ∈ Icc c ρ ×ˢ Icc (-1 : ℝ) 1, 2 * -(v.1 * (E - q * v.2)) ≠ 0 := fun v hv =>
    mul_ne_zero two_ne_zero (neg_ne_zero.2
      (mul_add_pos hq hqE (hc.trans_le hv.1.1) hv.2).1.ne')
  have h2 : ∀ v ∈ Icc c ρ ×ˢ Icc (-1 : ℝ) 1, 2 * (v.1 * (E + q * v.2)) ≠ 0 := fun v hv =>
    mul_ne_zero two_ne_zero (mul_add_pos hq hqE (hc.trans_le hv.1.1) hv.2).2.ne'
  have h3 : ∀ v ∈ Icc c ρ ×ˢ Icc (-1 : ℝ) 1, 4 * v.1 ^ 2 ≠ 0 := fun v hv =>
    mul_ne_zero four_ne_zero (pow_ne_zero 2 (hc.trans_le hv.1.1).ne')
  unfold annihilationDensity comptonPoly
  fun_prop (disch := assumption)

private theorem measurable_annihilationDensity (e m E q : ℝ) :
    Measurable (Function.uncurry (annihilationDensity e m E q)) := by
  unfold Function.uncurry annihilationDensity comptonPoly
  fun_prop

/-- The integral of the angular distribution `y/x + x/y + 4μ/D - 4μ²/D²`, `μ = 1 - β²`,
`D = 1 - β²z²`. -/
theorem integral_annihilationAngular {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    ∫ z in (-1 : ℝ)..1, (-2 + (4 + 4 * (1 - β ^ 2)) * (1 - β ^ 2 * z ^ 2)⁻¹
        - 4 * (1 - β ^ 2) ^ 2 * ((1 - β ^ 2 * z ^ 2) ^ 2)⁻¹)
      = 2 * ((3 - β ^ 4) / β * Real.log ((1 + β) / (1 - β)) - 2 * (2 - β ^ 2)) := by
  have hD : ∀ z ∈ uIcc (-1 : ℝ) 1, 1 - β ^ 2 * z ^ 2 ≠ 0 := fun z hz => by
    rw [uIcc_of_le (by norm_num)] at hz
    have h2 : z ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one z).2 (abs_le.2 hz)
    have h3 := mul_le_of_le_one_right (sq_nonneg β) h2
    have h4 := pow_lt_one₀ h0.le h1 two_ne_zero
    exact (by linarith : (0 : ℝ) < 1 - β ^ 2 * z ^ 2).ne'
  have i1 : IntervalIntegrable (fun z : ℝ => (1 - β ^ 2 * z ^ 2)⁻¹) volume (-1) 1 :=
    ((Continuous.continuousOn (by fun_prop)).inv₀ hD).intervalIntegrable
  have i2 : IntervalIntegrable (fun z : ℝ => ((1 - β ^ 2 * z ^ 2) ^ 2)⁻¹) volume (-1) 1 :=
    ((Continuous.continuousOn (by fun_prop)).inv₀ fun z hz =>
      pow_ne_zero 2 (hD z hz)).intervalIntegrable
  rw [intervalIntegral.integral_sub ((intervalIntegrable_const).add (i1.const_mul _))
      (i2.const_mul _), intervalIntegral.integral_add intervalIntegrable_const (i1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_one_sub_sq_mul_sq h0 h1, integral_inv_sq_one_sub_sq_mul_sq h0 h1,
    intervalIntegral.integral_const, smul_eq_mul]
  have h2 : 1 - β ^ 2 ≠ 0 := by
    have := pow_lt_one₀ h0.le h1 two_ne_zero
    linarith
  have := h0.ne'
  field_simp
  ring

/-- **The square of the amplitude on the energy shell** in the centre of momentum frame, `E` the
energy of the electron, `β` its speed and `z` the cosine of the angle of a photon: the arguments
of `annihilationSquare_eq_poly` give `2e⁴ [-2 + (4 + 4μ)/D - 4μ²/D²]` with `μ = 1 - β²` and
`D = 1 - β²z²`. -/
theorem annihilationPoly_shell (e : ℝ) {m E β z : ℝ} (hE : 0 < E)
    (h0 : 0 ≤ β) (h1 : β < 1) (hm : m ^ 2 = E ^ 2 * (1 - β ^ 2)) (hz : z ∈ Icc (-1 : ℝ) 1) :
    -comptonPoly e m (-(E * (E - β * E * z))) (E * (E + β * E * z)) (-(2 * E ^ 2))
        (-(E ^ 2 + (β * E) ^ 2)) (E * (E + β * E * z)) (-(E * (E - β * E * z)))
      = 2 * e ^ 4 * (-2 + (4 + 4 * (1 - β ^ 2)) * (1 - β ^ 2 * z ^ 2)⁻¹
          - 4 * (1 - β ^ 2) ^ 2 * ((1 - β ^ 2 * z ^ 2) ^ 2)⁻¹) := by
  obtain ⟨hx, hy⟩ := mul_add_pos (E := E) (q := β * E) (r := E) (z := z) (by positivity)
    (mul_lt_of_lt_one_left hE h1) hE hz
  have hx' : 1 - β * z ≠ 0 := fun h => by
    have : E * (E - β * E * z) = E ^ 2 * (1 - β * z) := by ring
    rw [this, h, mul_zero] at hx
    exact lt_irrefl _ hx
  have hy' : 1 + β * z ≠ 0 := fun h => by
    have : E * (E + β * E * z) = E ^ 2 * (1 + β * z) := by ring
    rw [this, h, mul_zero] at hy
    exact lt_irrefl _ hy
  have e1 : -(2 * E ^ 2) = -(E * (E - β * E * z)) - E * (E + β * E * z) := by ring
  have e2 : -(E ^ 2 + (β * E) ^ 2)
      = m ^ 2 + -(E * (E - β * E * z)) - E * (E + β * E * z) := by
    rw [hm]
    ring
  have e3 : 1 - β ^ 2 * z ^ 2 = (1 - β * z) * (1 + β * z) := by ring
  rw [e1, e2, comptonPoly_onShell e m (neg_ne_zero.2 hx.ne') hy.ne', e3,
    show m ^ 4 = (m ^ 2) ^ 2 by ring, hm]
  have e4 : E * (E - β * E * z) = E ^ 2 * (1 - β * z) := by ring
  have e5 : E * (E + β * E * z) = E ^ 2 * (1 + β * z) := by ring
  rw [e4, e5]
  have := hE.ne'
  field_simp
  ring

/-- The energy `E = m/√(1 - β²)` of a particle of speed `β`: its momentum is `βE`, and the pair
in the centre-of-mass system has `s = 4E²`. -/
theorem shell_kinematics {m β E : ℝ} (hm : 0 < m) (h0 : 0 ≤ β) (h1 : β < 1)
    (hE : E = m / √(1 - β ^ 2)) :
    0 < E ∧ m ^ 2 = E ^ 2 * (1 - β ^ 2) ∧ 4 * m ^ 2 / (1 - β ^ 2) = 4 * E ^ 2 ∧
      √(4 * E ^ 2) = 2 * E ∧ shellEnergy m (β * E) = E := by
  have hμ : 0 < 1 - β ^ 2 := by
    have := pow_lt_one₀ h0 h1 two_ne_zero
    linarith
  have hE0 : 0 < E := hE ▸ div_pos hm (sqrt_pos.2 hμ)
  have hmE : m ^ 2 = E ^ 2 * (1 - β ^ 2) := by
    rw [hE, div_pow, sq_sqrt hμ.le, div_mul_cancel₀ _ hμ.ne']
  refine ⟨hE0, hmE, ?_, ?_, ?_⟩
  · rw [hmE]
    have := hμ.ne'
    field_simp
  · rw [show 4 * E ^ 2 = (2 * E) ^ 2 by ring, sqrt_sq (by positivity)]
  · have h2 : (β * E) ^ 2 + m ^ 2 = E ^ 2 := by
      rw [hmE]
      ring
    rw [shellEnergy, h2, sqrt_sq hE0.le]

/-- **The angular integral of Compton's polynomial on the shell** of the energy `E`. -/
theorem integral_annihilationPoly_shell (e : ℝ) {m E β : ℝ} (hE : 0 < E) (h0 : 0 < β)
    (h1 : β < 1) (hm : m ^ 2 = E ^ 2 * (1 - β ^ 2)) :
    ∫ z in (-1 : ℝ)..1, -comptonPoly e m (-(E * (E - β * E * z))) (E * (E + β * E * z))
        (-(2 * E ^ 2)) (-(E ^ 2 + (β * E) ^ 2)) (E * (E + β * E * z)) (-(E * (E - β * E * z)))
      = 2 * e ^ 4
        * (2 * ((3 - β ^ 4) / β * Real.log ((1 + β) / (1 - β)) - 2 * (2 - β ^ 2))) := by
  rw [← integral_annihilationAngular h0 h1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le (by norm_num)] at hz
  exact annihilationPoly_shell e hE h0.le h1 hm hz

/-- The density of states of `e⁻ e⁺ → γ γ` in polar coordinates around the momentum of the
electron. -/
private theorem annihilationSquareOn_div_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e : ℝ) {m c q : ℝ} (hm : 0 < m) (hq : 0 < q) {k : Momentum} (hk : ‖k‖ = q)
    {u v : Fin 2 → n → ℂ} (hu : IsSpinorPair γ m (fourMomentum m k) u)
    (hv : IsSpinorPair γ (-m) (fourMomentum m (-k)) v) {p : Momentum} (hp : p ≠ 0) :
    annihilationSquareOn m e c γ k u v p (-p)
        / (4 * particleEnergy 0 p * particleEnergy 0 (-p))
      = if c ≤ ‖p‖ then
          annihilationDensity e m (shellEnergy m q) q ‖p‖ (⟪q⁻¹ • k, p⟫ / ‖p‖) else 0 := by
  rw [annihilationSquareOn]
  split_ifs with hcp
  swap
  · rw [zero_div]
  set r := ‖p‖ with hr
  set z := ⟪q⁻¹ • k, p⟫ / r with hz
  set E := shellEnergy m q with hE
  have hr0 : 0 < r := norm_pos_iff.2 hp
  have hkp : ⟪k, p⟫ = q * r * z := by
    rw [hz, real_inner_smul_left]
    have := hq.ne'
    have := hr0.ne'
    field_simp
  have hEk : particleEnergy m k = E := by rw [particleEnergy, hk, hE]
  have hEk' : particleEnergy m (-k) = E := by rw [particleEnergy, norm_neg, hk, hE]
  have hEp : particleEnergy 0 p = r := particleEnergy_massless p
  have hEp' : particleEnergy 0 (-p) = r := by rw [particleEnergy_massless, norm_neg]
  have h1 := annihilationSquare_eq_poly (e := e) h hcard hm (a := fourMomentum m k)
    (k₁ := fourMomentum 0 p) (k₂ := fourMomentum 0 (-p)) (fourMomentum m (-k))
    (minkowski_fourMomentum_self _ _)
    (by rw [minkowski_fourMomentum_self, zero_pow two_ne_zero])
    (by rw [minkowski_fourMomentum_self, zero_pow two_ne_zero])
    (spinSum_fourMomentum h hcard rfl hu)
    (by
      rw [spinSum_fourMomentum h hcard (neg_sq m) hv, ofReal_neg, neg_smul, ← sub_eq_add_neg])
  have m1 : minkowski (fourMomentum m k) (fourMomentum 0 p) = r * (E - q * z) := by
    rw [minkowski_fourMomentum, hEk, hEp, hkp]
    ring
  have m2 : minkowski (fourMomentum m k) (fourMomentum 0 (-p)) = r * (E + q * z) := by
    rw [minkowski_fourMomentum, hEk, hEp', inner_neg_right, hkp]
    ring
  have m3 : minkowski (fourMomentum 0 p) (fourMomentum 0 (-p)) = 2 * r ^ 2 := by
    rw [minkowski_fourMomentum, hEp, hEp', inner_neg_right, real_inner_self_eq_norm_sq, ← hr]
    ring
  have m4 : minkowski (fourMomentum m k) (fourMomentum m (-k)) = E ^ 2 + q ^ 2 := by
    rw [minkowski_fourMomentum, hEk, hEk', inner_neg_right, real_inner_self_eq_norm_sq, hk]
    ring
  have m5 : minkowski (fourMomentum 0 p) (fourMomentum m (-k)) = r * (E + q * z) := by
    rw [minkowski_fourMomentum, hEk', hEp, inner_neg_right, real_inner_comm, hkp]
    ring
  have m6 : minkowski (fourMomentum 0 (-p)) (fourMomentum m (-k)) = r * (E - q * z) := by
    rw [minkowski_fourMomentum, hEk', hEp', inner_neg_neg, real_inner_comm, hkp]
    ring
  rw [h1, m1, m2, m3, m4, m5, m6, hEp, hEp', annihilationDensity, mul_assoc, ← sq]

/-- **The cross section of the annihilation into two photons**: with the speed `β` of the electron
and of the positron in the centre of momentum frame, `s = 4m²/(1 - β²)`,
`σ = (πα²/4m²) ((1 - β²)/β) [((3 - β⁴)/β) ln((1 + β)/(1 - β)) - 2(2 - β²)]`, `α = e²/(4π)`. -/
theorem isCrossSection_annihilation_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e : ℝ) {m β c σ : ℝ} (hm : 0 < m) (h0 : 0 < β) (h1 : β < 1) (hc : 0 < c)
    (hcE : c < m / √(1 - β ^ 2)) {k : Momentum} (hk : ‖k‖ = m * β / √(1 - β ^ 2))
    {u v : Fin 2 → n → ℂ} (hu : IsSpinorPair γ m (fourMomentum m k) u)
    (hv : IsSpinorPair γ (-m) (fourMomentum m (-k)) v) :
    IsCrossSectionCM (4 * m ^ 2 / (1 - β ^ 2)) m m 0 0 (annihilationSquareOn m e c γ k u v) σ
      ↔ σ = annihilationCrossSection (e ^ 2 / (4 * π)) m β := by
  have hμ : 0 < 1 - β ^ 2 := by
    have := pow_lt_one₀ h0.le h1 two_ne_zero
    linarith
  have hrμ : 0 < √(1 - β ^ 2) := sqrt_pos.2 hμ
  obtain ⟨E, hE⟩ : ∃ E, E = m / √(1 - β ^ 2) := ⟨_, rfl⟩
  obtain ⟨hE0, hmE, hs, hrs, hsh⟩ := shell_kinematics hm h0.le h1 hE
  set q := β * E with hq
  have hq0 : 0 < q := mul_pos h0 hE0
  have hqE : q < E := mul_lt_of_lt_one_left hE0 h1
  have hkq : ‖k‖ = q := by
    rw [hk, hq, hE]
    ring
  have hcE' : c < E := hE ▸ hcE
  set w : Momentum := q⁻¹ • k with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_smul, hkq, norm_inv, Real.norm_of_nonneg hq0.le, inv_mul_cancel₀ hq0.ne']
  set g : ℝ → ℝ → ℝ := fun r z => if c ≤ r then annihilationDensity e m E q r z else 0 with hg
  have hgm : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (measurable_annihilationDensity e m E q) measurable_const
  have hgC : ∀ ρ, ∃ C, ∀ r z, 0 < r → r ≤ ρ → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * |g r z| ≤ C := by
    intro ρ
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := c) (b := ρ)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (continuousOn_annihilationDensity e m (ρ := ρ) hq0.le hqE hc)
    refine ⟨max C 0, fun r z _ hrρ hz => ?_⟩
    simp only [hg]
    split_ifs with hcr
    · have h3 := hC (r, z) ⟨⟨hcr, hrρ⟩, hz⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)] at h3
      exact h3.trans (le_max_left _ _)
    · rw [abs_zero, mul_zero]
      exact le_max_right _ _
  have hrad : (4 * E ^ 2 - 0 ^ 2) / (2 * √(4 * E ^ 2)) = E := by
    rw [hrs]
    have := hE0.ne'
    field_simp
    ring
  -- the value of the angular integral on the shell
  have hshell : ∫ z in (-1 : ℝ)..1, g E z = e ^ 4 / (4 * E ^ 2)
      * (2 * ((3 - β ^ 4) / β * Real.log ((1 + β) / (1 - β)) - 2 * (2 - β ^ 2))) := by
    have e1 : ∫ z in (-1 : ℝ)..1, g E z = ∫ z in (-1 : ℝ)..1, (8 * E ^ 2)⁻¹
        * -comptonPoly e m (-(E * (E - β * E * z))) (E * (E + β * E * z)) (-(2 * E ^ 2))
          (-(E ^ 2 + (β * E) ^ 2)) (E * (E + β * E * z)) (-(E * (E - β * E * z))) :=
      intervalIntegral.integral_congr fun z _ => by
        simp only [hg, ite_eq_left hcE'.le]
        rw [annihilationDensity, hq]
        ring
    rw [e1, intervalIntegral.integral_const_mul, integral_annihilationPoly_shell e hE0 h0 h1 hmE]
    have := hE0.ne'
    field_simp
    ring
  have hcont : ContinuousAt (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z) E := by
    -- away from the cut the density is continuous
    have h2 := continuousAt_intervalIntegral_of_continuousOn_prod (r := E)
      (by norm_num : (-1 : ℝ) ≤ 1) ⟨hcE', lt_add_one E⟩
      (continuousOn_annihilationDensity e m (ρ := E + 1) hq0.le hqE hc)
    refine h2.congr ?_
    filter_upwards [eventually_gt_nhds hcE'] with r hr
    rw [← intervalIntegral.integral_const_mul]
    simp only [hg, ite_eq_left hr.le]
  rw [hs, isCrossSectionCM_massless_massive_angle_iff (m := 0)
    (by rw [zero_pow two_ne_zero]; positivity) hw1 (g := g) hgm
    hgC (fun p hp => by
      rw [annihilationSquareOn_div_eq h hcard e hm hq0 hkq hu hv hp, hsh])
    (by rw [hrad]; exact hcont), hrad, hshell]
  refine Eq.congr_right ?_
  have hF : 4 * √(((4 * E ^ 2 - m ^ 2 - m ^ 2) / 2) ^ 2 - m ^ 2 * m ^ 2) = 8 * E * q := by
    have h2 : ((4 * E ^ 2 - m ^ 2 - m ^ 2) / 2) ^ 2 - m ^ 2 * m ^ 2 = (2 * E * q) ^ 2 := by
      rw [hq, hmE]
      ring
    rw [h2, sqrt_sq (by positivity)]
    ring
  rw [hF, annihilationCrossSection, hmE, hq]
  have := pi_ne_zero
  have := hE0.ne'
  have := h0.ne'
  have := hμ.ne'
  field_simp
  ring

/-- **Dirac's formula**: with `g = (1 + β²)/(1 - β²)`, the energy of the positron in units of `m`
in the frame in which the electron is at rest,
`σ = (πα²/(m²(g + 1))) [((g² + 4g + 1)/(g² - 1)) ln(g + √(g² - 1)) - (g + 3)/√(g² - 1)]`. -/
theorem annihilationCrossSection_eq_dirac (α : ℝ) {m β g : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hg : g = (1 + β ^ 2) / (1 - β ^ 2)) :
    annihilationCrossSection α m β
      = π * α ^ 2 / (m ^ 2 * (g + 1))
        * ((g ^ 2 + 4 * g + 1) / (g ^ 2 - 1) * Real.log (g + √(g ^ 2 - 1))
          - (g + 3) / √(g ^ 2 - 1)) := by
  have hμ : 0 < 1 - β ^ 2 := by
    have := pow_lt_one₀ h0.le h1 two_ne_zero
    linarith
  have h2 : g ^ 2 - 1 = (2 * β / (1 - β ^ 2)) ^ 2 := by
    rw [hg]
    have := hμ.ne'
    field_simp
    ring
  have h3 : √(g ^ 2 - 1) = 2 * β / (1 - β ^ 2) := by
    rw [h2, sqrt_sq (div_nonneg (by positivity) hμ.le)]
  have h4 : g + √(g ^ 2 - 1) = (1 + β) / (1 - β) := by
    have hm : (1 : ℝ) - β ≠ 0 := (sub_pos.2 h1).ne'
    have e : (1 : ℝ) - β ^ 2 = (1 - β) * (1 + β) := by ring
    have hp : (1 : ℝ) + β ≠ 0 := by positivity
    rw [h3, hg, e]
    field_simp
    ring
  rw [h4, h3, h2, hg, annihilationCrossSection]
  have := h0.ne'
  have := hμ.ne'
  have e1 : (1 + β ^ 2) / (1 - β ^ 2) + 1 = 2 / (1 - β ^ 2) := by
    field_simp
    ring
  rw [e1]
  field_simp
  ring

/-- **Slow pairs**: the cross section times the relative speed `2β` tends to `πα²/m²`. -/
theorem tendsto_two_mul_annihilationCrossSection (α m : ℝ) :
    Tendsto (fun β => 2 * β * annihilationCrossSection α m β) (𝓝[>] 0)
      (𝓝 (π * α ^ 2 / m ^ 2)) := by
  have hL : Tendsto (fun β : ℝ => Real.log ((1 + β) / (1 - β)) / β) (𝓝[>] 0) (𝓝 2) :=
    tendsto_log_div_self.mono_left (nhdsGT_le_nhdsNE 0)
  have hid : Tendsto (fun β : ℝ => β) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hid.pow 2)).const_mul
    (π * α ^ 2 / (2 * m ^ 2))).mul
    ((((tendsto_const_nhds (x := (3 : ℝ))).sub (hid.pow 4)).mul hL).sub
      (((tendsto_const_nhds (x := (2 : ℝ))).sub (hid.pow 2)).const_mul 2))
  have e : π * α ^ 2 / (2 * m ^ 2) * (1 - 0 ^ 2) * ((3 - 0 ^ 4) * 2 - 2 * (2 - 0 ^ 2))
      = π * α ^ 2 / m ^ 2 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have := (mem_Ioi.1 hβ).ne'
  rw [annihilationCrossSection]
  field_simp
  ring

end PhysicsMath.ParticlePhysics.PairProcesses
