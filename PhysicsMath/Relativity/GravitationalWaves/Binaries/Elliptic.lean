module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PhysicsMath.Mathematics.EccentricIntegrals
public import PhysicsMath.Relativity.GravitationalWaves.Binaries.PointMasses

/-!
# A binary on an ellipse (Peters and Mathews)

On Kepler's ellipse with the semi-major axis `a` and the eccentricity `e` two masses radiate at the
true anomaly `φ` the power
`(8/15)(G⁴/c⁵) m₁² m₂² M/(a⁵(1 - e²)⁵) (1 + e cos φ)⁴ (12 (1 + e cos φ)² + e² sin² φ)`,
and on the mean over a period
`(32/5)(G⁴/c⁵)(m₁² m₂² M/a⁵) F(e)`, `F(e) = (1 + (73/24)e² + (37/96)e⁴)/(1 - e²)^(7/2)`.

## Physical assumptions
- Newton's motion of the two bodies: Kepler's ellipse (`Binaries/PointMasses.lean`).
- **The quadrupole formula for a self-gravitating system**: the bodies are bound by their own
  gravity, for which the flat conservation law `∂_μ T^μν = 0` of the matter does not hold, so the
  formula is not derived for them. That the formula with the mass quadrupole is still the leading
  term (Landau and Lifshitz; Peters and Mathews) is an assumption here.
- Isaacson's average for the energy of the waves (`Emission/Quadrupole.lean`).

## Main definitions
- `petersFactor e`
- `ellipticMeanPower G c m₁ m₂ a e`

## Main results
- `quadrupolePower_ellipse`, `quadrupolePower_ellipse_trueAnomaly`
- `average_quadrupolePower_ellipse`: the mean over a period
- `petersFactor_zero`, `strictMonoOn_petersFactor`

## References
- P. C. Peters, J. Mathews, *Gravitational Radiation from Point Masses in a Keplerian Orbit*, Phys.
  Rev. **131**, 435 (1963)
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.Kepler intervalIntegral
open scoped Real InnerProductSpace

namespace PhysicsMath.Relativity.GravitationalWaves

/-- The factor `F(e) = (1 + (73/24)e² + (37/96)e⁴)/(1 - e²)^(7/2)` of Peters and Mathews. -/
noncomputable def petersFactor (e : ℝ) : ℝ :=
  (1 + 73 / 24 * e ^ 2 + 37 / 96 * e ^ 4) / (1 - e ^ 2) ^ (7 / 2 : ℝ)

/-- The mean power `(32/5)(G⁴/c⁵)(m₁² m₂² M/a⁵) F(e)` of a binary on an ellipse. -/
noncomputable def ellipticMeanPower (G c m₁ m₂ a e : ℝ) : ℝ :=
  32 / 5 * (G ^ 4 / c ^ 5) * (m₁ ^ 2 * m₂ ^ 2 * (m₁ + m₂)) / a ^ 5 * petersFactor e

/-- A circle radiates what `F(0) = 1` says. -/
theorem petersFactor_zero : petersFactor 0 = 1 := by
  simp [petersFactor]

theorem one_sub_sq_rpow_seven_halves (e : ℝ) :
    (1 - e ^ 2) ^ (7 / 2 : ℝ) = √(1 - e ^ 2) ^ 7 := by
  rcases le_or_gt 0 (1 - e ^ 2) with h | h
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h]
    norm_num
  · have hc : Real.cos (7 / 2 * Real.pi) = 0 :=
      Real.cos_eq_zero_iff.2 ⟨3, by push_cast; ring⟩
    rw [Real.sqrt_eq_zero_of_nonpos h.le, Real.rpow_def_of_neg h, hc, mul_zero,
      zero_pow (by norm_num)]

/-- **`F` increases with the eccentricity.** -/
theorem strictMonoOn_petersFactor : StrictMonoOn petersFactor (Set.Ico 0 1) := by
  intro e he f hf hef
  have hf1 : 0 < 1 - f ^ 2 := by nlinarith [hf.1, hf.2]
  have h2 : e ^ 2 < f ^ 2 := pow_lt_pow_left₀ hef he.1 two_ne_zero
  have h4 : e ^ 4 < f ^ 4 := pow_lt_pow_left₀ hef he.1 (by norm_num)
  refine div_lt_div₀ (by linarith) (Real.rpow_le_rpow hf1.le (by linarith) (by norm_num))
    (by positivity) (Real.rpow_pos_of_pos hf1 _)

/-! ### The motion -/

section Ellipse

variable {a e Ω : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)}

/-- The distance, the velocity and the radial velocity on the ellipse, with
`D = 1 - e cos u`. -/
theorem ellipseOrbit_radius_velocity (h : IsEllipseData a e Ω P Q) (t₀ t : ℝ) :
    let u := eccentricAnomaly e (Ω * (t - t₀))
    radius (ellipseOrbit a e Ω t₀ P Q t) = a * (1 - e * Real.cos u) ∧
    ellipseOrbitVelocity a e Ω t₀ P Q t ⬝ᵥ ellipseOrbitVelocity a e Ω t₀ P Q t
      = a ^ 2 * Ω ^ 2 * (1 + e * Real.cos u) / (1 - e * Real.cos u) ∧
    ellipseOrbit a e Ω t₀ P Q t ⬝ᵥ ellipseOrbitVelocity a e Ω t₀ P Q t
      = a ^ 2 * Ω * e * Real.sin u := by
  intro u
  have hD := (one_sub_mul_cos_pos h.abs_e_lt_one u).ne'
  have hdot : ∀ y z : EuclideanSpace ℝ (Fin 3), WithLp.ofLp y ⬝ᵥ WithLp.ofLp z = ⟪y, z⟫_ℝ :=
    fun y z => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hb := h.sq_sqrt_one_sub
  have hs : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := Real.sin_sq u
  refine ⟨?_, ?_, ?_⟩
  · rw [ellipseOrbit, radius_ofLp_three, h.norm_ellipsePosition]
  · rw [ellipseOrbitVelocity, hdot, ellipseVelocity, real_inner_smul_left, real_inner_smul_right,
      h.inner_comb]
    simp only [show eccentricAnomaly e (Ω * (t - t₀)) = u from rfl]
    field_simp
    linear_combination (a ^ 2 * Ω ^ 2) * hs + (a ^ 2 * Ω ^ 2 * Real.cos u ^ 2) * hb
  · rw [ellipseOrbit, ellipseOrbitVelocity, hdot, ellipsePosition, ellipseVelocity,
      real_inner_smul_right, h.inner_comb]
    simp only [show eccentricAnomaly e (Ω * (t - t₀)) = u from rfl]
    field_simp
    linear_combination (a ^ 2 * Ω * Real.sin u * Real.cos u) * hb

/-- **The power on the ellipse** as a function of the eccentric anomaly `u`, with
`D = 1 - e cos u`: `(8/15)(G/c⁵) μ² (Ω² a³)³/a⁵ · (11 (1 - e²) + 2 D - D²)/D⁶`. -/
theorem quadrupolePower_ellipse (h : IsEllipseData a e Ω P Q) (G c μ t₀ t : ℝ) :
    let D := 1 - e * Real.cos (eccentricAnomaly e (Ω * (t - t₀)))
    quadrupolePower G c (pointMoment μ (ellipseOrbit a e Ω t₀ P Q)) t
      = 8 / 15 * (G / c ^ 5) * μ ^ 2 * (Ω ^ 2 * a ^ 3) ^ 3 / a ^ 5
        * ((11 * (1 - e ^ 2) + 2 * D - D ^ 2) / D ^ 6) := by
  intro D
  obtain ⟨h1, h2, h3⟩ := ellipseOrbit_radius_velocity h t₀ t
  have hD : D ≠ 0 := (one_sub_mul_cos_pos h.abs_e_lt_one _).ne'
  have ha := h.a_pos.ne'
  rw [(isKeplerMotion_ellipse h t₀).quadrupolePower_pointMoment, h1, h2, h3]
  set u := eccentricAnomaly e (Ω * (t - t₀)) with hu
  have hec : e * Real.cos u = 1 - D := (sub_sub_cancel _ _).symm
  have hsin : e ^ 2 * Real.sin u ^ 2 = e ^ 2 - (1 - D) ^ 2 := by
    rw [← hec, Real.sin_sq]
    ring
  have key : 32 * (a * D) ^ 2 * (a ^ 2 * Ω ^ 2 * (1 + e * Real.cos u) / D)
        - 88 / 3 * (a ^ 2 * Ω * e * Real.sin u) ^ 2
      = 8 / 3 * a ^ 4 * Ω ^ 2 * (11 * (1 - e ^ 2) + 2 * D - D ^ 2) := by
    have e1 : (a ^ 2 * Ω * e * Real.sin u) ^ 2 = a ^ 4 * Ω ^ 2 * (e ^ 2 * Real.sin u ^ 2) := by
      ring
    rw [e1, hsin, hec]
    field_simp
    ring
  rw [show 1 - e * Real.cos u = D from rfl, key]
  field_simp
  ring

/-- **The power at the true anomaly `φ`** (Peters and Mathews):
`(8/15)(G/c⁵) μ² k³/(a⁵(1 - e²)⁵) (1 + e cos φ)⁴ (12 (1 + e cos φ)² + e² sin² φ)` with
`k = Ω² a³`. -/
theorem quadrupolePower_ellipse_trueAnomaly (h : IsEllipseData a e Ω P Q) (G c μ t₀ t φ : ℝ)
    (hcos : Real.cos φ = (Real.cos (eccentricAnomaly e (Ω * (t - t₀))) - e)
      / (1 - e * Real.cos (eccentricAnomaly e (Ω * (t - t₀)))))
    (hsin : Real.sin φ = √(1 - e ^ 2) * Real.sin (eccentricAnomaly e (Ω * (t - t₀)))
      / (1 - e * Real.cos (eccentricAnomaly e (Ω * (t - t₀))))) :
    quadrupolePower G c (pointMoment μ (ellipseOrbit a e Ω t₀ P Q)) t
      = 8 / 15 * (G / c ^ 5) * μ ^ 2 * (Ω ^ 2 * a ^ 3) ^ 3 / (a ^ 5 * (1 - e ^ 2) ^ 5)
        * (1 + e * Real.cos φ) ^ 4
        * (12 * (1 + e * Real.cos φ) ^ 2 + e ^ 2 * Real.sin φ ^ 2) := by
  rw [quadrupolePower_ellipse h]
  set u := eccentricAnomaly e (Ω * (t - t₀)) with hu
  have hD : 1 - e * Real.cos u ≠ 0 := (one_sub_mul_cos_pos h.abs_e_lt_one _).ne'
  have hβ : 1 - e ^ 2 ≠ 0 := (sub_pos.2 (pow_lt_one₀ h.e_nonneg h.e_lt_one two_ne_zero)).ne'
  have ha := h.a_pos.ne'
  have hw : 1 + e * Real.cos φ = (1 - e ^ 2) / (1 - e * Real.cos u) := by
    rw [hcos]
    field_simp
    ring
  have hs : Real.sin φ ^ 2
      = (1 - e ^ 2) * (1 - Real.cos u ^ 2) / (1 - e * Real.cos u) ^ 2 := by
    rw [hsin, div_pow, mul_pow, h.sq_sqrt_one_sub, Real.sin_sq]
  rw [hw, hs]
  field_simp
  ring

/-- The position in the plane of the orbit has the polar angle `φ`, the true anomaly. -/
theorem ellipsePosition_trueAnomaly (h : IsEllipseData a e Ω P Q) (t₀ t φ : ℝ)
    (hcos : Real.cos φ = (Real.cos (eccentricAnomaly e (Ω * (t - t₀))) - e)
      / (1 - e * Real.cos (eccentricAnomaly e (Ω * (t - t₀)))))
    (hsin : Real.sin φ = √(1 - e ^ 2) * Real.sin (eccentricAnomaly e (Ω * (t - t₀)))
      / (1 - e * Real.cos (eccentricAnomaly e (Ω * (t - t₀))))) :
    ellipsePosition a e Ω t₀ P Q t
      = ‖ellipsePosition a e Ω t₀ P Q t‖ • (Real.cos φ • P + Real.sin φ • Q) := by
  have hD := (one_sub_mul_cos_pos h.abs_e_lt_one (eccentricAnomaly e (Ω * (t - t₀)))).ne'
  rw [h.norm_ellipsePosition, ellipsePosition, hcos, hsin, smul_add, smul_smul, smul_smul]
  generalize 1 - e * Real.cos (eccentricAnomaly e (Ω * (t - t₀))) = D at hD ⊢
  congr 2 <;> field_simp

/-- **The mean over a period** of a function `g(u)` of the eccentric anomaly is
`(1/2π) ∫₀^{2π} g(u) (1 - e cos u) du`. -/
theorem integral_comp_eccentricAnomaly (h : IsEllipseData a e Ω P Q) {g : ℝ → ℝ}
    (hg : Continuous g) (hper : Function.Periodic g (2 * π)) (t₀ s : ℝ) :
    ∫ t in s..s + 2 * π / Ω, g (eccentricAnomaly e (Ω * (t - t₀)))
      = Ω⁻¹ * ∫ u in (0 : ℝ)..2 * π, g u * (1 - e * Real.cos u) := by
  have hΩ := h.ω_pos.ne'
  have he := h.abs_e_lt_one
  set U : ℝ → ℝ := fun t => eccentricAnomaly e (Ω * (t - t₀)) with hU
  have hD := fun u => (one_sub_mul_cos_pos he u).ne'
  have hUc : Continuous U := (continuous_eccentricAnomaly he).comp (by fun_prop)
  set f : ℝ → ℝ := fun u => Ω⁻¹ * (g u * (1 - e * Real.cos u)) with hf
  have hfc : Continuous f := continuous_const.mul (hg.mul (by fun_prop))
  have hfp : Function.Periodic f (2 * π) := fun u => by
    simp only [hf, hper u, Real.cos_add_two_pi]
  have hsub := integral_comp_mul_deriv (a := s) (b := s + 2 * π / Ω) (f := U) (g := f)
    (f' := fun t => Ω / (1 - e * Real.cos (U t))) (fun t _ => h.hasDerivAt_anomaly t)
    (continuous_const.div (by fun_prop) fun t => hD (U t)).continuousOn hfc
  have hshift : U (s + 2 * π / Ω) = U s + 2 * π := by
    have harg : Ω * (s + 2 * π / Ω - t₀) = Ω * (s - t₀) + ((1 : ℤ) : ℝ) * (2 * π) := by
      push_cast
      field_simp
      ring
    simp only [hU, harg]
    rw [eccentricAnomaly_add_int_mul_two_pi he, Int.cast_one, one_mul]
  have hL : ∫ t in s..s + 2 * π / Ω, g (U t)
      = ∫ t in s..s + 2 * π / Ω, (f ∘ U) t * (Ω / (1 - e * Real.cos (U t))) := by
    refine integral_congr fun t _ => ?_
    have := hD (U t)
    simp only [hf, Function.comp_apply]
    field_simp
  rw [hL, hsub, hshift, hfp.intervalIntegral_add_eq (U s) 0, zero_add, hf,
    intervalIntegral.integral_const_mul]

/-- **The mean power of a binary on an ellipse** over one period (Peters and Mathews):
`(32/5)(G⁴/c⁵)(m₁² m₂² M/a⁵) F(e)`. -/
theorem average_quadrupolePower_ellipse (h : IsEllipseData a e Ω P Q) {G c m₁ m₂ : ℝ}
    (hM : m₁ + m₂ ≠ 0) (h3 : Ω ^ 2 * a ^ 3 = G * (m₁ + m₂)) (t₀ s : ℝ) :
    ⨍ t in s..s + 2 * π / Ω,
        quadrupolePower G c (pointMoment (m₁ * m₂ / (m₁ + m₂)) (ellipseOrbit a e Ω t₀ P Q)) t
      = ellipticMeanPower G c m₁ m₂ a e := by
  have he := h.abs_e_lt_one
  have hΩ := h.ω_pos.ne'
  set K : ℝ := 8 / 15 * (G / c ^ 5) * (m₁ * m₂ / (m₁ + m₂)) ^ 2 * (Ω ^ 2 * a ^ 3) ^ 3 / a ^ 5
    with hK
  set β : ℝ := 1 - e ^ 2 with hβ
  set g : ℝ → ℝ := fun u => K * (11 * β * invOneSubMulCos e 6 u + 2 * invOneSubMulCos e 5 u
    - invOneSubMulCos e 4 u) with hg
  have hgc : Continuous g := by
    have c := continuous_invOneSubMulCos he
    exact continuous_const.mul (((continuous_const.mul (c 6)).add (continuous_const.mul (c 5))).sub
      (c 4))
  have hgp : Function.Periodic g (2 * π) := fun u => by
    simp only [hg, periodic_invOneSubMulCos e _ u]
  have hP : ∀ t, quadrupolePower G c
      (pointMoment (m₁ * m₂ / (m₁ + m₂)) (ellipseOrbit a e Ω t₀ P Q)) t
      = g (eccentricAnomaly e (Ω * (t - t₀))) := by
    intro t
    have hD := (one_sub_mul_cos_pos he (eccentricAnomaly e (Ω * (t - t₀)))).ne'
    rw [quadrupolePower_ellipse h]
    simp only [hg, invOneSubMulCos, ← hK]
    rw [hβ]
    congr 1
    field_simp
  have hw : ∀ u, g u * (1 - e * Real.cos u)
      = K * (11 * β * invOneSubMulCos e 5 u + 2 * invOneSubMulCos e 4 u
        - invOneSubMulCos e 3 u) := by
    intro u
    have hD := (one_sub_mul_cos_pos he u).ne'
    simp only [hg, invOneSubMulCos]
    field_simp
  have hi : ∀ n : ℕ, IntervalIntegrable (invOneSubMulCos e n) MeasureTheory.volume 0 (2 * π) :=
    fun n => (continuous_invOneSubMulCos he n).intervalIntegrable _ _
  have i1 := (hi 5).const_mul (11 * β)
  have i2 := (hi 4).const_mul 2
  simp only [hP]
  rw [interval_average_eq, integral_comp_eccentricAnomaly h hgc hgp]
  simp only [hw]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (i1.add i2) (hi 3),
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_inv_one_sub_mul_cos_pow_five he,
    integral_inv_one_sub_mul_cos_pow_four he, integral_inv_one_sub_mul_cos_pow_three he]
  have hβ0 : 0 < β := sub_pos.2 (pow_lt_one₀ h.e_nonneg h.e_lt_one two_ne_zero)
  have hsq : √β ^ 2 = β := Real.sq_sqrt hβ0.le
  have hs0 : √β ≠ 0 := (Real.sqrt_pos.2 hβ0).ne'
  have he2 : e ^ 2 = 1 - √β ^ 2 := by
    rw [hsq, hβ, sub_sub_cancel]
  have he4 : e ^ 4 = (1 - √β ^ 2) ^ 2 := by
    rw [← he2]
    ring
  have hF : petersFactor e = (1 + 73 / 24 * e ^ 2 + 37 / 96 * e ^ 4) / √β ^ 7 := by
    rw [petersFactor, one_sub_sq_rpow_seven_halves]
  rw [ellipticMeanPower, hF, hK, h3]
  rw [← hβ, he2, he4]
  have ha := h.a_pos.ne'
  have hβs : β = √β ^ 2 := hsq.symm
  set σ := √β
  rw [hβs, add_sub_cancel_left, smul_eq_mul]
  have hπ := Real.pi_ne_zero
  field_simp
  ring

end Ellipse

end PhysicsMath.Relativity.GravitationalWaves
