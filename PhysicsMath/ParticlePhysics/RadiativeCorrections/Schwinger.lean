module

public import PhysicsMath.ParticlePhysics.RadiativeCorrections.Vertex

/-!
# The anomalous magnetic moment: `F₂(0) = α/2π`

The form factor `F₂` of the vertex of one loop (`Vertex.lean`) has the limit `ε → 0+` and then
`Λ → ∞`,

`F₂(q²) = (α/2π) ∫₀¹ dz ∫₀^(1-z) dy 2m² z(1-z)/Δ`, `Δ = -x y q² + (1-z)² m² + z M²`,

and for a photon without mass `F₂ → α/2π` for `q² → 0-` (Schwinger 1948). What this has to do
with the magnetic moment is in `MagneticMoment.lean`.

## Physical assumptions
Those of `Vertex.lean`: the amplitude of one loop with the regularization of Pauli and Villars.

## Main definitions
- `pauliFormFactor α m M q²`: the limit of `F₂`

## Main results
- `tendsto_formFactorTwo_epsilon`, `tendsto_regulatedPauliFormFactor`: the two limits
- `tendsto_pauliFormFactor_zero`: `q² → 0-`
- `pauliFormFactor_zero`: **`F₂(0) = α/2π`** for `M = 0`
- `schwinger`: the whole chain, from the iterated integral to `α/2π`

## Not covered
Higher orders: the term of order `(α/π)²` and the following ones.

## References
- J. Schwinger, *On Quantum-Electrodynamics and the Magnetic Moment of the Electron*,
  Phys. Rev. 73, 416 (1948)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §6.3
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.RadiativeCorrections

open MeasureTheory Matrix Complex Set Filter PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Real Topology

/-- The limit of `F₂` for `ε → 0+` at a finite heavy mass `Λ`. -/
noncomputable def regulatedPauliFormFactor (α m M Λ q2 : ℝ) : ℝ :=
  α / (2 * π) * ∫ r in unitTriangle, 2 * m ^ 2 * r.2 * (1 - r.2)
    * ((feynmanMass m M q2 r.1 r.2)⁻¹ - (feynmanMass m Λ q2 r.1 r.2)⁻¹)

/-- **The form factor `F₂`** after both limits. -/
noncomputable def pauliFormFactor (α m M q2 : ℝ) : ℝ :=
  α / (2 * π) * ∫ r in unitTriangle,
    2 * m ^ 2 * r.2 * (1 - r.2) * (feynmanMass m M q2 r.1 r.2)⁻¹

/-- Almost every point of the triangle has `z < 1`. -/
private theorem ae_lt_one :
    ∀ᵐ r : ℝ × ℝ ∂volume.restrict unitTriangle, r ∈ unitTriangle ∧ r.2 < 1 := by
  have h : ∀ᵐ r : ℝ × ℝ, r.2 ≠ 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 1)
  filter_upwards [ae_restrict_mem measurableSet_unitTriangle, ae_restrict_of_ae h] with r hr h1
  refine ⟨hr, lt_of_le_of_ne ?_ h1⟩
  obtain ⟨h2, h3, h4⟩ := hr
  linarith

private theorem feynmanMass_pos {m M q2 : ℝ} (hm : m ≠ 0) (hq : q2 ≤ 0) {r : ℝ × ℝ}
    (hr : r ∈ unitTriangle) (hz : r.2 < 1) : 0 < feynmanMass m M q2 r.1 r.2 := by
  obtain ⟨hy, hz0, hyz⟩ := hr
  have h1 : 0 ≤ (1 - r.1 - r.2) * r.1 := mul_nonneg (by linarith) hy
  have h2 := mul_nonpos_of_nonneg_of_nonpos h1 hq
  have h3 : 0 < (1 - r.2) ^ 2 * m ^ 2 :=
    mul_pos (pow_pos (sub_pos.2 hz) 2) (by positivity)
  have h4 := mul_nonneg hz0 (sq_nonneg M)
  unfold feynmanMass
  linarith

/-- `2m² z(1-z)/Δ ≤ 2/(1-z)`: the bound that dominates all limits. -/
private theorem weight_div_le {m M q2 : ℝ} (hm : m ≠ 0) (hq : q2 ≤ 0) {r : ℝ × ℝ}
    (hr : r ∈ unitTriangle) (hz : r.2 < 1) :
    2 * m ^ 2 * r.2 * (1 - r.2) * (feynmanMass m M q2 r.1 r.2)⁻¹ ≤ 2 * (1 - r.2)⁻¹ := by
  have hΔ := feynmanMass_pos (M := M) hm hq hr hz
  have h1z : 0 < 1 - r.2 := sub_pos.2 hz
  have hlow : (1 - r.2) ^ 2 * m ^ 2 ≤ feynmanMass m M q2 r.1 r.2 := by
    obtain ⟨hy, hz0, hyz⟩ := hr
    have h1 : 0 ≤ (1 - r.1 - r.2) * r.1 := mul_nonneg (by linarith) hy
    have h2 := mul_nonpos_of_nonneg_of_nonpos h1 hq
    have h4 := mul_nonneg hz0 (sq_nonneg M)
    unfold feynmanMass
    linarith
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hΔ h1z]
  have hz1 : r.2 ≤ 1 := hz.le
  calc 2 * m ^ 2 * r.2 * (1 - r.2) * (1 - r.2) = r.2 * (2 * ((1 - r.2) ^ 2 * m ^ 2)) := by
        ring
    _ ≤ 1 * (2 * ((1 - r.2) ^ 2 * m ^ 2)) :=
        mul_le_mul_of_nonneg_right hz1 (by positivity)
    _ ≤ 2 * feynmanMass m M q2 r.1 r.2 := by linarith

private theorem weight_nonneg (m : ℝ) {r : ℝ × ℝ} (hr : r ∈ unitTriangle) (hz : r.2 < 1) :
    0 ≤ 2 * m ^ 2 * r.2 * (1 - r.2) :=
  mul_nonneg (mul_nonneg (by positivity) hr.2.1) (sub_nonneg.2 hz.le)

private theorem continuous_feynmanMass (m M q2 : ℝ) :
    Continuous fun r : ℝ × ℝ => feynmanMass m M q2 r.1 r.2 := by
  unfold feynmanMass
  fun_prop

/-- The integrand of the limit is bounded by the dominating function. -/
private theorem norm_weight_div_le {m M q2 : ℝ} (hm : m ≠ 0) (hq : q2 ≤ 0) {r : ℝ × ℝ}
    (hr : r ∈ unitTriangle) (hz : r.2 < 1) :
    ‖2 * m ^ 2 * r.2 * (1 - r.2) * (feynmanMass m M q2 r.1 r.2)⁻¹‖ ≤ 2 * (1 - r.2)⁻¹ := by
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg m hr hz)
    (inv_nonneg.2 (feynmanMass_pos hm hq hr hz).le))]
  exact weight_div_le hm hq hr hz

private theorem integrable_bound :
    Integrable (fun r : ℝ × ℝ => 2 * (1 - r.2)⁻¹) (volume.restrict unitTriangle) :=
  integrableOn_inv_one_sub_unitTriangle.const_mul 2

/-- The integrand of the limit is integrable. -/
theorem integrableOn_pauliFormFactor {m q2 : ℝ} (hm : m ≠ 0) (M : ℝ) (hq : q2 ≤ 0) :
    IntegrableOn (fun r : ℝ × ℝ =>
      2 * m ^ 2 * r.2 * (1 - r.2) * (feynmanMass m M q2 r.1 r.2)⁻¹) unitTriangle := by
  refine integrable_bound.mono' ?_ ?_
  · exact ((by fun_prop : Measurable fun r : ℝ × ℝ => 2 * m ^ 2 * r.2 * (1 - r.2)).mul
      (continuous_feynmanMass m M q2).measurable.inv).aestronglyMeasurable
  · filter_upwards [ae_lt_one] with r hr
    exact norm_weight_div_le hm hq hr.1 hr.2

/-- **The limit `ε → 0+`** of `F₂` at a finite heavy mass. -/
theorem tendsto_formFactorTwo_epsilon (α M Λ : ℝ) {m q2 : ℝ} (hm : m ≠ 0) (hq : q2 ≤ 0) :
    Tendsto (fun ε => formFactorTwo α m M Λ ε q2) (𝓝[>] 0)
      (𝓝 (regulatedPauliFormFactor α m M Λ q2 : ℂ)) := by
  have h : Tendsto (fun ε => ∫ r in unitTriangle,
        (((2 * m ^ 2 * r.2 * (1 - r.2) : ℝ)) : ℂ) * regulatedPole m M Λ ε q2 r.1 r.2) (𝓝[>] 0)
      (𝓝 (∫ r in unitTriangle, (((2 * m ^ 2 * r.2 * (1 - r.2)
        * ((feynmanMass m M q2 r.1 r.2)⁻¹ - (feynmanMass m Λ q2 r.1 r.2)⁻¹) : ℝ)) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r => 2 * (1 - r.2)⁻¹ + 2 * (1 - r.2)⁻¹) ?_ ?_
      (integrable_bound.add integrable_bound) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ((by fun_prop : Continuous fun r : ℝ × ℝ =>
        (((2 * m ^ 2 * r.2 * (1 - r.2) : ℝ)) : ℂ)).mul
          (continuous_regulatedPole m M Λ q2 hε)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_lt_one] with r hr
      have one : ∀ M' : ℝ, ‖(((2 * m ^ 2 * r.2 * (1 - r.2) : ℝ)) : ℂ)
          * ((feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I)⁻¹‖ ≤ 2 * (1 - r.2)⁻¹ := by
        intro M'
        have hΔ := feynmanMass_pos (M := M') hm hq hr.1 hr.2
        have h1 : feynmanMass m M' q2 r.1 r.2
            ≤ ‖(feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I‖ := by
          have := abs_re_le_norm ((feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I)
          simpa [abs_of_pos hΔ] using this
        rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (weight_nonneg m hr.1 hr.2)]
        exact (mul_le_mul_of_nonneg_left (inv_anti₀ hΔ h1) (weight_nonneg m hr.1 hr.2)).trans
          (weight_div_le hm hq hr.1 hr.2)
      rw [regulatedPole, mul_sub]
      exact (norm_sub_le _ _).trans (add_le_add (one M) (one Λ))
    · filter_upwards [ae_lt_one] with r hr
      have one : ∀ M' : ℝ, Tendsto (fun ε : ℝ => ((feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I)⁻¹)
          (𝓝[>] 0) (𝓝 (feynmanMass m M' q2 r.1 r.2 : ℂ)⁻¹) := by
        intro M'
        have hΔ := feynmanMass_pos (M := M') hm hq hr.1 hr.2
        have h0 : Tendsto (fun ε : ℝ => (feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I) (𝓝 0)
            (𝓝 (feynmanMass m M' q2 r.1 r.2 : ℂ)) := by
          have : Continuous fun ε : ℝ => (feynmanMass m M' q2 r.1 r.2 : ℂ) - ε * I := by
            fun_prop
          simpa using this.tendsto 0
        exact (h0.mono_left nhdsWithin_le_nhds).inv₀ (ofReal_ne_zero.2 hΔ.ne')
      have := ((one M).sub (one Λ)).const_mul (((2 * m ^ 2 * r.2 * (1 - r.2) : ℝ)) : ℂ)
      simpa only [regulatedPole, ofReal_mul, ofReal_sub, ofReal_inv] using this
  have := h.const_mul ((α : ℂ) / (2 * π))
  rw [integral_complex_ofReal] at this
  unfold formFactorTwo regulatedPauliFormFactor
  push_cast at this ⊢
  exact this

/-- **The limit `Λ → ∞`**: the subtraction of Pauli and Villars disappears. -/
theorem tendsto_regulatedPauliFormFactor (α M : ℝ) {m q2 : ℝ} (hm : m ≠ 0) (hq : q2 ≤ 0) :
    Tendsto (fun Λ => regulatedPauliFormFactor α m M Λ q2) atTop
      (𝓝 (pauliFormFactor α m M q2)) := by
  have h : Tendsto (fun Λ => ∫ r in unitTriangle, 2 * m ^ 2 * r.2 * (1 - r.2)
        * ((feynmanMass m M q2 r.1 r.2)⁻¹ - (feynmanMass m Λ q2 r.1 r.2)⁻¹)) atTop
      (𝓝 (∫ r in unitTriangle,
        2 * m ^ 2 * r.2 * (1 - r.2) * (feynmanMass m M q2 r.1 r.2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r => 2 * (1 - r.2)⁻¹ + 2 * (1 - r.2)⁻¹) (Eventually.of_forall fun Λ => ?_)
      (Eventually.of_forall fun Λ => ?_) (integrable_bound.add integrable_bound) ?_
    · exact ((by fun_prop : Measurable fun r : ℝ × ℝ => 2 * m ^ 2 * r.2 * (1 - r.2)).mul
        ((continuous_feynmanMass m M q2).measurable.inv.sub
          (continuous_feynmanMass m Λ q2).measurable.inv)).aestronglyMeasurable
    · filter_upwards [ae_lt_one] with r hr
      rw [mul_sub]
      exact (norm_sub_le _ _).trans (add_le_add (norm_weight_div_le hm hq hr.1 hr.2)
        (norm_weight_div_le hm hq hr.1 hr.2))
    · have hz : ∀ᵐ r : ℝ × ℝ, r.2 ≠ 0 := by
        rw [Measure.volume_eq_prod]
        exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
      filter_upwards [ae_lt_one, ae_restrict_of_ae hz] with r hr h0
      have hz0 : 0 < r.2 := lt_of_le_of_ne hr.1.2.1 h0.symm
      have hlim : Tendsto (fun Λ => feynmanMass m Λ q2 r.1 r.2) atTop atTop := by
        unfold feynmanMass
        exact tendsto_atTop_add_const_left _ _
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hz0)
      have := (hlim.inv_tendsto_atTop.const_sub (feynmanMass m M q2 r.1 r.2)⁻¹).const_mul
        (2 * m ^ 2 * r.2 * (1 - r.2))
      rwa [sub_zero] at this
  exact h.const_mul _

/-- **The limit `q² → 0-`**: `F₂` is continuous at vanishing momentum transfer. -/
theorem tendsto_pauliFormFactor_zero (α M : ℝ) {m : ℝ} (hm : m ≠ 0) :
    Tendsto (pauliFormFactor α m M) (𝓝[≤] 0) (𝓝 (pauliFormFactor α m M 0)) := by
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun r => 2 * (1 - r.2)⁻¹) (Eventually.of_forall fun q2 => ?_) ?_ integrable_bound ?_)
  · exact ((by fun_prop : Measurable fun r : ℝ × ℝ => 2 * m ^ 2 * r.2 * (1 - r.2)).mul
      (continuous_feynmanMass m M q2).measurable.inv).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with q2 hq
    filter_upwards [ae_lt_one] with r hr
    exact norm_weight_div_le hm hq hr.1 hr.2
  · filter_upwards [ae_lt_one] with r hr
    have hΔ := feynmanMass_pos (M := M) hm le_rfl hr.1 hr.2
    have h : Continuous fun q2 => feynmanMass m M q2 r.1 r.2 := by
      unfold feynmanMass
      fun_prop
    exact (((h.tendsto 0).inv₀ hΔ.ne').mono_left nhdsWithin_le_nhds).const_mul _

/-- **Schwinger's result**, `F₂(0) = α/2π`, for a photon without mass. -/
theorem pauliFormFactor_zero (α : ℝ) {m : ℝ} (hm : m ≠ 0) :
    pauliFormFactor α m 0 0 = α / (2 * π) := by
  have h : ∫ r in unitTriangle, 2 * m ^ 2 * r.2 * (1 - r.2) * (feynmanMass m 0 0 r.1 r.2)⁻¹
      = 1 := by
    rw [setIntegral_unitTriangle (integrableOn_pauliFormFactor hm 0 le_rfl)]
    have inner : ∀ᵐ z : ℝ, z ∈ uIoc (0 : ℝ) 1 → ∫ y in (0 : ℝ)..(1 - z),
        2 * m ^ 2 * z * (1 - z) * (feynmanMass m 0 0 y z)⁻¹ = 2 * z := by
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with z hz _
      have h1 : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
      have e : ∀ y : ℝ, 2 * m ^ 2 * z * (1 - z) * (feynmanMass m 0 0 y z)⁻¹
          = 2 * z / (1 - z) := by
        intro y
        have : feynmanMass m 0 0 y z = (1 - z) ^ 2 * m ^ 2 := by
          unfold feynmanMass
          ring
        rw [this]
        field_simp
      simp only [e]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel₀ _ h1]
    rw [intervalIntegral.integral_congr_ae inner, intervalIntegral.integral_const_mul,
      integral_id]
    norm_num
  rw [pauliFormFactor, h, mul_one]

/-- **The anomalous magnetic moment from the iterated integral.** For the vertex of one loop
with a photon without mass:

1. at finite `ε > 0` and `Λ` it has the two form factors `F₁` and `F₂`;
2. for `ε → 0+`, `F₂` tends to a function of `Λ` and `q²`;
3. for `Λ → ∞` this tends to a function of `q²`;
4. for `q² → 0-` that tends to `α/2π`. -/
theorem schwinger {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}
    (h : IsGammaFamily γ) (e : ℝ) {m : ℝ} (hm : m ≠ 0) :
    (∀ Λ ε : ℝ, 0 < ε → ∀ (p p' : Momentum) (u' u : n → ℂ),
      slash γ (fourMomentum m p) *ᵥ u = (m : ℂ) • u →
      slash γ (fourMomentum m p') *ᵥ u' = (m : ℂ) • u' → ∀ μ,
      vertexCorrection γ e m 0 Λ ε p p' u' u μ
        = formFactorOne (e ^ 2 / (4 * π)) m 0 Λ ε (momentumTransfer m p p')
            * diracBar γ u' (γ μ) u
          + formFactorTwo (e ^ 2 / (4 * π)) m 0 Λ ε (momentumTransfer m p p')
            * diracBar γ u' ((2 * (m : ℂ))⁻¹
                • pauliMatrixOf γ (fourMomentum m p' - fourMomentum m p) μ) u) ∧
    (∀ Λ q2 : ℝ, q2 ≤ 0 →
      Tendsto (fun ε => formFactorTwo (e ^ 2 / (4 * π)) m 0 Λ ε q2) (𝓝[>] 0)
        (𝓝 (regulatedPauliFormFactor (e ^ 2 / (4 * π)) m 0 Λ q2 : ℂ))) ∧
    (∀ q2 : ℝ, q2 ≤ 0 →
      Tendsto (fun Λ => regulatedPauliFormFactor (e ^ 2 / (4 * π)) m 0 Λ q2) atTop
        (𝓝 (pauliFormFactor (e ^ 2 / (4 * π)) m 0 q2))) ∧
    Tendsto (pauliFormFactor (e ^ 2 / (4 * π)) m 0) (𝓝[≤] 0)
      (𝓝 (e ^ 2 / (4 * π) / (2 * π))) := by
  refine ⟨fun Λ ε hε p p' u' u hu hu' μ => vertexCorrection_eq h e hm 0 Λ hε p p' hu hu' μ,
    fun Λ q2 hq => tendsto_formFactorTwo_epsilon _ 0 Λ hm hq,
    fun q2 hq => tendsto_regulatedPauliFormFactor _ 0 hm hq, ?_⟩
  rw [← pauliFormFactor_zero _ hm]
  exact tendsto_pauliFormFactor_zero _ 0 hm

end PhysicsMath.ParticlePhysics.RadiativeCorrections
