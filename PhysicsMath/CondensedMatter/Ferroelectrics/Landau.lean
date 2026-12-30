module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import PhysicsMath.StatisticalMechanics.RenormalizationGroup.MeanFieldExponents

/-!
# Landau's theory of a ferroelectric: a continuous transition

The free energy per volume of a ferroelectric with the polarization `P` in the field `E` is
`F = α P²/2 + b P⁴/4 - E P` with `b > 0`. At `E = 0` the minimum is `P = 0` for `α ≥ 0` and
`P = ±√(-α/b)` for `α < 0`: a spontaneous polarization appears continuously. The susceptibility
`dP/dE` of the stable state is `1/α` above the transition and `1/(2|α|)` below it.

## Physical assumptions
The free energy is an input that describes the material. It is an approximation: the expansion in
`P` is cut off, the polarization is uniform and has one component, and fluctuations are neglected
(mean-field theory).

## Main definitions
- `landauEnergy`, `landauForceField`

## Main results
- `isMinOn_landauEnergy_of_nonneg`, `isMinOn_landauEnergy_iff`
- `isLocalMin_landauEnergy_of_pos`, `hasDerivAt_of_equilibrium`
- `exists_response_paraelectric`, `exists_response_ferroelectric`: the factor `2`
- `iInf_landauEnergy`: the relation to `landauFreeEnergy`

## References
- W. Cochran, *Crystal Stability and the Theory of Ferroelectricity*,
  Phys. Rev. Lett. **3**, 412 (1959), doi 10.1103/PhysRevLett.3.412
-/

@[expose] public section

open Real Set Filter PhysicsMath.StatisticalMechanics.RenormalizationGroup
open scoped Topology

namespace PhysicsMath.CondensedMatter.Ferroelectrics

/-- **Landau's free energy** `α P²/2 + b P⁴/4 - E P` of a ferroelectric. -/
noncomputable def landauEnergy (α b E P : ℝ) : ℝ := α * P ^ 2 / 2 + b * P ^ 4 / 4 - E * P

/-- The field `α P + b P³` that holds the polarization `P` in equilibrium. -/
def landauForceField (α b P : ℝ) : ℝ := α * P + b * P ^ 3

variable {α b E P : ℝ}

theorem hasStrictDerivAt_landauForceField (α b P : ℝ) :
    HasStrictDerivAt (landauForceField α b) (α + 3 * b * P ^ 2) P := by
  refine (((hasStrictDerivAt_id P).const_mul α).add
    ((hasStrictDerivAt_pow 3 P).const_mul b)).congr_deriv ?_
  push_cast
  ring

theorem hasDerivAt_landauEnergy (α b E P : ℝ) :
    HasDerivAt (landauEnergy α b E) (landauForceField α b P - E) P := by
  refine (((((hasDerivAt_pow 2 P).const_mul α).div_const 2).add
    (((hasDerivAt_pow 4 P).const_mul b).div_const 4)).sub
    ((hasDerivAt_id P).const_mul E)).congr_deriv ?_
  rw [landauForceField]
  push_cast
  ring

/-- The change of the energy from an equilibrium, exactly. -/
theorem landauEnergy_sub_equilibrium {P₀ : ℝ} (h : landauForceField α b P₀ = E) (P : ℝ) :
    landauEnergy α b E P - landauEnergy α b E P₀
      = (P - P₀) ^ 2 * (α / 2 + b * (P ^ 2 + 2 * P * P₀ + 3 * P₀ ^ 2) / 4) := by
  rw [← h, landauEnergy, landauEnergy, landauForceField]
  ring

/-- An equilibrium with positive curvature `F'' = α + 3 b P²` is a local minimum. -/
theorem isLocalMin_landauEnergy_of_pos {P₀ : ℝ} (h : landauForceField α b P₀ = E)
    (hc : 0 < α + 3 * b * P₀ ^ 2) : IsLocalMin (landauEnergy α b E) P₀ := by
  have h1 : Continuous fun P => α / 2 + b * (P ^ 2 + 2 * P * P₀ + 3 * P₀ ^ 2) / 4 := by
    fun_prop
  have h2 : 0 < α / 2 + b * (P₀ ^ 2 + 2 * P₀ * P₀ + 3 * P₀ ^ 2) / 4 := by linarith
  filter_upwards [(h1.tendsto P₀).eventually_const_lt h2] with P hP
  rw [← sub_nonneg, landauEnergy_sub_equilibrium h]
  exact mul_nonneg (sq_nonneg _) hP.le

/-- **Without a field, `P = 0` is the only minimum for `α ≥ 0`.** -/
theorem isMinOn_landauEnergy_of_nonneg (hα : 0 ≤ α) (hb : 0 < b) :
    IsMinOn (landauEnergy α b 0) univ P ↔ P = 0 := by
  have h0 : ∀ Q, landauEnergy α b 0 Q = α * Q ^ 2 / 2 + b * Q ^ 4 / 4 := fun Q => by
    rw [landauEnergy, zero_mul, sub_zero]
  have hz : landauEnergy α b 0 0 = 0 := by
    rw [h0]
    ring
  have hnn : ∀ Q, 0 ≤ landauEnergy α b 0 Q := fun Q => by
    rw [h0]
    positivity
  constructor
  · intro h
    have h1 := isMinOn_univ_iff.mp h 0
    rw [hz, h0] at h1
    have h2 : 0 ≤ α * P ^ 2 := mul_nonneg hα (sq_nonneg _)
    have h3 : 0 ≤ b * P ^ 4 := by positivity
    have h4 : b * P ^ 4 = 0 := by linarith
    exact (pow_eq_zero_iff four_ne_zero).mp ((mul_eq_zero.mp h4).resolve_left hb.ne')
  · rintro rfl
    refine isMinOn_univ_iff.mpr fun Q => ?_
    rw [hz]
    exact hnn Q

/-- **Without a field, for `α < 0` the minima are exactly `P = ±√(-α/b)`.** -/
theorem isMinOn_landauEnergy_iff (hα : α < 0) (hb : 0 < b) :
    IsMinOn (landauEnergy α b 0) univ P ↔ P = √(-α / b) ∨ P = -√(-α / b) := by
  set s := √(-α / b) with hs
  have hs2 : s ^ 2 = -α / b := Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hα.le) hb.le)
  have hα' : α = -(b * s ^ 2) := by
    rw [hs2]
    field_simp
  have h : ∀ Q, landauEnergy α b 0 Q = b / 4 * (Q ^ 2 - s ^ 2) ^ 2 - b * s ^ 4 / 4 := fun Q => by
    rw [landauEnergy, hα']
    ring
  rw [← sq_eq_sq_iff_eq_or_eq_neg, isMinOn_univ_iff]
  constructor
  · intro hmin
    have h1 := hmin s
    rw [h, h] at h1
    have h2 : b / 4 * (P ^ 2 - s ^ 2) ^ 2 ≤ 0 := by
      have h3 : b / 4 * (s ^ 2 - s ^ 2) ^ 2 = 0 := by ring
      linarith
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
      (le_antisymm (nonpos_of_mul_nonpos_right h2 (by positivity)) (sq_nonneg _)))
  · intro hP Q
    rw [h, h, hP, sub_self, zero_pow two_ne_zero, mul_zero]
    exact sub_le_sub_right (by positivity) _

/-- **The susceptibility**: a family of equilibria that depends continuously on the field has
the derivative `1/F'' = 1/(α + 3 b P²)`. -/
theorem hasDerivAt_of_equilibrium {p : ℝ → ℝ} (hp : ContinuousAt p E)
    (heq : ∀ᶠ e in 𝓝 E, landauForceField α b (p e) = e) (hc : α + 3 * b * p E ^ 2 ≠ 0) :
    HasDerivAt p (α + 3 * b * p E ^ 2)⁻¹ E :=
  HasDerivAt.of_local_left_inverse hp (hasStrictDerivAt_landauForceField α b (p E)).hasDerivAt hc
    heq

/-- Through every equilibrium with `F'' > 0` goes a family of local minima. -/
theorem exists_response {P₀ : ℝ} (hc : 0 < α + 3 * b * P₀ ^ 2) :
    ∃ p : ℝ → ℝ, p (landauForceField α b P₀) = P₀ ∧
      (∀ᶠ e in 𝓝 (landauForceField α b P₀),
        landauForceField α b (p e) = e ∧ IsLocalMin (landauEnergy α b e) (p e)) ∧
      HasDerivAt p (α + 3 * b * P₀ ^ 2)⁻¹ (landauForceField α b P₀) := by
  have hf := hasStrictDerivAt_landauForceField α b P₀
  set p := hf.localInverse (landauForceField α b) _ P₀ hc.ne' with hp
  have h0 : p (landauForceField α b P₀) = P₀ :=
    (hf.hasStrictFDerivAt_equiv hc.ne').localInverse_apply_image
  have hcont : ContinuousAt p (landauForceField α b P₀) :=
    (hf.hasStrictFDerivAt_equiv hc.ne').localInverse_continuousAt
  have heq : ∀ᶠ e in 𝓝 (landauForceField α b P₀), landauForceField α b (p e) = e :=
    (hf.hasStrictFDerivAt_equiv hc.ne').eventually_right_inverse
  have hpos : ∀ᶠ e in 𝓝 (landauForceField α b P₀), 0 < α + 3 * b * p e ^ 2 := by
    have h : ContinuousAt (fun e => α + 3 * b * p e ^ 2) (landauForceField α b P₀) :=
      continuousAt_const.add (continuousAt_const.mul (hcont.pow 2))
    exact h.tendsto.eventually_const_lt (by rwa [h0])
  refine ⟨p, h0, ?_, ?_⟩
  · filter_upwards [heq, hpos] with e h1 h2
    exact ⟨h1, isLocalMin_landauEnergy_of_pos h1 h2⟩
  · have h := hasDerivAt_of_equilibrium hcont heq (by rw [h0]; exact hc.ne')
    rwa [h0] at h

/-- **Above the transition the susceptibility is `1/α`.** -/
theorem exists_response_paraelectric (hα : 0 < α) :
    ∃ p : ℝ → ℝ, p 0 = 0 ∧
      (∀ᶠ e in 𝓝 0, landauForceField α b (p e) = e ∧ IsLocalMin (landauEnergy α b e) (p e)) ∧
      HasDerivAt p α⁻¹ 0 := by
  have h0 : landauForceField α b 0 = 0 := by
    rw [landauForceField]
    ring
  have h1 : α + 3 * b * (0 : ℝ) ^ 2 = α := by ring
  have h := exists_response (α := α) (b := b) (P₀ := 0) (h1.symm ▸ hα)
  rwa [h0, h1] at h

/-- **Below the transition the susceptibility is `1/(2|α|)`**, on the state of spontaneous
polarization `√(-α/b)`. -/
theorem exists_response_ferroelectric (hα : α < 0) (hb : 0 < b) :
    ∃ p : ℝ → ℝ, p 0 = √(-α / b) ∧
      (∀ᶠ e in 𝓝 0, landauForceField α b (p e) = e ∧ IsLocalMin (landauEnergy α b e) (p e)) ∧
      HasDerivAt p (2 * |α|)⁻¹ 0 := by
  have hs2 : √(-α / b) ^ 2 = -α / b := Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hα.le) hb.le)
  have h0 : landauForceField α b (√(-α / b)) = 0 := by
    rw [landauForceField, pow_succ, hs2]
    field_simp
    ring
  have h1 : α + 3 * b * √(-α / b) ^ 2 = 2 * |α| := by
    rw [hs2, abs_of_neg hα]
    field_simp
    ring
  have h := exists_response (α := α) (b := b) (P₀ := √(-α / b))
    (h1.symm ▸ mul_pos two_pos (abs_pos.mpr hα.ne))
  rwa [h0, h1] at h

/-- The minimum of Landau's energy of a ferroelectric is Landau's free energy of
`MeanFieldExponents.lean` with rescaled variables, so that the same critical exponents hold. -/
theorem iInf_landauEnergy (hb : 0 < b) (α E : ℝ) :
    ⨅ P, landauEnergy α b E P = landauFreeEnergy (α / √b) (E / √(√b / 2)) := by
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb
  have hb2 : √b ^ 2 = b := Real.sq_sqrt hb.le
  set c := √(√b / 2) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (half_pos hsb)
  have hc2 : c ^ 2 = √b / 2 := Real.sq_sqrt (half_pos hsb).le
  rw [landauFreeEnergy, ← Equiv.iInf_comp (Equiv.mulLeft₀ c hc0.ne')
    (g := fun m => α / √b * m ^ 2 + m ^ 4 - E / c * m)]
  refine iInf_congr fun P => ?_
  have h4 : (c * P) ^ 4 = b * P ^ 4 / 4 := by
    rw [mul_pow, show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2, div_pow, hb2]
    ring
  have h2 : α / √b * (c * P) ^ 2 = α * P ^ 2 / 2 := by
    rw [mul_pow, hc2]
    field_simp
  have h1 : E / c * (c * P) = E * P := by
    rw [← mul_assoc, div_mul_cancel₀ _ hc0.ne']
  rw [Equiv.mulLeft₀_apply, h1, h2, h4, landauEnergy]

end PhysicsMath.CondensedMatter.Ferroelectrics
