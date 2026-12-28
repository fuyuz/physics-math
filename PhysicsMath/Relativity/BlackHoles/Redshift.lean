module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Relativity.BlackHoles.Geodesics

/-!
# The gravitational redshift

Static observers stay at a fixed position; they are not in free fall. Light on a geodesic has the
conserved energy `E`, and a static observer measures a frequency proportional to
`E / sqrt(1 - r_s/r)`. Hence `ν₁/ν₂ = sqrt((1 - r_s/r₂)/(1 - r_s/r₁))`.

## Physical assumptions
- Light moves on null geodesics, the free fall of `General/Postulates.lean`
  (`isFreeFallOn_iff_isGeodesicOn`), and an observer measures the frequency `measuredFrequency`
  (`General/LocalGeodesic.lean`).

## Main results
- `frequency_ratio`
- `isGeodesicOn_outgoingLight`: an example of a light ray that the statement applies to

## References
- R. M. Wald, *General Relativity*, §6.3
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

variable {rs : ℝ} {hrs : 0 ≤ rs} {x : ℝ → Fin 4 → ℝ} {s : Set ℝ} {y : Fin 4 → ℝ} {l₁ l₂ : ℝ}

/-- The velocity `u^μ` of a **static observer** at `y`, at rest in the coordinates. -/
noncomputable def staticVelocity (rs : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Pi.single 0 (Real.sqrt (1 - rs / y 1))⁻¹

private theorem lapse_pos (hrs : 0 ≤ rs) (hy : y ∈ schwarzschildDomain rs) : 0 < 1 - rs / y 1 := by
  have h : 0 < y 1 := lt_of_le_of_lt hrs hy.1
  rw [sub_pos, div_lt_one h]
  exact hy.1

/-- The velocity of a static observer is normalized. -/
theorem metric_staticVelocity (hrs : 0 ≤ rs) (hy : y ∈ schwarzschildDomain rs) :
    staticVelocity rs y ⬝ᵥ ((schwarzschildMetric rs hrs).toFun y *ᵥ staticVelocity rs y) = 1 := by
  have hf := lapse_pos hrs hy
  rw [metric_schwarzschildMetric]
  simp only [staticVelocity, Pi.single_eq_same, Fin.reduceEq, ne_eq, not_false_eq_true,
    Pi.single_eq_of_ne]
  rw [inv_pow, Real.sq_sqrt hf.le, mul_inv_cancel₀ hf.ne']
  ring

/-- A static observer measures `(1 - r_s/r) k⁰ / sqrt(1 - r_s/r)`. -/
theorem measuredFrequency_static (y k : Fin 4 → ℝ) :
    measuredFrequency (schwarzschildMetric rs hrs) y (staticVelocity rs y) k
      = (1 - rs / y 1) * k 0 / Real.sqrt (1 - rs / y 1) := by
  have hg : (schwarzschildMetric rs hrs).toFun y
      = Matrix.diagonal fun a => schwarzschildDiagonal rs a y := rfl
  rw [measuredFrequency, hg, staticVelocity, single_dotProduct, Matrix.mulVec_diagonal]
  simp only [schwarzschildDiagonal, Matrix.cons_val_zero]
  ring

/-- **The gravitational redshift between static observers**:
`ν₁/ν₂ = sqrt((1 - r_s/r₂)/(1 - r_s/r₁))` for light that passes the radius `r₁` at the parameter
`l₁` and the radius `r₂` at `l₂`. -/
theorem frequency_ratio (hx : IsGeodesicOn (schwarzschildMetric rs hrs) x s) (hs : IsOpen s)
    (hs' : IsPreconnected s) (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s)
    (hν : measuredFrequency (schwarzschildMetric rs hrs) (x l₂) (staticVelocity rs (x l₂))
      (deriv x l₂) ≠ 0) :
    measuredFrequency (schwarzschildMetric rs hrs) (x l₁) (staticVelocity rs (x l₁)) (deriv x l₁)
        / measuredFrequency (schwarzschildMetric rs hrs) (x l₂) (staticVelocity rs (x l₂))
          (deriv x l₂)
      = Real.sqrt ((1 - rs / x l₂ 1) / (1 - rs / x l₁ 1)) := by
  have hf₁ := lapse_pos hrs (hx.mem_domain l₁ h₁)
  have hf₂ := lapse_pos hrs (hx.mem_domain l₂ h₂)
  have hE : (1 - rs / x l₁ 1) * deriv x l₁ 0 = (1 - rs / x l₂ 1) * deriv x l₂ 0 :=
    energy_eq hx hs hs' h₁ h₂
  rw [measuredFrequency_static] at hν
  rw [measuredFrequency_static, measuredFrequency_static, hE, Real.sqrt_div hf₂.le]
  have h1 := (Real.sqrt_pos.2 hf₁).ne'
  have h2 := (Real.sqrt_pos.2 hf₂).ne'
  have h3 : (1 - rs / x l₂ 1) * deriv x l₂ 0 ≠ 0 := fun h => hν (by rw [h, zero_div])
  rw [div_div_div_cancel_left₀ _ _ h3]

/-! ### An outgoing light ray -/

/-- The radial light ray `t = r + r_s log(r - r_s)`, with `r` as the parameter. -/
noncomputable def outgoingLight (rs : ℝ) (l : ℝ) : Fin 4 → ℝ :=
  ![l + rs * Real.log (l - rs), l, Real.pi / 2, 0]

theorem hasDerivAt_outgoingLight {l : ℝ} (hl : rs < l) :
    HasDerivAt (outgoingLight rs) ![l / (l - rs), 1, 0, 0] l := by
  have h : l - rs ≠ 0 := (sub_pos.2 hl).ne'
  refine hasDerivAt_pi.2 fun a => ?_
  fin_cases a
  · change HasDerivAt (fun l => l + rs * Real.log (l - rs)) (l / (l - rs)) l
    refine ((hasDerivAt_id l).add ((((hasDerivAt_id l).sub_const rs).log h).const_mul
      rs)).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  · exact hasDerivAt_id l
  · exact hasDerivAt_const l (Real.pi / 2)
  · exact hasDerivAt_const l 0

theorem outgoingLight_mem {l : ℝ} (hl : rs < l) : outgoingLight rs l ∈ schwarzschildDomain rs :=
  ⟨hl, div_pos Real.pi_pos two_pos, half_lt_self Real.pi_pos⟩

/-- The outgoing light ray is a geodesic outside the horizon. -/
theorem isGeodesicOn_outgoingLight (hrs : 0 ≤ rs) :
    IsGeodesicOn (schwarzschildMetric rs hrs) (outgoingLight rs) (Ioi rs) := by
  have hd : ∀ l ∈ Ioi rs, deriv (outgoingLight rs) l = ![l / (l - rs), 1, 0, 0] :=
    fun l hl => (hasDerivAt_outgoingLight hl).deriv
  refine ⟨fun l hl => outgoingLight_mem hl,
    fun l hl => (hasDerivAt_outgoingLight hl).differentiableAt, fun l (hl : rs < l) => ?_⟩
  have h : l - rs ≠ 0 := (sub_pos.2 hl).ne'
  have hl0 : l ≠ 0 := (lt_of_le_of_lt hrs hl).ne'
  have heq : deriv (outgoingLight rs) =ᶠ[𝓝 l] fun l => ![l / (l - rs), 1, 0, 0] :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hl) hd
  have h1 : outgoingLight rs l 1 = l := by simp [outgoingLight]
  have h2 : outgoingLight rs l 2 = Real.pi / 2 := by simp [outgoingLight]
  have hacc : HasDerivAt (fun l => ![l / (l - rs), 1, 0, 0])
      ![-(rs / (l - rs) ^ 2), 0, 0, 0] l := by
    refine hasDerivAt_pi.2 fun a => ?_
    fin_cases a
    · change HasDerivAt (fun l => l / (l - rs)) (-(rs / (l - rs) ^ 2)) l
      refine ((hasDerivAt_id l).fun_div ((hasDerivAt_id l).sub_const rs) h).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    · exact hasDerivAt_const l 1
    · exact hasDerivAt_const l 0
    · exact hasDerivAt_const l 0
  have hterm : -geodesicTerm (schwarzschildMetric rs hrs) (outgoingLight rs l)
      (deriv (outgoingLight rs) l) = ![-(rs / (l - rs) ^ 2), 0, 0, 0] := by
    rw [hd l hl, geodesicTerm_schwarzschildMetric hrs (outgoingLight_mem hl)]
    ext a
    fin_cases a <;> simp [h1, h2]
    · field_simp
    · have e : rs * (l - rs) / (2 * l ^ 3) * (l / (l - rs)) ^ 2 = rs / (2 * l * (l - rs)) := by
        rw [div_pow, div_mul_div_comm, div_eq_div_iff
          (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hl0)) (pow_ne_zero 2 h))
          (mul_ne_zero (mul_ne_zero two_ne_zero hl0) h)]
        ring
      rw [e, sub_self]
  rw [hterm]
  exact hacc.congr_of_eventuallyEq heq

/-- The outgoing light ray is null. -/
theorem metric_outgoingLight (hrs : 0 ≤ rs) {l : ℝ} (hl : rs < l) :
    deriv (outgoingLight rs) l
      ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (outgoingLight rs l) *ᵥ deriv (outgoingLight rs) l)
      = 0 := by
  have h : l - rs ≠ 0 := (sub_pos.2 hl).ne'
  have hl0 : l ≠ 0 := (lt_of_le_of_lt hrs hl).ne'
  have h1 : outgoingLight rs l 1 = l := by simp [outgoingLight]
  rw [(hasDerivAt_outgoingLight hl).deriv, metric_schwarzschildMetric, h1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

end PhysicsMath.Relativity.BlackHoles
