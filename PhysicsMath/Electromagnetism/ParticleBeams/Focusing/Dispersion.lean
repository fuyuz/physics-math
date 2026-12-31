module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Electromagnetism.ParticleBeams.Focusing.HillEquation
public import PhysicsMath.Mathematics.LinearODE

/-!
# Dispersion and momentum compaction

A particle whose momentum differs by the fraction `δ` obeys, to first order,
`x'' + K(s) x = δ h(s)`, `h = 1/ρ` the curvature of the design orbit. If one is not an eigenvalue
of the map of one period, there is exactly one periodic solution `D(s) δ` (the **dispersion**).
The orbit displaced by `δ D` has the length `∫ √((1 + h δ D)² + (δ D')²) ds`, whose relative
change per `δ` is the **momentum compaction** `(1/C) ∮ D h ds`.

## Physical assumptions
- Input that describes the system: the linearized equation of motion with periodic continuous
  focusing `K` and curvature `h`. Its derivation from the motion in the field of the magnets is
  not done here.

## Main results
- `exists_isDriven`: the driven equation has a solution for all initial data
- `IsDriven.periodic_iff`: a solution is periodic iff it returns after one period
- `existsUnique_periodic_dispersion`
- `hasDerivAt_orbitLength`: **the momentum compaction**

## References
- E. D. Courant, H. S. Snyder, *Theory of the alternating-gradient synchrotron*, Ann. Phys. **3**,
  1 (1958), doi 10.1016/0003-4916(58)90012-5
-/

@[expose] public section

open Matrix Function Real MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics

/-- A solution `x` with the derivative `v` of `x'' + K(s) x = f(s)`. -/
structure IsDriven (K f x v : ℝ → ℝ) : Prop where
  /-- `v` is the slope. -/
  hasDerivAt_position : ∀ s, HasDerivAt x (v s) s
  /-- The driven equation of motion. -/
  hasDerivAt_slope : ∀ s, HasDerivAt v (f s - K s * x s) s

variable {K f x v y w h c c' d d' : ℝ → ℝ} {L : ℝ}

theorem exists_isDriven (hK : Continuous K) (hf : Continuous f) (x₀ v₀ : ℝ) :
    ∃ x v : ℝ → ℝ, IsDriven K f x v ∧ x 0 = x₀ ∧ v 0 = v₀ := by
  set A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun s =>
    (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
      + (-(K s)) • (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) with hA
  have hAc : Continuous A := continuous_const.add (hK.neg.smul continuous_const)
  obtain ⟨z, h0, hz⟩ := exists_hasDerivAt_linear hAc (g := fun s => (0, f s))
    (continuous_const.prodMk hf) (x₀, v₀)
  refine ⟨fun s => (z s).1, fun s => (z s).2, ⟨fun s => ?_, fun s => ?_⟩, by simp [h0],
    by simp [h0]⟩
  · have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hz s)
    simpa [hA, Function.comp_def] using h
  · have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hz s)
    refine h.congr_deriv ?_
    simp [hA]
    ring

/-- The difference of two driven solutions solves the free equation. -/
theorem IsDriven.sub (h : IsDriven K f x v) (h' : IsDriven K f y w) :
    IsHillMotion K (fun s => x s - y s) (fun s => v s - w s) := by
  refine ⟨fun s => (h.hasDerivAt_position s).sub (h'.hasDerivAt_position s), fun s => ?_⟩
  exact ((h.hasDerivAt_slope s).sub (h'.hasDerivAt_slope s)).congr_deriv (by ring)

/-- For periodic `K` and `f` a solution is periodic iff its state returns after one period. -/
theorem IsDriven.periodic_iff (hm : IsDriven K f x v) (hK : Continuous K) (hKp : Periodic K L)
    (hfp : Periodic f L) : Periodic x L ↔ x L = x 0 ∧ v L = v 0 := by
  have hs : IsDriven K f (fun s => x (s + L)) (fun s => v (s + L)) := by
    refine ⟨fun s => (hm.hasDerivAt_position (s + L)).comp_add_const s L, fun s => ?_⟩
    refine ((hm.hasDerivAt_slope (s + L)).comp_add_const s L).congr_deriv ?_
    rw [hKp s, hfp s]
  constructor
  · intro hp
    have h0 : x L = x 0 := by simpa using hp 0
    refine ⟨h0, ?_⟩
    have e : (fun s => x (s + L)) = x := funext hp
    have h1 := (hs.hasDerivAt_position 0).unique (e ▸ hm.hasDerivAt_position 0)
    simpa using h1
  · rintro ⟨h0, h1⟩ s
    have hd := (hs.sub hm).unique ((hm.sub hm).linear_combination (hm.sub hm) 0 0) hK
      (by simp [h0]) (by simp [h1])
    have := congrFun hd.1 s
    simpa [sub_eq_zero] using this

/-- **The dispersion**: if `det (1 - M) ≠ 0` for the map `M` of one period, the equation
`x'' + K x = δ h` has exactly one periodic solution, `δ D`. -/
theorem existsUnique_periodic_dispersion (hK : Continuous K) (hKp : Periodic K L)
    (hh : Continuous h) (hhp : Periodic h L) (hb : IsHillBasis K c c' d d')
    (hM : (1 - transferMatrix c c' d d' L).det ≠ 0) :
    ∃ D D' : ℝ → ℝ, IsDriven K h D D' ∧ Periodic D L ∧
      ∀ (δ : ℝ) (x v : ℝ → ℝ), IsDriven K (fun s => δ * h s) x v → Periodic x L →
        x = fun s => δ * D s := by
  obtain ⟨p, p', hp, hp0, hp1⟩ := exists_isDriven hK hh 0 0
  set M := transferMatrix c c' d d' L with hMd
  have hunit : IsUnit (1 - M).det := isUnit_iff_ne_zero.2 hM
  set z := (1 - M)⁻¹ *ᵥ ![p L, p' L] with hz
  have hfix : (1 - M) *ᵥ z = ![p L, p' L] := by
    rw [hz, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  set D := fun s => p s + (z 0 * c s + z 1 * d s) with hD
  set D' := fun s => p' s + (z 0 * c' s + z 1 * d' s) with hD'
  have hm := hb.cosine.linear_combination hb.sine (z 0) (z 1)
  have hDm : IsDriven K h D D' := by
    refine ⟨fun s => (hp.hasDerivAt_position s).add (hm.hasDerivAt_position s), fun s => ?_⟩
    refine ((hp.hasDerivAt_slope s).add (hm.hasDerivAt_slope s)).congr_deriv ?_
    rw [hD]
    ring
  have h0 : D 0 = z 0 ∧ D' 0 = z 1 := by
    simp [hD, hD', hp0, hp1, hb.cos_zero, hb.sin_zero, hb.cos_slope_zero, hb.sin_slope_zero]
  have hDp : Periodic D L := by
    refine (hDm.periodic_iff hK hKp hhp).2 ?_
    have e0 := congrFun hfix 0
    have e1 := congrFun hfix 1
    simp [hMd, transferMatrix, mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    rw [h0.1, h0.2]
    constructor
    · simp only [hD]
      linear_combination -e0
    · simp only [hD']
      linear_combination -e1
  refine ⟨D, D', hDm, hDp, fun δ x v hx hxp => ?_⟩
  have hδD : IsDriven K (fun s => δ * h s) (fun s => δ * D s) (fun s => δ * D' s) := by
    refine ⟨fun s => (hDm.hasDerivAt_position s).const_mul δ, fun s => ?_⟩
    refine ((hDm.hasDerivAt_slope s).const_mul δ).congr_deriv ?_
    ring
  have hfp : Periodic (fun s => δ * h s) L := fun s => by simp only [hhp s]
  have hm' := hx.sub hδD
  have r1 := (hx.periodic_iff hK hKp hfp).1 hxp
  have r2 := (hδD.periodic_iff hK hKp hfp).1 fun s => by simp only [hDp s]
  have st := hb.state_eq hm' hK L
  rw [r1.1, r1.2, r2.1, r2.2, ← hMd] at st
  set u : Fin 2 → ℝ := ![x 0 - δ * D 0, v 0 - δ * D' 0] with hu
  have hu0 : (1 - M) *ᵥ u = 0 := by rw [sub_mulVec, one_mulVec, ← st, sub_self]
  have hu00 : u = 0 := eq_zero_of_mulVec_eq_zero hM hu0
  have e := hm'.unique ((hm'.linear_combination hm' 0 0)) hK
    (by simpa [hu] using congrFun hu00 0) (by simpa [hu] using congrFun hu00 1)
  funext s
  have := congrFun e.1 s
  simpa [sub_eq_zero] using this

private theorem small_displacement {δ a b B : ℝ} (hB : 0 ≤ B) (hδ : |δ| ≤ (2 * (B + 1))⁻¹)
    (h : |a| + |b| ≤ B) :
    1 / 4 ≤ (1 + δ * a) ^ 2 + (δ * b) ^ 2 ∧ |δ * a| ≤ 1 / 2 ∧ |δ * b| ≤ 1 / 2 := by
  have hr0 : (0 : ℝ) ≤ (2 * (B + 1))⁻¹ := by positivity
  have hrB : (2 * (B + 1))⁻¹ * B ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have h1 : |δ * a| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hδ (by linarith [abs_nonneg b]) (abs_nonneg _) hr0).trans hrB
  have h2 : |δ * b| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hδ (by linarith [abs_nonneg a]) (abs_nonneg _) hr0).trans hrB
  refine ⟨?_, h1, h2⟩
  have h3 : (1 / 2 : ℝ) ^ 2 ≤ (1 + δ * a) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [(abs_le.1 h1).1]) 2
  linarith [sq_nonneg (δ * b)]

/-- The length of the orbit displaced by `δ D` from the design orbit of length `L`. -/
noncomputable def orbitLength (h D D' : ℝ → ℝ) (L δ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, √((1 + h s * (δ * D s)) ^ 2 + (δ * D' s) ^ 2)

theorem orbitLength_zero (h D D' : ℝ → ℝ) (L : ℝ) : orbitLength h D D' L 0 = L := by
  simp [orbitLength]

/-- The derivative in `δ` of the length element `√((1 + δa)² + (δb)²)`, and its bound while
`|δa|, |δb| ≤ 1/2`. -/
private theorem hasDerivAt_lengthElement {a b δ : ℝ}
    (hG : 1 / 4 ≤ (1 + δ * a) ^ 2 + (δ * b) ^ 2) (ha : |δ * a| ≤ 1 / 2)
    (hb : |δ * b| ≤ 1 / 2) :
    ∃ e, HasDerivAt (fun δ => √((1 + δ * a) ^ 2 + (δ * b) ^ 2)) e δ ∧ |e| ≤ 4 * (|a| + |b|) := by
  have d1 : HasDerivAt (fun δ => 1 + δ * a) a δ := by
    simpa using ((hasDerivAt_id' δ).mul_const a).const_add 1
  have d2 : HasDerivAt (fun δ => δ * b) b δ := by
    simpa using (hasDerivAt_id' δ).mul_const b
  have hsqrt : 1 / 2 ≤ √((1 + δ * a) ^ 2 + (δ * b) ^ 2) := le_sqrt_of_sq_le (by linarith)
  refine ⟨_, ((d1.pow 2).add (d2.pow 2)).sqrt
    (by simp only [Pi.add_apply, Pi.pow_apply]; linarith), ?_⟩
  have h1 : |1 + δ * a| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.1 ha).1, (abs_le.1 ha).2]
  have n : |2 * (1 + δ * a) * a + 2 * (δ * b) * b| ≤ 4 * (|a| + |b|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul 2 (1 + _), abs_mul (2 * _), abs_mul 2 (δ * b), abs_two]
    have p := mul_le_mul_of_nonneg_right h1 (abs_nonneg a)
    have q := mul_le_mul_of_nonneg_right hb (abs_nonneg b)
    linarith [abs_nonneg b]
  simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [abs_div, abs_of_pos (by linarith : 0 < 2 * √((1 + δ * a) ^ 2 + (δ * b) ^ 2)),
    div_le_iff₀ (by linarith)]
  exact n.trans (le_mul_of_one_le_right (by positivity) (by linarith))

/-- **The momentum compaction**: the derivative of the length at `δ = 0` is `∮ D h ds`; divided
by the circumference `L` it is the relative change of the length per relative change of the
momentum. -/
theorem hasDerivAt_orbitLength {D D' : ℝ → ℝ} (hh : Continuous h) (hD : Continuous D)
    (hD' : Continuous D') :
    HasDerivAt (orbitLength h D D' L) (∫ s in (0 : ℝ)..L, D s * h s) 0 := by
  set G : ℝ → ℝ → ℝ := fun δ s => √((1 + δ * (h s * D s)) ^ 2 + (δ * D' s) ^ 2) with hG
  have hL : orbitLength h D D' L = fun δ => ∫ s in (0 : ℝ)..L, G δ s := by
    funext δ
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hG, mul_left_comm (h s)]
  have hGc : Continuous fun p : ℝ × ℝ => G p.1 p.2 := by
    rw [hG]
    fun_prop
  have hGs : ∀ δ, Continuous (G δ) := fun δ => hGc.comp (.prodMk_right δ)
  obtain ⟨B, hB⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    (f := fun s => |h s * D s| + |D' s|) (by fun_prop)
  set r := (2 * (|B| + 1))⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have key : ∀ δ ∈ Metric.ball (0 : ℝ) r, ∀ s ∈ uIoc 0 L,
      ∃ e, HasDerivAt (fun δ => G δ s) e δ ∧ |e| ≤ 4 * (|h s * D s| + |D' s|) := by
    intro δ hδ s hs
    have hb : |h s * D s| + |D' s| ≤ |B| := by
      have := hB s (uIoc_subset_uIcc hs)
      rw [norm_eq_abs, abs_of_nonneg (by positivity)] at this
      exact this.trans (le_abs_self B)
    rw [Metric.mem_ball, dist_zero_right, norm_eq_abs] at hδ
    obtain ⟨g1, g2, g3⟩ := small_displacement (abs_nonneg B) hδ.le hb
    exact hasDerivAt_lengthElement g1 g2 g3
  -- the derivative of the integrand, as `deriv`, is jointly measurable
  have hderiv : ∀ δ ∈ Metric.ball (0 : ℝ) r, ∀ s ∈ uIoc 0 L,
      HasDerivAt (fun δ => G δ s) (deriv (fun δ => G δ s) δ) δ := fun δ hδ s hs => by
    obtain ⟨e, he, -⟩ := key δ hδ s hs
    exact he.differentiableAt.hasDerivAt
  have res := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := fun δ s => deriv (fun δ => G δ s) δ) (μ := volume) (a := 0) (b := L)
    (x₀ := 0) (s := Metric.ball (0 : ℝ) r) (bound := fun s => 4 * (|h s * D s| + |D' s|))
    (Metric.ball_mem_nhds 0 hr0)
    (Eventually.of_forall fun δ => (hGs δ).aestronglyMeasurable)
    ((hGs 0).intervalIntegrable _ _)
    ((measurable_deriv_with_param (f := fun s δ => G δ s)
      (hGc.comp continuous_swap)).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun s hs δ hδ => by
      obtain ⟨e, he, hb⟩ := key δ hδ s hs
      rwa [he.deriv, norm_eq_abs])
    ((by fun_prop : Continuous fun s => 4 * (|h s * D s| + |D' s|)).intervalIntegrable _ _)
    (Eventually.of_forall fun s hs δ hδ => hderiv δ hδ s hs)
  rw [hL]
  refine res.2.congr_deriv (intervalIntegral.integral_congr fun s _ => ?_)
  have d1 : HasDerivAt (fun δ => 1 + δ * (h s * D s)) (h s * D s) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (h s * D s)).const_add 1
  have d2 : HasDerivAt (fun δ => δ * D' s) (D' s) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (D' s)
  have d := ((d1.pow 2).add (d2.pow 2)).sqrt (by simp)
  simp only [Pi.add_apply, Pi.pow_apply] at d
  exact d.deriv.trans (by simp [mul_comm])

end PhysicsMath.Electromagnetism.ParticleBeams
