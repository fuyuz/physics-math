module

public import Mathlib.Topology.Order.Compact
public import PhysicsMath.Mathematics.SphereArchimedes
public import PhysicsMath.Mathematics.SphereZonal
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Postulates

/-!
# The thrust of an event

The momenta of the particles of an event are collected in a multiset. Its thrust is

`T = max_n ∑ |pᵢ·n| / ∑ |pᵢ|`

over the unit vectors `n`. The maximum is attained, `½ ≤ T ≤ 1`, and `T = 1` exactly if all
momenta are on one line: two narrow jets. For three momenta that add up to zero,
`T = 2 max |pᵢ| / ∑ |pᵢ|`, which for massless partons is the largest of the fractions `xᵢ`.

## Physical assumptions
None beyond the definition of the observable.

## Main definitions
- `thrust`

## Main results
- `exists_thrust_axis`, `thrust_le_one`, `half_le_thrust`
- `thrust_eq_one_iff`: `T = 1` exactly for momenta on one line
- `mem_span_pair_of_add_eq_zero`, `thrust_three`, `two_thirds_le_thrust_three`: three partons

## References
- E. Farhi, *Quantum chromodynamics test for jets*, Phys. Rev. Lett. **39**, 1587 (1977)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Jets

open MeasureTheory Set Metric Real Matrix PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped RealInnerProductSpace ENNReal

/-- `∑ |pᵢ·n|`. -/
noncomputable def projectedSum (s : Multiset Momentum) (n : Momentum) : ℝ :=
  (s.map fun p => |⟪p, n⟫|).sum

/-- `∑ |pᵢ|`. -/
noncomputable def momentumSum (s : Multiset Momentum) : ℝ := (s.map fun p => ‖p‖).sum

/-- The **thrust** of the momenta `s`, the largest value of `∑ |pᵢ·n| / ∑ |pᵢ|` over the unit
vectors `n`. It is the Lean value `0` if all momenta vanish. -/
noncomputable def thrust (s : Multiset Momentum) : ℝ :=
  sSup ((fun n => projectedSum s n / momentumSum s) '' sphere (0 : Momentum) 1)

variable {s : Multiset Momentum}

theorem continuous_projectedSum (s : Multiset Momentum) : Continuous (projectedSum s) :=
  continuous_multiset_sum s fun _ _ => by fun_prop

theorem momentumSum_nonneg (s : Multiset Momentum) : 0 ≤ momentumSum s :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hx
    exact norm_nonneg _

theorem momentumSum_pos (hs : ∃ p ∈ s, p ≠ 0) : 0 < momentumSum s := by
  obtain ⟨p, hp, h0⟩ := hs
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hp
  rw [momentumSum, Multiset.map_cons, Multiset.sum_cons]
  exact add_pos_of_pos_of_nonneg (norm_pos_iff.2 h0) (momentumSum_nonneg t)

private theorem abs_inner_le_norm_of_unit {n : Momentum} (hn : ‖n‖ = 1) (p : Momentum) :
    |⟪p, n⟫| ≤ ‖p‖ := by
  simpa [hn] using abs_real_inner_le_norm p n

theorem projectedSum_le_momentumSum {n : Momentum} (hn : ‖n‖ = 1) :
    projectedSum s n ≤ momentumSum s :=
  Multiset.sum_map_le_sum_map _ _ fun p _ => abs_inner_le_norm_of_unit hn p

/-- **The maximum exists**: there is a thrust axis. -/
theorem exists_thrust_axis (s : Multiset Momentum) :
    ∃ n : Momentum, ‖n‖ = 1 ∧ thrust s = projectedSum s n / momentumSum s ∧
      ∀ m : Momentum, ‖m‖ = 1 → projectedSum s m / momentumSum s ≤ thrust s := by
  have hne : (sphere (0 : Momentum) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hc : Continuous fun n => projectedSum s n / momentumSum s :=
    (continuous_projectedSum s).div_const _
  obtain ⟨n, hn, h, hmax⟩ := (isCompact_sphere (0 : Momentum) 1).exists_sSup_image_eq_and_ge hne
    hc.continuousOn
  refine ⟨n, mem_sphere_zero_iff_norm.1 hn, h, fun m hm => ?_⟩
  rw [thrust, h]
  exact hmax m (mem_sphere_zero_iff_norm.2 hm)

theorem thrust_le_one (s : Multiset Momentum) : thrust s ≤ 1 := by
  obtain ⟨n, hn, h, -⟩ := exists_thrust_axis s
  rw [h]
  exact div_le_one_of_le₀ (projectedSum_le_momentumSum hn) (momentumSum_nonneg s)

/-! ### The lower bound -/

/-- `∫ |p·n| dn = 2π |p|` over the unit sphere. -/
private theorem integral_abs_inner (p : Momentum) :
    ∫ n, |⟪p, WithLp.toLp 2 n⟫| ∂sphereMeasure 3 = 2 * π * ‖p‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  set a : Fin 3 → ℝ := ‖p‖⁻¹ • WithLp.ofLp p with ha
  have hr : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hpa : p = ‖p‖ • WithLp.toLp 2 a := by
    rw [ha, WithLp.toLp_smul, WithLp.toLp_ofLp, smul_inv_smul₀ hr.ne']
  have ha1 : a ⬝ᵥ a = 1 := by
    have h : ⟪(WithLp.toLp 2 a : Momentum), WithLp.toLp 2 a⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, ha, WithLp.toLp_smul, WithLp.toLp_ofLp, norm_smul,
        norm_inv, norm_norm, inv_mul_cancel₀ hr.ne', one_pow]
    rwa [EuclideanSpace.inner_toLp_toLp, star_trivial] at h
  have h : ∀ n : Fin 3 → ℝ, |⟪p, WithLp.toLp 2 n⟫| = ‖p‖ * |n ⬝ᵥ a| := by
    intro n
    conv_lhs => rw [hpa]
    rw [real_inner_smul_left, EuclideanSpace.inner_toLp_toLp, star_trivial, abs_mul, abs_norm]
  have h2 : ∫ z in (-1 : ℝ)..1, |z| = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (continuous_abs.intervalIntegrable _ _) (continuous_abs.intervalIntegrable _ _),
      intervalIntegral.integral_congr (g := fun z : ℝ => -z) (a := -1) (b := 0) fun z hz => by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hz
        exact abs_of_nonpos hz.2,
      intervalIntegral.integral_congr (g := fun z : ℝ => z) (a := 0) (b := 1) fun z hz => by
        rw [uIcc_of_le (zero_le_one' ℝ)] at hz
        exact abs_of_nonneg hz.1,
      intervalIntegral.integral_neg, integral_id, integral_id]
    norm_num
  simp only [h]
  rw [integral_const_mul, integral_sphere_zonal ha1 continuous_abs, h2]
  ring

private theorem integral_projectedSum (s : Multiset Momentum) :
    Integrable (fun n => projectedSum s (WithLp.toLp 2 n)) (sphereMeasure 3) ∧
      ∫ n, projectedSum s (WithLp.toLp 2 n) ∂sphereMeasure 3 = 2 * π * momentumSum s := by
  have hi : ∀ t : Multiset Momentum,
      Integrable (fun n => projectedSum t (WithLp.toLp 2 n)) (sphereMeasure 3) := fun t =>
    integrable_sphereMeasure_of_continuous
      ((continuous_projectedSum t).comp (PiLp.continuous_toLp 2 _))
  refine ⟨hi s, ?_⟩
  induction s using Multiset.induction_on with
  | empty => simp [projectedSum, momentumSum]
  | cons p t ih =>
    have e : ∀ n : Momentum, projectedSum (p ::ₘ t) n = |⟪p, n⟫| + projectedSum t n :=
      fun n => by rw [projectedSum, projectedSum, Multiset.map_cons, Multiset.sum_cons]
    have e' : momentumSum (p ::ₘ t) = ‖p‖ + momentumSum t := by
      rw [momentumSum, momentumSum, Multiset.map_cons, Multiset.sum_cons]
    simp only [e, e']
    rw [integral_add (integrable_sphereMeasure_of_continuous (by
      exact ((continuous_const.inner (PiLp.continuous_toLp 2 _)).abs))) (hi t),
      integral_abs_inner, ih]
    ring

/-- **The thrust is at least one half**: the average over the directions `n` of
`∑ |pᵢ·n|` is half of `∑ |pᵢ|`. -/
theorem half_le_thrust (hs : ∃ p ∈ s, p ≠ 0) : 1 / 2 ≤ thrust s := by
  have hM := momentumSum_pos hs
  obtain ⟨-, -, -, hmax⟩ := exists_thrust_axis s
  obtain ⟨hi, hint⟩ := integral_projectedSum s
  have htot : (sphereMeasure 3).real univ = 4 * π := by
    rw [Measure.real, sphereMeasure_three_univ, ENNReal.toReal_ofReal (by positivity)]
  have : IsFiniteMeasure (sphereMeasure 3) :=
    ⟨by rw [sphereMeasure_three_univ]; exact ENNReal.ofReal_lt_top⟩
  have h : ∫ n, projectedSum s (WithLp.toLp 2 n) ∂sphereMeasure 3
      ≤ ∫ _, thrust s * momentumSum s ∂sphereMeasure 3 := by
    refine integral_mono_ae hi (integrable_const _) ?_
    filter_upwards [ae_dotProduct_self_eq_one] with n hn
    have h1 : ‖(WithLp.toLp 2 n : Momentum)‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_toLp_toLp, star_trivial, hn, sqrt_one]
    exact (div_le_iff₀ hM).1 (hmax _ h1)
  rw [hint, integral_const, htot, smul_eq_mul] at h
  have h4 : (4 * π * momentumSum s) * (1 / 2) ≤ (4 * π * momentumSum s) * thrust s := by
    linear_combination h
  exact le_of_mul_le_mul_left h4 (by positivity)

/-! ### Momenta on one line -/

/-- **`T = 1` exactly if all momenta are on one line.** -/
theorem thrust_eq_one_iff (hs : ∃ p ∈ s, p ≠ 0) :
    thrust s = 1 ↔ ∃ n : Momentum, ‖n‖ = 1 ∧ ∀ p ∈ s, ∃ c : ℝ, p = c • n := by
  have hM := momentumSum_pos hs
  constructor
  · intro h
    obtain ⟨n, hn, hT, -⟩ := exists_thrust_axis s
    refine ⟨n, hn, fun p hp => ⟨⟪p, n⟫, ?_⟩⟩
    rw [h, eq_comm, div_eq_one_iff_eq hM.ne'] at hT
    have hp' : |⟪p, n⟫| = ‖p‖ := by
      refine le_antisymm (abs_inner_le_norm_of_unit hn p) (not_lt.1 fun hlt => ?_)
      exact hT.not_lt (Multiset.sum_lt_sum (fun q _ => abs_inner_le_norm_of_unit hn q)
        ⟨p, hp, hlt⟩)
    have h0 : ‖p - ⟪p, n⟫ • n‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs,
        sq_abs, ← hp', sq_abs]
      ring
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0))
  · rintro ⟨n, hn, h⟩
    obtain ⟨-, -, -, hmax⟩ := exists_thrust_axis s
    refine le_antisymm (thrust_le_one s) ?_
    refine le_of_eq_of_le ?_ (hmax n hn)
    rw [eq_comm, div_eq_one_iff_eq hM.ne', projectedSum, momentumSum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
    obtain ⟨c, rfl⟩ := h p hp
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, norm_smul, hn,
      mul_one, Real.norm_eq_abs]

/-! ### Three momenta -/

theorem projectedSum_three (p q r n : Momentum) :
    projectedSum {p, q, r} n = |⟪p, n⟫| + |⟪q, n⟫| + |⟪r, n⟫| := by
  simp [projectedSum, add_assoc]

theorem momentumSum_three (p q r : Momentum) : momentumSum {p, q, r} = ‖p‖ + ‖q‖ + ‖r‖ := by
  simp [momentumSum, add_assoc]

/-- Three momenta that add up to zero lie in a plane: the third is in the span of the others. -/
theorem mem_span_pair_of_add_eq_zero {p q r : Momentum} (h : p + q + r = 0) :
    r ∈ Submodule.span ℝ {p, q} := by
  rw [eq_neg_of_add_eq_zero_right h]
  exact neg_mem (add_mem (Submodule.subset_span (mem_insert _ _))
    (Submodule.subset_span (mem_insert_of_mem _ rfl)))

/-- **Three momenta that add up to zero**: `T = 2 max |pᵢ| / ∑ |pᵢ|`. -/
theorem thrust_three {p q r : Momentum} (h : p + q + r = 0) :
    thrust {p, q, r} = 2 * max ‖p‖ (max ‖q‖ ‖r‖) / (‖p‖ + ‖q‖ + ‖r‖) := by
  set m := max ‖p‖ (max ‖q‖ ‖r‖) with hm
  obtain ⟨n, hn, hT, hmax⟩ := exists_thrust_axis ({p, q, r} : Multiset Momentum)
  have h0 : ∀ v : Momentum, ⟪p, v⟫ + ⟪q, v⟫ + ⟪r, v⟫ = 0 := fun v => by
    rw [← inner_add_left, ← inner_add_left, h, inner_zero_left]
  have hS : 0 ≤ ‖p‖ + ‖q‖ + ‖r‖ := by positivity
  have hsum : momentumSum {p, q, r} = ‖p‖ + ‖q‖ + ‖r‖ := momentumSum_three p q r
  refine le_antisymm ?_ ?_
  · rw [hT, hsum, projectedSum_three]
    refine div_le_div_of_nonneg_right ?_ hS
    have hp := (abs_inner_le_norm_of_unit hn p).trans (le_max_left _ (max ‖q‖ ‖r‖))
    have hq := (abs_inner_le_norm_of_unit hn q).trans
      ((le_max_left _ ‖r‖).trans (le_max_right ‖p‖ _))
    have hr := (abs_inner_le_norm_of_unit hn r).trans
      ((le_max_right ‖q‖ _).trans (le_max_right ‖p‖ _))
    rw [← hm] at hp hq hr
    have h1 := h0 n
    rcases abs_cases ⟪p, n⟫ with a | a <;> rcases abs_cases ⟪q, n⟫ with b | b <;>
      rcases abs_cases ⟪r, n⟫ with c | c <;> linarith
  · -- the direction of the largest momentum
    have key : ∀ v : Momentum, ‖v‖ = m → v = p ∨ v = q ∨ v = r →
        2 * m / (‖p‖ + ‖q‖ + ‖r‖) ≤ thrust {p, q, r} := by
      intro v hv hmem
      rcases (norm_nonneg v).eq_or_lt with h1 | h1
      · rw [← hv, ← h1, mul_zero, zero_div, hT, hsum, projectedSum_three]
        positivity
      set u : Momentum := ‖v‖⁻¹ • v with hu
      have hu1 : ‖u‖ = 1 := by
        rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
      have hvu : ⟪v, u⟫ = m := by
        rw [hu, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hv]
        field_simp
      refine le_trans ?_ (hmax u hu1)
      rw [hsum, projectedSum_three]
      refine div_le_div_of_nonneg_right ?_ hS
      have hu0 := h0 u
      have hv2 : m ≤ |⟪v, u⟫| := hvu ▸ le_abs_self _
      have a1 := le_abs_self ⟪p, u⟫
      have a2 := neg_abs_le ⟪p, u⟫
      have b1 := le_abs_self ⟪q, u⟫
      have b2 := neg_abs_le ⟪q, u⟫
      have c1 := le_abs_self ⟪r, u⟫
      have c2 := neg_abs_le ⟪r, u⟫
      rcases hmem with rfl | rfl | rfl <;> linarith
    rcases max_choice ‖p‖ (max ‖q‖ ‖r‖) with h1 | h1
    · exact key p (h1.symm.trans hm.symm) (Or.inl rfl)
    rcases max_choice ‖q‖ ‖r‖ with h2 | h2
    · exact key q ((h1.trans h2).symm.trans hm.symm) (Or.inr (Or.inl rfl))
    · exact key r ((h1.trans h2).symm.trans hm.symm) (Or.inr (Or.inr rfl))

/-- For three momenta that add up to zero, not all zero, `T ≥ 2/3`. -/
theorem two_thirds_le_thrust_three {p q r : Momentum} (h : p + q + r = 0)
    (h0 : 0 < ‖p‖ + ‖q‖ + ‖r‖) : 2 / 3 ≤ thrust {p, q, r} := by
  rw [thrust_three h, le_div_iff₀ h0]
  have h1 := le_max_left ‖p‖ (max ‖q‖ ‖r‖)
  have h2 := (le_max_left ‖q‖ ‖r‖).trans (le_max_right ‖p‖ _)
  have h3 := (le_max_right ‖q‖ ‖r‖).trans (le_max_right ‖p‖ _)
  linarith

end PhysicsMath.ParticlePhysics.Jets
