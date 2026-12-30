module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A critical point between two critical points

A continuously differentiable function on a finite-dimensional space that tends to infinity at
infinity, with isolated critical points of which there are at least two, has a critical point that
is not a local minimum. The proof is the mountain pass argument: take the infimum, over the compact
connected sets that contain two critical points, of the maximum of the function, and push such a
set down along the gradient.

## Main results
- `exists_gradient_eq_zero_not_isLocalMin`
-/

@[expose] public section

open Set Filter Metric
open scoped Topology InnerProductSpace

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {F : E → ℝ} {G : E → E}

/-- A small step against the gradient lowers `F` by about `ε ‖∇F‖²`, uniformly on compact sets. -/
private theorem exists_step (hG : ∀ x, HasGradientAt F (G x) x) (hGc : Continuous G) {K : Set E}
    (hK : IsCompact K) {d : ℝ} (hd : 0 < d) {e : ℝ} (he : 0 < e) :
    ∃ ε > 0, ε ≤ e ∧ ∀ x ∈ K, F (x - ε • G x) - F x ≤ -ε * (‖G x‖ ^ 2 - d) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hGc.continuousOn
  have hM' : 0 < |M| + 1 := by positivity
  have huc : UniformContinuousOn G (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hGc.continuousOn
  obtain ⟨ρ, hρ, hρG⟩ := Metric.uniformContinuousOn_iff.1 huc (d / (|M| + 1)) (div_pos hd hM')
  set ε := min e (min (ρ / 2) 1 / (|M| + 1)) with hε
  have hε0 : 0 < ε := lt_min he (div_pos (lt_min (half_pos hρ) one_pos) hM')
  refine ⟨ε, hε0, min_le_left _ _, fun x hx => ?_⟩
  have hGx : ‖G x‖ ≤ |M| + 1 := (hM x hx).trans (by linarith [le_abs_self M])
  have hstep : ‖ε • G x‖ ≤ min (ρ / 2) 1 := by
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    calc ε * ‖G x‖ ≤ min (ρ / 2) 1 / (|M| + 1) * (|M| + 1) :=
          mul_le_mul (min_le_right _ _) hGx (norm_nonneg _)
            (div_nonneg (le_min (half_pos hρ).le zero_le_one) hM'.le)
      _ = min (ρ / 2) 1 := div_mul_cancel₀ _ hM'.ne'
  -- the mean value theorem along the step
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (x - t • G x))
      (-⟪G (x - t • G x), G x⟫_ℝ) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => x - t • G x) (-G x) t := by
      simpa using ((hasDerivAt_id t).smul_const (G x)).const_sub x
    have h2 := (hG (x - t • G x)).hasFDerivAt.comp_hasDerivAt t h1
    exact h2.congr_deriv (by simp)
  obtain ⟨t, ht, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => F (x - t • G x))
    (fun t => -⟪G (x - t • G x), G x⟫_ℝ) hε0
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => hderiv t)
  rw [zero_smul, sub_zero, sub_zero, eq_div_iff hε0.ne'] at hmv
  have htstep : ‖t • G x‖ ≤ min (ρ / 2) 1 := by
    refine le_trans ?_ hstep
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg hε0.le]
    exact mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)
  have hdist : dist (x - t • G x) x = ‖t • G x‖ := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  have hmem : x - t • G x ∈ cthickening 1 K :=
    mem_cthickening_of_dist_le _ x _ _ hx (hdist ▸ htstep.trans (min_le_right _ _))
  have hclose : ‖G (x - t • G x) - G x‖ < d / (|M| + 1) := by
    rw [← dist_eq_norm]
    refine hρG _ hmem x (self_subset_cthickening _ hx) ?_
    rw [hdist]
    exact (htstep.trans (min_le_left _ _)).trans_lt (half_lt_self hρ)
  have hinner : ‖G x‖ ^ 2 - d ≤ ⟪G (x - t • G x), G x⟫_ℝ := by
    have h1 := abs_real_inner_le_norm (G (x - t • G x) - G x) (G x)
    have h2 : ‖G (x - t • G x) - G x‖ * ‖G x‖ ≤ d / (|M| + 1) * (|M| + 1) :=
      mul_le_mul hclose.le hGx (norm_nonneg _) (div_nonneg hd.le hM'.le)
    rw [div_mul_cancel₀ _ hM'.ne'] at h2
    have h3 := (abs_le.1 (h1.trans h2)).1
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at h3
    linarith
  have h4 := mul_le_mul_of_nonneg_left hinner hε0.le
  rw [← hmv, neg_mul, neg_mul, mul_comm _ ε]
  linarith

omit [CompleteSpace E] in
/-- A function that tends to infinity at infinity has compact sublevel sets. -/
private theorem isCompact_sublevel (hFc : Continuous F) (hcoer : Tendsto F (cocompact E) atTop)
    (t : ℝ) : IsCompact {x | F x ≤ t} := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.1 (hcoer.eventually_gt_atTop t)
  refine hK.of_isClosed_subset (isClosed_le hFc continuous_const) fun x hx => ?_
  by_contra h
  exact absurd (show t < F x from hKc h) (not_lt.2 hx)

omit [FiniteDimensional ℝ E] in
/-- A local minimum that is an isolated critical point is a strict local minimum. -/
private theorem eventually_lt_of_isLocalMin (hG : ∀ x, HasGradientAt F (G x) x) {p : E}
    (hmin : IsLocalMin F p) (hiso : ∀ᶠ x in 𝓝[≠] p, G x ≠ 0) :
    ∀ᶠ x in 𝓝 p, x ≠ p → F p < F x := by
  have h2 : ∀ᶠ x in 𝓝 p, ∀ᶠ y in 𝓝 x, F p ≤ F y := eventually_eventually_nhds.2 hmin
  filter_upwards [eventually_nhdsWithin_iff.1 hiso, h2, hmin] with x hx1 hx2 hx3 hne
  refine lt_of_le_of_ne hx3 fun heq => hx1 hne ?_
  have hx : IsLocalMin F x := by
    filter_upwards [hx2] with y hy
    exact heq ▸ hy
  have h0 := hx.hasFDerivAt_eq_zero (hG x).hasFDerivAt
  exact (map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective).1 h0

omit [CompleteSpace E] in
/-- Below every level there are only finitely many isolated critical points. -/
private theorem finite_criticalPoints (hGc : Continuous G) (hFc : Continuous F)
    (hcoer : Tendsto F (cocompact E) atTop) (hiso : ∀ p, G p = 0 → ∀ᶠ x in 𝓝[≠] p, G x ≠ 0)
    (t : ℝ) : {p | G p = 0 ∧ F p ≤ t}.Finite := by
  have hcl : IsCompact {p | G p = 0 ∧ F p ≤ t} :=
    (isCompact_sublevel hFc hcoer t).of_isClosed_subset ((isClosed_eq hGc continuous_const).inter
      (isClosed_le hFc continuous_const)) fun p hp => hp.2
  refine hcl.finite (isDiscrete_iff_nhdsNE.2 fun p hp => ?_)
  exact disjoint_iff.1 (disjoint_principal_right.2 ((hiso p hp.1).mono fun x hx h => hx h.1))

/-- **A critical point that is not a minimum**: if `F` is continuously differentiable, tends to
infinity at infinity, has isolated critical points and two different ones `a`, `b`, then one of its
critical points is not a local minimum. -/
theorem exists_gradient_eq_zero_not_isLocalMin (hG : ∀ x, HasGradientAt F (G x) x)
    (hGc : Continuous G) (hcoer : Tendsto F (cocompact E) atTop)
    (hiso : ∀ p, G p = 0 → ∀ᶠ x in 𝓝[≠] p, G x ≠ 0) {a b : E} (ha : G a = 0) (hb : G b = 0)
    (hab : a ≠ b) : ∃ p, G p = 0 ∧ ¬IsLocalMin F p := by
  by_contra hcon
  have hmin : ∀ p, G p = 0 → IsLocalMin F p := fun p hp => by
    by_contra h
    exact hcon ⟨p, hp, h⟩
  have hFc : Continuous F :=
    continuous_iff_continuousAt.2 fun x => (hG x).hasFDerivAt.continuousAt
  have hsub := isCompact_sublevel hFc hcoer
  have hstrict := fun p hp => eventually_lt_of_isLocalMin hG (hmin p hp) (hiso p hp)
  -- the value of the pass
  set S : Set ℝ := {t | ∃ K : Set E, IsCompact K ∧ IsConnected K ∧ a ∈ K ∧ b ∈ K
    ∧ ∀ x ∈ K, F x ≤ t} with hS
  have hSne : S.Nonempty := by
    have hseg : IsCompact (segment ℝ a b) := by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    obtain ⟨M, hM⟩ := hseg.exists_bound_of_continuousOn hFc.continuousOn
    exact ⟨M, _, hseg, (convex_segment a b).isConnected ⟨a, left_mem_segment _ _ _⟩,
      left_mem_segment _ _ _, right_mem_segment _ _ _,
      fun x hx => (le_abs_self _).trans (hM x hx)⟩
  have hSbdd : BddBelow S := ⟨F a, fun t ⟨_, _, _, haK, _, h⟩ => h a haK⟩
  set c := sInf S with hc
  have hZfin := finite_criticalPoints hGc hFc hcoer hiso
  -- spheres around the minima at the level `c`
  have hball : ∀ p, G p = 0 → ∃ r > 0, r < dist a b / 2
      ∧ ∀ x ∈ closedBall p r, x ≠ p → F p < F x := fun p hp => by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (hstrict p hp)
    have hd : 0 < dist a b := dist_pos.2 hab
    refine ⟨min (r / 2) (dist a b / 4), lt_min (half_pos hr) (by linarith),
      (min_le_right _ _).trans_lt (by linarith), fun x hx => h ?_⟩
    exact ((mem_closedBall.1 hx).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  choose! r hr0 hrd hrF using hball
  set Z := {p | G p = 0 ∧ F p = c} with hZ
  have hZf : Z.Finite := (hZfin c).subset fun p hp => ⟨hp.1, hp.2.le⟩
  have hsphere : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ p ∈ Z, ∀ x ∈ sphere p (r p), c + μ < F x := by
    refine (eventually_all_finite hZf).2 fun p hp => ?_
    rcases (sphere p (r p)).eq_empty_or_nonempty with h | h
    · exact Eventually.of_forall fun μ x hx => absurd hx (h ▸ notMem_empty x)
    · obtain ⟨y, hy, hym⟩ := (isCompact_sphere p (r p)).exists_isMinOn h hFc.continuousOn
      have hyc : c < F y := hp.2 ▸ hrF p hp.1 y (sphere_subset_closedBall hy)
        (ne_of_mem_sphere hy (hr0 p hp.1).ne')
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hyc))]
        with μ (hμ : μ < F y - c) x hx
      have := isMinOn_iff.1 hym x hx
      linarith
  -- no other critical values near `c`
  have hgap : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ 1 ∧ ∀ p ∈ {p | G p = 0 ∧ F p ≤ c + 1},
      F p ≠ c → η < |F p - c| := by
    refine Eventually.and (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos))
      ((eventually_all_finite (hZfin (c + 1))).2 fun p _ => ?_)
    by_cases h : F p = c
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 h)))] with η hη _ using hη
  obtain ⟨η, ⟨hη1, hηgap⟩, (hη0 : 0 < η)⟩ := (hgap.and self_mem_nhdsWithin).exists
  -- away from the balls the gradient does not vanish near the level `c`
  set K₀ : Set E := {x | F x ≤ c + η} ∩ ⋂ p ∈ Z, (ball p (r p))ᶜ with hK₀
  have hK₀c : IsCompact K₀ :=
    (hsub _).inter_right (isClosed_biInter fun p _ => isOpen_ball.isClosed_compl)
  set N := K₀ ∩ {x | c - η ≤ F x} with hN
  have hNc : IsCompact N := hK₀c.inter_right (isClosed_le continuous_const hFc)
  have hγ : ∃ γ > 0, ∀ x ∈ N, γ ≤ ‖G x‖ := by
    rcases N.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => absurd hx (h ▸ notMem_empty x)⟩
    obtain ⟨y, hy, hym⟩ := hNc.exists_isMinOn h hGc.norm.continuousOn
    refine ⟨‖G y‖, norm_pos_iff.2 fun h0 => ?_, fun x hx => isMinOn_iff.1 hym x hx⟩
    have hy1 : F y ≤ c + η := hy.1.1
    have hy2 : c - η ≤ F y := hy.2
    have hyc : F y = c := by
      by_contra hne
      exact absurd (hηgap y ⟨h0, by linarith⟩ hne)
        (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))
    have := mem_iInter₂.1 hy.1.2 y ⟨h0, hyc⟩
    exact this (mem_ball_self (hr0 y h0))
  obtain ⟨γ, hγ0, hγN⟩ := hγ
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ0 2
  obtain ⟨ε, hε0, hεe, hstep⟩ := exists_step hG hGc hK₀c (half_pos hγ2) (div_pos hη0 hγ2)
  have hεγ : ε * γ ^ 2 ≤ η := (le_div_iff₀ hγ2).1 hεe
  have hεγ0 : 0 < ε * γ ^ 2 := mul_pos hε0 hγ2
  -- a set that nearly attains `c`
  have hμ : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ < η ∧ μ < ε * γ ^ 2 / 4 :=
    mem_nhdsWithin_of_mem_nhds (inter_mem (Iio_mem_nhds hη0) (Iio_mem_nhds (by positivity)))
  obtain ⟨μ, ⟨hμsphere, hμη, hμε⟩, (hμ0 : 0 < μ)⟩ :=
    ((hsphere.and hμ).and self_mem_nhdsWithin).exists
  obtain ⟨t, ⟨K, hKc, hKconn, haK, hbK, hKt⟩, htμ⟩ :=
    exists_lt_of_csInf_lt hSne (show sInf S < c + μ by rw [← hc]; linarith)
  -- it avoids the balls
  have hKK : K ⊆ K₀ := by
    intro x hx
    refine ⟨show F x ≤ c + η by linarith [hKt x hx], mem_iInter₂.2 fun p hp hxp => ?_⟩
    have hfar : ∃ y ∈ K, r p < dist y p := by
      by_contra h
      have h1 : dist a p ≤ r p := not_lt.1 fun h' => h ⟨a, haK, h'⟩
      have h2 : dist b p ≤ r p := not_lt.1 fun h' => h ⟨b, hbK, h'⟩
      have h3 := dist_triangle_right a b p
      have := hrd p hp.1
      linarith
    obtain ⟨y, hyK, hy⟩ := hfar
    obtain ⟨z, hzK, hz⟩ := hKconn.isPreconnected.intermediate_value hx hyK
      (f := fun z => dist z p) (by fun_prop) ⟨(mem_ball.1 hxp).le, hy.le⟩
    have h1 := hμsphere p hp z (mem_sphere.2 hz)
    linarith [hKt z hzK]
  -- push it down
  set h : E → E := fun x => x - ε • G x with hh
  have hhc : Continuous h := continuous_id.sub (hGc.const_smul ε)
  have hdown : ∀ x ∈ K, F (h x) < c := by
    intro x hx
    have h1 := hstep x (hKK hx)
    have h2 := hKt x hx
    have h3 : 0 ≤ ε * ‖G x‖ ^ 2 := mul_nonneg hε0.le (sq_nonneg _)
    change F (x - ε • G x) < c
    rcases le_or_gt (c - η) (F x) with hx' | hx'
    · have h4 := hγN x ⟨hKK hx, hx'⟩
      have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ0.le h4 2) hε0.le
      linarith
    · linarith
  obtain ⟨y, hy, hym⟩ := (hKc.image hhc).exists_isMaxOn ((show K.Nonempty from ⟨a, haK⟩).image h)
    hFc.continuousOn
  have hmem : F y ∈ S := by
    refine ⟨h '' K, hKc.image hhc, hKconn.image h hhc.continuousOn, ⟨a, haK, by simp [hh, ha]⟩,
      ⟨b, hbK, by simp [hh, hb]⟩, fun x hx => isMaxOn_iff.1 hym x hx⟩
  obtain ⟨x, hx, rfl⟩ := hy
  exact absurd (csInf_le hSbdd hmem) (not_le.2 (hdown x hx))

end PhysicsMath.Mathematics
