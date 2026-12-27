module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PhysicsMath.Mathematics.GlobalFlow

/-!
# The flow of a time-dependent vector field: inverse and derivative

For a vector field `b(t, z)` that is continuous and Lipschitz in `z`, the flow at a time `t` is a
bijection, and it is differentiable in the initial point if `b` is differentiable with a continuous
derivative. A function carried along the flow then solves the transport equation
`∂_t f + Df · b = 0`. Pure analysis; no physical assumption is used.

## Main definitions
- `IsFlow b Z`

## Main results
- `IsFlow.norm_sub_le`: Lipschitz dependence on the initial point
- `IsFlow.exists_inverse`
- `IsFlow.differentiable`
- `IsFlow.hasDerivAt_transport`
-/

@[expose] public section

open Set Filter Metric
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `Z t z` is the state at the time `t` of the solution of `z' = b(t, z)` that starts in `z` at
the time `0`. -/
structure IsFlow (b : ℝ → P → P) (Z : ℝ → P → P) : Prop where
  zero : ∀ z, Z 0 z = z
  hasDerivAt : ∀ z t, HasDerivAt (fun s => Z s z) (b t (Z t z)) t

namespace IsFlow

variable {b Z : ℝ → P → P} {Λ : ℝ≥0}

theorem continuous_time (h : IsFlow b Z) (z : P) : Continuous fun t => Z t z :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt z t).continuousAt

/-- **Lipschitz dependence on the initial point**: `‖Z_t z - Z_t z'‖ ≤ e^{Λ |t|} ‖z - z'‖`. -/
theorem norm_sub_le (h : IsFlow b Z) (hb : ∀ t, LipschitzWith Λ (b t)) (t : ℝ) (z z' : P) :
    ‖Z t z - Z t z'‖ ≤ ‖z - z'‖ * Real.exp (Λ * |t|) := by
  have h1 := norm_le_gronwallBound_abs (T := |t|) (a := Λ) (b := 0)
    (f := fun s => Z s z - Z s z') (f' := fun s => b s (Z s z) - b s (Z s z'))
    (fun s => (h.hasDerivAt z s).sub (h.hasDerivAt z' s))
    (fun s _ => by
      rw [add_zero]
      exact (hb s).norm_sub_le _ _) le_rfl
  rwa [gronwallBound_ε0, h.zero, h.zero] at h1

theorem lipschitzWith (h : IsFlow b Z) (hb : ∀ t, LipschitzWith Λ (b t)) (t : ℝ) :
    LipschitzWith (Real.toNNReal (Real.exp (Λ * |t|))) (Z t) :=
  LipschitzWith.of_dist_le_mul fun z z' => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    exact h.norm_sub_le hb t z z'

theorem continuous (h : IsFlow b Z) (hb : ∀ t, LipschitzWith Λ (b t)) :
    Continuous fun p : ℝ × P => Z p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun p : ℝ × P => dist p.2 z * Real.exp (Λ * |p.1|) + dist (Z p.1 z) (Z t z))
      (𝓝 (t, z)) (𝓝 0) := by
    have h1 : Continuous fun p : ℝ × P =>
        dist p.2 z * Real.exp (Λ * |p.1|) + dist (Z p.1 z) (Z t z) :=
      ((continuous_snd.dist continuous_const).mul (by fun_prop)).add
        (((h.continuous_time z).comp continuous_fst).dist continuous_const)
    simpa using h1.tendsto (t, z)
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hlim
  refine (dist_triangle _ (Z p.1 z) _).trans (add_le_add ?_ le_rfl)
  rw [dist_eq_norm, dist_eq_norm]
  exact h.norm_sub_le hb _ _ _

variable [ProperSpace P] [CompleteSpace P]

/-- The flow at a time `t` **has an inverse**, which is the flow of the shifted field backwards. -/
theorem exists_inverse (h : IsFlow b Z) (hbc : Continuous fun p : ℝ × P => b p.1 p.2)
    (hb : ∀ t, LipschitzWith Λ (b t)) (t : ℝ) :
    ∃ Y : ℝ → P → P, IsFlow (fun s => b (t + s)) Y ∧
      Function.LeftInverse (Y (-t)) (Z t) ∧ Function.RightInverse (Y (-t)) (Z t) := by
  have hbc' : Continuous fun p : ℝ × P => b (t + p.1) p.2 :=
    hbc.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
  obtain ⟨Y, _, h0, hd⟩ := exists_isTame_flow (b := fun s => b (t + s)) hbc' fun s => hb _
  have hY : IsFlow (fun s => b (t + s)) Y := ⟨h0, hd⟩
  refine ⟨Y, hY, fun z => ?_, fun w => ?_⟩
  · have h1 : (fun s => Y s (Z t z)) = fun s => Z (t + s) z := by
      refine ODE_solution_unique_univ (v := fun s => b (t + s)) (s := fun _ => univ) (t₀ := 0)
        (fun s => (hb (t + s)).lipschitzOnWith) (fun s => ⟨hd _ s, mem_univ _⟩)
        (fun s => ⟨?_, mem_univ _⟩) (by simp [h0])
      exact (h.hasDerivAt z (t + s)).comp_const_add t s
    have := congrFun h1 (-t)
    rwa [add_neg_cancel, h.zero] at this
  · have h1 : (fun s => Z s (Y (-t) w)) = fun s => Y (s - t) w := by
      refine ODE_solution_unique_univ (v := b) (s := fun _ => univ) (t₀ := 0)
        (fun s => (hb s).lipschitzOnWith) (fun s => ⟨h.hasDerivAt _ s, mem_univ _⟩)
        (fun s => ⟨?_, mem_univ _⟩) (by simp [h.zero])
      have h2 := (hd w (s - t)).comp_sub_const s t
      rwa [add_sub_cancel] at h2
    have := congrFun h1 t
    rwa [sub_self, h0] at this

end IsFlow

section Derivative

variable [FiniteDimensional ℝ P] {b Z : ℝ → P → P} {b' : ℝ → P → P →L[ℝ] P} {Λ : ℝ≥0}

/-- The linear equation `W' = A(t) W` for operators has a solution with `W 0 = 1`. -/
theorem exists_linearized_solution {A : ℝ → P →L[ℝ] P} {Λ : ℝ≥0} (hAc : Continuous A)
    (hAn : ∀ s, ‖A s‖ ≤ Λ) :
    ∃ W : ℝ → P →L[ℝ] P, W 0 = ContinuousLinearMap.id ℝ P ∧
      ∀ s, HasDerivAt W ((A s).comp (W s)) s := by
  have : FiniteDimensional ℝ (P →L[ℝ] P) := ContinuousLinearMap.finiteDimensional
  have : ProperSpace (P →L[ℝ] P) := FiniteDimensional.proper ℝ (P →L[ℝ] P)
  have : CompleteSpace (P →L[ℝ] P) := FiniteDimensional.completeSpace ℝ (P →L[ℝ] P)
  set b : ℝ → (P →L[ℝ] P) → (P →L[ℝ] P) := fun s W => (A s).comp W with hb
  have hbc : Continuous fun p : ℝ × (P →L[ℝ] P) => b p.1 p.2 :=
    (hAc.comp continuous_fst).clm_comp continuous_snd
  have hlin : ∀ s, LipschitzWith Λ (b s) := by
    intro s
    refine LipschitzWith.of_dist_le_mul fun W V => ?_
    rw [dist_eq_norm, dist_eq_norm, hb]
    simp only
    rw [← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hAn s) (norm_nonneg _))
  obtain ⟨W, _, hW0, hWd⟩ := exists_isTame_flow (P := P →L[ℝ] P) (b := b) (K := Λ) hbc hlin
  exact ⟨fun s => W s (ContinuousLinearMap.id ℝ P), hW0 _, fun s => hWd _ s⟩

omit [NormedSpace ℝ P] in
/-- A continuous function is uniformly continuous near a curve over a bounded time interval. -/
theorem exists_norm_sub_le_near_curve [ProperSpace P] {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → P → F} (hg : Continuous fun p : ℝ × P => g p.1 p.2) {y₀ : ℝ → P}
    (hy : Continuous y₀) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s, |s| ≤ T → ∀ y, ‖y - y₀ s‖ < η → ‖g s y - g s (y₀ s)‖ ≤ ε := by
  set C : Set (ℝ × P) := (fun p : ℝ × P => (p.1, y₀ p.1 + p.2)) '' (Icc (-T) T ×ˢ closedBall 0 1)
    with hC
  have hCc : IsCompact C := (isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (continuous_fst.prodMk ((hy.comp continuous_fst).add continuous_snd))
  have hu := hCc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff_le.1 hu ε hε
  refine ⟨min η 1, lt_min hη one_pos, fun s hs y hys => ?_⟩
  have h1 : (s, y) ∈ C := ⟨(s, y - y₀ s), ⟨abs_le.1 hs,
    mem_closedBall_zero_iff.2 (hys.le.trans (min_le_right _ _))⟩, by simp⟩
  have h2 : (s, y₀ s) ∈ C := ⟨(s, 0), ⟨abs_le.1 hs, by simp⟩, by simp⟩
  have h3 := hu _ h1 _ h2 (by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
    exact hys.le.trans (min_le_left _ _))
  rwa [dist_eq_norm] at h3

/-- **Differentiability in the initial point**: if `b` has a continuous derivative, so does the
flow at every time; the derivative solves the linearized equation. -/
theorem IsFlow.differentiable (h : IsFlow b Z) (hb : ∀ t, LipschitzWith Λ (b t))
    (hd : ∀ t z, HasFDerivAt (b t) (b' t z) z) (hb' : Continuous fun p : ℝ × P => b' p.1 p.2)
    (t : ℝ) : Differentiable ℝ (Z t) := by
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  intro z
  -- the solution of the linearized equation
  set A : ℝ → P →L[ℝ] P := fun s => b' s (Z s z) with hA
  have hAc : Continuous A := hb'.comp (continuous_id.prodMk (h.continuous_time z))
  have hAn : ∀ s, ‖A s‖ ≤ Λ := fun s => (hd s _).le_of_lipschitz (hb s)
  obtain ⟨W₁, hW0, hWd⟩ := exists_linearized_solution hAc hAn
  refine HasFDerivAt.differentiableAt (f' := W₁ t) ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set T := |t| with hT
  set M := Real.exp (Λ * T) with hM
  have hM0 : 0 < M := Real.exp_pos _
  -- the constant of Grönwall's bound
  set G := gronwallBound 0 Λ 1 T with hG
  have hG0 : 0 ≤ G := by
    have := gronwallBound_mono (δ := 0) (K := Λ) (ε := 1) le_rfl zero_le_one Λ.coe_nonneg
      (abs_nonneg t)
    rwa [gronwallBound_x0] at this
  set ε := c / (M * (G + 1)) with hε
  have hε0 : 0 < ε := by positivity
  -- uniform continuity of the derivative near the trajectory
  obtain ⟨η, hη, huc⟩ := exists_norm_sub_le_near_curve hb' (h.continuous_time z) T hε0
  have hsmall : ∀ᶠ k : P in 𝓝 0, ‖k‖ * M < η := by
    have : Tendsto (fun k : P => ‖k‖ * M) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_norm_zero (E := P)).mul_const M
    exact this.eventually_lt_const hη
  filter_upwards [hsmall] with k hk
  set r : ℝ → P := fun s => Z s (z + k) - Z s z - W₁ s k with hr
  have hrd : ∀ s, HasDerivAt r (b s (Z s (z + k)) - b s (Z s z) - (A s).comp (W₁ s) k) s := by
    intro s
    have h1 := (hWd s).clm_apply (hasDerivAt_const s k)
    rw [map_zero, add_zero] at h1
    exact ((h.hasDerivAt (z + k) s).sub (h.hasDerivAt z s)).sub h1
  have hδ : ∀ s, |s| ≤ T → ‖Z s (z + k) - Z s z‖ ≤ ‖k‖ * M := by
    intro s hs
    refine (h.norm_sub_le hb s _ _).trans ?_
    rw [add_sub_cancel_left, hM]
    gcongr
  have hbound : ∀ s, |s| ≤ T →
      ‖b s (Z s (z + k)) - b s (Z s z) - (A s).comp (W₁ s) k‖ ≤ Λ * ‖r s‖ + ε * (‖k‖ * M) := by
    intro s hs
    have hmv : ‖b s (Z s (z + k)) - b s (Z s z) - A s (Z s (z + k) - Z s z)‖
        ≤ ε * ‖Z s (z + k) - Z s z‖ := by
      refine (convex_ball (Z s z) η).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := b s) (f' := b' s) (fun y _ => (hd s y).hasFDerivWithinAt)
        (fun y hy => huc s hs y (mem_ball_iff_norm.1 hy)) (mem_ball_self hη) ?_
      exact mem_ball_iff_norm.2 ((hδ s hs).trans_lt hk)
    have heq : b s (Z s (z + k)) - b s (Z s z) - (A s).comp (W₁ s) k
        = A s (r s) + (b s (Z s (z + k)) - b s (Z s z) - A s (Z s (z + k) - Z s z)) := by
      simp only [hr, map_sub, ContinuousLinearMap.comp_apply]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hmv.trans ?_))
    · exact (A s).le_of_opNorm_le (hAn s) _
    · exact mul_le_mul_of_nonneg_left (hδ s hs) hε0.le
  have h1 := norm_le_gronwallBound_abs hrd hbound (t := t) le_rfl
  have h0 : r 0 = 0 := by
    simp [hr, h.zero, hW0]
  have h2 : gronwallBound ‖r 0‖ Λ (ε * (‖k‖ * M)) |t| = G * (ε * (‖k‖ * M)) := by
    rw [h0, norm_zero, hG, ← hT]
    unfold gronwallBound
    split_ifs <;> ring
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : G * (ε * (‖k‖ * M)) = c * (G / (G + 1)) * ‖k‖ := by
    rw [hε]
    field_simp
  rw [h3]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc.le ?_) (norm_nonneg _)
  exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one)

/-- **The transport equation**: a function carried along the flow, `f_t(Z_t z) = f_0(z)`, with
`f_0` differentiable, satisfies `∂_t f + Df · b = 0` at every point. -/
theorem IsFlow.hasDerivAt_transport (h : IsFlow b Z)
    (hbc : Continuous fun p : ℝ × P => b p.1 p.2) (hb : ∀ t, LipschitzWith Λ (b t))
    (hd : ∀ t z, HasFDerivAt (b t) (b' t z) z) (hb' : Continuous fun p : ℝ × P => b' p.1 p.2)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f₀ : P → G} (hf₀ : Differentiable ℝ f₀)
    {f : ℝ → P → G} (hf : ∀ t z, f t (Z t z) = f₀ z) (t : ℝ) (z : P) :
    DifferentiableAt ℝ (f t) z ∧
      HasDerivAt (fun s => f s z) (-(fderiv ℝ (f t) z (b t z))) t := by
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  -- the inverse of the flow
  choose Y hY hl hr using fun s => h.exists_inverse hbc hb s
  set I : ℝ → P → P := fun s => Y s (-s) with hI
  have hfI : ∀ s y, f s y = f₀ (I s y) := by
    intro s y
    conv_lhs => rw [← hr s y]
    exact hf s _
  have hft : f t = f₀ ∘ I t := funext (hfI t)
  have hIdiff : Differentiable ℝ (I t) :=
    (hY t).differentiable (b' := fun s => b' (t + s))
      (fun s => hb _) (fun s y => hd _ y)
      (hb'.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)) (-t)
  have hdiff : DifferentiableAt ℝ (f t) z := by
    rw [hft]
    exact ((hf₀ _).comp z (hIdiff z))
  refine ⟨hdiff, ?_⟩
  -- the starting point depends continuously on the time of arrival
  have hZc := h.continuous hb
  have hwc : ContinuousAt (fun s => I s z) t := by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun s => ‖Z t (I t z) - Z s (I t z)‖ * Real.exp (Λ * |s|)) (𝓝 t)
        (𝓝 0) := by
      have h1 : Continuous fun s => ‖Z t (I t z) - Z s (I t z)‖ * Real.exp (Λ * |s|) :=
        (continuous_const.sub (h.continuous_time _)).norm.mul (by fun_prop)
      simpa using h1.tendsto t
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hlim
    have hinv : (IsFlow (fun r => b (s + r)) (Y s)) := hY s
    have h2 := hinv.norm_sub_le (fun r => hb (s + r)) (-s) z (Z s (I t z))
    have h3 : Y s (-s) (Z s (I t z)) = I t z := hl s _
    rw [h3, abs_neg] at h2
    rwa [show Z t (I t z) = z from hr t z]
  -- the point that is carried from the time `t` to the point `z` at the time `s`
  set q : ℝ → P := fun s => Z t (I s z) with hq
  have hqt : q t = z := hr t z
  have hqd : HasDerivAt q (-(b t z)) t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hg : ContinuousAt (fun p : ℝ × ℝ => b p.1 (Z p.1 (I p.2 z))) (t, t) := by
      have h1 : ContinuousAt (fun p : ℝ × ℝ => (p.1, I p.2 z)) (t, t) :=
        continuousAt_fst.prodMk (ContinuousAt.comp (g := fun s => I s z) (f := Prod.snd)
          (x := (t, t)) hwc continuousAt_snd)
      have h2 : ContinuousAt (fun p : ℝ × ℝ => Z p.1 (I p.2 z)) (t, t) :=
        hZc.continuousAt.comp h1
      exact hbc.continuousAt.comp (continuousAt_fst.prodMk h2)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hg c hc
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    have hgt : b t (Z t (I t z)) = b t z := by rw [show Z t (I t z) = z from hr t z]
    have hmv : ‖(Z s (I s z) - s • b t z) - (Z t (I s z) - t • b t z)‖ ≤ c * ‖s - t‖ := by
      refine (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => Z r (I s z) - r • b t z) (f' := fun r => b r (Z r (I s z)) - b t z)
        (fun r _ => ?_) (fun r hr' => ?_) left_mem_uIcc right_mem_uIcc
      · have h2 := (hasDerivAt_id r).smul_const (b t z)
        rw [one_smul] at h2
        exact ((h.hasDerivAt _ r).sub h2).hasDerivWithinAt
      · have hrt : dist r t < δ := by
          rw [Real.dist_eq]
          exact (abs_sub_left_of_mem_uIcc hr').trans_lt (by rwa [mem_ball, Real.dist_eq] at hs)
        have := hball (x := (r, s)) (by
          rw [Prod.dist_eq]
          exact max_lt hrt hs)
        rw [dist_eq_norm, hgt] at this
        exact this.le
    have heq : q s - q t - (s - t) • -(b t z)
        = -((Z s (I s z) - s • b t z) - (Z t (I s z) - t • b t z)) := by
      have h1 : Z s (I s z) = z := hr s z
      rw [hqt, h1, hq]
      simp only [sub_smul, smul_neg]
      abel
    rw [heq, norm_neg]
    exact hmv
  have heq : (fun s => f s z) = f t ∘ q := by
    funext s
    rw [Function.comp_apply, hq]
    simp only
    rw [hf, hfI]
  rw [heq]
  have h1 := (hqt ▸ hdiff.hasFDerivAt : HasFDerivAt (f t) (fderiv ℝ (f t) z) (q t))
  have h2 := h1.comp_hasDerivAt t hqd
  rwa [map_neg] at h2

end Derivative

end PhysicsMath.Mathematics
