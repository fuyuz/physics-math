module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Basic.Real.Sign
public import PhysicsMath.Mathematics.CollapseIntegral
public import PhysicsMath.Mathematics.PiecewiseGluing

/-!
# The collapse of an empty cavity

A spherical cavity of radius `R₀`, at rest at `t = 0` in a liquid with the pressure `p_∞`, with
nothing inside. The equation of Rayleigh and Plesset with `p_b = 0` has a first integral,
`R'² = (2p_∞/3ρ)(R₀³/R³ - 1)`, and the radius `R` is reached at the time
`t = R₀ √(3ρ/2p_∞) ∫_{R/R₀}^1 x^{3/2} (1 - x³)^{-1/2} dx`. The cavity closes after a finite time,
between `0.91` and `0.92` times `R₀ √(ρ/p_∞)`, and the velocity of its surface grows without
bound.

## Physical assumptions
- The equation of Rayleigh and Plesset (`Rayleigh.lean`: an incompressible ideal liquid and a
  spherical bubble) with the pressure `0` at the surface (no gas and no vapour).
- Near the end the speed exceeds that of sound in any liquid, and the approximation of
  incompressibility fails; the result describes the collapse before that.

## Main definitions
- `IsCavity p∞ ρ R₀ T R R' R''`, `collapseTime p∞ ρ R₀`

## Main results
- `IsCavity.energy`, `IsCavity.deriv_neg`, `IsCavity.time_eq`, `IsCavity.le_collapseTime`
- `exists_isCavity`: the solution exists until `collapseTime`, `R → 0` and `R' → -∞`
- `collapseTime_bounds`

## References
- Lord Rayleigh, *On the pressure developed in a liquid during the collapse of a spherical
  cavity*, Philos. Mag. **34**, 94 (1917), doi 10.1080/14786440808635681
-/

@[expose] public section

open Set Filter Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.FluidDynamics.Sound

/-- An **empty cavity** that is at rest with the radius `R₀` at `t = 0`, followed for
`0 ≤ t < T`; `R'` and `R''` are the derivatives of the radius. -/
structure IsCavity (pinf ρ R₀ T : ℝ) (R R' R'' : ℝ → ℝ) : Prop where
  deriv_radius : ∀ t ∈ Ico 0 T, HasDerivAt R (R' t) t
  deriv_velocity : ∀ t ∈ Ico 0 T, HasDerivAt R' (R'' t) t
  radius_pos : ∀ t ∈ Ico 0 T, 0 < R t
  initial_radius : R 0 = R₀
  initial_velocity : R' 0 = 0
  /-- The equation of Rayleigh and Plesset with the pressure `0` at the surface. -/
  rayleigh : ∀ t ∈ Ico 0 T, ρ * (R t * R'' t + 3 / 2 * R' t ^ 2) = 0 - pinf

/-- The time of the collapse, `R₀ √(3ρ/2p_∞) ∫₀¹ x^{3/2} (1 - x³)^{-1/2} dx`. -/
noncomputable def collapseTime (pinf ρ R₀ : ℝ) : ℝ :=
  R₀ * √(3 * ρ / (2 * pinf)) * collapseIntegral 0

namespace IsCavity

variable {pinf ρ R₀ T t : ℝ} {R R' R'' : ℝ → ℝ}

private theorem Icc_subset (ht : t ∈ Ico 0 T) : Icc 0 t ⊆ Ico 0 T :=
  fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩

/-- **The first integral** (the energy of the flow): `R³R'² = (2p_∞/3ρ)(R₀³ - R³)`. -/
theorem energy (h : IsCavity pinf ρ R₀ T R R' R'') (hρ : ρ ≠ 0) (ht : t ∈ Ico 0 T) :
    R t ^ 3 * R' t ^ 2 = 2 * pinf / (3 * ρ) * (R₀ ^ 3 - R t ^ 3) := by
  set E : ℝ → ℝ := fun s => R s ^ 3 * R' s ^ 2 + 2 * pinf / (3 * ρ) * R s ^ 3 with hE
  have hd : ∀ s ∈ Icc 0 t, HasDerivAt E 0 s := fun s hs => by
    have hs' := Icc_subset ht hs
    refine ((((h.deriv_radius s hs').fun_pow 3).mul ((h.deriv_velocity s hs').fun_pow 2)).add
      (((h.deriv_radius s hs').fun_pow 3).const_mul (2 * pinf / (3 * ρ)))).congr_deriv ?_
    have e := h.rayleigh s hs'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    field_simp
    linear_combination (2 * R s ^ 2 * R' s) * e
  have hc := constant_of_has_deriv_right_zero (f := E) (a := 0) (b := t)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t (right_mem_Icc.2 ht.1)
  simp only [hE, h.initial_radius, h.initial_velocity] at hc
  linear_combination hc

/-- **The cavity shrinks** at every time after the start. -/
theorem deriv_neg (h : IsCavity pinf ρ R₀ T R R' R'') (hρ : 0 < ρ) (hp : 0 < pinf)
    (ht : t ∈ Ico 0 T) (h0 : 0 < t) : R' t < 0 := by
  have hacc : ∀ s ∈ Ico 0 T, R'' s < 0 := fun s hs => by
    have e := h.rayleigh s hs
    have h1 : R s * R'' s + 3 / 2 * R' s ^ 2 < 0 :=
      neg_of_mul_neg_right (by rw [e]; linarith) hρ.le
    have h2 : R s * R'' s < 0 := by linarith [sq_nonneg (R' s)]
    exact neg_of_mul_neg_right h2 (h.radius_pos s hs).le
  have hanti : StrictAntiOn R' (Icc 0 t) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := R'') (convex_Icc 0 t)
      (fun s hs => (h.deriv_velocity s (Icc_subset ht hs)).continuousAt.continuousWithinAt)
      (fun s hs => ?_) fun s hs => ?_
    · exact (h.deriv_velocity s (Icc_subset ht (interior_subset hs))).hasDerivWithinAt
    · exact hacc s (Icc_subset ht (interior_subset hs))
  have := hanti (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0
  rwa [h.initial_velocity] at this

/-- **The time at which a radius is reached**:
`t = R₀ √(3ρ/2p_∞) ∫_{R/R₀}^1 x^{3/2} (1 - x³)^{-1/2} dx`. -/
theorem time_eq (h : IsCavity pinf ρ R₀ T R R' R'') (hρ : 0 < ρ) (hp : 0 < pinf)
    (ht : t ∈ Ico 0 T) :
    t = R₀ * √(3 * ρ / (2 * pinf)) * collapseIntegral (R t / R₀) ∧ R t / R₀ ∈ Ioc 0 1 := by
  have h0T : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hR0 : 0 < R₀ := h.initial_radius ▸ h.radius_pos 0 h0T
  have hanti : StrictAntiOn R (Icc 0 t) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := R') (convex_Icc 0 t)
      (fun s hs => (h.deriv_radius s (Icc_subset ht hs)).continuousAt.continuousWithinAt)
      (fun s hs => ?_) fun s hs => ?_
    · exact (h.deriv_radius s (Icc_subset ht (interior_subset hs))).hasDerivWithinAt
    · rw [interior_Icc] at hs
      exact h.deriv_neg hρ hp (Icc_subset ht (Ioo_subset_Icc_self hs)) hs.1
  have hx : ∀ s ∈ Icc 0 t, R s / R₀ ∈ Ioc 0 1 := fun s hs => by
    refine ⟨div_pos (h.radius_pos s (Icc_subset ht hs)) hR0, (div_le_one hR0).2 ?_⟩
    rw [← h.initial_radius]
    exact hanti.antitoneOn (left_mem_Icc.2 ht.1) hs hs.1
  refine ⟨?_, hx t (right_mem_Icc.2 ht.1)⟩
  set κ := √(3 * ρ / (2 * pinf)) with hκ
  set F : ℝ → ℝ := fun s => R₀ * κ * collapseIntegral (R s / R₀) with hF
  have hcont : ContinuousOn F (Icc 0 t) := by
    refine continuousOn_const.mul (continuousOn_collapseIntegral.comp (fun s hs => ?_)
      fun s hs => Ioc_subset_Icc_self (hx s hs))
    exact ((h.deriv_radius s (Icc_subset ht hs)).continuousAt.div_const R₀).continuousWithinAt
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt F 1 s := fun s hs => by
    have hs' := Icc_subset ht (Ioo_subset_Icc_self hs)
    have hRs := h.radius_pos s hs'
    have hlt : R s / R₀ < 1 := by
      rw [div_lt_one hR0, ← h.initial_radius]
      exact hanti (left_mem_Icc.2 ht.1) (Ioo_subset_Icc_self hs) hs.1
    have hx0 : 0 < R s / R₀ := div_pos hRs hR0
    have hg := (hasDerivAt_collapseIntegral ⟨hx0, hlt⟩).comp s
      ((h.deriv_radius s hs').div_const R₀)
    refine (hg.const_mul (R₀ * κ)).congr_deriv ?_
    set x := R s / R₀ with hxdef
    have h3 : 0 < 1 - x ^ 3 := sub_pos.2 (pow_lt_one₀ hx0.le hlt three_ne_zero)
    have hneg := h.deriv_neg hρ hp hs' hs.1
    -- the velocity from the first integral
    have hv : R' s ^ 2 * κ ^ 2 * x ^ 3 = 1 - x ^ 3 := by
      have e := h.energy hρ.ne' hs'
      have hκ2 : κ ^ 2 = 3 * ρ / (2 * pinf) := sq_sqrt (by positivity)
      have hR : R s = x * R₀ := by rw [hxdef, div_mul_cancel₀ _ hR0.ne']
      rw [hR] at e
      have e' : x ^ 3 * R' s ^ 2 = 2 * pinf / (3 * ρ) * (1 - x ^ 3) := by
        refine mul_left_cancel₀ (pow_ne_zero 3 hR0.ne') ?_
        linear_combination e
      rw [hκ2, show R' s ^ 2 * (3 * ρ / (2 * pinf)) * x ^ 3
        = 3 * ρ / (2 * pinf) * (x ^ 3 * R' s ^ 2) by ring, e']
      field_simp
    have hroot : √(1 - x ^ 3) = -(R' s) * κ * (x * √x) := by
      have h1 : 0 ≤ -(R' s) * κ * (x * √x) :=
        mul_nonneg (mul_nonneg (neg_nonneg.2 hneg.le) (sqrt_nonneg _))
          (mul_nonneg hx0.le (sqrt_nonneg _))
      rw [← sqrt_sq h1]
      congr 1
      have hsx : √x ^ 2 = x := sq_sqrt hx0.le
      rw [← hv]
      linear_combination (-(R' s ^ 2 * κ ^ 2 * x ^ 2)) * hsx
    have hsx : 0 < √x := sqrt_pos.2 hx0
    have hκ0 : 0 < κ := sqrt_pos.2 (by positivity)
    have hneg' : R' s ≠ 0 := hneg.ne
    rw [hroot]
    field_simp
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hd
    intervalIntegrable_const
  have h0 : F 0 = 0 := by
    simp only [hF, h.initial_radius, div_self hR0.ne', collapseIntegral_one, mul_zero]
  rw [intervalIntegral.integral_const, h0, smul_eq_mul, mul_one, sub_zero, sub_zero] at hint
  exact hint

/-- **The cavity does not last longer than the time of collapse.** -/
theorem le_collapseTime (h : IsCavity pinf ρ R₀ T R R' R'') (hρ : 0 < ρ) (hp : 0 < pinf)
    (hT : 0 < T) : T ≤ collapseTime pinf ρ R₀ := by
  have hR0 : 0 < R₀ := h.initial_radius ▸ h.radius_pos 0 ⟨le_rfl, hT⟩
  have hc : 0 < R₀ * √(3 * ρ / (2 * pinf)) := mul_pos hR0 (sqrt_pos.2 (by positivity))
  have hlt : ∀ x ∈ Ioc (0 : ℝ) 1, collapseIntegral x < collapseIntegral 0 := fun x hx =>
    strictAntiOn_collapseIntegral (left_mem_Icc.2 zero_le_one) (Ioc_subset_Icc_self hx) hx.1
  by_contra hcon
  rw [not_le] at hcon
  have hpos : 0 ≤ collapseTime pinf ρ R₀ := by
    refine mul_nonneg hc.le ?_
    have := hlt 1 (right_mem_Ioc.2 one_pos)
    rw [collapseIntegral_one] at this
    exact this.le
  obtain ⟨h1, h2⟩ := h.time_eq hρ hp ⟨hpos, hcon⟩
  exact (mul_lt_mul_of_pos_left (hlt _ h2) hc).ne h1.symm

end IsCavity

/-! ### The solution -/

/-- The radius `R/R₀` of the collapsing cavity as a function of the time: the inverse of
`X ↦ c ∫_X^1 …`. It starts at `1`, decreases to `0` at the time of collapse `c ∫₀¹ …`, and
`X' = -√(1 - X³)/(c X^{3/2})`. -/
private theorem exists_radius_ratio {c : ℝ} (hc0 : 0 < c) :
    ∃ w : ℝ → ℝ, w 0 = 1 ∧ (∀ s ∈ Ioo 0 (c * collapseIntegral 0), w s ∈ Ioo (0 : ℝ) 1) ∧
      Tendsto w (𝓝[≥] 0) (𝓝 1) ∧ Tendsto w (𝓝[<] (c * collapseIntegral 0)) (𝓝[>] 0) ∧
      ∀ s ∈ Ioo 0 (c * collapseIntegral 0),
        HasDerivAt w (-(c * (w s * √(w s) / √(1 - w s ^ 3))))⁻¹ s := by
  set τ := c * collapseIntegral 0 with hτ
  set Φ : ℝ → ℝ := fun X => c * collapseIntegral X with hΦ
  have hτΦ : Φ 0 = τ := rfl
  have hΦ1 : Φ 1 = 0 := by simp [hΦ, collapseIntegral_one]
  have hΦanti : StrictAntiOn Φ (Icc 0 1) := fun a ha b hb hab =>
    mul_lt_mul_of_pos_left (strictAntiOn_collapseIntegral ha hb hab) hc0
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hτ0 : 0 < τ := by
    have := hΦanti h01 h11 one_pos
    rwa [hΦ1] at this
  set w : ℝ → ℝ := Function.invFunOn Φ (Icc 0 1) with hw
  have hw_spec : ∀ s ∈ Icc 0 τ, w s ∈ Icc (0 : ℝ) 1 ∧ Φ (w s) = s := fun s hs => by
    have hmem : s ∈ Φ '' Icc 0 1 := by
      have hcont : ContinuousOn Φ (Icc 0 1) :=
        continuousOn_const.mul continuousOn_collapseIntegral
      exact intermediate_value_Icc' zero_le_one hcont (by rwa [hΦ1, hτΦ])
    exact ⟨Function.invFunOn_mem hmem, Function.invFunOn_eq hmem⟩
  have hw_left : ∀ X ∈ Icc (0 : ℝ) 1, Φ X ∈ Icc 0 τ ∧ w (Φ X) = X := fun X hX => by
    have h1 : Φ X ∈ Icc 0 τ := by
      rw [← hΦ1, ← hτΦ]
      exact ⟨hΦanti.antitoneOn hX h11 hX.2, hΦanti.antitoneOn h01 hX hX.1⟩
    exact ⟨h1, hΦanti.injOn (hw_spec _ h1).1 hX (hw_spec _ h1).2⟩
  have hw_Ioo : ∀ s ∈ Ioo 0 τ, w s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    obtain ⟨h1, h2⟩ := hw_spec s (Ioo_subset_Icc_self hs)
    refine ⟨h1.1.lt_of_ne fun h => ?_, h1.2.lt_of_ne fun h => ?_⟩
    · rw [← h, hτΦ] at h2
      exact hs.2.ne' h2
    · rw [h, hΦ1] at h2
      exact hs.1.ne h2
  have hw0 : w 0 = 1 := by
    have := (hw_left 1 h11).2
    rwa [hΦ1] at this
  -- `w` near the two ends
  have hw_lt : ∀ {a s : ℝ}, a ∈ Icc (0 : ℝ) 1 → s ∈ Icc 0 τ → s < Φ a → a < w s := by
    intro a s ha hs hsa
    refine (hΦanti.lt_iff_gt (hw_spec s hs).1 ha).1 ?_
    rwa [(hw_spec s hs).2]
  have hw_gt : ∀ {a s : ℝ}, a ∈ Icc (0 : ℝ) 1 → s ∈ Icc 0 τ → Φ a < s → w s < a := by
    intro a s ha hs hsa
    refine (hΦanti.lt_iff_gt ha (hw_spec s hs).1).1 ?_
    rwa [(hw_spec s hs).2]
  have htop : Tendsto w (𝓝[≥] 0) (𝓝 1) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have hm : max a 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, max_le ha.le zero_le_one⟩
      have hpos : 0 < Φ (max a 0) := by
        have := hΦanti hm h11 (max_lt ha one_pos)
        rwa [hΦ1] at this
      filter_upwards [Ico_mem_nhdsGE (lt_min hpos hτ0)] with s hs
      exact (le_max_left _ _).trans_lt
        (hw_lt hm ⟨hs.1, (hs.2.trans_le (min_le_right _ _)).le⟩ (hs.2.trans_le (min_le_left _ _)))
    · filter_upwards [Ico_mem_nhdsGE hτ0] with s hs
      exact (hw_spec s ⟨hs.1, hs.2.le⟩).1.2.trans_lt ha
  have hbot : Tendsto w (𝓝[<] τ) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT hτ0] with s hs
      exact ha.trans (hw_Ioo s hs).1
    · have hm : min a 1 ∈ Icc (0 : ℝ) 1 := ⟨(lt_min ha one_pos).le, min_le_right _ _⟩
      have hlt : Φ (min a 1) < τ := by
        rw [← hτΦ]
        exact hΦanti h01 hm (lt_min ha one_pos)
      filter_upwards [Ioo_mem_nhdsLT (max_lt hlt hτ0)] with s hs
      exact (hw_gt hm ⟨((le_max_right _ _).trans_lt hs.1).le, hs.2.le⟩
        ((le_max_left _ _).trans_lt hs.1)).trans_le (min_le_left _ _)
    · filter_upwards [Ioo_mem_nhdsLT hτ0] with s hs
      exact (hw_Ioo s hs).1
  -- the derivative of `w` inside
  have hwd : ∀ s ∈ Ioo 0 τ, HasDerivAt w (-(c * (w s * √(w s) / √(1 - w s ^ 3))))⁻¹ s := by
    intro s hs
    have hX := hw_Ioo s hs
    have hcont : ContinuousAt w s := by
      have hmono : MonotoneOn (fun u => -w u) (Ioo 0 τ) := fun a ha b hb hab => by
        refine neg_le_neg ((hΦanti.le_iff_ge (hw_spec a (Ioo_subset_Icc_self ha)).1
          (hw_spec b (Ioo_subset_Icc_self hb)).1).1 ?_)
        rwa [(hw_spec a (Ioo_subset_Icc_self ha)).2, (hw_spec b (Ioo_subset_Icc_self hb)).2]
      have himg : (fun u => -w u) '' Ioo 0 τ ∈ 𝓝 (-w s) := by
        refine mem_of_superset (Ioo_mem_nhds (a := -1) (b := 0) (neg_lt_neg hX.2)
          (neg_neg_of_pos hX.1)) fun y hy => ?_
        have hy' : -y ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.2 hy.2, neg_lt.1 hy.1⟩
        have hyI := Ioo_subset_Icc_self hy'
        refine ⟨Φ (-y), ⟨?_, ?_⟩, ?_⟩
        · rw [← hΦ1]
          exact hΦanti hyI h11 hy'.2
        · rw [← hτΦ]
          exact hΦanti h01 hyI hy'.1
        · simp only [(hw_left _ hyI).2, neg_neg]
      have h1 := continuousAt_of_monotoneOn_of_image_mem_nhds hmono (Ioo_mem_nhds hs.1 hs.2) himg
      simpa using h1.neg
    have hd : HasDerivAt Φ (-(c * (w s * √(w s) / √(1 - w s ^ 3)))) (w s) := by
      refine ((hasDerivAt_collapseIntegral hX).const_mul c).congr_deriv ?_
      ring
    refine hd.of_local_left_inverse hcont (neg_ne_zero.2 (mul_ne_zero hc0.ne' (div_ne_zero
      (mul_ne_zero hX.1.ne' (sqrt_pos.2 hX.1).ne') (sqrt_pos.2 (sub_pos.2
        (pow_lt_one₀ hX.1.le hX.2 three_ne_zero))).ne'))) ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact (hw_spec u (Ioo_subset_Icc_self hu)).2
  exact ⟨w, hw0, hw_Ioo, htop, hbot, hwd⟩

/-- The speed `-R'/R₀` of the surface as a function of `X = R/R₀`. -/
private noncomputable def speed (κ X : ℝ) : ℝ := √(1 - X ^ 3) / (κ * (X * √X))

private theorem speed_one (κ : ℝ) : speed κ 1 = 0 := by simp [speed]

private theorem continuousAt_speed {κ X : ℝ} (hκ : 0 < κ) (hX : 0 < X) :
    ContinuousAt (speed κ) X := by
  have h0 : κ * (X * √X) ≠ 0 := mul_ne_zero hκ.ne' (mul_ne_zero hX.ne' (sqrt_pos.2 hX).ne')
  exact (by fun_prop : ContinuousAt (fun X : ℝ => √(1 - X ^ 3)) X).div (by fun_prop) h0

private theorem tendsto_speed_zero {κ : ℝ} (hκ0 : 0 < κ) :
    Tendsto (speed κ) (𝓝[>] 0) atTop := by
  have hnum : Tendsto (fun X : ℝ => √(1 - X ^ 3)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun X : ℝ => √(1 - X ^ 3) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun X : ℝ => κ * (X * √X)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun X : ℝ => κ * (X * √X) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with X (hX : 0 < X)
      exact mul_pos hκ0 (mul_pos hX (sqrt_pos.2 hX))
  refine (hnum.pos_mul_atTop one_pos hden.inv_tendsto_nhdsGT_zero).congr fun X => ?_
  simp only [speed, Pi.inv_apply, div_eq_mul_inv]

/-- The acceleration of the surface, from the derivative of the speed along the motion. -/
private theorem hasDerivAt_neg_speed {R₀ κ s : ℝ} {w : ℝ → ℝ} (hR : 0 < R₀) (hκ0 : 0 < κ)
    (hX : w s ∈ Ioo (0 : ℝ) 1)
    (hwd : HasDerivAt w (-(R₀ * κ * (w s * √(w s) / √(1 - w s ^ 3))))⁻¹ s) :
    HasDerivAt (fun u => -speed κ (w u)) (-(3 / (2 * R₀ * κ ^ 2 * w s ^ 4))) s := by
  set X := w s with hXs
  have h1 : 0 < 1 - X ^ 3 := sub_pos.2 (pow_lt_one₀ hX.1.le hX.2 three_ne_zero)
  have hq : 0 < √(1 - X ^ 3) := sqrt_pos.2 h1
  have hr : 0 < √X := sqrt_pos.2 hX.1
  have hX0 := hX.1.ne'
  have hVX : HasDerivAt (speed κ) ((-(3 * X ^ 2) / (2 * √(1 - X ^ 3)) * (κ * (X * √X))
      - √(1 - X ^ 3) * (κ * (√X + X * (1 / (2 * √X))))) / (κ * (X * √X)) ^ 2) X := by
    have hn := ((hasDerivAt_pow 3 X).const_sub 1).sqrt h1.ne'
    have hd := (((hasDerivAt_id' X).mul (hasDerivAt_sqrt hX0)).const_mul κ)
    refine (hn.div hd (mul_ne_zero hκ0.ne' (mul_ne_zero hX0 hr.ne'))).congr_deriv ?_
    simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.add_one_sub_one, one_mul]
  refine (hVX.comp s hwd).neg.congr_deriv ?_
  have hrr : √X ^ 2 = X := sq_sqrt hX.1.le
  have hqq : √(1 - X ^ 3) ^ 2 = 1 - X ^ 3 := sq_sqrt h1.le
  set q := √(1 - X ^ 3)
  set r := √X
  rw [← hrr] at hqq ⊢
  have hr0 := hr.ne'
  have hq0 := hq.ne'
  have hR0 := hR.ne'
  have hk0 := hκ0.ne'
  field_simp
  linear_combination (-3) * hqq

/-- **The collapse happens**: there is a cavity that is followed until `collapseTime`, its radius
tends to `0` there and the velocity of its surface to `-∞`. -/
theorem exists_isCavity {pinf ρ R₀ : ℝ} (hρ : 0 < ρ) (hp : 0 < pinf) (hR : 0 < R₀) :
    ∃ R R' R'' : ℝ → ℝ, IsCavity pinf ρ R₀ (collapseTime pinf ρ R₀) R R' R'' ∧
      Tendsto R (𝓝[<] (collapseTime pinf ρ R₀)) (𝓝 0) ∧
      Tendsto R' (𝓝[<] (collapseTime pinf ρ R₀)) atBot := by
  set κ := √(3 * ρ / (2 * pinf)) with hκ
  have hκ0 : 0 < κ := sqrt_pos.2 (by positivity)
  set c := R₀ * κ with hc
  have hc0 : 0 < c := mul_pos hR hκ0
  set τ := collapseTime pinf ρ R₀ with hτ
  have hτc : c * collapseIntegral 0 = τ := rfl
  have hτ0 : 0 < τ := by
    have := strictAntiOn_collapseIntegral (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) one_pos
    rw [collapseIntegral_one] at this
    exact mul_pos hc0 this
  obtain ⟨w, hw0, hw_Ioo, htop, hbot, hwd⟩ := exists_radius_ratio hc0
  rw [hτc] at hw_Ioo hbot hwd
  -- the speed as a function of `X = R/R₀`
  set V : ℝ → ℝ := speed κ with hV
  have hV1 : V 1 = 0 := speed_one κ
  have hVc : ∀ X, 0 < X → ContinuousAt V X := fun X hX => continuousAt_speed hκ0 hX
  set A : ℝ → ℝ := fun X => -(3 / (2 * R₀ * κ ^ 2 * X ^ 4)) with hA
  have hRd : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun u => R₀ * w u) (-V (w s)) s := fun s hs => by
    have hX := hw_Ioo s hs
    refine ((hwd s hs).const_mul R₀).congr_deriv ?_
    have h1 : 0 < √(1 - w s ^ 3) := sqrt_pos.2 (sub_pos.2
      (pow_lt_one₀ hX.1.le hX.2 three_ne_zero))
    have h2 : 0 < √(w s) := sqrt_pos.2 hX.1
    have h3 := hX.1.ne'
    simp only [hV, speed, hc]
    field_simp
  have hVd : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun u => -V (w u)) (A (w s)) s := fun s hs =>
    hasDerivAt_neg_speed hR hκ0 (hw_Ioo s hs) (hwd s hs)
  -- the even extension
  set R : ℝ → ℝ := fun t => R₀ * w |t| with hRdef
  set R' : ℝ → ℝ := fun t => -(Real.sign t * V (w |t|)) with hR'def
  set R'' : ℝ → ℝ := fun t => A (w |t|) with hR''def
  have hR_pos : ∀ t ∈ Ioo 0 τ, R t = R₀ * w t ∧ R' t = -V (w t) ∧ R'' t = A (w t) := by
    intro t ht
    simp [hRdef, hR'def, hR''def, abs_of_pos ht.1, Real.sign_of_pos ht.1]
  have hR_neg : ∀ t ∈ Ioo (-τ) 0, R t = R₀ * w (-t) ∧ R' t = V (w (-t))
      ∧ R'' t = A (w (-t)) := by
    intro t ht
    simp [hRdef, hR'def, hR''def, abs_of_neg ht.2, Real.sign_of_neg ht.2]
  have hneg : ∀ t ∈ Ioo (-τ) 0, -t ∈ Ioo 0 τ := fun t ht => ⟨neg_pos.2 ht.2, neg_lt.1 ht.1⟩
  -- continuity at `0`
  have habs : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (continuous_abs.tendsto (0 : ℝ)),
      Eventually.of_forall fun t => abs_nonneg t⟩
  have hwabs : Tendsto (fun t => w |t|) (𝓝 0) (𝓝 1) := htop.comp habs
  have hRc : ContinuousAt R 0 := by
    have h := hwabs.const_mul R₀
    rwa [ContinuousAt, hRdef, show (fun t => R₀ * w |t|) 0 = R₀ * 1 by simp [hw0]]
  have hR'0 : R' 0 = 0 := by simp [hR'def]
  have hR'c : ContinuousAt R' 0 := by
    have h : Tendsto (fun t => V (w |t|)) (𝓝 0) (𝓝 0) := by
      have := (hVc 1 one_pos).tendsto.comp hwabs
      rwa [hV1] at this
    rw [ContinuousAt, hR'0]
    refine squeeze_zero_norm (a := fun t => |V (w |t|)|) (fun t => ?_) (by simpa using h.abs)
    rw [hR'def, Real.norm_eq_abs, abs_neg, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rcases Real.sign_apply_eq t with h | h | h <;> simp [h]
  have hR''c : ContinuousAt R'' 0 := by
    have h : ContinuousAt A 1 := by
      refine (ContinuousAt.div continuousAt_const (by fun_prop) ?_).neg
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hR.ne')
        (pow_ne_zero 2 hκ0.ne')) (pow_ne_zero 4 one_ne_zero)
    have h2 := h.tendsto.comp hwabs
    rwa [ContinuousAt, hR''def, show (fun t => A (w |t|)) 0 = A 1 by simp [hw0]]
  -- derivatives away from `0`
  have key : ∀ t ∈ Ioo (-τ) τ, t ≠ 0 → HasDerivAt R (R' t) t ∧ HasDerivAt R' (R'' t) t := by
    intro t ht h0
    rcases lt_or_gt_of_ne h0 with h | h
    · have htm : t ∈ Ioo (-τ) 0 := ⟨ht.1, h⟩
      have hev : ∀ᶠ u in 𝓝 t, u ∈ Ioo (-τ) 0 := Ioo_mem_nhds htm.1 htm.2
      obtain ⟨-, e2, e3⟩ := hR_neg t htm
      constructor
      · have hd := (hRd (-t) (hneg t htm)).comp t (hasDerivAt_neg t)
        rw [e2]
        rw [mul_neg_one, neg_neg] at hd
        exact hd.congr_of_eventuallyEq (hev.mono fun u hu => (hR_neg u hu).1)
      · have hd := ((hVd (-t) (hneg t htm)).comp t (hasDerivAt_neg t)).neg
        rw [e3]
        rw [mul_neg_one, neg_neg] at hd
        refine hd.congr_of_eventuallyEq (hev.mono fun u hu => ?_)
        rw [(hR_neg u hu).2.1]
        simp
    · have htp : t ∈ Ioo 0 τ := ⟨h, ht.2⟩
      have hev : ∀ᶠ u in 𝓝 t, u ∈ Ioo 0 τ := Ioo_mem_nhds htp.1 htp.2
      obtain ⟨-, e2, e3⟩ := hR_pos t htp
      constructor
      · rw [e2]
        exact (hRd t htp).congr_of_eventuallyEq (hev.mono fun u hu => (hR_pos u hu).1)
      · rw [e3]
        exact (hVd t htp).congr_of_eventuallyEq (hev.mono fun u hu => (hR_pos u hu).2.1)
  -- derivatives at `0`
  have glue : ∀ f g : ℝ → ℝ, (∀ t ∈ Ioo (-τ) τ, t ≠ 0 → HasDerivAt f (g t) t) →
      ContinuousAt f 0 → ContinuousAt g 0 → HasDerivAt f (g 0) 0 := by
    intro f g hfg hf hg
    refine hasDerivAt_of_eventually_hasDerivAt_of_ne ?_ hf hg
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos hτ0) hτ0)] with t h0 ht
    exact hfg t ht h0
  have all : ∀ t ∈ Ico 0 τ, HasDerivAt R (R' t) t ∧ HasDerivAt R' (R'' t) t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · exact ⟨glue R R' (fun t ht h0 => (key t ht h0).1) hRc hR'c,
        glue R' R'' (fun t ht h0 => (key t ht h0).2) hR'c hR''c⟩
    · exact key t ⟨(neg_neg_of_pos hτ0).trans h, ht.2⟩ h.ne'
  refine ⟨R, R', R'', ⟨fun t ht => (all t ht).1, fun t ht => (all t ht).2, fun t ht => ?_,
    by simp [hRdef, hw0], hR'0, fun t ht => ?_⟩, ?_, ?_⟩
  · simp only [hRdef, abs_of_nonneg ht.1]
    refine mul_pos hR ?_
    rcases ht.1.eq_or_lt with rfl | h
    · rw [hw0]
      exact one_pos
    · exact (hw_Ioo t ⟨h, ht.2⟩).1
  · have hκ2 : κ ^ 2 = 3 * ρ / (2 * pinf) := sq_sqrt (by positivity)
    have hp0 := hp.ne'
    have hρ0 := hρ.ne'
    have hR0 := hR.ne'
    rcases ht.1.eq_or_lt with rfl | h
    · rw [hR'0]
      simp only [hRdef, hR''def, hA, abs_zero, hw0, hκ2]
      field_simp
      ring
    · have htp : t ∈ Ioo 0 τ := ⟨h, ht.2⟩
      obtain ⟨e1, e2, e3⟩ := hR_pos t htp
      have hX := hw_Ioo t htp
      have h1 : 0 < 1 - w t ^ 3 := sub_pos.2 (pow_lt_one₀ hX.1.le hX.2 three_ne_zero)
      have hr : √(w t) ^ 2 = w t := sq_sqrt hX.1.le
      have hV2 : V (w t) ^ 2 = (1 - w t ^ 3) / (κ ^ 2 * w t ^ 3) := by
        simp only [hV, speed]
        rw [div_pow, sq_sqrt h1.le, mul_pow, mul_pow, hr]
        ring
      have hX0 := hX.1.ne'
      rw [e1, e2, e3, neg_sq, hV2, hκ2]
      simp only [hA, hκ2]
      field_simp
      ring
  · have h := (hbot.mono_right nhdsWithin_le_nhds).const_mul R₀
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hτ0] with t ht
    exact (hR_pos t ht).1.symm
  · have hVtop : Tendsto V (𝓝[>] 0) atTop := tendsto_speed_zero hκ0
    refine (tendsto_neg_atTop_atBot.comp (hVtop.comp hbot)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hτ0] with t ht
    exact (hR_pos t ht).2.1.symm

/-- **The time of collapse** is between `0.91` and `0.92` times `R₀ √(ρ/p_∞)`. -/
theorem collapseTime_bounds {pinf ρ R₀ : ℝ} (hρ : 0 < ρ) (hp : 0 < pinf) (hR : 0 < R₀) :
    0.91 * (R₀ * √(ρ / pinf)) < collapseTime pinf ρ R₀ ∧
      collapseTime pinf ρ R₀ < 0.92 * (R₀ * √(ρ / pinf)) := by
  have e : collapseTime pinf ρ R₀ = (R₀ * √(ρ / pinf)) * (√(3 / 2) * collapseIntegral 0) := by
    have h : √(3 * ρ / (2 * pinf)) = √(ρ / pinf) * √(3 / 2) := by
      rw [← sqrt_mul (div_nonneg hρ.le hp.le)]
      congr 1
      ring
    rw [collapseTime, h]
    ring
  have hpos : 0 < R₀ * √(ρ / pinf) := mul_pos hR (sqrt_pos.2 (div_pos hρ hp))
  rw [e, mul_comm 0.91, mul_comm 0.92]
  exact ⟨mul_lt_mul_of_pos_left collapseIntegral_zero_bounds.1 hpos,
    mul_lt_mul_of_pos_left collapseIntegral_zero_bounds.2 hpos⟩

end PhysicsMath.FluidDynamics.Sound
