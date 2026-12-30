module

public import PhysicsMath.FluidDynamics.Shocks.Burgers
public import PhysicsMath.FluidDynamics.Shocks.Characteristics
public import PhysicsMath.FluidDynamics.Sound.Nonlinear.Riemann
public import PhysicsMath.Mathematics.ImplicitDerivative
public import PhysicsMath.Mathematics.UniqueZero

/-!
# Simple waves: every wave of sound with a falling part becomes a shock

A wave that runs into a gas at rest has one invariant of Riemann constant, `u - 2c/(γ - 1) = J`.
Then `w = u + c` obeys Burgers' equation `w_t + w w_x = 0`, and every solution of this equation
with `w > J` gives a flow of the gas. With `u = F(x)` at `t = 0`, the smooth wave ends at the time
`2/((γ + 1) max(-F'))`, where its slope becomes infinite. A weaker wave `εF` needs a time `1/ε`
times as long, but it breaks as well.

## Physical assumptions
As in `Riemann.lean`: smooth one-dimensional flow of a gas with `p = Kρ^γ`, no viscosity and no
conduction of heat (approximations that fail when the slope gets large).

## Main results
- `IsGasFlow.burgersAt_of_simple`, `isGasFlow_of_burgers`
- `IsGasFlow.time_le_of_simple`: no smooth wave after `2/((γ+1)(-F'(x₀)))`
- `exists_simpleWave`: for `|F'| ≤ M` it exists until `2/((γ+1)M)`, and its slope tends to `-∞`
  where `F' = -M`

## Not covered
Waves with both invariants varying, the shock after the time of breaking.

## References
- S. Earnshaw, *On the mathematical theory of sound*, Phil. Trans. R. Soc. Lond. **150**, 133
  (1860), doi 10.1098/rstl.1860.0009
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §101
-/

@[expose] public section

open Set Real Filter Asymptotics PhysicsMath.Mathematics
open PhysicsMath.FluidDynamics.Shocks
open scoped Topology

namespace PhysicsMath.FluidDynamics.Sound

variable {K γ J t x : ℝ} {s : Set (ℝ × ℝ)} {ρ u w : ℝ → ℝ → ℝ}

/-- In a simple wave the speed of sound is `(γ - 1)(u - J)/2`. -/
private theorem speed_of_simple (hγ : 1 < γ) (hJ : riemannInvariant K γ (-1) ρ u t x = J) :
    localSoundSpeed K γ (ρ t x) = (γ - 1) / 2 * (u t x - J) := by
  have h1 : γ - 1 ≠ 0 := (sub_pos.2 hγ).ne'
  have e : u t x - J = 2 * localSoundSpeed K γ (ρ t x) / (γ - 1) := by
    rw [← hJ, riemannInvariant]
    ring
  rw [e]
  field_simp

/-- **A simple wave obeys Burgers' equation**: if `u - 2c/(γ - 1) = J` everywhere, then
`w = u + c` solves `w_t + w w_x = 0`. -/
theorem IsGasFlow.burgersAt_of_simple (h : IsGasFlow K γ s ρ u) (hK : 0 < K) (hγ : 1 < γ)
    (hJ : ∀ t x, (t, x) ∈ s → riemannInvariant K γ (-1) ρ u t x = J) (hm : (t, x) ∈ s) :
    BurgersAt 0 0 (fun t x => u t x + localSoundSpeed K γ (ρ t x)) t x := by
  have hdρ := h.differentiableAt_density hm
  have hdu := h.differentiableAt_velocity hm
  have hr := h.density_pos t x hm
  have hρx : HasDerivAt (ρ t) (deriv (ρ t) x) x :=
    (hdρ.comp x (f := fun y => (t, y))
      ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
  have hut : HasDerivAt (fun τ => u τ x) (deriv (fun τ => u τ x) t) t :=
    (hdu.comp t (f := fun τ => (τ, x))
      (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt
  have hux : HasDerivAt (u t) (deriv (u t) x) x :=
    (hdu.comp x (f := fun y => (t, y))
      ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
  set rx := deriv (ρ t) x
  set ut := deriv (fun τ => u τ x) t
  set ux := deriv (u t) x
  set c := localSoundSpeed K γ (ρ t x) with hc
  -- `w = u + (γ - 1)(u - J)/2` near the point
  have hsx : ∀ᶠ y in 𝓝 x, (t, y) ∈ s :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually_mem (h.isOpen.mem_nhds hm)
  have hst : ∀ᶠ τ in 𝓝 t, (τ, x) ∈ s :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually_mem (h.isOpen.mem_nhds hm)
  have hwx : HasDerivAt (fun y => u t y + localSoundSpeed K γ (ρ t y))
      (ux + (γ - 1) / 2 * ux) x :=
    (hux.add ((hux.sub_const J).const_mul ((γ - 1) / 2))).congr_of_eventuallyEq
      (hsx.mono fun y hy => by simp only [Pi.add_apply, speed_of_simple hγ (hJ t y hy)])
  have hwt : HasDerivAt (fun τ => u τ x + localSoundSpeed K γ (ρ τ x))
      (ut + (γ - 1) / 2 * ut) t :=
    (hut.add ((hut.sub_const J).const_mul ((γ - 1) / 2))).congr_of_eventuallyEq
      (hst.mono fun τ hτ => by simp only [Pi.add_apply, speed_of_simple hγ (hJ τ x hτ)])
  -- the derivative of the speed of sound in two ways
  have h1 : (γ - 1) / 2 * c / ρ t x * rx = (γ - 1) / 2 * ux := by
    refine ((hasDerivAt_localSoundSpeed hK (one_pos.trans hγ) hr).comp x hρx).unique
      (((hux.sub_const J).const_mul ((γ - 1) / 2)).congr_of_eventuallyEq
        (hsx.mono fun y hy => ?_))
    exact speed_of_simple hγ (hJ t y hy)
  have heuler : ut + u t x * ux = -(c * ux) := by
    have e := h.euler t x hm
    rw [((hρx.rpow_const (p := γ) (Or.inl hr.ne')).const_mul K).deriv] at e
    have hc2 : c ^ 2 = γ * K * ρ t x ^ (γ - 1) := by
      rw [hc, localSoundSpeed, sq_sqrt (mul_nonneg (mul_nonneg (one_pos.trans hγ).le hK.le)
        (rpow_nonneg hr.le _))]
    have hux' : c * rx / ρ t x = ux := by
      refine mul_left_cancel₀ (div_pos (sub_pos.2 hγ) two_pos).ne' ?_
      rw [← h1]
      ring
    rw [e, ← hux', show c * (c * rx / ρ t x) = c ^ 2 * rx / ρ t x by ring, hc2]
    ring
  have h2 : ut = -((u t x + c) * ux) := by linear_combination heuler
  simp only [BurgersAt, hwt.deriv, hwx.deriv, zero_mul, Pi.zero_apply, add_zero, ← hc, h2]
  ring

/-- **Every solution of Burgers' equation gives a flow of the gas**: with `c = (γ-1)(w-J)/(γ+1)`,
`u = J + 2c/(γ-1)` and `ρ = (c²/γK)^{1/(γ-1)}`. -/
theorem isGasFlow_of_burgers (hK : 0 < K) (hγ : 1 < γ) (hs : IsOpen s)
    (hw : ContDiffOn ℝ 1 ↿w s) (hpos : ∀ t x, (t, x) ∈ s → J < w t x)
    (hb : ∀ t x, (t, x) ∈ s → BurgersAt 0 0 w t x) :
    let c := fun t x => (γ - 1) / (γ + 1) * (w t x - J)
    let ρ := fun t x => (c t x ^ 2 / (γ * K)) ^ (γ - 1)⁻¹
    let u := fun t x => J + 2 * c t x / (γ - 1)
    IsGasFlow K γ s ρ u ∧ ∀ t x, (t, x) ∈ s → localSoundSpeed K γ (ρ t x) = c t x ∧
      riemannInvariant K γ (-1) ρ u t x = J ∧ u t x + c t x = w t x := by
  intro c ρ u
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.2 hγ).ne'
  have hγ2 : γ + 1 ≠ 0 := by linarith
  have hγK : 0 < γ * K := mul_pos (one_pos.trans hγ) hK
  have hc : ∀ t x, (t, x) ∈ s → 0 < c t x := fun t x hm =>
    mul_pos (div_pos (sub_pos.2 hγ) (by linarith)) (sub_pos.2 (hpos t x hm))
  have hbase : ∀ t x, (t, x) ∈ s → 0 < c t x ^ 2 / (γ * K) := fun t x hm =>
    div_pos (pow_pos (hc t x hm) 2) hγK
  have hρ : ∀ t x, (t, x) ∈ s → 0 < ρ t x := fun t x hm => rpow_pos_of_pos (hbase t x hm) _
  have hpow : ∀ t x, (t, x) ∈ s → ρ t x ^ (γ - 1) = c t x ^ 2 / (γ * K) := fun t x hm => by
    simp only [ρ]
    rw [← rpow_mul (hbase t x hm).le, inv_mul_cancel₀ hγ1, rpow_one]
  have hspeed : ∀ t x, (t, x) ∈ s → localSoundSpeed K γ (ρ t x) = c t x := fun t x hm => by
    rw [localSoundSpeed, hpow t x hm, mul_div_cancel₀ _ hγK.ne', sqrt_sq (hc t x hm).le]
  have hcd : ContDiffOn ℝ 1 ↿c s := contDiffOn_const.mul (hw.sub contDiffOn_const)
  have hflow : IsGasFlow K γ s ρ u := by
    refine ⟨hs, ?_, ?_, hρ, fun t x hm => ?_, fun t x hm => ?_⟩
    · exact ((hcd.pow 2).div_const (γ * K)).rpow_const_of_ne fun p hp => (hbase _ _ hp).ne'
    · exact contDiffOn_const.add ((contDiffOn_const.mul hcd).div_const (γ - 1))
    all_goals
      have hdw : DifferentiableAt ℝ ↿w (t, x) :=
        (hw.contDiffAt (hs.mem_nhds hm)).differentiableAt one_ne_zero
      have hwt : HasDerivAt (fun τ => w τ x) (deriv (fun τ => w τ x) t) t :=
        (hdw.comp t (f := fun τ => (τ, x))
          (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt
      have hwx : HasDerivAt (w t) (deriv (w t) x) x :=
        (hdw.comp x (f := fun y => (t, y))
          ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
      have e := hb t x hm
      simp only [BurgersAt, zero_mul, Pi.zero_apply, add_zero] at e
      set wt := deriv (fun τ => w τ x) t
      set wx := deriv (w t) x
      have ewt : wt = -(w t x * wx) := by linear_combination e
      have hct : HasDerivAt (fun τ => c τ x) ((γ - 1) / (γ + 1) * wt) t :=
        (hwt.sub_const J).const_mul _
      have hcx : HasDerivAt (c t) ((γ - 1) / (γ + 1) * wx) x := (hwx.sub_const J).const_mul _
      have hρt := ((hct.fun_pow 2).div_const (γ * K)).rpow_const (p := (γ - 1)⁻¹)
        (Or.inl (hbase t x hm).ne')
      have hρx := ((hcx.fun_pow 2).div_const (γ * K)).rpow_const (p := (γ - 1)⁻¹)
        (Or.inl (hbase t x hm).ne')
      have hut : HasDerivAt (fun τ => u τ x) (2 * ((γ - 1) / (γ + 1) * wt) / (γ - 1)) t :=
        ((hct.const_mul 2).div_const (γ - 1)).const_add J
      have hux : HasDerivAt (u t) (2 * ((γ - 1) / (γ + 1) * wx) / (γ - 1)) x :=
        ((hcx.const_mul 2).div_const (γ - 1)).const_add J
      rw [rpow_sub_one (hbase t x hm).ne'] at hρt hρx
    · have hρt' : HasDerivAt (fun τ => ρ τ x) _ t := hρt
      have hρx' : HasDerivAt (ρ t) _ x := hρx
      have hprod : HasDerivAt (fun y => ρ t y * u t y) _ x := hρx'.mul hux
      rw [hρt'.deriv, hprod.deriv]
      have hr : (c t x ^ 2 / (γ * K)) ^ (γ - 1)⁻¹ = ρ t x := rfl
      have hu : u t x = J + 2 * c t x / (γ - 1) := rfl
      have hwc : w t x = J + (γ + 1) / (γ - 1) * c t x := by
        simp only [c]
        field_simp
        ring
      rw [hr, ewt, hu, hwc]
      have h1 := (hc t x hm).ne'
      have h2 := hγK.ne'
      field_simp
      ring
    · have hρx' : HasDerivAt (ρ t) _ x := hρx
      have hp : HasDerivAt (fun y => K * ρ t y ^ γ) _ x :=
        (hρx'.rpow_const (p := γ) (Or.inl (hρ t x hm).ne')).const_mul K
      rw [hut.deriv, hux.deriv, hp.deriv]
      have hr : (c t x ^ 2 / (γ * K)) ^ (γ - 1)⁻¹ = ρ t x := rfl
      have hu : u t x = J + 2 * c t x / (γ - 1) := rfl
      have hwc : w t x = J + (γ + 1) / (γ - 1) * c t x := by
        simp only [c]
        field_simp
        ring
      rw [hr, ewt, hu, hwc, hpow t x hm]
      have h1 := (hc t x hm).ne'
      have h2 := hγK.ne'
      have h3 := (hρ t x hm).ne'
      have h4 := hK.ne'
      have h5 := (one_pos.trans hγ).ne'
      field_simp
      ring
  refine ⟨hflow, fun t x hm => ⟨hspeed t x hm, ?_, ?_⟩⟩
  · rw [riemannInvariant, hspeed t x hm]
    simp only [u]
    ring
  · simp only [u, c]
    field_simp
    ring

/-- **The wave breaks**: a simple wave that is smooth for `0 ≤ t < T` and starts with the velocity
`u(0, x)`, falling at `x₀`, has `T ≤ 2/((γ+1)(-∂_x u(0, x₀)))`. -/
theorem IsGasFlow.time_le_of_simple {T x₀ : ℝ} (h : IsGasFlow K γ s ρ u) (hK : 0 < K)
    (hγ : 1 < γ) (hsub : Ico 0 T ×ˢ univ ⊆ s) (hT : 0 < T)
    (hJ : ∀ t x, (t, x) ∈ s → riemannInvariant K γ (-1) ρ u t x = J)
    (hfall : deriv (u 0) x₀ < 0) : T ≤ 2 / ((γ + 1) * -deriv (u 0) x₀) := by
  set w : ℝ → ℝ → ℝ := fun t x => u t x + localSoundSpeed K γ (ρ t x) with hw
  have hwu : ∀ t x, (t, x) ∈ s → w t x = u t x + (γ - 1) / 2 * (u t x - J) := fun t x hm => by
    simp only [hw, speed_of_simple hγ (hJ t x hm)]
  have hwc : ContDiffOn ℝ 1 ↿w (Ico 0 T ×ˢ univ) := by
    have hu := h.contDiffOn_velocity.mono hsub
    exact (hu.add (contDiffOn_const.mul (hu.sub contDiffOn_const))).congr
      fun p hp => hwu _ _ (hsub hp)
  have h0 : ∀ x : ℝ, ((0 : ℝ), x) ∈ s := fun x => hsub ⟨⟨le_rfl, hT⟩, mem_univ _⟩
  have hux : HasDerivAt (u 0) (deriv (u 0) x₀) x₀ :=
    ((h.differentiableAt_velocity (h0 x₀)).comp x₀ (f := fun y => ((0 : ℝ), y))
      ((differentiableAt_const 0).prodMk differentiableAt_id)).hasDerivAt
  have hw0 : HasDerivAt (w 0) ((γ + 1) / 2 * deriv (u 0) x₀) x₀ := by
    have h1 := hux.add ((hux.sub_const J).const_mul ((γ - 1) / 2))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv (by ring)
    exact hwu _ _ (h0 y)
  have hneg : (γ + 1) / 2 * deriv (u 0) x₀ < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hfall
  have key := time_le_of_deriv_neg (c := id) (u := w) (T := T) (x₀ := x₀) contDiff_id hwc
    (fun t ht x => by
      have hm : (t, x) ∈ s := hsub ⟨Ioo_subset_Ico_self ht, mem_univ _⟩
      have e := h.burgersAt_of_simple hK hγ hJ hm
      simpa only [BurgersAt, zero_mul, Pi.zero_apply, add_zero, id] using e)
    (by simpa only [id, hw0.deriv] using hneg)
  simp only [id, hw0.deriv] at key
  refine key.trans_eq ?_
  have h1 : γ + 1 ≠ 0 := by linarith
  have h2 := hfall.ne
  field_simp

/-- **The simple wave exists until it breaks.** For an initial velocity `F` with `|F'| ≤ M` and a
positive speed of sound `c₀ + (γ-1)F/2`, there is a simple wave for `|t| < 2/((γ+1)M)`; where
`F' = -M`, its slope tends to `-∞` at the end of this time. -/
theorem exists_simpleWave {c₀ M : ℝ} {F : ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ) (hM : 0 < M)
    (hF : ContDiff ℝ 1 F) (hF' : ∀ y, |deriv F y| ≤ M)
    (hc : ∀ y, 0 < c₀ + (γ - 1) / 2 * F y) :
    let τ := 2 / ((γ + 1) * M)
    ∃ ρ u : ℝ → ℝ → ℝ, IsGasFlow K γ (Ioo (-τ) τ ×ˢ univ) ρ u ∧
      (∀ x, u 0 x = F x) ∧
      (∀ t x, (t, x) ∈ Ioo (-τ) τ ×ˢ (univ : Set ℝ) →
        riemannInvariant K γ (-1) ρ u t x = -(2 * c₀ / (γ - 1))) ∧
      ∀ x₀, deriv F x₀ = -M →
        Tendsto (fun t => deriv (u t) (x₀ + t * (c₀ + (γ + 1) / 2 * F x₀))) (𝓝[<] τ) atBot := by
  intro τ
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.2 hγ).ne'
  have hγ2 : 0 < γ + 1 := by linarith
  have hτ : 0 < τ := div_pos two_pos (mul_pos hγ2 hM)
  set J := -(2 * c₀ / (γ - 1)) with hJ
  set w₀ : ℝ → ℝ := fun y => c₀ + (γ + 1) / 2 * F y with hw₀
  set w₀' : ℝ → ℝ := fun y => (γ + 1) / 2 * deriv F y with hw₀'
  have hd : ∀ y, HasDerivAt w₀ (w₀' y) y := fun y =>
    (((hF.differentiable one_ne_zero y).hasDerivAt).const_mul _).const_add _
  have hdc : Continuous w₀' := continuous_const.mul (hF.continuous_deriv le_rfl)
  have hwc : Continuous w₀ := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have hbound : ∀ y, |w₀' y| ≤ (γ + 1) / 2 * M := fun y => by
    rw [hw₀', abs_mul, abs_of_pos (by linarith : 0 < (γ + 1) / 2)]
    exact mul_le_mul_of_nonneg_left (hF' y) (by linarith)
  -- the slope of `y ↦ y + t w₀ y`
  set m : ℝ → ℝ := fun t => 1 - |t| * ((γ + 1) / 2 * M) with hm
  have hm0 : ∀ t ∈ Ioo (-τ) τ, 0 < m t := fun t ht => by
    have h1 : |t| < τ := abs_lt.2 ht
    have h2 := mul_lt_mul_of_pos_right h1 (show 0 < (γ + 1) / 2 * M by positivity)
    have h3 : τ * ((γ + 1) / 2 * M) = 1 := by
      simp only [τ]
      field_simp
    exact sub_pos.2 (h2.trans_eq h3)
  have hden : ∀ t ∈ Ioo (-τ) τ, ∀ y, 0 < 1 + t * w₀' y := fun t ht y => by
    have h1 : |t * w₀' y| ≤ |t| * ((γ + 1) / 2 * M) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound y) (abs_nonneg _)
    have h2 := hm0 t ht
    simp only [hm] at h2
    linarith [neg_abs_le (t * w₀' y)]
  have hslope : ∀ t a b, a ≤ b → m t * (b - a) ≤ (b + t * w₀ b) - (a + t * w₀ a) := by
    intro t a b hab
    have hlip : |w₀ b - w₀ a| ≤ (γ + 1) / 2 * M * (b - a) := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (f := w₀)
        (f' := w₀') (C := (γ + 1) / 2 * M) (fun y _ => (hd y).hasDerivWithinAt)
        (fun y _ => hbound y) convex_univ (mem_univ a) (mem_univ b)
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at h
    have h1 : |t * (w₀ b - w₀ a)| ≤ |t| * ((γ + 1) / 2 * M * (b - a)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
    simp only [hm]
    linarith [neg_abs_le (t * (w₀ b - w₀ a))]
  have hex : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-τ) τ → ∃! y, y + p.1 * w₀ y - p.2 = 0 := fun p hp =>
    existsUnique_eq_zero_of_le_slope (hm0 _ hp)
      ((continuous_id.add (continuous_const.mul hwc)).sub continuous_const)
      fun a b hab => (hslope p.1 a b hab).trans_eq (by ring)
  -- the foot of the characteristic
  set Y : ℝ × ℝ → ℝ := fun p => Classical.epsilon fun y => y + p.1 * w₀ y - p.2 = 0 with hY
  have hYs : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-τ) τ → Y p + p.1 * w₀ (Y p) - p.2 = 0 := fun p hp =>
    Classical.epsilon_spec (hex p hp).exists
  have hYu : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-τ) τ → ∀ y, y + p.1 * w₀ y = p.2 → Y p = y :=
    fun p hp y hy => (hex p hp).unique (hYs p hp) (sub_eq_zero.2 hy)
  set S : Set (ℝ × ℝ) := Ioo (-τ) τ ×ˢ univ with hS
  have hSo : IsOpen S := isOpen_Ioo.prod isOpen_univ
  set DY : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p =>
    (1 + p.1 * w₀' (Y p))⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ
      - w₀ (Y p) • ContinuousLinearMap.fst ℝ ℝ ℝ) with hDY
  have hYd : ∀ p ∈ S, HasFDerivAt Y (DY p) p := by
    intro p hp
    have hp1 : p.1 ∈ Ioo (-τ) τ := hp.1
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ Ioo (-τ) τ :=
      continuous_fst.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hp1)
    have hO : (fun q => Y q - Y p) =O[𝓝 p] fun q => q - p := by
      have hmc : Continuous m := by fun_prop
      have hmev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, m p.1 / 2 < m q.1 :=
        (hmc.comp continuous_fst).continuousAt.eventually_const_lt
          (half_lt_self (hm0 _ hp1))
      refine IsBigO.of_bound ((|w₀ (Y p)| + 1) / (m p.1 / 2)) ?_
      filter_upwards [hev, hmev] with q hq hmq
      have h1 : m q.1 * |Y q - Y p| ≤ |(Y p + q.1 * w₀ (Y p)) - q.2| := by
        have hq0 := hYs q hq
        have hm' := (hm0 _ hq).le
        rcases le_total (Y p) (Y q) with h | h
        · have h2 := hslope q.1 _ _ h
          rw [abs_of_nonneg (sub_nonneg.2 h)]
          exact h2.trans ((by linarith : _ = -(Y p + q.1 * w₀ (Y p) - q.2)).le.trans
            (neg_le_abs _))
        · have h2 := hslope q.1 _ _ h
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
          exact h2.trans ((by linarith : _ = Y p + q.1 * w₀ (Y p) - q.2).le.trans (le_abs_self _))
      have h3 : |(Y p + q.1 * w₀ (Y p)) - q.2| ≤ (|w₀ (Y p)| + 1) * ‖q - p‖ := by
        have e : (Y p + q.1 * w₀ (Y p)) - q.2 = (q.1 - p.1) * w₀ (Y p) - (q.2 - p.2) := by
          linear_combination hYs p hp1
        have ha : |q.1 - p.1| ≤ ‖q - p‖ := norm_fst_le (q - p)
        have hb : |q.2 - p.2| ≤ ‖q - p‖ := norm_snd_le (q - p)
        rw [e]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, add_mul, one_mul, mul_comm |w₀ (Y p)|]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) hb
      rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ (half_pos (hm0 _ hp1)), mul_comm]
      exact (mul_le_mul_of_nonneg_right hmq.le (abs_nonneg _)).trans (h1.trans h3)
    have hG : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.2 + q.1.1 * w₀ q.2 - q.1.2)
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
          + (p.1 • (w₀' (Y p) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
            + w₀ (Y p) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
          - (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
        (p, Y p) := by
      have h1 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.1.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
          (p, Y p) := (hasFDerivAt_fst (𝕜 := ℝ)).comp (p, Y p) hasFDerivAt_fst
      have h2 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.1.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
          (p, Y p) := (hasFDerivAt_snd (𝕜 := ℝ)).comp (p, Y p) hasFDerivAt_fst
      have h3 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => w₀ q.2)
          (w₀' (Y p) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) (p, Y p) :=
        HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (h₂ := w₀) (p, Y p) (hd (Y p))
          hasFDerivAt_snd
      exact (hasFDerivAt_snd.add (h1.mul h3)).sub h2
    have hL : ∀ (v : ℝ × ℝ) (y : ℝ), (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
          + (p.1 • (w₀' (Y p) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
            + w₀ (Y p) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
          - (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
        (v, y) = (1 + p.1 * w₀' (Y p)) * y + w₀ (Y p) * v.1 - v.2 := fun v y => by
      simp
      ring
    have hL1 := hL 0 1
    simp only [mul_one, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero] at hL1
    have h := hasFDerivAt_of_implicit (Y := Y) hG hO (hev.mono fun q hq => hYs q hq)
      (hL1.trans_ne (hden _ hp1 _).ne')
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hL1, hL]
    simp only [hDY, mul_zero, zero_add, smul_apply, sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  have hYc : ContinuousOn Y S := fun p hp => (hYd p hp).continuousAt.continuousWithinAt
  have hY1 : ContDiffOn ℝ 1 Y S := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hSo]
    refine ⟨fun p hp => (hYd p hp).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 ?_⟩
    refine ContinuousOn.congr (f := DY) ?_ fun p hp => (hYd p hp).fderiv
    have h1 : ContinuousOn (fun p => w₀' (Y p)) S := hdc.comp_continuousOn hYc
    have h2 : ContinuousOn (fun p => w₀ (Y p)) S := hwc.comp_continuousOn hYc
    exact ((continuousOn_const.add (continuousOn_fst.mul h1)).inv₀
      fun p hp => (hden _ hp.1 _).ne').smul (continuousOn_const.sub (h2.smul continuousOn_const))
  set w : ℝ → ℝ → ℝ := fun t x => w₀ (Y (t, x)) with hw
  have hwC : ContDiffOn ℝ 1 ↿w S := by
    have h : ContDiff ℝ 1 w₀ := contDiff_const.add (contDiff_const.mul hF)
    exact h.comp_contDiffOn hY1
  have hFY : ∀ y, J < w₀ y := fun y => by
    have e : w₀ y - J = (γ + 1) / (γ - 1) * (c₀ + (γ - 1) / 2 * F y) := by
      simp only [hw₀, hJ]
      field_simp
      ring
    rw [← sub_pos, e]
    exact mul_pos (div_pos hγ2 (sub_pos.2 hγ)) (hc y)
  have hwt : ∀ t x, (t, x) ∈ S →
      HasDerivAt (fun s => w s x)
        (w₀' (Y (t, x)) * ((1 + t * w₀' (Y (t, x)))⁻¹ * -w₀ (Y (t, x)))) t ∧
      HasDerivAt (w t) (w₀' (Y (t, x)) * (1 + t * w₀' (Y (t, x)))⁻¹) x := by
    intro t x hm
    have h := hYd (t, x) hm
    have h1 := h.comp_hasDerivAt (f := fun s => (s, x)) t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have h2 := h.comp_hasDerivAt (f := fun y => (t, y)) x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    constructor
    · refine ((hd _).comp t h1).congr_deriv ?_
      simp [hDY]
    · refine ((hd _).comp x h2).congr_deriv ?_
      simp [hDY]
  have hb : ∀ t x, (t, x) ∈ S → BurgersAt 0 0 w t x := fun t x hm => by
    obtain ⟨h1, h2⟩ := hwt t x hm
    simp only [BurgersAt, h1.deriv, h2.deriv, zero_mul, Pi.zero_apply, add_zero]
    simp only [hw]
    ring
  obtain ⟨hflow, hprop⟩ := isGasFlow_of_burgers (J := J) hK hγ hSo hwC
    (fun t x _ => hFY _) hb
  refine ⟨_, _, hflow, fun x => ?_, fun t x hm => (hprop t x hm).2.1, fun x₀ hx₀ => ?_⟩
  · have h0 : Y (0, x) = x :=
      hYu (0, x) ⟨neg_neg_of_pos hτ, hτ⟩ x (by simp)
    simp only [hw, h0, hw₀, hJ]
    field_simp
    ring
  · have hk : w₀' x₀ = -((γ + 1) / 2 * M) := by
      simp only [hw₀', hx₀]
      ring
    have hmem : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo 0 τ := Ioo_mem_nhdsLT hτ
    have e : ∀ᶠ t in 𝓝[<] τ, (2 / (γ + 1) * w₀' x₀) * (1 + t * w₀' x₀)⁻¹
        = deriv (fun x => J + 2 * ((γ - 1) / (γ + 1) * (w t x - J)) / (γ - 1))
          (x₀ + t * w₀ x₀) := by
      filter_upwards [hmem] with t ht
      have htI : t ∈ Ioo (-τ) τ := ⟨(neg_neg_of_pos hτ).trans ht.1, ht.2⟩
      have hY0 : Y (t, x₀ + t * w₀ x₀) = x₀ := hYu (t, x₀ + t * w₀ x₀) htI x₀ rfl
      have h := (hwt t (x₀ + t * w₀ x₀) ⟨htI, mem_univ _⟩).2
      rw [hY0] at h
      have h' := ((((h.sub_const J).const_mul ((γ - 1) / (γ + 1))).const_mul 2).div_const
        (γ - 1)).const_add J
      rw [h'.deriv]
      field_simp
    refine Tendsto.congr' e ?_
    have hneg : 2 / (γ + 1) * w₀' x₀ < 0 := by
      rw [hk]
      exact mul_neg_of_pos_of_neg (div_pos two_pos hγ2) (neg_neg_of_pos (by positivity))
    have hzero : Tendsto (fun t => 1 + t * w₀' x₀) (𝓝[<] τ) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Continuous fun t => 1 + t * w₀' x₀ := by fun_prop
        have h0 : 1 + τ * w₀' x₀ = 0 := by
          rw [hk]
          simp only [τ]
          field_simp
          ring
        rw [← h0]
        exact (h.tendsto τ).mono_left nhdsWithin_le_nhds
      · filter_upwards [hmem] with t ht
        exact hden t ⟨(neg_neg_of_pos hτ).trans ht.1, ht.2⟩ x₀
    exact hzero.inv_tendsto_nhdsGT_zero.const_mul_atTop_of_neg hneg

end PhysicsMath.FluidDynamics.Sound
