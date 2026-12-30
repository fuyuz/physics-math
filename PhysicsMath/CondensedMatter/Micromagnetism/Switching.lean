module

public import PhysicsMath.CondensedMatter.Micromagnetism.AxialField

/-!
# Reversal of a magnetic moment by a field and by a current of spins

Consequences of the exact solutions of `AxialField.lean`. In a constant field `B e_z` the moment
precesses with the azimuth `γBt/(1 + α²)` and aligns with the field; the way from `m_z = -c` to
`m_z = c` takes `2 artanh c (1 + α²)/(αγB)`, which is shortest for `α = 1`.

With a current, set `κ(z) = αγ(B + B_K z) - a`. The state `m = e_z` attracts for `κ(1) > 0` and
repels for `κ(1) < 0`: the critical current `αγ(B + B_K)` is proportional to the damping. For an
easy plane (`B_K < 0`) and `κ(1) < 0 < κ(-1)` every solution off the poles tends to a steady
precession with the frequency `a/α`: a direct current makes an oscillator.

## Physical assumptions
Those of `AxialField.lean`: the equation of Landau, Lifshitz and Gilbert, the energy of the moment
and the torque of the current are inputs that describe the model.

Not covered: the time of reversal with a current, the case of a current that does not drive an
oscillation between the two critical values for an easy axis (`B_K > 0`), and noise.

## Main results
- `IsAxialSolution.eq_precession`, `IsAxialSolution.z_eq_iff`
- `shortest_switching_time`
- `IsAxialSolution.tendsto_north`, `north_attracts`, `north_repels`
- `IsAxialSolution.tendsto_precession`: the oscillator

## References
- J. C. Slonczewski, *Current-driven excitation of magnetic multilayers*,
  J. Magn. Magn. Mater. **159**, L1 (1996)
- L. Berger, *Emission of spin waves by a magnetic multilayer traversed by a current*,
  Phys. Rev. B **54**, 9353 (1996)
-/

@[expose] public section

open Real Matrix Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.Micromagnetism

variable {γ α B BK a : ℝ} {x : ℝ → Fin 3 → ℝ}

/-! ### A constant field -/

/-- **Precession and alignment** in a constant field: every solution off the poles has the
azimuth `ψ₀ + γBt/(1 + α²)` and `m_z = tanh(artanh m_z(0) + αγBt/(1 + α²))`. -/
theorem IsAxialSolution.eq_precession (hα : α ≠ 0) (h : IsAxialSolution γ α B 0 0 x)
    (h1 : x 0 ⬝ᵥ x 0 = 1) (h0 : x 0 2 ∈ Ioo (-1) 1) :
    ∃ ψ₀ : ℝ, ∀ t, x t = sphereProfile (artanh (x 0 2) + α * γ * B / (1 + α ^ 2) * t)
      (ψ₀ + γ * B / (1 + α ^ 2) * t) := by
  obtain ⟨u, ψ₀, hu, hx⟩ := h.exists_eq_sphereProfile hα h1 h0
  have hr : ∀ y, axialRate γ α B 0 0 y = α * γ * B / (1 + α ^ 2) := fun y => by
    simp [axialRate]
  have hd : ∀ t, HasDerivAt (fun t => u t - α * γ * B / (1 + α ^ 2) * t) 0 t := fun t => by
    refine ((hu t).sub ((hasDerivAt_id t).const_mul _)).congr_deriv ?_
    rw [hr, mul_one, sub_self]
  have hlin : ∀ t, u t = u 0 + α * γ * B / (1 + α ^ 2) * t := fun t => by
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
      t 0
    linear_combination this
  have hu0 : u 0 = artanh (x 0 2) := by
    have h2 : x 0 2 = Real.tanh (u 0) := by
      conv_lhs => rw [hx 0]
      rfl
    rw [h2, Real.artanh_tanh]
  refine ⟨ψ₀, fun t => ?_⟩
  rw [hx t, hlin t, hu0, zero_mul, zero_add]
  congr 1
  have : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The moment has `m_z = c` exactly at the time `(artanh c - artanh m_z(0))(1 + α²)/(αγB)`. -/
theorem IsAxialSolution.z_eq_iff (hα : α ≠ 0) (hγB : γ * B ≠ 0)
    (h : IsAxialSolution γ α B 0 0 x) (h1 : x 0 ⬝ᵥ x 0 = 1) (h0 : x 0 2 ∈ Ioo (-1) 1)
    {c : ℝ} (hc : c ∈ Ioo (-1) 1) (t : ℝ) :
    x t 2 = c ↔ t = (artanh c - artanh (x 0 2)) * (1 + α ^ 2) / (α * (γ * B)) := by
  obtain ⟨ψ₀, hx⟩ := h.eq_precession hα h1 h0
  have hz : x t 2 = Real.tanh (artanh (x 0 2) + α * γ * B / (1 + α ^ 2) * t) := by
    conv_lhs => rw [hx t]
    rfl
  have h2 : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  have h3 : α * (γ * B) ≠ 0 := mul_ne_zero hα hγB
  rw [hz, eq_div_iff h3]
  constructor
  · intro e
    rw [← e, Real.artanh_tanh]
    field_simp
    ring
  · intro e
    have e' : artanh (x 0 2) + α * γ * B / (1 + α ^ 2) * t = artanh c := by
      field_simp
      linear_combination e
    rw [e', Real.tanh_artanh hc]

/-- **The time of reversal** from `m_z = -c` to `m_z = c` is `2 artanh c (1 + α²)/(αγB)`. -/
theorem IsAxialSolution.switching_time (hα : α ≠ 0) (hγB : γ * B ≠ 0)
    (h : IsAxialSolution γ α B 0 0 x) (h1 : x 0 ⬝ᵥ x 0 = 1) (h0 : x 0 2 ∈ Ioo (-1) 1)
    {c : ℝ} (hc : c ∈ Ioo (-1) 1) {t₁ t₂ : ℝ} (ht₁ : x t₁ 2 = -c) (ht₂ : x t₂ 2 = c) :
    t₂ - t₁ = 2 * artanh c * (1 + α ^ 2) / (α * (γ * B)) := by
  have hc' : -c ∈ Ioo (-1 : ℝ) 1 := ⟨neg_lt_neg hc.2, by linarith [hc.1]⟩
  have hodd : artanh (-c) = -artanh c := by
    have h2 := Real.artanh_tanh (-artanh c)
    rwa [Real.tanh_neg, Real.tanh_artanh hc] at h2
  rw [(h.z_eq_iff hα hγB h1 h0 hc' t₁).1 ht₁, (h.z_eq_iff hα hγB h1 h0 hc t₂).1 ht₂, hodd]
  ring

/-- **The reversal is fastest for `α = 1`.** -/
theorem shortest_switching_time {α ω c : ℝ} (hα : 0 < α) (hω : 0 < ω) (hc : 0 < c) (hc1 : c < 1) :
    2 * artanh c * 2 / ω ≤ 2 * artanh c * (1 + α ^ 2) / (α * ω) ∧
      (2 * artanh c * (1 + α ^ 2) / (α * ω) = 2 * artanh c * 2 / ω ↔ α = 1) := by
  have hA : 0 < artanh c := Real.artanh_pos ⟨hc, hc1⟩
  have e : 2 * artanh c * (1 + α ^ 2) / (α * ω) - 2 * artanh c * 2 / ω
      = 2 * artanh c * (α - 1) ^ 2 / (α * ω) := by
    field_simp
    ring
  constructor
  · rw [← sub_nonneg, e]
    positivity
  · rw [← sub_eq_zero, e, div_eq_zero_iff]
    simp [hA.ne', hα.ne', hω.ne', sub_eq_zero]

/-! ### With a current -/

private theorem exists_coordinate (hα : α ≠ 0) (h : IsAxialSolution γ α B BK a x)
    (h1 : x 0 ⬝ᵥ x 0 = 1) (h0 : x 0 2 ∈ Ioo (-1) 1) :
    ∃ u : ℝ → ℝ, ∃ ψ₀ : ℝ, (∀ t, HasDerivAt u (axialRate γ α B BK a (u t)) t) ∧
      (∀ t, x t 2 = Real.tanh (u t)) ∧
      ∀ t, x t = sphereProfile (u t) (ψ₀ + (a * t + u t - u 0) / α) := by
  obtain ⟨u, ψ₀, hu, hx⟩ := h.exists_eq_sphereProfile hα h1 h0
  refine ⟨u, ψ₀, hu, fun t => ?_, hx⟩
  conv_lhs => rw [hx t]
  rfl

private theorem tendsto_inv_cosh {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun t => (cosh (u t))⁻¹) atTop (𝓝 0) := by
  refine Tendsto.inv_tendsto_atTop ?_
  refine tendsto_atTop_mono (fun t => ?_) (tendsto_exp_atTop.comp hu |>.atTop_div_const two_pos)
  rw [Function.comp_apply, cosh_eq]
  linarith [exp_pos (-u t)]

/-- **Reversal**: if `κ(m_z(0)) > 0` and `κ(1) > 0`, where `κ(z) = αγ(B + B_K z) - a`, then `m`
tends to `e_z`. -/
theorem IsAxialSolution.tendsto_north (hα : α ≠ 0) (h : IsAxialSolution γ α B BK a x)
    (h1 : x 0 ⬝ᵥ x 0 = 1) (h0 : x 0 2 ∈ Ioo (-1) 1)
    (hκ0 : 0 < α * γ * (B + BK * x 0 2) - a) (hκ1 : 0 < α * γ * (B + BK) - a) :
    Tendsto x atTop (𝓝 ![0, 0, 1]) := by
  obtain ⟨u, ψ₀, hu, hz, hx⟩ := exists_coordinate hα h h1 h0
  have hA : (0 : ℝ) < 1 + α ^ 2 := by positivity
  have hmono : Monotone u := by
    refine (monotone_or_antitone_of_autonomous (lipschitzWith_axialRate γ α B BK a) hu).resolve_right
      fun hanti => ?_
    have h2 := hanti.deriv_nonpos (x := 0)
    rw [(hu 0).deriv, axialRate, ← hz] at h2
    exact absurd h2 (not_le.2 (div_pos hκ0 hA))
  set c := min (α * γ * (B + BK * x 0 2) - a) (α * γ * (B + BK) - a) / (1 + α ^ 2) with hc
  have hc0 : 0 < c := div_pos (lt_min hκ0 hκ1) hA
  have hrate : ∀ t, 0 ≤ t → c ≤ axialRate γ α B BK a (u t) := fun t ht => by
    have hzt : x 0 2 ≤ x t 2 := by
      rw [hz, hz]
      exact strictMono_tanh.monotone (hmono ht)
    have hz1 : x t 2 ≤ 1 := (h.z_mem_Ioo h1 h0 t).2.le
    rw [axialRate, ← hz, hc]
    refine div_le_div_of_nonneg_right ?_ hA.le
    rcases le_total 0 (α * γ * BK) with hs | hs
    · refine (min_le_left _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hzt hs]
    · refine (min_le_right _ _).trans ?_
      nlinarith [mul_le_mul_of_nonpos_left hz1 hs]
  have hlow : ∀ t, 0 ≤ t → u 0 + c * t ≤ u t := fun t ht => by
    have := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
      (fun s _ => (hu s).continuousAt.continuousWithinAt)
      (fun s _ => (hu s).differentiableAt.differentiableWithinAt)
      (C := c) (fun s hs => by
        rw [(hu s).deriv]
        rw [interior_Ici] at hs
        exact hrate s (le_of_lt hs)) 0 self_mem_Ici t ht ht
    rw [sub_zero] at this
    linarith
  have hut : Tendsto u atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left atTop (u 0) (tendsto_id.const_mul_atTop hc0))
    filter_upwards [eventually_ge_atTop 0] with t ht using hlow t ht
  have hinv := tendsto_inv_cosh hut
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i <;> simp only [Fin.reduceFinMk, cons_val]
  · refine squeeze_zero_norm (fun t => ?_) hinv
    rw [hx t, sphereProfile, cons_val_zero, norm_div, Real.norm_of_nonneg (cosh_pos _).le,
      div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (cosh_pos _).le) (abs_cos_le_one _)
  · refine squeeze_zero_norm (fun t => ?_) hinv
    rw [hx t, sphereProfile, cons_val_one, cons_val_zero, norm_div,
      Real.norm_of_nonneg (cosh_pos _).le, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (cosh_pos _).le) (abs_sin_le_one _)
  · exact (tendsto_tanh_atTop.comp hut).congr fun t => (hz t).symm

/-- **`e_z` attracts** below the critical current `a < αγ(B + B_K)`. -/
theorem north_attracts (hα : α ≠ 0) (hκ1 : a < α * γ * (B + BK)) :
    ∃ δ < 1, ∀ x, IsAxialSolution γ α B BK a x → x 0 ⬝ᵥ x 0 = 1 → x 0 2 ∈ Ioo δ 1 →
      Tendsto x atTop (𝓝 ![0, 0, 1]) := by
  have hc : Continuous fun z : ℝ => α * γ * (B + BK * z) - a := by fun_prop
  have h1 : ∀ᶠ z in 𝓝 (1 : ℝ), 0 < α * γ * (B + BK * z) - a :=
    hc.continuousAt.eventually_const_lt (by simp only [mul_one]; linarith)
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨-1, by norm_num⟩
  refine ⟨max l (-1), max_lt hl (by norm_num), fun x h hx1 h0 => ?_⟩
  refine h.tendsto_north hα hx1 ⟨(le_max_right _ _).trans_lt h0.1, h0.2⟩ ?_ (by linarith)
  exact hsub ⟨(le_max_left _ _).trans_lt h0.1, h0.2.le⟩

/-- **`e_z` repels** above the critical current `a > αγ(B + B_K)`: solutions that start near the
pole leave a neighbourhood of it and do not come back. -/
theorem north_repels (hα : α ≠ 0) (hκ1 : α * γ * (B + BK) < a) :
    ∃ δ < 1, ∀ x, IsAxialSolution γ α B BK a x → x 0 ⬝ᵥ x 0 = 1 → x 0 2 ∈ Ioo δ 1 →
      ∃ T, ∀ t, T ≤ t → x t 2 < δ := by
  have hc : Continuous fun z : ℝ => α * γ * (B + BK * z) - a := by fun_prop
  have h1 : ∀ᶠ z in 𝓝 (1 : ℝ), α * γ * (B + BK * z) - a < 0 :=
    hc.continuousAt.eventually_lt_const (by simp only [mul_one]; linarith)
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨-1, by norm_num⟩
  set δ := (max l 0 + 1) / 2 with hδ
  have hm1 : max l 0 < 1 := max_lt hl one_pos
  have hδ1 : δ < 1 := by linarith
  have hlδ : l < δ := by linarith [le_max_left l 0]
  have hδ0 : δ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [le_max_right l 0], hδ1⟩
  refine ⟨δ, hδ1, fun x h hx1 h0 => ?_⟩
  have h0' : x 0 2 ∈ Ioo (-1 : ℝ) 1 := ⟨hδ0.1.trans h0.1, h0.2⟩
  obtain ⟨u, ψ₀, hu, hz, -⟩ := exists_coordinate hα h hx1 h0'
  have hA : (0 : ℝ) < 1 + α ^ 2 := by positivity
  have hκ : ∀ z, δ ≤ z → z ≤ 1 → α * γ * (B + BK * z) - a < 0 := fun z h2 h3 =>
    hsub ⟨hlδ.trans_le h2, h3⟩
  have hanti : Antitone u := by
    refine (monotone_or_antitone_of_autonomous (lipschitzWith_axialRate γ α B BK a) hu).resolve_left
      fun hmono => ?_
    have h2 := hmono.deriv_nonneg (x := 0)
    rw [(hu 0).deriv, axialRate, ← hz] at h2
    exact absurd h2 (not_le.2 (div_neg_of_neg_of_pos (hκ _ h0.1.le h0.2.le) hA))
  set c := max (α * γ * (B + BK * δ) - a) (α * γ * (B + BK) - a) / (1 + α ^ 2) with hc'
  have hc0 : c < 0 := div_neg_of_neg_of_pos (max_lt (hκ δ le_rfl hδ1.le) (by linarith)) hA
  have hdown : ∃ T, 0 ≤ T ∧ u T < artanh δ := by
    by_contra hcon
    push Not at hcon
    have hrate : ∀ t, 0 ≤ t → axialRate γ α B BK a (u t) ≤ c := fun t ht => by
      have hzt : δ ≤ x t 2 := by
        rw [hz, ← Real.tanh_artanh hδ0]
        exact strictMono_tanh.monotone (hcon t ht)
      have hz1 : x t 2 ≤ 1 := (h.z_mem_Ioo hx1 h0' t).2.le
      rw [axialRate, ← hz, hc']
      refine div_le_div_of_nonneg_right ?_ hA.le
      rcases le_total 0 (α * γ * BK) with hs | hs
      · refine le_trans ?_ (le_max_right _ _)
        nlinarith [mul_le_mul_of_nonneg_left hz1 hs]
      · refine le_trans ?_ (le_max_left _ _)
        nlinarith [mul_le_mul_of_nonpos_left hzt hs]
    set T := (artanh δ - u 0) / c + 1 with hT
    have hT0 : 0 ≤ T := by
      have : 0 ≤ (artanh δ - u 0) / c :=
        div_nonneg_of_nonpos (sub_nonpos.2 (hcon 0 le_rfl)) hc0.le
      linarith
    have h2 := (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le
      (fun s _ => (hu s).continuousAt.continuousWithinAt)
      (fun s _ => (hu s).differentiableAt.differentiableWithinAt)
      (C := c) (fun s hs => by
        rw [(hu s).deriv]
        rw [interior_Ici] at hs
        exact hrate s (le_of_lt hs)) 0 self_mem_Ici T hT0 hT0
    have h3 : c * T = artanh δ - u 0 + c := by
      rw [hT]
      field_simp [hc0.ne]
    rw [sub_zero, h3] at h2
    linarith [hcon T hT0]
  obtain ⟨T, -, hT⟩ := hdown
  refine ⟨T, fun t ht => ?_⟩
  rw [hz, ← Real.tanh_artanh hδ0]
  exact strictMono_tanh ((hanti ht).trans_lt hT)

/-- **The steady precession** at the height `m_z = tanh u` with `κ(tanh u) = 0` turns with the
frequency `a/α`. -/
theorem isAxialSolution_precession (hα : α ≠ 0) {u : ℝ}
    (hu : α * γ * (B + BK * Real.tanh u) = a) (φ : ℝ) :
    IsAxialSolution γ α B BK a fun t => sphereProfile u (a / α * t + φ) := by
  have h := isAxialSolution_sphereProfile (γ := γ) (B := B) (BK := BK) (a := a) hα
    (u := fun _ => u) (fun t => (hasDerivAt_const t u).congr_deriv
      (by rw [axialRate, hu, sub_self, zero_div])) φ u
  have e : (fun t => sphereProfile u (a / α * t + φ))
      = fun t => sphereProfile u (φ + (a * t + u - u) / α) := by
    funext t
    congr 1
    ring
  rw [e]
  exact h

private theorem tendsto_sphereProfile_sub {u ψ θ : ℝ → ℝ} {v : ℝ} (hu : Tendsto u atTop (𝓝 v))
    (hψ : Tendsto (fun t => ψ t - θ t) atTop (𝓝 0)) :
    Tendsto (fun t => sphereProfile (u t) (ψ t) - sphereProfile v (θ t)) atTop (𝓝 0) := by
  have hc : Tendsto (fun t => (cosh (u t))⁻¹ - (cosh v)⁻¹) atTop (𝓝 0) := by
    have := ((continuous_cosh.tendsto v).comp hu).inv₀ (cosh_pos v).ne'
    exact tendsto_sub_nhds_zero_iff.2 this
  have hb : Tendsto (fun t => |ψ t - θ t| + |(cosh (u t))⁻¹ - (cosh v)⁻¹|) atTop (𝓝 0) := by
    simpa using hψ.abs.add hc.abs
  have key : ∀ (f : ℝ → ℝ), LipschitzWith 1 f → (∀ y, |f y| ≤ 1) → ∀ t,
      ‖f (ψ t) / cosh (u t) - f (θ t) / cosh v‖
        ≤ |ψ t - θ t| + |(cosh (u t))⁻¹ - (cosh v)⁻¹| := fun f hf hf1 t => by
    have h1 : |f (ψ t) - f (θ t)| ≤ |ψ t - θ t| := by
      simpa [Real.dist_eq] using hf.dist_le_mul (ψ t) (θ t)
    have h2 : |(cosh (u t))⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (inv_nonneg.2 (cosh_pos _).le)]
      exact inv_le_one_of_one_le₀ (one_le_cosh _)
    have e : f (ψ t) / cosh (u t) - f (θ t) / cosh v
        = (f (ψ t) - f (θ t)) * (cosh (u t))⁻¹
          + f (θ t) * ((cosh (u t))⁻¹ - (cosh v)⁻¹) := by ring
    rw [Real.norm_eq_abs, e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf1 _)
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i <;>
    simp only [sphereProfile, Fin.reduceFinMk, Pi.sub_apply, cons_val, Pi.zero_apply]
  · exact squeeze_zero_norm (key cos lipschitzWith_cos abs_cos_le_one) hb
  · exact squeeze_zero_norm (key sin lipschitzWith_sin abs_sin_le_one) hb
  · exact tendsto_sub_nhds_zero_iff.2 ((continuous_tanh.tendsto v).comp hu)

/-- **A direct current makes an oscillator**: for an easy plane, `B_K < 0`, and a current with
`αγ(B + B_K) < a < αγ(B - B_K)` there is a height `z = tanh v` with `κ(z) = 0`, and every solution
off the poles tends to the precession at this height with the frequency `a/α`. -/
theorem IsAxialSolution.tendsto_precession (hα : 0 < α) (hγ : 0 < γ) (hBK : BK < 0)
    (hlow : α * γ * (B + BK) < a) (hhigh : a < α * γ * (B - BK))
    (h : IsAxialSolution γ α B BK a x) (h1 : x 0 ⬝ᵥ x 0 = 1) (h0 : x 0 2 ∈ Ioo (-1) 1) :
    ∃ v φ : ℝ, α * γ * (B + BK * Real.tanh v) = a ∧
      Tendsto (fun t => x t - sphereProfile v (a / α * t + φ)) atTop (𝓝 0) := by
  obtain ⟨u, ψ₀, hu, hz, hx⟩ := exists_coordinate hα.ne' h h1 h0
  have hA : (0 : ℝ) < 1 + α ^ 2 := by positivity
  have hs : α * γ * BK < 0 := mul_neg_of_pos_of_neg (mul_pos hα hγ) hBK
  set z := (a / (α * γ) - B) / BK with hzdef
  have hκz : α * γ * (B + BK * z) = a := by
    rw [hzdef]
    have := hBK.ne
    field_simp
    ring
  have hzI : z ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> by_contra hc <;> rw [not_lt] at hc
    · nlinarith [mul_le_mul_of_nonpos_left hc hs.le]
    · nlinarith [mul_le_mul_of_nonpos_left hc hs.le]
  set v := artanh z with hv
  have htv : Real.tanh v = z := Real.tanh_artanh hzI
  have hrv : axialRate γ α B BK a v = 0 := by rw [axialRate, htv, hκz, sub_self, zero_div]
  have hr : ∀ y, axialRate γ α B BK a y
      = α * γ * BK * (Real.tanh y - z) / (1 + α ^ 2) := fun y => by
    rw [axialRate, ← hκz]
    ring
  have hL := lipschitzWith_axialRate γ α B BK a
  -- the limit of the monotone solution is a zero of the rate
  have hlim : ∀ L, Tendsto u atTop (𝓝 L) → Tendsto u atTop (𝓝 v) := fun L hL' => by
    have h2 := eq_zero_of_tendsto_solution hL.continuous hu hL'
    rw [hr, div_eq_zero_iff, mul_eq_zero, sub_eq_zero] at h2
    rcases h2 with (h2 | h2) | h2
    · exact absurd h2 hs.ne
    · rwa [hv, ← h2, Real.artanh_tanh]
    · exact absurd h2 hA.ne'
  have huv : Tendsto u atTop (𝓝 v) := by
    have hcont : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
    rcases lt_trichotomy (u 0) v with h2 | h2 | h2
    · have hlt := lt_of_zero_above hL hu hrv h2
      have hmono : Monotone u := by
        refine (monotone_or_antitone_of_autonomous hL hu).resolve_right fun hanti => ?_
        have h3 := hanti.deriv_nonpos (x := 0)
        rw [(hu 0).deriv, hr] at h3
        refine absurd h3 (not_le.2 (div_pos (mul_pos_of_neg_of_neg hs ?_) hA))
        rw [sub_neg, ← htv]
        exact strictMono_tanh h2
      exact hlim _ (tendsto_atTop_ciSup hmono ⟨v, forall_mem_range.2 fun t => (hlt t).le⟩)
    · have : u = fun _ => v :=
        funext (eq_const_of_eq_zero hL hu hrv h2)
      rw [this]
      exact tendsto_const_nhds
    · have hgt := gt_of_zero_below hL hu hrv h2
      have hanti : Antitone u := by
        refine (monotone_or_antitone_of_autonomous hL hu).resolve_left fun hmono => ?_
        have h3 := hmono.deriv_nonneg (x := 0)
        rw [(hu 0).deriv, hr] at h3
        refine absurd h3 (not_le.2 (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hs ?_) hA))
        rw [sub_pos, ← htv]
        exact strictMono_tanh h2
      exact hlim _ (tendsto_atTop_ciInf hanti ⟨v, forall_mem_range.2 fun t => (hgt t).le⟩)
  refine ⟨v, ψ₀ + (v - u 0) / α, by rw [htv, hκz], ?_⟩
  refine (tendsto_sphereProfile_sub (ψ := fun t => ψ₀ + (a * t + u t - u 0) / α)
    (θ := fun t => a / α * t + (ψ₀ + (v - u 0) / α)) huv ?_).congr fun t => by rw [hx t]
  have e : (fun t => ψ₀ + (a * t + u t - u 0) / α - (a / α * t + (ψ₀ + (v - u 0) / α)))
      = fun t => (u t - v) / α := by
    funext t
    ring
  rw [e]
  simpa using (huv.sub_const v).div_const α

end PhysicsMath.CondensedMatter.Micromagnetism
