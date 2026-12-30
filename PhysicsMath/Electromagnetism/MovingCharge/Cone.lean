module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import PhysicsMath.Electromagnetism.MovingCharge.Radiation

/-!
# The cone of the radiation of a fast charge

For an acceleration along the velocity the intensity is proportional to
`sin² θ/(1 - v cos θ)⁵`: it vanishes in the forward direction and is largest at
`cos θ = (√(1 + 15v²) - 1)/(3v)`. As `v → 1` this angle is `1/(2γ)`. For an acceleration across the
velocity, the intensity in the plane of `v` and `a` vanishes exactly at `cos θ = v`, at an angle of
about `1/γ`. So the radiation of a fast charge is concentrated in a narrow cone about its velocity.
A pulse that the charge emits for a time `Δs` while it moves towards the observer lasts
`(1 - v) Δs ≈ Δs/(2γ²)`.

## Physical assumptions
- None beyond the Maxwell theory.
- Heaviside–Lorentz units with `c = 1`.

## Main results
- `radiationIntensity_parallel`, `isMaxOn_coneProfile`, `tendsto_coneAngle_mul_gamma`
- `radiationIntensity_perpendicular`, `tendsto_arccos_mul_gamma`
- `arrivalTime_sub_uniform`, `tendsto_one_sub_mul_gamma_sq`

## References
- J. Schwinger, *On the Classical Radiation of Accelerated Electrons*, Phys. Rev. **75** (1949)
  1912
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., ch. 14
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §73, §74
-/

@[expose] public section

open Filter Matrix Set PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology Real

namespace PhysicsMath.Electromagnetism.MovingCharge

variable {q β α c s : ℝ} {e f n : Space}

/-! ### Acceleration along the velocity -/

/-- For `v = β e` and `a = α e` the intensity is `q² α² sin² θ/(16π² (1 - β cos θ)⁵)`, with
`cos θ = n·e`. -/
theorem radiationIntensity_parallel (he : e ⬝ᵥ e = 1) (hn : n ⬝ᵥ n = 1) (q β α : ℝ) :
    radiationIntensity q (β • e) (α • e) n
      = q ^ 2 * α ^ 2 / (16 * π ^ 2) * ((1 - (n ⬝ᵥ e) ^ 2) * (1 - β * (n ⬝ᵥ e))⁻¹ ^ 5) := by
  rw [radiationIntensity, radiusSq_radiationVector hn]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, he]
  ring

/-- The angular factor `(1 - c²)/(1 - β c)⁵`, as a function of `c = cos θ`. -/
noncomputable def coneProfile (β c : ℝ) : ℝ := (1 - c ^ 2) * (1 - β * c)⁻¹ ^ 5

/-- The cosine of the angle of the largest intensity, `(√(1 + 15β²) - 1)/(3β)`. -/
noncomputable def coneCos (β : ℝ) : ℝ := (√(1 + 15 * β ^ 2) - 1) / (3 * β)

/-- `1 - cos θ = 2 (1 - β)/(3β + 1 + √(1 + 15β²))`. -/
theorem one_sub_coneCos (hβ : 0 < β) :
    1 - coneCos β = 2 * (1 - β) / (3 * β + 1 + √(1 + 15 * β ^ 2)) := by
  have h := Real.sq_sqrt (show 0 ≤ 1 + 15 * β ^ 2 by positivity)
  have h0 := Real.sqrt_nonneg (1 + 15 * β ^ 2)
  have h1 : 3 * β + 1 + √(1 + 15 * β ^ 2) ≠ 0 := by positivity
  rw [coneCos]
  field_simp
  linear_combination (-1) * h

theorem coneCos_mem (hβ : 0 < β) (hβ1 : β < 1) : coneCos β ∈ Ioo (0 : ℝ) 1 := by
  have h1 : 1 < √(1 + 15 * β ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]
    nlinarith
  refine ⟨div_pos (sub_pos.2 h1) (by positivity), sub_pos.1 ?_⟩
  rw [one_sub_coneCos hβ]
  exact div_pos (by linarith) (by positivity)

theorem hasDerivAt_coneProfile (h : 1 - β * c ≠ 0) :
    HasDerivAt (coneProfile β)
      (-(3 * β * c ^ 2 + 2 * c - 5 * β) * (1 - β * c)⁻¹ ^ 6) c := by
  have h1 : HasDerivAt (fun c => 1 - c ^ 2) (-(2 * c)) c := by
    simpa using (hasDerivAt_pow 2 c).const_sub 1
  have h2 : HasDerivAt (fun c => 1 - β * c) (-β) c := by
    simpa using ((hasDerivAt_id' c).const_mul β).const_sub 1
  refine (h1.mul ((h2.fun_inv h).fun_pow 5)).congr_deriv ?_
  have h3 : (1 - β * c)⁻¹ * (1 - β * c) = 1 := inv_mul_cancel₀ h
  rw [neg_neg, div_eq_mul_inv β, ← inv_pow]
  generalize (1 - β * c)⁻¹ = w at h3 ⊢
  push_cast
  linear_combination 2 * c * w ^ 5 * h3

/-- **The cone**: for `0 < β < 1` the intensity is largest at `cos θ = coneCos β`. -/
theorem isMaxOn_coneProfile (hβ : 0 < β) (hβ1 : β < 1) :
    IsMaxOn (coneProfile β) (Icc (-1) 1) (coneCos β) := by
  obtain ⟨h0, h1⟩ := coneCos_mem hβ hβ1
  set m := coneCos β with hm
  have hroot : 3 * β * m ^ 2 + 2 * m - 5 * β = 0 := by
    have h := Real.sq_sqrt (show 0 ≤ 1 + 15 * β ^ 2 by positivity)
    have e : 3 * β * m + 1 = √(1 + 15 * β ^ 2) := by
      rw [hm, coneCos]
      field_simp
      ring
    rw [← e] at h
    have : 3 * β * (3 * β * m ^ 2 + 2 * m - 5 * β) = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have hfac : ∀ c, 3 * β * c ^ 2 + 2 * c - 5 * β = (c - m) * (3 * β * (c + m) + 2) :=
    fun c => by linear_combination hroot
  have hpos : ∀ c ∈ Icc (-1 : ℝ) 1, 0 < 1 - β * c := fun c hc => by
    nlinarith [hc.2]
  have hcont : ContinuousOn (coneProfile β) (Icc (-1) 1) := fun c hc =>
    (hasDerivAt_coneProfile (hpos c hc).ne').continuousAt.continuousWithinAt
  -- the second root of the derivative lies below `-1`
  have h2 : ∀ c ∈ Icc (-1 : ℝ) 1, 0 < 3 * β * (c + m) + 2 := by
    intro c hc
    have hm2 : 3 * β * (m - 1) + 2 > 0 := by
      have h3 := hroot
      have h4 : 0 < m * (3 * β * (m - 1) + 2) := by nlinarith
      exact pos_of_mul_pos_right h4 h0.le
    nlinarith [hc.1]
  intro c hc
  rcases le_total c m with h | h
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-1) m)
      (hcont.mono (Icc_subset_Icc_right h1.le))
      (fun x hx => (hasDerivAt_coneProfile (hpos x ?_).ne').hasDerivWithinAt) (fun x hx => ?_)
      ⟨hc.1, h⟩ ⟨by linarith, le_rfl⟩ h
    · exact Icc_subset_Icc_right h1.le (interior_subset hx)
    · rw [interior_Icc] at hx
      have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans h1.le⟩
      refine mul_nonneg ?_ (pow_nonneg (inv_nonneg.2 (hpos x hx').le) _)
      rw [hfac, neg_mul_eq_neg_mul, neg_sub]
      exact mul_nonneg (sub_nonneg.2 hx.2.le) (h2 x hx').le
  · have hsub : Icc m 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_left (by linarith)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc m 1) (hcont.mono hsub)
      (fun x hx => (hasDerivAt_coneProfile (hpos x (hsub (interior_subset hx))).ne').hasDerivWithinAt)
      (fun x hx => ?_) ⟨le_rfl, h1.le⟩ ⟨h, hc.2⟩ h
    rw [interior_Icc] at hx
    have hx' := hsub (Ioo_subset_Icc_self hx)
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg (inv_nonneg.2 (hpos x hx').le) _)
    rw [hfac, neg_nonpos]
    exact mul_nonneg (sub_nonneg.2 hx.1.le) (h2 x hx').le

/-- `arcsin x / x → 1`. -/
private theorem tendsto_arcsin_div : Tendsto (fun x => Real.arcsin x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  refine h.tendsto_slope.congr fun x => ?_
  simp [slope_def_field]

private theorem tendsto_arcsin_div_comp {g : ℝ → ℝ} {l : Filter ℝ} (h0 : Tendsto g l (𝓝 0))
    (h : ∀ᶠ x in l, g x ≠ 0) : Tendsto (fun x => Real.arcsin (g x) / g x) l (𝓝 1) :=
  tendsto_arcsin_div.comp (tendsto_nhdsWithin_iff.2 ⟨h0, h⟩)

private theorem eventually_mem_Ioo : ∀ᶠ β : ℝ in 𝓝[<] 1, β ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsLT one_pos

/-- **The angle of the largest intensity is `1/(2γ)`** for a fast charge: `θ γ → 1/2`. -/
theorem tendsto_coneAngle_mul_gamma :
    Tendsto (fun β => Real.arccos (coneCos β) / √(1 - β ^ 2)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  set D : ℝ → ℝ := fun β => 3 * β + 1 + √(1 + 15 * β ^ 2) with hD
  set x : ℝ → ℝ := fun β => √((1 - β) / D β)
  have hD1 : D 1 = 8 := by
    have : √(16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hD, this]
  have hDc : Continuous D := by fun_prop
  have hlim : ∀ {g : ℝ → ℝ}, ContinuousAt g 1 → Tendsto g (𝓝[<] 1) (𝓝 (g 1)) :=
    fun hg => hg.tendsto.mono_left nhdsWithin_le_nhds
  have hx0 : Tendsto x (𝓝[<] 1) (𝓝 0) := by
    have h : ContinuousAt x 1 :=
      ((continuousAt_const.sub continuousAt_id).div hDc.continuousAt (by rw [hD1]; norm_num)).sqrt
    have h' := hlim h
    have e : x 1 = 0 := by simp [x]
    rwa [e] at h'
  have hDpos : ∀ β : ℝ, 0 < β → 0 < D β := fun β hβ => by positivity
  have hxpos : ∀ᶠ β in 𝓝[<] 1, x β ≠ 0 := eventually_mem_Ioo.mono fun β hβ =>
    (Real.sqrt_pos.2 (div_pos (sub_pos.2 hβ.2) (hDpos β hβ.1))).ne'
  have h2 : Tendsto (fun β => √((D β * (1 + β))⁻¹) * 2) (𝓝[<] 1) (𝓝 (1 / 2)) := by
    have h : ContinuousAt (fun β => √((D β * (1 + β))⁻¹) * 2) 1 :=
      (((hDc.continuousAt.mul (continuousAt_const.add continuousAt_id)).inv₀
        (show D 1 * (1 + 1) ≠ 0 by rw [hD1]; norm_num)).sqrt).mul continuousAt_const
    have h' := hlim h
    have e : √((D 1 * (1 + 1))⁻¹) * 2 = 1 / 2 := by
      have : (D 1 * (1 + 1))⁻¹ = (1 / 4) ^ 2 := by rw [hD1]; norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
      norm_num
    rwa [e] at h'
  have h3 := (tendsto_arcsin_div_comp hx0 hxpos).mul h2
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_mem_Ioo, hxpos] with β hβ hx
  obtain ⟨hm0, hm1⟩ := coneCos_mem hβ.1 hβ.2
  have hDβ := hDpos β hβ.1
  have hx2 : x β ^ 2 = (1 - coneCos β) / 2 := by
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.2 hβ.2.le) hDβ.le), one_sub_coneCos hβ.1]
    ring
  -- `θ = 2 arcsin x`
  have hθ : Real.arccos (coneCos β) = 2 * Real.arcsin (x β) := by
    have hx1 : x β ≤ 1 := by
      have : x β ^ 2 ≤ 1 := by rw [hx2]; linarith
      exact (abs_le_one_iff_mul_self_le_one.2 (by rwa [← sq])).trans' (le_abs_self _)
    have hx00 : 0 ≤ x β := Real.sqrt_nonneg _
    have hs0 := Real.arcsin_nonneg.2 hx00
    have hs1 := Real.arcsin_le_pi_div_two (x β)
    rw [← Real.arccos_cos (x := 2 * Real.arcsin (x β)) (by linarith) (by linarith),
      Real.cos_two_mul, Real.cos_sq', Real.sin_arcsin (by linarith) hx1, hx2]
    congr 1
    ring
  have h1 : 0 < 1 - β := sub_pos.2 hβ.2
  have hsq : x β = √((D β * (1 + β))⁻¹) * √(1 - β ^ 2) := by
    have h1β : (1 : ℝ) + β ≠ 0 := by linarith [hβ.1]
    rw [← Real.sqrt_mul (inv_nonneg.2 (mul_nonneg hDβ.le (by linarith [hβ.1])))]
    simp only [x]
    congr 1
    field_simp
    ring
  have hr : 0 < √(1 - β ^ 2) := Real.sqrt_pos.2 (by nlinarith [hβ.1])
  have hk : 0 < √((D β * (1 + β))⁻¹) :=
    Real.sqrt_pos.2 (inv_pos.2 (mul_pos hDβ (by linarith [hβ.1])))
  rw [hθ]
  generalize Real.arcsin (x β) = A
  rw [hsq]
  have := hk.ne'
  have := hr.ne'
  field_simp
  exact mul_div_cancel_right₀ A (Real.sqrt_pos.2 (by
    have : 0 < 1 + β := by linarith [hβ.1]
    positivity)).ne'

/-! ### Acceleration across the velocity -/

/-- For `v = β e`, `a = α f` with `f` across `e`, in the direction `n = cos θ e + sin θ f` of the
plane of `v` and `a`, the intensity is `q² α² (cos θ - β)²/(16π² (1 - β cos θ)⁵)`: it vanishes
exactly at `cos θ = β`. -/
theorem radiationIntensity_perpendicular (he : e ⬝ᵥ e = 1) (hf : f ⬝ᵥ f = 1) (hef : e ⬝ᵥ f = 0)
    (hcs : c ^ 2 + s ^ 2 = 1) (q β α : ℝ) :
    radiationIntensity q (β • e) (α • f) (c • e + s • f)
      = q ^ 2 * α ^ 2 / (16 * π ^ 2) * ((c - β) ^ 2 * (1 - β * c)⁻¹ ^ 5) := by
  have hfe : f ⬝ᵥ e = 0 := by rwa [dotProduct_comm]
  have hn : (c • e + s • f) ⬝ᵥ (c • e + s • f) = 1 := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      he, hf, hef, hfe]
    linear_combination hcs
  rw [radiationIntensity, radiusSq_radiationVector hn]
  simp only [add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    he, hf, hef, hfe, mul_one, mul_zero, add_zero, zero_add]
  linear_combination
    q ^ 2 / (16 * π ^ 2) * (1 - β * c)⁻¹ ^ 5 * (-(α ^ 2) * (1 - β ^ 2)) * hcs

/-- **The angle `arccos β` is about `1/γ`**: `θ γ → 1`. -/
theorem tendsto_arccos_mul_gamma :
    Tendsto (fun β => Real.arccos β / √(1 - β ^ 2)) (𝓝[<] 1) (𝓝 1) := by
  have h0 : Tendsto (fun β : ℝ => √(1 - β ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    have h : Continuous fun β : ℝ => √(1 - β ^ 2) := by fun_prop
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ β : ℝ in 𝓝[<] 1, √(1 - β ^ 2) ≠ 0 := eventually_mem_Ioo.mono fun β hβ =>
    (Real.sqrt_pos.2 (by nlinarith [hβ.1, hβ.2])).ne'
  refine (tendsto_arcsin_div_comp h0 hne).congr' (eventually_mem_Ioo.mono fun β hβ => ?_)
  dsimp only
  rw [Real.arccos_eq_arcsin hβ.1.le]

/-! ### The duration of a pulse -/

/-- A signal that the charge emits from the time `s₁` to the time `s₂`, while it moves towards the
observer at `d e`, arrives during `(1 - β)(s₂ - s₁)`. -/
theorem arrivalTime_sub_uniform (he : e ⬝ᵥ e = 1) {d s₁ s₂ : ℝ} (h₁ : β * s₁ ≤ d)
    (h₂ : β * s₂ ≤ d) :
    arrivalTime (fun t : ℝ => t • β • e) (d • e) s₂
        - arrivalTime (fun t : ℝ => t • β • e) (d • e) s₁ = (1 - β) * (s₂ - s₁) := by
  have h : ∀ s : ℝ, β * s ≤ d → radius (d • e - s • β • e) = d - β * s := by
    intro s hs
    have e1 : radiusSq (d • e - s • β • e) = (d - β * s) ^ 2 := by
      rw [radiusSq_eq_dotProduct]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, he]
      ring
    rw [radius, e1, Real.sqrt_sq (sub_nonneg.2 hs)]
  simp only [arrivalTime, h s₁ h₁, h s₂ h₂]
  ring

/-- `(1 - β) γ² → 1/2`: the pulse of a fast charge lasts `Δs/(2γ²)`. -/
theorem tendsto_one_sub_mul_gamma_sq :
    Tendsto (fun β : ℝ => (1 - β) / (1 - β ^ 2)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have h : Tendsto (fun β : ℝ => (1 + β)⁻¹) (𝓝[<] 1) (𝓝 (1 / 2)) := by
    have h1 : ContinuousAt (fun β : ℝ => (1 + β)⁻¹) 1 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    have e : ((1 : ℝ) + 1)⁻¹ = 1 / 2 := by norm_num
    rwa [e] at h2
  refine h.congr' (eventually_mem_Ioo.mono fun β hβ => ?_)
  have h1 : 1 - β ≠ 0 := (sub_pos.2 hβ.2).ne'
  have h2 : 1 + β ≠ 0 := by linarith [hβ.1]
  have e : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
  dsimp only
  rw [e]
  field_simp

end PhysicsMath.Electromagnetism.MovingCharge
