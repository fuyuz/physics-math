module

public import PhysicsMath.Astrophysics.RadiativeTransfer.HopfBronstein

/-!
# The grey atmosphere in radiative equilibrium: temperature and darkening towards the limb

A source function `S` of a plane atmosphere is in radiative equilibrium with the flux `H` if
`S = ΛS` and `S - 3Hτ` stays bounded (`IsGreyEquilibrium H S`). For `H ≠ 0` the only solution is
`S = 3H (τ + q(τ))` with Hopf's function `q`, and its flux is `H`.

With `S = σT⁴/π` (the atmosphere is in local equilibrium) and the effective temperature
`4πH = σT_e⁴`, this is `T⁴ = ¾ T_e⁴ (τ + q(τ))`, and at the surface exactly
**`T(0)⁴ = (√3/4) T_e⁴`**. The light that leaves the surface is weaker towards the limb: at the
edge the intensity is `√3 H`, between `0.28` and `0.39` of that at the centre.

## Physical assumptions
- The equation of transfer in a plane atmosphere with no light from outside, a grey opacity,
  radiative equilibrium `S = J` and, for the temperatures, `S = σT⁴/π` are inputs that describe the
  system.

## Main definitions
- `IsGreyEquilibrium H S`

## Main results
- `exists_isGreyEquilibrium`, `IsGreyEquilibrium.eq_hopf`
- `IsGreyEquilibrium.temperature_pow_four`, `IsGreyEquilibrium.surface_temperature_pow_four`,
  `IsGreyEquilibrium.surface_temperature_bounds`
- `IsGreyEquilibrium.outward_zero`, `IsGreyEquilibrium.tendsto_outward_limb`,
  `IsGreyEquilibrium.limb_ratio`

## References
- E. A. Milne, *Radiative Equilibrium in the Outer Layers of a Star*, Mon. Not. R. Astron. Soc.
  81, 361 (1921)
- E. Hopf, *Remarks on the Schwarzschild-Milne Model of the Outer Layers of a Star*, Mon. Not. R.
  Astron. Soc. 90, 287 (1930)
-/

@[expose] public section

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Astrophysics.RadiativeTransfer

/-- The source function `S` of a grey atmosphere in **radiative equilibrium** with the flux `H`:
`S = ΛS`, and in the depth `S` grows like `3Hτ`. -/
structure IsGreyEquilibrium (H : ℝ) (S : ℝ → ℝ) : Prop where
  continuous : Continuous S
  bounded : ∃ M : ℝ, ∀ τ, 0 ≤ τ → |S τ - 3 * H * τ| ≤ M
  eq : ∀ τ, 0 ≤ τ → S τ = lambdaOp S τ

variable {H σ Te τ μ : ℝ} {S T q : ℝ → ℝ}

theorem IsHopfFunction.isGreyEquilibrium (h : IsHopfFunction 1 q) (H : ℝ) :
    IsGreyEquilibrium H (fun τ => 3 * H * (τ + q τ)) := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  refine ⟨continuous_const.mul (continuous_id.add h.continuous), ⟨|3 * H| * M, fun τ hτ => ?_⟩,
    fun τ hτ => (h.lambdaOp_source H hτ).symm⟩
  rw [mul_add, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using hM.bound τ hτ) (abs_nonneg _)

theorem exists_isGreyEquilibrium (H : ℝ) : ∃ S, IsGreyEquilibrium H S := by
  obtain ⟨q, hq, -⟩ := exists_isHopfFunction
  exact ⟨_, hq.isGreyEquilibrium H⟩

namespace IsGreyEquilibrium

/-- **Radiative equilibrium determines the atmosphere**: `S = 3H (τ + q(τ))`. -/
theorem eq_hopf (h : IsGreyEquilibrium H S) (hH : H ≠ 0) (hq : IsHopfFunction 1 q) (hτ : 0 ≤ τ) :
    S τ = 3 * H * (τ + q τ) := by
  obtain ⟨M, hM⟩ := h.bounded
  have h3 : 3 * H ≠ 0 := mul_ne_zero three_ne_zero hH
  set p : ℝ → ℝ := fun t => S t / (3 * H) - t with hp
  have hpc : Continuous p := (h.continuous.div_const _).sub continuous_id
  have hpb : ∀ t, 0 ≤ t → |p t| ≤ M / |3 * H| := fun t ht => by
    have e : p t = (S t - 3 * H * t) / (3 * H) := by
      rw [hp]
      field_simp
    rw [e, abs_div]
    exact div_le_div_of_nonneg_right (hM t ht) (abs_nonneg _)
  have hpg : SourceGrowth p (M / |3 * H|) 0 := ⟨hpc, fun t ht => by simpa using hpb t ht⟩
  have eS : S = fun t => 3 * H * (t + p t) := by
    funext t
    rw [hp]
    field_simp
    ring
  have hph : IsHopfFunction 1 p := by
    refine ⟨hpc, ⟨_, hpb⟩, fun t ht => ?_⟩
    have h1 := h.eq t ht
    rw [eS, lambdaOp_const_mul, lambdaOp_id_add hpg ht] at h1
    have h2 := mul_left_cancel₀ h3 h1
    linarith
  rw [congrFun eS τ, hph.eqOn hq hτ]

/-! ### Temperatures -/

/-- With `S = σT⁴/π` and `4πH = σT_e⁴`: **`T⁴ = ¾ T_e⁴ (τ + q(τ))`**. -/
theorem temperature_pow_four (hσ : 0 < σ) (hTe : 0 < Te)
    (h : IsGreyEquilibrium (σ * Te ^ 4 / (4 * π)) (fun τ => σ * T τ ^ 4 / π))
    (hq : IsHopfFunction 1 q) (hτ : 0 ≤ τ) : T τ ^ 4 = 3 / 4 * Te ^ 4 * (τ + q τ) := by
  have hπ := pi_pos
  have hH : σ * Te ^ 4 / (4 * π) ≠ 0 := by positivity
  have h1 := h.eq_hopf hH hq hτ
  have h2 : σ / π ≠ 0 := by positivity
  refine mul_left_cancel₀ h2 ?_
  calc σ / π * T τ ^ 4 = σ * T τ ^ 4 / π := by ring
    _ = 3 * (σ * Te ^ 4 / (4 * π)) * (τ + q τ) := h1
    _ = σ / π * (3 / 4 * Te ^ 4 * (τ + q τ)) := by
      field_simp

/-- **The temperature of the surface**: `T(0)⁴ = (√3/4) T_e⁴`. -/
theorem surface_temperature_pow_four (hσ : 0 < σ) (hTe : 0 < Te)
    (h : IsGreyEquilibrium (σ * Te ^ 4 / (4 * π)) (fun τ => σ * T τ ^ 4 / π)) :
    T 0 ^ 4 = √3 / 4 * Te ^ 4 := by
  obtain ⟨q, hq, -⟩ := exists_isHopfFunction
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [temperature_pow_four hσ hTe h hq le_rfl, hq.apply_zero, zero_add]
  have : √3 ≠ 0 := by positivity
  field_simp
  linear_combination -h3

/-- `0.81 < T(0)/T_e < 0.82`. -/
theorem surface_temperature_bounds (hσ : 0 < σ) (hTe : 0 < Te) (hT : 0 ≤ T 0)
    (h : IsGreyEquilibrium (σ * Te ^ 4 / (4 * π)) (fun τ => σ * T τ ^ 4 / π)) :
    0.81 * Te < T 0 ∧ T 0 < 0.82 * Te := by
  have h4 := surface_temperature_pow_four hσ hTe h
  have h1 : (1.732 : ℝ) < √3 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have h2 : √3 < 1.7321 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  have hTe4 : 0 < Te ^ 4 := pow_pos hTe 4
  constructor
  · refine lt_of_pow_lt_pow_left₀ 4 hT ?_
    rw [h4, mul_pow]
    exact mul_lt_mul_of_pos_right (by norm_num; linarith) hTe4
  · refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    rw [h4, mul_pow]
    exact mul_lt_mul_of_pos_right (by norm_num; linarith) hTe4

/-! ### The light that leaves -/

/-- **The emergent intensity** `I(0, μ) = 3H (μ + ∫₀^∞ q(μs) e^{-s} ds)`. -/
theorem outward_zero (h : IsGreyEquilibrium H S) (hH : H ≠ 0) (hq : IsHopfFunction 1 q)
    (hμ : μ ∈ Icc (0 : ℝ) 1) : outward S 0 μ = 3 * H * (μ + outward q 0 μ) := by
  obtain ⟨M, hM⟩ := hq.sourceGrowth
  have e : outward S 0 μ = outward (fun t => 3 * H * (t + q t)) 0 μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    dsimp only
    rw [h.eq_hopf hH hq (by rw [zero_add]; exact mul_nonneg hμ.1 hs.le)]
  rw [e, outward_const_mul, outward_add sourceGrowth_id hM le_rfl hμ, outward_id,
    zero_add]

/-- **At the limb**, `μ → 0`, the emergent intensity tends to `√3 H`. -/
theorem tendsto_outward_limb (h : IsGreyEquilibrium H S) (hH : H ≠ 0) :
    Tendsto (outward S 0) (𝓝[>] 0) (𝓝 (√3 * H)) := by
  obtain ⟨q, hq, -⟩ := exists_isHopfFunction
  obtain ⟨M, hM⟩ := hq.sourceGrowth
  have h0 : outward q 0 0 = q 0 := by
    simp only [outward, zero_mul, add_zero]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hc : Tendsto (outward q 0) (𝓝[Ioc 0 1] 0) (𝓝 (q 0)) := by
    rw [← h0]
    exact (continuousOn_outward hM le_rfl 0 (left_mem_Icc.2 zero_le_one)).mono_left
      (nhdsWithin_mono _ Ioc_subset_Icc_self)
  rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at hc
  have h1 := ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).add hc).const_mul
    (3 * H)
  have e : 3 * H * (0 + q 0) = √3 * H := by
    have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    rw [zero_add, hq.apply_zero]
    have : √3 ≠ 0 := by positivity
    field_simp
    linear_combination -h3
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with μ hμ
  rw [h.outward_zero hH hq (Ioc_subset_Icc_self hμ), id]

/-- **Darkening towards the limb**: the intensity at the edge of the disc is between `0.28` and
`0.39` of that at its centre. -/
theorem limb_ratio (h : IsGreyEquilibrium H S) (hH : 0 < H) :
    0.28 < √3 * H / outward S 0 1 ∧ √3 * H / outward S 0 1 < 0.39 := by
  obtain ⟨q, hq, hmem⟩ := exists_isHopfFunction
  obtain ⟨M, hM⟩ := hq.sourceGrowth
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hbound : outward q 0 1 ∈ Icc (1 / 2 : ℝ) 1 := by
    have hi := integrableOn_outward hM le_rfl h1m
    have hc : ∀ c : ℝ, ∫ s in Ioi (0 : ℝ), c * exp (-s) = c := fun c => by
      rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    constructor
    · rw [← hc (1 / 2)]
      exact setIntegral_mono_on ((integrableOn_exp_neg_Ioi 0).const_mul _) hi measurableSet_Ioi
        fun s _ => mul_le_mul_of_nonneg_right (hmem _).1 (exp_pos _).le
    · refine le_of_le_of_eq ?_ (hc 1)
      exact setIntegral_mono_on hi ((integrableOn_exp_neg_Ioi 0).const_mul _) measurableSet_Ioi
        fun s _ => mul_le_mul_of_nonneg_right (hmem _).2 (exp_pos _).le
  rw [h.outward_zero hH.ne' hq h1m]
  set a := outward q 0 1
  have h1 : (1.732 : ℝ) < √3 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have h2 : √3 < 1.7321 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  have ha : 0 < 3 * (1 + a) := by linarith [hbound.1]
  have e : √3 * H / (3 * H * (1 + a)) = √3 / (3 * (1 + a)) := by
    have := hH.ne'
    field_simp
  rw [e, lt_div_iff₀ ha, div_lt_iff₀ ha]
  obtain ⟨l, u⟩ := hbound
  constructor <;> norm_num <;> linarith

end IsGreyEquilibrium

end PhysicsMath.Astrophysics.RadiativeTransfer
