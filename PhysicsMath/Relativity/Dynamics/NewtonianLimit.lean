module

public import PhysicsMath.Relativity.Dynamics.Kinematics

/-!
# The Newtonian limit

For velocities small compared with the speed of light, the kinetic energy `γ m c² - m c²` and the
momentum `γ m v` become the Newtonian `m‖v‖²/2` and `m v`. The errors are of relative order
`‖v‖²/c²`, with explicit bounds that hold for every `‖v‖ < c`.

## Main results
- `kineticEnergy_sub_newtonian_nonneg`, `kineticEnergy_sub_newtonian_le`:
  `0 ≤ γ m c² - m c² - m‖v‖²/2 ≤ γ m ‖v‖⁴/c²`
- `norm_relativisticMomentum_sub_le`: `‖γ m v - m v‖ ≤ γ m ‖v‖³/c²`
- `tendsto_kineticEnergy`, `tendsto_relativisticMomentum`: the limits `c → ∞` for fixed `v`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §9
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Relativity.Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m c : ℝ} {v : E}

omit [InnerProductSpace ℝ E] in
/-- With `r = √(1 - ‖v‖²/c²)`: `0 < r ≤ 1`, `γ = 1/r` and `‖v‖² = c² (1 - r²)`. -/
private theorem exists_sqrt (hv : ‖v‖ < c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ gamma c v = 1 / r ∧ ‖v‖ ^ 2 = c ^ 2 * (1 - r ^ 2) := by
  have hc : 0 < c := (norm_nonneg _).trans_lt hv
  have h := one_sub_sq_div_pos hv
  refine ⟨√(1 - ‖v‖ ^ 2 / c ^ 2), Real.sqrt_pos.2 h, ?_, gamma_eq c v, ?_⟩
  · exact Real.sqrt_le_one.2 (sub_le_self 1 (by positivity))
  · rw [Real.sq_sqrt h.le]
    field_simp
    ring

omit [InnerProductSpace ℝ E] in
/-- The relativistic kinetic energy is at least the Newtonian one. -/
theorem kineticEnergy_sub_newtonian_nonneg (hm : 0 ≤ m) (hv : ‖v‖ < c) :
    0 ≤ gamma c v * m * c ^ 2 - m * c ^ 2 - m * ‖v‖ ^ 2 / 2 := by
  have hc : 0 < c := (norm_nonneg _).trans_lt hv
  obtain ⟨r, hr0, hr1, hγ, hn⟩ := exists_sqrt hv
  have h : gamma c v * m * c ^ 2 - m * c ^ 2 - m * ‖v‖ ^ 2 / 2
      = m * c ^ 2 * ((1 - r) ^ 2 * (r + 2) / (2 * r)) := by
    rw [hγ, hn]
    field_simp
    ring
  rw [h]
  positivity

omit [InnerProductSpace ℝ E] in
/-- **Error bound for the kinetic energy**: it differs from `m‖v‖²/2` by at most `γ m ‖v‖⁴/c²`. -/
theorem kineticEnergy_sub_newtonian_le (hm : 0 ≤ m) (hv : ‖v‖ < c) :
    gamma c v * m * c ^ 2 - m * c ^ 2 - m * ‖v‖ ^ 2 / 2
      ≤ gamma c v * m * ‖v‖ ^ 4 / c ^ 2 := by
  obtain ⟨r, hr0, hr1, hγ, hn⟩ := exists_sqrt hv
  have h : gamma c v * m * ‖v‖ ^ 4 / c ^ 2
      - (gamma c v * m * c ^ 2 - m * c ^ 2 - m * ‖v‖ ^ 2 / 2)
      = m * c ^ 2 * ((1 - r) ^ 2 * (2 * (1 + r) ^ 2 - (r + 2)) / (2 * r)) := by
    rw [show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, hγ, hn]
    field_simp
    ring
  have h2 : 0 ≤ 2 * (1 + r) ^ 2 - (r + 2) := by nlinarith
  rw [← sub_nonneg, h]
  positivity

/-- **Error bound for the momentum**: `γ m v` differs from `m v` by at most `γ m ‖v‖³/c²`. -/
theorem norm_relativisticMomentum_sub_le (hm : 0 ≤ m) (hv : ‖v‖ < c) :
    ‖relativisticMomentum m c v - m • v‖ ≤ gamma c v * m * ‖v‖ ^ 3 / c ^ 2 := by
  have hc : 0 < c := (norm_nonneg _).trans_lt hv
  obtain ⟨r, hr0, hr1, hγ, hn⟩ := exists_sqrt hv
  have h1 : 1 ≤ gamma c v := by
    rw [hγ, le_div_iff₀ hr0, one_mul]
    exact hr1
  have h2 : gamma c v - 1 ≤ gamma c v * (‖v‖ ^ 2 / c ^ 2) := by
    have h : gamma c v * (‖v‖ ^ 2 / c ^ 2) - (gamma c v - 1) = (1 - r) := by
      rw [hγ, hn]
      field_simp
      ring
    linarith
  have h3 : relativisticMomentum m c v - m • v = (gamma c v - 1) • m • v := by
    rw [relativisticMomentum, mul_smul, sub_smul, one_smul]
  rw [h3, norm_smul, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.2 h1), Real.norm_of_nonneg hm]
  calc (gamma c v - 1) * (m * ‖v‖)
      ≤ gamma c v * (‖v‖ ^ 2 / c ^ 2) * (m * ‖v‖) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = gamma c v * m * ‖v‖ ^ 3 / c ^ 2 := by ring

omit [InnerProductSpace ℝ E] in
/-- For a fixed velocity, `γ → 1` as `c → ∞`. -/
theorem tendsto_gamma (v : E) : Tendsto (fun c => gamma c v) atTop (𝓝 1) := by
  have h : Tendsto (fun c : ℝ => 1 - ‖v‖ ^ 2 / c ^ 2) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  rw [sub_zero] at h
  have := tendsto_const_nhds (x := (1 : ℝ)).div h.sqrt (by simp)
  simp only [Real.sqrt_one, div_one] at this
  simpa only [gamma_eq, Pi.div_def] using this

omit [InnerProductSpace ℝ E] in
/-- The bound `γ k / c²` tends to zero. -/
private theorem tendsto_bound (m k : ℝ) (v : E) :
    Tendsto (fun c => gamma c v * m * k / c ^ 2) atTop (𝓝 0) :=
  (((tendsto_gamma v).mul_const m).mul_const k).div_atTop (tendsto_pow_atTop two_ne_zero)

omit [InnerProductSpace ℝ E] in
/-- **Newtonian limit of the energy**: `γ m c² - m c² → m‖v‖²/2` as `c → ∞`. -/
theorem tendsto_kineticEnergy (m : ℝ) (v : E) :
    Tendsto (fun c => gamma c v * m * c ^ 2 - m * c ^ 2 - m * ‖v‖ ^ 2 / 2) atTop (𝓝 0) := by
  have h : Tendsto (fun c => gamma c v * 1 * c ^ 2 - 1 * c ^ 2 - 1 * ‖v‖ ^ 2 / 2) atTop
      (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_bound 1 (‖v‖ ^ 4) v)
    all_goals
      filter_upwards [eventually_gt_atTop ‖v‖] with c hv
    · exact kineticEnergy_sub_newtonian_nonneg zero_le_one hv
    · exact kineticEnergy_sub_newtonian_le zero_le_one hv
  have hm := h.const_mul m
  rw [mul_zero] at hm
  exact hm.congr fun c => by ring

/-- **Newtonian limit of the momentum**: `γ m v → m v` as `c → ∞`. -/
theorem tendsto_relativisticMomentum (m : ℝ) (v : E) :
    Tendsto (fun c => relativisticMomentum m c v - m • v) atTop (𝓝 0) := by
  have h : Tendsto (fun c => relativisticMomentum 1 c v - (1 : ℝ) • v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_bound 1 (‖v‖ ^ 3) v)
    filter_upwards [eventually_gt_atTop ‖v‖] with c hv
    exact norm_relativisticMomentum_sub_le zero_le_one hv
  have hm := h.const_smul m
  rw [smul_zero] at hm
  refine hm.congr fun c => ?_
  simp only [relativisticMomentum, smul_sub, smul_smul, one_smul, mul_one, mul_comm m]

end PhysicsMath.Relativity.Dynamics
