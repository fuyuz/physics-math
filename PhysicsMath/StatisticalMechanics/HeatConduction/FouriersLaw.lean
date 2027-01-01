module

public import PhysicsMath.Mathematics.WindowAverage
public import PhysicsMath.StatisticalMechanics.HeatConduction.RiederLebowitzLieb
public import PhysicsMath.StatisticalMechanics.HeatConduction.SmallCorrelations

/-!
# Fourier's law for a harmonic chain with reversals of velocities

A harmonic chain of `N` particles between two baths at temperatures `0 < T_R ≤ T_L`, whose
velocities are reversed at random times with rate `λ > 0`, and for every `N ≥ 2` a solution of the
equations of its second moments. As `N → ∞`

* the current `J_N` times the length tends to `(k/4λ)(T_L - T_R)`: **Fourier's law**, with
  conductivity `k/(4λ)`;
* the profile of the temperature is **linear**: `⟨p_x²⟩ → T_L + u (T_R - T_L)` for `x/N → u`.

Without the reversals the current of the same chain does not tend to `0` and the profile is flat
(`RiederLebowitzLieb.lean`). The proof does not compute the correlations: it uses that they vary
slowly (`SmallCorrelations.lean`) and that their sums grow at most like `√M`.

## Physical assumptions
As in `Basic.lean`; `λ > 0` and `T_R > 0`.

## Main results
- `BathsAtEnds.tendsto_current_zero`, `BathsAtEnds.tendsto_mul_current`
- `BathsAtEnds.tendsto_temperature`
- `BathsAtEnds.reversals_change_conduction`

## Not covered
Fourier's law is not proved for any chain with deterministic dynamics and nonlinear forces in the
bulk: that is an open problem, and the results known assume more, such as noise in the bulk or
weak coupling. Also not covered: the process itself (existence and uniqueness of its stationary
measure with reversals, and convergence to it), the fluctuations of the current, disordered
chains.

## References
- C. Bernardin, S. Olla, *Fourier's law for a microscopic model of heat conduction*, J. Stat.
  Phys. **121**, 271 (2005)
- A. Dhar, K. Venkateshan, J. L. Lebowitz, *Heat conduction in disordered harmonic lattices with
  energy-conserving noise*, Phys. Rev. E **83**, 021108 (2011)
- S. Lepri, R. Livi, A. Politi, *Thermal conduction in classical low-dimensional lattices*, Phys.
  Rep. **377**, 1 (2003)
-/

@[expose] public section

open Matrix Finset Filter Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.HeatConduction

namespace BathsAtEnds

variable {P : BathsAtEnds}

/-- The same baths and springs without reversals of velocities. -/
def withoutReversals (P : BathsAtEnds) : BathsAtEnds := { P with rate := 0, rate_nonneg := le_rfl }

section Window

variable {N : ℕ} {C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
  (h : (P.chain N).IsStationaryMoments C) (hc : 0 < P.cold) (hT : P.cold ≤ P.hot)
  (hl : 0 < P.rate) (hN : 2 ≤ N)
include h hc hT hl hN

omit h hc hT hN in
private theorem window_bound {M : ℕ} (hM : 0 < M) {g : ℕ → ℝ} {S : ℝ}
    (hg : ∀ j, j + 1 < M → |g (j + 1) - g j| ≤ P.slope ((P.chain N).current C 1))
    (hS : ∑ j ∈ range M, g j = S) (hb : |S| ≤ P.hot * √M / P.stiffness) :
    |g 0| ≤ P.hot / P.stiffness / √M + M * P.slope ((P.chain N).current C 1) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hs : 0 ≤ P.slope ((P.chain N).current C 1) :=
    div_nonneg (mul_nonneg (add_nonneg zero_le_two (div_nonneg
      (add_nonneg P.friction_pos.le (mul_nonneg zero_le_two hl.le)) (sqrt_nonneg _)))
      (sqrt_nonneg _)) P.stiffness_pos.le
  refine (abs_zero_le_abs_sum_div_add hM hs hg).trans (add_le_add ?_ le_rfl)
  rw [hS, div_le_iff₀ hM']
  refine hb.trans_eq ?_
  have hr : √(M : ℝ) ≠ 0 := (sqrt_pos.2 hM').ne'
  have hk := P.stiffness_pos.ne'
  field_simp
  rw [sq_sqrt hM'.le]

/-- The correlation of neighbouring bonds is small if there are `M` sites to the right of them. -/
theorem abs_bondBond_succ_le {a M : ℕ} (hM : 0 < M) (haM : a + M ≤ N) :
    |bondBond C a (a + 1)|
      ≤ P.hot / P.stiffness / √M + M * P.slope ((P.chain N).current C 1) := by
  refine window_bound hl hM (g := fun j => bondBond C a (a + 1 + j))
    (S := corr C (bondObs N a) (posObs N (a + 1 + M) - posObs N (a + 1))) (fun j hj => ?_) ?_
    (abs_sum_bondBond_le h hc hT (by omega) (by omega))
  · exact abs_bondBond_sub_le h hc hT hl hN (a := a) (x := a + 1 + (j + 1)) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · have := sum_range_sub (fun j => posObs N (a + 1 + j)) M
    rw [add_zero] at this
    rw [← this, corr, mulVec_sum, dotProduct_sum]
    rfl

/-- The same at the right end of the chain, with the sites to the left. -/
theorem abs_bondBond_last_le {M : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    |bondBond C N (N - 1)|
      ≤ P.hot / P.stiffness / √M + M * P.slope ((P.chain N).current C 1) := by
  refine window_bound hl hM (g := fun j => bondBond C N (N - 1 - j))
    (S := corr C (bondObs N N) (posObs N (N - M + M) - posObs N (N - M))) (fun j hj => ?_) ?_
    (abs_sum_bondBond_le h hc hT le_rfl (by omega))
  · rw [abs_sub_comm, show N - 1 - (j + 1) = N - 1 - j - 1 by omega]
    exact abs_bondBond_sub_le h hc hT hl hN (a := N) (x := N - 1 - j) le_rfl (by omega)
      (by omega) (by omega) (by omega)
  · have := sum_range_sub' (fun j => posObs N (N - j)) M
    rw [Nat.sub_zero] at this
    rw [Nat.sub_add_cancel hMN, ← this, corr, mulVec_sum, dotProduct_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    change bondBond C N (N - 1 - j) = _
    rw [bondBond, bondObs, bondObs, show N - 1 - j + 1 = N - j by omega,
      show N - 1 - j = N - (j + 1) by omega]
    rfl

end Window

section Ends

variable {N : ℕ} {C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
  (h : (P.chain N).IsStationaryMoments C) (hN : 2 ≤ N)
include h hN

/-- `k ⟨q₁²⟩ = ⟨p₁²⟩ + k ⟨r₀ r₁⟩`. -/
theorem stiffness_mul_bondBond_zero :
    P.stiffness * bondBond C 0 0 = velVel C 1 1 + P.stiffness * bondBond C 0 1 := by
  have e := h.velVel_add 1 (b := 1) le_rfl (by omega)
  have hk : (P.chain N).stiffness = P.stiffness := rfl
  rw [h.posVel_self, mul_zero, sub_zero, hk] at e
  have e0 : posPos C 1 (1 - 1) = 0 := by simp [posPos]
  have e1 : posPos C 0 1 = 0 := by simp [posPos]
  have e2 : posPos C 0 (0 + 1) = 0 := e1
  have e3 : posPos C 0 0 = 0 := by simp [posPos]
  have e4 : posPos C (0 + 1) 0 = 0 := by simp [posPos]
  have e5 : posPos C 0 (1 + 1) = 0 := by simp [posPos]
  rw [bondBond_eq, bondBond_eq, e2, e3, e4, e5]
  rw [e0] at e
  simp only [zero_add, Nat.reduceAdd] at e ⊢
  linear_combination -e

/-- `k ⟨q_N²⟩ = ⟨p_N²⟩ + k ⟨r_N r_{N-1}⟩`. -/
theorem stiffness_mul_bondBond_length :
    P.stiffness * bondBond C N N = velVel C N N + P.stiffness * bondBond C N (N - 1) := by
  have e := h.velVel_add N (b := N) (by omega) le_rfl
  have hk : (P.chain N).stiffness = P.stiffness := rfl
  rw [h.posVel_self, mul_zero, sub_zero, hk] at e
  have z : ∀ a, posPos C (N + 1) a = 0 ∧ posPos C a (N + 1) = 0 := fun a => by
    simp [posPos, posObs_of_lt (Nat.lt_succ_self N)]
  rw [(z N).2] at e
  simp only [bondBond_eq, (z _).1, (z _).2, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  linear_combination -e

omit hN in
/-- The temperature of an inner particle in terms of the correlations of the bonds. -/
theorem velVel_self_eq {x : ℕ} (hx : 2 ≤ x) (hxN : x < N) :
    velVel C x x = P.stiffness * bondBond C 0 0
      - (P.chain N).current C 1 / P.stiffness * (P.friction + 4 * P.rate * ((x : ℝ) - 1))
      - P.stiffness * bondBond C (x - 1) x := by
  have hk : (P.chain N).stiffness = P.stiffness := rfl
  have hr : (P.chain N).rate = P.rate := rfl
  have hk0 := P.stiffness_pos.ne'
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hf : wall (P.chain N).friction (y + 1) = 0 := by
    rw [P.wall_friction (by omega) hxN.le, ite_eq_right (by omega)]
  have e1 := h.velVel_add (y + 1) (b := y + 1) (by omega) hxN.le
  have e0 := h.velVel_add y (b := y + 1) (by omega) hxN.le
  rw [hf, zero_add, hk, hr, h.posVel_self, mul_zero, sub_zero, Nat.add_sub_cancel] at e1
  rw [hf, zero_add, hk, hr, Nat.add_sub_cancel] at e0
  have hJ : (P.chain N).current C y = (P.chain N).current C 1 :=
    current_eq h (by omega) (by omega)
  rw [Chain.current, bondVel_eq, h.posVel_self, zero_sub, hk] at hJ
  have hF := flux_eq h (x := y) (by omega) (by omega)
  rw [flux] at hF
  have hp : posVel C y (y + 1) = (P.chain N).current C 1 / P.stiffness := by
    rw [← hJ]
    field_simp
  rw [bondBond_eq C y y] at hF
  rw [bondBond_eq C y (y + 1)]
  rw [hp] at e0
  push_cast
  rw [add_sub_cancel_right]
  linear_combination e1 - e0 + hF

end Ends

section Limit

variable {C : (N : ℕ) → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
  (h : ∀ N, 2 ≤ N → (P.chain N).IsStationaryMoments (C N))
  (hc : 0 < P.cold) (hT : P.cold ≤ P.hot) (hl : 0 < P.rate)
include h hT hl

/-- With reversals the current vanishes as the chain gets long. -/
theorem tendsto_current_zero :
    Tendsto (fun N => (P.chain N).current (C N) 1) atTop (𝓝 0) := by
  have hden : Tendsto (fun N : ℕ => 4 * P.rate * ((N : ℝ) - 1) + 2 * P.friction) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := -1))).const_mul_atTop
        (mul_pos four_pos hl))
  refine squeeze_zero' ?_ ?_
    ((tendsto_const_nhds (x := P.stiffness * (P.hot - P.cold))).div_atTop hden)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact current_nonneg (h N hN) hN hT
  · filter_upwards [eventually_ge_atTop 2] with N hN
    refine (current_le (h N hN) hN hT).trans ?_
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    refine div_le_div_of_nonneg_right (mul_le_of_le_one_right
      (mul_nonneg P.stiffness_pos.le (sub_nonneg.2 hT))
      (sub_le_self _ (one_div_nonneg.2 (by positivity)))) (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hl.le) (sub_nonneg.2 hN1))
        (mul_nonneg zero_le_two P.friction_pos.le))

private theorem tendsto_slope :
    Tendsto (fun N => P.slope ((P.chain N).current (C N) 1)) atTop (𝓝 0) := by
  have hs : Continuous P.slope := by
    unfold slope
    fun_prop
  have h0 : P.slope 0 = 0 := by simp [slope]
  rw [← h0]
  exact (hs.tendsto 0).comp (tendsto_current_zero h hT hl)

private theorem tendsto_zero_of_window {x : ℕ → ℝ}
    (hx : ∀ M : ℕ, 0 < M → ∀ᶠ N in atTop, |x N| ≤ P.hot / P.stiffness / √M
      + M * P.slope ((P.chain N).current (C N) 1)) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : Tendsto (fun M : ℕ => P.hot / P.stiffness / √M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨M, hM1, hM⟩ :=
    ((h1.eventually_lt_const (half_pos hε)).and (eventually_gt_atTop 0)).exists
  have h2 := (tendsto_slope h hT hl).const_mul (M : ℝ)
  rw [mul_zero] at h2
  filter_upwards [hx M hM, h2.eventually_lt_const (half_pos hε)] with N hN hN'
  rw [dist_zero_right, norm_eq_abs]
  linarith

include hc

/-- The correlation of neighbouring bonds far from the right end vanishes. -/
theorem tendsto_bondBond_succ {a : ℕ → ℕ} (ha : ∀ M, ∀ᶠ N in atTop, a N + M ≤ N) :
    Tendsto (fun N => bondBond (C N) (a N) (a N + 1)) atTop (𝓝 0) := by
  refine tendsto_zero_of_window h hT hl fun M hM => ?_
  filter_upwards [ha M, eventually_ge_atTop 2] with N haN hN
  exact abs_bondBond_succ_le (h N hN) hc hT hl hN hM haN

private theorem tendsto_bondBond_last :
    Tendsto (fun N => bondBond (C N) N (N - 1)) atTop (𝓝 0) := by
  refine tendsto_zero_of_window h hT hl fun M hM => ?_
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 2] with N hMN hN
  exact abs_bondBond_last_le (h N hN) hc hT hl hN hM hMN

private theorem tendsto_stiffness_mul_bondBond_zero :
    Tendsto (fun N => P.stiffness * bondBond (C N) 0 0) atTop (𝓝 P.hot) := by
  have h1 := ((tendsto_current_zero h hT hl).div_const P.friction).const_sub P.hot
  have h2 := (tendsto_bondBond_succ h hc hT hl (a := fun _ => 0) fun M =>
    (eventually_ge_atTop M).mono fun N hN => by omega).const_mul P.stiffness
  have h3 := h1.add h2
  rw [zero_div, sub_zero, mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hγ := P.friction_pos.ne'
  rw [stiffness_mul_bondBond_zero (h N hN) hN, current_eq_hot (h N hN) hN, zero_add]
  field_simp
  ring

/-- **Fourier's law**: `N J_N → (k/4λ)(T_L - T_R)`. -/
theorem tendsto_mul_current :
    Tendsto (fun N : ℕ => (N : ℝ) * (P.chain N).current (C N) 1) atTop
      (𝓝 (P.stiffness / (4 * P.rate) * (P.hot - P.cold))) := by
  have hk := P.stiffness_pos.ne'
  have hγ := P.friction_pos.ne'
  -- the temperature of the last particle and the difference of the displacements
  have hlast : Tendsto (fun N => P.stiffness * bondBond (C N) N N) atTop (𝓝 P.cold) := by
    have h1 := ((tendsto_current_zero h hT hl).div_const P.friction).const_add P.cold
    have h2 := (tendsto_bondBond_last h hc hT hl).const_mul P.stiffness
    have h3 := h1.add h2
    rw [zero_div, add_zero, mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [stiffness_mul_bondBond_length (h N hN) hN, current_eq_cold (h N hN) hN]
    field_simp
    ring
  have hnum := ((tendsto_stiffness_mul_bondBond_zero h hc hT hl).sub hlast).const_mul P.stiffness
  have hden : Tendsto (fun N : ℕ => (4 * P.rate + (2 * P.friction - 4 * P.rate) / N)⁻¹) atTop
      (𝓝 (4 * P.rate)⁻¹) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (2 * P.friction - 4 * P.rate)).const_add
      (4 * P.rate)
    rw [add_zero] at this
    exact this.inv₀ (mul_pos four_pos hl).ne'
  have hprod := hnum.mul hden
  rw [show P.stiffness * (P.hot - P.cold) * (4 * P.rate)⁻¹
    = P.stiffness / (4 * P.rate) * (P.hot - P.cold) by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpos : 0 < 4 * P.rate * ((N : ℝ) - 1) + 2 * P.friction :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) hl.le) (sub_nonneg.2 hN1))
      (mul_pos zero_lt_two P.friction_pos)
  have e := current_mul (h N hN) hN
  rw [show P.stiffness * (P.stiffness * bondBond (C N) 0 0 - P.stiffness * bondBond (C N) N N)
    = P.stiffness ^ 2 * (bondBond (C N) 0 0 - bondBond (C N) N N) by ring, ← e,
    show 4 * P.rate + (2 * P.friction - 4 * P.rate) / N
      = (4 * P.rate * ((N : ℝ) - 1) + 2 * P.friction) / N by field_simp; ring, inv_div]
  have := hpos.ne'
  field_simp

/-- **The profile of the temperature is linear**: `⟨p_x²⟩ → T_L + u (T_R - T_L)` for
`x/N → u`. -/
theorem tendsto_temperature {x : ℕ → ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hx : Tendsto (fun N : ℕ => (x N : ℝ) / N) atTop (𝓝 u)) :
    Tendsto (fun N => velVel (C N) (x N) (x N)) atTop
      (𝓝 (P.hot + u * (P.cold - P.hot))) := by
  have hk := P.stiffness_pos.ne'
  have hl0 := hl.ne'
  have hinf : Tendsto (fun N : ℕ => (x N : ℝ)) atTop atTop := by
    refine (tendsto_natCast_atTop_atTop.atTop_mul_pos hu0 hx).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')
  have hroom : ∀ M : ℕ, ∀ᶠ N in atTop, x N + M ≤ N := fun M => by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).add hx
    rw [zero_add] at h1
    filter_upwards [h1.eventually_lt_const hu1, eventually_gt_atTop 0] with N hN hN0
    rw [← add_div, div_lt_one (Nat.cast_pos.2 hN0)] at hN
    rw [add_comm]
    exact_mod_cast hN.le
  have hx2 : ∀ᶠ N in atTop, 2 ≤ x N :=
    (hinf.eventually_ge_atTop 2).mono fun N hN => by exact_mod_cast hN
  have hbond : Tendsto (fun N => bondBond (C N) (x N - 1) (x N)) atTop (𝓝 0) := by
    have := tendsto_bondBond_succ h hc hT hl (a := fun N => x N - 1) fun M => by
      filter_upwards [hroom M] with N hN
      omega
    refine this.congr' ?_
    filter_upwards [hx2] with N hN
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x N)]
  have hJ := tendsto_current_zero h hT hl
  have hNJ := tendsto_mul_current h hc hT hl
  have hlim := ((tendsto_stiffness_mul_bondBond_zero h hc hT hl).sub
    ((hJ.const_mul ((P.friction - 4 * P.rate) / P.stiffness)).add
      ((hNJ.mul hx).const_mul (4 * P.rate / P.stiffness)))).sub (hbond.const_mul P.stiffness)
  rw [show P.hot - ((P.friction - 4 * P.rate) / P.stiffness * 0 + 4 * P.rate / P.stiffness
      * (P.stiffness / (4 * P.rate) * (P.hot - P.cold) * u)) - P.stiffness * 0
    = P.hot + u * (P.cold - P.hot) by field_simp; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hx2, hroom 1, eventually_ge_atTop 2] with N h2 h1 hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [velVel_self_eq (h N hN) h2 (by omega)]
  field_simp
  ring

omit hc in
/-- **The reversals change the law of conduction**: with them the current of a long chain vanishes,
without them it stays above the current of the chain of two particles, which is positive. -/
theorem reversals_change_conduction (hlt : P.cold < P.hot)
    {C₀ : (N : ℕ) → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (h₀ : ∀ N, 2 ≤ N → (P.withoutReversals.chain N).IsStationaryMoments (C₀ N)) :
    Tendsto (fun N => (P.chain N).current (C N) 1) atTop (𝓝 0) ∧
      0 < (P.withoutReversals.chain 2).current (C₀ 2) 1 ∧
      ∀ N, 2 ≤ N → (P.withoutReversals.chain 2).current (C₀ 2) 1
        ≤ (P.withoutReversals.chain N).current (C₀ N) 1 :=
  ⟨tendsto_current_zero h hT hl, current_pos (h₀ 2 le_rfl) le_rfl hlt,
    fun N hN => current_two_le (P := P.withoutReversals) rfl hlt hN (h₀ 2 le_rfl) (h₀ N hN)⟩

end Limit

end BathsAtEnds

end PhysicsMath.StatisticalMechanics.HeatConduction
