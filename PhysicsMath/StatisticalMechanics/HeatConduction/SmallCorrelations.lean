module

public import PhysicsMath.Mathematics.InverseCorrelation
public import PhysicsMath.StatisticalMechanics.HeatConduction.BathsAtEnds

/-!
# With reversals the velocities are only weakly correlated

A harmonic chain of `N ≥ 2` particles between two baths at temperatures `0 < T_R ≤ T_L`, with
reversals of the velocities at rate `λ > 0`, and a solution `C` of the equations of its second
moments. With `cᵢ = ⟨pᵢ²⟩ (C⁻¹)_{pᵢpᵢ} ≥ 1`, the trace of `C⁻¹ (A C + C Aᵀ + D)` gives
`4λ ∑ᵢ (cᵢ - 1) ≤ 2J/T_R`: since the current `J` is of order `1/N`, each velocity is, up to an
error of order `√J`, uncorrelated with every other coordinate. Through the equations of the
second moments this makes the correlations of a bond `rₐ` with the bonds far from the boundary
vary slowly in space.

## Physical assumptions
As in `Basic.lean`; `λ > 0` and `T_R > 0`.

## Main results
- `BathsAtEnds.inv_apply_le`, `BathsAtEnds.mul_inv_apply_sub_one_le`
- `BathsAtEnds.sq_corr_velObs_le`
- `BathsAtEnds.abs_bondBond_sub_le`, `BathsAtEnds.abs_sum_bondBond_le`

## References
- C. Bernardin, S. Olla, *Fourier's law for a microscopic model of heat conduction*, J. Stat.
  Phys. **121**, 271 (2005)
- A. Dhar, K. Venkateshan, J. L. Lebowitz, *Heat conduction in disordered harmonic lattices with
  energy-conserving noise*, Phys. Rev. E **83**, 021108 (2011)
-/

@[expose] public section

open Matrix Finset Real PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.HeatConduction

namespace BathsAtEnds

variable {P : BathsAtEnds} {N : ℕ} {C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
  (h : (P.chain N).IsStationaryMoments C) (hc : 0 < P.cold) (hT : P.cold ≤ P.hot)
include h hc hT

omit h hc in
private theorem cold_le_temperature :
    ∀ i, 0 < (P.chain N).friction i → P.cold ≤ (P.chain N).temperature i :=
  fun i _ => (P.temperature_mem hT i).1

omit h hc in
private theorem temperature_le_hot :
    ∀ i, 0 < (P.chain N).friction i → (P.chain N).temperature i ≤ P.hot :=
  fun i _ => (P.temperature_mem hT i).2

theorem posDef : C.PosDef :=
  h.posDef P.hasFirstBath hc (cold_le_temperature hT)

/-- No diagonal entry of `C⁻¹` at a velocity exceeds `1/T_R`. -/
theorem inv_apply_le (i : Fin N) : C⁻¹ (.inr i) (.inr i) ≤ 1 / P.cold := by
  have hC := posDef h hc hT
  have hdet : IsUnit C.det := (isUnit_iff_isUnit_det _).1 hC.isUnit
  have hs : 0 < C⁻¹ (.inr i) (.inr i) := hC.inv.diag_pos
  set g : PhaseSpace N := C⁻¹ *ᵥ Pi.single (.inr i) 1 with hg
  have hgi : g (.inr i) = C⁻¹ (.inr i) (.inr i) := by rw [hg, mulVec_single_one, col_apply]
  have h1 : corr C g g = C⁻¹ (.inr i) (.inr i) := by
    rw [corr, hg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, dotProduct_single_one, ← hg,
      hgi]
  have h2 : C⁻¹ (.inr i) (.inr i) ^ 2
      ≤ corr (equilibriumMoments N P.stiffness) g g := by
    have hq := (posDef_equilibriumMoments (N := N) P.stiffness_pos).posSemidef
      |>.dotProduct_mulVec_nonneg (Sum.elim (g ∘ Sum.inl) 0)
    have hsplit : corr (equilibriumMoments N P.stiffness) g g
        = Sum.elim (g ∘ Sum.inl) 0 ⬝ᵥ equilibriumMoments N P.stiffness
            *ᵥ Sum.elim (g ∘ Sum.inl) 0
          + (g ∘ Sum.inr) ⬝ᵥ (g ∘ Sum.inr) := by
      conv_lhs => rw [corr, ← Sum.elim_comp_inl_inr g]
      simp only [equilibriumMoments, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
        Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, mulVec_zero, add_zero, zero_add,
        one_mulVec, zero_dotProduct]
    rw [star_trivial] at hq
    have h3 : g (.inr i) * g (.inr i) ≤ (g ∘ Sum.inr) ⬝ᵥ (g ∘ Sum.inr) :=
      single_le_sum (f := fun j => g (.inr j) * g (.inr j)) (fun j _ => mul_self_nonneg _)
        (mem_univ i)
    rw [hgi, ← sq] at h3
    rw [hsplit]
    exact h3.trans (le_add_of_nonneg_left hq)
  have h3 := h.le_corr_self P.hasFirstBath (cold_le_temperature hT) g
  rw [h1] at h3
  have h4 : P.cold * C⁻¹ (.inr i) (.inr i) ^ 2 ≤ C⁻¹ (.inr i) (.inr i) :=
    (mul_le_mul_of_nonneg_left h2 hc.le).trans h3
  rw [le_div_iff₀ hc]
  refine le_of_mul_le_mul_right ?_ hs
  linear_combination h4

/-- `⟨pₐ²⟩ ≤ T_L`, also for a wall. -/
theorem velVel_self_le (a : ℕ) : velVel C a a ≤ P.hot := by
  by_cases ha : 1 ≤ a ∧ a ≤ N
  · exact (h.velVel_self_mem_Icc P.hasFirstBath (cold_le_temperature hT)
      (temperature_le_hot hT) ha.1 ha.2).2
  · rw [velVel, velObs_eq_zero ha, corr_zero_left]
    exact hc.le.trans hT

variable (hl : 0 < P.rate) (hN : 2 ≤ N)
include hl hN

/-- The correlations of each velocity with the other coordinates are small when the current is:
`cᵢ - 1 ≤ J/(2λ T_R)`. -/
theorem mul_inv_apply_sub_one_le (i : Fin N) :
    C (.inr i) (.inr i) * C⁻¹ (.inr i) (.inr i) - 1
      ≤ (P.chain N).current C 1 / (2 * P.rate * P.cold) := by
  have hC := posDef h hc hT
  have hdet : IsUnit C.det := (isUnit_iff_isUnit_det _).1 hC.isUnit
  set J := (P.chain N).current C 1 with hJ
  set s : Fin N → ℝ := fun i => C⁻¹ (.inr i) (.inr i) with hs
  set y : Fin N → ℝ := fun i => C (.inr i) (.inr i) with hy
  have hJ0 : 0 ≤ J := current_nonneg h hN hT
  have hc1 : ∀ i, 1 ≤ y i * s i := fun i => one_le_apply_mul_inv_apply hC _
  have htrace := two_mul_trace_add_sum_inv_eq_zero (A := (P.chain N).momentMatrix)
    (d := Sum.elim 0 fun i => 2 * (P.chain N).friction i * (P.chain N).temperature i
      + 4 * P.rate * y i) hdet h.balance
  have htr : (P.chain N).momentMatrix.trace
      = -∑ i, ((P.chain N).friction i + 2 * P.rate) := by
    rw [Chain.momentMatrix, trace_fromBlocks, trace_zero, zero_add, trace_neg, trace_diagonal]
    rfl
  rw [htr, Fintype.sum_sum_type] at htrace
  simp only [Sum.elim_inl, Pi.zero_apply, mul_zero, sum_const_zero, zero_add,
    Sum.elim_inr] at htrace
  -- the contribution of each particle
  set last : Fin N := ⟨N - 1, by omega⟩ with hlast
  have hterm : ∀ i : Fin N, 4 * P.rate * (y i * s i - 1)
        - (if i = last then 2 * J / P.cold else 0)
      ≤ s i * (2 * (P.chain N).friction i * (P.chain N).temperature i + 4 * P.rate * y i)
        - 2 * ((P.chain N).friction i + 2 * P.rate) := by
    intro i
    have hsi : 0 < s i := hC.inv.diag_pos
    have key : 0 ≤ 2 * (P.chain N).friction i * ((P.chain N).temperature i * s i - 1)
        + (if i = last then 2 * J / P.cold else 0) := by
      have hf : (P.chain N).friction i
          = if i.val = 0 ∨ i.val + 1 = N then P.friction else 0 := rfl
      have hθ : (P.chain N).temperature i = if i.val = 0 then P.hot else P.cold := rfl
      by_cases h0 : i.val = 0
      · have hne : i ≠ last := fun e => by
          have := congrArg Fin.val e
          simp only [hlast] at this
          omega
        have hy1 : y i ≤ P.hot := by
          have := velVel_self_le h hc hT (i + 1)
          rwa [velVel_val] at this
        have h1 : 1 ≤ P.hot * s i :=
          (hc1 i).trans (mul_le_mul_of_nonneg_right hy1 hsi.le)
        rw [hf, hθ, ite_eq_left (Or.inl h0), ite_eq_left h0, ite_eq_right hne, add_zero]
        exact mul_nonneg (mul_nonneg zero_le_two P.friction_pos.le) (sub_nonneg.2 h1)
      by_cases hN1 : i.val + 1 = N
      · have he : i = last := Fin.ext (by simp only [hlast]; omega)
        have hJc : J = P.friction * (y i - P.cold) := by
          have := current_eq_cold h hN
          rw [show velVel C N N = y i by
            have e := velVel_val C i i
            rwa [hN1] at e] at this
          exact this
        have h1 : J * s i ≤ J / P.cold := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left (inv_apply_le h hc hT i) hJ0
        have h2 : 0 ≤ P.friction * (y i * s i - 1) :=
          mul_nonneg P.friction_pos.le (sub_nonneg.2 (hc1 i))
        rw [hf, hθ, ite_eq_left (Or.inr hN1), ite_eq_right h0, ite_eq_left he, mul_div_assoc]
        have e : P.friction * (P.cold * s i - 1)
            = P.friction * (y i * s i - 1) - J * s i := by
          rw [hJc]
          ring
        linear_combination 2 * h1 + 2 * h2 - 2 * e
      · have hne : i ≠ last := fun e => by
          have := congrArg Fin.val e
          simp only [hlast] at this
          omega
        rw [hf, ite_eq_right (not_or.2 ⟨h0, hN1⟩), ite_eq_right hne, mul_zero, zero_mul,
          add_zero]
    linear_combination key
  have hsum := sum_le_sum (s := univ) fun i _ => hterm i
  rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq' univ last, ite_eq_left (mem_univ _),
    ← mul_sum, ← mul_sum] at hsum
  have hzero : ∑ i, 4 * P.rate * (y i * s i - 1) ≤ 2 * J / P.cold := by
    rw [← mul_sum]
    linear_combination hsum + htrace
  have hone : 4 * P.rate * (y i * s i - 1) ≤ 2 * J / P.cold :=
    (single_le_sum (f := fun i => 4 * P.rate * (y i * s i - 1))
      (fun j _ => mul_nonneg (mul_nonneg (by norm_num) hl.le) (sub_nonneg.2 (hc1 j)))
      (mem_univ i)).trans hzero
  change y i * s i - 1 ≤ J / (2 * P.rate * P.cold)
  rw [le_div_iff₀ (mul_pos (mul_pos zero_lt_two hl) hc)]
  rw [le_div_iff₀ hc] at hone
  linear_combination hone / 2

/-- **The correlation of a velocity with the other coordinates is of order `√J`.** -/
theorem sq_corr_velObs_le {i : Fin N} {w : PhaseSpace N} (hw : w (.inr i) = 0) :
    corr C w (velObs N (i + 1)) ^ 2
      ≤ corr C w w * (P.hot * ((P.chain N).current C 1 / (2 * P.rate * P.cold))) := by
  have hC := posDef h hc hT
  have e : corr C w (velObs N (i + 1)) = (C *ᵥ w) (.inr i) := by
    rw [corr_comm h.isSymm, corr, velObs_val, single_one_dotProduct]
  have h1 := sq_mulVec_apply_le hC (.inr i) hw
  rw [e]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  swap
  · have := hC.posSemidef.dotProduct_mulVec_nonneg w
    rwa [star_trivial] at this
  have hs : 0 < C⁻¹ (.inr i) (.inr i) := hC.inv.diag_pos
  have hc1 := one_le_apply_mul_inv_apply hC (.inr i)
  have hy : C (.inr i) (.inr i) ≤ P.hot := by
    have := velVel_self_le h hc hT (i + 1)
    rwa [velVel_val] at this
  have hinv : (C⁻¹ (.inr i) (.inr i))⁻¹ ≤ C (.inr i) (.inr i) := by
    rwa [inv_le_iff_one_le_mul₀ hs]
  calc C (.inr i) (.inr i) - (C⁻¹ (.inr i) (.inr i))⁻¹
      = (C⁻¹ (.inr i) (.inr i))⁻¹ * (C (.inr i) (.inr i) * C⁻¹ (.inr i) (.inr i) - 1) := by
        field_simp
    _ ≤ P.hot * ((P.chain N).current C 1 / (2 * P.rate * P.cold)) :=
        mul_le_mul (hinv.trans hy) (mul_inv_apply_sub_one_le h hc hT hl hN i)
          (sub_nonneg.2 hc1) (hc.le.trans hT)

omit h hc hT hl hN in
/-- The bound `(2 + (γ+2λ)/√k) √(T_L² J/(2λT_R)) / k` for the change of the correlation of a bond
from one site to the next. -/
noncomputable def slope (P : BathsAtEnds) (J : ℝ) : ℝ :=
  (2 + (P.friction + 2 * P.rate) / √P.stiffness)
    * √(P.hot ^ 2 * (J / (2 * P.rate * P.cold))) / P.stiffness

/-- The correlation of a bond with the bonds away from it **varies slowly** in space. -/
theorem abs_bondBond_sub_le {a x : ℕ} (haN : a ≤ N) (hx : 1 ≤ x) (hxN : x ≤ N) (hxa : x ≠ a)
    (hxa' : x ≠ a + 1) :
    |bondBond C a x - bondBond C a (x - 1)| ≤ P.slope ((P.chain N).current C 1) := by
  set J := (P.chain N).current C 1 with hJ
  set ε := √(P.hot ^ 2 * (J / (2 * P.rate * P.cold))) with hε
  have hk := P.stiffness_pos
  have hhot : 0 ≤ P.hot := hc.le.trans hT
  have hρ : 0 ≤ J / (2 * P.rate * P.cold) :=
    div_nonneg (current_nonneg h hN hT) (mul_pos (mul_pos zero_lt_two hl) hc).le
  obtain ⟨i, rfl⟩ : ∃ i : Fin N, x = i + 1 := ⟨⟨x - 1, by omega⟩, by simp; omega⟩
  -- velocities
  have hv : ∀ b : ℕ, b ≠ i.val + 1 → |velVel C b (i + 1)| ≤ ε := by
    intro b hb
    have hw : velObs N b (.inr i) = 0 := ite_eq_right (Ne.symm hb)
    refine abs_le_sqrt ((sq_corr_velObs_le h hc hT hl hN hw).trans ?_)
    refine (mul_le_mul_of_nonneg_right (velVel_self_le h hc hT b)
      (mul_nonneg hhot hρ)).trans_eq ?_
    ring
  have hbv : |bondVel C a (i + 1)| ≤ ε / √P.stiffness := by
    have hw : bondObs N a (.inr i) = 0 := by simp [bondObs, posObs]
    have hb : bondBond C a a ≤ P.hot / P.stiffness := by
      have h1 := h.stiffness_mul_bondBond_le P.hasFirstBath (temperature_le_hot hT) haN
      rw [le_div_iff₀' hk]
      exact h1.trans (mul_le_of_le_one_right hhot
        (sub_le_self _ (one_div_nonneg.2 (by positivity))))
    rw [hε, ← sqrt_div (mul_nonneg (sq_nonneg _) hρ)]
    refine abs_le_sqrt ((sq_corr_velObs_le h hc hT hl hN hw).trans ?_)
    refine (mul_le_mul_of_nonneg_right hb (mul_nonneg hhot hρ)).trans_eq ?_
    ring
  -- the equations at the site `x` for the sites `a + 1` and `a`
  have e1 := h.velVel_add (a + 1) (b := i + 1) (by omega) i.isLt
  have e0 := h.velVel_add a (b := i + 1) (by omega) i.isLt
  have hd : P.stiffness * (bondBond C a (i + 1) - bondBond C a (i + 1 - 1))
      = velVel C a (i + 1) - velVel C (a + 1) (i + 1)
        + (wall (P.chain N).friction (i + 1) + 2 * P.rate) * bondVel C a (i + 1) := by
    have hk' : (P.chain N).stiffness = P.stiffness := rfl
    have hr : (P.chain N).rate = P.rate := rfl
    rw [hk', hr] at e1 e0
    rw [bondBond_eq, bondBond_eq, bondVel_eq, Nat.sub_add_cancel (by omega : 1 ≤ i.val + 1),
      Nat.add_sub_cancel]
    rw [Nat.add_sub_cancel] at e1 e0
    linear_combination e1 - e0
  have hf : 0 ≤ wall (P.chain N).friction (i + 1)
      ∧ wall (P.chain N).friction (i + 1) ≤ P.friction := by
    rw [wall_apply]
    change 0 ≤ ite _ P.friction 0 ∧ ite _ P.friction 0 ≤ P.friction
    split_ifs
    exacts [⟨P.friction_pos.le, le_rfl⟩, ⟨le_rfl, P.friction_pos.le⟩]
  have hb : |P.stiffness * (bondBond C a (i + 1) - bondBond C a (i + 1 - 1))|
      ≤ ε + ε + (P.friction + 2 * P.rate) * (ε / √P.stiffness) := by
    rw [hd]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (hv a (Ne.symm hxa)) (hv (a + 1) (Ne.symm hxa')))) ?_)
    have h0 : 0 ≤ wall (P.chain N).friction (i + 1) + 2 * P.rate :=
      add_nonneg hf.1 (mul_nonneg zero_le_two hl.le)
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul (by linarith [hf.2]) hbv (abs_nonneg _)
      (add_nonneg P.friction_pos.le (mul_nonneg zero_le_two hl.le))
  rw [abs_mul, abs_of_pos hk, ← le_div_iff₀' hk] at hb
  refine hb.trans_eq ?_
  rw [slope, ← hε]
  ring

omit hl hN in
/-- The sum of the correlations of the bond `rₐ` with `M` bonds grows at most like `√M`. -/
theorem abs_sum_bondBond_le {a b M : ℕ} (haN : a ≤ N) (hbM : b + M ≤ N + 1) :
    |corr C (bondObs N a) (posObs N (b + M) - posObs N b)| ≤ P.hot * √M / P.stiffness := by
  have hk := P.stiffness_pos
  have hhot : 0 ≤ P.hot := hc.le.trans hT
  have hC := (posDef h hc hT).posSemidef
  have h1 : P.stiffness * bondBond C a a ≤ P.hot :=
    (h.stiffness_mul_bondBond_le P.hasFirstBath (temperature_le_hot hT) haN).trans
      (mul_le_of_le_one_right hhot (sub_le_self _ (one_div_nonneg.2 (by positivity))))
  have h2 := h.stiffness_mul_sq_dist_le P.hasFirstBath hhot (temperature_le_hot hT) hbM
  have hnonneg : ∀ u : PhaseSpace N, 0 ≤ corr C u u := fun u => by
    have := hC.dotProduct_mulVec_nonneg u
    rwa [star_trivial] at this
  refine abs_le_of_sq_le_sq ?_
    (div_nonneg (mul_nonneg hhot (sqrt_nonneg _)) hk.le)
  have hcs := sq_dotProduct_mulVec_le hC (bondObs N a) (posObs N (b + M) - posObs N b)
  refine hcs.trans ?_
  have hk' : (P.chain N).stiffness = P.stiffness := rfl
  rw [hk'] at h2
  rw [div_pow, mul_pow, sq_sqrt (Nat.cast_nonneg M), le_div_iff₀ (pow_pos hk 2)]
  have := mul_le_mul h1 h2 (mul_nonneg hk.le (hnonneg _)) hhot
  unfold bondBond corr at this
  linear_combination this

end BathsAtEnds

end PhysicsMath.StatisticalMechanics.HeatConduction
