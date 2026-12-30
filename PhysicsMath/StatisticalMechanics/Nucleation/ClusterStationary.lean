module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.MonotoneConvergence
public import PhysicsMath.Mathematics.LogSumExp

/-!
# The cluster equations of Becker and Döring: stationary nucleation

Clusters of the new phase of `l = 1, 2, …` molecules grow and shrink by one molecule at a time: a
monomer joins an `l`-cluster at the rate `a_l c_1 c_l`, and a monomer leaves an `(l+1)`-cluster at
the rate `b_{l+1} c_{l+1}`.

## Physical assumptions
The rate equations with these two processes, and the coefficients `a_l > 0`, `b_l > 0`, are inputs
that describe the system (collisions of clusters with each other are neglected). The concentration
`z > 0` of monomers is held fixed, and clusters that reach the size `N + 1` are removed
(`c_{N+1} = 0`, Szilard's boundary condition). Within this model the results are exact. The
statement on low temperature assumes the Arrhenius form `a_l z Q_l z^l = k_l e^{−G_l/T}` with
`G_l` independent of `T` (an input).

## Main definitions
- `clusterWeight`, `clusterFlux`, `IsSzilardState`, `stationaryRate`

## Main results
- `isSzilardState_iff`: exactly one state has `c_1 = z`, `c_{N+1} = 0` and equal fluxes
- `isSzilardState_le_equilibrium`: `0 ≤ c_l ≤ Q_l z^l`
- `stationaryRate_bounds`: the rate is that of the critical cluster, `m/N ≤ J ≤ m`
- `tendsto_mul_log_stationaryRate`: `T log J → −max G` as `T → 0`
- `tendsto_stationaryRate`, `pos_iff_summable_of_limit`: the limit `N → ∞` is positive exactly if
  the series `∑ 1/(a_l Q_l z^{l+1})` converges

## Not covered
The Zeldovich factor, beyond the bounds on the rate.

## References
- R. Becker, W. Döring, *Kinetische Behandlung der Keimbildung in übersättigten Dämpfen*,
  Ann. Phys. 416, 719 (1935)
-/

@[expose] public section

open Finset Filter Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Nucleation

/-- The equilibrium weights `Q_l` of the clusters: `Q_1 = 1` and `a_l Q_l = b_{l+1} Q_{l+1}`
(the value at `0` is irrelevant). -/
noncomputable def clusterWeight (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | l + 2 => a (l + 1) * clusterWeight a b (l + 1) / b (l + 2)

/-- The net flux `J_l = a_l c_1 c_l − b_{l+1} c_{l+1}` from size `l` to size `l + 1`. -/
def clusterFlux (a b c : ℕ → ℝ) (l : ℕ) : ℝ := a l * c 1 * c l - b (l + 1) * c (l + 1)

/-- A stationary state with the monomer concentration `z`, no clusters of size `N + 1`, and the same
flux `J` through all sizes. -/
structure IsSzilardState (a b : ℕ → ℝ) (z : ℝ) (N : ℕ) (c : ℕ → ℝ) (J : ℝ) : Prop where
  /-- The concentration of monomers is held at `z`. -/
  monomer : c 1 = z
  /-- Clusters of size `N + 1` are removed. -/
  boundary : c (N + 1) = 0
  /-- The state is stationary: all fluxes are equal. -/
  flux : ∀ l ∈ Icc 1 N, clusterFlux a b c l = J

/-- The rate of nucleation `J = (∑_{l=1}^N 1/(a_l Q_l z^{l+1}))⁻¹`. -/
noncomputable def stationaryRate (a b : ℕ → ℝ) (z : ℝ) (N : ℕ) : ℝ :=
  (∑ l ∈ Icc 1 N, (a l * clusterWeight a b l * z ^ (l + 1))⁻¹)⁻¹

variable {a b : ℕ → ℝ} {z : ℝ} {N : ℕ}

theorem clusterWeight_one (a b : ℕ → ℝ) : clusterWeight a b 1 = 1 := by
  rw [clusterWeight]

theorem clusterWeight_pos (ha : ∀ l, 0 < a l) (hb : ∀ l, 0 < b l) (l : ℕ) :
    0 < clusterWeight a b l := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 => simp [clusterWeight]
    | 1 => simp [clusterWeight]
    | l + 2 =>
      rw [clusterWeight]
      exact div_pos (mul_pos (ha _) (ih _ (by omega))) (hb _)

/-- Detailed balance of the weights: `a_l Q_l = b_{l+1} Q_{l+1}`. -/
theorem detailedBalance_clusterWeight {l : ℕ} (hb : b (l + 1) ≠ 0) (hl : 1 ≤ l) :
    a l * clusterWeight a b l = b (l + 1) * clusterWeight a b (l + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [clusterWeight.eq_3, mul_div_cancel₀ _ hb]

/-- The equilibrium `c_l = Q_l z^l` has no flux. -/
theorem clusterFlux_equilibrium {l : ℕ} (hb : b (l + 1) ≠ 0) (hl : 1 ≤ l) :
    clusterFlux a b (fun k => clusterWeight a b k * z ^ k) l = 0 := by
  have h := detailedBalance_clusterWeight (a := a) hb hl
  rw [clusterFlux, clusterWeight_one]
  linear_combination z ^ (l + 1) * h

section Positive

variable (ha : ∀ l, 0 < a l) (hb : ∀ l, 0 < b l) (hz : 0 < z)

include ha hb hz

theorem term_pos (l : ℕ) : 0 < (a l * clusterWeight a b l * z ^ (l + 1))⁻¹ :=
  inv_pos.2 (mul_pos (mul_pos (ha l) (clusterWeight_pos ha hb l)) (pow_pos hz _))

theorem sum_term_pos (hN : 1 ≤ N) :
    0 < ∑ l ∈ Icc 1 N, (a l * clusterWeight a b l * z ^ (l + 1))⁻¹ :=
  sum_pos (fun l _ => term_pos ha hb hz l) ⟨1, mem_Icc.2 ⟨le_rfl, hN⟩⟩

theorem stationaryRate_pos (hN : 1 ≤ N) : 0 < stationaryRate a b z N :=
  inv_pos.2 (sum_term_pos ha hb hz hN)

/-- In units of the equilibrium, `u_l = c_l/(Q_l z^l)`, the flux is a difference. -/
theorem clusterFlux_eq_mul_sub (c : ℕ → ℝ) (hc : c 1 = z) {l : ℕ} (hl : 1 ≤ l) :
    clusterFlux a b c l = a l * clusterWeight a b l * z ^ (l + 1) *
      (c l / (clusterWeight a b l * z ^ l)
        - c (l + 1) / (clusterWeight a b (l + 1) * z ^ (l + 1))) := by
  have hbal := detailedBalance_clusterWeight (a := a) (hb _).ne' hl
  have h1 := (clusterWeight_pos ha hb l).ne'
  have h2 := (clusterWeight_pos ha hb (l + 1)).ne'
  have h3 := hz.ne'
  have hQ : clusterWeight a b (l + 1) = a l * clusterWeight a b l / b (l + 1) := by
    rw [hbal, mul_div_cancel_left₀ _ (hb _).ne']
  have h4 := (ha l).ne'
  have h5 := (hb (l + 1)).ne'
  rw [clusterFlux, hc, hQ, pow_succ]
  field_simp

/-- A state with equal fluxes and no clusters of size `N + 1`, in units of the equilibrium. -/
theorem IsSzilardState.div_eq {c : ℕ → ℝ} {J : ℝ} (h : IsSzilardState a b z N c J) {l : ℕ}
    (hl : 1 ≤ l) (hlN : l ≤ N + 1) :
    c l / (clusterWeight a b l * z ^ l)
      = J * ∑ m ∈ Ico l (N + 1), (a m * clusterWeight a b m * z ^ (m + 1))⁻¹ := by
  set u : ℕ → ℝ := fun m => c m / (clusterWeight a b m * z ^ m) with hu
  have hstep : ∀ m ∈ Ico l (N + 1),
      u (m + 1) - u m = -(J * (a m * clusterWeight a b m * z ^ (m + 1))⁻¹) := by
    intro m hm
    rw [mem_Ico] at hm
    have hm1 : 1 ≤ m := hl.trans hm.1
    have hf := h.flux m (mem_Icc.2 ⟨hm1, by omega⟩)
    rw [clusterFlux_eq_mul_sub ha hb hz c h.monomer hm1] at hf
    have hpos := (inv_pos.1 (term_pos ha hb hz m)).ne'
    rw [← hf, mul_comm (a m * clusterWeight a b m * z ^ (m + 1)), mul_assoc,
      mul_inv_cancel₀ hpos, mul_one, neg_sub]
  have htel := sum_Ico_sub u hlN
  rw [sum_congr rfl hstep, sum_neg_distrib, ← mul_sum] at htel
  have hend : u (N + 1) = 0 := by simp [hu, h.boundary]
  rw [hend, zero_sub, neg_inj] at htel
  exact htel.symm

omit ha hb hz in
/-- Such a state has `N ≥ 1`: the monomers are not of the size that is removed. -/
theorem IsSzilardState.one_le {c : ℕ → ℝ} {J : ℝ} (h : IsSzilardState a b z N c J)
    (hz : z ≠ 0) : 1 ≤ N := by
  refine Nat.one_le_iff_ne_zero.2 fun h0 => hz ?_
  have := h.boundary
  rwa [h0, zero_add, h.monomer] at this

/-- **The stationary state**: the flux is the rate `J`, and
`c_l = Q_l z^l J ∑_{m=l}^N 1/(a_m Q_m z^{m+1})`. -/
theorem IsSzilardState.eq_formula {c : ℕ → ℝ} {J : ℝ}
    (h : IsSzilardState a b z N c J) :
    J = stationaryRate a b z N ∧ ∀ l ∈ Icc 1 (N + 1),
      c l = clusterWeight a b l * z ^ l * stationaryRate a b z N
        * ∑ m ∈ Ico l (N + 1), (a m * clusterWeight a b m * z ^ (m + 1))⁻¹ := by
  have hN := h.one_le hz.ne'
  have hJ : J = stationaryRate a b z N := by
    have h1 := h.div_eq ha hb hz le_rfl (by omega : 1 ≤ N + 1)
    rw [h.monomer, clusterWeight_one, pow_one, one_mul, div_self hz.ne',
      Ico_add_one_right_eq_Icc] at h1
    exact eq_inv_of_mul_eq_one_left h1.symm
  refine ⟨hJ, fun l hl => ?_⟩
  rw [mem_Icc] at hl
  have hw : clusterWeight a b l * z ^ l ≠ 0 :=
    mul_ne_zero (clusterWeight_pos ha hb l).ne' (pow_ne_zero _ hz.ne')
  rw [← hJ, mul_assoc, ← h.div_eq ha hb hz hl.1 hl.2, mul_div_cancel₀ _ hw]

/-- **Existence and uniqueness** of the stationary state of nucleation. -/
theorem isSzilardState_iff (hN : 1 ≤ N) (c : ℕ → ℝ) (J : ℝ) :
    (IsSzilardState a b z N c J ∧ ∀ l, l ∉ Icc 1 (N + 1) → c l = 0) ↔
      J = stationaryRate a b z N ∧ c = fun l => if l ∈ Icc 1 (N + 1) then
        clusterWeight a b l * z ^ l * stationaryRate a b z N
          * ∑ m ∈ Ico l (N + 1), (a m * clusterWeight a b m * z ^ (m + 1))⁻¹ else 0 := by
  constructor
  · rintro ⟨h, h0⟩
    obtain ⟨hJ, hc⟩ := h.eq_formula ha hb hz
    refine ⟨hJ, funext fun l => ?_⟩
    split_ifs with hl
    · exact hc l hl
    · exact h0 l hl
  · rintro ⟨rfl, rfl⟩
    have h1 : (1 : ℕ) ∈ Icc 1 (N + 1) := mem_Icc.2 ⟨le_rfl, by omega⟩
    have hS := (sum_term_pos ha hb hz hN).ne'
    have hmono : clusterWeight a b 1 * z ^ 1 * stationaryRate a b z N
        * ∑ m ∈ Ico 1 (N + 1), (a m * clusterWeight a b m * z ^ (m + 1))⁻¹ = z := by
      rw [clusterWeight_one, pow_one, one_mul, Ico_add_one_right_eq_Icc, stationaryRate,
        mul_assoc, inv_mul_cancel₀ hS, mul_one]
    refine ⟨⟨?_, ?_, fun l hl => ?_⟩, fun l hl => ite_eq_right hl⟩
    · simp only [ite_eq_left h1]
      exact hmono
    · simp only [Ico_self, sum_empty, mul_zero, ite_self]
    · rw [mem_Icc] at hl
      have hl' : l ∈ Icc 1 (N + 1) := mem_Icc.2 ⟨hl.1, by omega⟩
      have hl'' : l + 1 ∈ Icc 1 (N + 1) := mem_Icc.2 ⟨by omega, by omega⟩
      have hw : ∀ k, clusterWeight a b k * z ^ k ≠ 0 := fun k =>
        mul_ne_zero (clusterWeight_pos ha hb k).ne' (pow_ne_zero _ hz.ne')
      rw [clusterFlux_eq_mul_sub ha hb hz _ (by simp only [ite_eq_left h1]; exact hmono) hl.1]
      simp only [ite_eq_left hl', ite_eq_left hl'']
      rw [mul_assoc (clusterWeight a b l * z ^ l),
        mul_assoc (clusterWeight a b (l + 1) * z ^ (l + 1)), mul_div_cancel_left₀ _ (hw l),
        mul_div_cancel_left₀ _ (hw (l + 1)), sum_eq_sum_Ico_succ_bot (by omega : l < N + 1)]
      have hne := (inv_pos.1 (term_pos ha hb hz l)).ne'
      rw [mul_add, add_sub_cancel_right, mul_comm (stationaryRate a b z N), ← mul_assoc,
        mul_inv_cancel₀ hne, one_mul]

/-- The stationary concentrations lie between `0` and those of equilibrium. -/
theorem isSzilardState_le_equilibrium {c : ℕ → ℝ} {J : ℝ}
    (h : IsSzilardState a b z N c J) {l : ℕ} (hl : l ∈ Icc 1 (N + 1)) :
    0 ≤ c l ∧ c l ≤ clusterWeight a b l * z ^ l := by
  have hw : 0 < clusterWeight a b l * z ^ l :=
    mul_pos (clusterWeight_pos ha hb l) (pow_pos hz _)
  have hN := h.one_le hz.ne'
  have hJ := stationaryRate_pos ha hb hz hN
  have hsum0 : 0 ≤ ∑ m ∈ Ico l (N + 1), (a m * clusterWeight a b m * z ^ (m + 1))⁻¹ :=
    sum_nonneg fun m _ => (term_pos ha hb hz m).le
  have hsum : ∑ m ∈ Ico l (N + 1), (a m * clusterWeight a b m * z ^ (m + 1))⁻¹
      ≤ ∑ m ∈ Icc 1 N, (a m * clusterWeight a b m * z ^ (m + 1))⁻¹ := by
    rw [← Ico_add_one_right_eq_Icc]
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (mem_Icc.1 hl).1)
      fun m _ _ => (term_pos ha hb hz m).le
  rw [(h.eq_formula ha hb hz).2 l hl, mul_assoc]
  refine ⟨mul_nonneg hw.le (mul_nonneg hJ.le hsum0), mul_le_of_le_one_right hw.le ?_⟩
  refine (mul_le_mul_of_nonneg_left hsum hJ.le).trans_eq ?_
  rw [stationaryRate, inv_mul_cancel₀ (sum_term_pos ha hb hz hN).ne']

/-- **The rate is that of the critical cluster**: if `m` is the smallest of the rates
`a_l Q_l z^{l+1}`, `l ≤ N`, then `m/N ≤ J ≤ m`. -/
theorem stationaryRate_bounds {m : ℝ}
    (hm : IsLeast ((fun l => a l * clusterWeight a b l * z ^ (l + 1)) '' Set.Icc 1 N) m) :
    m / N ≤ stationaryRate a b z N ∧ stationaryRate a b z N ≤ m := by
  obtain ⟨⟨k, hk, hkm⟩, hle⟩ := hm
  have hN : 1 ≤ N := hk.1.trans hk.2
  have hm0 : 0 < m := hkm ▸ inv_pos.1 (term_pos ha hb hz k)
  have hS := sum_term_pos (N := N) ha hb hz hN
  constructor
  · have h : ∑ l ∈ Icc 1 N, (a l * clusterWeight a b l * z ^ (l + 1))⁻¹ ≤ N * m⁻¹ := by
      refine (sum_le_card_nsmul _ _ m⁻¹ fun l hl => ?_).trans_eq (by simp)
      exact inv_anti₀ hm0 (hle ⟨l, mem_Icc.1 hl, rfl⟩)
    refine le_of_eq_of_le ?_ (inv_anti₀ hS h)
    rw [mul_inv, inv_inv, div_eq_inv_mul]
  · have h : m⁻¹ ≤ ∑ l ∈ Icc 1 N, (a l * clusterWeight a b l * z ^ (l + 1))⁻¹ := by
      rw [← hkm]
      exact single_le_sum (f := fun l => (a l * clusterWeight a b l * z ^ (l + 1))⁻¹)
        (fun l _ => (term_pos ha hb hz l).le) (mem_Icc.2 hk)
    exact (inv_anti₀ (inv_pos.2 hm0) h).trans_eq (inv_inv m)

/-- **The limit of large `N`**: the rate decreases to `(∑_{l ≥ 1} 1/(a_l Q_l z^{l+1}))⁻¹` if the
series converges, and to `0` otherwise. -/
theorem tendsto_stationaryRate :
    AntitoneOn (stationaryRate a b z) (Set.Ici 1) ∧
      Tendsto (stationaryRate a b z) atTop
        (𝓝 (∑' l : ℕ, (a (l + 1) * clusterWeight a b (l + 1) * z ^ (l + 2))⁻¹)⁻¹) := by
  set r : ℕ → ℝ := fun l => (a (l + 1) * clusterWeight a b (l + 1) * z ^ (l + 2))⁻¹ with hr
  have hr0 : ∀ l, 0 < r l := fun l => term_pos ha hb hz (l + 1)
  have hsum : ∀ N, ∑ l ∈ Icc 1 N, (a l * clusterWeight a b l * z ^ (l + 1))⁻¹
      = ∑ l ∈ range N, r l := by
    intro N
    induction N with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
  refine ⟨fun M hM N _ hMN => ?_, ?_⟩
  · exact inv_anti₀ (sum_term_pos ha hb hz hM) (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right hMN) fun l _ _ => (term_pos ha hb hz l).le)
  · have heq : stationaryRate a b z = fun N => (∑ l ∈ range N, r l)⁻¹ := by
      funext N
      rw [stationaryRate, hsum]
    rw [heq]
    by_cases h : Summable r
    · exact h.hasSum.tendsto_sum_nat.inv₀ (h.tsum_pos (fun l => (hr0 l).le) 0 (hr0 0)).ne'
    · rw [tsum_eq_zero_of_not_summable h, inv_zero]
      exact tendsto_inv_atTop_zero.comp
        ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun l => (hr0 l).le).1 h)

/-- The limit of the rate is positive exactly if the series converges: a supersaturated vapour. -/
theorem pos_iff_summable_of_limit :
    0 < (∑' l : ℕ, (a (l + 1) * clusterWeight a b (l + 1) * z ^ (l + 2))⁻¹)⁻¹ ↔
      Summable fun l : ℕ => (a (l + 1) * clusterWeight a b (l + 1) * z ^ (l + 2))⁻¹ := by
  rw [inv_pos]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hs
    rw [tsum_eq_zero_of_not_summable hs] at h
    exact h.false
  · exact h.tsum_pos (fun l => (term_pos ha hb hz (l + 1)).le) 0 (term_pos ha hb hz 1)

end Positive

/-- **Low temperature**: if `a_l z Q_l z^l = k_l e^{−G_l/T}`, the logarithm of the rate times `T`
tends to minus the largest of the works `G_l`. -/
theorem tendsto_mul_log_stationaryRate (hN : 1 ≤ N) {a b : ℝ → ℕ → ℝ} {z : ℝ → ℝ}
    {k G : ℕ → ℝ} (hk : ∀ l ∈ Icc 1 N, 0 < k l)
    (harr : ∀ T, 0 < T → ∀ l ∈ Icc 1 N,
      a T l * clusterWeight (a T) (b T) l * z T ^ (l + 1) = k l * exp (-G l / T)) :
    Tendsto (fun T => T * log (stationaryRate (a T) (b T) (z T) N)) (𝓝[>] 0)
      (𝓝 (-(Icc 1 N).sup' (nonempty_Icc.2 hN) G)) := by
  have h := (PhysicsMath.Mathematics.tendsto_mul_log_sum_mul_exp_div (nonempty_Icc.2 hN)
    (a := G) (c := fun l => (k l)⁻¹) fun l hl => inv_pos.2 (hk l hl)).neg
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [stationaryRate, log_inv, mul_neg, neg_inj]
  refine congrArg (fun x => T * log x) (sum_congr rfl fun l hl => ?_)
  rw [harr T hT l hl, mul_inv, ← exp_neg, neg_div, neg_neg]

end PhysicsMath.StatisticalMechanics.Nucleation
