module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.Mathematics.DissipationLengthBound

/-!
# Coarsening: the mean-field model of Lifshitz, Slyozov and Wagner

Grains of the new phase with the radii `R_i(t) ≥ 0`, `i ∈ ι` a finite set. Large grains grow at the
expense of small ones (Ostwald ripening).

## Physical assumptions
A grain grows at the rate `Ṙ_i = (α/R_i)(1/R_c − 1/R_i)` while `R_i > 0` (growth limited by
diffusion through a matrix with one mean supersaturation: a mean-field approximation, valid for
dilute grains), a grain of radius `0` has the rate `0`, and the critical radius `R_c` is fixed by
the conservation of the volume `∑ R_i³`. These are inputs that describe the system; within the model
all results are exact. The radii are continuous; the equation holds except at finitely many times
(those at which grains vanish).

## Main definitions
- `growthRate`, `criticalRadius`, `IsGrainGrowth`, `IsCoarsening`, `grainMoment`

## Main results
- `IsCoarsening.eq_zero_of_eq_zero`: a grain that has vanished stays away
- `IsGrainGrowth.hasDerivAt_volume`, `IsGrainGrowth.hasDerivAt_volume_eq_zero_iff`: the volume is
  conserved exactly if `R_c` is the mean radius of the grains that are left
- `IsCoarsening.hasDerivAt_surface`, `surfaceRate_eq_zero_iff`: the surface `∑ R_i²` does not
  increase, and rests exactly if all grains are equal
- `IsCoarsening.sq_momentRate_le`, `sq_volume_le`: `Ṁ² ≤ 8αV(−Ė)` and `V² ≤ E M` for `M = ∑ R_i⁴`
- `IsCoarsening.integral_surface_sq_ge`: **the grains do not grow faster than `t^{1/3}`** in the
  mean over time, with a constant that does not depend on the number of grains

## Not covered
The bound of Kohn and Otto for the equation of Cahn and Hilliard; coalescence of grains; existence
of solutions.

## References
- I. M. Lifshitz, V. V. Slyozov, *The kinetics of precipitation from supersaturated solid
  solutions*, J. Phys. Chem. Solids 19, 35 (1961)
- C. Wagner, *Theorie der Alterung von Niederschlägen durch Umlösen (Ostwald-Reifung)*,
  Z. Elektrochem. 65, 581 (1961)
- R. V. Kohn, F. Otto, *Upper bounds on coarsening rates*, Commun. Math. Phys. 229, 375 (2002)
- S. Dai, R. L. Pego, *Universal bounds on coarsening rates for mean-field models of phase
  transitions*, SIAM J. Math. Anal. 37, 347 (2005)
-/

@[expose] public section

open Finset Set

namespace PhysicsMath.StatisticalMechanics.Nucleation

/-- The rate `(α/R)(1/R_c − 1/R)` of the growth of a grain of radius `R`; `0` for a grain that has
vanished. -/
noncomputable def growthRate (α Rc R : ℝ) : ℝ := if 0 < R then α / R * (1 / Rc - 1 / R) else 0

variable {ι : Type*} [Fintype ι] {α T : ℝ}

/-- The sum `∑ R_i^n` over the grains: `n = 2` for the surface, `n = 3` for the volume. -/
def grainMoment (n : ℕ) (r : ι → ℝ) : ℝ := ∑ i, r i ^ n

/-- The number of grains that are left. -/
noncomputable def grainNumber (r : ι → ℝ) : ℕ := #{i | 0 < r i}

/-- The mean radius of the grains that are left. -/
noncomputable def criticalRadius (r : ι → ℝ) : ℝ := (∑ i, r i) / grainNumber r

/-- Grains with the critical radius `Rc t` on the time interval `[0, T]`; `S` is the finite set of
times at which the equation of growth need not hold. -/
structure IsGrainGrowth (α : ℝ) (Rc : ℝ → ℝ) (T : ℝ) (R : ι → ℝ → ℝ) (S : Set ℝ) : Prop where
  /-- There are finitely many exceptional times. -/
  finite : S.Finite
  /-- The radii are continuous. -/
  continuousOn : ∀ i, ContinuousOn (R i) (Icc 0 T)
  /-- The radii are nonnegative. -/
  nonneg : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ R i t
  /-- The law of growth. -/
  hasDerivAt : ∀ i, ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt (R i) (growthRate α (Rc t) (R i t)) t

/-- Coarsening: the critical radius is the mean radius of the grains that are left. -/
def IsCoarsening (α T : ℝ) (R : ι → ℝ → ℝ) (S : Set ℝ) : Prop :=
  IsGrainGrowth α (fun t => criticalRadius fun i => R i t) T R S

/-- Equal grains do not change: the assumptions can be satisfied. -/
theorem isCoarsening_const [Nonempty ι] (α T : ℝ) {r : ℝ} (hr : 0 < r) :
    IsCoarsening α T (fun _ : ι => fun _ => r) ∅ := by
  refine ⟨finite_empty, fun _ => continuousOn_const, fun _ _ _ => hr.le, fun i t _ _ => ?_⟩
  have hc : criticalRadius (fun _ : ι => r) = r := by
    have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp [criticalRadius, grainNumber, hr, this]
  simp only [growthRate, hc, ite_eq_left hr, sub_self, mul_zero]
  exact hasDerivAt_const t r

theorem grainNumber_pos {r : ι → ℝ} (h : ∃ i, 0 < r i) : 0 < grainNumber r :=
  card_pos.2 (h.imp fun i hi => mem_filter.2 ⟨mem_univ i, hi⟩)

theorem criticalRadius_pos {r : ι → ℝ} (h0 : ∀ i, 0 ≤ r i) (h : ∃ i, 0 < r i) :
    0 < criticalRadius r := by
  obtain ⟨i, hi⟩ := h
  exact div_pos (sum_pos' (fun j _ => h0 j) ⟨i, mem_univ i, hi⟩)
    (Nat.cast_pos.2 (grainNumber_pos ⟨i, hi⟩))

theorem grainMoment_pos {r : ι → ℝ} (h0 : ∀ i, 0 ≤ r i) (h : ∃ i, 0 < r i) (n : ℕ) :
    0 < grainMoment n r := by
  obtain ⟨i, hi⟩ := h
  exact sum_pos' (fun j _ => pow_nonneg (h0 j) n) ⟨i, mem_univ i, pow_pos hi n⟩

theorem exists_pos_of_grainMoment_pos {r : ι → ℝ} (h0 : ∀ i, 0 ≤ r i) {n : ℕ} (hn : n ≠ 0)
    (h : 0 < grainMoment n r) : ∃ i, 0 < r i := by
  by_contra hc
  push Not at hc
  refine h.ne' (sum_eq_zero fun i _ => ?_)
  rw [le_antisymm (hc i) (h0 i), zero_pow hn]

/-- The sum of the radii is that of the grains that are left. -/
theorem sum_filter_pos {r : ι → ℝ} (h0 : ∀ i, 0 ≤ r i) : ∑ i with 0 < r i, r i = ∑ i, r i :=
  sum_filter_of_ne fun i _ hi => (h0 i).lt_of_ne' hi

/-- The rate of the moment `∑ R_i^{n+2}` in a law of growth. -/
theorem sum_moment_growthRate (α Rc : ℝ) (r : ι → ℝ) (n : ℕ) :
    ∑ i, (n + 2 : ℕ) * r i ^ (n + 1) * growthRate α Rc (r i)
      = (n + 2 : ℕ) * α * ∑ i with 0 < r i, r i ^ n * (1 / Rc - 1 / r i) := by
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  unfold growthRate
  split_ifs with h
  · have := h.ne'
    rw [pow_succ]
    field_simp
  · rw [mul_zero]

namespace IsGrainGrowth

variable {Rc : ℝ → ℝ} {R : ι → ℝ → ℝ} {S : Set ℝ} {t : ℝ}

theorem hasDerivAt_moment (h : IsGrainGrowth α Rc T R S) (ht : t ∈ Ioo 0 T) (htS : t ∉ S)
    (n : ℕ) :
    HasDerivAt (fun s => grainMoment (n + 2) fun i => R i s)
      ((n + 2 : ℕ) * α * ∑ i with 0 < R i t, R i t ^ n * (1 / Rc t - 1 / R i t)) t := by
  refine (HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => (h.hasDerivAt i t ht htS).pow (n + 2)).congr_deriv ?_
  rw [← sum_moment_growthRate α (Rc t) fun i => R i t]
  exact sum_congr rfl fun i _ => by rw [Nat.add_succ_sub_one]

theorem continuousOn_moment (h : IsGrainGrowth α Rc T R S) (n : ℕ) :
    ContinuousOn (fun s => grainMoment n fun i => R i s) (Icc 0 T) :=
  continuousOn_finsetSum _ fun i _ => (h.continuousOn i).pow n

/-- The rate of the volume `∑ R_i³`. -/
theorem hasDerivAt_volume (h : IsGrainGrowth α Rc T R S) (ht : t ∈ Ioo 0 T) (htS : t ∉ S) :
    HasDerivAt (fun s => grainMoment 3 fun i => R i s)
      (3 * α * ((∑ i, R i t) / Rc t - grainNumber fun i => R i t)) t := by
  have h0 : ∀ i, 0 ≤ R i t := fun i => h.nonneg i t (Ioo_subset_Icc_self ht)
  refine (h.hasDerivAt_moment ht htS 1).congr_deriv ?_
  have e : ∑ i with 0 < R i t, R i t ^ 1 * (1 / Rc t - 1 / R i t)
      = (∑ i with 0 < R i t, R i t) / Rc t - grainNumber fun i => R i t := by
    rw [grainNumber, card_eq_sum_ones, Nat.cast_sum, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := (mem_filter.1 hi).2.ne'
    rw [pow_one, Nat.cast_one, mul_sub, mul_one_div, mul_one_div_cancel this]
  rw [e, sum_filter_pos h0]
  norm_num

/-- **The volume is conserved exactly if the critical radius is the mean radius** of the grains that
are left: the rate of `∑ R_i³` vanishes exactly then. -/
theorem hasDerivAt_volume_eq_zero_iff (h : IsGrainGrowth α Rc T R S) (hα : α ≠ 0)
    (ht : t ∈ Ioo 0 T) (htS : t ∉ S) (halive : ∃ i, 0 < R i t) :
    HasDerivAt (fun s => grainMoment 3 fun i => R i s) 0 t ↔
      Rc t = criticalRadius fun i => R i t := by
  have hd := h.hasDerivAt_volume ht htS
  have hn : (grainNumber fun i => R i t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (grainNumber_pos halive).ne'
  have key : 3 * α * ((∑ i, R i t) / Rc t - grainNumber fun i => R i t) = 0 ↔
      Rc t = criticalRadius fun i => R i t := by
    rw [mul_eq_zero, or_iff_right (mul_ne_zero three_ne_zero hα), sub_eq_zero]
    rcases eq_or_ne (Rc t) 0 with hRc | hRc
    · rw [hRc, div_zero]
      exact iff_of_false hn.symm
        (criticalRadius_pos (fun i => h.nonneg i t (Ioo_subset_Icc_self ht)) halive).ne
    rw [criticalRadius, div_eq_iff hRc, eq_div_iff hn, mul_comm, eq_comm]
  rw [← key]
  exact ⟨fun h0 => hd.unique h0, fun h0 => h0 ▸ hd⟩

end IsGrainGrowth

/-- The rate `−2α ∑ R_i (1/R_c − 1/R_i)²` of the surface `∑ R_i²`. -/
noncomputable def surfaceRate (α : ℝ) (r : ι → ℝ) : ℝ :=
  -(2 * α * ∑ i, r i * (1 / criticalRadius r - 1 / r i) ^ 2)

/-- The rate `4α ∑ R_i² (1/R_c − 1/R_i)` of `M = ∑ R_i⁴`. -/
noncomputable def momentRate (α : ℝ) (r : ι → ℝ) : ℝ :=
  4 * α * ∑ i with 0 < r i, r i ^ 2 * (1 / criticalRadius r - 1 / r i)

/-- With the mean radius as critical radius, the rate of the surface is `−2α` times a sum of
squares. -/
theorem two_mul_sum_eq_surfaceRate (α : ℝ) {r : ι → ℝ} (h0 : ∀ i, 0 ≤ r i) :
    2 * α * ∑ i with 0 < r i, (1 / criticalRadius r - 1 / r i) = surfaceRate α r := by
  by_cases h : ∃ i, 0 < r i
  swap
  · push Not at h
    have hr : ∀ i, r i = 0 := fun i => le_antisymm (h i) (h0 i)
    simp [surfaceRate, hr]
  have hc := (criticalRadius_pos h0 h).ne'
  set c := criticalRadius r with hcdef
  have hsum : ∑ i with 0 < r i, (r i - c) = 0 := by
    rw [sum_sub_distrib, sum_filter_pos h0, sum_const, nsmul_eq_mul, hcdef, criticalRadius,
      grainNumber, mul_div_cancel₀, sub_self]
    exact Nat.cast_ne_zero.2 (grainNumber_pos h).ne'
  have hrhs : ∑ i, r i * (1 / c - 1 / r i) ^ 2 = ∑ i with 0 < r i, r i * (1 / c - 1 / r i) ^ 2 :=
    (sum_filter_of_ne fun i _ hi =>
      (h0 i).lt_of_ne' (left_ne_zero_of_mul hi)).symm
  have key : ∑ i with 0 < r i, ((1 / c - 1 / r i) + r i * (1 / c - 1 / r i) ^ 2) = 0 := by
    have e : ∀ i ∈ ({i | 0 < r i} : Finset ι),
        (1 / c - 1 / r i) + r i * (1 / c - 1 / r i) ^ 2 = (r i - c) / c ^ 2 := by
      intro i hi
      have := (mem_filter.1 hi).2.ne'
      field_simp
      ring
    rw [sum_congr rfl e, ← sum_div, hsum, zero_div]
  rw [sum_add_distrib] at key
  rw [surfaceRate, ← hcdef, hrhs]
  linear_combination 2 * α * key

/-- The surface rests exactly if all grains that are left have the same radius. -/
theorem surfaceRate_eq_zero_iff (hα : α ≠ 0) {r : ι → ℝ} (h0 : ∀ i, 0 ≤ r i) :
    surfaceRate α r = 0 ↔ ∀ i, 0 < r i → ∀ j, 0 < r j → r i = r j := by
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ r i * (1 / criticalRadius r - 1 / r i) ^ 2 :=
    fun i _ => mul_nonneg (h0 i) (sq_nonneg _)
  rw [surfaceRate, neg_eq_zero, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hα),
    sum_eq_zero_iff_of_nonneg hterm]
  constructor
  · intro h i hi j hj
    have key : ∀ k, 0 < r k → r k = criticalRadius r := fun k hk => by
      have := (mul_eq_zero.1 (h k (mem_univ k))).resolve_left hk.ne'
      rw [sq_eq_zero_iff, sub_eq_zero, one_div, one_div, inv_inj] at this
      exact this.symm
    rw [key i hi, key j hj]
  · intro h i _
    rcases (h0 i).lt_or_eq with hi | hi
    swap
    · rw [← hi, zero_mul]
    have hc : criticalRadius r = r i := by
      have : ∑ j with 0 < r j, r j = grainNumber r * r i := by
        rw [sum_congr rfl fun j hj => h j (mem_filter.1 hj).2 i hi, sum_const, nsmul_eq_mul,
          grainNumber]
      rw [criticalRadius, ← sum_filter_pos h0, this, mul_div_cancel_left₀]
      exact Nat.cast_ne_zero.2 (grainNumber_pos ⟨i, hi⟩).ne'
    rw [hc, sub_self, zero_pow two_ne_zero, mul_zero]

/-- **The rate of `M = ∑ R_i⁴` is bounded by the dissipation**: `Ṁ² ≤ 8αV(−Ė)`. -/
theorem sq_momentRate_le (hα : 0 < α) {r : ι → ℝ} (h0 : ∀ i, 0 ≤ r i) :
    momentRate α r ^ 2 ≤ 8 * α * grainMoment 3 r * -surfaceRate α r := by
  set c := criticalRadius r
  have hcs : (∑ i with 0 < r i, r i ^ 2 * (1 / c - 1 / r i)) ^ 2
      ≤ (∑ i with 0 < r i, r i ^ 3) * ∑ i with 0 < r i, r i * (1 / c - 1 / r i) ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => pow_nonneg (h0 i) 3)
      (fun i _ => mul_nonneg (h0 i) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
  have h3 : ∑ i with 0 < r i, r i ^ 3 ≤ grainMoment 3 r :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => pow_nonneg (h0 i) 3
  have h4 : ∑ i with 0 < r i, r i * (1 / c - 1 / r i) ^ 2 ≤ ∑ i, r i * (1 / c - 1 / r i) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
      mul_nonneg (h0 i) (sq_nonneg _)
  have h5 := hcs.trans (mul_le_mul h3 h4
    (sum_nonneg fun i _ => mul_nonneg (h0 i) (sq_nonneg _))
    (sum_nonneg fun i _ => pow_nonneg (h0 i) 3))
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 16 * α ^ 2)
  rw [momentRate, surfaceRate, neg_neg, mul_pow]
  refine le_trans (le_of_eq ?_) (h6.trans_eq ?_) <;> ring

/-- `V² ≤ E M`: an interpolation between the surface and `∑ R_i⁴`. -/
theorem sq_volume_le {r : ι → ℝ} (h0 : ∀ i, 0 ≤ r i) :
    grainMoment 3 r ^ 2 ≤ grainMoment 2 r * grainMoment 4 r :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => pow_nonneg (h0 i) 2)
    (fun i _ => pow_nonneg (h0 i) 4) fun i _ => le_of_eq (by ring)

namespace IsCoarsening

variable {R : ι → ℝ → ℝ} {S : Set ℝ} {t : ℝ}

/-- **The volume is conserved** during coarsening. -/
theorem volume_eq (h : IsCoarsening α T R S) (ht : t ∈ Icc 0 T) :
    grainMoment 3 (fun i => R i t) = grainMoment 3 fun i => R i 0 := by
  have hd : ∀ s ∈ Ioo 0 T, s ∉ S →
      HasDerivAt (fun s => grainMoment 3 fun i => R i s) 0 s := by
    intro s hs hsS
    have h0 : ∀ i, 0 ≤ R i s := fun i => h.nonneg i s (Ioo_subset_Icc_self hs)
    refine (IsGrainGrowth.hasDerivAt_volume h hs hsS).congr_deriv ?_
    by_cases halive : ∃ i, 0 < R i s
    · rw [criticalRadius, div_div_cancel₀, sub_self, mul_zero]
      obtain ⟨i, hi⟩ := halive
      exact (sum_pos' (fun j _ => h0 j) ⟨i, mem_univ i, hi⟩).ne'
    · push Not at halive
      have hr : ∀ i, R i s = 0 := fun i => le_antisymm (halive i) (h0 i)
      simp [hr, grainNumber]
  have hc := IsGrainGrowth.continuousOn_moment h 3
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hanti := PhysicsMath.Mathematics.antitoneOn_of_hasDerivAt_nonpos_off_finite h.finite hc
    hd fun _ _ _ => le_rfl
  have hmono := PhysicsMath.Mathematics.monotoneOn_of_hasDerivAt_nonneg_off_finite h.finite hc
    hd fun _ _ _ => le_rfl
  exact le_antisymm (hanti h0 ht ht.1) (hmono h0 ht ht.1)

/-- If there is a grain at the start, there is a grain at all times. -/
theorem exists_pos (h : IsCoarsening α T R S) (h0 : ∃ i, 0 < R i 0) (ht : t ∈ Icc 0 T) :
    ∃ i, 0 < R i t := by
  have h0m : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  refine exists_pos_of_grainMoment_pos (fun i => h.nonneg i t ht) three_ne_zero ?_
  rw [h.volume_eq ht]
  exact grainMoment_pos (fun i => h.nonneg i 0 h0m) h0 3

/-- **The critical radius stays away from zero**: if there is a grain at the start, the mean
radius is bounded from below by a constant, because the volume is conserved. -/
theorem exists_le_criticalRadius (h : IsCoarsening α T R S) (halive : ∃ i, 0 < R i 0) :
    ∃ m > 0, ∀ t ∈ Icc 0 T, m ≤ criticalRadius fun i => R i t := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨1, one_pos, fun t ht => absurd (ht.1.trans ht.2) hT.not_ge⟩
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  set V := grainMoment 3 fun i => R i 0 with hV
  have hVpos : 0 < V := grainMoment_pos (fun j => h.nonneg j 0 h0T) halive 3
  obtain ⟨i, -⟩ := id halive
  have : Nonempty ι := ⟨i⟩
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set m := min 1 (V / n) / n with hm
  have hm0 : 0 < m := div_pos (lt_min one_pos (div_pos hVpos hn0)) hn0
  refine ⟨m, hm0, fun t htm => ?_⟩
  have h0 : ∀ j, 0 ≤ R j t := fun j => h.nonneg j t htm
  obtain ⟨j, _, hj⟩ := exists_max_image Finset.univ (fun j => R j t) univ_nonempty
  have hVj : V ≤ n * R j t ^ 3 := by
    rw [hV, ← h.volume_eq htm]
    refine (sum_le_card_nsmul _ _ (R j t ^ 3) fun k hk => ?_).trans_eq (by simp [hn])
    exact pow_le_pow_left₀ (h0 k) (hj k hk) 3
  have hjm : min 1 (V / n) ≤ R j t := by
    rcases le_total 1 (R j t) with h1 | h1
    · exact (min_le_left _ _).trans h1
    · refine (min_le_right _ _).trans ((div_le_iff₀' hn0).2 (hVj.trans ?_))
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (h0 j) h1 three_ne_zero) hn0.le
  have halive := h.exists_pos halive htm
  have hnum : (grainNumber fun j => R j t : ℝ) ≤ n :=
    Nat.cast_le.2 (card_le_univ _)
  refine div_le_div₀ (sum_nonneg fun k _ => h0 k) (hjm.trans ?_)
    (Nat.cast_pos.2 (grainNumber_pos halive)) hnum
  exact single_le_sum (f := fun k => R k t) (fun k _ => h0 k) (mem_univ j)

/-- **A grain that has vanished stays away**: it follows from the law of growth, because a small
grain has a radius below the mean radius, which is bounded from below by the volume. -/
theorem eq_zero_of_eq_zero (h : IsCoarsening α T R S) (hα : 0 < α) {i : ι} {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (hz : R i t₀ = 0) : R i t₁ = 0 := by
  by_contra hne
  have hsub : Icc t₀ t₁ ⊆ Icc 0 T := Icc_subset_Icc ht₀ ht₁
  have hpos₁ : 0 < R i t₁ := (h.nonneg i t₁ (hsub ⟨ht, le_rfl⟩)).lt_of_ne' hne
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht₀.trans (ht.trans ht₁)⟩
  have halive : ∃ j, 0 < R j 0 := by
    have hV : 0 < grainMoment 3 fun j => R j t₁ :=
      grainMoment_pos (fun j => h.nonneg j t₁ (hsub ⟨ht, le_rfl⟩)) ⟨i, hpos₁⟩ 3
    rw [h.volume_eq (hsub ⟨ht, le_rfl⟩)] at hV
    exact exists_pos_of_grainMoment_pos (fun j => h.nonneg j 0 h0T) three_ne_zero hV
  obtain ⟨m, hm0, hRc⟩ := h.exists_le_criticalRadius halive
  -- the last time at which the grain has no size
  have hc : ContinuousOn (R i) (Icc t₀ t₁) := (h.continuousOn i).mono hsub
  obtain ⟨s, ⟨hs, hs0⟩, hmax⟩ : ∃ s, IsGreatest (Icc t₀ t₁ ∩ R i ⁻¹' {0}) s :=
    (isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left).exists_isGreatest ⟨t₀, ⟨le_rfl, ht⟩, hz⟩
  have hst : s < t₁ := hs.2.lt_of_ne fun e => hne (e ▸ hs0)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousWithinAt_iff.1 (hc s hs) m hm0
  set u := min t₁ (s + δ / 2) with hu
  have hsu : s < u := lt_min hst (by linarith)
  have hut : u ≤ t₁ := min_le_left _ _
  have hsub' : Icc s u ⊆ Icc t₀ t₁ := Icc_subset_Icc hs.1 hut
  have hpos : ∀ x ∈ Ioc s t₁, 0 < R i x := fun x hx => by
    have hxm : x ∈ Icc t₀ t₁ := ⟨hs.1.trans hx.1.le, hx.2⟩
    exact (h.nonneg i x (hsub hxm)).lt_of_ne' fun e => hx.1.not_ge (hmax ⟨hxm, e⟩)
  have hanti : AntitoneOn (R i) (Icc s u) := by
    refine PhysicsMath.Mathematics.antitoneOn_of_hasDerivAt_nonpos_off_finite h.finite
      (hc.mono hsub') (f' := fun x => growthRate α (criticalRadius fun j => R j x) (R i x))
      (fun x hx hxS => ?_) fun x hx _ => ?_
    · exact h.hasDerivAt i x ⟨(ht₀.trans hs.1).trans_lt hx.1,
        hx.2.trans_le (hut.trans ht₁)⟩ hxS
    · have hxm := hsub' (Ioo_subset_Icc_self hx)
      have hxpos := hpos x ⟨hx.1, hx.2.le.trans hut⟩
      have hdist : dist x s < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
        have := hx.2.trans_le (min_le_right t₁ (s + δ / 2))
        linarith
      have hxm' : R i x < m := by
        have := hsmall hxm hdist
        rw [show R i s = 0 from hs0, Real.dist_0_eq_abs] at this
        exact (le_abs_self _).trans_lt this
      rw [growthRate, ite_eq_left hxpos]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hα.le hxpos.le)
        (sub_nonpos.2 (one_div_le_one_div_of_le hxpos (hxm'.le.trans (hRc x (hsub hxm)))))
  have := hanti ⟨le_rfl, hsu.le⟩ ⟨hsu.le, le_rfl⟩ hsu.le
  rw [show R i s = 0 from hs0] at this
  exact this.not_gt (hpos u ⟨hsu, hut⟩)

/-- **The surface of the grains** changes at the rate `−2α ∑ R_i (1/R_c − 1/R_i)²`. -/
theorem hasDerivAt_surface (h : IsCoarsening α T R S) (ht : t ∈ Ioo 0 T) (htS : t ∉ S) :
    HasDerivAt (fun s => grainMoment 2 fun i => R i s) (surfaceRate α fun i => R i t) t := by
  refine (IsGrainGrowth.hasDerivAt_moment h ht htS 0).congr_deriv ?_
  rw [← two_mul_sum_eq_surfaceRate α fun i => h.nonneg i t (Ioo_subset_Icc_self ht)]
  simp

/-- The rate of `M = ∑ R_i⁴`. -/
theorem hasDerivAt_fourthMoment (h : IsCoarsening α T R S) (ht : t ∈ Ioo 0 T) (htS : t ∉ S) :
    HasDerivAt (fun s => grainMoment 4 fun i => R i s) (momentRate α fun i => R i t) t := by
  refine (IsGrainGrowth.hasDerivAt_moment h ht htS 2).congr_deriv ?_
  rw [momentRate]
  norm_num

/-- **The bound of Kohn and Otto** for the grains. With the mean radius `r = V/E` (volume by
surface), `∫₀^T r^{-2} dt ≥ α^{-2/3} T^{1/3}/32`, that is
`(1/T) ∫₀^T r^{-2} ≥ (αT)^{-2/3}/32`, for `T ≥ (M(0)/V)³/(8α)`: in the mean over time the grains
do not grow faster than `t^{1/3}`. The constant does not depend on the number of grains. -/
theorem integral_surface_sq_ge (h : IsCoarsening α T R S) (hα : 0 < α) (hT0 : 0 ≤ T)
    (halive : ∃ i, 0 < R i 0)
    (hT : (grainMoment 4 (fun i => R i 0) / grainMoment 3 fun i => R i 0) ^ 3 / (8 * α) ≤ T) :
    α ^ (-(2 / 3) : ℝ) * T ^ (1 / 3 : ℝ) / 32
      ≤ ∫ t in (0 : ℝ)..T, (grainMoment 2 (fun i => R i t) / grainMoment 3 fun i => R i t) ^ 2 := by
  set V := grainMoment 3 fun i => R i 0 with hV
  have h0m : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0⟩
  have hVpos : 0 < V := grainMoment_pos (fun i => h.nonneg i 0 h0m) halive 3
  have hVt : ∀ t ∈ Icc 0 T, grainMoment 3 (fun i => R i t) = V := fun t ht => h.volume_eq ht
  have key := PhysicsMath.Mathematics.integral_sq_ge_of_dissipation
    (E := fun t => grainMoment 2 (fun i => R i t) / V)
    (L := fun t => grainMoment 4 (fun i => R i t) / V)
    (E' := fun t => surfaceRate α (fun i => R i t) / V)
    (L' := fun t => momentRate α (fun i => R i t) / V)
    (κ := 8 * α) (T := T) h.finite (by positivity) hT0
    ((IsGrainGrowth.continuousOn_moment h 2).div_const _)
    ((IsGrainGrowth.continuousOn_moment h 4).div_const _)
    (fun t ht htS => (h.hasDerivAt_surface ht htS).div_const _)
    (fun t ht htS => (h.hasDerivAt_fourthMoment ht htS).div_const _)
    (fun t ht _ => by
      have htI := Ioo_subset_Icc_self ht
      have := sq_momentRate_le hα (r := fun i => R i t) fun i => h.nonneg i t htI
      rw [hVt t htI] at this
      rw [div_pow, div_le_iff₀ (pow_pos hVpos 2)]
      refine this.trans_eq ?_
      field_simp)
    (fun t ht => div_pos (grainMoment_pos (fun i => h.nonneg i t ht) (h.exists_pos halive ht) 2)
      hVpos)
    (fun t ht => by
      have := sq_volume_le (r := fun i => R i t) fun i => h.nonneg i t ht
      rw [hVt t ht] at this
      rwa [div_mul_div_comm, one_le_div (mul_pos hVpos hVpos), ← sq])
    hT
  have h8 : (8 * α) ^ (-(2 / 3) : ℝ) = α ^ (-(2 / 3) : ℝ) / 4 := by
    have e : (8 : ℝ) ^ (-(2 / 3) : ℝ) = 1 / 4 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le,
        show (3 : ℝ) * -(2 / 3) = -2 by ring, Real.rpow_neg two_pos.le, Real.rpow_two]
      norm_num
    rw [Real.mul_rpow (by norm_num) hα.le, e]
    ring
  rw [h8] at key
  refine le_of_eq_of_le (by ring) (key.trans_eq (intervalIntegral.integral_congr fun t ht => ?_))
  rw [uIcc_of_le hT0] at ht
  simp only [hVt t ht]

end IsCoarsening

end PhysicsMath.StatisticalMechanics.Nucleation
