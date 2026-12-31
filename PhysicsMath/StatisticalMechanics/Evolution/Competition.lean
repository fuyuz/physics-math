module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.HalfLineODE
public import PhysicsMath.Mathematics.StrictMaximumStability
public import PhysicsMath.Mathematics.SublevelLog

/-!
# Two species that compete for the same resource

`x' = x (1 - x - α y)`, `y' = ρ y (1 - y - β x)`: each population is measured in units of its own
capacity, and `α`, `β` say how much one kind takes away from the other. For `0 ≤ α, β < 1` the two
can coexist: the state `x* = (1 - α)/(1 - α β)`, `y* = (1 - β)/(1 - α β)` is stable, and every
positive solution tends to it. For `α < 1 < β` there is no state with both kinds.

## Physical assumptions
The growth rates are inputs that describe the two populations, which are large.

## Main definitions
- `SolvesCompetition α β ρ x y`, `coexistenceState α β`
- `competitionDistance`: Lyapunov's function

## Main results
- `coexistenceState_fixed`: it lies in the open quadrant and is at rest
- `tendsto_coexistenceState`: **every positive solution tends to it**
- `coexistenceState_stable`: a solution that starts close to it stays close
- `not_exists_coexistence`: none for `α < 1 < β`

Not covered: existence of the solutions, `α, β > 1`.

## References
- A. J. Lotka, *Analytical Note on Certain Rhythmic Relations in Organic Systems*, Proc. Natl.
  Acad. Sci. **6**, 410 (1920), doi 10.1073/pnas.6.7.410
- V. Volterra, *Fluctuations in the Abundance of a Species considered Mathematically*, Nature
  **118**, 558 (1926), doi 10.1038/118558a0
-/

@[expose] public section

open Set Real Filter Metric
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Evolution

open Mathematics

variable {α β ρ : ℝ} {x y : ℝ → ℝ}

/-- **Two competing species** for all times `t ≥ 0`, both present at the start. -/
structure SolvesCompetition (α β ρ : ℝ) (x y : ℝ → ℝ) : Prop where
  /-- The first kind is limited by itself and by the second. -/
  first : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (x t * (1 - x t - α * y t)) (Ici 0) t
  /-- The second kind is limited by itself and by the first. -/
  second : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (ρ * y t * (1 - y t - β * x t)) (Ici 0) t
  /-- The first kind is present. -/
  first_pos : 0 < x 0
  /-- The second kind is present. -/
  second_pos : 0 < y 0

/-- The state in which both kinds live. -/
noncomputable def coexistenceState (α β : ℝ) : ℝ × ℝ :=
  ((1 - α) / (1 - α * β), (1 - β) / (1 - α * β))

private theorem one_sub_mul_pos (hα : α < 1) (hβ0 : 0 ≤ β) (hβ : β < 1) : 0 < 1 - α * β := by
  have h1 := mul_le_mul_of_nonneg_right hα.le hβ0
  linarith

/-- The coexistence state lies in the open quadrant and is at rest. -/
theorem coexistenceState_fixed (hα : α < 1) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    0 < (coexistenceState α β).1 ∧ 0 < (coexistenceState α β).2
      ∧ 1 - (coexistenceState α β).1 - α * (coexistenceState α β).2 = 0
      ∧ 1 - (coexistenceState α β).2 - β * (coexistenceState α β).1 = 0 := by
  have h := one_sub_mul_pos hα hβ0 hβ
  have h' := h.ne'
  have h'' : 1 - β * α ≠ 0 := by rwa [mul_comm]
  refine ⟨div_pos (sub_pos.2 hα) h, div_pos (sub_pos.2 hβ) h, ?_, ?_⟩ <;>
  · simp only [coexistenceState]
    field_simp
    ring

/-- **No coexistence** if the first kind takes more from the second than it takes from itself,
and not conversely. -/
theorem not_exists_coexistence (hα : α < 1) (hβ : 1 < β) :
    ¬ ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ 1 - u - α * v = 0 ∧ 1 - v - β * u = 0 := by
  rintro ⟨u, v, hu, hv, h1, h2⟩
  have h3 : v * (α * β - 1) = β - 1 := by linear_combination h2 - β * h1
  have h4 : u * (α * β - 1) = α - 1 := by linear_combination h1 - α * h2
  rcases le_or_gt (α * β - 1) 0 with h | h
  · have := mul_nonpos_of_nonneg_of_nonpos hv.le h
    linarith
  · have := mul_pos hu h
    linarith

/-- **Lyapunov's function** `(x - x* log x) + (y - y* log y)/ρ`. -/
noncomputable def competitionDistance (α β ρ : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 - (coexistenceState α β).1 * log z.1
    + (z.2 - (coexistenceState α β).2 * log z.2) / ρ

/-- The rate `X² + (α + β) X Y + Y²` at which it decreases. -/
private noncomputable def dissipation (α β : ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1 - (coexistenceState α β).1) ^ 2
    + (α + β) * (z.1 - (coexistenceState α β).1) * (z.2 - (coexistenceState α β).2)
    + (z.2 - (coexistenceState α β).2) ^ 2

private theorem dissipation_pos (hα0 : 0 ≤ α) (hα : α < 1) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (z : ℝ × ℝ) : 0 ≤ dissipation α β z ∧ (z ≠ coexistenceState α β → 0 < dissipation α β z) := by
  set X := z.1 - (coexistenceState α β).1 with hX
  set Y := z.2 - (coexistenceState α β).2 with hY
  have e : dissipation α β z
      = (X + (α + β) / 2 * Y) ^ 2 + (1 - ((α + β) / 2) ^ 2) * Y ^ 2 := by
    rw [dissipation]
    ring
  have h1 : 0 < 1 - ((α + β) / 2) ^ 2 := by
    have : ((α + β) / 2) ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    linarith
  rw [e]
  refine ⟨add_nonneg (sq_nonneg _) (mul_nonneg h1.le (sq_nonneg _)), fun hz => ?_⟩
  by_cases h : Y = 0
  · have hX0 : X ≠ 0 := fun h0 => hz (Prod.ext (sub_eq_zero.1 h0) (sub_eq_zero.1 h))
    rw [h, mul_zero, add_zero]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hX0)
      (mul_nonneg h1.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h1 (sq_pos_of_ne_zero h))

/-- `u - p log u` has its only minimum at `p`. -/
private theorem sub_mul_log_min {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    p - p * log p ≤ u - p * log u ∧ (u ≠ p → p - p * log p < u - p * log u) := by
  have e : p * (u / p - 1) = u - p := by field_simp
  have hlog : log (u / p) = log u - log p := log_div hu.ne' hp.ne'
  refine ⟨?_, fun h => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu hp)) hp.le
    rw [e, hlog, mul_sub] at h1
    linarith
  · have h1 := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hu hp)
      (by rwa [Ne, div_eq_one_iff_eq hp.ne'])) hp
    rw [e, hlog, mul_sub] at h1
    linarith

private theorem competitionDistance_min (hα : α < 1) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hρ : 0 < ρ) {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : 0 < z.2) (hne : z ≠ coexistenceState α β) :
    competitionDistance α β ρ (coexistenceState α β) < competitionDistance α β ρ z := by
  obtain ⟨hp, hq, -, -⟩ := coexistenceState_fixed hα hβ0 hβ
  have a := sub_mul_log_min hp h1
  have b := sub_mul_log_min hq h2
  unfold competitionDistance
  by_cases h : z.1 = (coexistenceState α β).1
  · have h' : z.2 ≠ (coexistenceState α β).2 := fun h' => hne (Prod.ext h h')
    exact add_lt_add_of_le_of_lt a.1 (div_lt_div_of_pos_right (b.2 h') hρ)
  · exact add_lt_add_of_lt_of_le (a.2 h) (div_le_div_of_nonneg_right b.1 hρ.le)

/-- The part of the open quadrant where the function is at most `K` is compact. -/
private theorem isCompact_sublevel (hα : α < 1) (hβ0 : 0 ≤ β) (hβ : β < 1) (hρ : 0 < ρ)
    (K : ℝ) : IsCompact {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ competitionDistance α β ρ z ≤ K} := by
  obtain ⟨hp, hq, -, -⟩ := coexistenceState_fixed hα hβ0 hβ
  set p := (coexistenceState α β).1 with hpdef
  set q := (coexistenceState α β).2 with hqdef
  set X := K - (q - q * log q) / ρ with hX
  set Y := ρ * (K - (p - p * log p)) with hY
  set B : Set (ℝ × ℝ) :=
    Icc (exp (-X / p)) (2 * (X + p * log (2 * p / 1) - p) / 1)
      ×ˢ Icc (exp (-Y / q)) (2 * (Y + q * log (2 * q / 1) - q) / 1) with hB
  have hsub : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ competitionDistance α β ρ z ≤ K}
      = B ∩ competitionDistance α β ρ ⁻¹' Iic K := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨?_, ?_⟩, h3⟩
      all_goals rw [competitionDistance, ← hpdef, ← hqdef] at h3
      · refine mem_Icc_of_mul_sub_mul_log_le one_pos hp h1 ?_
        have := div_le_div_of_nonneg_right (sub_mul_log_min hq h2).1 hρ.le
        rw [one_mul]
        linarith
      · refine mem_Icc_of_mul_sub_mul_log_le one_pos hq h2 ?_
        have h4 := (sub_mul_log_min hp h1).1
        have h5 : (z.2 - q * log z.2) / ρ ≤ K - (p - p * log p) := by linarith
        rw [div_le_iff₀' hρ] at h5
        rwa [one_mul]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨(exp_pos _).trans_le h1.1, (exp_pos _).trans_le h2.1, h3⟩
  rw [hsub]
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (competitionDistance α β ρ) B := by
    have h1 : ∀ z ∈ B, z.1 ≠ 0 := fun z hz => ((exp_pos _).trans_le hz.1.1).ne'
    have h2 : ∀ z ∈ B, z.2 ≠ 0 := fun z hz => ((exp_pos _).trans_le hz.2.1).ne'
    exact (continuousOn_fst.sub (continuousOn_const.mul (continuousOn_fst.log h1))).add
      ((continuousOn_snd.sub (continuousOn_const.mul (continuousOn_snd.log h2))).div_const ρ)
  exact hBc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hBc.isClosed isClosed_Iic)
    inter_subset_left

namespace SolvesCompetition

variable (h : SolvesCompetition α β ρ x y)
include h

theorem pos {t : ℝ} (ht : 0 ≤ t) : 0 < x t ∧ 0 < y t := by
  have hx : ContinuousOn x (Ici 0) := fun s hs => (h.first s hs).continuousWithinAt
  have hy : ContinuousOn y (Ici 0) := fun s hs => (h.second s hs).continuousWithinAt
  constructor
  · rw [eq_mul_exp_of_hasDerivWithinAt (c := fun s => 1 - x s - α * y s) (w := x)
      ((continuousOn_const.sub hx).sub (continuousOn_const.mul hy))
      (fun s hs => (h.first s hs).congr_deriv (mul_comm _ _)) ht]
    exact mul_pos h.first_pos (exp_pos _)
  · rw [eq_mul_exp_of_hasDerivWithinAt (c := fun s => ρ * (1 - y s - β * x s)) (w := y)
      (continuousOn_const.mul ((continuousOn_const.sub hy).sub (continuousOn_const.mul hx)))
      (fun s hs => (h.second s hs).congr_deriv (by ring)) ht]
    exact mul_pos h.second_pos (exp_pos _)

/-- Lyapunov's function decreases at the rate `X² + (α + β) X Y + Y²`. -/
private theorem hasDerivWithinAt_distance (hα : α < 1) (hβ0 : 0 ≤ β) (hβ : β < 1) (hρ : ρ ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun s => -competitionDistance α β ρ (x s, y s))
      (dissipation α β (x t, y t)) (Ici 0) t := by
  obtain ⟨-, -, e1, e2⟩ := coexistenceState_fixed hα hβ0 hβ
  set p := (coexistenceState α β).1 with hpdef
  set q := (coexistenceState α β).2 with hqdef
  obtain ⟨hx, hy⟩ := h.pos ht
  have d1 := (h.first t ht).sub (((h.first t ht).log hx.ne').const_mul p)
  have d2 := ((h.second t ht).sub (((h.second t ht).log hy.ne').const_mul q)).div_const ρ
  refine (d1.add d2).neg.congr_deriv ?_
  rw [dissipation, ← hpdef, ← hqdef]
  have hx' := hx.ne'
  have hy' := hy.ne'
  have a1 : (1 : ℝ) = p + α * q := by linarith
  have a2 : (1 : ℝ) = q + β * p := by linarith
  field_simp
  linear_combination (-(x t - p)) * a1 - (y t - q) * a2

/-- **Every positive solution tends to the coexistence state.** -/
theorem tendsto_coexistenceState (hα0 : 0 ≤ α) (hα : α < 1) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hρ : 0 < ρ) : Tendsto (fun t => (x t, y t)) atTop (𝓝 (coexistenceState α β)) := by
  set S := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2
    ∧ competitionDistance α β ρ z ≤ competitionDistance α β ρ (x 0, y 0)} with hS
  have hSc : IsCompact S := isCompact_sublevel hα hβ0 hβ hρ _
  have h1 : ∀ z ∈ S, z.1 ≠ 0 := fun z hz => hz.1.ne'
  have h2 : ∀ z ∈ S, z.2 ≠ 0 := fun z hz => hz.2.1.ne'
  have hc : ContinuousOn (fun z => -competitionDistance α β ρ z) S :=
    ((continuousOn_fst.sub (continuousOn_const.mul (continuousOn_fst.log h1))).add
      ((continuousOn_snd.sub (continuousOn_const.mul
        (continuousOn_snd.log h2))).div_const ρ)).neg
  have hDc : Continuous (dissipation α β) := by
    unfold dissipation
    fun_prop
  -- the function does not increase
  have hanti : AntitoneOn (fun s => competitionDistance α β ρ (x s, y s)) (Ici 0) := by
    have hm : MonotoneOn (fun s => -competitionDistance α β ρ (x s, y s)) (Ici 0) := by
      have hd := fun s (hs : (0 : ℝ) ≤ s) => h.hasDerivWithinAt_distance hα hβ0 hβ hρ.ne' hs
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun s hs => (hd s hs).continuousWithinAt)
        (f' := fun s => dissipation α β (x s, y s)) (fun s hs => ?_) fun s _ => ?_
      · rw [interior_Ici] at hs ⊢
        exact (hd s (le_of_lt hs)).mono Ioi_subset_Ici_self
      · exact (dissipation_pos hα0 hα hβ0 hβ _).1
    exact fun a ha b hb hab => neg_le_neg_iff.1 (hm ha hb hab)
  refine tendsto_of_strict_maximum (p := coexistenceState α β) hSc hc hDc.continuousOn
    (fun z hz hne => neg_lt_neg (competitionDistance_min hα hβ0 hβ hρ hz.1 hz.2.1 hne))
    (fun z _ => (dissipation_pos hα0 hα hβ0 hβ z).1)
    (fun z _ => (dissipation_pos hα0 hα hβ0 hβ z).2) (fun t ht => ?_)
    fun t ht => h.hasDerivWithinAt_distance hα hβ0 hβ hρ.ne' ht
  exact ⟨(h.pos ht).1, (h.pos ht).2, hanti self_mem_Ici ht ht⟩

end SolvesCompetition

/-- **The coexistence state is stable**: a solution that starts close to it stays close. -/
theorem coexistenceState_stable (hα0 : 0 ≤ α) (hα : α < 1) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℝ → ℝ, SolvesCompetition α β ρ x y →
      dist (x 0, y 0) (coexistenceState α β) < δ →
      ∀ t, 0 ≤ t → dist (x t, y t) (coexistenceState α β) < ε := by
  set P := coexistenceState α β with hP
  obtain ⟨hp, hq, -, -⟩ := coexistenceState_fixed hα hβ0 hβ
  rw [← hP] at hp hq
  -- a sublevel set around the state, and the function on it
  set K := competitionDistance α β ρ P + 1 with hK
  set S := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ competitionDistance α β ρ z ≤ K} with hS
  have hPS : P ∈ S := ⟨hp, hq, (lt_add_one _).le⟩
  have h1 : ∀ z ∈ S, z.1 ≠ 0 := fun z hz => hz.1.ne'
  have h2 : ∀ z ∈ S, z.2 ≠ 0 := fun z hz => hz.2.1.ne'
  have hc : ContinuousOn (fun z => -competitionDistance α β ρ z) S :=
    ((continuousOn_fst.sub (continuousOn_const.mul (continuousOn_fst.log h1))).add
      ((continuousOn_snd.sub (continuousOn_const.mul
        (continuousOn_snd.log h2))).div_const ρ)).neg
  have hDc : Continuous (dissipation α β) := by
    unfold dissipation
    fun_prop
  obtain ⟨δ, hδ, hstab⟩ := exists_forall_tendsto_of_strict_maximum (p := P)
    (isCompact_sublevel hα hβ0 hβ hρ K) hPS hc hDc.continuousOn hε
    (fun z hz _ hne => neg_lt_neg (competitionDistance_min hα hβ0 hβ hρ hz.1 hz.2.1 hne))
    (fun z _ _ => (dissipation_pos hα0 hα hβ0 hβ z).1)
    (fun z _ _ => (dissipation_pos hα0 hα hβ0 hβ z).2)
  -- close to the state the function is below the level
  have hnear : ∀ᶠ z in 𝓝 P, competitionDistance α β ρ z < K := by
    have hcP : ContinuousAt (competitionDistance α β ρ) P :=
      (continuousAt_fst.sub (continuousAt_const.mul (continuousAt_fst.log hp.ne'))).add
        ((continuousAt_snd.sub (continuousAt_const.mul
          (continuousAt_snd.log hq.ne'))).div_const ρ)
    exact hcP.tendsto.eventually_lt_const (lt_add_one _)
  obtain ⟨δ', hδ', hK'⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨min δ δ', lt_min hδ hδ', fun x y h h0 => ?_⟩
  have h00 : (x 0, y 0) ∈ S :=
    ⟨h.first_pos, h.second_pos, (hK' (h0.trans_le (min_le_right _ _))).le⟩
  -- the solution stays in the sublevel set
  have hmem : ∀ t, 0 ≤ t → (x t, y t) ∈ S := by
    intro t ht
    have hm : MonotoneOn (fun s => -competitionDistance α β ρ (x s, y s)) (Ici 0) := by
      have hd := fun s (hs : (0 : ℝ) ≤ s) => h.hasDerivWithinAt_distance hα hβ0 hβ hρ.ne' hs
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun s hs => (hd s hs).continuousWithinAt)
        (f' := fun s => dissipation α β (x s, y s)) (fun s hs => ?_) fun s _ => ?_
      · rw [interior_Ici] at hs ⊢
        exact (hd s (le_of_lt hs)).mono Ioi_subset_Ici_self
      · exact (dissipation_pos hα0 hα hβ0 hβ _).1
    exact ⟨(h.pos ht).1, (h.pos ht).2, (neg_le_neg_iff.1 (hm self_mem_Ici ht ht)).trans h00.2.2⟩
  have hxc : ContinuousOn (fun s => (x s, y s)) (Ici 0) := fun s hs =>
    (h.first s hs).continuousWithinAt.prodMk (h.second s hs).continuousWithinAt
  exact (hstab (fun s => (x s, y s)) hxc hmem
    (fun t ht => h.hasDerivWithinAt_distance hα hβ0 hβ hρ.ne' ht)
    (h0.trans_le (min_le_left _ _))).1

end PhysicsMath.StatisticalMechanics.Evolution
