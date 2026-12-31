module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Sequences

/-!
# Jammed packings of hard spheres

A packing has free spheres `i` with centres `c i` and fixed spheres `k` (the walls) with centres
`w k`; no two spheres overlap. It is **jammed** if no other arrangement of the free spheres near
this one is free of overlap. A displacement `u` of the free spheres is **unjamming to first order**
if it moves no two touching spheres towards each other: `(c j - c i) · (u j - u i) ≥ 0`, and
`(c i - w k) · u i ≥ 0` for contacts with a wall.

Hard spheres have a special property: such a `u` is a motion, not only to first order. Along
`c + t u`, `t ≥ 0`, spheres that touch never overlap. Hence (Connelly) a packing is jammed exactly
if only `u = 0` is unjamming to first order.

## Physical assumptions
The spheres are impenetrable and rigid, without friction; no forces are involved here. The walls
are spheres that do not move.

## Main definitions
- `Packing E ι κ`, `Packing.Admissible`, `Packing.IsJammed`, `Packing.IsUnjamming`

## Main results
- `Packing.le_norm_of_isUnjamming`: a first-order motion separates touching spheres for good
- `Packing.isJammed_iff`: **Connelly's criterion**

## Not covered
The density of random close packing; soft spheres and their behaviour above the jamming point;
collective, strict and local jamming for periodic boundary conditions.

## References
- R. Connelly, *Rigidity of packings*, Eur. J. Combin. **29**, 1862 (2008)
- A. Donev, S. Torquato, F. H. Stillinger, R. Connelly, *Jamming in hard sphere and disk
  packings*, J. Appl. Phys. **95**, 989 (2004)
- A. J. Liu, S. R. Nagel, *Jamming is not just cool any more*, Nature **396**, 21 (1998)
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

namespace PhysicsMath.SoftMatter.Jamming

/-- A **packing of hard spheres**: free spheres `ι` and fixed spheres `κ` (walls) in the space
`E`, without overlap. -/
structure Packing (E : Type*) [NormedAddCommGroup E] (ι κ : Type*) where
  /-- The centres of the free spheres. -/
  center : ι → E
  /-- The centres of the fixed spheres. -/
  wall : κ → E
  /-- The radii of all spheres. -/
  radius : ι ⊕ κ → ℝ
  /-- The radii are positive. -/
  radius_pos : ∀ a, 0 < radius a
  /-- Free spheres do not overlap. -/
  le_dist_free : ∀ i j, i ≠ j →
    radius (.inl i) + radius (.inl j) ≤ ‖center j - center i‖
  /-- Free spheres do not overlap fixed ones. -/
  le_dist_wall : ∀ i k, radius (.inl i) + radius (.inr k) ≤ ‖center i - wall k‖

namespace Packing

variable {E ι κ : Type*} [NormedAddCommGroup E] (P : Packing E ι κ)

/-- The free spheres `i` and `j` touch. -/
def Touching (i j : ι) : Prop :=
  ‖P.center j - P.center i‖ = P.radius (.inl i) + P.radius (.inl j)

/-- The free sphere `i` touches the fixed sphere `k`. -/
def TouchingWall (i : ι) (k : κ) : Prop :=
  ‖P.center i - P.wall k‖ = P.radius (.inl i) + P.radius (.inr k)

theorem Touching.symm {P : Packing E ι κ} {i j : ι} (h : P.Touching i j) : P.Touching j i := by
  rw [Touching, norm_sub_rev, add_comm]
  exact h

/-- The arrangement `q` of the free spheres is free of overlap. -/
structure Admissible (q : ι → E) : Prop where
  /-- Free spheres do not overlap. -/
  free : ∀ i j, i ≠ j → P.radius (.inl i) + P.radius (.inl j) ≤ ‖q j - q i‖
  /-- Free spheres do not overlap fixed ones. -/
  wall : ∀ i k, P.radius (.inl i) + P.radius (.inr k) ≤ ‖q i - P.wall k‖

theorem admissible_center : P.Admissible P.center := ⟨P.le_dist_free, P.le_dist_wall⟩

/-- The packing is **jammed**: it is the only arrangement without overlap in a neighbourhood. -/
def IsJammed : Prop := ∀ᶠ q in 𝓝 P.center, P.Admissible q → q = P.center

variable [InnerProductSpace ℝ E]

/-- The displacement `u` moves no two touching spheres towards each other, to first order. -/
structure IsUnjamming (u : ι → E) : Prop where
  /-- Contacts between free spheres. -/
  free : ∀ i j, i ≠ j → P.Touching i j → 0 ≤ ⟪P.center j - P.center i, u j - u i⟫_ℝ
  /-- Contacts with fixed spheres. -/
  wall : ∀ i k, P.TouchingWall i k → 0 ≤ ⟪P.center i - P.wall k, u i⟫_ℝ

/-- A displacement `v` with `x · v ≥ 0` does not shorten `x`. -/
private theorem norm_le_norm_add {x v : E} (h : 0 ≤ ⟪x, v⟫_ℝ) : ‖x‖ ≤ ‖x + v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_add_sq_real]
  nlinarith [sq_nonneg ‖v‖]

/-- **A motion that separates contacts to first order separates them for good**: along
`c + t u` with `t ≥ 0` touching spheres do not overlap. -/
theorem le_norm_of_isUnjamming {u : ι → E} (hu : P.IsUnjamming u) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i j, i ≠ j → P.Touching i j → P.radius (.inl i) + P.radius (.inl j)
      ≤ ‖(P.center j + t • u j) - (P.center i + t • u i)‖) ∧
    ∀ i k, P.TouchingWall i k →
      P.radius (.inl i) + P.radius (.inr k) ≤ ‖(P.center i + t • u i) - P.wall k‖ := by
  refine ⟨fun i j hij h => ?_, fun i k h => ?_⟩
  · have e : (P.center j + t • u j) - (P.center i + t • u i)
        = (P.center j - P.center i) + t • (u j - u i) := by
      rw [smul_sub]
      abel
    rw [e, ← h]
    refine norm_le_norm_add ?_
    rw [real_inner_smul_right]
    exact mul_nonneg ht (hu.free i j hij h)
  · have e : (P.center i + t • u i) - P.wall k = (P.center i - P.wall k) + t • u i := by abel
    rw [e, ← h]
    refine norm_le_norm_add ?_
    rw [real_inner_smul_right]
    exact mul_nonneg ht (hu.wall i k h)

variable [Finite ι] [Finite κ]

/-- A first-order unjamming displacement leads to arrangements without overlap. -/
theorem eventually_admissible_of_isUnjamming {u : ι → E} (hu : P.IsUnjamming u) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), P.Admissible (fun i => P.center i + t • u i) := by
  have cont : ∀ (f : ℝ → ℝ) (a : ℝ), Continuous f → (f 0 = a → ∀ t, 0 ≤ t → a ≤ f t) →
      a ≤ f 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), a ≤ f t := by
    intro f a hf h h0
    rcases h0.eq_or_lt with h1 | h1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact h h1.symm t (le_of_lt ht)
    · have h2 := (hf.tendsto 0).eventually_const_lt h1
      exact nhdsWithin_le_nhds (h2.mono fun t ht => ht.le)
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → P.radius (.inl i) + P.radius (.inl j)
      ≤ ‖(P.center j + t • u j) - (P.center i + t • u i)‖ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2
      fun hij => cont _ _ (by fun_prop) (fun h t ht => ?_) (by simpa using P.le_dist_free i j hij)
    simp only [zero_smul, add_zero] at h
    exact (P.le_norm_of_isUnjamming hu ht).1 i j hij h
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i k, P.radius (.inl i) + P.radius (.inr k)
      ≤ ‖(P.center i + t • u i) - P.wall k‖ := by
    refine eventually_all.2 fun i => eventually_all.2 fun k =>
      cont _ _ (by fun_prop) (fun h t ht => ?_) (by simpa using P.le_dist_wall i k)
    simp only [zero_smul, add_zero] at h
    exact (P.le_norm_of_isUnjamming hu ht).2 i k h
  filter_upwards [h1, h2] with t h1 h2
  exact ⟨h1, h2⟩

/-- A jammed packing has no first-order unjamming displacement. -/
theorem IsJammed.eq_zero_of_isUnjamming {P : Packing E ι κ} (hP : P.IsJammed) {u : ι → E}
    (hu : P.IsUnjamming u) : u = 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  have lim : Tendsto (fun t : ℝ => fun i => P.center i + t • u i) (𝓝[>] 0) (𝓝 P.center) := by
    have h : Continuous fun t : ℝ => fun i => P.center i + t • u i := by fun_prop
    have h0 := h.tendsto 0
    simp only [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (((lim.eventually hP).and
    (P.eventually_admissible_of_isUnjamming hu)).and self_mem_nhdsWithin).exists
  funext i
  have h3 := congrFun (h1 h2) i
  rw [add_eq_left, smul_eq_zero] at h3
  exact h3.resolve_left (ne_of_gt ht)

/-- A limit direction of arrangements without overlap: if `x + τ n • w n` is not shorter than `x`,
where `τ n → 0` from above and `w n → v`, then `x · v ≥ 0`. -/
private theorem inner_nonneg_of_norm_le {x v : E} {w : ℕ → E} {τ : ℕ → ℝ} (hτ : ∀ n, 0 < τ n)
    (hτ0 : Tendsto τ atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 v))
    (h : ∀ᶠ n in atTop, ‖x‖ ≤ ‖x + τ n • w n‖) : 0 ≤ ⟪x, v⟫_ℝ := by
  have lim : Tendsto (fun n => 2 * ⟪x, w n⟫_ℝ + τ n * ‖w n‖ ^ 2) atTop (𝓝 (2 * ⟪x, v⟫_ℝ)) := by
    have h1 := ((tendsto_const_nhds (x := x)).inner hw).const_mul (2 : ℝ)
    have h2 := hτ0.mul (hw.norm.pow 2)
    simpa using h1.add h2
  have h3 : 0 ≤ 2 * ⟪x, v⟫_ℝ := by
    refine ge_of_tendsto lim (h.mono fun n hn => ?_)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (hτ n).le] at h4
    refine nonneg_of_mul_nonneg_right ?_ (hτ n)
    nlinarith
  linarith

variable [FiniteDimensional ℝ E]

/-- **Connelly's criterion**: a packing of hard spheres is jammed exactly if no displacement
other than zero keeps touching spheres from approaching each other to first order. -/
theorem isJammed_iff : P.IsJammed ↔ ∀ u, P.IsUnjamming u → u = 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun h u hu => h.eq_zero_of_isUnjamming hu, fun h => ?_⟩
  by_contra hP
  rw [IsJammed, not_eventually] at hP
  obtain ⟨q, hq, hqP⟩ := exists_seq_forall_of_frequently hP
  simp only [Classical.not_imp] at hqP
  set τ : ℕ → ℝ := fun n => ‖q n - P.center‖ with hτdef
  have hτ : ∀ n, 0 < τ n := fun n => norm_pos_iff.2 (sub_ne_zero.2 (hqP n).2)
  have hτ0 : Tendsto τ atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hq
  set d : ℕ → ι → E := fun n => (τ n)⁻¹ • (q n - P.center) with hd
  have hd1 : ∀ n, d n ∈ Metric.sphere (0 : ι → E) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm, hd, norm_smul, norm_inv, Real.norm_of_nonneg (hτ n).le]
    exact inv_mul_cancel₀ (hτ n).ne'
  obtain ⟨u, hu1, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ι → E) 1).tendsto_subseq hd1
  have hq' : ∀ n i, q n i = P.center i + τ n • d n i := by
    intro n i
    simp only [hd, Pi.smul_apply, Pi.sub_apply, smul_inv_smul₀ (hτ n).ne']
    abel
  have hu : P.IsUnjamming u := by
    refine ⟨fun i j hij ht => ?_, fun i k ht => ?_⟩
    · refine inner_nonneg_of_norm_le (τ := τ ∘ φ) (w := fun n => d (φ n) j - d (φ n) i)
        (fun n => hτ _) (hτ0.comp hφ.tendsto_atTop)
        ((tendsto_pi_nhds.1 hlim j).sub (tendsto_pi_nhds.1 hlim i))
        (Eventually.of_forall fun n => ?_)
      have h1 := (hqP (φ n)).1.free i j hij
      rw [hq', hq'] at h1
      rw [ht]
      refine h1.trans_eq (congrArg _ ?_)
      rw [Function.comp_apply, smul_sub]
      abel
    · refine inner_nonneg_of_norm_le (τ := τ ∘ φ) (w := fun n => d (φ n) i) (fun n => hτ _)
        (hτ0.comp hφ.tendsto_atTop) (tendsto_pi_nhds.1 hlim i) (Eventually.of_forall fun n => ?_)
      have h1 := (hqP (φ n)).1.wall i k
      rw [hq'] at h1
      rw [ht]
      refine h1.trans_eq (congrArg _ ?_)
      rw [Function.comp_apply]
      abel
  rw [h u hu, mem_sphere_zero_iff_norm, norm_zero] at hu1
  exact zero_ne_one hu1

end Packing

end PhysicsMath.SoftMatter.Jamming
