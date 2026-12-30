module

public import Mathlib.Data.Set.Card
public import PhysicsMath.CondensedMatter.Micromagnetism.StonerWohlfarthQuadrant

/-!
# The astroid of Stoner and Wohlfarth

A single-domain particle with an easy axis in an applied field. With the angle `θ` between the
magnetization and the axis and the field `(h_∥, h_⊥)` in units of the anisotropy field, the energy
is `e(θ) = ½ sin² θ - h_∥ cos θ - h_⊥ sin θ`. For `h_∥, h_⊥ ≠ 0` it has in one period four
critical points, two of them local minima, if `|h_∥|^(2/3) + |h_⊥|^(2/3) < 1`, and two critical
points, one of them a local minimum, if the sum is larger than `1`: there is hysteresis inside the
**astroid**.

## Physical assumptions
The energy `e` is an input that describes the model: uniform magnetization, uniaxial anisotropy.

Not covered: the boundary of the astroid, non-uniform reversal, and the dynamics of the reversal
(see `Switching.lean`) or its activation by noise (see `ThermalReversal.lean`).

## Main results
- `ncard_criticalPoints_of_lt_one`, `ncard_minima_of_lt_one`
- `ncard_criticalPoints_of_one_lt`, `ncard_minima_of_one_lt`
- `isLocalMin_pi_iff`: on the axis the reversed state is a local minimum exactly for `h_∥ < 1`

## References
- E. C. Stoner, E. P. Wohlfarth, *A mechanism of magnetic hysteresis in heterogeneous alloys*,
  Philos. Trans. R. Soc. Lond. A **240**, 599 (1948)
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The critical points of the energy in one period `(-π, π]`. -/
def criticalAngles (hpar hperp : ℝ) : Set ℝ :=
  {θ | θ ∈ Ioc (-π) π ∧ deriv (stonerWohlfarth hpar hperp) θ = 0}

/-- The local minima of the energy in one period `(-π, π]`. -/
def minimumAngles (hpar hperp : ℝ) : Set ℝ :=
  {θ | θ ∈ Ioc (-π) π ∧ IsLocalMin (stonerWohlfarth hpar hperp) θ}

/-! ### The whole period -/

/-- The four quadrants of the period: `θ = φ, π - φ, φ - π, -φ` with `0 < φ < π/2`. -/
private theorem energy_reflect (p q φ : ℝ) :
    stonerWohlfarth p q (π - φ) = stonerWohlfarth (-p) q φ ∧
      stonerWohlfarth p q (φ - π) = stonerWohlfarth (-p) (-q) φ ∧
      stonerWohlfarth p q (-φ) = stonerWohlfarth p (-q) φ := by
  simp only [stonerWohlfarth, sin_pi_sub, cos_pi_sub, sin_sub_pi, cos_sub_pi, sin_neg, cos_neg]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Splitting a set of angles that is compatible with the reflections into its four quadrants. -/
private theorem ncard_period {T : Set ℝ} {A B C D : Set ℝ}
    (hA : A ⊆ Ioo 0 (π / 2)) (hB : B ⊆ Ioo 0 (π / 2)) (hC : C ⊆ Ioo 0 (π / 2))
    (hD : D ⊆ Ioo 0 (π / 2)) (hAf : A.Finite) (hBf : B.Finite) (hCf : C.Finite) (hDf : D.Finite)
    (hT : T = A ∪ (π - ·) '' B ∪ (· - π) '' C ∪ Neg.neg '' D) :
    T.ncard = A.ncard + B.ncard + C.ncard + D.ncard := by
  have hπ := pi_pos
  have h1 : Disjoint A ((π - ·) '' B) := by
    rw [disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    linarith [(hA hx).2, (hB hy).2]
  have h2 : Disjoint (A ∪ (π - ·) '' B) ((· - π) '' C) := by
    rw [disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    rcases hx with hx | ⟨z, hz, e⟩
    · linarith [(hA hx).1, (hC hy).2]
    · have e' : π - z = y - π := e
      linarith [(hB hz).2, (hC hy).2]
  have h3 : Disjoint (A ∪ (π - ·) '' B ∪ (· - π) '' C) (Neg.neg '' D) := by
    rw [disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    rcases hx with (hx | ⟨z, hz, e⟩) | ⟨z, hz, e⟩
    · linarith [(hA hx).1, (hD hy).1]
    · have e' : π - z = -y := e
      linarith [(hB hz).2, (hD hy).1]
    · have e' : z - π = -y := e
      linarith [(hC hz).2, (hD hy).2]
  rw [hT, ncard_union_eq h3 ((hAf.union (hBf.image _)).union (hCf.image _)) (hDf.image _),
    ncard_union_eq h2 (hAf.union (hBf.image _)) (hCf.image _),
    ncard_union_eq h1 hAf (hBf.image _), ncard_image_of_injective _ sub_right_injective,
    ncard_image_of_injective _ sub_left_injective, ncard_image_of_injective _ neg_injective]

/-- A set of angles in the period that avoids the axes, split into quadrants. -/
private theorem eq_union_quadrants {P : ℝ → Prop} {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hP : ∀ θ, P θ → deriv (stonerWohlfarth p q) θ = 0) :
    {θ | θ ∈ Ioc (-π) π ∧ P θ}
      = {φ | φ ∈ Ioo 0 (π / 2) ∧ P φ} ∪ (π - ·) '' {φ | φ ∈ Ioo 0 (π / 2) ∧ P (π - φ)}
        ∪ (· - π) '' {φ | φ ∈ Ioo 0 (π / 2) ∧ P (φ - π)}
        ∪ Neg.neg '' {φ | φ ∈ Ioo 0 (π / 2) ∧ P (-φ)} := by
  have hπ := pi_pos
  refine Subset.antisymm ?_ ?_
  · rintro θ ⟨hθ, h⟩
    have h0 := hP θ h
    rw [deriv_stonerWohlfarth] at h0
    have hs : sin θ ≠ 0 := fun hs => by
      have hc : cos θ ≠ 0 := fun hc => by
        have := sin_sq_add_cos_sq θ
        rw [hs, hc] at this
        norm_num at this
      rw [hs] at h0
      simp [hq, hc] at h0
    have hc : cos θ ≠ 0 := fun hc => by
      rw [hc] at h0
      simp [hp, hs] at h0
    have h1 : θ ≠ π := fun e => hs (by rw [e, sin_pi])
    have h2 : θ ≠ 0 := fun e => hs (by rw [e, sin_zero])
    have h3 : θ ≠ π / 2 := fun e => hc (by rw [e, cos_pi_div_two])
    have h4 : θ ≠ -(π / 2) := fun e => hc (by rw [e, cos_neg, cos_pi_div_two])
    rcases lt_or_gt_of_ne h2 with hneg | hpos
    · rcases lt_or_gt_of_ne h4 with h5 | h5
      · refine Or.inl (Or.inr ⟨θ + π, ⟨⟨by linarith [hθ.1], by linarith⟩, ?_⟩, ?_⟩)
        · rwa [add_sub_cancel_right]
        · exact add_sub_cancel_right θ π
      · refine Or.inr ⟨-θ, ⟨⟨by linarith, by linarith⟩, ?_⟩, neg_neg θ⟩
        rwa [neg_neg]
    · rcases lt_or_gt_of_ne h3 with h5 | h5
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hpos, h5⟩, h⟩))
      · have h6 : θ < π := lt_of_le_of_ne hθ.2 h1
        refine Or.inl (Or.inl (Or.inr ⟨π - θ, ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩))
        · rwa [sub_sub_cancel]
        · exact sub_sub_cancel π θ
  · rintro θ (((⟨hθ, h⟩ | ⟨φ, ⟨hφ, h⟩, rfl⟩) | ⟨φ, ⟨hφ, h⟩, rfl⟩) | ⟨φ, ⟨hφ, h⟩, rfl⟩)
    · exact ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, h⟩
    · exact ⟨⟨by linarith [hφ.2], by linarith [hφ.1]⟩, h⟩
    · exact ⟨⟨by linarith [hφ.1], by linarith [hφ.2]⟩, h⟩
    · exact ⟨⟨by linarith [hφ.2], by linarith [hφ.1]⟩, h⟩

private theorem criticalAngles_quadrants {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    criticalAngles p q = quadrantCritical p q ∪ (π - ·) '' quadrantCritical (-p) q
        ∪ (· - π) '' quadrantCritical (-p) (-q)
      ∪ Neg.neg '' quadrantCritical p (-q) := by
  have key : ∀ (f : ℝ → ℝ) (p' q' : ℝ) (d : ℝ → ℝ),
      (∀ φ, HasDerivAt f (d φ) φ) → (∀ φ, d φ ≠ 0) →
      (∀ φ, stonerWohlfarth p q (f φ) = stonerWohlfarth p' q' φ) →
      {φ | φ ∈ Ioo 0 (π / 2) ∧ deriv (stonerWohlfarth p q) (f φ) = 0} = quadrantCritical p' q' := by
    intro f p' q' d hf hd he
    ext φ
    have h1 : HasDerivAt (stonerWohlfarth p' q')
        (deriv (stonerWohlfarth p q) (f φ) * d φ) φ := by
      refine (((hasDerivAt_stonerWohlfarth p q (f φ)).differentiableAt.hasDerivAt).comp φ
        (hf φ)).congr_of_eventuallyEq (Eventually.of_forall fun x => (he x).symm)
    refine and_congr_right fun _ => ?_
    rw [h1.deriv, mul_eq_zero, or_iff_left (hd φ)]
  rw [criticalAngles, eq_union_quadrants (P := fun θ => deriv (stonerWohlfarth p q) θ = 0) hp hq
    fun θ h => h]
  rw [key (π - ·) (-p) q (fun _ => -1) (fun φ => (hasDerivAt_id φ).const_sub π)
      (fun _ => by norm_num) (fun φ => (energy_reflect p q φ).1),
    key (· - π) (-p) (-q) (fun _ => 1) (fun φ => (hasDerivAt_id φ).sub_const π)
      (fun _ => one_ne_zero) (fun φ => (energy_reflect p q φ).2.1),
    key Neg.neg p (-q) (fun _ => -1) (fun φ => hasDerivAt_neg φ)
      (fun _ => by norm_num) (fun φ => (energy_reflect p q φ).2.2)]
  rfl

private theorem isLocalMin_comp_homeomorph {f g : ℝ → ℝ} (e : ℝ ≃ₜ ℝ) (h : ∀ x, f (e x) = g x)
    (x : ℝ) : IsLocalMin f (e x) ↔ IsLocalMin g x := by
  have hg : g = f ∘ e := funext fun y => (h y).symm
  rw [IsLocalMin, IsLocalMin, IsMinFilter, IsMinFilter, ← e.map_nhds_eq x, eventually_map, hg]
  rfl

private theorem minimumAngles_quadrants {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    minimumAngles p q = quadrantMinima p q ∪ (π - ·) '' quadrantMinima (-p) q
        ∪ (· - π) '' quadrantMinima (-p) (-q)
      ∪ Neg.neg '' quadrantMinima p (-q) := by
  have key : ∀ (e : ℝ ≃ₜ ℝ) (p' q' : ℝ),
      (∀ φ, stonerWohlfarth p q (e φ) = stonerWohlfarth p' q' φ) →
      {φ | φ ∈ Ioo 0 (π / 2) ∧ IsLocalMin (stonerWohlfarth p q) (e φ)} = quadrantMinima p' q' := by
    intro e p' q' he
    ext φ
    exact and_congr_right fun _ => isLocalMin_comp_homeomorph e he φ
  rw [minimumAngles, eq_union_quadrants (P := IsLocalMin (stonerWohlfarth p q)) hp hq
    fun θ h => h.deriv_eq_zero]
  rw [show {φ | φ ∈ Ioo 0 (π / 2) ∧ IsLocalMin (stonerWohlfarth p q) (π - φ)} =
      quadrantMinima (-p) q from
      key (Homeomorph.subLeft π) (-p) q (fun φ => (energy_reflect p q φ).1),
    show {φ | φ ∈ Ioo 0 (π / 2) ∧ IsLocalMin (stonerWohlfarth p q) (φ - π)} =
        quadrantMinima (-p) (-q) from
      key (Homeomorph.subRight π) (-p) (-q) (fun φ => (energy_reflect p q φ).2.1),
    show {φ | φ ∈ Ioo 0 (π / 2) ∧ IsLocalMin (stonerWohlfarth p q) (-φ)} =
        quadrantMinima p (-q) from
      key (Homeomorph.neg ℝ) p (-q) (fun φ => (energy_reflect p q φ).2.2)]
  rfl

/-- The numbers of critical points and of minima, from those of the four patterns of signs. -/
private theorem counts {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {n m : ℕ}
    (hn : (quadrantCritical (-|p|) |q|).ncard = n) (hnf : (quadrantCritical (-|p|) |q|).Finite)
    (hm : (quadrantMinima (-|p|) |q|).ncard = m) (hmf : (quadrantMinima (-|p|) |q|).Finite) :
    (criticalAngles p q).ncard = n + 2 ∧ (minimumAngles p q).ncard = m + 1 := by
  have hp' : 0 < |p| := abs_pos.2 hp
  have hq' : 0 < |q| := abs_pos.2 hq
  obtain ⟨c₁, hS1, hM1⟩ := quadrant_pos_pos hp' hq'
  obtain ⟨c₂, hS2, hM2⟩ := quadrant_neg_neg hp' hq'
  have hS3 := quadrantCritical_pos_neg hp' hq'
  have hM3 : quadrantMinima |p| (-|q|) = ∅ :=
    eq_empty_of_subset_empty ((quadrantMinima_subset _ _).trans hS3.subset)
  have hSsub : ∀ a b, quadrantCritical a b ⊆ Ioo 0 (π / 2) := fun a b _ h => h.1
  have hMsub : ∀ a b, quadrantMinima a b ⊆ Ioo 0 (π / 2) := fun a b _ h => h.1
  have f1 : ∀ {s : Set ℝ} {c : ℝ}, s = {c} → s.Finite ∧ s.ncard = 1 := fun h => by
    rw [h]
    exact ⟨finite_singleton _, ncard_singleton _⟩
  have f0 : ∀ {s : Set ℝ}, s = ∅ → s.Finite ∧ s.ncard = 0 := fun h => by
    rw [h]
    exact ⟨finite_empty, ncard_empty _⟩
  -- which pattern each quadrant has
  have split : ∀ F : ℝ → ℝ → Set ℝ, (F |p| |q|).Finite → (F (-|p|) |q|).Finite →
      (F (-|p|) (-|q|)).Finite → (F |p| (-|q|)).Finite →
      ((F p q).Finite ∧ (F (-p) q).Finite ∧ (F (-p) (-q)).Finite ∧ (F p (-q)).Finite) ∧
      (F p q).ncard + (F (-p) q).ncard + (F (-p) (-q)).ncard + (F p (-q)).ncard
        = (F |p| |q|).ncard + (F (-|p|) |q|).ncard + (F (-|p|) (-|q|)).ncard
          + (F |p| (-|q|)).ncard := by
    intro F h1 h2 h3 h4
    rcases lt_or_gt_of_ne hp with hp0 | hp0 <;> rcases lt_or_gt_of_ne hq with hq0 | hq0
    all_goals
      first
        | rw [abs_of_neg hp0] at h1 h2 h3 h4 ⊢
        | rw [abs_of_pos hp0] at h1 h2 h3 h4 ⊢
      first
        | rw [abs_of_neg hq0] at h1 h2 h3 h4 ⊢
        | rw [abs_of_pos hq0] at h1 h2 h3 h4 ⊢
      simp -failIfUnchanged only [neg_neg] at h1 h2 h3 h4 ⊢
      refine ⟨⟨by assumption, by assumption, by assumption, by assumption⟩, by ac_nf⟩
  constructor
  · obtain ⟨⟨g1, g2, g3, g4⟩, g⟩ := split quadrantCritical (f1 hS1).1 hnf (f1 hS2).1 (f0 hS3).1
    rw [ncard_period (hSsub _ _) (hSsub _ _) (hSsub _ _) (hSsub _ _) g1 g2 g3 g4
      (criticalAngles_quadrants hp hq), g, (f1 hS1).2, hn, (f1 hS2).2, (f0 hS3).2]
    omega
  · obtain ⟨⟨g1, g2, g3, g4⟩, g⟩ := split quadrantMinima (f1 hM1).1 hmf (f0 hM2).1 (f0 hM3).1
    rw [ncard_period (hMsub _ _) (hMsub _ _) (hMsub _ _) (hMsub _ _) g1 g2 g3 g4
      (minimumAngles_quadrants hp hq), g, (f1 hM1).2, hm, (f0 hM2).2, (f0 hM3).2]
    omega

private theorem cube_rpow_third {x : ℝ} (hx : x ≠ 0) :
    (|x| ^ (1 / 3 : ℝ)) ^ 3 = |x| ∧ (|x| ^ (1 / 3 : ℝ)) ^ 2 = |x| ^ (2 / 3 : ℝ) ∧
      0 < |x| ^ (1 / 3 : ℝ) := by
  have h : 0 < |x| := abs_pos.2 hx
  refine ⟨?_, ?_, rpow_pos_of_pos h _⟩
  · rw [← rpow_mul_natCast h.le]
    norm_num
  · rw [← rpow_mul_natCast h.le]
    norm_num

private theorem counts_inside {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : |p| ^ (2 / 3 : ℝ) + |q| ^ (2 / 3 : ℝ) < 1) :
    (criticalAngles p q).ncard = 4 ∧ (minimumAngles p q).ncard = 2 := by
  obtain ⟨hp3, hp2, hp0⟩ := cube_rpow_third hp
  obtain ⟨hq3, hq2, hq0⟩ := cube_rpow_third hq
  obtain ⟨c, d, hcd, hS, hM⟩ := quadrant_neg_pos_pair (p := |q| ^ (1 / 3 : ℝ))
    (q := |p| ^ (1 / 3 : ℝ)) hq0 hp0 (by rw [hp2, hq2]; linarith)
  rw [hp3, hq3] at hS hM
  exact counts hp hq (n := 2) (m := 1) (by rw [hS, ncard_pair hcd.ne])
    (by rw [hS]; exact (finite_singleton _).insert _) (by rw [hM, ncard_singleton])
    (by rw [hM]; exact finite_singleton _)

private theorem counts_outside {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : 1 < |p| ^ (2 / 3 : ℝ) + |q| ^ (2 / 3 : ℝ)) :
    (criticalAngles p q).ncard = 2 ∧ (minimumAngles p q).ncard = 1 := by
  obtain ⟨hp3, hp2, hp0⟩ := cube_rpow_third hp
  obtain ⟨hq3, hq2, hq0⟩ := cube_rpow_third hq
  have hS := quadrantCritical_neg_pos_empty (p := |q| ^ (1 / 3 : ℝ))
      (q := |p| ^ (1 / 3 : ℝ)) hq0 hp0
    (by rw [hp2, hq2]; linarith)
  rw [hp3, hq3] at hS
  have hM : quadrantMinima (-|p|) |q| = ∅ :=
    eq_empty_of_subset_empty ((quadrantMinima_subset _ _).trans hS.subset)
  exact counts hp hq (n := 0) (m := 0) (by rw [hS, ncard_empty])
    (by rw [hS]; exact finite_empty) (by rw [hM, ncard_empty]) (by rw [hM]; exact finite_empty)

/-- **Inside the astroid** there are four critical points in a period. -/
theorem ncard_criticalPoints_of_lt_one {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : |p| ^ (2 / 3 : ℝ) + |q| ^ (2 / 3 : ℝ) < 1) : (criticalAngles p q).ncard = 4 :=
  (counts_inside hp hq h).1

/-- Inside the astroid there are **two local minima**: hysteresis. -/
theorem ncard_minima_of_lt_one {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : |p| ^ (2 / 3 : ℝ) + |q| ^ (2 / 3 : ℝ) < 1) : (minimumAngles p q).ncard = 2 :=
  (counts_inside hp hq h).2

/-- Outside the astroid there are two critical points in a period. -/
theorem ncard_criticalPoints_of_one_lt {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : 1 < |p| ^ (2 / 3 : ℝ) + |q| ^ (2 / 3 : ℝ)) : (criticalAngles p q).ncard = 2 :=
  (counts_outside hp hq h).1

/-- Outside the astroid there is **one local minimum**. -/
theorem ncard_minima_of_one_lt {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : 1 < |p| ^ (2 / 3 : ℝ) + |q| ^ (2 / 3 : ℝ)) : (minimumAngles p q).ncard = 1 :=
  (counts_outside hp hq h).2

/-! ### The field along the axis -/

/-- **The reversed state on the axis** `θ = π` is a local minimum exactly for `h_∥ < 1`. -/
theorem isLocalMin_pi_iff (p : ℝ) : IsLocalMin (stonerWohlfarth p 0) π ↔ p < 1 := by
  have key : ∀ x, stonerWohlfarth p 0 x - stonerWohlfarth p 0 π
      = (1 + cos x) * ((1 - cos x) / 2 - p) := fun x => by
    have h := sin_sq_add_cos_sq x
    simp only [stonerWohlfarth, sin_pi, cos_pi]
    linear_combination h / 2
  have hc : ∀ᶠ x in 𝓝[≠] π, 0 < 1 + cos x := by
    have h1 : ∀ᶠ x in 𝓝 π, x ∈ Ioo (0 : ℝ) (2 * π) :=
      Ioo_mem_nhds pi_pos (by linarith [pi_pos])
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx hne
    have h2 : cos x ≠ -1 := fun e => by
      have h3 : cos (x - π) = 1 := by rw [cos_sub_pi, e, neg_neg]
      have h4 := (cos_eq_one_iff_of_lt_of_lt (by linarith [hx.1, pi_pos])
        (by linarith [hx.2, pi_pos])).1 h3
      exact hne (sub_eq_zero.1 h4)
    exact (neg_le_iff_add_nonneg'.1 (neg_one_le_cos x)).lt_of_ne fun e =>
      h2 (by linarith)
  have hlim : Tendsto (fun x => (1 - cos x) / 2 - p) (𝓝 π) (𝓝 (1 - p)) := by
    have h : Continuous fun x => (1 - cos x) / 2 - p := by fun_prop
    have e : (1 - cos π) / 2 - p = 1 - p := by
      rw [cos_pi]
      ring
    exact e ▸ h.tendsto π
  constructor
  · intro hmin
    by_contra hp
    rw [not_lt] at hp
    have h1 : ∀ᶠ x in 𝓝[≠] π, stonerWohlfarth p 0 x < stonerWohlfarth p 0 π := by
      filter_upwards [hc, self_mem_nhdsWithin] with x hx hne
      have h2 : (1 - cos x) / 2 - p < 0 := by linarith
      have := mul_neg_of_pos_of_neg hx h2
      rw [← key] at this
      linarith
    have h2 : ∀ᶠ x in 𝓝[≠] π, stonerWohlfarth p 0 π ≤ stonerWohlfarth p 0 x :=
      hmin.filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
    exact absurd hx1 (not_lt.2 hx2)
  · intro hp
    filter_upwards [hlim.eventually_const_lt (sub_pos.2 hp)] with x hx
    have h1 : 0 ≤ 1 + cos x := neg_le_iff_add_nonneg'.1 (neg_one_le_cos x)
    have := mul_nonneg h1 hx.le
    rw [← key] at this
    linarith

end PhysicsMath.CondensedMatter.Micromagnetism
