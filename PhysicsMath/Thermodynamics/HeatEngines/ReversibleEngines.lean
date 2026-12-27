module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Tactic.LinearCombination
public import PhysicsMath.Thermodynamics.HeatEngines.Postulates

/-!
# Reversible engines between two reservoirs

For reversible cycles that exchange heat with two reservoirs only, the heat at one reservoir is a
negative multiple of the heat at the other. Additivity comes from running cycles one after the
other, the sign from dissipation and Kelvin's statement, and linearity from both.

## Physical assumptions
Combination, the first law, dissipation, Kelvin's statement and, for the existence of the factor,
reversible engines (`Postulates.lean`).

## Main results
- `snd_neg_of_fst_pos`: the two heats of a reversible cycle have opposite signs
- `snd_eq_of_fst_eq`: the heat at `θ₂` is determined by the heat at `θ₁`
- `exists_heat_ratio`: `c.1 θ₂ = -k * c.1 θ₁` with one `k > 0` for all reversible cycles

## References
- E. Fermi, *Thermodynamics*, §8
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.HeatEngines

variable {Θ : Type*} {P : Set (Record Θ)} {θ₁ θ₂ : Θ} {c d : Record Θ}

/-- An additive function on `ℝ` that is nonnegative on nonnegative numbers is linear. -/
private theorem eq_mul_of_additive_of_nonneg {g : ℝ → ℝ} (hadd : ∀ x y, g (x + y) = g x + g y)
    (hpos : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) : g x = x * g 1 := by
  let G : ℝ →+ ℝ := AddMonoidHom.mk' g hadd
  have hrat (r : ℚ) : g r = r * g 1 := by
    have h := map_ratCast_smul G ℝ ℝ r 1
    simpa [G, smul_eq_mul] using h
  have hmono : Monotone g := fun a b hab => by
    have h := hadd (b - a) a
    rw [sub_add_cancel] at h
    linarith [hpos (b - a) (by linarith)]
  have h1 : 0 ≤ g 1 := hpos 1 zero_le_one
  rcases h1.eq_or_lt with h1 | h1
  · obtain ⟨r, hr⟩ := exists_rat_lt x
    obtain ⟨s, hs⟩ := exists_rat_gt x
    have hlo := hmono hr.le
    have hhi := hmono hs.le
    rw [hrat, ← h1, mul_zero] at hlo hhi
    rw [← h1, mul_zero]
    exact le_antisymm hhi hlo
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    obtain ⟨s, hxs, hsa⟩ := exists_rat_btwn ((lt_div_iff₀ h1).2 ha)
    calc g x ≤ g s := hmono hxs.le
      _ = s * g 1 := hrat s
      _ ≤ a := ((lt_div_iff₀ h1).1 hsa).le
  · refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    obtain ⟨s, has, hsx⟩ := exists_rat_btwn ((div_lt_iff₀ h1).2 ha)
    calc a ≤ s * g 1 := ((div_lt_iff₀ h1).1 has).le
      _ = g s := (hrat s).symm
      _ ≤ g x := hmono hsx.le

/-- A cycle that absorbs heat from `θ₁` must give heat to `θ₂`. Reversibility is not needed. -/
theorem snd_neg_of_fst_pos (hcomb : IsCombinable P) (h1 : SatisfiesFirstLaw P)
    (hdis : HasDissipation P) (hK : SatisfiesKelvin P) (hne : θ₁ ≠ θ₂) (hc : c ∈ P)
    (hb : IsBetween θ₁ θ₂ c) (hpos : 0 < c.1 θ₁) : c.1 θ₂ < 0 := by
  by_contra h
  rw [not_lt] at h
  have hmem := hcomb c hc _ (hdis θ₂ (c.1 θ₂) h)
  have hQ : c.1 + Finsupp.single θ₂ (-c.1 θ₂) = Finsupp.single θ₁ (c.1 θ₁) := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    exact hb.fst_eq hne
  have hW := h1 _ hmem
  rw [Prod.fst_add, Prod.snd_add] at hW
  simp only [hQ, totalHeat_single] at hW
  have hmem' : (Finsupp.single θ₁ (c.1 θ₁), c.1 θ₁) ∈ P := by
    have e : c + (Finsupp.single θ₂ (-c.1 θ₂), -c.1 θ₂)
        = (Finsupp.single θ₁ (c.1 θ₁), c.1 θ₁) := Prod.ext hQ hW
    rwa [e] at hmem
  exact absurd (hK _ _ _ hmem') (not_le.2 hpos)

/-- A reversible cycle that exchanges no heat with `θ₁` exchanges none with `θ₂` either. -/
theorem snd_eq_zero_of_fst_eq_zero (h1 : SatisfiesFirstLaw P) (hK : SatisfiesKelvin P)
    (hne : θ₁ ≠ θ₂) (hc : IsReversible P c) (hb : IsBetween θ₁ θ₂ c) (h0 : c.1 θ₁ = 0) :
    c.1 θ₂ = 0 := by
  have hQ : c.1 = Finsupp.single θ₂ (c.1 θ₂) := by
    conv_lhs => rw [hb.fst_eq hne]
    rw [h0, Finsupp.single_zero, zero_add]
  have hW : c.2 = c.1 θ₂ := by
    rw [h1 c hc.1]
    conv_lhs => rw [hQ]
    rw [totalHeat_single]
  have hle : c.1 θ₂ ≤ 0 := by
    have e : c = (Finsupp.single θ₂ (c.1 θ₂), c.1 θ₂) := Prod.ext hQ hW
    exact hK θ₂ (c.1 θ₂) _ (e ▸ hc.1)
  have hge : -c.1 θ₂ ≤ 0 := by
    have e : -c = (Finsupp.single θ₂ (-c.1 θ₂), -c.1 θ₂) := by
      refine Prod.ext ?_ (by simp [hW])
      rw [Prod.fst_neg, Finsupp.single_neg, ← hQ]
    exact hK θ₂ (-c.1 θ₂) _ (e ▸ hc.2)
  linarith

/-- **The heat at `θ₂` is determined by the heat at `θ₁`** for reversible cycles. -/
theorem snd_eq_of_fst_eq (hcomb : IsCombinable P) (h1 : SatisfiesFirstLaw P)
    (hK : SatisfiesKelvin P) (hne : θ₁ ≠ θ₂) (hc : IsReversible P c) (hcb : IsBetween θ₁ θ₂ c)
    (hd : IsReversible P d) (hdb : IsBetween θ₁ θ₂ d) (h : c.1 θ₁ = d.1 θ₁) :
    c.1 θ₂ = d.1 θ₂ := by
  have hrev : IsReversible P (c + -d) := by
    refine ⟨hcomb _ hc.1 _ hd.2, ?_⟩
    rw [neg_add, neg_neg]
    exact hcomb _ hc.2 _ hd.1
  have h0 := snd_eq_zero_of_fst_eq_zero h1 hK hne hrev
    (fun θ ha hb => by simp [hcb θ ha hb, hdb θ ha hb]) (by simp [h])
  simpa [← sub_eq_add_neg, sub_eq_zero] using h0

/-- **Reversible engines between two reservoirs**: there is a `k > 0` such that every reversible
cycle between `θ₁` and `θ₂` that absorbs `q` from `θ₁` absorbs `-k q` from `θ₂`. -/
theorem exists_heat_ratio (hcomb : IsCombinable P) (h1 : SatisfiesFirstLaw P)
    (hdis : HasDissipation P) (hK : SatisfiesKelvin P) (hrev : HasReversibleEngines P)
    (hne : θ₁ ≠ θ₂) :
    ∃ k : ℝ, 0 < k ∧ ∀ c, IsReversible P c → IsBetween θ₁ θ₂ c → c.1 θ₂ = -k * c.1 θ₁ := by
  have hex (q : ℝ) : ∃ c, IsReversible P c ∧ IsBetween θ₁ θ₂ c ∧ c.1 θ₁ = q := by
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · obtain ⟨c, hc, hb, hcq⟩ := hrev θ₁ θ₂ hne (-q) (neg_pos.2 hq)
      exact ⟨-c, hc.neg, fun θ ha hb' => by simp [hb θ ha hb'], by simp [hcq]⟩
    · obtain ⟨c, hc, hb, -⟩ := hrev θ₁ θ₂ hne 1 one_pos
      have h0 : (0 : Record Θ) ∈ P := by simpa using hcomb c hc.1 (-c) hc.2
      exact ⟨0, ⟨h0, by simpa using h0⟩, fun _ _ _ => rfl, rfl⟩
    · exact hrev θ₁ θ₂ hne q hq
  choose e he heb heq using hex
  have huniq (c : Record Θ) (hc : IsReversible P c) (hb : IsBetween θ₁ θ₂ c) :
      c.1 θ₂ = (e (c.1 θ₁)).1 θ₂ :=
    snd_eq_of_fst_eq hcomb h1 hK hne hc hb (he _) (heb _) (heq _).symm
  let g : ℝ → ℝ := fun q => -(e q).1 θ₂
  have hadd (x y : ℝ) : g (x + y) = g x + g y := by
    have hsum : IsReversible P (e x + e y) := by
      refine ⟨hcomb _ (he x).1 _ (he y).1, ?_⟩
      rw [neg_add]
      exact hcomb _ (he x).2 _ (he y).2
    have h := huniq _ hsum (fun θ ha hb => by simp [heb x θ ha hb, heb y θ ha hb])
    simp only [Prod.fst_add, add_apply, heq] at h
    simp only [g, ← h]
    ring
  have hpos (x : ℝ) (hx : 0 < x) : 0 < g x :=
    neg_pos.2 (snd_neg_of_fst_pos hcomb h1 hdis hK hne (he x).1 (heb x) (by rwa [heq]))
  have hnonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ g x := by
    rcases hx.eq_or_lt with rfl | hx
    · have h := hadd 0 0
      rw [add_zero] at h
      linarith
    · exact (hpos x hx).le
  refine ⟨g 1, hpos 1 one_pos, fun c hc hb => ?_⟩
  have h := eq_mul_of_additive_of_nonneg hadd hnonneg (c.1 θ₁)
  rw [huniq c hc hb]
  change (e (c.1 θ₁)).1 θ₂ = -g 1 * c.1 θ₁
  have h' : g (c.1 θ₁) = -(e (c.1 θ₁)).1 θ₂ := rfl
  linear_combination h' - h

end PhysicsMath.Thermodynamics.HeatEngines
