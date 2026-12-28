module

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The chain of baker's maps: a reversible motion that preserves the volume

A state is a cell `l : ℤ` and a point `(x, y)` of the unit square. In one step the square is
stretched by two along `x`, squeezed by two along `y`, cut in the middle, and the left half moves
to the cell `l - 1`, the right half to the cell `l + 1` (Gaspard's multibaker). The motion is
invertible, preserves the volume and is reversible. `MultibakerDiffusion` shows that it leads to
diffusion.

## Physical assumptions
The map is a model, not derived from mechanics. Time is discrete.

## Main definitions
- `baker`, `bakerInv`: one step forwards and backwards
- `bakerReversal`: `(l, x, y) ↦ (l, 1 - y, 1 - x)`
- `bakerVolume`: the volume, counting measure on the cells times area

## Main results
- `bijOn_baker`: the map is a bijection of the chain
- `bakerReversal_baker`: `R φ R = φ⁻¹` except on the line `y = 1/2`
- `measurePreserving_baker`
- `map_withDensity_baker`: a density `ρ` is carried into `ρ ∘ φ⁻¹`

## References
- P. Gaspard, *Diffusion, effusion, and chaotic scattering: an exactly solvable Liouvillian
  dynamics*, J. Stat. Phys. **68**, 673 (1992)
- S. Tasaki, P. Gaspard, *Fick's law and fractality of nonequilibrium stationary states in a
  reversible multibaker map*, J. Stat. Phys. **81**, 935 (1995)
-/

@[expose] public section

open MeasureTheory Measure Set
open scoped ENNReal

namespace PhysicsMath.StatisticalMechanics.Irreversibility

/-- One step of the chain of baker's maps. -/
noncomputable def baker (z : ℤ × ℝ × ℝ) : ℤ × ℝ × ℝ :=
  if z.2.1 < 1 / 2 then (z.1 - 1, 2 * z.2.1, z.2.2 / 2)
  else (z.1 + 1, 2 * z.2.1 - 1, (z.2.2 + 1) / 2)

/-- One step backwards. -/
noncomputable def bakerInv (z : ℤ × ℝ × ℝ) : ℤ × ℝ × ℝ :=
  if z.2.2 < 1 / 2 then (z.1 + 1, z.2.1 / 2, 2 * z.2.2)
  else (z.1 - 1, (z.2.1 + 1) / 2, 2 * z.2.2 - 1)

/-- The reversal of the direction of motion: it exchanges the stretched and the squeezed
direction. -/
def bakerReversal (z : ℤ × ℝ × ℝ) : ℤ × ℝ × ℝ := (z.1, 1 - z.2.2, 1 - z.2.1)

/-- The states of the chain: all cells, and the unit square in each. -/
def bakerStates : Set (ℤ × ℝ × ℝ) := univ ×ˢ Ico 0 1 ×ˢ Ico 0 1

theorem mem_bakerStates {z : ℤ × ℝ × ℝ} :
    z ∈ bakerStates ↔ z.2.1 ∈ Ico (0 : ℝ) 1 ∧ z.2.2 ∈ Ico (0 : ℝ) 1 := by
  simp [bakerStates, mem_prod]

theorem mapsTo_baker : MapsTo baker bakerStates bakerStates := by
  intro z hz
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := mem_bakerStates.1 hz
  rw [mem_bakerStates, baker]
  split_ifs <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith

theorem mapsTo_bakerInv : MapsTo bakerInv bakerStates bakerStates := by
  intro z hz
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := mem_bakerStates.1 hz
  rw [mem_bakerStates, bakerInv]
  split_ifs <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith

theorem bakerInv_baker {z : ℤ × ℝ × ℝ} (hz : z ∈ bakerStates) : bakerInv (baker z) = z := by
  obtain ⟨l, x, y⟩ := z
  obtain ⟨⟨_, _⟩, hy0, hy1⟩ := mem_bakerStates.1 hz
  dsimp only at *
  by_cases h : x < 1 / 2
  · have h' : y / 2 < 1 / 2 := by linarith
    simp only [baker, bakerInv, h, h', ite_true, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · have h' : ¬(y + 1) / 2 < 1 / 2 := by linarith
    simp only [baker, bakerInv, h, h', ite_false, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩

theorem baker_bakerInv {z : ℤ × ℝ × ℝ} (hz : z ∈ bakerStates) : baker (bakerInv z) = z := by
  obtain ⟨l, x, y⟩ := z
  obtain ⟨⟨hx0, hx1⟩, _, _⟩ := mem_bakerStates.1 hz
  dsimp only at *
  by_cases h : y < 1 / 2
  · have h' : x / 2 < 1 / 2 := by linarith
    simp only [baker, bakerInv, h, h', ite_true, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · have h' : ¬(x + 1) / 2 < 1 / 2 := by linarith
    simp only [baker, bakerInv, h, h', ite_false, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩

/-- **The motion is invertible**: the map is a bijection of the states. -/
theorem bijOn_baker : BijOn baker bakerStates bakerStates :=
  InvOn.bijOn (f' := bakerInv) ⟨fun _ => bakerInv_baker, fun _ => baker_bakerInv⟩
    mapsTo_baker mapsTo_bakerInv

/-- **The motion is reversible**: `R φ R = φ⁻¹` for all states off the line `y = 1/2`, which has
volume zero. -/
theorem bakerReversal_baker {z : ℤ × ℝ × ℝ} (hz : z.2.2 ≠ 1 / 2) :
    bakerReversal (baker (bakerReversal z)) = bakerInv z := by
  obtain ⟨l, x, y⟩ := z
  dsimp only at hz
  rcases hz.lt_or_gt with h | h
  · have h' : ¬1 - y < 1 / 2 := by linarith
    simp only [bakerReversal, baker, bakerInv, h, h', ite_true, ite_false, Prod.mk.injEq]
    refine ⟨trivial, by ring, by ring⟩
  · have h' : 1 - y < 1 / 2 := by linarith
    have h'' : ¬y < 1 / 2 := by linarith
    simp only [bakerReversal, baker, bakerInv, h', h'', ite_true, ite_false, Prod.mk.injEq]
    refine ⟨trivial, by ring, by ring⟩

@[fun_prop]
theorem measurable_baker : Measurable baker :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem measurable_bakerInv : Measurable bakerInv :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

/-- The length on `[0, 1)`. -/
noncomputable def unitLength : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure unitLength := ⟨by simp [unitLength]⟩

/-- The volume of the chain: every cell has the area of the unit square. -/
noncomputable def bakerVolume : Measure (ℤ × ℝ × ℝ) :=
  count.prod (unitLength.prod unitLength)

theorem ae_mem_bakerStates : ∀ᵐ z ∂bakerVolume, z ∈ bakerStates := by
  have h : ∀ᵐ x ∂unitLength, x ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  have h2 : ∀ᵐ p ∂unitLength.prod unitLength,
      p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    rw [unitLength, prod_restrict]
    exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
  exact (quasiMeasurePreserving_snd.ae h2).mono fun z hz => ⟨mem_univ _, hz⟩

theorem lintegral_bakerVolume {f : ℤ × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂bakerVolume = ∑' l, ∫⁻ p, f (l, p) ∂unitLength.prod unitLength := by
  rw [bakerVolume, lintegral_prod f hf.aemeasurable, lintegral_count]

private theorem measurePreserving_stretch (c d : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => (2 * p.1 + c, p.2 / 2 + d))
      (volume.prod volume) (volume.prod volume) := by
  have h1 : MeasurePreserving (fun x : ℝ => 2 * x) volume (ENNReal.ofReal 2⁻¹ • volume) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Real.map_volume_mul_left two_ne_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  have h2 : MeasurePreserving (fun y : ℝ => y / 2) volume (ENNReal.ofReal 2 • volume) := by
    refine ⟨by fun_prop, ?_⟩
    simp only [div_eq_mul_inv]
    rw [Real.map_volume_mul_right (by norm_num), inv_inv,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := h1.prod h2
  have hc : ENNReal.ofReal 2⁻¹ * ENNReal.ofReal 2 = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num), inv_mul_cancel₀ two_ne_zero, ENNReal.ofReal_one]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, hc, one_smul] at h
  exact (measurePreserving_add_right (volume.prod volume) (c, d)).comp h

private theorem lintegral_branch {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) (c d : ℝ)
    {s t : Set (ℝ × ℝ)} (ht : MeasurableSet t)
    (hst : (fun p : ℝ × ℝ => (2 * p.1 + c, p.2 / 2 + d)) ⁻¹' t = s) :
    ∫⁻ p in s, g (2 * p.1 + c, p.2 / 2 + d) ∂volume.prod volume
      = ∫⁻ p in t, g p ∂volume.prod volume := by
  rw [← hst]
  exact ((measurePreserving_stretch c d).restrict_preimage ht).lintegral_comp hg

/-- The integral of a function of the new state is the integral of the function. -/
theorem lintegral_comp_baker {f : ℤ × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (baker z) ∂bakerVolume = ∫⁻ z, f z ∂bakerVolume := by
  set I : Set ℝ := Ico 0 1 with hI
  have hsq : unitLength.prod unitLength = (volume.prod volume).restrict (I ×ˢ I) :=
    prod_restrict _ _
  have hL : I = Ico 0 (1 / 2) ∪ Ico (1 / 2) 1 :=
    (Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)).symm
  have hdisj : Disjoint (Ico (0 : ℝ) (1 / 2)) (Ico (1 / 2) 1) :=
    Ico_disjoint_Ico_same
  have hcell : ∀ l, ∫⁻ p, f (baker (l, p)) ∂unitLength.prod unitLength
      = (∫⁻ p in I ×ˢ Ico 0 (1 / 2), f (l - 1, p) ∂volume.prod volume)
        + ∫⁻ p in I ×ˢ Ico (1 / 2) 1, f (l + 1, p) ∂volume.prod volume := by
    intro l
    have hu : I ×ˢ I = Ico 0 (1 / 2) ×ˢ I ∪ Ico (1 / 2) 1 ×ˢ I := by
      rw [← union_prod, ← hL]
    rw [hsq, hu, lintegral_union (measurableSet_Ico.prod measurableSet_Ico)
      (hdisj.set_prod_left _ _)]
    congr 1
    · rw [← lintegral_branch (g := fun p => f (l - 1, p)) (s := Ico 0 (1 / 2) ×ˢ I)
        (t := I ×ˢ Ico 0 (1 / 2)) (by fun_prop) 0 0 (measurableSet_Ico.prod measurableSet_Ico)]
      · refine setLIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun p hp => ?_
        simp only [baker, add_zero, show p.1 < 1 / 2 from hp.1.2, ite_true]
      · ext p
        simp only [hI, mem_preimage, mem_prod, mem_Ico, add_zero]
        constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;>
          refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [← lintegral_branch (g := fun p => f (l + 1, p)) (s := Ico (1 / 2) 1 ×ˢ I)
        (t := I ×ˢ Ico (1 / 2) 1) (by fun_prop) (-1) (1 / 2)
        (measurableSet_Ico.prod measurableSet_Ico)]
      · refine setLIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun p hp => ?_
        have h : ¬p.1 < 1 / 2 := not_lt.2 hp.1.1
        simp only [baker, h, ite_false, ← sub_eq_add_neg, add_div]
      · ext p
        simp only [hI, mem_preimage, mem_prod, mem_Ico]
        constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;>
          refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hsplit : ∀ l, ∫⁻ p, f (l, p) ∂unitLength.prod unitLength
      = (∫⁻ p in I ×ˢ Ico 0 (1 / 2), f (l, p) ∂volume.prod volume)
        + ∫⁻ p in I ×ˢ Ico (1 / 2) 1, f (l, p) ∂volume.prod volume := by
    intro l
    have hu : I ×ˢ I = I ×ˢ Ico 0 (1 / 2) ∪ I ×ˢ Ico (1 / 2) 1 := by
      rw [← prod_union, ← hL]
    rw [hsq, hu, lintegral_union (measurableSet_Ico.prod measurableSet_Ico)
      (hdisj.set_prod_right _ _)]
  rw [lintegral_bakerVolume (by fun_prop), lintegral_bakerVolume hf]
  simp only [hcell, hsplit, tsum_add]
  congr 1
  · exact (Equiv.subRight (1 : ℤ)).tsum_eq
      fun l => ∫⁻ p in I ×ˢ Ico 0 (1 / 2), f (l, p) ∂volume.prod volume
  · exact (Equiv.addRight (1 : ℤ)).tsum_eq
      fun l => ∫⁻ p in I ×ˢ Ico (1 / 2) 1, f (l, p) ∂volume.prod volume

/-- **The motion preserves the volume.** -/
theorem measurePreserving_baker : MeasurePreserving baker bakerVolume bakerVolume := by
  refine ⟨measurable_baker, Measure.ext fun s hs => ?_⟩
  have h : (fun z => s.indicator (1 : ℤ × ℝ × ℝ → ℝ≥0∞) (baker z))
      = (baker ⁻¹' s).indicator 1 := rfl
  rw [map_apply measurable_baker hs, ← lintegral_indicator_one (measurable_baker hs), ← h,
    lintegral_comp_baker (measurable_one.indicator hs), lintegral_indicator_one hs]

/-- **The evolution of a probability density**: the states distributed with the density `ρ` are
distributed with the density `ρ ∘ φ⁻¹` after one step. -/
theorem map_withDensity_baker {ρ : ℤ × ℝ × ℝ → ℝ≥0∞} (hρ : Measurable ρ) :
    (bakerVolume.withDensity ρ).map baker = bakerVolume.withDensity (ρ ∘ bakerInv) := by
  refine Measure.ext fun s hs => ?_
  rw [map_apply measurable_baker hs, withDensity_apply _ (measurable_baker hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_baker hs),
    ← lintegral_indicator hs,
    ← lintegral_comp_baker ((hρ.comp measurable_bakerInv).indicator hs)]
  refine lintegral_congr_ae (ae_mem_bakerStates.mono fun z hz => ?_)
  dsimp only
  by_cases h : baker z ∈ s
  · rw [indicator_of_mem h, indicator_of_mem (mem_preimage.2 h), Function.comp_apply,
      bakerInv_baker hz]
  · rw [indicator_of_notMem h, indicator_of_notMem (by simpa using h)]

end PhysicsMath.StatisticalMechanics.Irreversibility
