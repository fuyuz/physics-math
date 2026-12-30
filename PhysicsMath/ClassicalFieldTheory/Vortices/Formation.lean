module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.Distributions.Uniform

/-!
# How strings form (Kibble)

When a symmetry breaks, the phase of the field takes values that are independent in domains far
apart. Where three domains meet at a line, let their phases be uniform and independent, and let the
phase between two of them go along the shorter arc of the circle. Then the winding number around
the line is `0`, `1` or `-1`, and the probability that there is a string is exactly `1/4`, `1/8` for
each sign. For two domains with two possible vacua there is a wall between them with probability
`1/2`.

Phases are measured in turns: they are elements of `UnitAddCircle = ℝ/ℤ`.

## Physical assumptions
That the phases of the domains are independent and uniformly distributed, and that the field takes
the shorter way between them (which keeps the gradient energy small), are inputs that describe the
system.

## Main definitions
- `shortArc a b`: the step from `a` to `b` along the shorter arc, in `(-1/2, 1/2]`
- `junctionWinding θ₀ θ₁ θ₂`

## Main results
- `exists_int_junctionWinding`, `junctionWinding_eq`: it is `0`, `1` or `-1`
- `volume_junctionWinding_one`, `volume_junctionWinding_neg_one`: probability `1/8` each
- `volume_junction_string`: probability `1/4`
- `probability_wall`: probability `1/2` for a wall

## Not covered
The network of strings that forms in a whole volume, and its evolution.

## References
- T. W. B. Kibble, *Topology of cosmic domains and strings*, J. Phys. A **9**, 1387 (1976),
  doi 10.1088/0305-4470/9/8/029
- T. Vachaspati, A. Vilenkin, *Formation and evolution of cosmic strings*, Phys. Rev. D **30**,
  2036 (1984), doi 10.1103/PhysRevD.30.2036
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

namespace PhysicsMath.ClassicalFieldTheory.Vortices

/-- The step from the phase `a` to the phase `b` along the **shorter arc**, in turns: the
representative of `b - a` in `(-1/2, 1/2]`. -/
noncomputable def shortArc (a b : UnitAddCircle) : ℝ :=
  (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (b - a) : ℝ)

theorem shortArc_mem (a b : UnitAddCircle) : shortArc a b ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) := by
  have h := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (b - a)).2
  exact ⟨h.1, h.2.trans_eq (by norm_num)⟩

/-- The step leads from `a` to `b`. -/
theorem coe_shortArc (a b : UnitAddCircle) : ((shortArc a b : ℝ) : UnitAddCircle) = b - a :=
  (AddCircle.equivIoc (1 : ℝ) (-(1 / 2))).symm_apply_apply (b - a)

/-- The **winding number** around a line at which domains with the phases `θ₀`, `θ₁`, `θ₂` meet: the
sum of the three steps, in turns. -/
noncomputable def junctionWinding (θ₀ θ₁ θ₂ : UnitAddCircle) : ℝ :=
  shortArc θ₀ θ₁ + shortArc θ₁ θ₂ + shortArc θ₂ θ₀

/-- The winding number is an integer. -/
theorem exists_int_junctionWinding (θ₀ θ₁ θ₂ : UnitAddCircle) :
    ∃ n : ℤ, junctionWinding θ₀ θ₁ θ₂ = n := by
  have h : ((junctionWinding θ₀ θ₁ θ₂ : ℝ) : UnitAddCircle) = 0 := by
    rw [junctionWinding, AddCircle.coe_add, AddCircle.coe_add, coe_shortArc, coe_shortArc,
      coe_shortArc]
    abel
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  exact ⟨n, by rw [← hn, zsmul_one]⟩

/-- **The winding number is `0`, `1` or `-1`.** -/
theorem junctionWinding_eq (θ₀ θ₁ θ₂ : UnitAddCircle) :
    junctionWinding θ₀ θ₁ θ₂ = 0 ∨ junctionWinding θ₀ θ₁ θ₂ = 1
      ∨ junctionWinding θ₀ θ₁ θ₂ = -1 := by
  obtain ⟨n, hn⟩ := exists_int_junctionWinding θ₀ θ₁ θ₂
  have h1 := shortArc_mem θ₀ θ₁
  have h2 := shortArc_mem θ₁ θ₂
  have h3 := shortArc_mem θ₂ θ₀
  have hlo : (-2 : ℝ) < n := by
    rw [← hn, junctionWinding]
    linarith [h1.1, h2.1, h3.1]
  have hhi : (n : ℝ) < 2 := by
    rw [← hn, junctionWinding]
    linarith [h1.2, h2.2, h3.2]
  have h4 : -2 < n := by exact_mod_cast hlo
  have h5 : n < 2 := by exact_mod_cast hhi
  have : n = 0 ∨ n = 1 ∨ n = -1 := by omega
  rcases this with h | h | h <;> simp [hn, h]

theorem measurable_shortArc : Measurable fun p : UnitAddCircle × UnitAddCircle =>
    shortArc p.1 p.2 :=
  measurable_subtypeVal.comp ((AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2))).measurable.comp
    (measurable_snd.sub measurable_fst))

/-- The winding number in terms of the differences `s = θ₁ - θ₀` and `t = θ₂ - θ₀`. -/
private noncomputable def reducedWinding (p : UnitAddCircle × UnitAddCircle) : ℝ :=
  shortArc 0 p.1 + shortArc p.1 p.2 + shortArc p.2 0

private theorem measurable_reducedWinding : Measurable reducedWinding :=
  ((measurable_shortArc.comp (measurable_const.prodMk measurable_fst)).add measurable_shortArc).add
    (measurable_shortArc.comp (measurable_snd.prodMk measurable_const))

private theorem junctionWinding_eq_reduced (θ₀ θ₁ θ₂ : UnitAddCircle) :
    junctionWinding θ₀ θ₁ θ₂ = reducedWinding (θ₁ - θ₀, θ₂ - θ₀) := by
  have h : ∀ a b : UnitAddCircle, shortArc a b = shortArc (a - θ₀) (b - θ₀) := fun a b => by
    rw [shortArc, shortArc, sub_sub_sub_cancel_right]
  rw [junctionWinding, reducedWinding, h θ₀ θ₁, h θ₁ θ₂, h θ₂ θ₀]
  simp only [sub_self]

/-- The step between representatives: subtract the nearest integer. -/
private theorem shortArc_coe {a b : ℝ} (m : ℤ) (h : b - a - m ∈ Ioc (-(1 / 2) : ℝ) (1 / 2)) :
    shortArc a b = b - a - m := by
  have e : ((b : UnitAddCircle) - (a : UnitAddCircle)) = ((b - a - m : ℝ) : UnitAddCircle) := by
    have h0 : ((m : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, zsmul_one m⟩
    rw [AddCircle.coe_sub, AddCircle.coe_sub, h0, sub_zero]
  rw [shortArc, e, AddCircle.equivIoc_coe_eq]
  rwa [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num]

/-- The winding number for representatives `s, t` with the nearest integers `m₁, m₂, m₃`. -/
private theorem reducedWinding_coe {s t : ℝ} (m₁ m₂ m₃ : ℤ)
    (h₁ : s - 0 - m₁ ∈ Ioc (-(1 / 2) : ℝ) (1 / 2))
    (h₂ : t - s - m₂ ∈ Ioc (-(1 / 2) : ℝ) (1 / 2))
    (h₃ : 0 - t - m₃ ∈ Ioc (-(1 / 2) : ℝ) (1 / 2)) :
    reducedWinding (s, t) = -(m₁ + m₂ + m₃ : ℤ) := by
  have e1 := shortArc_coe m₁ h₁
  have e3 := shortArc_coe m₃ h₃
  rw [AddCircle.coe_zero] at e1 e3
  rw [reducedWinding, e1, shortArc_coe m₂ h₂, e3]
  push_cast
  ring

/-- The winding number for representatives in `(0, 1)` away from the boundary cases. -/
private theorem reducedWinding_values {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hs2 : s ≠ 1 / 2) (ht2 : t ≠ 1 / 2) (hp : t ≠ s + 1 / 2) (hm : t ≠ s - 1 / 2) :
    (reducedWinding (s, t) = 1 ↔ s < 1 / 2 ∧ 1 / 2 < t ∧ t < s + 1 / 2) ∧
      (reducedWinding (s, t) = -1 ↔ 1 / 2 < s ∧ t < 1 / 2 ∧ s - 1 / 2 < t) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨m₁, h₁, c₁⟩ : ∃ m₁ : ℤ, s - 0 - m₁ ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) ∧
      (s < 1 / 2 ∧ m₁ = 0 ∨ 1 / 2 < s ∧ m₁ = 1) := by
    rcases lt_or_gt_of_ne hs2 with h | h
    · exact ⟨0, ⟨by push_cast; linarith, by push_cast; linarith⟩, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨1, ⟨by push_cast; linarith, by push_cast; linarith⟩, Or.inr ⟨h, rfl⟩⟩
  obtain ⟨m₃, h₃, c₃⟩ : ∃ m₃ : ℤ, 0 - t - m₃ ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) ∧
      (t < 1 / 2 ∧ m₃ = 0 ∨ 1 / 2 < t ∧ m₃ = -1) := by
    rcases lt_or_gt_of_ne ht2 with h | h
    · exact ⟨0, ⟨by push_cast; linarith, by push_cast; linarith⟩, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨-1, ⟨by push_cast; linarith, by push_cast; linarith⟩, Or.inr ⟨h, rfl⟩⟩
  obtain ⟨m₂, h₂, c₂⟩ : ∃ m₂ : ℤ, t - s - m₂ ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) ∧
      (t < s - 1 / 2 ∧ m₂ = -1 ∨ s - 1 / 2 < t ∧ t < s + 1 / 2 ∧ m₂ = 0
        ∨ s + 1 / 2 < t ∧ m₂ = 1) := by
    rcases lt_or_gt_of_ne hm with h | h
    · exact ⟨-1, ⟨by push_cast; linarith, by push_cast; linarith⟩, Or.inl ⟨h, rfl⟩⟩
    rcases lt_or_gt_of_ne hp with h' | h'
    · exact ⟨0, ⟨by push_cast; linarith, by push_cast; linarith⟩, Or.inr (Or.inl ⟨h, h', rfl⟩)⟩
    · exact ⟨1, ⟨by push_cast; linarith, by push_cast; linarith⟩, Or.inr (Or.inr ⟨h', rfl⟩)⟩
  rw [reducedWinding_coe m₁ m₂ m₃ h₁ h₂ h₃]
  have k1 : (-(m₁ + m₂ + m₃ : ℤ) : ℝ) = 1 ↔ m₁ + m₂ + m₃ = -1 := by
    rw [neg_eq_iff_eq_neg]
    exact_mod_cast Iff.rfl
  have k2 : (-(m₁ + m₂ + m₃ : ℤ) : ℝ) = -1 ↔ m₁ + m₂ + m₃ = 1 := by
    rw [neg_inj]
    exact_mod_cast Iff.rfl
  rw [k1, k2]
  rcases c₁ with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases c₃ with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases c₂ with ⟨c, rfl⟩ | ⟨c, c', rfl⟩ | ⟨c, rfl⟩ <;>
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    first
    | omega
    | (exfalso; linarith [h.1, h.2.1, h.2.2])
    | exact ⟨by linarith, by linarith, by linarith⟩

/-- The volume of a set of pairs of phases, from its sections in representatives. -/
private theorem volume_eq_lintegral_sections {A : Set (UnitAddCircle × UnitAddCircle)}
    (hA : MeasurableSet A) :
    volume A = ∫⁻ s in Ioc (0 : ℝ) 1,
      volume ({t : ℝ | ((s : UnitAddCircle), (t : UnitAddCircle)) ∈ A} ∩ Ioc 0 1) := by
  have h := (AddCircle.measurePreserving_mk (1 : ℝ) 0)
  rw [zero_add] at h
  have h2 := h.prod h
  rw [← Measure.volume_eq_prod] at h2
  rw [← h2.measure_preimage hA.nullMeasurableSet, Measure.prod_apply (h2.measurable hA)]
  refine lintegral_congr fun s => ?_
  rw [Measure.restrict_apply (measurable_prodMk_left (h2.measurable hA))]
  rfl

/-- If the sections are the intervals `(α s, β s)` except at finitely many points, the volume is
`∫ (β - α)`. -/
private theorem volume_of_sections {A : Set (UnitAddCircle × UnitAddCircle)} (hA : MeasurableSet A)
    {α β : ℝ → ℝ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hin : ∀ s ∈ Ioo u v, s ≠ 1 / 2 → ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ ({1 / 2, s + 1 / 2, s - 1 / 2} :
      Set ℝ) → (((s : UnitAddCircle), (t : UnitAddCircle)) ∈ A ↔ t ∈ Ioo (α s) (β s)))
    (hout : ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ Icc u v → s ≠ 1 / 2 → ∀ t ∈ Ioo (0 : ℝ) 1,
      t ∉ ({1 / 2, s + 1 / 2, s - 1 / 2} : Set ℝ) →
        ((s : UnitAddCircle), (t : UnitAddCircle)) ∉ A)
    (hsub : ∀ s ∈ Ioo u v, Ioo (α s) (β s) ⊆ Ioo 0 1) (hle : ∀ s ∈ Ioo u v, α s ≤ β s)
    (hc : Continuous fun s => β s - α s) :
    volume A = ENNReal.ofReal (∫ s in u..v, (β s - α s)) := by
  have hae : ∀ᵐ s : ℝ, s ∉ ({u, v, 1 / 2, 1} : Set ℝ) :=
    compl_mem_ae_iff.2 ((Set.toFinite _).measure_zero _)
  have key : ∀ᵐ s : ℝ, s ∈ Ioc (0 : ℝ) 1 →
      volume ({t : ℝ | ((s : UnitAddCircle), (t : UnitAddCircle)) ∈ A} ∩ Ioc 0 1)
        = (Ioo u v).indicator (fun s => ENNReal.ofReal (β s - α s)) s := by
    filter_upwards [hae] with s hs hs01
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs
    obtain ⟨hsu, hsv, hs2, hs1⟩ := hs
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs01.1, lt_of_le_of_ne hs01.2 hs1⟩
    -- the sections agree with the intervals up to a finite set
    have hfin : ∀ᵐ t : ℝ, t ∉ ({1 / 2, s + 1 / 2, s - 1 / 2, 1} : Set ℝ) :=
      compl_mem_ae_iff.2 ((Set.toFinite _).measure_zero _)
    have hgood : ∀ t ∈ Ioc (0 : ℝ) 1, t ∉ ({1 / 2, s + 1 / 2, s - 1 / 2, 1} : Set ℝ) →
        t ∈ Ioo (0 : ℝ) 1 ∧ t ∉ ({1 / 2, s + 1 / 2, s - 1 / 2} : Set ℝ) := by
      intro t ht h
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at h ⊢
      exact ⟨⟨ht.1, lt_of_le_of_ne ht.2 h.2.2.2⟩, h.1, h.2.1, h.2.2.1⟩
    by_cases hmem : s ∈ Ioo u v
    · rw [indicator_of_mem hmem, ← Real.volume_Ioo]
      refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [hfin] with t ht
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨g1, g2⟩ := hgood t h2 ht
        exact (hin s hmem hs2 t g1 g2).1 h1
      · intro h1
        have h2 := hsub s hmem h1
        have h3 : t ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self h2
        exact ⟨(hin s hmem hs2 t h2 (hgood t h3 ht).2).2 h1, h3⟩
    · rw [indicator_of_notMem hmem]
      refine measure_mono_null (t := ({1 / 2, s + 1 / 2, s - 1 / 2, 1} : Set ℝ)) ?_
        ((Set.toFinite _).measure_zero _)
      rintro t ⟨h1, h2⟩
      by_contra ht
      obtain ⟨g1, g2⟩ := hgood t h2 ht
      refine hout s hs' (fun h => hmem ⟨lt_of_le_of_ne h.1 (Ne.symm hsu), lt_of_le_of_ne h.2 hsv⟩)
        hs2 t g1 g2 h1
  rw [volume_eq_lintegral_sections hA, setLIntegral_congr_fun_ae measurableSet_Ioc key,
    setLIntegral_indicator measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc hu hv)),
    intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => sub_nonneg.2 (hle s hs)

private theorem volume_reducedWinding_one :
    volume {p | reducedWinding p = 1} = ENNReal.ofReal (1 / 8) := by
  rw [volume_of_sections (A := {p | reducedWinding p = 1})
    (measurable_reducedWinding (measurableSet_singleton 1)) (α := fun _ => 1 / 2)
    (β := fun s => s + 1 / 2) (u := 0) (v := 1 / 2) le_rfl (by norm_num)
    (by norm_num)]
  · congr 1
    simp only [add_sub_cancel_right, integral_id]
    norm_num
  · intro s hs hs2 t ht h
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    refine (reducedWinding_values ⟨hs.1, hs.2.trans (by norm_num)⟩ ht hs2 h.1 h.2.1 h.2.2).1.trans
      ?_
    exact and_iff_right hs.2
  · intro s hs hs' hs2 t ht h
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    refine mt (reducedWinding_values hs ht hs2 h.1 h.2.1 h.2.2).1.1 fun hc => ?_
    exact hs' ⟨hs.1.le, hc.1.le⟩
  · intro s hs
    exact Ioo_subset_Ioo (by norm_num) (by linarith [hs.2])
  · intro s hs
    linarith [hs.1]
  · fun_prop

private theorem volume_reducedWinding_neg_one :
    volume {p | reducedWinding p = -1} = ENNReal.ofReal (1 / 8) := by
  rw [volume_of_sections (A := {p | reducedWinding p = -1})
    (measurable_reducedWinding (measurableSet_singleton (-1))) (α := fun s => s - 1 / 2)
    (β := fun _ => 1 / 2) (u := 1 / 2) (v := 1) (by norm_num)
    (by norm_num) le_rfl]
  · congr 1
    have e : (fun s : ℝ => 1 / 2 - (s - 1 / 2)) = fun s => 1 - s := funext fun s => by ring
    rw [e, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const]
    norm_num
  · intro s hs hs2 t ht h
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    refine (reducedWinding_values ⟨lt_trans (by norm_num) hs.1, hs.2⟩ ht hs2 h.1 h.2.1
      h.2.2).2.trans ?_
    exact (and_iff_right hs.1).trans and_comm
  · intro s hs hs' hs2 t ht h
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    refine mt (reducedWinding_values hs ht hs2 h.1 h.2.1 h.2.2).2.1 fun hc => ?_
    exact hs' ⟨hc.1.le, hs.2.le⟩
  · intro s hs
    exact Ioo_subset_Ioo (by linarith [hs.1]) (by norm_num)
  · intro s hs
    linarith [hs.2]
  · fun_prop

/-- The volume of a set of triples of phases that depends on the differences only. -/
private theorem volume_of_reduced {A : Set (UnitAddCircle × UnitAddCircle)} (hA : MeasurableSet A) :
    volume {θ : UnitAddCircle × UnitAddCircle × UnitAddCircle |
      (θ.2.1 - θ.1, θ.2.2 - θ.1) ∈ A} = volume A := by
  have h : MeasurePreserving (fun θ : UnitAddCircle × UnitAddCircle × UnitAddCircle =>
      (θ.1, (θ.2.1 - θ.1, θ.2.2 - θ.1))) volume volume := by
    refine MeasurePreserving.skew_product (g := fun a (q : UnitAddCircle × UnitAddCircle) =>
      (q.1 - a, q.2 - a)) (MeasurePreserving.id volume) (by fun_prop)
      (Filter.Eventually.of_forall fun a => ?_)
    exact ((measurePreserving_sub_right volume a).prod
      (measurePreserving_sub_right volume a)).map_eq
  have e : {θ : UnitAddCircle × UnitAddCircle × UnitAddCircle | (θ.2.1 - θ.1, θ.2.2 - θ.1) ∈ A}
      = (fun θ => (θ.1, (θ.2.1 - θ.1, θ.2.2 - θ.1))) ⁻¹' (univ ×ˢ A) := by
    ext θ
    simp
  rw [e, h.measure_preimage (MeasurableSet.univ.prod hA).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, UnitAddCircle.measure_univ, one_mul]

private theorem volume_junction_eq (w : ℝ) :
    volume {θ : UnitAddCircle × UnitAddCircle × UnitAddCircle |
      junctionWinding θ.1 θ.2.1 θ.2.2 = w} = volume {p | reducedWinding p = w} := by
  simp only [junctionWinding_eq_reduced]
  exact volume_of_reduced (measurable_reducedWinding (measurableSet_singleton w))

/-- **A string with the winding number `+1` forms with the probability `1/8`**, for three
independent uniform phases. -/
theorem volume_junctionWinding_one :
    volume {θ : UnitAddCircle × UnitAddCircle × UnitAddCircle |
      junctionWinding θ.1 θ.2.1 θ.2.2 = 1} = ENNReal.ofReal (1 / 8) :=
  (volume_junction_eq 1).trans volume_reducedWinding_one

/-- A string with the winding number `-1` forms with the probability `1/8`. -/
theorem volume_junctionWinding_neg_one :
    volume {θ : UnitAddCircle × UnitAddCircle × UnitAddCircle |
      junctionWinding θ.1 θ.2.1 θ.2.2 = -1} = ENNReal.ofReal (1 / 8) :=
  (volume_junction_eq (-1)).trans volume_reducedWinding_neg_one

/-- **The probability that there is a string at the junction of three domains is `1/4`.** The
measure of all triples of phases is `1`. -/
theorem volume_junction_string :
    volume {θ : UnitAddCircle × UnitAddCircle × UnitAddCircle |
      junctionWinding θ.1 θ.2.1 θ.2.2 ≠ 0} = ENNReal.ofReal (1 / 4) := by
  have e : {θ : UnitAddCircle × UnitAddCircle × UnitAddCircle |
        junctionWinding θ.1 θ.2.1 θ.2.2 ≠ 0}
      = {θ | junctionWinding θ.1 θ.2.1 θ.2.2 = 1}
        ∪ {θ | junctionWinding θ.1 θ.2.1 θ.2.2 = -1} := by
    ext θ
    rcases junctionWinding_eq θ.1 θ.2.1 θ.2.2 with h | h | h <;>
      simp only [mem_union, mem_ofPred_eq, h] <;> norm_num
  have hm : MeasurableSet {θ : UnitAddCircle × UnitAddCircle × UnitAddCircle |
      junctionWinding θ.1 θ.2.1 θ.2.2 = -1} := by
    simp only [junctionWinding_eq_reduced]
    exact (measurable_reducedWinding.comp (by fun_prop)) (measurableSet_singleton (-1))
  rw [e, measure_union (Set.disjoint_left.2 fun θ h1 h2 => ?_) hm, volume_junctionWinding_one,
    volume_junctionWinding_neg_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  · norm_num
  · rw [mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    norm_num at h2

/-- **Walls**: for two domains that choose one of two vacua independently and with equal
probabilities there is a wall between them with the probability `1/2`. -/
theorem probability_wall :
    Measure.uniformOfFinset (Finset.univ : Finset (Bool × Bool)) {v | v.1 ≠ v.2} = 1 / 2 := by
  have e : {v : Bool × Bool | v.1 ≠ v.2} = {(true, false)} ∪ {(false, true)} := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp
  rw [e, measure_union (by simp) (measurableSet_singleton _),
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    show (Finset.univ : Finset (Bool × Bool)).card = 2 * 2 by rfl, Nat.cast_mul,
    Nat.cast_ofNat, ← two_mul, ENNReal.mul_inv (Or.inl two_ne_zero)
      (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, one_div]

end PhysicsMath.ClassicalFieldTheory.Vortices
