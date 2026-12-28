module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.StatisticalMechanics.HardSpheres.Postulates
public import PhysicsMath.StatisticalMechanics.KineticTheory.Collision

/-!
# Consequences of the equations of motion of hard spheres

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `HasBinaryContacts`: every sphere touches at most one other sphere

## Main results
- `IsHardSphereMotion.collision`: **the law of the collision** `(v_i', v_j') = collide n v_i v_j`
  with `n = (x_i - x_j)/ε`
- `IsHardSphereMotion.sum_velocity`, `IsHardSphereMotion.sum_radiusSq_velocity`: conservation of
  momentum and energy
- `IsHardSphereMotion.angularMomentum`: conservation of angular momentum, for motions in which all
  contacts are between two spheres
- `IsHardSphereMotion.unique`: a motion with contacts between two spheres only is determined by
  its initial state
- `IsHardSphereMotion.reverse`: **the motion is reversible**
- `IsHardSphereMotion.shift`, `IsHardSphereMotion.glue`, `IsHardSphereMotion.comp_perm`

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.KineticTheory
open scoped Topology Matrix

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε T t : ℝ} {x v x' v' : ℝ → Fin N → Space3} {w w' y : Fin N → Space3}
  {i j k : Fin N}

/-- Every sphere touches at most one other sphere. -/
def HasBinaryContacts (ε : ℝ) (y : Fin N → Space3) : Prop :=
  ∀ i j k, InContact ε y i j → InContact ε y i k → j = k

theorem InContact.symm (h : InContact ε y i j) : InContact ε y j i := by
  refine ⟨h.1.symm, ?_⟩
  rw [← h.2, ← neg_sub, radiusSq_eq_dotProduct_self, neg_dotProduct_neg,
    radiusSq_eq_dotProduct_self]

theorem HasBinaryContacts.isBinaryContact (h : HasBinaryContacts ε y) (hc : InContact ε y i j) :
    IsBinaryContact ε y i j :=
  ⟨hc, fun k hkj hki => ⟨fun h' => hki (h i k j h' hc), fun h' => hkj (h j k i h' hc.symm)⟩⟩

theorem IsIncomingVelocity.unique (h : IsIncomingVelocity x v t w)
    (h' : IsIncomingVelocity x v t w') : w = w' := by
  obtain ⟨s, hs⟩ := (h.and h').exists
  exact hs.1.1.symm.trans hs.2.1

/-- Spheres that arrive at a contact do not move apart. -/
theorem IsHardSphereMotion.incoming_nonpos (h : IsHardSphereMotion ε T x v)
    (ht : t ∈ Ioc 0 T) (hw : IsIncomingVelocity x v t w) (hc : InContact ε (x t) i j) :
    (x t i - x t j) ⬝ᵥ (w i - w j) ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  set d := x t i - x t j with hd
  set u := w i - w j with hu
  have hupos : 0 < radiusSq u := by
    refine radiusSq_pos fun h0 => ?_
    rw [h0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  set δ := d ⬝ᵥ u / radiusSq u with hδ
  have hδ0 : 0 < δ := div_pos hpos hupos
  have h1 : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo (max 0 (t - δ)) t :=
    Ioo_mem_nhdsLT (max_lt ht.1 (by linarith))
  obtain ⟨s, ⟨-, hsx⟩, hs⟩ := (hw.and h1).exists
  have hs0 : 0 < s := (le_max_left _ _).trans_lt hs.1
  have hsδ : t - δ < s := (le_max_right _ _).trans_lt hs.1
  have hout := h.outside s ⟨hs0.le, hs.2.le.trans ht.2⟩ i j hc.1
  have hsd : x s i - x s j = d + (s - t) • u := by
    rw [hsx, hd, hu]
    simp only [Pi.add_apply, Pi.smul_apply]
    module
  have hexp : radiusSq (d + (s - t) • u)
      = radiusSq d + 2 * (s - t) * (d ⬝ᵥ u) + (s - t) ^ 2 * radiusSq u := by
    simp only [radiusSq_eq_dotProduct_self, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm u d]
    ring
  have hδu : δ * radiusSq u = d ⬝ᵥ u := by
    rw [hδ, div_mul_cancel₀ _ hupos.ne']
  rw [hsd, hexp, hc.2] at hout
  have h2 : 0 < t - s := by linarith [hs.2]
  have h3 : t - s < 2 * δ := by linarith
  have h4 : (t - s) * radiusSq u < 2 * (d ⬝ᵥ u) := by
    have := mul_lt_mul_of_pos_right h3 hupos
    linear_combination this + 2 * hδu
  have h5 := mul_lt_mul_of_pos_left h4 h2
  nlinarith

/-- **The law of the collision**: two spheres that touch each other and no other sphere exchange
momentum along the unit vector `n = (x_i - x_j)/ε` of the line of the centres,
`v_i' = v_i - ((v_i - v_j)·n) n` and `v_j' = v_j + ((v_i - v_j)·n) n`. -/
theorem IsHardSphereMotion.collision (h : IsHardSphereMotion ε T x v) (hε : 0 < ε)
    (ht : t ∈ Ioc 0 T) (hw : IsIncomingVelocity x v t w) (hc : IsBinaryContact ε (x t) i j) :
    (v t i, v t j) = collide (ε⁻¹ • (x t i - x t j)) (w i) (w j) := by
  obtain ⟨κ, h1, h2⟩ := h.momentum_transfer t ht w hw i j hc
  set d := x t i - x t j with hd
  have hvi : v t i = w i + κ • d := by rw [← h1]; abel
  have hvj : v t j = w j - κ • d := by rw [sub_eq_add_neg, ← h2]; abel
  have hdd : d ⬝ᵥ d = ε ^ 2 := by rw [← radiusSq_eq_dotProduct_self, hc.1.2]
  have henergy := h.pair_energy t ht w hw i j hc
  rw [hvi, hvj] at henergy
  have hquad : κ * ((w i - w j) ⬝ᵥ d + κ * ε ^ 2) = 0 := by
    have : radiusSq (w i + κ • d) + radiusSq (w j - κ • d)
        = radiusSq (w i) + radiusSq (w j) + 2 * (κ * ((w i - w j) ⬝ᵥ d + κ * ε ^ 2)) := by
      simp only [radiusSq_eq_dotProduct_self, add_dotProduct, dotProduct_add, sub_dotProduct,
        dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm d (w i),
        dotProduct_comm d (w j), hdd]
      ring
    rw [this] at henergy
    linarith
  have hκ : κ * ε ^ 2 = -((w i - w j) ⬝ᵥ d) := by
    rcases mul_eq_zero.1 hquad with h0 | h0
    · have hin := h.incoming_nonpos ht hw hc.1
      have hout := h.leaves t ht i j hc.1
      rw [← hd] at hin hout
      rw [hvi, hvj, h0, zero_smul, add_zero, sub_zero] at hout
      have : (w i - w j) ⬝ᵥ d = 0 := by
        rw [dotProduct_comm]
        exact le_antisymm hin hout
      rw [h0, this]
      ring
    · linarith
  have hκ' : (w i - w j) ⬝ᵥ (ε⁻¹ • d) * ε⁻¹ = -κ := by
    have h1 : (w i - w j) ⬝ᵥ d = -(κ * ε ^ 2) := by linarith
    rw [dotProduct_smul, smul_eq_mul, h1]
    field_simp
  have e : ((w i - w j) ⬝ᵥ (ε⁻¹ • d)) • (ε⁻¹ • d) = -(κ • d) := by
    rw [smul_smul, hκ', neg_smul]
  rw [collide, e, hvi, hvj, sub_neg_eq_add, ← sub_eq_add_neg]

/-! ## Conserved quantities -/

/-- A quantity that is constant in free flight and does not jump is conserved. -/
theorem IsHardSphereMotion.conserved {α : Type*} (h : IsHardSphereMotion ε T x v)
    (Q : (Fin N → Space3) → (Fin N → Space3) → α)
    (hfree : ∀ (y u : Fin N → Space3) (s : ℝ), Q (y + s • u) u = Q y u)
    (hjump : ∀ t ∈ Ioc 0 T, ∀ w, IsIncomingVelocity x v t w → Q (x t) (v t) = Q (x t) w)
    (ht : t ∈ Icc 0 T) : Q (x t) (v t) = Q (x 0) (v 0) := by
  set s : Set ℝ := {t | Q (x t) (v t) = Q (x 0) (v 0)} with hs
  suffices Icc 0 T ⊆ s from this ht
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2
  by_contra hbad
  set B := Icc 0 T \ s with hB
  have hne : B.Nonempty := by
    obtain ⟨r, hr, hr'⟩ := not_subset.1 hbad
    exact ⟨r, hr, hr'⟩
  have hbdd : BddBelow B := ⟨0, fun r hr => hr.1.1⟩
  set b := sInf B with hb
  have hb0 : 0 ≤ b := le_csInf hne fun r hr => hr.1.1
  have hbT : b ≤ T := by
    obtain ⟨r, hr⟩ := hne
    exact (csInf_le hbdd hr).trans hr.1.2
  have hbefore : ∀ r, 0 ≤ r → r < b → r ∈ s := by
    intro r hr0 hrb
    by_contra hr
    exact absurd (csInf_le hbdd ⟨⟨hr0, hrb.le.trans hbT⟩, hr⟩) (not_le.2 hrb)
  have hbs : b ∈ s := by
    rcases hb0.eq_or_lt with h0 | h0
    · rw [← h0]
      rfl
    · have hmem : b ∈ Ioc 0 T := ⟨h0, hbT⟩
      obtain ⟨w, hw⟩ := h.free_before b hmem
      obtain ⟨r, hr, hr'⟩ := (hw.and (Ioo_mem_nhdsLT h0)).exists
      have h1 : Q (x r) (v r) = Q (x 0) (v 0) := hbefore r hr'.1.le hr'.2
      rw [hr.1, hr.2, hfree] at h1
      exact (hjump b hmem w hw).trans h1
  rcases hbT.eq_or_lt with hbT' | hbT'
  · obtain ⟨r, hr⟩ := hne
    have : r < b := by
      refine (hr.1.2.trans_eq hbT'.symm).lt_of_ne fun h => hr.2 (h ▸ hbs)
    exact absurd (csInf_le hbdd hr) (not_le.2 this)
  · obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (h.free_after b ⟨hb0, hbT'⟩)
    obtain ⟨r, hr, hru⟩ := exists_lt_of_csInf_lt hne (show sInf B < u from hu)
    have hbr : b ≤ r := csInf_le hbdd hr
    refine hr.2 ?_
    have h' := hsub ⟨hbr, hru⟩
    show Q (x r) (v r) = Q (x 0) (v 0)
    rw [h'.1, h'.2, hfree]
    exact hbs

/-- **Conservation of momentum.** -/
theorem IsHardSphereMotion.sum_velocity (h : IsHardSphereMotion ε T x v) (ht : t ∈ Icc 0 T) :
    ∑ i, v t i = ∑ i, v 0 i :=
  h.conserved (fun _ u => ∑ i, u i) (fun _ _ _ => rfl) h.momentum ht

/-- **Conservation of kinetic energy.** -/
theorem IsHardSphereMotion.sum_radiusSq_velocity (h : IsHardSphereMotion ε T x v)
    (ht : t ∈ Icc 0 T) : ∑ i, radiusSq (v t i) = ∑ i, radiusSq (v 0 i) :=
  h.conserved (fun _ u => ∑ i, radiusSq (u i)) (fun _ _ _ => rfl) h.energy ht

open Classical in
/-- The sphere that touches `i`, or `i` itself. -/
noncomputable def partner (ε : ℝ) (y : Fin N → Space3) (i : Fin N) : Fin N :=
  if h : ∃ j, InContact ε y i j then h.choose else i

theorem HasBinaryContacts.partner_eq (hb : HasBinaryContacts ε y) (hc : InContact ε y i j) :
    partner ε y i = j := by
  have h : ∃ j, InContact ε y i j := ⟨j, hc⟩
  rw [partner, dite_eq_left_of_eq_true (eq_true h)]
  exact hb i _ j h.choose_spec hc

theorem partner_of_free (h : ∀ j, ¬InContact ε y i j) : partner ε y i = i := by
  rw [partner, dite_eq_right_of_eq_false (eq_false (not_exists.2 h))]

/-- **Conservation of angular momentum** `∑ x_i × v_i`, for a motion in which all contacts are
between two spheres. At a contact of three or more spheres the postulates do not give it. -/
theorem IsHardSphereMotion.angularMomentum (h : IsHardSphereMotion ε T x v)
    (hb : ∀ t ∈ Icc 0 T, HasBinaryContacts ε (x t)) (ht : t ∈ Icc 0 T) :
    ∑ i, x t i ⨯₃ v t i = ∑ i, x 0 i ⨯₃ v 0 i := by
  refine h.conserved (fun y u => ∑ i, y i ⨯₃ u i) (fun y u s => ?_) (fun t ht w hw => ?_) ht
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [cross_self]
  have hbin := hb t (Ioc_subset_Icc_self ht)
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have key : ∀ i, x t i ⨯₃ v t i - x t i ⨯₃ w i = x t i ⨯₃ (v t i - w i) := fun i =>
    (map_sub _ _ _).symm
  simp only [key]
  have hfree : ∀ i, (∀ j, ¬InContact ε (x t) i j) → x t i ⨯₃ (v t i - w i) = 0 := by
    intro i hi
    rw [h.velocity_of_no_contact t ht w hw i hi, sub_self, map_zero]
  have hcases : ∀ i, (∀ j, ¬InContact ε (x t) i j) ∨ InContact ε (x t) i (partner ε (x t) i) := by
    intro i
    by_cases hi : ∃ j, InContact ε (x t) i j
    · obtain ⟨j, hj⟩ := hi
      exact Or.inr (hbin.partner_eq hj ▸ hj)
    · exact Or.inl (not_exists.1 hi)
  have hinv : ∀ i, partner ε (x t) (partner ε (x t) i) = i := by
    intro i
    rcases hcases i with hi | hi
    · rw [partner_of_free hi, partner_of_free hi]
    · exact hbin.partner_eq hi.symm
  refine Finset.sum_involution (fun i _ => partner ε (x t) i) (fun i _ => ?_) (fun i _ hne => ?_)
    (fun _ _ => Finset.mem_univ _) (fun i _ => hinv i)
  · rcases hcases i with hi | hi
    · rw [partner_of_free hi, hfree i hi, add_zero]
    · obtain ⟨κ, h1, h2⟩ := h.momentum_transfer t ht w hw _ _ (hbin.isBinaryContact hi)
      rw [h1, h2, map_neg, ← sub_eq_add_neg, ← LinearMap.sub_apply, ← map_sub,
        map_smul, cross_self, smul_zero]
  · rcases hcases i with hi | hi
    · exact absurd (hfree i hi) hne
    · exact hi.1.symm

/-- A point that moves on straight lines, with a speed at most `R`, does not move further than
`R (t - s)`. -/
theorem radius_sub_le_of_free {f u : ℝ → Space3} {R s : ℝ} (hR : 0 ≤ R)
    (hcont : ContinuousOn f (Icc s t))
    (hfree : ∀ r ∈ Ico s t, ∀ᶠ q in 𝓝[≥] r, f q = f r + (q - r) • u r)
    (hu : ∀ r ∈ Ico s t, radiusSq (u r) ≤ R ^ 2) (hst : s ≤ t) :
    radius (f t - f s) ≤ R * (t - s) := by
  set g : ℝ → EuclideanSpace ℝ (Fin 3) := fun r => WithLp.toLp 2 (f r) with hg
  have hcont' : ContinuousOn g (Icc s t) := (PiLp.continuous_toLp 2 _).comp_continuousOn hcont
  have hder : ∀ r ∈ Ico s t, HasDerivWithinAt g (WithLp.toLp 2 (u r)) (Ici r) r := by
    intro r hr
    have h1 : HasDerivAt (fun q => g r + (q - r) • WithLp.toLp 2 (u r))
        (WithLp.toLp 2 (u r)) r := by
      simpa using (((hasDerivAt_id r).sub_const r).smul_const (WithLp.toLp 2 (u r))).const_add
        (g r)
    refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
    refine (hfree r hr).mono fun q hq => ?_
    simp only [hg, hq, WithLp.toLp_add, WithLp.toLp_smul]
  have h2 := norm_image_sub_le_of_norm_deriv_right_le_segment (C := R) hcont' hder
    (fun r hr => by
      rw [← radius_eq_norm, radius]
      refine (Real.sqrt_le_sqrt (hu r hr)).trans ?_
      rw [Real.sqrt_sq hR]) t ⟨hst, le_rfl⟩
  rwa [hg, ← WithLp.toLp_sub, ← radius_eq_norm] at h2

/-- A sphere does not move further than its speed allows. -/
theorem IsHardSphereMotion.radius_sub_le (h : IsHardSphereMotion ε T x v) {R s : ℝ} (hR : 0 ≤ R)
    (hv : ∀ r ∈ Ico 0 T, radiusSq (v r i) ≤ R ^ 2) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    radius (x t i - x s i) ≤ R * (t - s) := by
  have hmem : ∀ r ∈ Ico s t, r ∈ Ico 0 T := fun r hr => ⟨hs.trans hr.1, hr.2.trans_le ht⟩
  refine radius_sub_le_of_free (f := fun r => x r i) (u := fun r => v r i) hR
    ((continuous_apply i).comp_continuousOn (h.continuousOn.mono (Icc_subset_Icc hs ht)))
    (fun r hr => ?_) (fun r hr => hv r (hmem r hr)) hst
  refine (h.free_after r (hmem r hr)).mono fun q hq => ?_
  rw [hq.2]
  rfl

/-! ## Uniqueness -/

/-- **A motion with contacts between two spheres only is the only motion with its initial
state.** -/
theorem IsHardSphereMotion.unique (h : IsHardSphereMotion ε T x v)
    (h' : IsHardSphereMotion ε T x' v') (hε : 0 < ε)
    (hb : ∀ t ∈ Icc 0 T, HasBinaryContacts ε (x t)) (hx : x' 0 = x 0) (hv : v' 0 = v 0)
    (ht : t ∈ Icc 0 T) : x' t = x t ∧ v' t = v t := by
  set s : Set ℝ := {t | x' t = x t ∧ v' t = v t} with hs
  suffices Icc 0 T ⊆ s from this ht
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2
  by_contra hbad
  set B := Icc 0 T \ s with hB
  have hne : B.Nonempty := by
    obtain ⟨r, hr, hr'⟩ := not_subset.1 hbad
    exact ⟨r, hr, hr'⟩
  have hbdd : BddBelow B := ⟨0, fun r hr => hr.1.1⟩
  set b := sInf B with hbB
  have hb0 : 0 ≤ b := le_csInf hne fun r hr => hr.1.1
  have hbT : b ≤ T := by
    obtain ⟨r, hr⟩ := hne
    exact (csInf_le hbdd hr).trans hr.1.2
  have hbefore : ∀ r, 0 ≤ r → r < b → r ∈ s := by
    intro r hr0 hrb
    by_contra hr
    exact absurd (csInf_le hbdd ⟨⟨hr0, hrb.le.trans hbT⟩, hr⟩) (not_le.2 hrb)
  have hbs : b ∈ s := by
    rcases hb0.eq_or_lt with h0 | h0
    · rw [← h0]
      exact ⟨hx, hv⟩
    have hmem : b ∈ Ioc 0 T := ⟨h0, hbT⟩
    obtain ⟨w, hw⟩ := h.free_before b hmem
    obtain ⟨w', hw'⟩ := h'.free_before b hmem
    obtain ⟨r, ⟨hr, hr2⟩, hr'⟩ := ((hw.and hw').and (Ioo_mem_nhdsLT h0)).exists
    have h1 : x' r = x r ∧ v' r = v r := hbefore r hr'.1.le hr'.2
    have hww : w' = w := by rw [← hr2.1, ← hr.1]; exact h1.2
    rw [hww] at hw' hr2
    have hxb : x' b = x b := by
      have := h1.1
      rw [hr.2, hr2.2] at this
      exact add_right_cancel this
    have hbin := hb b ⟨hb0, hbT⟩
    refine ⟨hxb, funext fun i => ?_⟩
    by_cases hi : ∃ j, InContact ε (x b) i j
    · obtain ⟨j, hj⟩ := hi
      have h2 := h.collision hε hmem hw (hbin.isBinaryContact hj)
      have h3 := h'.collision (i := i) (j := j) hε hmem hw' (hxb ▸ hbin.isBinaryContact hj)
      rw [hxb, ← h2] at h3
      exact (Prod.mk.inj h3).1
    · rw [h.velocity_of_no_contact b hmem w hw i (not_exists.1 hi),
        h'.velocity_of_no_contact b hmem w hw' i (hxb ▸ not_exists.1 hi)]
  rcases hbT.eq_or_lt with hbT' | hbT'
  · obtain ⟨r, hr⟩ := hne
    have : r < b := by
      refine (hr.1.2.trans_eq hbT'.symm).lt_of_ne fun h => hr.2 (h ▸ hbs)
    exact absurd (csInf_le hbdd hr) (not_le.2 this)
  · obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      ((h.free_after b ⟨hb0, hbT'⟩).and (h'.free_after b ⟨hb0, hbT'⟩))
    obtain ⟨r, hr, hru⟩ := exists_lt_of_csInf_lt hne (show sInf B < u from hu)
    have hbr : b ≤ r := csInf_le hbdd hr
    refine hr.2 ?_
    have h1 := hsub ⟨hbr, hru⟩
    refine ⟨?_, ?_⟩
    · rw [h1.1.2, h1.2.2, hbs.1, hbs.2]
    · rw [h1.1.1, h1.2.1, hbs.2]

/-! ## Exchanging the spheres -/

/-- Numbering the spheres differently gives a motion again. -/
theorem IsHardSphereMotion.comp_perm (h : IsHardSphereMotion ε T x v) (σ : Equiv.Perm (Fin N)) :
    IsHardSphereMotion ε T (fun t => x t ∘ σ) (fun t => v t ∘ σ) := by
  have hin : ∀ t w, IsIncomingVelocity (fun t => x t ∘ σ) (fun t => v t ∘ σ) t w →
      IsIncomingVelocity x v t (w ∘ σ.symm) := by
    intro t w hw
    refine hw.mono fun s hs => ⟨?_, ?_⟩
    · funext i
      simpa using congrFun hs.1 (σ.symm i)
    · funext i
      simpa using congrFun hs.2 (σ.symm i)
  have hc : ∀ (y : Fin N → Space3) i j, InContact ε (y ∘ σ) i j ↔ InContact ε y (σ i) (σ j) :=
    fun y i j => and_congr σ.injective.ne_iff.symm Iff.rfl
  have hbc : ∀ (y : Fin N → Space3) i j, IsBinaryContact ε (y ∘ σ) i j →
      IsBinaryContact ε y (σ i) (σ j) := by
    intro y i j hb
    refine ⟨(hc y i j).1 hb.1, fun k hki hkj => ?_⟩
    obtain ⟨k, rfl⟩ := σ.surjective k
    have h := hb.2 k (fun h => hki (congrArg σ h)) (fun h => hkj (congrArg σ h))
    exact ⟨mt (hc y i k).2 h.1, mt (hc y j k).2 h.2⟩
  have hsum : ∀ f : Fin N → Space3, ∑ i, f (σ i) = ∑ i, f i := fun f => Equiv.sum_comp σ f
  have hsum' : ∀ f : Fin N → ℝ, ∑ i, f (σ i) = ∑ i, f i := fun f => Equiv.sum_comp σ f
  have hw' : ∀ (w : Fin N → Space3) i, (w ∘ σ.symm) (σ i) = w i := fun w i => by simp
  refine ⟨?_, fun t ht i j hij => h.outside t ht _ _ (σ.injective.ne hij), fun t ht => ?_,
    fun t ht => ?_, fun t ht w hw i hi => ?_, fun t ht w hw i j hb => ?_,
    fun t ht w hw i j hb => ?_, fun t ht w hw => ?_, fun t ht w hw => ?_,
    fun t ht i j hb => h.leaves t ht _ _ ((hc _ i j).1 hb)⟩
  · exact (continuous_pi fun i => continuous_apply (σ i)).comp_continuousOn h.continuousOn
  · exact (h.free_after t ht).mono fun s hs =>
      ⟨congrArg (fun f => f ∘ σ) hs.1, congrArg (fun f => f ∘ σ) hs.2⟩
  · obtain ⟨w, hw⟩ := h.free_before t ht
    exact ⟨w ∘ σ, hw.mono fun s hs =>
      ⟨congrArg (fun f => f ∘ σ) hs.1, congrArg (fun f => f ∘ σ) hs.2⟩⟩
  · have := h.velocity_of_no_contact t ht _ (hin t w hw) (σ i) (fun j => by
      obtain ⟨j, rfl⟩ := σ.surjective j
      exact mt (hc _ i j).2 (hi j))
    rwa [hw'] at this
  · obtain ⟨κ, h1, h2⟩ := h.momentum_transfer t ht _ (hin t w hw) _ _ (hbc _ i j hb)
    rw [hw'] at h1 h2
    exact ⟨κ, h1, h2⟩
  · have := h.pair_energy t ht _ (hin t w hw) _ _ (hbc _ i j hb)
    rwa [hw', hw'] at this
  · have := h.momentum t ht _ (hin t w hw)
    rw [← hsum (v t), ← hsum (w ∘ σ.symm)] at this
    simpa using this
  · have := h.energy t ht _ (hin t w hw)
    rw [← hsum' fun i => radiusSq (v t i),
      ← hsum' fun i => radiusSq ((w ∘ σ.symm) i)] at this
    simpa using this

/-! ## Shifting and joining -/

/-- A part of a motion, with the clock started anew, is a motion. -/
theorem IsHardSphereMotion.shift (h : IsHardSphereMotion ε T x v) {s S : ℝ} (hs : 0 ≤ s)
    (hS : s + S ≤ T) :
    IsHardSphereMotion ε S (fun t => x (s + t)) (fun t => v (s + t)) := by
  have hmaps : MapsTo (fun t => s + t) (Icc 0 S) (Icc 0 T) := fun t ht =>
    ⟨add_nonneg hs ht.1, by linarith [ht.2]⟩
  have hge : ∀ t : ℝ, Tendsto (fun r => s + r) (𝓝[≥] t) (𝓝[≥] (s + t)) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const_add s).tendsto t |>.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : t ≤ r) => show s + t ≤ s + r by linarith)
  have hlt : ∀ t : ℝ, Tendsto (fun r => s + r) (𝓝[<] t) (𝓝[<] (s + t)) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const_add s).tendsto t |>.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : r < t) => show s + r < s + t by linarith)
  have hsub : ∀ t : ℝ, Tendsto (fun r => r - s) (𝓝[<] (s + t)) (𝓝[<] t) := fun t => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun r (hr : r < s + t) => show r - s < t by linarith)
    have := (by fun_prop : Continuous fun r : ℝ => r - s).tendsto (s + t)
    rw [add_sub_cancel_left] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hin : ∀ t w, IsIncomingVelocity (fun t => x (s + t)) (fun t => v (s + t)) t w →
      IsIncomingVelocity x v (s + t) w := by
    intro t w hw
    refine ((hsub t).eventually hw).mono fun r hr => ?_
    simp only [add_sub_cancel] at hr
    refine ⟨hr.1, hr.2.trans ?_⟩
    congr 2
    ring
  have hIoc : ∀ t ∈ Ioc 0 S, s + t ∈ Ioc 0 T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨h.continuousOn.comp (by fun_prop) hmaps, fun t ht => h.outside _ (hmaps ht),
    fun t ht => ?_, fun t ht => ?_,
    fun t ht w hw => h.velocity_of_no_contact _ (hIoc t ht) w (hin t w hw),
    fun t ht w hw => h.momentum_transfer _ (hIoc t ht) w (hin t w hw),
    fun t ht w hw => h.pair_energy _ (hIoc t ht) w (hin t w hw),
    fun t ht w hw => h.momentum _ (hIoc t ht) w (hin t w hw),
    fun t ht w hw => h.energy _ (hIoc t ht) w (hin t w hw), fun t ht => h.leaves _ (hIoc t ht)⟩
  · have ht' : s + t ∈ Ico 0 T := ⟨add_nonneg hs ht.1, by linarith [ht.2]⟩
    refine ((hge t).eventually (h.free_after _ ht')).mono fun r hr => ⟨hr.1, hr.2.trans ?_⟩
    congr 2
    ring
  · obtain ⟨w, hw⟩ := h.free_before _ (hIoc t ht)
    refine ⟨w, ((hlt t).eventually hw).mono fun r hr => ⟨hr.1, hr.2.trans ?_⟩⟩
    congr 2
    ring

/-- **Two motions that follow one another** make one motion. -/
theorem IsHardSphereMotion.glue {a b : ℝ} {x₁ v₁ x₂ v₂ : ℝ → Fin N → Space3}
    (h₁ : IsHardSphereMotion ε a x₁ v₁) (h₂ : IsHardSphereMotion ε b x₂ v₂)
    (hx : x₂ 0 = x₁ a) (hv : v₂ 0 = v₁ a) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsHardSphereMotion ε (a + b) (fun t => if t ≤ a then x₁ t else x₂ (t - a))
      (fun t => if t ≤ a then v₁ t else v₂ (t - a)) := by
  set x : ℝ → Fin N → Space3 := fun t => if t ≤ a then x₁ t else x₂ (t - a) with hxdef
  set v : ℝ → Fin N → Space3 := fun t => if t ≤ a then v₁ t else v₂ (t - a) with hvdef
  have hxl : ∀ t ≤ a, x t = x₁ t := fun t ht => ite_eq_left ht
  have hvl : ∀ t ≤ a, v t = v₁ t := fun t ht => ite_eq_left ht
  have hxr : ∀ t, a ≤ t → x t = x₂ (t - a) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [hxl _ le_rfl, sub_self, hx]
    · exact ite_eq_right (not_le.2 ht)
  have hvr : ∀ t, a ≤ t → v t = v₂ (t - a) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [hvl _ le_rfl, sub_self, hv]
    · exact ite_eq_right (not_le.2 ht)
  have hsub : ∀ t, a < t → Tendsto (fun r => r - a) (𝓝[<] t) (𝓝[<] (t - a)) := fun t _ =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : r < t) => show r - a < t - a by linarith)
  have hge : ∀ t : ℝ, Tendsto (fun r => r - a) (𝓝[≥] t) (𝓝[≥] (t - a)) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : t ≤ r) => show t - a ≤ r - a by linarith)
  -- the incoming velocity is that of the part before
  have hinl : ∀ t ≤ a, ∀ w, IsIncomingVelocity x v t w → IsIncomingVelocity x₁ v₁ t w := by
    intro t ht w hw
    refine (hw.and eventually_mem_nhdsWithin).mono fun r hr => ?_
    have hr' : r ≤ a := (show r < t from hr.2).le.trans ht
    rw [← hvl r hr', ← hxl r hr', ← hxl t ht]
    exact hr.1
  have hinr : ∀ t, a < t → ∀ w, IsIncomingVelocity x v t w →
      IsIncomingVelocity x₂ v₂ (t - a) w := by
    intro t ht w hw
    have hback : Tendsto (fun r => r + a) (𝓝[<] (t - a)) (𝓝[<] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_mem_nhdsWithin.mono fun r (hr : r < t - a) => show r + a < t by linarith)
      have := (continuous_add_const a).tendsto (t - a)
      rw [sub_add_cancel] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ r in 𝓝[<] (t - a), 0 < r :=
      mem_of_superset (Ioo_mem_nhdsLT (sub_pos.2 ht)) fun r hr => hr.1
    refine ((hback.eventually hw).and hpos).mono fun r hr => ?_
    have hr' : a ≤ r + a := by linarith [hr.2]
    have h1 := hr.1.1
    have h2 := hr.1.2
    rw [hvr _ hr', add_sub_cancel_right] at h1
    rw [hxr _ hr', add_sub_cancel_right, hxr t ht.le] at h2
    refine ⟨h1, h2.trans ?_⟩
    congr 2
    ring
  have hIocl : ∀ t ∈ Ioc 0 (a + b), t ≤ a → t ∈ Ioc 0 a := fun t ht h => ⟨ht.1, h⟩
  have hIocr : ∀ t ∈ Ioc 0 (a + b), a < t → t - a ∈ Ioc 0 b := fun t ht h =>
    ⟨sub_pos.2 h, by linarith [ht.2]⟩
  -- a property at the time of a collision follows from the part that contains it
  have hat : ∀ P : (Fin N → Space3) → (Fin N → Space3) → (Fin N → Space3) → Prop,
      (∀ t ∈ Ioc 0 a, ∀ w, IsIncomingVelocity x₁ v₁ t w → P (x₁ t) (v₁ t) w) →
      (∀ t ∈ Ioc 0 b, ∀ w, IsIncomingVelocity x₂ v₂ t w → P (x₂ t) (v₂ t) w) →
      ∀ t ∈ Ioc 0 (a + b), ∀ w, IsIncomingVelocity x v t w → P (x t) (v t) w := by
    intro P hP₁ hP₂ t ht w hw
    by_cases hta : t ≤ a
    · rw [hxl t hta, hvl t hta]
      exact hP₁ t (hIocl t ht hta) w (hinl t hta w hw)
    · have hta' := not_le.1 hta
      rw [hxr t hta'.le, hvr t hta'.le]
      exact hP₂ _ (hIocr t ht hta') w (hinr t hta' w hw)
  refine ⟨?_, fun t ht i j hij => ?_, fun t ht => ?_, fun t ht => ?_,
    hat (fun y u w => ∀ i, (∀ j, ¬InContact ε y i j) → u i = w i)
      h₁.velocity_of_no_contact h₂.velocity_of_no_contact,
    hat (fun y u w => ∀ i j, IsBinaryContact ε y i j →
        ∃ κ : ℝ, u i - w i = κ • (y i - y j) ∧ u j - w j = -(κ • (y i - y j)))
      h₁.momentum_transfer h₂.momentum_transfer,
    hat (fun y u w => ∀ i j, IsBinaryContact ε y i j →
        radiusSq (u i) + radiusSq (u j) = radiusSq (w i) + radiusSq (w j))
      h₁.pair_energy h₂.pair_energy,
    hat (fun _ u w => ∑ i, u i = ∑ i, w i) h₁.momentum h₂.momentum,
    hat (fun _ u w => ∑ i, radiusSq (u i) = ∑ i, radiusSq (w i)) h₁.energy h₂.energy,
    fun t ht i j hc => ?_⟩
  · have hu : Icc 0 (a + b) = Icc 0 a ∪ Icc a (a + b) :=
      (Icc_union_Icc_eq_Icc ha (le_add_of_nonneg_right hb)).symm
    rw [hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact h₁.continuousOn.congr fun t ht => hxl t ht.2
    · refine (h₂.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => t - a).continuousOn
        fun t ht => ?_).congr fun t ht => hxr t ht.1
      exact ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
  · by_cases hta : t ≤ a
    · rw [hxl t hta]
      exact h₁.outside t ⟨ht.1, hta⟩ i j hij
    · have hta' := (not_le.1 hta).le
      rw [hxr t hta']
      exact h₂.outside _ ⟨sub_nonneg.2 hta', by linarith [ht.2]⟩ i j hij
  · by_cases hta : t < a
    · have h := h₁.free_after t ⟨ht.1, hta⟩
      have hlt : ∀ᶠ r in 𝓝[≥] t, r < a := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hta)
      refine (h.and hlt).mono fun r hr => ?_
      rw [hvl r hr.2.le, hvl t hta.le, hxl r hr.2.le, hxl t hta.le]
      exact hr.1
    · have hta' := not_lt.1 hta
      have h := h₂.free_after (t - a) ⟨sub_nonneg.2 hta', by linarith [ht.2]⟩
      refine (((hge t).eventually h).and eventually_mem_nhdsWithin).mono fun r hr => ?_
      have hr' : a ≤ r := hta'.trans hr.2
      rw [hvr r hr', hvr t hta', hxr r hr', hxr t hta']
      refine ⟨hr.1.1, hr.1.2.trans ?_⟩
      congr 2
      ring
  · by_cases hta : t ≤ a
    · obtain ⟨w, hw⟩ := h₁.free_before t (hIocl t ht hta)
      refine ⟨w, (hw.and eventually_mem_nhdsWithin).mono fun r hr => ?_⟩
      have hr' : r ≤ a := (show r < t from hr.2).le.trans hta
      rw [hvl r hr', hxl r hr', hxl t hta]
      exact hr.1
    · have hta' := not_le.1 hta
      obtain ⟨w, hw⟩ := h₂.free_before _ (hIocr t ht hta')
      have har : ∀ᶠ r in 𝓝[<] t, a < r :=
        mem_of_superset (Ioo_mem_nhdsLT hta') fun r hr => hr.1
      refine ⟨w, (((hsub t hta').eventually hw).and har).mono fun r hr => ?_⟩
      rw [hvr r hr.2.le, hxr r hr.2.le, hxr t hta'.le]
      refine ⟨hr.1.1, hr.1.2.trans ?_⟩
      congr 2
      ring
  · by_cases hta : t ≤ a
    · rw [hxl t hta] at hc ⊢
      rw [hvl t hta]
      exact h₁.leaves t (hIocl t ht hta) i j hc
    · have hta' := not_le.1 hta
      rw [hxr t hta'.le] at hc ⊢
      rw [hvr t hta'.le]
      exact h₂.leaves _ (hIocr t ht hta') i j hc

/-! ## Time reversal -/

open Classical in
/-- The velocities with which the spheres arrive at the time `t > 0`; at `t ≤ 0` the initial
velocities. -/
noncomputable def incomingVelocity (x v : ℝ → Fin N → Space3) (t : ℝ) : Fin N → Space3 :=
  if h : 0 < t ∧ ∃ w, IsIncomingVelocity x v t w then h.2.choose else v 0

theorem incomingVelocity_eq (ht : 0 < t) (hw : IsIncomingVelocity x v t w) :
    incomingVelocity x v t = w := by
  have h : 0 < t ∧ ∃ w, IsIncomingVelocity x v t w := ⟨ht, w, hw⟩
  rw [incomingVelocity, dite_eq_left_of_eq_true (eq_true h)]
  exact h.2.choose_spec.unique hw

theorem incomingVelocity_zero : incomingVelocity x v 0 = v 0 := by
  rw [incomingVelocity, dite_eq_right_of_eq_false (eq_false fun h => lt_irrefl 0 h.1)]

/-- On a piece of free flight just before `t` the arriving velocities are those of that piece. -/
theorem eventually_incomingVelocity_before (ht : 0 < t) (hw : IsIncomingVelocity x v t w) :
    ∀ᶠ s in 𝓝[<] t, incomingVelocity x v s = w := by
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (inter_mem hw (Ioo_mem_nhdsLT ht))
  refine mem_of_superset (Ioo_mem_nhdsLT (show l < t from hl)) fun s hs => ?_
  have hs' := hsub hs
  refine incomingVelocity_eq hs'.2.1 ?_
  refine mem_of_superset (Ioo_mem_nhdsLT hs.1) fun r hr => ?_
  have hr' := hsub ⟨hr.1, hr.2.trans hs.2⟩
  refine ⟨hr'.1.1, ?_⟩
  rw [hr'.1.2, hs'.1.2, add_assoc, ← add_smul]
  congr 2
  ring

/-- On a piece of free flight from the time `t` on, the arriving velocities are those of that
piece. -/
theorem IsHardSphereMotion.eventually_incomingVelocity_after (h : IsHardSphereMotion ε T x v)
    (ht : t ∈ Ico 0 T) : ∀ᶠ r in 𝓝[>] t,
      incomingVelocity x v r = v t ∧ x r = x t + (r - t) • v t := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (h.free_after _ ht)
  refine mem_of_superset (Ioo_mem_nhdsGT (show t < u from hu)) fun r hr => ?_
  have hr' := hsub ⟨hr.1.le, hr.2⟩
  refine ⟨incomingVelocity_eq (ht.1.trans_lt hr.1) ?_, hr'.2⟩
  refine mem_of_superset (Ioo_mem_nhdsLT hr.1) fun q hq => ?_
  have hq' := hsub ⟨hq.1.le, hq.2.trans hr.2⟩
  refine ⟨hq'.1, ?_⟩
  rw [hq'.2, hr'.2, add_assoc, ← add_smul]
  congr 2
  ring

/-- **Reversibility**: a motion run backwards from the time `T`, with the velocities reversed, is
again a motion. It can be run back to the initial time if no spheres touch there. -/
theorem IsHardSphereMotion.reverse (h : IsHardSphereMotion ε T x v) {S : ℝ} (hST : S ≤ T)
    (h0 : S < T ∨ ∀ i j, ¬InContact ε (x 0) i j) :
    IsHardSphereMotion ε S (fun t => x (T - t)) (fun t => -incomingVelocity x v (T - t)) := by
  have hmaps : MapsTo (fun t => T - t) (Icc 0 S) (Icc 0 T) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hflip : ∀ t : ℝ, Tendsto (fun r => T - r) (𝓝[≥] t) (𝓝[≤] (T - t)) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto t).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : t ≤ r) => show T - r ≤ T - t by linarith)
  have hflip' : ∀ t : ℝ, Tendsto (fun r => T - r) (𝓝[<] t) (𝓝[>] (T - t)) := fun t =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto t).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r (hr : r < t) => show T - t < T - r by linarith)
  -- the velocities with which the reversed spheres arrive
  have hin : ∀ t ∈ Ioc 0 S,
      IsIncomingVelocity (fun t => x (T - t)) (fun t => -incomingVelocity x v (T - t)) t
        (-v (T - t)) := by
    intro t ht
    have ht' : T - t ∈ Ico 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ((hflip' t).eventually (h.eventually_incomingVelocity_after ht')).mono
      fun r hr => ⟨congrArg Neg.neg hr.1, hr.2.trans ?_⟩
    rw [smul_neg, ← neg_smul]
    congr 2
    ring
  -- the two velocities of the original motion at the corresponding time
  have horig : ∀ t ∈ Ioc 0 S, 0 < T - t →
      IsIncomingVelocity x v (T - t) (incomingVelocity x v (T - t)) := by
    intro t ht hs
    have hmem : T - t ∈ Ioc 0 T := ⟨hs, by linarith [ht.1]⟩
    obtain ⟨w, hw⟩ := h.free_before _ hmem
    rwa [incomingVelocity_eq hs hw]
  have hcases : ∀ t ∈ Ioc 0 S,
      (T - t = 0 ∧ ∀ i j, ¬InContact ε (x (T - t)) i j) ∨ T - t ∈ Ioc 0 T := by
    intro t ht
    rcases (show 0 ≤ T - t by linarith [ht.2]).eq_or_lt with h | h
    · rcases h0 with h0 | h0
      · exact absurd h (by linarith [ht.2])
      · exact Or.inl ⟨h.symm, h ▸ h0⟩
    · exact Or.inr ⟨h, by linarith [ht.1]⟩
  have hneg : ∀ u : Space3, radiusSq (-u) = radiusSq u := fun u => by
    simp only [radiusSq_eq_dotProduct_self, neg_dotProduct_neg]
  refine ⟨h.continuousOn.comp (by fun_prop) hmaps, fun t ht => h.outside _ (hmaps ht),
    fun t ht => ?_, fun t ht => ⟨_, hin t ht⟩, fun t ht w hw i hfree => ?_,
    fun t ht w hw i j hc => ?_, fun t ht w hw i j hc => ?_, fun t ht w hw => ?_,
    fun t ht w hw => ?_, fun t ht i j hc => ?_⟩
  · have ht' : T - t ∈ Ioc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨w, hw⟩ := h.free_before _ ht'
    have hev : ∀ᶠ r in 𝓝[≤] (T - t),
        incomingVelocity x v r = w ∧ x r = x (T - t) + (r - (T - t)) • w := by
      rw [← insert_Iio, nhdsWithin_insert, eventually_sup]
      refine ⟨?_, (eventually_incomingVelocity_before ht'.1 hw).and (hw.mono fun r hr => hr.2)⟩
      rw [eventually_pure]
      exact ⟨incomingVelocity_eq ht'.1 hw, by simp⟩
    refine ((hflip t).eventually hev).mono fun r hr => ?_
    rw [incomingVelocity_eq ht'.1 hw]
    refine ⟨congrArg Neg.neg hr.1, hr.2.trans ?_⟩
    rw [smul_neg, ← neg_smul]
    congr 2
    ring
  · obtain rfl := hw.unique (hin t ht)
    refine congrArg Neg.neg ?_
    rcases hcases t ht with ⟨hs, -⟩ | hs
    · rw [hs, incomingVelocity_zero]
    · exact (h.velocity_of_no_contact _ hs _ (horig t ht hs.1) i hfree).symm
  · obtain rfl := hw.unique (hin t ht)
    rcases hcases t ht with ⟨-, hn⟩ | hs
    · exact absurd hc.1 (hn i j)
    · obtain ⟨κ, h1, h2⟩ := h.momentum_transfer _ hs _ (horig t ht hs.1) i j hc
      refine ⟨κ, ?_, ?_⟩
      · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
        exact h1
      · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
        exact h2
  · obtain rfl := hw.unique (hin t ht)
    simp only [Pi.neg_apply, hneg]
    rcases hcases t ht with ⟨hs, -⟩ | hs
    · rw [hs, incomingVelocity_zero]
    · exact (h.pair_energy _ hs _ (horig t ht hs.1) i j hc).symm
  · obtain rfl := hw.unique (hin t ht)
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    refine congrArg Neg.neg ?_
    rcases hcases t ht with ⟨hs, -⟩ | hs
    · rw [hs, incomingVelocity_zero]
    · exact (h.momentum _ hs _ (horig t ht hs.1)).symm
  · obtain rfl := hw.unique (hin t ht)
    simp only [Pi.neg_apply, hneg]
    rcases hcases t ht with ⟨hs, -⟩ | hs
    · rw [hs, incomingVelocity_zero]
    · exact (h.energy _ hs _ (horig t ht hs.1)).symm
  · rcases hcases t ht with ⟨-, hn⟩ | hs
    · exact absurd hc (hn i j)
    · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub (incomingVelocity x v (T - t) i),
        dotProduct_neg, neg_nonneg]
      exact h.incoming_nonpos hs (horig t ht hs.1) hc

end PhysicsMath.StatisticalMechanics.HardSpheres
