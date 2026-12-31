module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Mathematics.PiecewiseAffinePath
public import PhysicsMath.StatisticalMechanics.HardSpheres.Postulates
public import PhysicsMath.StatisticalMechanics.KineticTheory.Collision

/-!
# The collision law and the conservation laws of hard spheres

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `HasBinaryContacts`: every sphere touches at most one other sphere

## Main results
- `IsHardSphereMotion.continuousOn`: the spheres do not jump
- `IsHardSphereMotion.collision`: **the law of the collision** `(v_i', v_j') = collide n v_i v_j`
  with `n = (x_i - x_j)/ε`
- `IsHardSphereMotion.sum_velocity`, `IsHardSphereMotion.sum_radiusSq_velocity`: conservation of
  momentum and energy
- `IsHardSphereMotion.angularMomentum`: conservation of angular momentum, for motions in which all
  contacts are between two spheres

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

/-- **Two spheres in contact do not approach each other afterwards**: they move on for a while
without overlapping. -/
theorem IsHardSphereMotion.leaves (h : IsHardSphereMotion ε T x v) :
    ∀ t ∈ Ioc 0 T, ∀ i j, InContact ε (x t) i j → 0 ≤ (x t i - x t j) ⬝ᵥ (v t i - v t j) := by
  intro t ht i j hc
  rcases ht.2.eq_or_lt with rfl | htT
  · exact h.leaves_end ht.1 i j hc
  refine dotProduct_nonneg_of_eventually_radiusSq_le ?_
  have h1 : ∀ᶠ s in 𝓝[>] t, x s = x t + (s - t) • v t :=
    ((h.free_after t ⟨ht.1.le, htT⟩).filter_mono (nhdsWithin_mono t Ioi_subset_Ici_self)).mono
      fun s hs => hs.2
  have h2 : ∀ᶠ s in 𝓝[>] t, s ∈ Icc 0 T :=
    mem_of_superset (Ioo_mem_nhdsGT htT) fun s hs => ⟨(ht.1.trans hs.1).le, hs.2.le⟩
  have hshift : Tendsto (fun τ : ℝ => t + τ) (𝓝[>] 0) (𝓝[>] t) := by
    simp [Tendsto, map_add_left_nhdsGT]
  filter_upwards [hshift.eventually (h1.and h2)] with τ hτ
  have h3 := h.outside _ hτ.2 i j hc.1
  rw [hτ.1, add_sub_cancel_left, ← hc.2] at h3
  refine h3.trans_eq (congrArg radiusSq ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_sub]
  abel

/-- **The spheres do not jump**: they move on straight lines before and after every time. -/
theorem IsHardSphereMotion.continuousOn (h : IsHardSphereMotion ε T x v) :
    ContinuousOn x (Icc 0 T) :=
  continuousOn_of_affine_sides
    (fun t ht => ⟨v t, (h.free_after t ht).mono fun _ hs => hs.2⟩) fun t ht =>
      (h.free_before t ht).imp fun _ hw => hw.mono fun _ hs => hs.2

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

end PhysicsMath.StatisticalMechanics.HardSpheres
