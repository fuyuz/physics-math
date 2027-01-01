module

public import PhysicsMath.StatisticalMechanics.IsingModel.PhaseTransition
public import PhysicsMath.StatisticalMechanics.IsingModel.Sharpness.MeanField

/-!
# Sharpness of the phase transition

Let `β̃(d)` be the supremum of the inverse temperatures at which `φ_β(S) < 1` for some finite
`S ∋ 0`. Below `β̃` correlations decay exponentially; above it there is spontaneous magnetization.
Hence `β̃ = β_c`: in every dimension `d ≥ 2`, in particular in three dimensions, the Ising model
has no intermediate phase between exponential decay of correlations and long range order. At `β_c`
itself `φ_β(S) ≥ 1` for every finite `S ∋ 0`, and the susceptibility diverges.

The inverse temperature `β` is measured in units of the coupling: it stands for `β J`.

Not covered: whether the spontaneous magnetization vanishes at `β_c` (known: continuity, by
Aizenman, Duminil-Copin and Sidoravicius for `d = 3`), the critical exponents, the exact value of
`β_c(3)` (at most `½ log (1 + √2)`, see `Onsager/CriticalPoint.lean`), and the uniqueness of Gibbs
measures on the infinite lattice. The lower bound of the magnetization proved here is linear in
`β - β_c`; see `SquareRoot.lean` for the square root.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model; its Gibbs state is the canonical distribution,
  which follows from the principle of maximum entropy.

## Main definitions
- `sharpnessInverseTemperature`: `β̃(d)`

## Main results
- `criticalInverseTemperature_eq_sharpness`: `β_c(d) = β̃(d)`
- `twoPoint_le_exp_of_lt_critical`: exponential decay for every `β < β_c`
- `summable_infiniteTwoPoint_of_lt_critical`: finite susceptibility for every `β < β_c`
- `mean_field_lower_bound`: `m⁺_d(β) ≥ (β² - β_c²) / (β² + β_c²)` for `β ≥ β_c`
- `one_le_phi_criticalInverseTemperature`: `φ_{β_c}(S) ≥ 1`
- `not_summable_infiniteTwoPoint_criticalInverseTemperature`: infinite susceptibility at `β_c`
- `le_criticalInverseTemperature_of_tanh_sq`: `β ≤ β_c(d)` if `2d (2d - 1) tanh² β < 1`
- `criticalInverseTemperature_three_ge`: `0.182 ≤ β_c(3)`

## References
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Commun. Math. Phys. **343**, 725 (2016), arXiv:1502.03050
- M. Aizenman, D. J. Barsky, R. Fernández, *The phase transition in a general class of Ising-type
  models is sharp*, J. Stat. Phys. **47**, 343 (1987)
- M. Aizenman, H. Duminil-Copin, V. Sidoravicius, *Random currents and continuity of Ising model's
  spontaneous magnetization*, Commun. Math. Phys. **334**, 719 (2015)
-/

@[expose] public section

open Real Finset Filter Topology PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {d : ℕ} {β : ℝ}

/-- `β̃(d)`: the supremum of the inverse temperatures at which `φ_β(S) < 1` for some finite set
`S` that contains the origin. It is meaningful for `d ≥ 2`; in one dimension the set is
unbounded. -/
noncomputable def sharpnessInverseTemperature (d : ℕ) : ℝ :=
  sSup {β | 0 ≤ β ∧ ∃ S : Finset (Site d), (0 : Site d) ∈ S ∧ phi β S < 1}

theorem continuous_phi (S : Finset (Site d)) : Continuous fun β => phi β S := by
  have htanh : Continuous tanh := by
    simp only [funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.div continuous_cosh fun x => (cosh_pos x).ne'
  exact continuous_finsetSum _ fun b _ => htanh.mul (continuous_twoPoint S _ _)

private theorem phi_zero_lt_one (S : Finset (Site d)) : phi 0 S < 1 := by
  simp [phi]

private theorem sharpnessSet_nonempty (d : ℕ) :
    {β | 0 ≤ β ∧ ∃ S : Finset (Site d), (0 : Site d) ∈ S ∧ phi β S < 1}.Nonempty :=
  ⟨0, le_rfl, {0}, mem_singleton_self _, phi_zero_lt_one _⟩

private theorem sharpnessSet_bddAbove (hd : 2 ≤ d) :
    BddAbove {β | 0 ≤ β ∧ ∃ S : Finset (Site d), (0 : Site d) ∈ S ∧ phi β S < 1} := by
  refine ⟨log 4, fun β ⟨hβ, S, h0, hφ⟩ => ?_⟩
  by_contra hlt
  have := one_ninth_le_spontaneousMagnetization hd (not_le.mp hlt).le
  rw [spontaneousMagnetization_eq_zero_of_phi_lt_one hβ h0 hφ] at this
  norm_num at this

/-- If `φ_β(S) < 1` then the same holds at some larger inverse temperature. -/
private theorem exists_gt_phi_lt_one {S : Finset (Site d)} (hφ : phi β S < 1) :
    ∃ β' > β, phi β' S < 1 := by
  have h : ∀ᶠ t in 𝓝[>] β, phi t S < 1 :=
    nhdsWithin_le_nhds (((continuous_phi S).tendsto β).eventually (gt_mem_nhds hφ))
  obtain ⟨t, ht, hlt⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨t, hlt, ht⟩

theorem sharpnessInverseTemperature_pos (hd : 2 ≤ d) : 0 < sharpnessInverseTemperature d := by
  obtain ⟨β, hβ, hφ⟩ := exists_gt_phi_lt_one (phi_zero_lt_one ({0} : Finset (Site d)))
  exact hβ.trans_le (le_csSup (sharpnessSet_bddAbove hd) ⟨hβ.le, {0}, mem_singleton_self _, hφ⟩)

/-- Below `β̃` some finite set has `φ_β(S) < 1`. -/
theorem exists_phi_lt_one_of_lt_sharpness (hβ : 0 ≤ β) (h : β < sharpnessInverseTemperature d) :
    ∃ S : Finset (Site d), (0 : Site d) ∈ S ∧ phi β S < 1 := by
  obtain ⟨β', ⟨-, S, h0, hφ⟩, hlt⟩ := exists_lt_of_lt_csSup (sharpnessSet_nonempty d) h
  exact ⟨S, h0, (phi_mono hβ hlt.le S).trans_lt hφ⟩

/-- At and above `β̃` every finite set containing the origin has `φ_β(S) ≥ 1`. -/
theorem one_le_phi_of_sharpness_le (hd : 2 ≤ d) (h : sharpnessInverseTemperature d ≤ β)
    {S : Finset (Site d)} (h0 : (0 : Site d) ∈ S) : 1 ≤ phi β S := by
  have hpos := sharpnessInverseTemperature_pos hd
  refine le_trans ?_ (phi_mono hpos.le h S)
  by_contra hlt
  obtain ⟨β', hβ', hφ⟩ := exists_gt_phi_lt_one (not_le.mp hlt)
  exact hβ'.not_ge (le_csSup (sharpnessSet_bddAbove hd) ⟨hpos.le.trans hβ'.le, S, h0, hφ⟩)

/-- The mean field lower bound above `β̃`. -/
private theorem lower_bound_sharpness (hd : 2 ≤ d) (h : sharpnessInverseTemperature d ≤ β) :
    (β ^ 2 - sharpnessInverseTemperature d ^ 2) / (β ^ 2 + sharpnessInverseTemperature d ^ 2)
      ≤ spontaneousMagnetization d β :=
  le_ciInf fun L => le_magnetization_of_one_le_phi
    (mem_box.mpr fun _ => by simp) (sharpnessInverseTemperature_pos hd) h fun _ h0 =>
      one_le_phi_of_sharpness_le hd le_rfl h0

/-- **Sharpness of the phase transition**: the critical inverse temperature, above which there is
spontaneous magnetization, is the inverse temperature `β̃` below which correlations decay
exponentially. -/
theorem criticalInverseTemperature_eq_sharpness (hd : 2 ≤ d) :
    criticalInverseTemperature d = sharpnessInverseTemperature d := by
  have hpos := sharpnessInverseTemperature_pos hd
  have hcpos := criticalInverseTemperature_pos hd
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
  · obtain ⟨β, h1, h2⟩ := exists_between h
    have hβ : 0 ≤ β := hpos.le.trans h1.le
    have hm := lower_bound_sharpness hd h1.le
    rw [spontaneousMagnetization_eq_zero_of_lt_critical hβ h2] at hm
    refine hm.not_gt (div_pos (sub_pos.mpr (pow_lt_pow_left₀ h1 hpos.le two_ne_zero)) ?_)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hpos 2)
  · obtain ⟨β, h1, h2⟩ := exists_between h
    have hβ : 0 ≤ β := hcpos.le.trans h1.le
    obtain ⟨S, h0, hφ⟩ := exists_phi_lt_one_of_lt_sharpness hβ h2
    exact (spontaneousMagnetization_pos_of_critical_lt hd h1).ne'
      (spontaneousMagnetization_eq_zero_of_phi_lt_one hβ h0 hφ)

/-! ### Below the critical point -/

/-- **Exponential decay of correlations for every `β < β_c`**, uniformly in the volume. -/
theorem twoPoint_le_exp_of_lt_critical (hd : 2 ≤ d) (hβ : 0 ≤ β)
    (h : β < criticalInverseTemperature d) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (Λ : Finset (Site d)) (x y : Site d),
      twoPoint Λ β x y ≤ C * exp (-c * ‖y - x‖) := by
  rw [criticalInverseTemperature_eq_sharpness hd] at h
  obtain ⟨S, h0, hφ⟩ := exists_phi_lt_one_of_lt_sharpness hβ h
  exact twoPoint_le_exp_of_phi_lt_one hβ h0 hφ

/-- **Finite susceptibility for every `β < β_c`.** -/
theorem summable_infiniteTwoPoint_of_lt_critical (hd : 2 ≤ d) (hβ : 0 ≤ β)
    (h : β < criticalInverseTemperature d) : Summable (infiniteTwoPoint (d := d) β) := by
  rw [criticalInverseTemperature_eq_sharpness hd] at h
  obtain ⟨S, h0, hφ⟩ := exists_phi_lt_one_of_lt_sharpness hβ h
  exact summable_infiniteTwoPoint hβ h0 hφ

/-! ### Above and at the critical point -/

/-- **The mean field lower bound**: `m⁺_d(β) ≥ (β² - β_c²) / (β² + β_c²)` for `β ≥ β_c`. -/
theorem mean_field_lower_bound (hd : 2 ≤ d) (h : criticalInverseTemperature d ≤ β) :
    (β ^ 2 - criticalInverseTemperature d ^ 2) / (β ^ 2 + criticalInverseTemperature d ^ 2)
      ≤ spontaneousMagnetization d β := by
  rw [criticalInverseTemperature_eq_sharpness hd] at h ⊢
  exact lower_bound_sharpness hd h

/-- **At the critical point `φ_{β_c}(S) ≥ 1`** for every finite `S ∋ 0`. -/
theorem one_le_phi_criticalInverseTemperature (hd : 2 ≤ d) {S : Finset (Site d)}
    (h0 : (0 : Site d) ∈ S) : 1 ≤ phi (criticalInverseTemperature d) S :=
  one_le_phi_of_sharpness_le hd (criticalInverseTemperature_eq_sharpness hd).ge h0

/-- A boundary bond of a box ends on its outer shell. -/
theorem insideEnd_box_mem {L : ℕ} {b : Bond d}
    (hb : b ∈ boundaryBonds (box d (L + 1))) :
    insideEnd (box d (L + 1)) b ∈ box d (L + 1) \ box d L := by
  refine mem_sdiff.mpr ⟨insideEnd_mem hb, fun h => outsideEnd_notMem hb ?_⟩
  set x := insideEnd (box d (L + 1)) b with hx
  have hstep : ∀ i, |outsideEnd (box d (L + 1)) b i - x i| ≤ 1 := by
    intro i
    have hunit : |unitVec b.2 i| ≤ 1 := by
      rw [unitVec, Pi.single_apply]; split <;> simp
    rw [hx]
    unfold outsideEnd insideEnd
    split
    · simpa [Bond.head] using hunit
    · simpa [Bond.head] using hunit
  refine mem_box.mpr fun i => ?_
  have h1 := mem_box.mp h i
  have h2 := hstep i
  have h3 := abs_sub_abs_le_abs_sub (outsideEnd (box d (L + 1)) b i) (x i)
  push_cast
  lia

/-- The neighbour of the inside end of a boundary bond, as a direction. -/
private def bondDirection (S : Finset (Site d)) (b : Bond d) : Site d × (Fin d ⊕ Fin d) :=
  if b.1 ∈ S then (b.1, .inl b.2) else (b.head, .inr b.2)

private theorem bondDirection_fst (S : Finset (Site d)) (b : Bond d) :
    (bondDirection S b).1 = insideEnd S b := by
  unfold bondDirection insideEnd; split <;> rfl

private theorem bondDirection_injective (S : Finset (Site d)) :
    Set.InjOn (bondDirection S) (boundaryBonds S) := by
  intro a _ b _ h
  unfold bondDirection at h
  split_ifs at h
  · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2
  · simp at h
  · simp at h
  · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [Bond.head, Bond.head, h2] at h1
    exact Prod.ext (add_right_cancel h1) h2

/-- The sum over the boundary bonds of a function of the inside end is at most the number of
directions times the sum of the function. -/
theorem sum_boundaryBonds_le (S : Finset (Site d)) (f : Site d → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ b ∈ boundaryBonds S, f (insideEnd S b) ≤ 2 * d * ∑ x ∈ S, f x := by
  have h : ∑ b ∈ boundaryBonds S, f (insideEnd S b)
      = ∑ p ∈ (boundaryBonds S).image (bondDirection S), f p.1 := by
    rw [sum_image (bondDirection_injective S)]
    exact sum_congr rfl fun b _ => by rw [bondDirection_fst]
  have hsub : (boundaryBonds S).image (bondDirection S) ⊆ S ×ˢ univ := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    refine mem_product.mpr ⟨?_, mem_univ _⟩
    rw [bondDirection_fst]
    exact insideEnd_mem hb
  rw [h, mul_sum]
  refine (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf _).trans_eq ?_
  rw [sum_product]
  refine sum_congr rfl fun x _ => ?_
  change ∑ _k : Fin d ⊕ Fin d, f x = _
  rw [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The susceptibility diverges at the critical point.** -/
theorem not_summable_infiniteTwoPoint_criticalInverseTemperature (hd : 2 ≤ d) :
    ¬Summable (infiniteTwoPoint (d := d) (criticalInverseTemperature d)) := by
  intro hsum
  set β := criticalInverseTemperature d with hβdef
  have hβ : 0 ≤ β := (criticalInverseTemperature_pos hd).le
  set G := infiniteTwoPoint (d := d) β with hG
  -- The sums over the shells tend to zero.
  have hshell : Tendsto (fun L => ∑ x ∈ box d (L + 1) \ box d L, G x) atTop (𝓝 0) := by
    have hbox : Tendsto (fun L => ∑ x ∈ box d L, G x) atTop (𝓝 (∑' x, G x)) :=
      hsum.hasSum.comp (tendsto_atTop_finset_of_monotone (fun _ _ h => box_mono h) fun x => by
        obtain ⟨L, hL⟩ := exists_subset_box {x}
        exact ⟨L, hL (mem_singleton_self _)⟩)
    have h := (hbox.comp (tendsto_add_atTop_nat 1)).sub hbox
    rw [sub_self] at h
    refine h.congr fun L => ?_
    rw [Function.comp_apply, ← sum_sdiff (box_mono (Nat.le_succ L)), add_sub_cancel_right]
  have hlim : Tendsto (fun L => tanh β * (2 * d * ∑ x ∈ box d (L + 1) \ box d L, G x)) atTop
      (𝓝 0) := by
    simpa using (hshell.const_mul (2 * d : ℝ)).const_mul (tanh β)
  obtain ⟨L, hL⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  have h0 : (0 : Site d) ∈ box d (L + 1) := mem_box.mpr fun _ => by
    rw [Pi.zero_apply, abs_zero]; positivity
  refine (one_le_phi_criticalInverseTemperature hd h0).not_gt (lt_of_le_of_lt ?_ hL)
  rw [← hβdef, phi, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (tanh_nonneg_of_nonneg hβ)
  set f : Site d → ℝ := fun x => if x ∈ box d (L + 1) \ box d L then G x else 0 with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    simp only [hf]; split
    exacts [infiniteTwoPoint_nonneg hβ x, le_rfl]
  have h1 : ∑ b ∈ boundaryBonds (box d (L + 1)),
        twoPoint (box d (L + 1)) β 0 (insideEnd (box d (L + 1)) b)
      ≤ ∑ b ∈ boundaryBonds (box d (L + 1)), f (insideEnd (box d (L + 1)) b) :=
    sum_le_sum fun b hb => by
      simp only [hf, ite_eq_left (insideEnd_box_mem hb)]
      exact twoPoint_le_infiniteTwoPoint hβ _ _
  refine h1.trans ((sum_boundaryBonds_le _ f hf0).trans_eq ?_)
  rw [hf, sum_ite_mem, inter_eq_right.mpr sdiff_subset]

/-! ### Lower bounds for the critical inverse temperature -/

/-- The origin and its `2d` neighbours. -/
def star (d : ℕ) : Finset (Site d) :=
  insert 0 (univ.image (fun i => unitVec i) ∪ univ.image fun i => -unitVec i)

/-- The step in the direction `k`. -/
private def step (k : Fin d ⊕ Fin d) : Site d := Sum.elim unitVec (fun i => -unitVec i) k

private theorem mem_star {x : Site d} : x ∈ star d ↔ x = 0 ∨ ∃ k, x = step k := by
  simp only [star, mem_insert, mem_union, mem_image, mem_univ, true_and, step, Sum.exists,
    Sum.elim_inl, Sum.elim_inr, eq_comm]

private theorem sum_step (k : Fin d ⊕ Fin d) : ∑ i, step k i = 1 ∨ ∑ i, step k i = -1 := by
  cases k with
  | inl j => left; simp [step, unitVec]
  | inr j => right; simp [step, unitVec]

/-- In the star a leaf is correlated with the origin by at most `tanh β`. -/
private theorem twoPoint_star_le (hβ : 0 ≤ β) (j : Fin d ⊕ Fin d) :
    twoPoint (star d) β 0 (step j) ≤ tanh β := by
  set x : Site d := step j with hx
  have hxsum := sum_step j
  rw [← hx] at hxsum
  have hx0 : x ≠ 0 := fun h => by
    rw [h] at hxsum
    simp at hxsum
  have hxS : x ∈ star d := mem_star.mpr (.inr ⟨j, rfl⟩)
  have h0S : (0 : Site d) ∈ star d := mem_star.mpr (.inl rfl)
  set S := (star d).erase x with hS
  have h0 : (0 : Site d) ∈ S := mem_erase.mpr ⟨hx0.symm, h0S⟩
  refine (simon_lieb_twoPoint (Λ := star d) (erase_subset _ _) hβ h0
    (notMem_erase x (star d))).trans ?_
  -- Only the bond from the origin to `x` contributes.
  have hcontr : ∀ b ∈ boundaryBonds S, outsideEnd S b ∈ star d →
      outsideEnd S b = x ∧ insideEnd S b = 0 := by
    intro b hb hout
    have hox : outsideEnd S b = x := by
      by_contra h
      exact outsideEnd_notMem hb (mem_erase.mpr ⟨h, hout⟩)
    refine ⟨hox, ?_⟩
    have hin := mem_erase.mp (insideEnd_mem hb)
    rcases mem_star.mp hin.2 with h | ⟨k, hk⟩
    · exact h
    -- Two leaves are never neighbours.
    have hdiff : ∑ i, outsideEnd S b i - ∑ i, insideEnd S b i = 1
        ∨ ∑ i, outsideEnd S b i - ∑ i, insideEnd S b i = -1 := by
      have hunit : ∑ i, unitVec b.2 i = (1 : ℤ) := by simp [unitVec]
      unfold outsideEnd insideEnd
      split
      · left; simp [Bond.head, sum_add_distrib, hunit]
      · right; simp [Bond.head, sum_add_distrib, hunit]
    rw [hox, hk] at hdiff
    rcases hxsum with h1 | h1 <;> rcases sum_step k with h2 | h2 <;> rw [h1, h2] at hdiff <;>
      norm_num at hdiff
  have hzero : ∀ b ∈ boundaryBonds S, outsideEnd S b ∉ star d →
      tanh β * twoPoint S β 0 (insideEnd S b) * twoPoint (star d) β (outsideEnd S b) x = 0 :=
    fun b _ h => by rw [twoPoint_of_notMem_left h, mul_zero]
  have hcard : ((boundaryBonds S).filter fun b => outsideEnd S b ∈ star d).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    have key : ∀ c ∈ boundaryBonds S, outsideEnd S c ∈ star d →
        c.1 = 0 ∧ unitVec c.2 = x ∨ c.1 = x ∧ x + unitVec c.2 = 0 := by
      intro c hc hout
      obtain ⟨h1, h2⟩ := hcontr c hc hout
      unfold outsideEnd at h1
      unfold insideEnd at h2
      by_cases h : c.1 ∈ S
      · rw [ite_eq_left h] at h1 h2
        rw [Bond.head, h2, zero_add] at h1
        exact .inl ⟨h2, h1⟩
      · rw [ite_eq_right h] at h1 h2
        rw [Bond.head, h1] at h2
        exact .inr ⟨h1, h2⟩
    have hunit : ∀ i k : Fin d, unitVec i = unitVec k → i = k := fun i k h => by
      by_contra hne
      have := congrFun h i
      simp [unitVec, hne] at this
    have hpos : ∀ i k : Fin d, unitVec i = x → x + unitVec k = 0 → False := fun i k h1 h2 => by
      have := congrArg (fun u : Site d => ∑ l, u l) (h1 ▸ h2)
      simp [unitVec, sum_add_distrib] at this
    rcases key a ha.1 ha.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases key b hb.1 hb.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Prod.ext (a1.trans b1.symm) (hunit _ _ (a2.trans b2.symm))
    · exact (hpos _ _ a2 b2).elim
    · exact (hpos _ _ b2 a2).elim
    · exact Prod.ext (a1.trans b1.symm) (hunit _ _ (add_left_cancel (a2.trans b2.symm)))
  have ht : 0 ≤ tanh β := tanh_nonneg_of_nonneg hβ
  rw [← sum_filter_add_sum_filter_not (boundaryBonds S) (fun b => outsideEnd S b ∈ star d),
    sum_eq_zero (s := (boundaryBonds S).filter fun b => outsideEnd S b ∉ star d) fun b hb =>
      hzero b (mem_filter.mp hb).1 (mem_filter.mp hb).2, add_zero]
  refine (sum_le_card_nsmul _ _ (tanh β) fun b hb => ?_).trans ?_
  · rw [mem_filter] at hb
    obtain ⟨h1, h2⟩ := hcontr b hb.1 hb.2
    rw [h1, h2, twoPoint_self h0, twoPoint_self hxS, mul_one, mul_one]
  · rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left ht (by exact_mod_cast hcard)

/-- `φ_β` of the star is at most `2d (2d - 1) tanh² β`. -/
theorem phi_star_le (hβ : 0 ≤ β) : phi β (star d) ≤ 2 * d * (2 * d - 1) * tanh β ^ 2 := by
  have ht : 0 ≤ tanh β := tanh_nonneg_of_nonneg hβ
  set S := star d with hS
  set f : Site d × (Fin d ⊕ Fin d) → ℝ := fun p => tanh β * twoPoint S β 0 p.1 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => mul_nonneg ht (twoPoint_nonneg hβ _ _ _)
  -- The pairs of a leaf and a direction that does not lead back to the origin.
  set T : Finset (Site d × (Fin d ⊕ Fin d)) :=
    (univ.image step ×ˢ univ).filter fun p => p.1 + step p.2 ≠ 0 with hT
  have himage : (boundaryBonds S).image (bondDirection S) ⊆ T := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    have hin := insideEnd_mem hb
    have hout := outsideEnd_notMem hb
    have hnbr : (bondDirection S b).1 + step (bondDirection S b).2 = outsideEnd S b := by
      unfold bondDirection outsideEnd
      split
      · rfl
      · simp only [step, Sum.elim_inr, Bond.head, add_neg_cancel_right]
    have hne0 : insideEnd S b ≠ 0 := by
      intro h
      rw [← bondDirection_fst] at h
      refine hout (hnbr ▸ mem_star.mpr (.inr ⟨(bondDirection S b).2, ?_⟩))
      rw [h, zero_add]
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image.mpr ?_, mem_univ _⟩, fun h => ?_⟩
    · rcases mem_star.mp hin with h | ⟨k, hk⟩
      · exact absurd h hne0
      · exact ⟨k, mem_univ _, by rw [bondDirection_fst, hk]⟩
    · exact hout (hnbr ▸ h ▸ mem_star.mpr (.inl rfl))
  have h1 : phi β S = ∑ p ∈ (boundaryBonds S).image (bondDirection S), f p := by
    rw [sum_image (bondDirection_injective S), phi]
    exact sum_congr rfl fun b _ => by rw [hf]; dsimp only; rw [bondDirection_fst]
  have hcard : T.card ≤ 2 * d * (2 * d - 1) := by
    have hfib : ∀ x ∈ univ.image (step (d := d)),
        (univ.filter fun k => x + step k ≠ 0).card ≤ 2 * d - 1 := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := mem_image.mp hx
      obtain ⟨k, hk⟩ : ∃ k : Fin d ⊕ Fin d, step j + step k = 0 := by
        cases j with
        | inl i => exact ⟨.inr i, add_neg_cancel _⟩
        | inr i => exact ⟨.inl i, neg_add_cancel _⟩
      refine (card_le_card (t := univ.erase k) fun l hl => ?_).trans_eq ?_
      · exact mem_erase.mpr ⟨fun h => (mem_filter.mp hl).2 (h ▸ hk), mem_univ _⟩
      · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_sum, Fintype.card_fin]
        lia
    have h : T.card = ∑ x ∈ univ.image (step (d := d)),
        (univ.filter fun k => x + step k ≠ 0).card := by
      rw [hT, card_filter, sum_product]
      exact sum_congr rfl fun x _ => (card_filter _ _).symm
    rw [h]
    refine (sum_le_card_nsmul _ _ _ hfib).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ (card_image_le.trans ?_)
    rw [card_univ, Fintype.card_sum, Fintype.card_fin]
    lia
  have hle : ∀ p ∈ T, f p ≤ tanh β ^ 2 := fun p hp => by
    obtain ⟨j, -, hj⟩ := mem_image.mp (mem_product.mp (mem_filter.mp hp).1).1
    rw [hf, sq]
    dsimp only
    rw [← hj]
    exact mul_le_mul_of_nonneg_left (twoPoint_star_le hβ j) ht
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg himage fun p _ _ => hf0 p).trans
    ((sum_le_card_nsmul _ _ _ hle).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using hcard
  have h : (T.card : ℝ) ≤ (2 * d * (2 * d - 1) : ℕ) := by exact_mod_cast hcard
  rw [Nat.cast_mul, Nat.cast_sub (by lia), Nat.cast_mul] at h
  simpa using h

/-- **A lower bound for the critical inverse temperature**: `β ≤ β_c(d)` if
`2d (2d - 1) tanh² β < 1`. -/
theorem le_criticalInverseTemperature_of_tanh_sq (hd : 2 ≤ d) (hβ : 0 ≤ β)
    (h : 2 * d * (2 * d - 1) * tanh β ^ 2 < 1) : β ≤ criticalInverseTemperature d := by
  rw [criticalInverseTemperature_eq_sharpness hd]
  exact le_csSup (sharpnessSet_bddAbove hd)
    ⟨hβ, star d, mem_star.mpr (.inl rfl), (phi_star_le hβ).trans_lt h⟩

/-- **In three dimensions `β_c ≥ 0.182`**, to be compared with `1/6` from `S = {0}` and the
numerical value `0.2217`. -/
theorem criticalInverseTemperature_three_ge : 0.182 ≤ criticalInverseTemperature 3 := by
  refine le_criticalInverseTemperature_of_tanh_sq (by norm_num) (by norm_num) ?_
  have h1 := tanh_le_self (x := 0.182) (by norm_num)
  have h2 := tanh_nonneg_of_nonneg (β := 0.182) (by norm_num)
  have h3 := pow_le_pow_left₀ h2 h1 2
  norm_num at h3 ⊢
  linarith

end PhysicsMath.StatisticalMechanics.IsingModel
