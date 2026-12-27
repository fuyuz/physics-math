module

public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.StatisticalMechanics.IsingModel.InfiniteVolume

/-!
# High temperature: no spontaneous magnetization

Removing the bonds at a site `x` one by one (`magnetizationAt_le_remove`) and using Griffiths'
inequalities gives `⟨σ_x⟩⁺ ≤ tanh β ∑_y ⟨σ_y⟩⁺`, the sum running over the `2d` neighbours of
`x`. Iterating this shows that for `2d tanh β < 1` the magnetization decays exponentially with the
distance to the boundary.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model with plus boundary conditions.

## Main results
- `magnetizationAt_le_sum_neighbors`: the inequality for one site
- `magnetizationAt_box_le`: `⟨σ_x⟩⁺ ≤ (2d tanh β)ⁿ` at distance `n` from the outside
- `spontaneousMagnetization_eq_zero_of_tanh`: `m⁺_d(β) = 0` if `2d tanh β < 1`

## References
- M. E. Fisher, *Critical temperatures of anisotropic Ising lattices*, Phys. Rev. **162**, 480
  (1967)
-/

@[expose] public section

open Real Finset Filter Topology PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {d : ℕ} {Λ : Finset (Site d)} {κ : Bond d → ℝ} {β : ℝ}

/-- If no bond at `x` has a coupling, the mean spin at `x` is zero. -/
theorem magnetizationAt_eq_zero_of_isolated {x : Site d} (hx : x ∈ Λ)
    (h : ∀ b : Bond d, b.1 = x ∨ b.head = x → κ b = 0) : magnetizationAt Λ 1 κ x = 0 := by
  -- Flipping the spin at `x` keeps the weight and reverses the spin.
  set e : Config Λ ≃ Config Λ := Equiv.mulLeft (Pi.mulSingle ⟨x, hx⟩ (-1))
  have hne : ∀ (σ : Config Λ) (y : Site d), y ≠ x → spin Λ 1 (e σ) y = spin Λ 1 σ y := by
    intro σ y hy
    unfold spin
    split
    · rw [show e σ = Pi.mulSingle ⟨x, hx⟩ (-1) * σ from rfl, Pi.mul_apply,
        Pi.mulSingle_eq_of_ne (fun h => hy (congrArg Subtype.val h)), one_mul]
    · rfl
  have hself : ∀ σ : Config Λ, spin Λ 1 (e σ) x = -spin Λ 1 σ x := fun σ => by
    simp [spin, hx, e]
  have hw : ∀ σ : Config Λ,
      characterWeight (fun b : bonds Λ => κ b.1 * bondFactor Λ 1 b.1)
          (fun b => bondChar Λ b.1) (e σ)
        = characterWeight (fun b : bonds Λ => κ b.1 * bondFactor Λ 1 b.1)
          (fun b => bondChar Λ b.1) σ := fun σ => by
    simp only [characterWeight_eq_exp]
    refine congrArg _ (sum_congr rfl fun b _ => ?_)
    by_cases hb : b.1 = x ∨ b.head = x
    · rw [h b hb, zero_mul, zero_mul]
    · rw [not_or] at hb
      rw [hne σ _ hb.1, hne σ _ hb.2]
  have hsum : ∑ σ, spin Λ 1 σ x * characterWeight (fun b : bonds Λ => κ b.1 * bondFactor Λ 1 b.1)
        (fun b => bondChar Λ b.1) σ
      = -∑ σ, spin Λ 1 σ x * characterWeight (fun b : bonds Λ => κ b.1 * bondFactor Λ 1 b.1)
        (fun b => bondChar Λ b.1) σ := by
    rw [← sum_neg_distrib]
    conv_lhs => rw [← Equiv.sum_comp e]
    exact sum_congr rfl fun σ _ => by rw [hself, hw, neg_mul]
  unfold magnetizationAt expectation characterExpect
  rw [self_eq_neg.mp hsum, zero_div]

/-- **One bond** from `x` to `y`: `⟨σ_x⟩ ≤ ⟨σ_x⟩' + tanh (κ b) ⟨σ_y⟩'`, where `'` is the state
without this bond. -/
theorem magnetizationAt_le_bond (hκ : ∀ b, 0 ≤ κ b) {x y : Site d} (hx : x ∈ Λ) {b : Bond d}
    (hb : b.1 = x ∧ b.head = y ∨ b.1 = y ∧ b.head = x) :
    magnetizationAt Λ 1 κ x
      ≤ magnetizationAt Λ 1 (Function.update κ b 0) x
        + tanh (κ b) * magnetizationAt Λ 1 (Function.update κ b 0) y := by
  have hmem : b ∈ bonds Λ := mem_bonds.mpr <| by
    rcases hb with ⟨h, -⟩ | ⟨-, h⟩
    exacts [.inl (h ▸ hx), .inr (h ▸ hx)]
  have hfac : bondFactor Λ 1 b = 1 := by simp [bondFactor]
  have h := magnetizationAt_le_remove zero_le_one hκ hx hmem
  rw [hfac, mul_one] at h
  have hchar : siteChar Λ x * bondChar Λ b = siteChar Λ y := by
    have : bondChar Λ b = siteChar Λ x * siteChar Λ y := by
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [bondChar, h1, h2]
      · rw [bondChar, h1, h2, mul_comm]
    refine MonoidHom.ext fun σ => ?_
    simp [this, ← mul_assoc, Int.units_mul_self]
  rw [hchar] at h
  suffices expectation Λ 1 (Function.update κ b 0) (fun σ => signValue (siteChar Λ y σ))
      = magnetizationAt Λ 1 (Function.update κ b 0) y by rwa [this] at h
  by_cases hy : y ∈ Λ
  · rw [magnetizationAt_of_mem hy]
  · rw [magnetizationAt_of_notMem hy]
    simp [expectation, siteChar, hy]

/-- The bonds at the site `x`. -/
private def siteBonds (x : Site d) : Finset (Bond d) :=
  univ.image (fun i => (x, i)) ∪ univ.image fun i => (x - unitVec i, i)

/-- The other end of a bond at `x`. -/
private def otherEnd (x : Site d) (b : Bond d) : Site d := if b.1 = x then b.head else b.1

private theorem unitVec_ne_zero (i : Fin d) : unitVec i ≠ 0 := fun h => by
  simpa [unitVec] using congrFun h i

private theorem mem_siteBonds {x : Site d} {b : Bond d} :
    b ∈ siteBonds x ↔ b.1 = x ∨ b.head = x := by
  obtain ⟨a, i⟩ := b
  simp only [siteBonds, mem_union, mem_image, mem_univ, true_and, Prod.mk.injEq, Bond.head]
  constructor
  · rintro (⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
    · exact .inl rfl
    · exact .inr (sub_add_cancel _ _)
  · rintro (rfl | rfl)
    · exact .inl ⟨i, rfl, rfl⟩
    · exact .inr ⟨i, add_sub_cancel_right _ _, rfl⟩

private theorem magnetizationAt_le_remove_set {x : Site d} (hx : x ∈ Λ) (s : Finset (Bond d))
    (hs : s ⊆ siteBonds x) (κ : Bond d → ℝ) (hκ : ∀ b, 0 ≤ κ b) :
    magnetizationAt Λ 1 κ x
      ≤ magnetizationAt Λ 1 (fun b => if b ∈ s then 0 else κ b) x
        + ∑ b ∈ s, tanh (κ b) * magnetizationAt Λ 1 κ (otherEnd x b) := by
  induction s using Finset.induction_on generalizing κ with
  | empty => simp
  | insert b s hbs ih =>
    have htanh : ∀ c, 0 ≤ tanh (κ c) := fun c => tanh_nonneg_of_nonneg (hκ c)
    set κ' := Function.update κ b 0 with hκ'
    have hκ'nn : ∀ c, 0 ≤ κ' c := fun c => by
      rw [hκ', Function.update_apply]; split
      exacts [le_rfl, hκ c]
    have hκ'le : ∀ c, κ' c ≤ κ c := fun c => by
      rw [hκ', Function.update_apply]; split
      exacts [hκ _, le_rfl]
    have hmono : ∀ y, magnetizationAt Λ 1 κ' y ≤ magnetizationAt Λ 1 κ y := fun y =>
      magnetizationAt_mono_coupling zero_le_one hκ'nn hκ'le y
    have hb : b.1 = x ∧ b.head = otherEnd x b ∨ b.1 = otherEnd x b ∧ b.head = x := by
      unfold otherEnd
      split_ifs with h
      · exact .inl ⟨h, rfl⟩
      · exact .inr ⟨rfl, (mem_siteBonds.mp (hs (mem_insert_self _ _))).resolve_left h⟩
    have h1 := magnetizationAt_le_bond hκ hx hb
    have h2 := ih ((subset_insert _ _).trans hs) κ' hκ'nn
    have h3 : (fun c => if c ∈ s then 0 else κ' c)
        = fun c => if c ∈ insert b s then 0 else κ c := by
      funext c
      by_cases hc : c = b
      · simp [hc, hκ']
      · simp [hc, hκ']
    have h4 : ∑ c ∈ s, tanh (κ' c) * magnetizationAt Λ 1 κ' (otherEnd x c)
        ≤ ∑ c ∈ s, tanh (κ c) * magnetizationAt Λ 1 κ (otherEnd x c) := by
      refine sum_le_sum fun c hc => ?_
      have : κ' c = κ c := Function.update_of_ne (fun h : c = b => hbs (h ▸ hc)) _ _
      rw [this]
      exact mul_le_mul_of_nonneg_left (hmono _) (htanh c)
    have h5 := mul_le_mul_of_nonneg_left (hmono (otherEnd x b)) (htanh b)
    rw [h3] at h2
    rw [sum_insert hbs]
    linarith

/-- **The magnetization at a site is bounded by that of its neighbours**:
`⟨σ_x⟩⁺ ≤ tanh β ∑_y ⟨σ_y⟩⁺`. -/
theorem magnetizationAt_le_sum_neighbors (hβ : 0 ≤ β) {x : Site d} (hx : x ∈ Λ) :
    magnetizationAt Λ 1 (fun _ => β) x
      ≤ tanh β * ∑ i, (magnetizationAt Λ 1 (fun _ => β) (x + unitVec i)
          + magnetizationAt Λ 1 (fun _ => β) (x - unitVec i)) := by
  have h := magnetizationAt_le_remove_set hx (siteBonds x) subset_rfl (fun _ => β) fun _ => hβ
  rw [magnetizationAt_eq_zero_of_isolated hx fun b hb => ite_eq_left (mem_siteBonds.mpr hb),
    zero_add] at h
  refine h.trans_eq ?_
  have hdisj : Disjoint (univ.image fun i : Fin d => ((x, i) : Bond d))
      (univ.image fun i => (x - unitVec i, i)) := by
    simp only [disjoint_left, mem_image, mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact unitVec_ne_zero j (sub_eq_self.mp (Prod.ext_iff.mp hj).1)
  rw [siteBonds, sum_union hdisj, sum_image fun i _ j _ h => (Prod.ext_iff.mp h).2,
    sum_image fun i _ j _ h => (Prod.ext_iff.mp h).2, ← mul_sum,
    ← mul_sum, sum_add_distrib, mul_add]
  refine congrArg₂ _ (congrArg _ (sum_congr rfl fun i _ => ?_))
    (congrArg _ (sum_congr rfl fun i _ => ?_))
  · rw [otherEnd, ite_eq_left rfl, Bond.head]
  · rw [otherEnd, ite_eq_right fun h => unitVec_ne_zero i (sub_eq_self.mp h)]

/-- **Exponential decay**: if all sites within distance `n - 1` of `x` belong to the box, then
`⟨σ_x⟩⁺ ≤ (2d tanh β)ⁿ`. -/
theorem magnetizationAt_box_le (hβ : 0 ≤ β) (L n : ℕ) (x : Site d)
    (hx : ∀ i, |x i| + n ≤ L + 1) :
    magnetizationAt (box d L) 1 (fun _ => β) x ≤ (2 * d * tanh β) ^ n := by
  have ht : 0 ≤ tanh β := tanh_nonneg_of_nonneg hβ
  induction n generalizing x with
  | zero => simpa using magnetizationAt_le_one le_rfl x
  | succ n ih =>
    have hmem : x ∈ box d L := mem_box.mpr fun i => by have := hx i; push_cast at this; lia
    have hstep : ∀ y : Site d, (∀ i, |y i| ≤ |x i| + 1) →
        magnetizationAt (box d L) 1 (fun _ => β) y ≤ (2 * d * tanh β) ^ n := fun y hy =>
      ih y fun i => by have := hx i; have := hy i; push_cast at *; lia
    have hunit : ∀ i j : Fin d, |unitVec i j| ≤ 1 := fun i j => by
      rw [unitVec, Pi.single_apply]; split <;> simp
    have hsum : ∑ i, (magnetizationAt (box d L) 1 (fun _ => β) (x + unitVec i)
          + magnetizationAt (box d L) 1 (fun _ => β) (x - unitVec i))
        ≤ ∑ _i : Fin d, 2 * (2 * d * tanh β) ^ n := by
      refine sum_le_sum fun i _ => ?_
      rw [two_mul]
      refine add_le_add (hstep _ fun j => ?_) (hstep _ fun j => ?_)
      · exact (abs_add_le _ _).trans (add_le_add_right (hunit i j) _)
      · exact (abs_sub _ _).trans (add_le_add_right (hunit i j) _)
    refine (magnetizationAt_le_sum_neighbors hβ hmem).trans
      ((mul_le_mul_of_nonneg_left hsum ht).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
    ring

/-- `⟨σ_0⟩⁺` in the box of size `L` is at most `(2d tanh β)^(L+1)`. -/
theorem magnetization_box_le (hβ : 0 ≤ β) (L : ℕ) :
    magnetization (box d L) 1 β ≤ (2 * d * tanh β) ^ (L + 1) :=
  magnetizationAt_box_le hβ L (L + 1) 0 fun _ => by simp

/-- **No spontaneous magnetization at high temperature**: `m⁺_d(β) = 0` if `2d tanh β < 1`. -/
theorem spontaneousMagnetization_eq_zero_of_tanh (hβ : 0 ≤ β) (h : 2 * d * tanh β < 1) :
    spontaneousMagnetization d β = 0 := by
  have ht : 0 ≤ tanh β := tanh_nonneg_of_nonneg hβ
  have hlim : Tendsto (fun L => (2 * d * tanh β) ^ (L + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (by positivity) ht) h).comp
      (tendsto_add_atTop_nat 1)
  refine le_antisymm (ge_of_tendsto' hlim fun L => ?_) (spontaneousMagnetization_nonneg hβ)
  exact (spontaneousMagnetization_le hβ _).trans (magnetization_box_le hβ L)

end PhysicsMath.StatisticalMechanics.IsingModel
