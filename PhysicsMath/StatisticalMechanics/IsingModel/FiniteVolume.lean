module

public import PhysicsMath.StatisticalMechanics.IsingModel.Basic

/-!
# Correlation inequalities in a finite region

Consequences of Griffiths' inequalities (`Mathematics/GriffithsInequalities.lean`) for the Ising
model with nonnegative couplings and nonnegative boundary spin, and the spin flip symmetry.

## Physical assumptions
- Ferromagnetic couplings, `κ b ≥ 0`.

## Main results
- `magnetizationAt_nonneg`, `magnetizationAt_le_one`: `0 ≤ ⟨σ_x⟩ ≤ 1`
- `magnetizationAt_mono_coupling`, `magnetizationAt_mono_boundary`: the magnetization increases
  with every coupling and with the boundary spin
- `magnetizationAt_anti_region`: with plus boundary conditions it decreases when the region grows
- `magnetizationAt_le_remove`: the effect of removing one bond
- `magnetizationAt_neg`: the spin flip symmetry

## References
- S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, chapter 3
-/

@[expose] public section

open Real Finset PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {d : ℕ} {Λ Λ' : Finset (Site d)} {η η' : ℝ} {κ κ' : Bond d → ℝ}

theorem bondFactor_nonneg (hη : 0 ≤ η) (b : Bond d) : 0 ≤ bondFactor Λ η b := by
  unfold bondFactor; split
  exacts [zero_le_one, hη]

private theorem coupling_nonneg (hη : 0 ≤ η) (hκ : ∀ b, 0 ≤ κ b) (b : bonds Λ) :
    0 ≤ κ b.1 * bondFactor Λ η b.1 :=
  mul_nonneg (hκ _) (bondFactor_nonneg hη _)

theorem magnetizationAt_of_mem {x : Site d} (hx : x ∈ Λ) :
    magnetizationAt Λ η κ x = expectation Λ η κ fun σ => signValue (siteChar Λ x σ) :=
  congrArg _ (funext fun σ => spin_of_mem hx σ)

theorem magnetizationAt_of_notMem {x : Site d} (hx : x ∉ Λ) : magnetizationAt Λ η κ x = η := by
  simp [magnetizationAt, expectation, spin_of_notMem hx]

/-- The magnetization is nonnegative. -/
theorem magnetizationAt_nonneg (hη : 0 ≤ η) (hκ : ∀ b, 0 ≤ κ b) (x : Site d) :
    0 ≤ magnetizationAt Λ η κ x := by
  by_cases hx : x ∈ Λ
  · rw [magnetizationAt_of_mem hx]
    exact characterExpect_nonneg (coupling_nonneg hη hκ) _
  · rwa [magnetizationAt_of_notMem hx]

/-- The magnetization is at most one. -/
theorem magnetizationAt_le_one (hη : η ≤ 1) (x : Site d) : magnetizationAt Λ η κ x ≤ 1 := by
  refine (characterExpect_mono_fun (g := fun _ => 1) fun σ => ?_).trans_eq
    (characterExpect_const _)
  unfold spin; split
  · rcases signValue_eq_or (σ ⟨x, ‹_›⟩) with h | h <;> rw [h]; norm_num
  · exact hη

/-- **The magnetization increases with every coupling.** -/
theorem magnetizationAt_mono_coupling (hη : 0 ≤ η) (hκ : ∀ b, 0 ≤ κ b) (h : ∀ b, κ b ≤ κ' b)
    (x : Site d) : magnetizationAt Λ η κ x ≤ magnetizationAt Λ η κ' x := by
  by_cases hx : x ∈ Λ
  · rw [magnetizationAt_of_mem hx, magnetizationAt_of_mem hx]
    exact characterExpect_mono (coupling_nonneg hη hκ)
      (fun b => mul_le_mul_of_nonneg_right (h _) (bondFactor_nonneg hη _)) _
  · rw [magnetizationAt_of_notMem hx, magnetizationAt_of_notMem hx]

/-- The magnetization increases with the boundary spin, that is, with the fields that the fixed
spins exert. -/
theorem magnetizationAt_mono_boundary (hη : 0 ≤ η) (h : η ≤ η') (hκ : ∀ b, 0 ≤ κ b)
    (x : Site d) : magnetizationAt Λ η κ x ≤ magnetizationAt Λ η' κ x := by
  by_cases hx : x ∈ Λ
  · rw [magnetizationAt_of_mem hx, magnetizationAt_of_mem hx]
    refine characterExpect_mono (coupling_nonneg hη hκ) (fun b => ?_) _
    refine mul_le_mul_of_nonneg_left ?_ (hκ _)
    unfold bondFactor; split
    exacts [le_rfl, h]
  · rwa [magnetizationAt_of_notMem hx, magnetizationAt_of_notMem hx]

/-- The configuration of `Λ'` that agrees with `σ` on `Λ` and is plus elsewhere. -/
private def extendPlus (σ : Config Λ) : Config Λ' :=
  fun x => if h : x.1 ∈ Λ then σ ⟨x.1, h⟩ else 1

private theorem spin_extendPlus (hΛ : Λ ⊆ Λ') (σ : Config Λ) (x : Site d) :
    spin Λ' 1 (extendPlus σ) x = spin Λ 1 σ x := by
  by_cases hx : x ∈ Λ
  · simp [spin, extendPlus, hx, hΛ hx]
  · by_cases hx' : x ∈ Λ' <;> simp [spin, extendPlus, hx, hx']

/-- **With plus boundary conditions the magnetization decreases when the region grows.** Fixing the
spins of `Λ' \ Λ` to plus is a positive reweighting, which by the second Griffiths inequality
increases the magnetization. -/
theorem magnetizationAt_anti_region (hΛ : Λ ⊆ Λ') (hκ : ∀ b, 0 ≤ κ b) (x : Site d) :
    magnetizationAt Λ' 1 κ x ≤ magnetizationAt Λ 1 κ x := by
  by_cases hx : x ∈ Λ
  swap
  · rw [magnetizationAt_of_notMem hx]
    exact magnetizationAt_le_one le_rfl x
  -- `F` is a positive multiple of the indicator of "all spins of `Λ' \ Λ` are plus".
  set S : Finset Λ' := univ.filter fun y => y.1 ∉ Λ with hS
  set F : Config Λ' → ℝ := fun σ => ∏ y ∈ S, (1 + 1 * signValue (siteChar Λ' y.1 σ)) with hF
  have hchar : ∀ (σ : Config Λ') (y : Λ'), siteChar Λ' y.1 σ = σ y := fun σ y => by
    simp [siteChar, y.2]
  have hFext : ∀ σ : Config Λ, F (extendPlus σ) = 2 ^ S.card := fun σ => by
    rw [hF, ← prod_const]
    refine prod_congr rfl fun y hy => ?_
    have hy' : y.1 ∉ Λ := (mem_filter.mp hy).2
    simp only [hchar, extendPlus, dite_eq_right hy', signValue_one]
    norm_num
  have hFzero : ∀ σ : Config Λ', σ ∉ Set.range (extendPlus : Config Λ → Config Λ') → F σ = 0 := by
    intro σ hσ
    by_contra h0
    refine hσ ⟨fun y => σ ⟨y.1, hΛ y.2⟩, funext fun y => ?_⟩
    by_cases hy : y.1 ∈ Λ
    · simp [extendPlus, hy]
    have := prod_ne_zero_iff.mp h0 y (mem_filter.mpr ⟨mem_univ _, hy⟩)
    rw [hchar] at this
    rcases Int.units_eq_one_or (σ y) with h | h
    · simp [extendPlus, hy, h]
    · simp [h] at this
  have hinj : Function.Injective (extendPlus : Config Λ → Config Λ') := fun σ τ h => by
    funext y
    simpa [extendPlus, y.2] using congrFun h ⟨y.1, hΛ y.2⟩
  set W := characterWeight (fun b : bonds Λ => κ b.1 * bondFactor Λ 1 b.1)
    (fun b => bondChar Λ b.1) with hW
  set W' := characterWeight (fun b : bonds Λ' => κ b.1 * bondFactor Λ' 1 b.1)
    (fun b => bondChar Λ' b.1) with hW'
  have hweight : ∀ σ : Config Λ, W' (extendPlus σ) = exp (∑ b ∈ bonds Λ' \ bonds Λ, κ b) * W σ := by
    intro σ
    rw [hW', hW, characterWeight_eq_exp, characterWeight_eq_exp, ← exp_add,
      ← sum_sdiff (bonds_mono hΛ)]
    congr 2
    · refine sum_congr rfl fun b hb => ?_
      have hb' := mt mem_bonds.mpr (mem_sdiff.mp hb).2
      rw [not_or] at hb'
      rw [spin_extendPlus hΛ, spin_extendPlus hΛ, spin_of_notMem hb'.1, spin_of_notMem hb'.2]
      ring
    · exact sum_congr rfl fun b _ => by rw [spin_extendPlus hΛ, spin_extendPlus hΛ]
  set C := 2 ^ S.card * exp (∑ b ∈ bonds Λ' \ bonds Λ, κ b) with hC
  have hsum : ∀ g : Config Λ' → ℝ,
      ∑ σ, g σ * F σ * W' σ = C * ∑ σ, g (extendPlus σ) * W σ := by
    intro g
    rw [mul_sum]
    symm
    refine Fintype.sum_of_injective extendPlus hinj _ _ (fun σ hσ => ?_) (fun σ => ?_)
    · rw [hFzero σ hσ, mul_zero, zero_mul]
    · rw [hFext, hweight, hC]; ring
  have hZ : 0 < ∑ σ, W' σ := sum_characterWeight_pos
  have hFsum : ∑ σ, F σ * W' σ = C * ∑ σ, W σ := by simpa using hsum fun _ => 1
  have hCpos : 0 < C := by positivity
  have hpos : 0 < expectation Λ' 1 κ F := by
    refine div_pos ?_ hZ
    rw [← hW', hFsum]
    exact mul_pos hCpos sum_characterWeight_pos
  have h := characterExpect_le_prod (χ := fun b : bonds Λ' => bondChar Λ' b.1)
    (coupling_nonneg zero_le_one hκ) (siteChar Λ' x) S (fun _ => 1) (fun _ => 1)
    (fun y => siteChar Λ' y.1) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (F := F)
    (fun _ => rfl) hpos
  rw [magnetizationAt_of_mem (hΛ hx), magnetizationAt_of_mem hx]
  refine h.trans_eq ?_
  unfold expectation characterExpect
  rw [← hW, ← hW', div_div_div_cancel_right₀ hZ.ne', hsum, hFsum,
    mul_div_mul_left _ _ hCpos.ne']
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  dsimp only
  rw [← spin_of_mem (η := 1) (hΛ hx), ← spin_of_mem (η := 1) hx, spin_extendPlus hΛ]

/-- **Removing one bond** lowers the magnetization at `x` by at most `tanh (κ b)` times a
correlation of the system without the bond. -/
theorem magnetizationAt_le_remove (hη : 0 ≤ η) (hκ : ∀ b, 0 ≤ κ b) {x : Site d} (hx : x ∈ Λ)
    {b : Bond d} (hb : b ∈ bonds Λ) :
    magnetizationAt Λ η κ x
      ≤ magnetizationAt Λ η (Function.update κ b 0) x
        + tanh (κ b * bondFactor Λ η b)
          * expectation Λ η (Function.update κ b 0)
              fun σ => signValue ((siteChar Λ x * bondChar Λ b) σ) := by
  have h := characterExpect_le_remove (χ := fun b : bonds Λ => bondChar Λ b.1)
    (coupling_nonneg hη hκ) (siteChar Λ x) ⟨b, hb⟩
  have hu : Function.update (fun c : bonds Λ => κ c.1 * bondFactor Λ η c.1) ⟨b, hb⟩ 0
      = fun c : bonds Λ => Function.update κ b 0 c.1 * bondFactor Λ η c.1 := by
    funext c
    by_cases hc : c = ⟨b, hb⟩
    · subst hc; simp
    · rw [Function.update_of_ne hc, Function.update_of_ne fun h => hc (Subtype.ext h)]
  rw [hu] at h
  rwa [magnetizationAt_of_mem hx, magnetizationAt_of_mem hx]

/-- **Spin flip symmetry**: reversing the boundary spin reverses the magnetization. -/
theorem magnetizationAt_neg (κ : Bond d → ℝ) (x : Site d) :
    magnetizationAt Λ (-η) κ x = -magnetizationAt Λ η κ x := by
  set e : Config Λ ≃ Config Λ := Equiv.mulLeft fun _ => -1
  have hspin : ∀ (σ : Config Λ) y, spin Λ (-η) (e σ) y = -spin Λ η σ y := fun σ y => by
    simp only [spin, e, Equiv.coe_mulLeft]
    split <;> simp
  have hw : ∀ σ : Config Λ,
      characterWeight (fun b : bonds Λ => κ b.1 * bondFactor Λ (-η) b.1)
          (fun b => bondChar Λ b.1) (e σ)
        = characterWeight (fun b : bonds Λ => κ b.1 * bondFactor Λ η b.1)
          (fun b => bondChar Λ b.1) σ := fun σ => by
    simp only [characterWeight_eq_exp, hspin, neg_mul_neg]
  unfold magnetizationAt expectation characterExpect
  rw [← neg_div, ← sum_neg_distrib]
  congr 1
  · exact (Fintype.sum_equiv e _ _ fun σ => by simp only [hspin, hw, neg_mul]).symm
  · exact (Fintype.sum_equiv e _ _ fun σ => (hw σ).symm).symm

end PhysicsMath.StatisticalMechanics.IsingModel
