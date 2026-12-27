module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Coset.Card
public import PhysicsMath.StatisticalMechanics.IsingModel.InfiniteVolume

/-!
# The magnetization increases with the dimension

The hyperplane `x_d = 0` of `ℤ^(d+1)` is a copy of `ℤ^d`. Setting all couplings outside this
layer to zero leaves the model in `d` dimensions, together with spins that are free. By Griffiths'
inequalities removing couplings lowers the magnetization, so `m⁺_d(β) ≤ m⁺_(d+1)(β)`.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model with plus boundary conditions.

## Main results
- `magnetization_box_le_succ`: the inequality in a box
- `spontaneousMagnetization_le_succ`: `m⁺_d(β) ≤ m⁺_(d+1)(β)`
-/

@[expose] public section

open Real Finset PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {d L : ℕ} {β : ℝ}

/-- The site of the layer `x_d = 0` of `ℤ^(d+1)` above `x`. -/
def layerSite (x : Site d) : Site (d + 1) := Fin.snoc x 0

/-- The bond of the layer above the bond `b`. -/
def layerBond (b : Bond d) : Bond (d + 1) := (layerSite b.1, b.2.castSucc)

theorem layerSite_mem_box {x : Site d} : layerSite x ∈ box (d + 1) L ↔ x ∈ box d L := by
  simp [mem_box, layerSite, Fin.forall_fin_succ']

theorem layerSite_head (b : Bond d) : (layerBond b).head = layerSite b.head := by
  funext i
  simp only [layerBond, Bond.head, layerSite, unitVec, Pi.add_apply]
  induction i using Fin.lastCases with
  | last => simp [(Fin.castSucc_lt_last b.2).ne']
  | cast j => simp [Pi.single_apply]

theorem layerSite_injective : Function.Injective (layerSite (d := d)) := fun x y h => by
  funext i
  simpa [layerSite] using congrFun h i.castSucc

/-- **The magnetization in the box `[-L, L]^d` is at most that in `[-L, L]^(d+1)`.** -/
theorem magnetization_box_le_succ (hβ : 0 ≤ β) :
    magnetization (box d L) 1 β ≤ magnetization (box (d + 1) L) 1 β := by
  classical
  set Λ := box d L with hΛ
  set Λ' := box (d + 1) L with hΛ'
  -- Keep only the couplings of the layer.
  set κ : Bond (d + 1) → ℝ := fun b => if b ∈ Set.range (layerBond (d := d)) then β else 0 with hκ
  have hκ0 : ∀ b, 0 ≤ κ b := fun b => by rw [hκ]; dsimp only; split; exacts [hβ, le_rfl]
  have hκβ : ∀ b, κ b ≤ β := fun b => by rw [hκ]; dsimp only; split; exacts [le_rfl, hβ]
  have hle : magnetizationAt Λ' 1 κ 0 ≤ magnetization Λ' 1 β :=
    magnetizationAt_mono_coupling zero_le_one hκ0 hκβ 0
  refine le_trans (le_of_eq ?_) hle
  -- The spins of the layer.
  have hmem : ∀ x : Λ, layerSite x.1 ∈ Λ' := fun x => layerSite_mem_box.mpr x.2
  set res : Config Λ' →* Config Λ :=
    MonoidHom.mk' (fun σ x => σ ⟨layerSite x.1, hmem x⟩) fun _ _ => rfl with hres
  have hressurj : Function.Surjective res := fun τ => by
    refine ⟨fun y => if h : ∃ x : Λ, layerSite x.1 = y.1 then τ h.choose else 1, funext fun x => ?_⟩
    have h : ∃ x' : Λ, layerSite x'.1 = layerSite x.1 := ⟨x, rfl⟩
    change (if h : ∃ x' : Λ, layerSite x'.1 = layerSite x.1 then τ h.choose else 1) = τ x
    rw [dite_eq_left h]
    exact congrArg τ (Subtype.ext (layerSite_injective h.choose_spec))
  have hspin : ∀ (σ : Config Λ') (x : Site d),
      spin Λ' 1 σ (layerSite x) = spin Λ 1 (res σ) x := fun σ x => by
    unfold spin
    by_cases hx : x ∈ Λ
    · rw [dite_eq_left hx, dite_eq_left (layerSite_mem_box.mpr hx)]
      rfl
    · rw [dite_eq_right hx, dite_eq_right (mt layerSite_mem_box.mp hx)]
  -- The weight depends only on the layer.
  have hweight : ∀ σ : Config Λ',
      characterWeight (fun b : bonds Λ' => κ b.1 * bondFactor Λ' 1 b.1)
          (fun b => bondChar Λ' b.1) σ
        = characterWeight (fun b : bonds Λ => β * bondFactor Λ 1 b.1)
          (fun b => bondChar Λ b.1) (res σ) := fun σ => by
    rw [characterWeight_eq_exp κ, characterWeight_eq_exp fun _ => β]
    refine congrArg _ (sum_of_injOn layerBond ?_ ?_ ?_ ?_).symm
    · intro a _ b _ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      exact Prod.ext (layerSite_injective h1) (Fin.castSucc_injective _ h2)
    · intro b hb
      rw [mem_coe, mem_bonds] at hb ⊢
      rw [layerSite_head]
      exact hb.imp layerSite_mem_box.mpr layerSite_mem_box.mpr
    · intro b hb hbim
      have : b ∉ Set.range (layerBond (d := d)) := by
        rintro ⟨a, rfl⟩
        refine hbim ⟨a, ?_, rfl⟩
        rw [mem_coe, mem_bonds]
        rw [mem_bonds, layerSite_head] at hb
        exact hb.imp layerSite_mem_box.mp layerSite_mem_box.mp
      rw [hκ]
      dsimp only
      rw [ite_eq_right this, zero_mul]
    · intro b _
      have : layerBond b ∈ Set.range (layerBond (d := d)) := ⟨b, rfl⟩
      rw [hκ]
      dsimp only
      rw [ite_eq_left this, layerSite_head, ← hspin, ← hspin]
      rfl
  -- Summing over the other spins multiplies numerator and denominator by the same number.
  set c := (univ.filter fun σ => res σ = 1).card with hc
  have hsum : ∀ F : Config Λ → ℝ, ∑ σ, F (res σ) = c * ∑ τ, F τ := fun F => by
    rw [← sum_fiberwise univ res, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [sum_congr rfl (g := fun _ => F τ) fun σ hσ => by rw [(mem_filter.mp hσ).2], sum_const,
      nsmul_eq_mul, hc, MonoidHom.card_fiber_eq_of_mem_range res (hressurj τ) ⟨1, map_one res⟩]
  have hc0 : (c : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, hc]
    have h1 : (1 : Config Λ') ∈ univ.filter (fun σ => res σ = 1) :=
      mem_filter.mpr ⟨mem_univ _, map_one res⟩
    exact (card_pos.mpr ⟨1, h1⟩).ne'
  have h0 : (0 : Site (d + 1)) = layerSite 0 := by
    funext i
    induction i using Fin.lastCases <;> simp [layerSite]
  unfold magnetization magnetizationAt expectation characterExpect
  simp only [hweight]
  rw [h0]
  simp only [hspin]
  rw [hsum fun τ => spin Λ 1 τ 0 * characterWeight (fun b : bonds Λ => β * bondFactor Λ 1 b.1)
      (fun b => bondChar Λ b.1) τ,
    hsum fun τ => characterWeight (fun b : bonds Λ => β * bondFactor Λ 1 b.1)
      (fun b => bondChar Λ b.1) τ, mul_div_mul_left _ _ hc0]

/-- **The spontaneous magnetization increases with the dimension.** -/
theorem spontaneousMagnetization_le_succ (hβ : 0 ≤ β) :
    spontaneousMagnetization d β ≤ spontaneousMagnetization (d + 1) β :=
  le_ciInf fun _ => (spontaneousMagnetization_le hβ _).trans (magnetization_box_le_succ hβ)

/-- `m⁺_d(β) ≤ m⁺_d'(β)` for `d ≤ d'`. -/
theorem spontaneousMagnetization_mono_dim {d d' : ℕ} (h : d ≤ d') (hβ : 0 ≤ β) :
    spontaneousMagnetization d β ≤ spontaneousMagnetization d' β := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (spontaneousMagnetization_le_succ hβ)

end PhysicsMath.StatisticalMechanics.IsingModel
