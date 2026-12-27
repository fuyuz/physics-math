module

public import PhysicsMath.StatisticalMechanics.IsingModel.HighTemperature

/-!
# The one-dimensional chain has no spontaneous magnetization

In one dimension the magnetization at the centre of `[-L, L]` with plus boundary conditions is at
most `2 (tanh β)^(L+1)`, so `m⁺_1(β) = 0` at every temperature.

## Main results
- `spontaneousMagnetization_one`: `m⁺_1(β) = 0` for all `β ≥ 0`

## References
- E. Ising, *Beitrag zur Theorie des Ferromagnetismus*, Z. Phys. **31**, 253 (1925)
-/

@[expose] public section

open Real Finset Filter Topology

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {β : ℝ}

/-- The magnetization of the chain cut on one side of `x`: if the bond on the side `-s` of `x` is
missing, only the path to the boundary on the side `s = ±1` remains. -/
private theorem chain_cut_le (hβ : 0 ≤ β) (L : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) (n : ℕ)
    (x : ℤ) (hx : s * x + n = L + 1) (hx0 : 0 ≤ s * x) (κ : Bond 1 → ℝ) (hκ : ∀ b, 0 ≤ κ b)
    (hκβ : ∀ b, κ b ≤ β)
    (hcut : ∀ b : Bond 1, b.1 0 = x ∧ s = -1 ∨ b.1 0 = x - 1 ∧ s = 1 → κ b = 0) :
    magnetizationAt (box 1 L) 1 κ (fun _ => x) ≤ tanh β ^ n := by
  induction n generalizing x κ with
  | zero => simpa using magnetizationAt_le_one le_rfl _
  | succ n ih =>
    have hmem : (fun _ => x : Site 1) ∈ box 1 L := mem_box.mpr fun _ => by
      rw [abs_le]; rcases hs with rfl | rfl <;> omega
    -- The remaining bond at `x`.
    set b : Bond 1 := (fun _ => if s = 1 then x else x - 1, 0) with hb
    have hbx : b.1 = (fun _ => x) ∧ b.head = (fun _ => x + s)
        ∨ b.1 = (fun _ => x + s) ∧ b.head = fun _ => x := by
      rcases hs with rfl | rfl
      · left
        refine ⟨by simp [hb], funext fun i => ?_⟩
        fin_cases i; simp [hb, Bond.head, unitVec]
      · right
        refine ⟨by simp [hb, sub_eq_add_neg], funext fun i => ?_⟩
        fin_cases i; simp [hb, Bond.head, unitVec]
    set κ' := Function.update κ b 0 with hκ'
    have hκ'nn : ∀ c, 0 ≤ κ' c := fun c => by
      rw [hκ', Function.update_apply]; split
      exacts [le_rfl, hκ c]
    have hκ'β : ∀ c, κ' c ≤ β := fun c => by
      rw [hκ', Function.update_apply]; split
      exacts [hβ, hκβ c]
    have h0 : magnetizationAt (box 1 L) 1 κ' (fun _ => x) = 0 := by
      refine magnetizationAt_eq_zero_of_isolated hmem fun c hc => ?_
      rw [hκ', Function.update_apply]
      split_ifs with hcb
      · rfl
      refine hcut c ?_
      obtain ⟨a, i⟩ := c
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have ha : a 0 = x ∨ a 0 = x - 1 := by
        rcases hc with h | h
        · exact .inl (congrFun h 0)
        · have := congrFun h 0
          simp [Bond.head, unitVec] at this
          exact .inr (by omega)
      have hne : a 0 ≠ if s = 1 then x else x - 1 := fun h => hcb <| by
        rw [hb]
        refine Prod.ext (funext fun j => ?_) rfl
        rw [Subsingleton.elim j 0]; exact h
      rcases hs with rfl | rfl <;> simp_all
    have h1 := magnetizationAt_le_bond hκ hmem hbx
    rw [← hκ', h0, zero_add] at h1
    have h2 : magnetizationAt (box 1 L) 1 κ' (fun _ => x + s) ≤ tanh β ^ n := by
      refine ih (x + s) ?_ ?_ κ' hκ'nn hκ'β fun c hc => ?_
      · push_cast at hx; rcases hs with rfl | rfl <;> omega
      · rcases hs with rfl | rfl <;> omega
      have : c = b := by
        obtain ⟨a, i⟩ := c
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [hb]
        refine Prod.ext (funext fun j => ?_) rfl
        rw [Subsingleton.elim j 0]
        rcases hs with rfl | rfl
        · simpa using hc
        · simp at hc ⊢; omega
      rw [this, hκ', Function.update_self]
    have htanh : tanh (κ b) ≤ tanh β := by
      rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
      have h : 0 ≤ sinh (β - κ b) := sinh_nonneg_iff.mpr (sub_nonneg.mpr (hκβ b))
      rw [sinh_sub] at h
      linarith
    have htanh0 : 0 ≤ tanh β := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_nonneg (sinh_nonneg_iff.mpr hβ) (cosh_pos _).le
    rw [pow_succ']
    exact h1.trans (mul_le_mul htanh h2 (magnetizationAt_nonneg zero_le_one hκ'nn _) htanh0)

/-- In one dimension `⟨σ_0⟩⁺ ≤ 2 (tanh β)^(L+1)` on `[-L, L]`. -/
theorem magnetization_chain_le (hβ : 0 ≤ β) (L : ℕ) :
    magnetization (box 1 L) 1 β ≤ 2 * tanh β ^ (L + 1) := by
  set b : Bond 1 := (0, 0) with hb
  have hmem : (0 : Site 1) ∈ box 1 L := mem_box.mpr fun _ => by simp
  have hbx : b.1 = 0 ∧ b.head = (fun _ => 1) ∨ b.1 = (fun _ => 1) ∧ b.head = 0 := by
    left
    refine ⟨rfl, funext fun i => ?_⟩
    fin_cases i; simp [hb, Bond.head, unitVec]
  set κ := Function.update (fun _ : Bond 1 => β) b 0 with hκ
  have hκnn : ∀ c, 0 ≤ κ c := fun c => by
    rw [hκ, Function.update_apply]; split
    exacts [le_rfl, hβ]
  have hκβ : ∀ c, κ c ≤ β := fun c => by
    rw [hκ, Function.update_apply]; split
    exacts [hβ, le_rfl]
  have hcut : ∀ c : Bond 1, c.1 0 = 0 → κ c = 0 := fun c hc => by
    have : c = b := by
      obtain ⟨a, i⟩ := c
      obtain rfl : i = 0 := Subsingleton.elim _ _
      refine Prod.ext (funext fun j => ?_) rfl
      rw [Subsingleton.elim j 0]; exact hc
    rw [this, hκ, Function.update_self]
  have hleft : magnetizationAt (box 1 L) 1 κ (fun _ => 0) ≤ tanh β ^ (L + 1) :=
    chain_cut_le hβ L (-1) (.inr rfl) (L + 1) 0 (by simp) (by simp) κ hκnn hκβ fun c hc =>
      hcut c (by simpa using hc)
  have hright : magnetizationAt (box 1 L) 1 κ (fun _ => 1) ≤ tanh β ^ L :=
    chain_cut_le hβ L 1 (.inl rfl) L 1 (by omega) (by omega) κ hκnn hκβ fun c hc =>
      hcut c (by simpa using hc)
  have h := magnetizationAt_le_bond (κ := fun _ => β) (fun _ => hβ) hmem hbx
  have htanh0 : 0 ≤ tanh β := tanh_nonneg_of_nonneg hβ
  rw [← hκ] at h
  have h' := mul_le_mul_of_nonneg_left hright htanh0
  rw [← pow_succ'] at h'
  rw [two_mul]
  exact h.trans (add_le_add hleft h')

/-- **No phase transition in one dimension**: `m⁺_1(β) = 0` at every inverse temperature. -/
theorem spontaneousMagnetization_one (hβ : 0 ≤ β) : spontaneousMagnetization 1 β = 0 := by
  have ht : 0 ≤ tanh β := tanh_nonneg_of_nonneg hβ
  have hlim : Tendsto (fun L => 2 * tanh β ^ (L + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ht (tanh_lt_one β)).comp
      (tendsto_add_atTop_nat 1)).const_mul 2
  refine le_antisymm (ge_of_tendsto' hlim fun L => ?_) (spontaneousMagnetization_nonneg hβ)
  exact (spontaneousMagnetization_le hβ _).trans (magnetization_chain_le hβ L)

end PhysicsMath.StatisticalMechanics.IsingModel
