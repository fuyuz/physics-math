module

public import PhysicsMath.CondensedMatter.WeylSemimetals.TwoNodeModel

/-!
# The anomalous Hall effect of a Weyl semimetal

A sample of `N` layers with periodic boundary conditions in the third direction has the momenta
`k₂ = 2πl/N`. Each momentum is a two-dimensional system, a Chern insulator between the two nodes
and a trivial one outside (`TwoNodeModel.lean`), so the Hall conductance is the sum of the
conductances of the slices. Per layer it tends to `-(e²/2πħ) κ/π` (Burkov and Balents): it is
given by the distance `2κ` between the nodes and is not quantized. A slice with `|k₂| = κ` has no
gap; there are at most two of them, and whatever finite value is given to them does not
contribute in the limit.

## Physical assumptions
Non-interacting electrons at zero temperature, at half filling (Fermi energy at the nodes), in the
two-orbital model of `TwoNodeModel.lean`. The Hall conductance of a gapped slice is given by the
Kubo formula `hallConductivity`, with the sign convention `σ = σ_yx` explained in
`ChernInsulators/HallConductance.lean`.

## Main definitions
- `TwoNodes.sliceConductance`

## Main results
- `TwoNodes.sliceConductance_eq`
- `TwoNodes.tendsto_hallConductance_per_layer`: **`σ_N / N → -(e²/2πħ) κ/π`**

## Not covered
Doping away from the nodes, disorder, the surface states' contribution to the current density.

## References
- A. A. Burkov, L. Balents, *Weyl Semimetal in a Topological Insulator Multilayer*, Phys. Rev.
  Lett. **107**, 127205 (2011)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals.TwoNodes

open Matrix Complex Filter
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open scoped Real Topology

/-- The Hall conductance, given by the Kubo formula, of the slice `k₂ = z` if it has a gap; `0`
otherwise. -/
noncomputable def sliceConductance (e ħ κ z : ℝ) (h0 : 0 < κ) (hπ : κ < π) : ℂ :=
  if hz : Real.cos z ≠ Real.cos κ then
    let hH := (isGappedTwoBand_slice h0 hπ hz).isGappedHamiltonian
    hallConductivity e ħ (twoBandHamiltonian (QiWuZhang.d (mass κ z))) hH.eigenvectors
      hH.energies hH.filled
  else 0

/-- The conductance of a gapped slice is `-(e²/2πħ)` between the nodes and `0` outside. -/
theorem sliceConductance_eq (e ħ : ℝ) {κ z : ℝ} (h0 : 0 < κ) (hπ : κ < π)
    (hz : Real.cos z ≠ Real.cos κ) :
    sliceConductance e ħ κ z h0 hπ
      = -(e ^ 2 / (2 * π * ħ) : ℝ) * if Real.cos κ < Real.cos z then 1 else 0 := by
  have hg := isGappedTwoBand_slice h0 hπ hz
  rw [sliceConductance, dite_eq_left hz]
  rw [hg.isGappedHamiltonian.hallConductivity_eq, hg.filledBand_eq_lowerBand]
  split_ifs with h
  · rw [chernNumber_slice_of_cos_lt h0 hπ h]
  · rw [chernNumber_slice_of_lt_cos (lt_of_le_of_ne (not_lt.1 h) hz)]

/-- The number of momenta `2πl/N` between the nodes is `2⌈Nκ/2π⌉ - 1`. -/
private theorem card_between {κ : ℝ} (h0 : 0 < κ) (hπ : κ < π) {N : ℕ} (hN : 0 < N) :
    (((Finset.range N).filter fun l : ℕ => Real.cos κ < Real.cos (2 * π * l / N)).card : ℝ)
      = 2 * ⌈κ / (2 * π) * N⌉₊ - 1 := by
  set a : ℝ := κ / (2 * π) * N with ha
  have h2π : 0 < 2 * π := Real.two_pi_pos
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have ha0 : 0 < a := mul_pos (div_pos h0 h2π) hN'
  have haN : 2 * a < N := by
    have h : κ / (2 * π) < 1 / 2 := by
      rw [div_lt_iff₀ h2π]
      linear_combination hπ
    have := mul_lt_mul_of_pos_right h hN'
    linear_combination 2 * this
  have hc1 : 1 ≤ ⌈a⌉₊ := Nat.one_le_ceil_iff.2 ha0
  have hcN : ⌈a⌉₊ ≤ N := Nat.ceil_le.2 (by linarith)
  -- the momenta below `κ` and above `2π - κ`
  have hiff : ∀ l ∈ Finset.range N,
      (Real.cos κ < Real.cos (2 * π * l / N) ↔ l < ⌈a⌉₊ ∨ N - l < ⌈a⌉₊) := by
    intro l hl
    rw [Finset.mem_range] at hl
    set z : ℝ := 2 * π * l / N with hz
    have hz0 : 0 ≤ z := by positivity
    have hz2 : z < 2 * π := by
      rw [hz, div_lt_iff₀ hN']
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.2 hl) h2π
    have e1 : (l < ⌈a⌉₊) ↔ z < κ := by
      rw [Nat.lt_ceil, ha, hz, div_lt_iff₀ hN', div_mul_eq_mul_div, lt_div_iff₀ h2π,
        mul_comm (l : ℝ)]
    have e2 : (N - l < ⌈a⌉₊) ↔ 2 * π - z < κ := by
      have e : 2 * π - z = 2 * π * ((N - l : ℕ) : ℝ) / N := by
        rw [hz, Nat.cast_sub hl.le]
        field_simp
      rw [Nat.lt_ceil, ha, e, div_lt_iff₀ hN', div_mul_eq_mul_div, lt_div_iff₀ h2π,
        mul_comm ((N - l : ℕ) : ℝ)]
    have hmono : ∀ w, 0 ≤ w → w ≤ π → (Real.cos κ < Real.cos w ↔ w < κ) := fun w hw hwπ =>
      (Real.strictAntiOn_cos.lt_iff_gt ⟨h0.le, hπ.le⟩ ⟨hw, hwπ⟩)
    rw [e1, e2]
    rcases le_total z π with h | h
    · rw [hmono z hz0 h]
      exact ⟨Or.inl, fun h' => h'.elim id fun h'' => by linarith⟩
    · rw [← Real.cos_two_pi_sub z, hmono _ (by linarith) (by linarith)]
      exact ⟨Or.inr, fun h' => h'.elim (fun h'' => by linarith) id⟩
  rw [Finset.filter_congr hiff, Finset.filter_or, Finset.card_union_of_disjoint]
  swap
  · rw [Finset.disjoint_filter]
    intro l hl h1 h2
    rw [Finset.mem_range] at hl
    have h1' := Nat.lt_ceil.1 h1
    have h2' := Nat.lt_ceil.1 h2
    rw [Nat.cast_sub hl.le] at h2'
    linarith
  have hA : (Finset.range N).filter (fun l => l < ⌈a⌉₊) = Finset.range ⌈a⌉₊ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hB : (Finset.range N).filter (fun l => N - l < ⌈a⌉₊)
      = Finset.Ico (N - ⌈a⌉₊ + 1) N := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hA, hB, Finset.card_range, Nat.card_Ico]
  have e : N - (N - ⌈a⌉₊ + 1) = ⌈a⌉₊ - 1 := by omega
  rw [e, Nat.cast_add, Nat.cast_sub hc1, Nat.cast_one]
  ring

/-- At most two momenta `2πl/N` lie on the nodes `k = κ` and `k = 2π - κ`. -/
private theorem card_gapless_le_two {κ : ℝ} (h0 : 0 < κ) (hπ : κ < π) (N : ℕ) :
    ((Finset.range N).filter fun l : ℕ => Real.cos (2 * π * l / N) = Real.cos κ).card ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [hN]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set S := (Finset.range N).filter fun l : ℕ => Real.cos (2 * π * l / N) = Real.cos κ with hS
  have hsub : S.image (fun l : ℕ => 2 * π * l / N) ⊆ {κ, 2 * π - κ} := by
    intro z hz
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hl, hcos⟩ := Finset.mem_filter.1 hl
    rw [Finset.mem_range] at hl
    have hz2 : 2 * π * l / N < 2 * π := by
      rw [div_lt_iff₀ hN']
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.2 hl) Real.two_pi_pos
    have hz0 : 0 ≤ 2 * π * l / N := by positivity
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases le_total (2 * π * l / N) π with h | h
    · exact Or.inl (Real.injOn_cos ⟨hz0, h⟩ ⟨h0.le, hπ.le⟩ hcos)
    · have := Real.injOn_cos (x₁ := 2 * π - 2 * π * l / N) (x₂ := κ)
        ⟨by linarith, by linarith⟩ ⟨h0.le, hπ.le⟩ (by rwa [Real.cos_two_pi_sub])
      exact Or.inr (by linear_combination -this)
  have hinj : Set.InjOn (fun l : ℕ => 2 * π * l / N) S := fun a _ b _ h => by
    have h' := (div_left_inj₀ hN'.ne').1 h
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h'
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- **The anomalous Hall effect**: the Hall conductance of `N` layers, divided by `N`, tends to
`-(e²/2πħ) κ/π`. The values `σ N l` are the conductances of the gapped slices; those of the
gapless ones only have to be bounded. -/
theorem tendsto_hallConductance_per_layer (e ħ : ℝ) {κ : ℝ} (h0 : 0 < κ) (hπ : κ < π)
    (σ : ℕ → ℕ → ℂ) {M : ℝ}
    (hσ : ∀ N l : ℕ, l < N → Real.cos (2 * π * l / N) ≠ Real.cos κ →
      σ N l = sliceConductance e ħ κ (2 * π * l / N) h0 hπ)
    (hM : ∀ N l : ℕ, l < N → Real.cos (2 * π * l / N) = Real.cos κ → ‖σ N l‖ ≤ M) :
    Tendsto (fun N : ℕ => (∑ l ∈ Finset.range N, σ N l) / N) atTop
      (𝓝 (-(e ^ 2 / (2 * π * ħ) : ℝ) * (κ / π : ℝ))) := by
  set c : ℂ := -(e ^ 2 / (2 * π * ħ) : ℝ) with hc
  set χ : ℕ → ℕ → ℂ := fun N l => if Real.cos κ < Real.cos (2 * π * l / N) then 1 else 0 with hχ
  -- the gapped part
  have hmain : Tendsto (fun N : ℕ => c * ((∑ l ∈ Finset.range N, χ N l) / N)) atTop
      (𝓝 (c * (κ / π : ℝ))) := by
    refine Tendsto.const_mul c ?_
    have h1 : Tendsto (fun N : ℕ => (⌈κ / (2 * π) * N⌉₊ : ℝ) / N) atTop (𝓝 (κ / (2 * π))) :=
      (tendsto_nat_ceil_mul_div_atTop (div_nonneg h0.le Real.two_pi_pos.le)).comp
        tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => 2 * ((⌈κ / (2 * π) * N⌉₊ : ℝ) / N) - 1 / N) atTop
        (𝓝 (κ / π)) := by
      have h := (h1.const_mul 2).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have e : 2 * (κ / (2 * π)) - 0 = κ / π := by
        rw [sub_zero]
        field_simp
      rwa [e] at h
    refine ((continuous_ofReal.tendsto _).comp h2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h := card_between h0 hπ hN
    simp only [hχ, Finset.sum_boole, Function.comp_apply]
    rw [← ofReal_natCast (Finset.card _), h]
    push_cast
    ring
  -- the gapless slices
  have hrest : Tendsto (fun N : ℕ => (∑ l ∈ Finset.range N, (σ N l - c * χ N l)) / N) atTop
      (𝓝 0) := by
    have hbound : ∀ N : ℕ, ‖∑ l ∈ Finset.range N, (σ N l - c * χ N l)‖ ≤ 2 * |M| := by
      intro N
      set S := (Finset.range N).filter fun l : ℕ => Real.cos (2 * π * l / N) = Real.cos κ with hS
      have hzero : ∑ l ∈ Finset.range N, (σ N l - c * χ N l)
          = ∑ l ∈ S, (σ N l - c * χ N l) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun l hl hlS => ?_).symm
        have hne : Real.cos (2 * π * l / N) ≠ Real.cos κ := fun h =>
          hlS (Finset.mem_filter.2 ⟨hl, h⟩)
        rw [hσ N l (Finset.mem_range.1 hl) hne, sliceConductance_eq e ħ h0 hπ hne, ← hc,
          sub_self]
      have hcard : S.card ≤ 2 := card_gapless_le_two h0 hπ N
      rw [hzero]
      refine (norm_sum_le_of_le S (n := fun _ => |M|) fun l hl => ?_).trans ?_
      · obtain ⟨hl, hcos⟩ := Finset.mem_filter.1 hl
        have h1 : χ N l = 0 := by
          rw [hχ]
          exact ite_eq_right (by rw [hcos]; exact lt_irrefl _)
        rw [h1, mul_zero, sub_zero]
        exact (hM N l (Finset.mem_range.1 hl) hcos).trans (le_abs_self M)
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (abs_nonneg M)
    refine squeeze_zero_norm (fun N : ℕ => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (2 * |M|))
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hbound N) (Nat.cast_nonneg N)
  have h := hmain.add hrest
  rw [add_zero] at h
  refine h.congr fun N => ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end PhysicsMath.CondensedMatter.WeylSemimetals.TwoNodes
