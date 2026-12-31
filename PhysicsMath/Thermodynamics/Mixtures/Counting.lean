module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp

/-!
# Ideal mixtures from counting

`N₁` molecules of one kind and `N₂` of another on `N₁ + N₂` equivalent places have
`W = C(N₁ + N₂, N₁)` arrangements. One more molecule of the first kind, with its place, raises
`ln W` by exactly `-ln ((N₁ + 1)/(N₁ + N₂ + 1))`, so the chemical potential `-T ∂ ln W/∂N₁` of
mixing tends to `T ln x₁`, with the mole fraction `x₁`. For any number of substances the entropy of
mixing is `-∑ Nᵢ ln xᵢ`.

## Physical assumptions
- The places are equivalent and all arrangements equally likely, the energy does not depend on the
  arrangement, and the molecules of both kinds have the same size: the **ideal mixture**, an input
  that describes a system and an approximation.
- The entropy is `ln W` (units `k_B = 1`), and `mixingEntropy` is taken as the entropy of mixing for
  several substances.

## Main results
- `card_arrangements`, `log_arrangements_succ_sub`, `tendsto_chemicalPotential_mixing`
- `mixingEntropy_nonneg`, `hasDerivAt_mixingEntropy`: `∂S/∂Nᵢ = -ln xᵢ`
- `mixingEntropy_le`, `mixingEntropy_const`: for a given total number it is largest for equal parts

## Not covered
That `ln W` tends to `-∑ Nᵢ ln xᵢ` (Stirling's formula).

## References
- J. H. Hildebrand, *Solubility. XII. Regular Solutions*, J. Am. Chem. Soc. **51**, 66 (1929)
-/

@[expose] public section

open Real Finset Filter
open scoped Topology

namespace PhysicsMath.Thermodynamics.Mixtures

/-- The number `C(N₁ + N₂, N₁)` of arrangements of `N₁` and `N₂` molecules on `N₁ + N₂` places. -/
def arrangements (N₁ N₂ : ℕ) : ℕ := (N₁ + N₂).choose N₁

/-- `arrangements` counts the sets of places that the first kind can occupy. -/
theorem card_arrangements (N₁ N₂ : ℕ) :
    ((univ : Finset (Fin (N₁ + N₂))).powersetCard N₁).card = arrangements N₁ N₂ := by
  simp [arrangements]

theorem arrangements_pos (N₁ N₂ : ℕ) : 0 < arrangements N₁ N₂ :=
  Nat.choose_pos (Nat.le_add_right _ _)

/-- One more molecule of the first kind raises `ln W` by exactly
`-ln ((N₁ + 1)/(N₁ + N₂ + 1))`. -/
theorem log_arrangements_succ_sub (N₁ N₂ : ℕ) :
    log (arrangements (N₁ + 1) N₂) - log (arrangements N₁ N₂)
      = -log ((N₁ + 1) / (N₁ + N₂ + 1)) := by
  have h : (N₁ + N₂ + 1) * arrangements N₁ N₂ = arrangements (N₁ + 1) N₂ * (N₁ + 1) := by
    rw [arrangements, arrangements, Nat.add_right_comm N₁ 1 N₂]
    exact Nat.add_one_mul_choose_eq _ _
  have h' : ((N₁ : ℝ) + N₂ + 1) * arrangements N₁ N₂ = arrangements (N₁ + 1) N₂ * (N₁ + 1) := by
    exact_mod_cast h
  have h1 : (arrangements N₁ N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (arrangements_pos _ _).ne'
  have h2 : (arrangements (N₁ + 1) N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (arrangements_pos _ _).ne'
  have h3 : (N₁ : ℝ) + 1 ≠ 0 := by positivity
  have h4 : (N₁ : ℝ) + N₂ + 1 ≠ 0 := by positivity
  rw [← log_div h2 h1, ← log_inv, inv_div]
  congr 1
  rw [div_eq_div_iff h1 h3, h']

/-- **The chemical potential of mixing tends to `T ln x₁`**: for large systems whose mole fraction
`N₁/(N₁ + N₂)` tends to `x > 0`, `-T (ln W (N₁ + 1) - ln W (N₁))` tends to `T ln x`. -/
theorem tendsto_chemicalPotential_mixing {α : Type*} {l : Filter α} {N₁ N₂ : α → ℕ} {x : ℝ}
    (hx : x ≠ 0) (hN : Tendsto (fun k => (N₁ k : ℝ) + N₂ k) l atTop)
    (hfrac : Tendsto (fun k => (N₁ k : ℝ) / (N₁ k + N₂ k)) l (𝓝 x)) (T : ℝ) :
    Tendsto (fun k => -(T * (log (arrangements (N₁ k + 1) (N₂ k))
      - log (arrangements (N₁ k) (N₂ k))))) l (𝓝 (T * log x)) := by
  have hinv := hN.inv_tendsto_atTop
  have h : Tendsto (fun k => ((N₁ k : ℝ) + 1) / (N₁ k + N₂ k + 1)) l (𝓝 x) := by
    have h1 := (hfrac.add hinv).div (hinv.const_add 1) (by norm_num)
    rw [add_zero, add_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    simp only [Pi.div_apply, Pi.inv_apply]
    have h2 : (N₁ k : ℝ) + N₂ k + 1 ≠ 0 := by positivity
    field_simp
  refine ((h.log hx).const_mul T).congr fun k => ?_
  rw [log_arrangements_succ_sub, mul_neg, neg_neg]

variable {ι : Type*} [Fintype ι] {N : ι → ℝ}

/-- The entropy of mixing `-∑ Nᵢ ln xᵢ`, with the mole fractions `xᵢ = Nᵢ / ∑ Nⱼ`. -/
noncomputable def mixingEntropy (N : ι → ℝ) : ℝ :=
  -∑ i, N i * log (N i / ∑ j, N j)

/-- The entropy of mixing is not negative. -/
theorem mixingEntropy_nonneg (hN : ∀ i, 0 ≤ N i) : 0 ≤ mixingEntropy N := by
  refine neg_nonneg.2 (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hN i) ?_)
  have h : N i ≤ ∑ j, N j := single_le_sum (fun j _ => hN j) (mem_univ i)
  have h0 : 0 ≤ ∑ j, N j := (hN i).trans h
  exact log_nonpos (div_nonneg (hN i) h0) (div_le_one_of_le₀ h h0)

/-- `S = M ln M - ∑ Nᵢ ln Nᵢ` with the total number `M`. -/
theorem mixingEntropy_eq (h : ∑ j, N j ≠ 0) :
    mixingEntropy N = (∑ j, N j) * log (∑ j, N j) - ∑ i, N i * log (N i) := by
  have h1 : ∀ i, N i * log (N i / ∑ j, N j) = N i * log (N i) - N i * log (∑ j, N j) := by
    intro i
    rcases eq_or_ne (N i) 0 with hi | hi
    · simp [hi]
    rw [log_div hi h, mul_sub]
  rw [mixingEntropy, sum_congr rfl fun i _ => h1 i, sum_sub_distrib, ← sum_mul, neg_sub]

/-- **The derivative of the entropy of mixing** with respect to the amount of one substance is
`-ln xᵢ`, so that its chemical potential of mixing `-T ∂S/∂Nᵢ` is `T ln xᵢ`. -/
theorem hasDerivAt_mixingEntropy [DecidableEq ι] (hN : ∀ j, 0 ≤ N j) {i : ι} (hi : 0 < N i) :
    HasDerivAt (fun t => mixingEntropy (Function.update N i t)) (-log (N i / ∑ j, N j))
      (N i) := by
  set R := ∑ j ∈ univ.erase i, N j with hR
  set Q := ∑ j ∈ univ.erase i, N j * log (N j) with hQ
  have hR0 : 0 ≤ R := sum_nonneg fun j _ => hN j
  have hM : ∑ j, N j = N i + R := (add_sum_erase _ _ (mem_univ i)).symm
  have hM0 : 0 < N i + R := add_pos_of_pos_of_nonneg hi hR0
  have hsum : ∀ (f : ℝ → ℝ) (t : ℝ), ∑ j, f (Function.update N i t j)
      = f t + ∑ j ∈ univ.erase i, f (N j) := by
    intro f t
    rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have heq : (fun t => mixingEntropy (Function.update N i t))
      =ᶠ[𝓝 (N i)] fun t => (t + R) * log (t + R) - (t * log t + Q) := by
    filter_upwards [lt_mem_nhds hi] with t ht
    have h1 : ∑ j, Function.update N i t j = t + R := hsum (fun y => y) t
    rw [mixingEntropy_eq (by rw [h1]; exact (add_pos_of_pos_of_nonneg ht hR0).ne'), h1,
      hsum (fun y => y * log y)]
  have h1 : HasDerivAt (fun t => (t + R) * log (t + R)) (log (N i + R) + 1) (N i) :=
    (hasDerivAt_mul_log hM0.ne').comp_add_const (N i) R
  refine ((h1.sub ((hasDerivAt_mul_log hi.ne').add_const Q)).congr_of_eventuallyEq
    heq).congr_deriv ?_
  rw [hM, log_div hi.ne' hM0.ne']
  ring

/-- For a given total number `M` of molecules of `r` substances the entropy of mixing is at most
`M ln r`. -/
theorem mixingEntropy_le (hN : ∀ i, 0 ≤ N i) :
    mixingEntropy N ≤ (∑ j, N j) * log (Fintype.card ι) := by
  set M := ∑ j, N j with hM
  rcases (sum_nonneg fun i _ => hN i : 0 ≤ ∑ j, N j).eq_or_lt with h | h
  · have h0 : ∀ i, N i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg fun j _ => hN j).1 h.symm i (mem_univ i)
    simp [mixingEntropy, hM, h0]
  rw [← hM] at h
  have hne : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    simp [hM] at h
  have hr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ i, -(N i * log (N i / M)) - N i * log (Fintype.card ι)
      ≤ M / Fintype.card ι - N i := by
    intro i
    rcases (hN i).eq_or_lt with hi | hi
    · rw [← hi]
      simpa using (div_pos h hr).le
    have h2 := log_le_sub_one_of_pos (div_pos (div_pos h hr) hi)
    rw [log_div (div_pos h hr).ne' hi.ne', log_div h.ne' hr.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hi.le
    rw [mul_sub_one, mul_div_cancel₀ _ hi.ne'] at h3
    rw [log_div hi.ne' h.ne']
    linarith
  have h2 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
  rw [sum_sub_distrib, sum_sub_distrib, sum_neg_distrib, ← sum_mul, ← hM, sum_const, card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ hr.ne', sub_self] at h2
  exact sub_nonpos.1 h2

/-- Equal parts attain the bound `M ln r`. -/
theorem mixingEntropy_const (n : ℝ) :
    mixingEntropy (fun _ : ι => n) = (∑ _j : ι, n) * log (Fintype.card ι) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mixingEntropy]
  have h : n / (∑ _j : ι, n) = (Fintype.card ι : ℝ)⁻¹ := by
    rw [sum_const, card_univ, nsmul_eq_mul, div_mul_cancel_right₀ hn]
  simp only [mixingEntropy, h, log_inv, mul_neg, sum_neg_distrib, neg_neg, ← sum_mul]

end PhysicsMath.Thermodynamics.Mixtures
