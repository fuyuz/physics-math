module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.CooperativeSystem
public import PhysicsMath.Mathematics.LinearODE

/-!
# Scalar linear inequalities and the Riccati equation `y' = w (q - y²)` on a half line

A function with `f' ≥ -k f` that starts nonnegative stays nonnegative. The Riccati equation
`y' = w (q - y²)` with continuous `w, q ≥ 0` and `y(t₀) ≥ 0` has a nonnegative solution for all
`t ≥ t₀`: it is `y = v/u` for the linear system `u' = w v`, `v' = w q u`. Pure analysis; no
physical assumption is used.

## Main results
- `nonneg_of_neg_mul_le_deriv`
- `exists_hasDerivAt_riccati`
-/

@[expose] public section

open Real Set intervalIntegral

namespace PhysicsMath.Mathematics

/-- A function with `f' ≥ -k f` on `[t₀, ∞)` and `f t₀ ≥ 0` is nonnegative there. -/
theorem nonneg_of_neg_mul_le_deriv {f f' k : ℝ → ℝ} {t₀ : ℝ} (hk : ContinuousOn k (Ici t₀))
    (hf : ∀ t ∈ Ici t₀, HasDerivAt f (f' t) t) (hle : ∀ t ∈ Ici t₀, -k t * f t ≤ f' t)
    (h0 : 0 ≤ f t₀) {t : ℝ} (ht : t₀ ≤ t) : 0 ≤ f t := by
  have hk' : Continuous fun s => k (max s t₀) :=
    hk.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s t₀
  set K : ℝ → ℝ := fun s => ∫ r in t₀..s, k (max r t₀) with hK
  have hd : ∀ s, HasDerivAt K (k (max s t₀)) s := fun s =>
    (hk'.integral_hasStrictDerivAt t₀ s).hasDerivAt
  have hg : ∀ s ∈ Ici t₀, HasDerivAt (fun s => f s * exp (K s))
      (exp (K s) * (f' s + k s * f s)) s := fun s hs => by
    refine ((hf s hs).fun_mul (hd s).exp).congr_deriv ?_
    rw [max_eq_left (show t₀ ≤ s from hs)]
    ring
  have hmono : MonotoneOn (fun s => f s * exp (K s)) (Ici t₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
    have := hle s (interior_subset hs)
    exact mul_nonneg (exp_pos _).le (by linarith)
  have h := hmono (self_mem_Ici) ht ht
  have hK0 : K t₀ = 0 := integral_same
  simp only [hK0, exp_zero, mul_one] at h
  exact nonneg_of_mul_nonneg_left (h0.trans h) (exp_pos _)

/-- The solution of the linear system `u' = w v`, `v' = w q u`, `u(0) = 1`, `v(0) = y₀` with
`w, q ≥ 0` and `y₀ ≥ 0` has `u ≥ 1` and `v ≥ 0` at all times `t ≥ 0`. -/
private theorem exists_linear_pair {w q : ℝ → ℝ} (hw : Continuous w) (hq : Continuous q)
    (hw0 : ∀ t, 0 ≤ w t) (hq0 : ∀ t, 0 ≤ q t) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    ∃ u v : ℝ → ℝ, u 0 = 1 ∧ v 0 = y₀ ∧ (∀ t, HasDerivAt u (w t * v t) t) ∧
      (∀ t, HasDerivAt v (w t * q t * u t) t) ∧ (∀ t, 0 ≤ t → 1 ≤ u t ∧ 0 ≤ v t) := by
  set C₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0 with hC₁
  set C₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
    with hC₂
  set A : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun t => w t • C₁ + (w t * q t) • C₂ with hA
  have hAc : Continuous A :=
    (hw.smul continuous_const).add ((hw.mul hq).smul continuous_const)
  obtain ⟨z, hz0, hz⟩ := exists_hasDerivAt_linear hAc (g := fun _ => 0) continuous_const (1, y₀)
  set u : ℝ → ℝ := fun t => (z t).1 with hu
  set v : ℝ → ℝ := fun t => (z t).2 with hv
  have hdu : ∀ t, HasDerivAt u (w t * v t) t := fun t =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz t) |>.congr_deriv (by
      simp [hA, hC₁, hC₂, hv])
  have hdv : ∀ t, HasDerivAt v (w t * q t * u t) t := fun t =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz t) |>.congr_deriv (by
      simp [hA, hC₁, hC₂, hu])
  have hu0 : u 0 = 1 := by simp [hu, hz0]
  have hv0 : v 0 = y₀ := by simp [hv, hz0]
  have hnonneg : ∀ t, 0 ≤ t → 0 ≤ u t ∧ 0 ≤ v t := fun t ht => by
    set K : ℝ → Fin 2 → Fin 2 → ℝ := fun s => ![![0, w s], ![w s * q s, 0]] with hK
    have h := nonneg_of_cooperative (K := K) (q := fun s => ![u s, v s]) (τ := t)
      (fun i j => by
        fin_cases i <;> fin_cases j <;> simp [hK] <;> fun_prop)
      (fun s _ i j hij => by
        fin_cases i <;> fin_cases j <;> simp [hK] at hij ⊢
        · exact hw0 s
        · exact mul_nonneg (hw0 s) (hq0 s))
      (fun s _ i => by
        fin_cases i
        · simpa [hK, Fin.sum_univ_two] using (hdu s).hasDerivWithinAt
        · simpa [hK, Fin.sum_univ_two] using (hdv s).hasDerivWithinAt)
      (fun i => by
        fin_cases i
        · simp [hu0]
        · simpa [hv0]) t ⟨ht, le_rfl⟩
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  refine ⟨u, v, hu0, hv0, hdu, hdv, fun t ht => ⟨?_, (hnonneg t ht).2⟩⟩
  have hmono : MonotoneOn u (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun s _ => (hdu s).continuousAt.continuousWithinAt)
      (fun s _ => (hdu s).hasDerivWithinAt) fun s hs => ?_
    exact mul_nonneg (hw0 s) (hnonneg s (interior_subset hs)).2
  exact hu0 ▸ hmono self_mem_Ici ht ht

/-- **The Riccati equation `y' = w (q - y²)`** with continuous `w, q ≥ 0` has a nonnegative
solution on `[t₀, ∞)` for every initial value `y₀ ≥ 0`. -/
theorem exists_hasDerivAt_riccati {w q : ℝ → ℝ} {t₀ y₀ : ℝ} (hw : ContinuousOn w (Ici t₀))
    (hq : ContinuousOn q (Ici t₀)) (hw0 : ∀ t ∈ Ici t₀, 0 ≤ w t) (hq0 : ∀ t ∈ Ici t₀, 0 ≤ q t)
    (hy₀ : 0 ≤ y₀) :
    ∃ y : ℝ → ℝ, y t₀ = y₀ ∧ (∀ t ∈ Ici t₀, HasDerivAt y (w t * (q t - y t ^ 2)) t) ∧
      ∀ t ∈ Ici t₀, 0 ≤ y t := by
  have hshift : Continuous fun s : ℝ => t₀ + max s 0 :=
    continuous_const.add (continuous_id.max continuous_const)
  have hmem : ∀ s : ℝ, t₀ + max s 0 ∈ Ici t₀ := fun s =>
    le_add_of_nonneg_right (le_max_right s 0)
  obtain ⟨u, v, hu0, hv0, hu, hv, hpos⟩ := exists_linear_pair
    (hw.comp_continuous hshift hmem) (hq.comp_continuous hshift hmem)
    (fun s => hw0 _ (hmem s)) (fun s => hq0 _ (hmem s)) hy₀
  refine ⟨fun t => v (t - t₀) / u (t - t₀), by simp [hu0, hv0], fun t ht => ?_, fun t ht => ?_⟩
  · have hs : 0 ≤ t - t₀ := sub_nonneg.2 ht
    have hne : u (t - t₀) ≠ 0 := (one_pos.trans_le (hpos _ hs).1).ne'
    have e : t₀ + max (t - t₀) 0 = t := by rw [max_eq_left hs, add_sub_cancel]
    have hut := (hu (t - t₀)).comp_sub_const t t₀
    have hvt := (hv (t - t₀)).comp_sub_const t t₀
    simp only [Function.comp_apply, e] at hut hvt
    refine (hvt.fun_div hut hne).congr_deriv ?_
    field_simp
  · have hs : 0 ≤ t - t₀ := sub_nonneg.2 ht
    exact div_nonneg (hpos _ hs).2 (zero_le_one.trans (hpos _ hs).1)

end PhysicsMath.Mathematics
