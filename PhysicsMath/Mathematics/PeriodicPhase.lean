module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# A phase with a periodic rate

The equation `θ' = ω g(θ)` with a continuous, positive, periodic `g` is solved by the inverse of
`Φ(θ) = ∫₀^θ du/g(u)`: after the time `Φ(P)/ω` the phase has advanced by the period `P` of `g`.
Pure analysis; no physical assumption is used.

## Main results
- `exists_periodicPhase`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **The phase with a periodic rate**: there is a solution of `θ' = ω g(θ)`, `θ(0) = θ₀`, that
advances by the period `P` of `g` in the time `T = (∫₀^P du/g)/ω`. -/
theorem exists_periodicPhase {g : ℝ → ℝ} (hg : Continuous g) (hpos : ∀ u, 0 < g u) {P : ℝ}
    (hP : 0 < P) (hper : Function.Periodic g P) (ω θ₀ : ℝ) :
    ∃ θ : ℝ → ℝ, θ 0 = θ₀ ∧ (∀ t, HasDerivAt θ (ω * g (θ t)) t) ∧
      (ω ≠ 0 → ∀ t, θ (t + (∫ u in (0 : ℝ)..P, (g u)⁻¹) / ω) = θ t + P) := by
  have hf : Continuous fun u => (g u)⁻¹ := hg.inv₀ fun u => (hpos u).ne'
  set Φ : ℝ → ℝ := fun θ => ∫ u in (0 : ℝ)..θ, (g u)⁻¹ with hΦ
  have hΦd : ∀ θ, HasDerivAt Φ (g θ)⁻¹ θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun θ => (hΦd θ).continuousAt
  have hmono : StrictMono Φ := strictMono_of_deriv_pos fun θ => by
    rw [(hΦd θ).deriv]
    exact inv_pos.2 (hpos θ)
  have hadd : ∀ θ, Φ (θ + P) = Φ θ + Φ P := by
    intro θ
    have hfp : Function.Periodic (fun u => (g u)⁻¹) P := fun u => by
      change (g (u + P))⁻¹ = (g u)⁻¹
      rw [hper u]
    have h1 := hfp.intervalIntegral_add_eq θ 0
    rw [zero_add] at h1
    simp only [hΦ]
    rw [← h1, intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
  have hΦP : 0 < Φ P := by
    have := hmono hP
    simpa [hΦ] using this
  have hnat : ∀ n : ℕ, Φ (n * P) = n * Φ P ∧ Φ (-(n * P)) = -(n * Φ P) := by
    intro n
    induction n with
    | zero => simp [hΦ]
    | succ n ih =>
      constructor
      · rw [Nat.cast_add_one, add_one_mul, hadd, ih.1, add_one_mul]
      · have h := hadd (-((n + 1 : ℕ) * P))
        rw [show -(((n + 1 : ℕ) : ℝ) * P) + P = -(n * P) by push_cast; ring, ih.2] at h
        push_cast at h ⊢
        linear_combination -h
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨n, hn⟩ := exists_nat_ge (|y| / Φ P)
    rw [div_le_iff₀ hΦP] at hn
    have hy : y ∈ Icc (Φ (-(n * P))) (Φ (n * P)) := by
      rw [(hnat n).1, (hnat n).2]
      exact ⟨by linarith [neg_abs_le y], (le_abs_self y).trans hn⟩
    have hle : -(n * P) ≤ (n : ℝ) * P := neg_le_self (by positivity)
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc hle hΦc.continuousOn hy
    exact ⟨θ, hθ⟩
  set e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective Φ hsurj with he
  have heΦ : ∀ θ, e θ = Φ θ := fun θ => rfl
  have hes : ∀ y, Φ (e.symm y) = y := fun y => by rw [← heΦ, e.apply_symm_apply]
  have hse : ∀ θ, e.symm (Φ θ) = θ := fun θ => by rw [← heΦ, e.symm_apply_apply]
  refine ⟨fun t => e.symm (Φ θ₀ + ω * t), by simp only [mul_zero, add_zero, hse], fun t => ?_,
    fun hω t => ?_⟩
  · have h1 : HasDerivAt e.symm ((g (e.symm (Φ θ₀ + ω * t)))⁻¹)⁻¹ (Φ θ₀ + ω * t) :=
      HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hΦd _)
        (inv_ne_zero (hpos _).ne') (Eventually.of_forall hes)
    refine (h1.comp t (((hasDerivAt_id' t).const_mul ω).const_add (Φ θ₀))).congr_deriv ?_
    rw [inv_inv, mul_one, mul_comm]
  · have h1 : Φ θ₀ + ω * (t + Φ P / ω) = Φ (e.symm (Φ θ₀ + ω * t) + P) := by
      rw [hadd, hes]
      field_simp
      ring
    change e.symm (Φ θ₀ + ω * (t + Φ P / ω)) = _
    rw [h1, hse]

/-- The integral over one period of a function of a phase with `θ' = ω g(θ)` is an integral over
the angle: `∫₀^T f(θ(t)) dt = (∫₀^P f/g du)/ω`. -/
theorem integral_comp_periodicPhase {g f θ : ℝ → ℝ} (hg : Continuous g) (hpos : ∀ u, 0 < g u)
    (hf : Continuous f) {P : ℝ} (hgP : Function.Periodic g P) (hfP : Function.Periodic f P)
    {ω T : ℝ} (hω : ω ≠ 0) (hθ : ∀ t, HasDerivAt θ (ω * g (θ t)) t) (hT : θ T = θ 0 + P) :
    ∫ t in (0 : ℝ)..T, f (θ t) = (∫ u in (0 : ℝ)..P, f u * (g u)⁻¹) / ω := by
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  set F : ℝ → ℝ := fun u => f u * (g u)⁻¹ / ω with hF
  have hFc : Continuous F := (hf.mul (hg.inv₀ fun u => (hpos u).ne')).div_const ω
  have hFP : Function.Periodic F P := fun u => by simp only [hF, hfP u, hgP u]
  have h1 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := T) (f := θ)
    (f' := fun t => ω * g (θ t)) (g := F) (fun t _ => hθ t)
    ((continuous_const.mul (hg.comp hθc)).continuousOn) hFc
  have h2 : ∀ t, (F ∘ θ) t * (ω * g (θ t)) = f (θ t) := fun t => by
    have := (hpos (θ t)).ne'
    simp only [hF, Function.comp_apply]
    field_simp
  simp only [h2, hT] at h1
  rw [h1, hFP.intervalIntegral_add_eq (θ 0) 0, zero_add]
  simp only [hF]
  rw [intervalIntegral.integral_div]

end PhysicsMath.Mathematics
