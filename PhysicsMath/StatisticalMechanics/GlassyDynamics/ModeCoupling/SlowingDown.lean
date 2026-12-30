module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.ModeCoupling.Schematic

/-!
# The slowing down of the liquid near the mode-coupling transition

Because the memory `F(φ(t - s))` of a decreasing correlation is at least `F(φ(t))`, one has
`-φ' ≤ φ - (1 - φ) F(φ)`. For `F = v x²` the right-hand side is `φ (1 - v φ (1 - φ))`, which for
`v` near `4` is very small at `φ = ½`. So the time until `φ ≤ ¼` is at least of the order
`1/√(4 - v)`: it diverges at the transition, and the correlation stays for long near the value
`½` that it keeps for ever in the glass (the plateau of two-step relaxation).

## Physical assumptions (inputs that describe the system)
The mode-coupling equation (`Solution.lean`) with the kernel `v x²`.

## Main results
- `IsModeCouplingSolution.neg_deriv_le`
- `arctan_le_of_le_quarter`, `pi_div_le_of_le_quarter`
- `exists_le_quarter`: the time in question is finite for every `v < 4`

## Not covered
The exact exponents of the two relaxation times near the plateau (the bound here is not sharp).

## References
- E. Leutheusser, Phys. Rev. A **29**, 2765 (1984)
- W. Götze, L. Sjögren, J. Math. Anal. Appl. **195**, 230 (1995)
-/

@[expose] public section

open Set Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

variable {F φ φ' : ℝ → ℝ} {v t : ℝ}

/-- **The correlation cannot decay faster** than by `-φ' ≤ φ - (1 - φ) F(φ)`. -/
theorem IsModeCouplingSolution.neg_deriv_le (h : IsModeCouplingSolution F φ φ')
    (hF : IsMemoryKernel F) (ht : 0 ≤ t) : -φ' t ≤ φ t - (1 - φ t) * F (φ t) := by
  have hφ'i : IntervalIntegrable φ' MeasureTheory.volume 0 t :=
    (h.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hint : ∫ s in 0..t, φ' s = φ t - 1 := by
    rw [← h.initial]
    refine integral_eq_sub_of_hasDeriv_right_of_le ht
      (h.continuousOn_fun.mono Icc_subset_Ici_self) (fun s hs => ?_) hφ'i
    exact ((h.hasDerivWithinAt s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt
  have hle : ∫ s in 0..t, F (φ (t - s)) * φ' s ≤ ∫ s in 0..t, F (φ t) * φ' s := by
    refine integral_mono_on ht (h.intervalIntegrable_memory hF.contDiff.continuous ht)
      (hφ'i.const_mul _) fun s hs => ?_
    have h0 : 0 ≤ t - s := sub_nonneg.2 hs.2
    refine mul_le_mul_of_nonpos_right (hF.monotoneOn (h.mem_Icc hF ht) (h.mem_Icc hF h0) ?_)
      (h.deriv_neg hF hs.1).le
    exact (h.strictAntiOn hF).antitoneOn h0 ht (by linarith [hs.1])
  rw [intervalIntegral.integral_const_mul, hint] at hle
  linarith [h.equation t ht]

/-- **The time until `φ ≤ ¼`** in the liquid `F = v x²`, `v < 4`, with `ε = (4 - v)/4`:
`t ≥ (arctan (√(v/ε)/2) + arctan (√(v/ε)/4)) / √(v ε)`. -/
theorem arctan_le_of_le_quarter (h : IsModeCouplingSolution (schematicKernel 0 v) φ φ')
    (hv : 0 < v) (hv4 : v < 4) (ht : 0 ≤ t) (hq : φ t ≤ 1 / 4) :
    (Real.arctan (√(v / ((4 - v) / 4)) / 2) + Real.arctan (√(v / ((4 - v) / 4)) / 4))
      / √(v * ((4 - v) / 4)) ≤ t := by
  set ε := (4 - v) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hF := isMemoryKernel_schematic (le_refl (0 : ℝ)) hv.le
  set a := √(v / ε) with ha
  set b := √(v * ε) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 (div_pos hv hε0)
  have hb0 : 0 < b := Real.sqrt_pos.2 (mul_pos hv hε0)
  have ha2 : a ^ 2 = v / ε := Real.sq_sqrt (div_pos hv hε0).le
  have hab : a * ε = b := by
    have h1 : b ^ 2 = v * ε := Real.sq_sqrt (mul_pos hv hε0).le
    refine (pow_left_inj₀ (mul_pos ha0 hε0).le hb0.le two_ne_zero).1 ?_
    rw [mul_pow, ha2, h1]
    field_simp
  -- `arctan (a (φ - ½)) + b t` does not decrease
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => Real.arctan (a * (φ s - 1 / 2)) + b * s)
      (1 / (1 + (a * (φ s - 1 / 2)) ^ 2) * (a * φ' s) + b) (Ici 0) s := fun s hs => by
    have h1 := (((h.hasDerivWithinAt s hs).sub_const (1 / 2)).const_mul a).arctan
    have h2 : HasDerivWithinAt (fun s => b * s) b (Ici 0) s := by
      simpa using ((hasDerivAt_id s).const_mul b).hasDerivWithinAt
    exact h1.add h2
  have hmono : MonotoneOn (fun s => Real.arctan (a * (φ s - 1 / 2)) + b * s) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset (s := Ici (0 : ℝ)) hs)).mono interior_subset)
      fun s hs => ?_
    have hs0 : (0 : ℝ) ≤ s := interior_subset (s := Ici (0 : ℝ)) hs
    have hneg := h.neg_deriv_le hF hs0
    have hmem := h.mem_Icc hF hs0
    set x := φ s with hx
    have hden : 1 + (a * (x - 1 / 2)) ^ 2 = (ε + v * (x - 1 / 2) ^ 2) / ε := by
      rw [mul_pow, ha2]
      field_simp
    have hpos : 0 < ε + v * (x - 1 / 2) ^ 2 := by positivity
    have hrhs : x - (1 - x) * schematicKernel 0 v x = x * (ε + v * (x - 1 / 2) ^ 2) := by
      rw [schematicKernel, hε]
      ring
    rw [hrhs] at hneg
    have h1 : -(b * (ε + v * (x - 1 / 2) ^ 2) / ε) ≤ a * φ' s := by
      have h2 : -φ' s ≤ ε + v * (x - 1 / 2) ^ 2 :=
        hneg.trans (mul_le_of_le_one_left hpos.le hmem.2)
      have h3 : b * (ε + v * (x - 1 / 2) ^ 2) / ε = a * (ε + v * (x - 1 / 2) ^ 2) := by
        rw [← hab]
        field_simp
      rw [h3, neg_le, ← mul_neg]
      exact mul_le_mul_of_nonneg_left h2 ha0.le
    rw [hden, one_div_div, div_mul_eq_mul_div]
    have h4 : -b ≤ ε * (a * φ' s) / (ε + v * (x - 1 / 2) ^ 2) := by
      rw [le_div_iff₀ hpos]
      have := mul_le_mul_of_nonneg_left h1 hε0.le
      have e : ε * -(b * (ε + v * (x - 1 / 2) ^ 2) / ε) = -b * (ε + v * (x - 1 / 2) ^ 2) := by
        field_simp
      rwa [e] at this
    linarith
  have h1 := hmono self_mem_Ici (mem_Ici.2 ht) ht
  simp only [h.initial, mul_zero, add_zero] at h1
  have e1 : a * (1 - 1 / 2) = a / 2 := by ring
  have h2 : Real.arctan (a * (φ t - 1 / 2)) ≤ -Real.arctan (a / 4) := by
    rw [← Real.arctan_neg]
    refine Real.arctan_strictMono.monotone ?_
    have := mul_le_mul_of_nonneg_left (show φ t - 1 / 2 ≤ -(1 / 4) by linarith) ha0.le
    linarith
  rw [e1] at h1
  rw [div_le_iff₀ hb0]
  linarith

/-- **The relaxation time diverges at the transition**: for `2 ≤ v < 4` the correlation is above
`¼` at least up to the time `π / (4 √(4 - v))`. -/
theorem pi_div_le_of_le_quarter (h : IsModeCouplingSolution (schematicKernel 0 v) φ φ')
    (hv : 2 ≤ v) (hv4 : v < 4) (ht : 0 ≤ t) (hq : φ t ≤ 1 / 4) :
    Real.pi / (4 * √(4 - v)) ≤ t := by
  have hv0 : 0 < v := by linarith
  have h4v : 0 < 4 - v := by linarith
  have hε0 : 0 < (4 - v) / 4 := by positivity
  refine le_trans ?_ (arctan_le_of_le_quarter h hv0 hv4 ht hq)
  have h1 : Real.pi / 4 ≤ Real.arctan (√(v / ((4 - v) / 4)) / 2) := by
    rw [← Real.arctan_one]
    refine Real.arctan_strictMono.monotone ?_
    rw [le_div_iff₀ two_pos, one_mul]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hε0]
    linarith
  have h2 : 0 ≤ Real.arctan (√(v / ((4 - v) / 4)) / 4) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono.monotone (by positivity)
  have h3 : √(v * ((4 - v) / 4)) ≤ √(4 - v) := by
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_right hv4.le h4v.le
    linarith
  have h4 : 0 < √(v * ((4 - v) / 4)) := Real.sqrt_pos.2 (mul_pos hv0 hε0)
  rw [← div_div]
  exact div_le_div₀ (add_nonneg ((by positivity : (0 : ℝ) ≤ Real.pi / 4).trans h1) h2)
    (le_add_of_le_of_nonneg h1 h2) h4 h3

/-- In the liquid the correlation does come down to `¼`. -/
theorem exists_le_quarter (h : IsModeCouplingSolution (schematicKernel 0 v) φ φ')
    (hv : 0 ≤ v) (hv4 : v < 4) : ∃ t, 0 ≤ t ∧ φ t ≤ 1 / 4 := by
  have h1 := (tendsto_quadratic_liquid h hv hv4).eventually_le_const
    (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨t, ht, h2⟩ := ((eventually_ge_atTop (0 : ℝ)).and h1).exists
  exact ⟨t, ht, h2⟩

end PhysicsMath.StatisticalMechanics.GlassyDynamics
