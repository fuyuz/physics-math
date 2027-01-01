module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Mathematics.Dilogarithm

/-!
# Integrals with two poles over a cut triangle

With `x₃ = 2 - x₁ - x₂`, the triangle `cutTriangle y` consists of the pairs with `xᵢ ≤ 1 - y`
for `i = 1, 2, 3`. The integrals over it of `(x₁² + x₂²)/((1-x₁)(1-x₂))` and of
`x₃²/((1-x₁)(1-x₂))` are computed for `0 < y ≤ 1/3`, and differentiated with respect to the
cut. Pure mathematics; no physical assumption is used.

## Main results
- `integral_cutTriangle_vectorPoles`, `integral_cutTriangle_scalarPoles`
- `hasDerivAt_vectorCut_one_sub`, `hasDerivAt_scalarCut_one_sub`
- `tendsto_vectorThrust_one`, `tendsto_scalarThrust_one`
- `tendsto_vectorCut_sub_logs`: `2 ln² y + 3 ln y + 5/2 - π²/3 + o(1)`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-- The pairs `(x₁, x₂)` with `x₁, x₂, x₃ ≤ 1 - y`, where `x₃ = 2 - x₁ - x₂`. -/
def cutTriangle (y : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ≤ 1 - y ∧ x.2 ≤ 1 - y ∧ 1 + y ≤ x.1 + x.2}

/-- `(x₁² + x₂²)/((1-x₁)(1-x₂))`. -/
noncomputable def vectorPoles (x : ℝ × ℝ) : ℝ := (x.1 ^ 2 + x.2 ^ 2) / ((1 - x.1) * (1 - x.2))

/-- `x₃²/((1-x₁)(1-x₂))` with `x₃ = 2 - x₁ - x₂`. -/
noncomputable def scalarPoles (x : ℝ × ℝ) : ℝ := (2 - x.1 - x.2) ^ 2 / ((1 - x.1) * (1 - x.2))

/-- The integral of `vectorPoles` over `cutTriangle y`. -/
noncomputable def vectorCut (y : ℝ) : ℝ :=
  (3 - 6 * y) * log (y / (1 - 2 * y)) + 2 * log (y / (1 - y)) ^ 2 + 5 / 2 - 6 * y
    - 9 * y ^ 2 / 2 + 4 * dilog (y / (1 - y)) - π ^ 2 / 3

/-- The integral of `scalarPoles` over `cutTriangle y`. -/
noncomputable def scalarCut (y : ℝ) : ℝ :=
  (1 - 2 * y) * log ((1 - 2 * y) / y) - (1 - 9 * y ^ 2) / 2

/-- `-d vectorCut/dy` at `y = 1 - T`. -/
noncomputable def vectorThrust (T : ℝ) : ℝ :=
  2 * (3 * T ^ 2 - 3 * T + 2) / (T * (1 - T)) * log ((2 * T - 1) / (1 - T))
    - 3 * (3 * T - 2) * (2 - T) / (1 - T)

/-- `-d scalarCut/dy` at `y = 1 - T`. -/
noncomputable def scalarThrust (T : ℝ) : ℝ :=
  2 * log ((2 * T - 1) / (1 - T)) + (4 - 3 * T) * (3 * T - 2) / (1 - T)

theorem isCompact_cutTriangle (y : ℝ) : IsCompact (cutTriangle y) := by
  refine (isCompact_Icc (a := (2 * y, 2 * y)) (b := (1 - y, 1 - y))).of_isClosed_subset ?_ ?_
  · simp only [cutTriangle, ofPred_and]
    exact (isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le continuous_const (continuous_fst.add continuous_snd)))
  · rintro x ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩

theorem cutTriangle_anti {y y' : ℝ} (h : y ≤ y') : cutTriangle y' ⊆ cutTriangle y :=
  fun _ ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩

/-- A function with two simple poles is integrable on the cut triangle. -/
theorem integrableOn_cutTriangle_div {p : ℝ × ℝ → ℝ} (hp : Continuous p) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => p x / ((1 - x.1) * (1 - x.2))) (cutTriangle y) := by
  refine (hp.continuousOn.div (by fun_prop) fun x hx => ?_).integrableOn_compact
    (isCompact_cutTriangle y)
  exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2.1])

theorem integrableOn_vectorPoles {y : ℝ} (hy : 0 < y) :
    IntegrableOn vectorPoles (cutTriangle y) :=
  integrableOn_cutTriangle_div (p := fun x => x.1 ^ 2 + x.2 ^ 2) (by fun_prop) hy

theorem integrableOn_scalarPoles {y : ℝ} (hy : 0 < y) :
    IntegrableOn scalarPoles (cutTriangle y) :=
  integrableOn_cutTriangle_div (p := fun x => (2 - x.1 - x.2) ^ 2) (by fun_prop) hy

/-- The integral over the cut triangle as two integrals one after the other. -/
theorem setIntegral_cutTriangle {f : ℝ × ℝ → ℝ} {y : ℝ} (hy : y ≤ 1 / 3)
    (hf : IntegrableOn f (cutTriangle y)) :
    ∫ x in cutTriangle y, f x
      = ∫ a in (2 * y)..(1 - y), ∫ b in (1 + y - a)..(1 - y), f (a, b) := by
  have hm : MeasurableSet (cutTriangle y) := (isCompact_cutTriangle y).measurableSet
  have hi : Integrable ((cutTriangle y).indicator f) := hf.integrable_indicator hm
  rw [← MeasureTheory.integral_indicator hm, Measure.volume_eq_prod, integral_prod _ hi,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  by_cases ha : a ∈ Icc (2 * y) (1 - y)
  · rw [indicator_of_mem ha, intervalIntegral.integral_of_le (by linarith [ha.1]),
      ← integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    by_cases hb : b ∈ Icc (1 + y - a) (1 - y)
    · have : (a, b) ∈ cutTriangle y := ⟨ha.2, hb.2, by dsimp only; linarith [hb.1]⟩
      simp only [indicator_of_mem hb, indicator_of_mem this]
    · have : (a, b) ∉ cutTriangle y := fun h => hb ⟨by linarith [h.2.2], h.2.1⟩
      simp only [indicator_of_notMem hb, indicator_of_notMem this]
  · rw [indicator_of_notMem ha]
    refine integral_eq_zero_of_ae (ae_of_all _ fun b => ?_)
    refine indicator_of_notMem (fun h : (a, b) ∈ cutTriangle y => ha ⟨?_, h.1⟩) f
    have h2 : b ≤ 1 - y := h.2.1
    have h3 : 1 + y ≤ a + b := h.2.2
    linarith

/-! ### The vector shape -/

/-- The integral over the second variable. -/
private theorem inner_vectorPoles {y a : ℝ} (hy : 0 < y) (ha : a ∈ Icc (2 * y) (1 - y)) :
    ∫ b in (1 + y - a)..(1 - y), vectorPoles (a, b)
      = ((1 + a ^ 2) * (log (a - y) - log y) - (1 - y) - (1 - y) ^ 2 / 2 + (1 + y - a)
        + (1 + y - a) ^ 2 / 2) / (1 - a) := by
  have hle : 1 + y - a ≤ 1 - y := by linarith [ha.1]
  have ha1 : 1 - a ≠ 0 := by linarith [ha.2]
  have hb : ∀ b ∈ uIcc (1 + y - a) (1 - y), 1 - b ≠ 0 := fun b hb => by
    rw [uIcc_of_le hle] at hb
    linarith [hb.2]
  have hd : ∀ b ∈ uIcc (1 + y - a) (1 - y), HasDerivAt
      (fun b => (-(a ^ 2 + 1) * log (1 - b) - b - b ^ 2 / 2) / (1 - a)) (vectorPoles (a, b)) b := by
    intro b h
    have h1 := hb b h
    refine ((((((hasDerivAt_id b).const_sub 1).log h1).const_mul (-(a ^ 2 + 1))).sub
      (hasDerivAt_id b)).sub ((hasDerivAt_pow 2 b).div_const 2)).div_const (1 - a) |>.congr_deriv ?_
    simp only [vectorPoles, id_eq]
    push_cast
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun b h => mul_ne_zero ha1 (hb b h)))]
  rw [← sub_div, show 1 - (1 - y) = y by ring, show 1 - (1 + y - a) = a - y by ring]
  ring

/-- **The integral of the vector shape** over the cut triangle. -/
theorem integral_cutTriangle_vectorPoles {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1 / 3) :
    ∫ x in cutTriangle y, vectorPoles x = vectorCut y := by
  set K := 1 - y with hK
  set G : ℝ → ℝ := fun u => 2 * (log K * log u - dilog (u / K))
    - 2 * (-((K - u) * log (K - u)) - u)
    + ((u ^ 2 - K ^ 2) / 2 * log (K - u) - u ^ 2 / 4 - K * u / 2)
    - log y * (2 * log u - 2 * u + u ^ 2 / 2) - 3 * (1 - 2 * y) / 2 * log u + (1 + y) * u
    + u ^ 2 / 4 with hG
  set g : ℝ → ℝ := fun u => (2 / u - 2 + u) * (log (K - u) - log y) - 3 * (1 - 2 * y) / (2 * u)
    + (1 + y) + u / 2 with hg
  have hK0 : 0 < K := by linarith
  have hle : y ≤ 1 - 2 * y := by linarith
  have hu : ∀ u ∈ uIcc y (1 - 2 * y), 0 < u ∧ 0 < K - u := fun u hu => by
    rw [uIcc_of_le hle] at hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hd : ∀ u ∈ uIcc y (1 - 2 * y), HasDerivAt G (g u) u := by
    intro u h
    obtain ⟨h0, h1⟩ := hu u h
    have hsub : HasDerivAt (fun u => K - u) (-1) u := (hasDerivAt_id u).const_sub K
    have hlog := hasDerivAt_log h0.ne'
    have hlogK := hsub.log h1.ne'
    have hLi : HasDerivAt (fun u => dilog (u / K)) (-log (1 - u / K) / (u / K) * (1 / K)) u :=
      (hasDerivAt_dilog ⟨div_pos h0 hK0, (div_lt_one hK0).2 (by linarith)⟩).comp u
        ((hasDerivAt_id u).div_const K)
    have hsq := hasDerivAt_pow 2 u
    have A := ((hlog.const_mul (log K)).sub hLi).const_mul 2
    have B := (((hsub.mul hlogK).neg).sub (hasDerivAt_id u)).const_mul 2
    have C := ((((hsq.sub_const (K ^ 2)).div_const 2).mul hlogK).sub (hsq.div_const 4)).sub
      (((hasDerivAt_id u).const_mul K).div_const 2)
    have D := (((hlog.const_mul 2).sub ((hasDerivAt_id u).const_mul 2)).add
      (hsq.div_const 2)).const_mul (log y)
    have E := hlog.const_mul (3 * (1 - 2 * y) / 2)
    have F := (hasDerivAt_id u).const_mul (1 + y)
    refine ((((((A.sub B).add C).sub D).sub E).add F).add (hsq.div_const 4)).congr_deriv ?_
    have e : log (1 - u / K) = log (K - u) - log K := by
      rw [one_sub_div hK0.ne', log_div h1.ne' hK0.ne']
    simp only [hg, e]
    push_cast
    have := h0.ne'
    have := h1.ne'
    have := hK0.ne'
    field_simp
    ring
  have hint : IntervalIntegrable g volume y (1 - 2 * y) := by
    refine ContinuousOn.intervalIntegrable ?_
    have h0 : ∀ u ∈ uIcc y (1 - 2 * y), u ≠ 0 := fun u h => (hu u h).1.ne'
    have h1 : ContinuousOn (fun u => log (K - u)) (uIcc y (1 - 2 * y)) :=
      ContinuousOn.log (by fun_prop) fun u h => (hu u h).2.ne'
    refine ((((((continuousOn_const.div continuousOn_id h0).sub continuousOn_const).add
      continuousOn_id).mul (h1.sub continuousOn_const)).sub
      (continuousOn_const.div (by fun_prop) fun u h => mul_ne_zero two_ne_zero (h0 u h))).add
      continuousOn_const).add (by fun_prop)
  have hinner : ∀ a ∈ uIcc (2 * y) (1 - y),
      ∫ b in (1 + y - a)..(1 - y), vectorPoles (a, b) = g (1 - a) := by
    intro a ha
    rw [uIcc_of_le (by linarith)] at ha
    have ha1 : 1 - a ≠ 0 := by linarith [ha.2]
    rw [inner_vectorPoles hy ha]
    simp only [hg, show K - (1 - a) = a - y by rw [hK]; ring]
    field_simp
    ring
  rw [setIntegral_cutTriangle hy' (integrableOn_vectorPoles hy), integral_congr hinner,
    integral_comp_sub_left g 1, show 1 - (1 - y) = y by ring,
    show 1 - 2 * y = 1 - 2 * y from rfl, integral_eq_sub_of_hasDerivAt hd hint]
  have hm : 0 < 1 - 2 * y := by linarith
  set w := y / K with hw
  have hw01 : w ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hy hK0, (div_lt_one hK0).2 (by linarith)⟩
  have h1w : (1 - 2 * y) / K = 1 - w := by
    rw [hw, one_sub_div hK0.ne']
    congr 1
    rw [hK]
    ring
  have hrefl := dilog_add_dilog_one_sub hw01
  have lw : log w = log y - log K := log_div hy.ne' hK0.ne'
  have lw' : log (1 - w) = log (1 - 2 * y) - log K := by rw [← h1w, log_div hm.ne' hK0.ne']
  have hLi : dilog (1 - w) = π ^ 2 / 6 - (log y - log K) * (log (1 - 2 * y) - log K)
      - dilog w := by
    rw [← lw, ← lw']
    linear_combination hrefl
  have e1 : K - (1 - 2 * y) = y := by rw [hK]; ring
  have e2 : K - y = 1 - 2 * y := by rw [hK]; ring
  have e3 : vectorCut y = (3 - 6 * y) * (log y - log (1 - 2 * y)) + 2 * (log y - log K) ^ 2
      + 5 / 2 - 6 * y - 9 * y ^ 2 / 2 + 4 * dilog w - π ^ 2 / 3 := by
    rw [vectorCut, ← hK, ← hw, lw, log_div hy.ne' hm.ne']
  simp only [hG, e1, e2, h1w, ← hw, hLi, e3]
  rw [hK]
  ring

/-! ### The scalar shape -/

private theorem inner_scalarPoles {y a : ℝ} (hy : 0 < y) (ha : a ∈ Icc (2 * y) (1 - y)) :
    ∫ b in (1 + y - a)..(1 - y), scalarPoles (a, b)
      = (1 - a) * (log (a - y) - log y) + 2 * (a - 2 * y)
        + ((a - y) ^ 2 - y ^ 2) / (2 * (1 - a)) := by
  have hle : 1 + y - a ≤ 1 - y := by linarith [ha.1]
  have ha1 : 1 - a ≠ 0 := by linarith [ha.2]
  have hb : ∀ b ∈ uIcc (1 + y - a) (1 - y), 1 - b ≠ 0 := fun b hb => by
    rw [uIcc_of_le hle] at hb
    linarith [hb.2]
  have hd : ∀ b ∈ uIcc (1 + y - a) (1 - y), HasDerivAt
      (fun b => -(1 - a) * log (1 - b) + 2 * b - (1 - b) ^ 2 / (2 * (1 - a)))
      (scalarPoles (a, b)) b := by
    intro b h
    have h1 := hb b h
    have hs := (hasDerivAt_id b).const_sub 1
    refine (((hs.log h1).const_mul (-(1 - a))).add ((hasDerivAt_id b).const_mul 2)).sub
      ((hs.pow 2).div_const (2 * (1 - a))) |>.congr_deriv ?_
    simp only [scalarPoles, id_eq]
    push_cast
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun b h => mul_ne_zero ha1 (hb b h)))]
  rw [show 1 - (1 - y) = y by ring, show 1 - (1 + y - a) = a - y by ring]
  ring

/-- **The integral of the scalar shape** over the cut triangle. -/
theorem integral_cutTriangle_scalarPoles {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1 / 3) :
    ∫ x in cutTriangle y, scalarPoles x = scalarCut y := by
  set K := 1 - y with hK
  set m := 1 - 2 * y with hm
  set G : ℝ → ℝ := fun u => (u ^ 2 - K ^ 2) / 2 * log (K - u) - u ^ 2 / 4 - K * u / 2
    - u ^ 2 / 2 * log y + 2 * m * u - u ^ 2 + m / 2 * log u - (1 + m) * u / 2 + u ^ 2 / 4 with hG
  set g : ℝ → ℝ := fun u => u * (log (K - u) - log y) + 2 * (m - u)
    + (m - u) * (1 - u) / (2 * u) with hg
  have hle : y ≤ m := by linarith
  have hu : ∀ u ∈ uIcc y m, 0 < u ∧ 0 < K - u := fun u hu => by
    rw [uIcc_of_le hle] at hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hd : ∀ u ∈ uIcc y m, HasDerivAt G (g u) u := by
    intro u h
    obtain ⟨h0, h1⟩ := hu u h
    have hsq := hasDerivAt_pow 2 u
    have hid := hasDerivAt_id u
    have hlogK := ((hasDerivAt_id u).const_sub K).log h1.ne'
    have A := ((((hsq.sub_const (K ^ 2)).div_const 2).mul hlogK).sub (hsq.div_const 4)).sub
      ((hid.const_mul K).div_const 2)
    have B := ((A.sub ((hsq.div_const 2).mul_const (log y))).add (hid.const_mul (2 * m))).sub hsq
    have C := (((B.add ((hasDerivAt_log h0.ne').const_mul (m / 2))).sub
      ((hid.const_mul (1 + m)).div_const 2)).add (hsq.div_const 4))
    refine C.congr_deriv ?_
    simp only [hg, id_eq]
    push_cast
    have := h0.ne'
    have := h1.ne'
    field_simp
    ring
  have hint : IntervalIntegrable g volume y m := by
    refine ContinuousOn.intervalIntegrable ?_
    have h1 : ContinuousOn (fun u => log (K - u)) (uIcc y m) :=
      ContinuousOn.log (by fun_prop) fun u h => (hu u h).2.ne'
    refine ((continuousOn_id.mul (h1.sub continuousOn_const)).add (by fun_prop)).add
      (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun u h => mul_ne_zero two_ne_zero (hu u h).1.ne')
  have hinner : ∀ a ∈ uIcc (2 * y) (1 - y),
      ∫ b in (1 + y - a)..(1 - y), scalarPoles (a, b) = g (1 - a) := by
    intro a ha
    rw [uIcc_of_le (by linarith)] at ha
    have ha1 : 1 - a ≠ 0 := by linarith [ha.2]
    rw [inner_scalarPoles hy ha]
    simp only [hg, show K - (1 - a) = a - y by rw [hK]; ring]
    rw [hm]
    field_simp
    ring
  rw [setIntegral_cutTriangle hy' (integrableOn_scalarPoles hy), integral_congr hinner,
    integral_comp_sub_left g 1, show 1 - (1 - y) = y by ring,
    show 1 - 2 * y = m from rfl, integral_eq_sub_of_hasDerivAt hd hint]
  have hm0 : 0 < m := by linarith
  have e1 : K - m = y := by rw [hK, hm]; ring
  have e2 : K - y = m := by rw [hK, hm]; ring
  simp only [hG, e1, e2, scalarCut, ← hm, log_div hm0.ne' hy.ne']
  rw [hK, hm]
  ring

/-! ### The derivatives with respect to the cut -/

theorem hasDerivAt_vectorCut_one_sub {T : ℝ} (hT : T ∈ Ioo (1 / 2 : ℝ) 1) :
    HasDerivAt (fun T => vectorCut (1 - T)) (vectorThrust T) T := by
  obtain ⟨h1, h2⟩ := hT
  have hy : 0 < 1 - T := by linarith
  have hm : 0 < 1 - 2 * (1 - T) := by linarith
  have hK : 0 < 1 - (1 - T) := by linarith
  have hid := (hasDerivAt_id T).const_sub 1
  have hmd := (hid.const_mul 2).const_sub 1
  have hKd := hid.const_sub 1
  have hq1 := hid.div hmd hm.ne'
  have hq2 := hid.div hKd hK.ne'
  have hw : (1 - T) / (1 - (1 - T)) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hy hK, (div_lt_one hK).2 (by linarith)⟩
  have A := ((hid.const_mul 6).const_sub 3).mul (hq1.log (div_pos hy hm).ne')
  have B := ((hq2.log (div_pos hy hK).ne').pow 2).const_mul 2
  have C := (hasDerivAt_dilog hw).comp T hq2
  have D := (((A.add B).add_const (5 / 2)).sub (hid.const_mul 6)).sub
    (((hid.pow 2).const_mul 9).div_const 2)
  refine ((D.add (C.const_mul 4)).sub_const (π ^ 2 / 3)).congr_deriv ?_
  have hT0 : 0 < T := by linarith
  have e2 : 1 - (1 - T) = T := by ring
  have e1 : 1 - 2 * (1 - T) = 2 * T - 1 := by ring
  have e3 : 1 - (1 - T) / T = (2 * T - 1) / T := by
    rw [one_sub_div hT0.ne']
    ring
  have hm' : 0 < 2 * T - 1 := by linarith
  simp only [vectorThrust, Pi.div_apply, id_eq, e1, e2, e3]
  rw [log_div hy.ne' hm'.ne', log_div hy.ne' hT0.ne', log_div hm'.ne' hT0.ne',
    log_div hm'.ne' hy.ne']
  have hi : (-1 + T * 2) * (-1 + T * 2)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have := hy.ne'
  have := hm'.ne'
  have := hT0.ne'
  field_simp
  ring_nf
  linear_combination (-6 * T) * hi

theorem hasDerivAt_scalarCut_one_sub {T : ℝ} (hT : T ∈ Ioo (1 / 2 : ℝ) 1) :
    HasDerivAt (fun T => scalarCut (1 - T)) (scalarThrust T) T := by
  obtain ⟨h1, h2⟩ := hT
  have hy : 0 < 1 - T := by linarith
  have hm : 0 < 1 - 2 * (1 - T) := by linarith
  have hid := (hasDerivAt_id T).const_sub 1
  have hmd := (hid.const_mul 2).const_sub 1
  have hq := hmd.div hid hy.ne'
  have A := hmd.mul (hq.log (div_pos hm hy).ne')
  have B := (((hid.pow 2).const_mul 9).const_sub 1).div_const 2
  refine (A.sub B).congr_deriv ?_
  have e1 : 1 - 2 * (1 - T) = 2 * T - 1 := by ring
  have hm' : 0 < 2 * T - 1 := by linarith
  simp only [scalarThrust, Pi.div_apply, id_eq, e1]
  have := hy.ne'
  have := hm'.ne'
  field_simp
  ring

theorem continuousOn_vectorThrust : ContinuousOn vectorThrust (Ioo (1 / 2) 1) := by
  have h : ∀ T ∈ Ioo (1 / 2 : ℝ) 1, 1 - T ≠ 0 ∧ T ≠ 0 ∧ (2 * T - 1) / (1 - T) ≠ 0 :=
    fun T hT => ⟨by linarith [hT.2], by linarith [hT.1],
      (div_pos (by linarith [hT.1]) (by linarith [hT.2])).ne'⟩
  refine ((ContinuousOn.div (by fun_prop) (by fun_prop)
    fun T hT => mul_ne_zero (h T hT).2.1 (h T hT).1).mul
    ((ContinuousOn.div (by fun_prop) (by fun_prop) fun T hT => (h T hT).1).log
      fun T hT => (h T hT).2.2)).sub
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun T hT => (h T hT).1)

theorem continuousOn_scalarThrust : ContinuousOn scalarThrust (Ioo (1 / 2) 1) := by
  have h : ∀ T ∈ Ioo (1 / 2 : ℝ) 1, 1 - T ≠ 0 ∧ (2 * T - 1) / (1 - T) ≠ 0 :=
    fun T hT => ⟨by linarith [hT.2], (div_pos (by linarith [hT.1]) (by linarith [hT.2])).ne'⟩
  exact (continuousOn_const.mul ((ContinuousOn.div (by fun_prop) (by fun_prop)
    fun T hT => (h T hT).1).log fun T hT => (h T hT).2)).add
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun T hT => (h T hT).1)

/-- `vectorThrust T` grows like `-4 ln(1-T)/(1-T)` for `T → 1`. -/
theorem tendsto_vectorThrust_one :
    Tendsto (fun T => vectorThrust T * (1 - T) / -log (1 - T)) (𝓝[<] 1) (𝓝 4) := by
  have hid : Tendsto (fun T : ℝ => T) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hl : Tendsto (fun T : ℝ => -log (1 - T)) (𝓝[<] 1) atTop := by
    refine tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · simpa using hid.const_sub 1
    · filter_upwards [self_mem_nhdsWithin] with T (hT : T < 1)
      exact sub_pos.2 hT
  have hm : Tendsto (fun T : ℝ => log (2 * T - 1)) (𝓝[<] 1) (𝓝 0) := by
    have := ((hid.const_mul 2).sub_const 1).log (by norm_num)
    norm_num at this
    exact this
  have hA : Tendsto (fun T : ℝ => 2 * (3 * T ^ 2 - 3 * T + 2) / T) (𝓝[<] 1) (𝓝 4) := by
    have := ((((hid.pow 2).const_mul 3).sub (hid.const_mul 3)).add_const 2 |>.const_mul 2).div
      hid one_ne_zero
    norm_num at this
    exact this
  have hB : Tendsto (fun T : ℝ => 3 * (3 * T - 2) * (2 - T)) (𝓝[<] 1) (𝓝 3) := by
    have := (((hid.const_mul 3).sub_const 2).const_mul 3).mul (hid.const_sub 2)
    norm_num at this
    exact this
  have h := (hA.mul ((hm.div_atTop hl).const_add 1)).sub (hB.div_atTop hl)
  rw [add_zero, mul_one, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num),
    hl.eventually_gt_atTop 0] with T hT hpos
  have h1 : 1 - T ≠ 0 := by linarith [hT.2]
  have h2 : 2 * T - 1 ≠ 0 := by linarith [hT.1]
  have h3 : T ≠ 0 := by linarith [hT.1]
  have h4 : log (1 - T) ≠ 0 := fun e => by
    rw [e, neg_zero] at hpos
    exact lt_irrefl _ hpos
  rw [vectorThrust, log_div h2 h1]
  field_simp
  ring

/-- `scalarThrust T` grows like `1/(1-T)` for `T → 1`. -/
theorem tendsto_scalarThrust_one :
    Tendsto (fun T => scalarThrust T * (1 - T)) (𝓝[<] 1) (𝓝 1) := by
  have hid : Tendsto (fun T : ℝ => T) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hm : Tendsto (fun T : ℝ => log (2 * T - 1)) (𝓝[<] 1) (𝓝 0) := by
    have := ((hid.const_mul 2).sub_const 1).log (by norm_num)
    norm_num at this
    exact this
  have hl : Tendsto (fun T : ℝ => (1 - T) * log (1 - T)) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 1 - T) (𝓝[<] 1) (𝓝 0) := by
      simpa using hid.const_sub 1
    have := (continuous_mul_log.tendsto 0).comp h1
    rwa [zero_mul] at this
  have h := ((((hid.const_sub 1).mul hm).sub hl).const_mul 2).add
    (((hid.const_mul 3).const_sub 4).mul ((hid.const_mul 3).sub_const 2))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with T hT
  have h1 : 1 - T ≠ 0 := by linarith [hT.2]
  have h2 : 2 * T - 1 ≠ 0 := by linarith [hT.1]
  rw [scalarThrust, log_div h2 h1]
  field_simp

/-! ### Small cuts -/

/-- **The leading logarithms**: `vectorCut y = 2 ln² y + 3 ln y + 5/2 - π²/3 + o(1)`. -/
theorem tendsto_vectorCut_sub_logs :
    Tendsto (fun y => vectorCut y - (2 * log y ^ 2 + 3 * log y + 5 / 2 - π ^ 2 / 3))
      (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlog : Tendsto (fun y : ℝ => y * log y) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [zero_mul] at this
  have hm : Tendsto (fun y : ℝ => log (1 - 2 * y)) (𝓝[>] 0) (𝓝 0) := by
    have := ((hid.const_mul 2).const_sub 1).log (by norm_num)
    simpa using this
  have hK : Tendsto (fun y : ℝ => log (1 - y)) (𝓝[>] 0) (𝓝 0) := by
    have := (hid.const_sub 1).log (by norm_num)
    simpa using this
  have hKl : Tendsto (fun y : ℝ => log y * log (1 - y)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_log_one_sub
  have hLi : Tendsto (fun y : ℝ => dilog (y / (1 - y))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => y / (1 - y)) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := hid.div (hid.const_sub 1) (by norm_num)
        simpa [Pi.div_def] using this
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
        have : 0 < 1 - y := by linarith [hy.2]
        exact ⟨div_nonneg hy.1.le this.le, (div_le_one this).2 (by linarith [hy.2])⟩
    have := (continuousOn_dilog 0 (left_mem_Icc.2 zero_le_one)).tendsto.comp h1
    rwa [dilog_zero] at this
  have key : Tendsto (fun y => -6 * (y * log y) - (3 - 6 * y) * log (1 - 2 * y)
      - 4 * (log y * log (1 - y)) + 2 * log (1 - y) ^ 2 - 6 * y - 9 * y ^ 2 / 2
      + 4 * dilog (y / (1 - y))) (𝓝[>] 0) (𝓝 0) := by
    have := ((((((hlog.const_mul (-6)).sub (((hid.const_mul 6).const_sub 3).mul hm)).sub
      (hKl.const_mul 4)).add ((hK.pow 2).const_mul 2)).sub (hid.const_mul 6)).sub
      (((hid.pow 2).const_mul 9).div_const 2)).add (hLi.const_mul 4)
    simpa using this
  refine key.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
  have h1 : 1 - 2 * y ≠ 0 := by linarith [hy.2]
  have h2 : 1 - y ≠ 0 := by linarith [hy.2]
  rw [vectorCut, log_div hy.1.ne' h1, log_div hy.1.ne' h2]
  ring

end PhysicsMath.Mathematics
