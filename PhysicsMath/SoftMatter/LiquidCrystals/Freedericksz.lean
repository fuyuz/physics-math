module

public import PhysicsMath.Mathematics.Wirtinger
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The transition of Fréedericksz

A nematic liquid crystal fills the layer `0 ≤ x ≤ d`. Both walls fix the orientation of the
molecules, and a magnetic field `H` perpendicular to that orientation tries to turn them. With
`φ(x)` the angle by which the director is turned, the energy per area is
`E[φ] = ½ ∫_0^d (K φ'² - χ H² sin² φ) dx`, `φ(0) = φ(d) = 0`.

Below the critical field `H_c = (π/d) √(K/χ)` the walls win: the undistorted state is the only
minimizer. Above it, it is not a minimizer any more.

## Physical assumptions
- The energy `E[φ]` is an **input** that describes the model: the elastic energy of Oseen and Frank
  with one elastic constant `K > 0` for one kind of distortion, and the energy of an anisotropic
  diamagnet with susceptibility anisotropy `χ > 0`. It is not derived from molecules. The
  equilibrium state is taken to be a minimizer of this energy (thermal fluctuations are neglected).
- The orientation is fixed at both walls (strong anchoring), and `φ` depends on `x` only.

## Main definitions
- `freedericksz`: the energy `E[φ]`
- `IsDirectorProfile`: continuously differentiable angles that vanish at both walls
- `criticalField`: `H_c`

## Main results
- `energy_nonneg_and_eq_zero_iff`: for `H² ≤ H_c²`, `E[φ] ≥ 0 = E[0]`, with equality only for
  `φ = 0`
- `exists_energy_neg`: for `H > H_c` some profile has a lower energy than the undistorted one

## Not covered
That the distorted state above `H_c`, which `DistortedState.lean` constructs, is the minimizer;
several elastic constants, weak anchoring, electric fields and dynamics.

## References
- V. Fréedericksz, V. Zolina, *Forces causing the orientation of an anisotropic liquid*,
  Trans. Faraday Soc. **29**, 919 (1933)
- C. W. Oseen, *The theory of liquid crystals*, Trans. Faraday Soc. **29**, 883 (1933)
- F. C. Frank, *On the theory of liquid crystals*, Discuss. Faraday Soc. **25**, 19 (1958)
-/

@[expose] public section

open Real Set MeasureTheory PhysicsMath.Mathematics

namespace PhysicsMath.SoftMatter.LiquidCrystals

variable {K χ H d : ℝ} {φ : ℝ → ℝ}

/-- A director profile: the angle `φ` is continuously differentiable and vanishes at both walls
`x = 0` and `x = d`. -/
structure IsDirectorProfile (d : ℝ) (φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 φ
  left : φ 0 = 0
  right : φ d = 0

/-- The energy per area `½ ∫_0^d (K φ'² - χ H² sin² φ) dx` of a nematic layer in a magnetic
field. -/
noncomputable def freedericksz (K χ H d : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..d, (K * deriv φ x ^ 2 - χ * H ^ 2 * sin (φ x) ^ 2)) / 2

/-- The critical field `H_c = (π/d) √(K/χ)`. -/
noncomputable def criticalField (K χ d : ℝ) : ℝ :=
  π / d * √(K / χ)

theorem isDirectorProfile_zero (d : ℝ) : IsDirectorProfile d fun _ => 0 :=
  ⟨contDiff_const, rfl, rfl⟩

theorem freedericksz_zero (K χ H d : ℝ) : freedericksz K χ H d (fun _ => 0) = 0 := by
  simp [freedericksz]

/-- `χ H_c² = K (π/d)²`. -/
theorem mul_criticalField_sq (hK : 0 ≤ K) (hχ : 0 < χ) :
    χ * criticalField K χ d ^ 2 = K * (π / d) ^ 2 := by
  rw [criticalField, mul_pow, sq_sqrt (div_nonneg hK hχ.le)]
  field_simp

/-- **The undistorted state is the only minimizer up to the critical field**: for `H² ≤ H_c²`
every director profile has an energy at least that of `φ = 0`, with equality only if `φ` vanishes
in the whole layer. -/
theorem energy_nonneg_and_eq_zero_iff (hK : 0 < K) (hχ : 0 < χ) (hd : 0 < d)
    (hH : H ^ 2 ≤ criticalField K χ d ^ 2) (hφ : IsDirectorProfile d φ) :
    0 ≤ freedericksz K χ H d φ ∧ (freedericksz K χ H d φ = 0 ↔ EqOn φ 0 (Icc 0 d)) := by
  have hc : Continuous φ := hφ.contDiff.continuous
  have hc' : Continuous (deriv φ) := hφ.contDiff.continuous_deriv le_rfl
  have hw := wirtinger hφ.contDiff hd hφ.left hφ.right
  have hHc : χ * H ^ 2 ≤ K * (π / d) ^ 2 :=
    (mul_le_mul_of_nonneg_left hH hχ.le).trans_eq (mul_criticalField_sq hK.le hχ)
  set A := ∫ x in (0 : ℝ)..d, deriv φ x ^ 2 with hA
  set B := ∫ x in (0 : ℝ)..d, φ x ^ 2 with hB
  set C := ∫ x in (0 : ℝ)..d, (φ x ^ 2 - sin (φ x) ^ 2) with hC
  have hi1 : IntervalIntegrable (fun x => deriv φ x ^ 2) volume 0 d :=
    (hc'.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => φ x ^ 2) volume 0 d := (hc.pow 2).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun x => sin (φ x) ^ 2) volume 0 d :=
    ((continuous_sin.comp hc).pow 2).intervalIntegrable _ _
  have hE : freedericksz K χ H d φ = (K * A - χ * H ^ 2 * B + χ * H ^ 2 * C) / 2 := by
    rw [freedericksz, intervalIntegral.integral_sub (hi1.const_mul _) (hi3.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hC,
      intervalIntegral.integral_sub hi2 hi3, ← hA, ← hB]
    ring
  have hsin : ∀ x, 0 ≤ φ x ^ 2 - sin (φ x) ^ 2 := fun x => sub_nonneg.2 sin_sq_le_sq
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg hd.le fun x _ => hsin x
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg hd.le fun x _ => sq_nonneg _
  have h1 : 0 ≤ K * A - χ * H ^ 2 * B := by
    have h2 := mul_le_mul_of_nonneg_left hw hK.le
    have h3 := mul_le_mul_of_nonneg_right hHc hB0
    linarith
  have h4 : 0 ≤ χ * H ^ 2 * C := mul_nonneg (mul_nonneg hχ.le (sq_nonneg _)) hC0
  refine ⟨by rw [hE]; linarith, fun h0 => ?_, fun h0 => ?_⟩
  · rw [hE] at h0
    have hvanish : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) → ∫ x in (0 : ℝ)..d, f x = 0 →
        ∀ x ∈ Icc 0 d, f x = 0 := by
      intro f hf hf0 hfi x hx
      by_contra hne
      exact (intervalIntegral.integral_pos hd hf.continuousOn (fun y _ => hf0 y)
        ⟨x, hx, (hf0 x).lt_of_ne' hne⟩).ne' hfi
    intro x hx
    rcases eq_or_ne H 0 with rfl | hH0
    · have hA0 : A = 0 := by
        have : K * A = 0 := by
          have : K * A - χ * 0 ^ 2 * B + χ * 0 ^ 2 * C = 0 := by linarith
          simpa using this
        exact (mul_eq_zero.1 this).resolve_left hK.ne'
      have hB1 : B = 0 := by
        rw [hA0] at hw
        have hpos : 0 < (π / d) ^ 2 := by positivity
        exact le_antisymm (nonpos_of_mul_nonpos_right hw hpos) hB0
      exact pow_eq_zero_iff two_ne_zero |>.1 (hvanish _ (hc.pow 2) (fun y => sq_nonneg _) hB1 x hx)
    · have hC1 : C = 0 := by
        have : χ * H ^ 2 * C = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hχ.ne' (pow_ne_zero 2 hH0))
      have h5 := hvanish _ ((hc.pow 2).sub ((continuous_sin.comp hc).pow 2)) hsin hC1 x hx
      by_contra hne
      exact (sin_sq_lt_sq hne).ne (sub_eq_zero.1 h5).symm
  · have h5 : freedericksz K χ H d φ = freedericksz K χ H d fun _ => 0 := by
      unfold freedericksz
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ x : ℝ, x ≠ d := Measure.ae_ne volume d
      filter_upwards [hne] with x hxd hx
      rw [uIoc_of_le hd.le] at hx
      have hx' : x ∈ Ioo 0 d := ⟨hx.1, lt_of_le_of_ne hx.2 hxd⟩
      have hev : φ =ᶠ[nhds x] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx'.1 hx'.2) fun y hy =>
          h0 (Ioo_subset_Icc_self hy)
      rw [hev.deriv_eq, h0 (Ioo_subset_Icc_self hx')]
      simp
    rw [h5, freedericksz_zero]

/-- `sin² t ≥ t² - t⁴`. -/
private theorem sq_sub_pow_four_le_sin_sq (t : ℝ) : t ^ 2 - t ^ 4 ≤ sin t ^ 2 := by
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ^ 2 - u ^ 4 ≤ sin u ^ 2 := by
    intro u h0 h1
    have h2 : 0 ≤ u - u ^ 3 / 2 := by nlinarith [pow_le_one₀ h0 h1 (n := 2)]
    have h3 : u - u ^ 3 / 2 ≤ sin u := by
      linarith [sin_ge_sub_cube h0, pow_nonneg h0 3]
    nlinarith [pow_le_pow_left₀ h2 h3 2, sq_nonneg (u ^ 3)]
  rcases le_or_gt (|t|) 1 with h | h
  · have := key |t| (abs_nonneg t) h
    rwa [sq_abs, show |t| ^ 4 = t ^ 4 from Even.pow_abs (by decide) t,
      show sin |t| ^ 2 = sin t ^ 2 by
        rcases abs_choice t with h' | h' <;> simp [h']] at this
  · have h2 : 1 ≤ t ^ 2 := by
      rw [← sq_abs]
      exact one_le_pow₀ h.le
    nlinarith [sq_nonneg (sin t)]

/-- **Above the critical field the undistorted state is not a minimizer**: for `H > H_c` there is
a director profile with a lower energy than `φ = 0`. -/
theorem exists_energy_neg (hK : 0 < K) (hχ : 0 < χ) (hd : 0 < d) (hH : criticalField K χ d < H) :
    ∃ φ, IsDirectorProfile d φ ∧ freedericksz K χ H d φ < freedericksz K χ H d fun _ => 0 := by
  have hHc0 : 0 ≤ criticalField K χ d := by unfold criticalField; positivity
  have hgap : 0 < χ * H ^ 2 - K * (π / d) ^ 2 := by
    rw [← mul_criticalField_sq hK.le hχ, ← mul_sub]
    exact mul_pos hχ (sub_pos.2 (pow_lt_pow_left₀ hH hHc0 two_ne_zero))
  have hH0 : 0 < χ * H ^ 2 := by
    have : 0 ≤ K * (π / d) ^ 2 := mul_nonneg hK.le (sq_nonneg _)
    linarith
  have hHne : H ≠ 0 := (hHc0.trans_lt hH).ne'
  set l := π / d with hl
  have hld : l * d = π := by rw [hl]; field_simp
  have hl0 : l ≠ 0 := by rw [hl]; positivity
  -- a small multiple of the first mode
  obtain ⟨ε, hε, hεsq⟩ : ∃ ε : ℝ, 0 < ε ∧
      2 * (χ * H ^ 2) * ε ^ 2 < χ * H ^ 2 - K * l ^ 2 := by
    refine ⟨√((χ * H ^ 2 - K * l ^ 2) / (4 * (χ * H ^ 2))), sqrt_pos.2 (by positivity), ?_⟩
    rw [sq_sqrt (by positivity)]
    have : 2 * (χ * H ^ 2) * ((χ * H ^ 2 - K * l ^ 2) / (4 * (χ * H ^ 2)))
        = (χ * H ^ 2 - K * l ^ 2) / 2 := by
      field_simp
      ring
    linarith
  refine ⟨fun x => ε * sin (l * x), ⟨by fun_prop, by simp, by simp [hld]⟩, ?_⟩
  have hder : ∀ x, deriv (fun y => ε * sin (l * y)) x = ε * (cos (l * x) * l) := fun x =>
    ((((hasDerivAt_id x).const_mul l).sin).const_mul ε).deriv.trans (by simp)
  have hcos : ∫ x in (0 : ℝ)..d, cos (l * x) ^ 2 = d / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun y => cos y ^ 2) hl0, mul_zero, hld,
      integral_cos_sq]
    simp only [cos_pi, sin_pi, cos_zero, sin_zero, mul_zero, sub_zero, zero_add, smul_eq_mul]
    rw [← hld]
    field_simp
  have hsin : ∫ x in (0 : ℝ)..d, sin (l * x) ^ 2 = d / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun y => sin y ^ 2) hl0, mul_zero, hld,
      integral_sin_sq]
    simp only [cos_pi, sin_pi, cos_zero, sin_zero, mul_one, zero_mul, sub_zero,
      zero_add, smul_eq_mul]
    rw [← hld]
    field_simp
  set a := K * ε ^ 2 * l ^ 2 with ha
  set b := χ * H ^ 2 * ε ^ 2 with hb
  set c := χ * H ^ 2 * ε ^ 4 with hc
  have hle : ∫ x in (0 : ℝ)..d, (K * deriv (fun y => ε * sin (l * y)) x ^ 2
        - χ * H ^ 2 * sin (ε * sin (l * x)) ^ 2)
      ≤ ∫ x in (0 : ℝ)..d, (a * cos (l * x) ^ 2 - b * sin (l * x) ^ 2 + c) := by
    simp only [hder]
    refine intervalIntegral.integral_mono_on hd.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => ?_
    have h1 := sq_sub_pow_four_le_sin_sq (ε * sin (l * x))
    have h2 : (ε * sin (l * x)) ^ 4 ≤ ε ^ 4 := by
      rw [mul_pow]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [← Even.pow_abs (by decide : Even 4)]
      exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
    have h3 := mul_le_mul_of_nonneg_left ((sub_le_sub_left h2 _).trans h1) hH0.le
    have h4 : K * (ε * (cos (l * x) * l)) ^ 2 = a * cos (l * x) ^ 2 := by rw [ha]; ring
    have h5 : χ * H ^ 2 * ((ε * sin (l * x)) ^ 2 - ε ^ 4) = b * sin (l * x) ^ 2 - c := by
      rw [hb, hc]; ring
    linarith
  have hval : ∫ x in (0 : ℝ)..d, (a * cos (l * x) ^ 2 - b * sin (l * x) ^ 2 + c)
      = a * (d / 2) - b * (d / 2) + c * d := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos, hsin,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm d]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hneg : a * (d / 2) - b * (d / 2) + c * d < 0 := by
    have h1 : a * (d / 2) - b * (d / 2) + c * d
        = ε ^ 2 * (d / 2) * (2 * (χ * H ^ 2) * ε ^ 2 - (χ * H ^ 2 - K * l ^ 2)) := by
      rw [ha, hb, hc]; ring
    rw [h1]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 hεsq)
  rw [freedericksz_zero, freedericksz]
  linarith

end PhysicsMath.SoftMatter.LiquidCrystals
