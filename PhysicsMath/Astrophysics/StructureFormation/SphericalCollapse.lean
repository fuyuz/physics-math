module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhysicsMath.Astrophysics.StructureFormation.Shell
public import PhysicsMath.Relativity.Cosmology.ClosedDust
public import PhysicsMath.Relativity.Cosmology.Examples.Flat

/-!
# Spherical collapse

A uniform overdense region of dust in a flat dust universe (Gunn and Gott). Its boundary is a shell
that keeps its mass and moves by Newton's law, `r'' = -m/r²`. The cycloid is such an orbit, and so
is the shell `r = c (x⁰)^(2/3)` of the flat background with the same mass and the same beginning:
the collapse is an exact solution, and the ratio of the densities inside the two shells is
`(r_b/r)³ = 9 (θ - sin θ)²/(2 (1 - cos θ)³)`. At turnaround, `θ = π`, this is `9π²/16 ≈ 5.55`. At
early times it is `1 + (3/20) (6 (θ - sin θ))^(2/3)`, the growing mode `∝ (x⁰)^(2/3)` of linear
theory (`Shell.lean`). Extrapolated linearly to the time of collapse, `θ = 2π`, the density contrast
is `(3/20) (12π)^(2/3) ≈ 1.686`, while the exact density diverges.

A second reading: the region evolves like a closed dust universe (`ClosedDust.lean`). That this
follows from Einstein's equation for a region inside another universe (Birkhoff's theorem) is not
proved here and not used for the shells.

## Physical assumptions
- The motion of a shell in Newtonian gravity, `IsShellOrbit`.
- Einstein's equation, for the reading as a closed and a flat universe.

## Inputs
That the region and the background are uniform, that the shells do not cross, and that the two
shells have the same mass inside and start at the same time `x⁰ = 0`.

## Main definitions
- `collapseDensityRatio`

## Main results
- `isShellOrbit_collapse`, `isShellOrbit_collapseBackground`, `density_collapse_shells`
- `density_closedDust_div_flat`
- `collapseDensityRatio_pi`, `collapseDensityRatio_pi_bounds`
- `tendsto_collapseDensityRatio_sub_one_div`: `1 + (3/20) (6 (θ - sin θ))^(2/3) + o`
- `linear_extrapolation_at_collapse`, `linear_extrapolation_bounds`

## Not covered
Virialization, pressure and regions that are not spherical.

## References
- J. E. Gunn, J. R. Gott, *On the Infall of Matter Into Clusters of Galaxies and Some Effects on
  Their Evolution*, Astrophys. J. 176, 1 (1972)
-/

@[expose] public section

open Set Real Filter PhysicsMath.Relativity.Cosmology
open scoped Topology

namespace PhysicsMath.Astrophysics.StructureFormation

/-- The density of the collapsing region divided by that of the flat background of the same age,
`9 (θ - sin θ)²/(2 (1 - cos θ)³)`. -/
noncomputable def collapseDensityRatio (θ : ℝ) : ℝ := 9 * (θ - sin θ) ^ 2 / (2 * (1 - cos θ) ^ 3)

variable {A C R κ θ : ℝ}

/-! ### The two shells -/

/-- **The collapsing shell**: `r = R a` with the cycloid `a` obeys `r'' = -m/r²` with
`m = C R³/2`. -/
theorem isShellOrbit_collapse (hC : 0 < C) (hR : 0 < R) :
    IsShellOrbit (C * R ^ 3 / 2) (fun _ => 0) (fun t => R * (closedDustScaleFactor C hC).toFun t)
      (fun t => R * deriv (closedDustScaleFactor C hC).toFun t)
      (closedDustScaleFactor C hC).times := by
  intro t ht
  set a := closedDustScaleFactor C hC with ha
  have h0 := a.pos t ht
  refine ⟨mul_pos hR h0, (a.hasDerivAt ht).const_mul R,
    ((a.hasDerivAt_deriv ht).const_mul R).congr_deriv ?_⟩
  rw [deriv_deriv_closedDustScaleFactor hC ht, ← ha]
  have := h0.ne'
  have := hR.ne'
  field_simp
  ring

private theorem rpow_third_pow_three (hC : 0 < C) : ((9 * C / 4) ^ (1 / 3 : ℝ)) ^ 3 = 9 * C / 4 := by
  rw [← rpow_natCast, ← rpow_mul (by positivity)]
  norm_num

/-- **The shell of the background** with the same mass `m = C R³/2`: `r = c (x⁰)^(2/3)` with
`c = R (9C/4)^(1/3)`. -/
theorem isShellOrbit_collapseBackground (hC : 0 < C) (hR : 0 < R) :
    IsShellOrbit (C * R ^ 3 / 2) (fun _ => 0)
      (fun t => R * (9 * C / 4) ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ))
      (fun t => R * (9 * C / 4) ^ (1 / 3 : ℝ) * (2 / 3 * (t ^ (2 / 3 : ℝ) / t))) (Ioi 0) := by
  have hc : 0 < R * (9 * C / 4) ^ (1 / 3 : ℝ) := mul_pos hR (rpow_pos_of_pos (by positivity) _)
  have hm : 2 * (R * (9 * C / 4) ^ (1 / 3 : ℝ)) ^ 3 / 9 = C * R ^ 3 / 2 := by
    rw [mul_pow, rpow_third_pow_three hC]
    ring
  exact hm ▸ isShellOrbit_dust hc

/-- **The density contrast of the collapse**: the densities inside the two shells, which hold the
same mass, are in the ratio `(r_b/r)³ = 9 (θ - sin θ)²/(2 (1 - cos θ)³)`. -/
theorem density_collapse_shells (hC : 0 < C) (hR : 0 < R) (hθ : θ ∈ Ioo 0 (2 * π)) :
    (R * (9 * C / 4) ^ (1 / 3 : ℝ) * cycloidTime C θ ^ (2 / 3 : ℝ)
        / (R * (closedDustScaleFactor C hC).toFun (cycloidTime C θ))) ^ 3
      = collapseDensityRatio θ := by
  have hx : 0 ≤ cycloidTime C θ := mul_nonneg (half_pos hC).le (sub_nonneg.2 (sin_le hθ.1.le))
  have h23 : (cycloidTime C θ ^ (2 / 3 : ℝ)) ^ 3 = cycloidTime C θ ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul hx,
      show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]
  have h1 := (one_sub_cos_pos hθ).ne'
  have := hC.ne'
  have := hR.ne'
  rw [closedDustScaleFactor_cycloidTime hC hθ, div_pow, mul_pow, mul_pow,
    rpow_third_pow_three hC, h23, cycloidTime, collapseDensityRatio]
  field_simp
  ring

/-! ### The reading as two universes -/

/-- **The density contrast of the region**: the energy density of the closed dust universe divided
by that of the flat dust universe (`satisfiesEinsteinEquation_dust`) at the same time. -/
theorem density_closedDust_div_flat (hC : 0 < C) (hκ : κ ≠ 0) (hθ : θ ∈ Ioo 0 (2 * π)) :
    (3 * C / (κ * (closedDustScaleFactor C hC).toFun (cycloidTime C θ) ^ 3))
        / (4 / (3 * κ * cycloidTime C θ ^ 2))
      = collapseDensityRatio θ := by
  have h1 := (one_sub_cos_pos hθ).ne'
  have h2 := hC.ne'
  rw [closedDustScaleFactor_cycloidTime hC hθ, cycloidTime, collapseDensityRatio]
  field_simp
  ring

/-- At turnaround the region is `9π²/16` times as dense as the background. -/
theorem collapseDensityRatio_pi : collapseDensityRatio π = 9 * π ^ 2 / 16 := by
  rw [collapseDensityRatio, sin_pi, cos_pi]
  ring

theorem collapseDensityRatio_pi_bounds :
    555 / 100 < collapseDensityRatio π ∧ collapseDensityRatio π < 556 / 100 := by
  have h1 : (31415 / 10000 : ℝ) < π := lt_of_eq_of_lt (by norm_num) pi_gt_d4
  have h2 : π < (31416 / 10000 : ℝ) := lt_of_lt_of_eq pi_lt_d4 (by norm_num)
  have h3 := pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero
  have h4 := pow_lt_pow_left₀ h2 pi_pos.le two_ne_zero
  rw [collapseDensityRatio_pi]
  constructor <;> linarith

/-! ### Early times -/

/-- Taylor's formula for sine and cosine with an error of the order `θ⁷`. -/
private theorem sin_cos_bound (hθ : |θ| ≤ 1) :
    |cos θ - (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720)| ≤ |θ| ^ 7 ∧
      |sin θ - (θ - θ ^ 3 / 6 + θ ^ 5 / 120)| ≤ |θ| ^ 7 := by
  have hn : ‖(θ : ℂ) * Complex.I‖ = |θ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.exp_bound (x := θ * Complex.I) (hn.trans_le hθ) (n := 7) (by norm_num)
  have hs : ∑ m ∈ Finset.range 7, ((θ : ℂ) * Complex.I) ^ m / m.factorial
      = ((1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 : ℝ) : ℂ)
        + ((θ - θ ^ 3 / 6 + θ ^ 5 / 120 : ℝ) : ℂ) * Complex.I := by
    have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2, neg_one_mul]
    have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
    have h5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, h4, one_mul]
    have h6 : Complex.I ^ 6 = -1 := by rw [pow_succ, h5, ← sq, h2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, h2, h3, h4, h5, h6,
      Nat.factorial]
    push_cast
    ring
  rw [hs, hn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  have hb : |θ| ^ 7 * (((7 : ℕ).succ : ℝ) * (((7 : ℕ).factorial : ℝ) * (7 : ℕ))⁻¹) ≤ |θ| ^ 7 :=
    mul_le_of_le_one_right (pow_nonneg (abs_nonneg θ) 7) (by norm_num [Nat.factorial])
  have h' := h.trans hb
  generalize 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 = c at h' ⊢
  generalize θ - θ ^ 3 / 6 + θ ^ 5 / 120 = s at h' ⊢
  have e : (cos θ : ℂ) + (sin θ : ℂ) * Complex.I - ((c : ℂ) + (s : ℂ) * Complex.I)
      = ((cos θ - c : ℝ) : ℂ) + ((sin θ - s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e] at h'
  constructor
  · refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h')
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      Complex.ofReal_re]
  · refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans h')
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, Complex.ofReal_im,
      zero_add]

private theorem tendsto_taylor :
    Tendsto (fun θ => ((θ - sin θ) / θ ^ 3 - 1 / 6) / θ ^ 2) (𝓝[>] 0) (𝓝 (-(1 / 120))) ∧
      Tendsto (fun θ => ((1 - cos θ) / θ ^ 2 - 1 / 2) / θ ^ 2) (𝓝[>] 0) (𝓝 (-(1 / 24))) := by
  have hmem : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have h0 : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsq : Tendsto (fun θ : ℝ => θ ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using h0.pow 2
  have hcube : Tendsto (fun θ : ℝ => θ ^ 3) (𝓝[>] 0) (𝓝 0) := by simpa using h0.pow 3
  -- the remainders
  have hr : Tendsto (fun θ => (sin θ - (θ - θ ^ 3 / 6 + θ ^ 5 / 120)) / θ ^ 5) (𝓝[>] 0)
      (𝓝 0) := by
    refine squeeze_zero_norm' (hmem.mono fun θ hθ => ?_) hsq
    have h := (sin_cos_bound (θ := θ) (by rw [abs_of_pos hθ.1]; exact hθ.2.le)).2
    rw [abs_of_pos hθ.1] at h
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hθ.1 5), div_le_iff₀ (pow_pos hθ.1 5),
      ← pow_add]
    exact h
  have hr' : Tendsto (fun θ => (cos θ - (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720)) / θ ^ 4)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (hmem.mono fun θ hθ => ?_) hcube
    have h := (sin_cos_bound (θ := θ) (by rw [abs_of_pos hθ.1]; exact hθ.2.le)).1
    rw [abs_of_pos hθ.1] at h
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hθ.1 4), div_le_iff₀ (pow_pos hθ.1 4),
      ← pow_add]
    exact h
  constructor
  · have h := hr.const_sub (-(1 / 120) : ℝ)
    rw [sub_zero] at h
    refine h.congr' (hmem.mono fun θ hθ => ?_)
    have := hθ.1.ne'
    field_simp
    ring
  · have h := ((hsq.div_const 720).const_add (-(1 / 24) : ℝ)).sub hr'
    rw [zero_div, add_zero, sub_zero] at h
    refine h.congr' (hmem.mono fun θ hθ => ?_)
    have := hθ.1.ne'
    field_simp
    ring

/-- **The early contrast**: `(ratio - 1)/(6 (θ - sin θ))^(2/3) → 3/20` as `θ → 0`. -/
theorem tendsto_collapseDensityRatio_sub_one_div :
    Tendsto (fun θ => (collapseDensityRatio θ - 1) / (6 * (θ - sin θ)) ^ (2 / 3 : ℝ)) (𝓝[>] 0)
      (𝓝 (3 / 20)) := by
  obtain ⟨hp, hq⟩ := tendsto_taylor
  set p := fun θ => ((θ - sin θ) / θ ^ 3 - 1 / 6) / θ ^ 2 with hpdef
  set q := fun θ => ((1 - cos θ) / θ ^ 2 - 1 / 2) / θ ^ 2 with hqdef
  have h0 : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun θ : ℝ => θ ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using h0.pow 2
  have hP : Tendsto (fun θ => 1 / 6 + θ ^ 2 * p θ) (𝓝[>] 0) (𝓝 (1 / 6)) := by
    simpa using (hu.mul hp).const_add (1 / 6 : ℝ)
  have hQ : Tendsto (fun θ => 1 / 2 + θ ^ 2 * q θ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa using (hu.mul hq).const_add (1 / 2 : ℝ)
  have hN : Tendsto (fun θ => 3 * p θ - 3 / 2 * q θ
      + θ ^ 2 * (9 * p θ ^ 2 - 3 * q θ ^ 2 - 2 * θ ^ 2 * q θ ^ 3)) (𝓝[>] 0) (𝓝 (3 / 80)) := by
    have h := ((hp.const_mul 3).sub (hq.const_mul (3 / 2))).add (hu.mul
      ((((hp.pow 2).const_mul 9).sub ((hq.pow 2).const_mul 3)).sub
        ((hu.const_mul 2).mul (hq.pow 3))))
    convert h using 2
    norm_num
  have hD : Tendsto (fun θ => 2 * (1 / 2 + θ ^ 2 * q θ) ^ 3
      * (6 * (1 / 6 + θ ^ 2 * p θ)) ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 (1 / 4)) := by
    have h := ((hQ.pow 3).const_mul 2).mul
      ((hP.const_mul 6).rpow_const (p := (2 / 3 : ℝ)) (Or.inr (by norm_num)))
    convert h using 2
    rw [show (6 : ℝ) * (1 / 6) = 1 by norm_num, one_rpow]
    norm_num
  have h := hN.div hD (by norm_num)
  rw [show (3 / 80 : ℝ) / (1 / 4) = 3 / 20 by norm_num] at h
  refine h.congr' ?_
  have hmem : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hPpos : ∀ᶠ θ in 𝓝[>] 0, 0 < 1 / 6 + θ ^ 2 * p θ :=
    hP.eventually_const_lt (by norm_num)
  have hQpos : ∀ᶠ θ in 𝓝[>] 0, 0 < 1 / 2 + θ ^ 2 * q θ :=
    hQ.eventually_const_lt (by norm_num)
  filter_upwards [hmem, hPpos, hQpos] with θ hθ hPθ hQθ
  have hθ0 := hθ.1.ne'
  have eS : θ - sin θ = θ ^ 3 * (1 / 6 + θ ^ 2 * p θ) := by
    simp only [hpdef]
    field_simp
    ring
  have eC : 1 - cos θ = θ ^ 2 * (1 / 2 + θ ^ 2 * q θ) := by
    simp only [hqdef]
    field_simp
    ring
  have er : (6 * (θ - sin θ)) ^ (2 / 3 : ℝ)
      = θ ^ 2 * (6 * (1 / 6 + θ ^ 2 * p θ)) ^ (2 / 3 : ℝ) := by
    have e3 : (θ ^ 3) ^ (2 / 3 : ℝ) = θ ^ 2 := by
      rw [← rpow_natCast θ 3, ← rpow_mul hθ.1.le,
        show ((3 : ℕ) : ℝ) * (2 / 3) = (2 : ℕ) by norm_num, rpow_natCast]
    rw [eS, mul_left_comm, mul_rpow (pow_nonneg hθ.1.le 3) (by positivity), e3]
  have hR : (6 * (1 / 6 + θ ^ 2 * p θ)) ^ (2 / 3 : ℝ) ≠ 0 :=
    (rpow_pos_of_pos (by positivity) _).ne'
  simp only [Pi.div_apply]
  rw [collapseDensityRatio, er, eS, eC]
  generalize (6 * (1 / 6 + θ ^ 2 * p θ)) ^ (2 / 3 : ℝ) = R at hR ⊢
  generalize p θ = P at hPθ ⊢
  generalize q θ = Q at hQθ ⊢
  have hQ3 : 2 * (1 / 2 + θ ^ 2 * Q) ^ 3 ≠ 0 := (mul_pos two_pos (pow_pos hQθ 3)).ne'
  have key : 9 * (θ ^ 3 * (1 / 6 + θ ^ 2 * P)) ^ 2 / (2 * (θ ^ 2 * (1 / 2 + θ ^ 2 * Q)) ^ 3) - 1
      = θ ^ 2 * (3 * P - 3 / 2 * Q + θ ^ 2 * (9 * P ^ 2 - 3 * Q ^ 2 - 2 * θ ^ 2 * Q ^ 3))
        / (2 * (1 / 2 + θ ^ 2 * Q) ^ 3) := by
    have e1 : 9 * (θ ^ 3 * (1 / 6 + θ ^ 2 * P)) ^ 2 / (2 * (θ ^ 2 * (1 / 2 + θ ^ 2 * Q)) ^ 3)
        = 9 * (1 / 6 + θ ^ 2 * P) ^ 2 / (2 * (1 / 2 + θ ^ 2 * Q) ^ 3) := by
      rw [show 9 * (θ ^ 3 * (1 / 6 + θ ^ 2 * P)) ^ 2
          = θ ^ 6 * (9 * (1 / 6 + θ ^ 2 * P) ^ 2) by ring,
        show 2 * (θ ^ 2 * (1 / 2 + θ ^ 2 * Q)) ^ 3
          = θ ^ 6 * (2 * (1 / 2 + θ ^ 2 * Q) ^ 3) by ring,
        mul_div_mul_left _ _ (pow_ne_zero 6 hθ0)]
    rw [e1, div_sub_one hQ3]
    congr 1
    ring
  rw [key, div_div, show 2 * (1 / 2 + θ ^ 2 * Q) ^ 3 * (θ ^ 2 * R)
      = θ ^ 2 * (2 * (1 / 2 + θ ^ 2 * Q) ^ 3 * R) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hθ0)]

/-! ### The linear theory extrapolated to the collapse -/

/-- **The linearly extrapolated contrast at collapse**: if the growing mode `δ = A (x⁰)^(2/3)`
agrees with the exact contrast at early times, then at the time of collapse, `θ = 2π`, it has the
value `(3/20) (12π)^(2/3)`. -/
theorem linear_extrapolation_at_collapse (hC : 0 < C)
    (h : Tendsto (fun θ => (collapseDensityRatio θ - 1) / (A * cycloidTime C θ ^ (2 / 3 : ℝ)))
      (𝓝[>] 0) (𝓝 1)) :
    A * cycloidTime C (2 * π) ^ (2 / 3 : ℝ) = 3 / 20 * (12 * π) ^ (2 / 3 : ℝ) := by
  have hA : A ≠ 0 := fun hA => by
    simp only [hA, zero_mul, div_zero] at h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)
  set B := (12 / C) ^ (2 / 3 : ℝ) with hB
  have hB0 : 0 < B := rpow_pos_of_pos (div_pos (by norm_num) hC) _
  -- the same quotient has a second limit
  have h2 : Tendsto (fun θ => (collapseDensityRatio θ - 1) / (A * cycloidTime C θ ^ (2 / 3 : ℝ)))
      (𝓝[>] 0) (𝓝 (3 / 20 * B / A)) := by
    refine ((tendsto_collapseDensityRatio_sub_one_div.mul_const B).div_const A).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * π by positivity)] with θ hθ
    have hs : 0 ≤ θ - sin θ := sub_nonneg.2 (sin_le hθ.1.le)
    have hx : 0 ≤ cycloidTime C θ := mul_nonneg (half_pos hC).le hs
    have e : (6 * (θ - sin θ)) ^ (2 / 3 : ℝ) = cycloidTime C θ ^ (2 / 3 : ℝ) * B := by
      rw [hB, ← mul_rpow hx (div_nonneg (by norm_num) hC.le), cycloidTime]
      congr 1
      have := hC.ne'
      field_simp
      ring
    rw [e, div_mul_eq_mul_div, mul_div_mul_right _ _ hB0.ne', div_div, mul_comm A]
  have h3 := tendsto_nhds_unique h h2
  rw [eq_div_iff hA, one_mul] at h3
  have e : B * cycloidTime C (2 * π) ^ (2 / 3 : ℝ) = (12 * π) ^ (2 / 3 : ℝ) := by
    have hx : 0 ≤ cycloidTime C (2 * π) := by
      rw [cycloidTime, sin_two_pi, sub_zero]
      positivity
    rw [hB, ← mul_rpow (div_nonneg (by norm_num) hC.le) hx, cycloidTime, sin_two_pi, sub_zero]
    congr 1
    have := hC.ne'
    field_simp
  rw [h3, mul_assoc, e]

/-- There is such a growing mode. -/
theorem exists_linear_mode (hC : 0 < C) :
    ∃ A, Tendsto (fun θ => (collapseDensityRatio θ - 1) / (A * cycloidTime C θ ^ (2 / 3 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  set B := (12 / C) ^ (2 / 3 : ℝ) with hB
  have hB0 : 0 < B := rpow_pos_of_pos (div_pos (by norm_num) hC) _
  refine ⟨3 / 20 * B, ?_⟩
  have h := tendsto_collapseDensityRatio_sub_one_div.div_const (3 / 20 : ℝ)
  rw [div_self (by norm_num)] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * π by positivity)] with θ hθ
  have hs : 0 ≤ θ - sin θ := sub_nonneg.2 (sin_le hθ.1.le)
  have hx : 0 ≤ cycloidTime C θ := mul_nonneg (half_pos hC).le hs
  have e : (6 * (θ - sin θ)) ^ (2 / 3 : ℝ) = cycloidTime C θ ^ (2 / 3 : ℝ) * B := by
    rw [hB, ← mul_rpow hx (div_nonneg (by norm_num) hC.le), cycloidTime]
    congr 1
    have := hC.ne'
    field_simp
    ring
  rw [e, div_div, mul_right_comm (3 / 20) B, mul_comm (cycloidTime C θ ^ (2 / 3 : ℝ) * B),
    mul_assoc]

theorem linear_extrapolation_bounds :
    1686 / 1000 < 3 / 20 * (12 * π) ^ (2 / 3 : ℝ) ∧
      3 / 20 * (12 * π) ^ (2 / 3 : ℝ) < 1687 / 1000 := by
  have h1 : (31415 / 10000 : ℝ) < π := lt_of_eq_of_lt (by norm_num) pi_gt_d4
  have h2 : π < (31416 / 10000 : ℝ) := lt_of_lt_of_eq pi_lt_d4 (by norm_num)
  have h0 : 0 ≤ 12 * π := by positivity
  have e : (3 / 20 * (12 * π) ^ (2 / 3 : ℝ)) ^ 3 = 27 / 8000 * (144 * π ^ 2) := by
    rw [mul_pow, ← rpow_natCast ((12 * π) ^ (2 / 3 : ℝ)) 3, ← rpow_mul h0,
      show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]
    ring
  have h3 := pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero
  have h4 := pow_lt_pow_left₀ h2 pi_pos.le two_ne_zero
  have hpos : 0 ≤ 3 / 20 * (12 * π) ^ (2 / 3 : ℝ) := by positivity
  constructor
  · refine (pow_lt_pow_iff_left₀ (by norm_num) hpos three_ne_zero).1 ?_
    rw [e]
    linarith
  · refine (pow_lt_pow_iff_left₀ hpos (by norm_num) three_ne_zero).1 ?_
    rw [e]
    linarith

end PhysicsMath.Astrophysics.StructureFormation
