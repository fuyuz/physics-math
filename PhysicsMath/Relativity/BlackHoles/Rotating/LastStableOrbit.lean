module

public import Mathlib.Analysis.Convex.Deriv
public import PhysicsMath.Relativity.BlackHoles.Rotating.CircularOrbits

/-!
# The last stable circular orbit around a rotating black hole

A circular orbit is stable against radial perturbations exactly if
`r² - 6 M r + 8 a √(M r) - 3 a² > 0`. The **last stable orbit** is `6 M` for `a = 0`, `M` for
`a = M`, `9 M` for `a = -M`, and it decreases with `a`. On the way there a body radiates
`1 - √(8/9) = 5.7 %` of its energy for `a = 0` and `1 - 1/√3 = 42.3 %` for `a = M`. As in
`CircularOrbits.lean`, `a > 0` is the orbit in the sense of the rotation and `a < 0` against it.

## Physical assumptions
- Free fall follows geodesics. That a body slowly spirals from circle to circle down to the last
  stable one, so that the difference of the energies is radiated, is an input (an approximation for
  a small body, whose own gravity is neglected otherwise).

## Main definitions
- `kerrMarginal`

## Main results
- `deriv_deriv_kerrRadialPotential_circular`
- `kerrMarginal_existsUnique`, `kerrMarginal_antitone`
- `kerrCircularEnergy_sq_of_marginal`, `kerrCircularEnergy_marginal_zero`,
  `tendsto_kerrCircularEnergy_extremal`

## Not covered
The stability against perturbations out of the equatorial plane.

## References
- J. M. Bardeen, W. H. Press, S. A. Teukolsky, *Rotating Black Holes: Locally Nonrotating Frames,
  Energy Extraction, and Scalar Synchrotron Radiation*, Astrophys. J. 178, 347 (1972),
  doi 10.1086/151796
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

variable {M a r : ℝ}

/-! ### Stability -/

/-- `r² - 6 M r + 8 a √(M r) - 3 a²`; it vanishes at the last stable circular orbit. -/
noncomputable def kerrMarginal (M a r : ℝ) : ℝ :=
  r ^ 2 - 6 * M * r + 8 * a * √M * √r - 3 * a ^ 2

private theorem hasDerivAt_kerrRadialPotential (M a E L η : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (kerrRadialPotential M a E L η)
      (-(2 * M * η) / s ^ 2 - 2 * (a ^ 2 * (E ^ 2 - η) - L ^ 2) / s ^ 3
        - 6 * M * (L - a * E) ^ 2 / s ^ 4) s := by
  have h : ∀ (c : ℝ) (n : ℕ), HasDerivAt (fun t : ℝ => c / t ^ n)
      (-(c * (n * s ^ (n - 1))) / (s ^ n) ^ 2) s := fun c n => by
    refine ((hasDerivAt_const s c).fun_div (hasDerivAt_pow n s)
      (pow_ne_zero n hs)).congr_deriv ?_
    ring
  have h1 := h (2 * M * η) 1
  simp only [pow_one] at h1
  refine (((h1.const_add (E ^ 2 - η)).fun_add (h (a ^ 2 * (E ^ 2 - η) - L ^ 2) 2)).fun_add
    (h (2 * M * (L - a * E) ^ 2) 3)).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- **The circular orbit is a double zero of the radial equation, and the second derivative is
`-2 M (r² - 6 M r + 8 a √(M r) - 3 a²)/(r⁵ Z)`.** So radial perturbations are stable exactly for
`r² - 6 M r + 8 a √(M r) - 3 a² > 0`. -/
theorem deriv_deriv_kerrRadialPotential_circular (hM : 0 ≤ M) (hr : 0 < r)
    (hZ : 0 < kerrCircularZ M a r) :
    let V := kerrRadialPotential M a (kerrCircularEnergy M a r)
      (kerrCircularAngularMomentum M a r) 1
    V r = 0 ∧ deriv V r = 0
      ∧ deriv (deriv V) r = -(2 * M * kerrMarginal M a r) / (r ^ 5 * kerrCircularZ M a r) := by
  intro V
  obtain ⟨m, q, hm, hq, hMm, hrq⟩ := exists_kerr_sqrts hM hr
  have hsM : √M = m := by rw [hMm, Real.sqrt_sq hm]
  have hsr : √r = q := by rw [hrq, Real.sqrt_sq hq.le]
  set z := √(kerrCircularZ M a r) with hz
  have hz0 : z ≠ 0 := (Real.sqrt_pos.2 hZ).ne'
  have hZz : kerrCircularZ M a r = z ^ 2 := (Real.sq_sqrt hZ.le).symm
  have hz2 : z ^ 2 = (q ^ 3 - 3 * m ^ 2 * q + 2 * a * m) / q ^ 3 := by
    rw [← hZz, kerrCircularZ, hsM, hsr, hMm, hrq]
    field_simp
  have hN : q ^ 3 - 3 * m ^ 2 * q + 2 * a * m ≠ 0 := fun h => by
    rw [h, zero_div] at hz2
    exact hz0 (pow_eq_zero_iff two_ne_zero |>.1 hz2)
  have hE : kerrCircularEnergy M a r = (q ^ 3 - 2 * m ^ 2 * q + a * m) / (q ^ 3 * z) := by
    rw [kerrCircularEnergy, ← hz, hsM, hsr, hMm, hrq]
    field_simp
  have hL : kerrCircularAngularMomentum M a r
      = m * (q ^ 4 - 2 * a * m * q + a ^ 2) / (q ^ 3 * z) := by
    rw [kerrCircularAngularMomentum, ← hz, hsM, hsr, hrq]
    ring
  have hV' : ∀ s : ℝ, s ≠ 0 → HasDerivAt V (-(2 * M * 1) / s ^ 2
      - 2 * (a ^ 2 * (kerrCircularEnergy M a r ^ 2 - 1)
        - kerrCircularAngularMomentum M a r ^ 2) / s ^ 3
      - 6 * M * (kerrCircularAngularMomentum M a r - a * kerrCircularEnergy M a r) ^ 2
        / s ^ 4) s := fun s hs => hasDerivAt_kerrRadialPotential M a _ _ 1 hs
  refine ⟨?_, ?_, ?_⟩
  · simp only [V, kerrRadialPotential, hE, hL]
    rw [hMm, hrq]
    field_simp
    rw [hz2]
    field_simp
    ring
  · rw [(hV' r hr.ne').deriv, hE, hL]
    rw [hMm, hrq]
    field_simp
    rw [hz2]
    field_simp
    ring
  · have hdd : deriv V =ᶠ[𝓝 r] fun s => -(2 * M * 1) / s ^ 2
        - 2 * (a ^ 2 * (kerrCircularEnergy M a r ^ 2 - 1)
          - kerrCircularAngularMomentum M a r ^ 2) / s ^ 3
        - 6 * M * (kerrCircularAngularMomentum M a r - a * kerrCircularEnergy M a r) ^ 2
          / s ^ 4 :=
      (eventually_ne_nhds hr.ne').mono fun s hs => (hV' s hs).deriv
    have h : ∀ (c : ℝ) (n : ℕ), HasDerivAt (fun t : ℝ => c / t ^ n)
        (-(c * (n * r ^ (n - 1))) / (r ^ n) ^ 2) r := fun c n => by
      refine ((hasDerivAt_const r c).fun_div (hasDerivAt_pow n r)
        (pow_ne_zero n hr.ne')).congr_deriv ?_
      ring
    rw [hdd.deriv_eq, (((h _ 2).fun_sub (h _ 3)).fun_sub (h _ 4)).deriv, kerrMarginal, hZz, hE,
      hL, hsM, hsr]
    push_cast
    rw [hMm, hrq]
    field_simp
    rw [hz2]
    field_simp
    ring

private theorem hasDerivAt_marginal (M a q : ℝ) :
    HasDerivAt (fun q : ℝ => q ^ 4 - 6 * M * q ^ 2 + 8 * a * √M * q - 3 * a ^ 2)
      (4 * q ^ 3 - 12 * M * q + 8 * a * √M) q := by
  refine ((((hasDerivAt_pow 4 q).fun_sub ((hasDerivAt_pow 2 q).const_mul (6 * M))).fun_add
    ((hasDerivAt_id' q).const_mul (8 * a * √M))).sub_const (3 * a ^ 2)).congr_deriv ?_
  push_cast
  ring

private theorem kerrMarginal_eq (hr : 0 ≤ r) :
    kerrMarginal M a r = √r ^ 4 - 6 * M * √r ^ 2 + 8 * a * √M * √r - 3 * a ^ 2 := by
  have h4 : √r ^ 4 = r ^ 2 := by
    rw [show √r ^ 4 = (√r ^ 2) ^ 2 by ring, Real.sq_sqrt hr]
  rw [kerrMarginal, h4, Real.sq_sqrt hr]

/-- For every `-M ≤ a ≤ M` there is a last stable orbit between `M` and `9M`. -/
theorem kerrMarginal_exists (hM : 0 < M) (ha : |a| ≤ M) :
    ∃ r ∈ Icc M (9 * M), kerrMarginal M a r = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  have hm : √M ^ 2 = M := Real.sq_sqrt hM.le
  have h9 : √(9 * M) = 3 * √M := by
    rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlo : kerrMarginal M a M ≤ 0 := by
    have e : kerrMarginal M a M = -((M - a) * (5 * M - 3 * a)) := by
      rw [kerrMarginal]
      linear_combination 8 * a * hm
    rw [e, neg_nonpos]
    exact mul_nonneg (by linarith) (by linarith)
  have hhi : 0 ≤ kerrMarginal M a (9 * M) := by
    have e : kerrMarginal M a (9 * M) = 3 * ((a + M) * (9 * M - a)) := by
      rw [kerrMarginal, h9]
      linear_combination 24 * a * hm
    rw [e]
    exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have hc : Continuous (kerrMarginal M a) := by
    unfold kerrMarginal
    fun_prop
  exact intermediate_value_Icc (by linarith) hc.continuousOn ⟨hlo, hhi⟩

private theorem strictConvexOn_marginal (hM : 0 < M) (a : ℝ) :
    StrictConvexOn ℝ (Ici √M)
      (fun q : ℝ => q ^ 4 - 6 * M * q ^ 2 + 8 * a * √M * q - 3 * a ^ 2) := by
  have hm : √M ^ 2 = M := Real.sq_sqrt hM.le
  have hm0 : 0 < √M := Real.sqrt_pos.2 hM
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _)
    (fun q _ => (hasDerivAt_marginal M a q).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro p hp q _ hpq
  rw [(hasDerivAt_marginal M a p).deriv, (hasDerivAt_marginal M a q).deriv]
  have hp' : √M < p := hp
  have h3 : 3 * M < q ^ 2 + q * p + p ^ 2 := by
    have h1 : M < p ^ 2 := by nlinarith
    have h2 : M < q ^ 2 := by nlinarith
    nlinarith
  nlinarith [mul_pos (sub_pos.2 hpq) (sub_pos.2 h3)]

private theorem marginal_sqrt_neg (hM : 0 < M) (ha : a < M) :
    √M ^ 4 - 6 * M * √M ^ 2 + 8 * a * √M * √M - 3 * a ^ 2 < 0 := by
  have hm : √M ^ 2 = M := Real.sq_sqrt hM.le
  have e : √M ^ 4 - 6 * M * √M ^ 2 + 8 * a * √M * √M - 3 * a ^ 2
      = -((M - a) * (5 * M - 3 * a)) := by
    linear_combination (√M ^ 2 + M - 6 * M + 8 * a) * hm
  rw [e, neg_neg_iff_pos]
  exact mul_pos (by linarith) (by linarith)

/-- There is only one root of `r² - 6 M r + 8 a √(M r) - 3 a²` at `r ≥ M`. -/
theorem kerrMarginal_unique (hM : 0 < M) (ha : |a| ≤ M) {r₁ r₂ : ℝ} (h₁ : M ≤ r₁)
    (h₂ : M ≤ r₂) (e₁ : kerrMarginal M a r₁ = 0) (e₂ : kerrMarginal M a r₂ = 0) : r₁ = r₂ := by
  obtain ⟨-, haM⟩ := abs_le.1 ha
  have hm : √M ^ 2 = M := Real.sq_sqrt hM.le
  have hm0 : 0 < √M := Real.sqrt_pos.2 hM
  rcases haM.eq_or_lt with haM' | haM'
  · have key : ∀ r, M ≤ r → kerrMarginal M a r = 0 → r = M := fun r hr e => by
      rw [kerrMarginal_eq (hM.le.trans hr), haM'] at e
      have hq : √r ^ 4 - 6 * M * √r ^ 2 + 8 * M * √M * √r - 3 * M ^ 2
          = (√r - √M) ^ 3 * (√r + 3 * √M) := by
        linear_combination (6 * √r ^ 2 - 8 * √M * √r + 3 * (M + √M ^ 2)) * hm
      rw [hq, mul_eq_zero] at e
      rcases e with e | e
      · have h := sub_eq_zero.1 (pow_eq_zero_iff three_ne_zero |>.1 e)
        rw [← Real.sq_sqrt (hM.le.trans hr), h, hm]
      · exact absurd e (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg r) (by positivity)).ne'
    rw [key r₁ h₁ e₁, key r₂ h₂ e₂]
  · set G := fun q : ℝ => q ^ 4 - 6 * M * q ^ 2 + 8 * a * √M * q - 3 * a ^ 2 with hG
    have hlo : G √M < 0 := marginal_sqrt_neg hM haM'
    have hconv : StrictConvexOn ℝ (Ici √M) G := strictConvexOn_marginal hM a
    have key : ∀ p q : ℝ, √M ≤ p → p < q → G p = 0 → G q = 0 → False :=
      fun p q hp hpq ep eq => by
        have hp' : √M < p := hp.lt_of_ne fun h => by
          rw [h] at hlo
          linarith
        have := hconv.lt_on_openSegment (x := √M) (y := q) self_mem_Ici
          (hp.trans hpq.le) (hp'.trans hpq).ne (z := p)
          (by rw [openSegment_eq_Ioo (hp'.trans hpq)]; exact ⟨hp', hpq⟩)
        rw [ep, eq, max_eq_right hlo.le] at this
        exact lt_irrefl _ this
    have hq : ∀ r, M ≤ r → kerrMarginal M a r = 0 → √M ≤ √r ∧ G √r = 0 := fun r hr e =>
      ⟨Real.sqrt_le_sqrt hr, by rwa [kerrMarginal_eq (hM.le.trans hr)] at e⟩
    obtain ⟨hq₁, g₁⟩ := hq r₁ h₁ e₁
    obtain ⟨hq₂, g₂⟩ := hq r₂ h₂ e₂
    have h : √r₁ = √r₂ := by
      rcases lt_trichotomy √r₁ √r₂ with h | h | h
      · exact (key _ _ hq₁ h g₁ g₂).elim
      · exact h
      · exact (key _ _ hq₂ h g₂ g₁).elim
    rw [← Real.sq_sqrt (hM.le.trans h₁), h, Real.sq_sqrt (hM.le.trans h₂)]

/-- **The last stable orbit is unique**: for `|a| ≤ M` exactly one `r ≥ M` with `r ≤ 9M` solves
`r² - 6 M r + 8 a √(M r) - 3 a² = 0`. -/
theorem kerrMarginal_existsUnique (hM : 0 < M) (ha : |a| ≤ M) :
    ∃! r, r ∈ Icc M (9 * M) ∧ kerrMarginal M a r = 0 := by
  obtain ⟨r, hr, e⟩ := kerrMarginal_exists hM ha
  exact ⟨r, ⟨hr, e⟩, fun s hs => kerrMarginal_unique hM ha hs.1.1 hr.1 hs.2 e⟩

/-- `6M` without rotation, `M` for `a = M` and `9M` for the orbits against the rotation of an
extremal hole. -/
theorem kerrMarginal_special (hM : 0 ≤ M) :
    kerrMarginal M 0 (6 * M) = 0 ∧ kerrMarginal M M M = 0
      ∧ kerrMarginal M (-M) (9 * M) = 0 := by
  have hm : √M ^ 2 = M := Real.sq_sqrt hM
  have h9 : √(9 * M) = 3 * √M := by
    rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨by rw [kerrMarginal]; ring, ?_, ?_⟩
  · rw [kerrMarginal]
    linear_combination 8 * M * hm
  · rw [kerrMarginal, h9]
    linear_combination -24 * M * hm

/-- **The last stable orbit moves inwards with growing `a`**: if `r_i ≥ M` solve the equation for
`a_i` and `a_1 < a_2 ≤ M`, then `r_2 < r_1`. -/
theorem kerrMarginal_antitone (hM : 0 < M) {a₁ a₂ r₁ r₂ : ℝ} (ha : a₁ < a₂) (ha₂ : a₂ ≤ M)
    (h₁ : M ≤ r₁) (e₁ : kerrMarginal M a₁ r₁ = 0) (e₂ : kerrMarginal M a₂ r₂ = 0) :
    r₂ < r₁ := by
  have hr₁ : 0 < r₁ := hM.trans_le h₁
  have hm : √M ^ 2 = M := Real.sq_sqrt hM.le
  have hm0 : 0 < √M := Real.sqrt_pos.2 hM
  by_contra hn
  rw [not_lt] at hn
  set q₁ := √r₁ with hq₁
  have hq : √M ≤ q₁ := Real.sqrt_le_sqrt h₁
  have hq0 : 0 < q₁ := hm0.trans_le hq
  have hr1q : r₁ = q₁ ^ 2 := (Real.sq_sqrt hr₁.le).symm
  -- by convexity the derivative at the root is not negative
  have hZ' : 0 ≤ q₁ ^ 3 - 3 * M * q₁ + 2 * a₁ * √M := by
    have haM : a₁ < M := ha.trans_le ha₂
    have hlo := marginal_sqrt_neg hM haM
    have e : q₁ ^ 4 - 6 * M * q₁ ^ 2 + 8 * a₁ * √M * q₁ - 3 * a₁ ^ 2 = 0 := by
      rw [← e₁, kerrMarginal_eq hr₁.le]
    have hlt : √M < q₁ := hq.lt_of_ne fun h => by
      rw [h] at hlo
      rw [h] at e
      exact hlo.ne e
    have hs := (strictConvexOn_marginal hM a₁).convexOn.slope_le_of_hasDerivAt self_mem_Ici
      hq hlt (hasDerivAt_marginal M a₁ q₁)
    rw [slope_def_field, e, zero_sub] at hs
    have := (div_pos (neg_pos.2 hlo) (sub_pos.2 hlt)).trans_le hs
    linarith
  -- at `r₁` the function for `a₂` is positive
  have hpos : 0 < q₁ ^ 4 - 6 * M * q₁ ^ 2 + 8 * a₂ * √M * q₁ - 3 * a₂ ^ 2 := by
    rw [kerrMarginal_eq hr₁.le, ← hq₁] at e₁
    have hmq : M ≤ √M * q₁ := by
      calc M = √M * √M := by rw [← sq, hm]
        _ ≤ √M * q₁ := mul_le_mul_of_nonneg_left hq hm0.le
    have h : 0 < 8 * (√M * q₁) - 3 * (a₂ + a₁) := by linarith
    have := mul_pos (sub_pos.2 ha) h
    linear_combination this + (-1) * e₁
  have hmono : MonotoneOn
      (fun q : ℝ => q ^ 4 - 6 * M * q ^ 2 + 8 * a₂ * √M * q - 3 * a₂ ^ 2) (Ici q₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun q _ => (hasDerivAt_marginal M a₂ q).continuousAt.continuousWithinAt)
      (fun q _ => (hasDerivAt_marginal M a₂ q).hasDerivWithinAt) fun q hq' => ?_
    rw [interior_Ici] at hq'
    have h : q₁ < q := hq'
    have h1 : M ≤ q₁ ^ 2 := hr1q ▸ h₁
    have h2 : 0 ≤ (q - q₁) * (q ^ 2 + q * q₁ + q₁ ^ 2 - 3 * M) :=
      mul_nonneg (sub_nonneg.2 h.le) (by nlinarith [mul_le_mul h.le h.le hq0.le (hq0.trans h).le])
    have h3 := mul_le_mul_of_nonneg_right ha.le hm0.le
    linear_combination 4 * h2 + 4 * hZ' + 8 * h3
  have hle := hmono self_mem_Ici (Real.sqrt_le_sqrt hn) (Real.sqrt_le_sqrt hn)
  rw [kerrMarginal_eq (hr₁.le.trans hn)] at e₂
  simp only at hle
  rw [e₂] at hle
  linarith

/-- **The energy at the last stable orbit** is `E² = 1 - 2M/(3r)`. -/
theorem kerrCircularEnergy_sq_of_marginal (hM : 0 ≤ M) (hr : 0 < r)
    (hZ : 0 < kerrCircularZ M a r) (h : kerrMarginal M a r = 0) :
    kerrCircularEnergy M a r ^ 2 = 1 - 2 * M / (3 * r) := by
  obtain ⟨m, q, hm, hq, hMm, hrq⟩ := exists_kerr_sqrts hM hr
  have hsM : √M = m := by rw [hMm, Real.sqrt_sq hm]
  have hsr : √r = q := by rw [hrq, Real.sqrt_sq hq.le]
  have hZ' : kerrCircularZ M a r = (q ^ 3 - 3 * m ^ 2 * q + 2 * a * m) / q ^ 3 := by
    rw [kerrCircularZ, hsM, hsr]
    simp only [hMm, hrq]
    field_simp
  have hN : q ^ 3 - 3 * m ^ 2 * q + 2 * a * m ≠ 0 := fun h0 => by
    rw [hZ', h0, zero_div] at hZ
    exact lt_irrefl _ hZ
  rw [kerrMarginal, hsM, hsr, hrq, hMm] at h
  rw [kerrCircularEnergy, div_pow, Real.sq_sqrt hZ.le, div_eq_iff hZ.ne', hZ', hsM, hsr, hMm,
    hrq]
  field_simp
  linear_combination (-m ^ 2) * h

/-- Without rotation `E = √(8/9)` at the last stable orbit `6M`: `5.7 %` are radiated. -/
theorem kerrCircularEnergy_marginal_zero (hM : 0 < M) :
    kerrCircularEnergy M 0 (6 * M) = √(8 / 9) := by
  have h6 : (0 : ℝ) < 6 * M := by positivity
  have hZ : kerrCircularZ M 0 (6 * M) = 1 / 2 := by
    rw [kerrCircularZ]
    field_simp
    ring
  have h := kerrCircularEnergy_sq_of_marginal hM.le h6 (hZ ▸ one_half_pos)
    (kerrMarginal_special hM.le).1
  have h0 : 0 ≤ kerrCircularEnergy M 0 (6 * M) := by
    refine div_nonneg ?_ (Real.sqrt_nonneg _)
    have e : 1 - 2 * M / (6 * M) = 2 / 3 := by
      field_simp
      ring
    rw [e, zero_mul, zero_div, add_zero]
    norm_num
  have e : 1 - 2 * M / (3 * (6 * M)) = 8 / 9 := by
    field_simp
    ring
  rw [← e, ← h, Real.sqrt_sq h0]

/-- **For an extremal hole `42.3 %` are radiated**: along the circular orbits in the sense of the
rotation the energy tends to `1/√3` at the last stable orbit `r = M`. -/
theorem tendsto_kerrCircularEnergy_extremal (hM : 0 < M) :
    Tendsto (kerrCircularEnergy M M) (𝓝[>] M) (𝓝 (1 / √3)) := by
  have hm : √M ^ 2 = M := Real.sq_sqrt hM.le
  have hm0 : 0 < √M := Real.sqrt_pos.2 hM
  -- in terms of `t = √(r/M)` the common factor `t - 1` cancels
  set F : ℝ → ℝ := fun t => (t ^ 2 + t - 1) / (t * √t * √t * √(t + 2) / √t) with hF
  set G : ℝ → ℝ := fun t => (t ^ 2 + t - 1) / (√(t ^ 3) * √(t + 2)) with hG
  have hGc : ContinuousAt G 1 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (by norm_num)).ne'
  have hG1 : G 1 = 1 / √3 := by
    norm_num [hG]
  have ht : Tendsto (fun r => √r / √M) (𝓝[>] M) (𝓝 1) := by
    have h : Tendsto (fun r => √r / √M) (𝓝 M) (𝓝 (√M / √M)) :=
      (Real.continuous_sqrt.div_const _).tendsto M
    rw [div_self hm0.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  rw [← hG1]
  refine (hGc.tendsto.comp ht).congr' (eventually_mem_nhdsWithin.mono fun r hr => ?_)
  have hr' : M < r := hr
  have hr0 : 0 < r := hM.trans hr'
  set t := √r / √M with ht'
  have ht1 : 1 < t := (one_lt_div hm0).2 (Real.sqrt_lt_sqrt hM.le hr')
  have ht0 : 0 < t := one_pos.trans ht1
  have hsr : √r = t * √M := (div_mul_cancel₀ _ hm0.ne').symm
  have hrt : r = t ^ 2 * √M ^ 2 := by
    rw [← mul_pow, ← hsr, Real.sq_sqrt hr0.le]
  clear_value t
  have hZ : kerrCircularZ M M r = (t - 1) ^ 2 * (t + 2) / t ^ 3 := by
    rw [kerrCircularZ, hsr, hrt]
    conv_lhs => rw [← hm]
    rw [Real.sqrt_sq hm0.le]
    field_simp
    ring
  have hsZ : √(kerrCircularZ M M r) = (t - 1) * √(t + 2) / √(t ^ 3) := by
    rw [hZ, Real.sqrt_div' _ (pow_nonneg ht0.le 3), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sub_pos.2 ht1).le]
  have hnum : 1 - 2 * M / r + M * √M / (r * √r) = (t - 1) * (t ^ 2 + t - 1) / t ^ 3 := by
    rw [hsr, hrt]
    conv_lhs => rw [← hm]
    rw [Real.sqrt_sq hm0.le]
    field_simp
    ring
  have h3 : √(t ^ 3) ^ 2 = t ^ 3 := Real.sq_sqrt (pow_nonneg ht0.le 3)
  have h30 : √(t ^ 3) ≠ 0 := (Real.sqrt_pos.2 (pow_pos ht0 3)).ne'
  have h20 : √(t + 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have ht10 : t - 1 ≠ 0 := (sub_pos.2 ht1).ne'
  rw [Function.comp_apply, ← ht', kerrCircularEnergy, hsZ, hnum]
  simp only [hG]
  field_simp
  linear_combination -(t ^ 2 + t - 1) * h3

end PhysicsMath.Relativity.BlackHoles
