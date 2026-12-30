module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.ClassicalMechanics.RigidBodies.Rotation
public import PhysicsMath.Mathematics.LegendreGenerating

/-!
# Tides

A body of mass `m` at the distance `d` in the direction `n` acts on a small sphere that falls
freely towards it. Relative to the centre of the sphere the acceleration at `r` has the potential

`U(r) = -Gm (1/|dn - r| - 1/d - n·r/d²) = -(Gm/d³) (3(n·r)² - |r|²)/2 + O(|r|³/d⁴)`,

and the surface of an ocean around a rigid sphere of mass `M` and radius `a` is high on both sides.

## Physical assumptions
Newton's law of gravitation. Inputs and approximations: the sphere falls freely (relative to its
centre only the difference of the attraction acts), the ocean has no own gravity and covers a
rigid spherical body that does not turn, and it is at rest (the **equilibrium theory** of tides;
the real tides are waves driven by this force and are much more complicated).

## Main definitions
- `tidalPotential`, `quadrupoleTide`, `tideHeight`

## Main results
- `hasGradientAt_tidalPotential`: the acceleration relative to the centre is `-∇U`
- `abs_tidalPotential_sub_quadrupole_le`: the error of the quadrupole is at most `2Gm|r|³/d⁴` for
  `|r| ≤ d/2`
- `abs_equipotential_le`: the radius `a + η` with `η = (m/M)(a/d)³ a (3cos²θ - 1)/2` is an
  equipotential surface up to the second order
- `tendsto_height_of_equipotential`: every equipotential surface near the sphere has this height
  to first order
- `tide_range`: the difference of high and low tide is `(3/2)(m/M)(a/d)³ a`
- `moon_tide_range`, `sun_tide_range`: between `0.52` and `0.55` m, and between `0.24` and `0.25` m
-/

@[expose] public section

open Real Filter Topology PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.RigidBodies
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.ThreeBodies

/-- The potential, per mass, of the attraction of the body at `d n` relative to the centre of the
sphere. -/
noncomputable def tidalPotential (G m d : ℝ) (n r : Space) : ℝ :=
  -(G * m * (‖d • n - r‖⁻¹ - d⁻¹ - ⟪n, r⟫_ℝ / d ^ 2))

/-- Its leading term, the quadrupole `-(Gm/d³)(3(n·r)² - |r|²)/2`. -/
noncomputable def quadrupoleTide (G m d : ℝ) (n r : Space) : ℝ :=
  -(G * m / d ^ 3 * ((3 * ⟪n, r⟫_ℝ ^ 2 - ‖r‖ ^ 2) / 2))

variable {G m d : ℝ} {n r : Space}

/-- **The tidal acceleration**, the attraction `Gm(D - r)/|D - r|³` at `r` minus the attraction
`Gm D/|D|³` at the centre (`D = dn`), is minus the gradient of the tidal potential. -/
theorem hasGradientAt_tidalPotential (G m : ℝ) (hd : 0 < d) (hn : ‖n‖ = 1) (hr : d • n ≠ r) :
    HasGradientAt (tidalPotential G m d n)
      (-((G * m) • ((‖d • n - r‖ ^ 3)⁻¹ • (d • n - r) - (‖d • n‖ ^ 3)⁻¹ • (d • n)))) r := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : ‖d • n - r‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hr)
  have hsq : ‖d • n - r‖ ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have h1 := ((hasFDerivAt_id (𝕜 := ℝ) r).const_sub (d • n)).norm_sq
  have h2 := h1.sqrt hsq
  have h3 : HasFDerivAt (fun y : Space => ‖d • n - y‖)
      ((1 / (2 * √(‖d • n - r‖ ^ 2))) •
        (2 • (innerSL ℝ (d • n - r)).comp (-ContinuousLinearMap.id ℝ Space))) r :=
    h2.congr_of_eventuallyEq (Eventually.of_forall fun y => (sqrt_sq (norm_nonneg _)).symm)
  have h4 := (hasDerivAt_inv h0).comp_hasFDerivAt r h3
  have h5 := ((h4.sub_const d⁻¹).sub
    (((innerSL ℝ n).hasFDerivAt (x := r)).mul_const (d ^ 2)⁻¹)).const_mul (G * m)
  refine h5.fun_neg.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
  have hnd : ‖d • n‖ = d := by rw [norm_smul, hn, mul_one, norm_of_nonneg hd.le]
  simp only [neg_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_neg_left, inner_sub_left, real_inner_smul_left, inner_neg_right, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, sqrt_sq (norm_nonneg _), hnd]
  have := hd.ne'
  field_simp

/-- **The quadrupole approximation**: for `|r| ≤ d/2` the error is at most `2Gm|r|³/d⁴`. -/
theorem abs_tidalPotential_sub_quadrupole_le (hG : 0 ≤ G) (hm : 0 ≤ m) (hd : 0 < d)
    (hn : ‖n‖ = 1) (hr : ‖r‖ ≤ d / 2) :
    |tidalPotential G m d n r - quadrupoleTide G m d n r| ≤ 2 * (G * m) * ‖r‖ ^ 3 / d ^ 4 := by
  rcases eq_or_ne r 0 with h0 | h0
  · subst h0
    simp [tidalPotential, quadrupoleTide, norm_smul, hn, abs_of_pos hd]
  have hr0 : 0 < ‖r‖ := norm_pos_iff.2 h0
  set t := ‖r‖ / d with ht
  set x := ⟪n, r⟫_ℝ / ‖r‖ with hx
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ≤ 1 / 2 := by
    rw [ht, div_le_iff₀ hd]
    linarith
  have ht1 : |t| < 1 := by
    rw [abs_of_nonneg ht0]
    linarith
  have hx1 : |x| ≤ 1 := by
    rw [hx, abs_div, abs_norm, div_le_one hr0]
    simpa [hn] using abs_real_inner_le_norm n r
  have hdist : ‖d • n - r‖ = d * √(1 - 2 * x * t + t ^ 2) := by
    have h1 : ‖d • n - r‖ ^ 2 = d ^ 2 * (1 - 2 * x * t + t ^ 2) := by
      rw [norm_sub_sq_real, norm_smul, hn, mul_one, norm_of_nonneg hd.le, real_inner_smul_left,
        hx, ht]
      field_simp
    rw [← sqrt_sq (norm_nonneg (d • n - r)), h1, sqrt_mul (sq_nonneg d), sqrt_sq hd.le]
  have hs := hasSum_legendrePoly_mul_pow hx1 ht1
  have htail := (hasSum_nat_add_iff' 3).2 hs
  have hgeo : HasSum (fun l : ℕ => t ^ 3 * t ^ l) (t ^ 3 * (1 - t)⁻¹) :=
    (hasSum_geometric_of_lt_one ht0 (by linarith)).mul_left _
  have hb : ‖(√(1 - 2 * x * t + t ^ 2))⁻¹
      - ∑ l ∈ Finset.range 3, (legendrePoly l).eval x * t ^ l‖ ≤ t ^ 3 * (1 - t)⁻¹ := by
    rw [← htail.tsum_eq]
    refine tsum_of_norm_bounded hgeo fun l => ?_
    rw [norm_mul, norm_pow, norm_of_nonneg ht0, pow_add, mul_comm (t ^ 3)]
    exact mul_le_of_le_one_left (by positivity) (abs_eval_legendrePoly_le_one hx1 _)
  have hsum : ∑ l ∈ Finset.range 3, (legendrePoly l).eval x * t ^ l
      = 1 + x * t + (3 * x ^ 2 - 1) / 2 * t ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, legendrePoly_zero,
      eval_legendrePoly_one, eval_legendrePoly_two, Polynomial.eval_one]
    ring
  rw [hsum, norm_eq_abs] at hb
  have e : tidalPotential G m d n r - quadrupoleTide G m d n r
      = -(G * m / d) * ((√(1 - 2 * x * t + t ^ 2))⁻¹
        - (1 + x * t + (3 * x ^ 2 - 1) / 2 * t ^ 2)) := by
    rw [tidalPotential, quadrupoleTide, hdist, mul_inv]
    have e1 : ⟪n, r⟫_ℝ = x * ‖r‖ := by rw [hx, div_mul_cancel₀ _ hr0.ne']
    have e2 : ‖r‖ = t * d := by rw [ht, div_mul_cancel₀ _ hd.ne']
    rw [e1, e2]
    have := hd.ne'
    field_simp
    ring
  have h2 : t ^ 3 * (1 - t)⁻¹ ≤ 2 * t ^ 3 := by
    rw [mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 3)
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ G * m / d)]
  refine (mul_le_mul_of_nonneg_left (hb.trans h2) (by positivity)).trans_eq ?_
  rw [ht]
  field_simp

/-! ### The equilibrium tide -/

/-- The height `(m/M)(a/d)³ a (3(n·u)² - 1)/2` of the tide at the point `a u` of the surface. -/
noncomputable def tideHeight (m M a d : ℝ) (n u : Space) : ℝ :=
  m / M * (a / d) ^ 3 * a * ((3 * ⟪n, u⟫_ℝ ^ 2 - 1) / 2)

/-- The potential of the sphere of mass `M` together with the quadrupole of the tide. -/
noncomputable def oceanPotential (G M m d : ℝ) (n r : Space) : ℝ :=
  -(G * M / ‖r‖) + quadrupoleTide G m d n r

private theorem oceanPotential_radius {M a h : ℝ} {u : Space} (hM : M ≠ 0) (ha : 0 < a)
    (hu : ‖u‖ = 1) (hh : 0 < 1 + h) :
    oceanPotential G M m d n ((a * (1 + h)) • u)
      = -(G * M / a) * ((1 + h)⁻¹
        + m / M * (a / d) ^ 3 * ((3 * ⟪n, u⟫_ℝ ^ 2 - 1) / 2) * (1 + h) ^ 2) := by
  have hρ : 0 < a * (1 + h) := mul_pos ha hh
  rw [oceanPotential, quadrupoleTide, norm_smul, hu, mul_one, norm_of_nonneg hρ.le,
    real_inner_smul_right]
  have := hh.ne'
  have := ha.ne'
  rw [div_pow]
  field_simp
  ring

private theorem abs_legendre_two_le {u : Space} (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) :
    |(3 * ⟪n, u⟫_ℝ ^ 2 - 1) / 2| ≤ 1 := by
  have h : |⟪n, u⟫_ℝ| ≤ 1 := by simpa [hn, hu] using abs_real_inner_le_norm n u
  have h2 : ⟪n, u⟫_ℝ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ⟪n, u⟫_ℝ]

/-- **The equilibrium tide**: with `ε = (m/M)(a/d)³ ≤ 1/2` the surface `|r| = a + η` has the
potential `-GM/a` of the sphere up to `5 (GM/a) ε²`. -/
theorem abs_equipotential_le {M a : ℝ} {u : Space} (hG : 0 ≤ G) (hm : 0 ≤ m) (hM : 0 < M)
    (ha : 0 < a) (hd : 0 < d) (hn : ‖n‖ = 1) (hu : ‖u‖ = 1)
    (hε : m / M * (a / d) ^ 3 ≤ 1 / 2) :
    |oceanPotential G M m d n ((a + tideHeight m M a d n u) • u) - -(G * M / a)|
      ≤ 5 * (G * M / a) * (m / M * (a / d) ^ 3) ^ 2 := by
  set ε := m / M * (a / d) ^ 3 with hεd
  have hε0 : 0 ≤ ε := by positivity
  set P := (3 * ⟪n, u⟫_ℝ ^ 2 - 1) / 2 with hP
  have hP1 : |P| ≤ 1 := abs_legendre_two_le hn hu
  set x := ε * P with hx
  have hxε : |x| ≤ ε := by
    rw [hx, abs_mul, abs_of_nonneg hε0]
    exact mul_le_of_le_one_right hε0 hP1
  have hx2 : |x| ≤ 1 / 2 := hxε.trans hε
  have h1x : 0 < 1 + x := by linarith [(abs_le.1 hx2).1]
  have e : a + tideHeight m M a d n u = a * (1 + x) := by
    rw [tideHeight, ← hεd, ← hP, hx]
    ring
  rw [e, oceanPotential_radius hM.ne' ha hu h1x, ← hεd, ← hP, ← hx]
  have key : (1 + x)⁻¹ + x * (1 + x) ^ 2 - 1 = x ^ 2 / (1 + x) + 2 * x ^ 2 + x ^ 3 := by
    field_simp
    ring
  have hb : |x ^ 2 / (1 + x) + 2 * x ^ 2 + x ^ 3| ≤ 5 * ε ^ 2 := by
    have s : x ^ 2 ≤ ε ^ 2 := sq_le_sq' (abs_le.1 hxε).1 (abs_le.1 hxε).2
    have h1 : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ h1x]
      nlinarith [mul_nonneg (sq_nonneg x) (by linarith [(abs_le.1 hx2).1] : 0 ≤ 1 + 2 * x)]
    have h0 : 0 ≤ x ^ 2 / (1 + x) := div_nonneg (sq_nonneg _) h1x.le
    have h3 : |x ^ 3| ≤ x ^ 2 := by
      rw [abs_pow, pow_succ, sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
    have := abs_le.1 h3
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg ε]
  have hg : 0 ≤ G * M / a := by positivity
  rw [show -(G * M / a) * ((1 + x)⁻¹ + x * (1 + x) ^ 2) - -(G * M / a)
      = -(G * M / a) * ((1 + x)⁻¹ + x * (1 + x) ^ 2 - 1) by ring, key, abs_mul, abs_neg,
    abs_of_nonneg hg]
  refine (mul_le_mul_of_nonneg_left hb hg).trans_eq ?_
  ring

/-- **The height to first order is forced**: if for small `ε = (m/M)(a/d)³` the radius
`a (1 + h ε)` lies on the equipotential `-GM/a` and `h ε → 0`, then `h ε/ε → (3 cos² θ - 1)/2`.
The mass `m` of the body is varied. -/
theorem tendsto_height_of_equipotential {M a : ℝ} {u : Space} (hG : G ≠ 0) (hM : 0 < M)
    (ha : 0 < a) (hd : 0 < d) (hu : ‖u‖ = 1) {h : ℝ → ℝ}
    (h0 : Tendsto h (𝓝[>] 0) (𝓝 0))
    (heq : ∀ᶠ ε in 𝓝[>] 0,
      oceanPotential G M (ε * M * (d / a) ^ 3) d n ((a * (1 + h ε)) • u) = -(G * M / a)) :
    Tendsto (fun ε => h ε / ε) (𝓝[>] 0) (𝓝 ((3 * ⟪n, u⟫_ℝ ^ 2 - 1) / 2)) := by
  set P := (3 * ⟪n, u⟫_ℝ ^ 2 - 1) / 2 with hP
  have hlim : Tendsto (fun ε => P * (1 + h ε) ^ 3) (𝓝[>] 0) (𝓝 P) := by
    simpa using ((h0.const_add 1).pow 3).const_mul P
  refine hlim.congr' ?_
  have h1 : ∀ᶠ ε in 𝓝[>] 0, 0 < 1 + h ε := by
    have : Tendsto (fun ε => 1 + h ε) (𝓝[>] 0) (𝓝 (1 + 0)) := h0.const_add 1
    rw [add_zero] at this
    exact this.eventually_const_lt one_pos
  filter_upwards [heq, h1, self_mem_nhdsWithin] with ε he hh (hε : 0 < ε)
  have e : ε * M * (d / a) ^ 3 / M * (a / d) ^ 3 = ε := by
    have := ha.ne'
    have := hd.ne'
    have := hM.ne'
    rw [div_pow, div_pow]
    field_simp
  rw [oceanPotential_radius hM.ne' ha hu hh, e, ← hP] at he
  have hg : G * M / a ≠ 0 := div_ne_zero (mul_ne_zero hG hM.ne') ha.ne'
  have h2 : (1 + h ε)⁻¹ + ε * P * (1 + h ε) ^ 2 = 1 := by
    refine mul_left_cancel₀ (neg_ne_zero.2 hg) ?_
    rw [he, mul_one]
  rw [eq_div_iff hε.ne']
  have := hh.ne'
  field_simp at h2
  linear_combination h2

/-- The mean of `3 cos² θ - 1` over the sphere vanishes: to first order the tide does not change
the volume of the ocean. -/
theorem integral_tide_eq_zero :
    ∫ θ in (0 : ℝ)..π, (3 * cos θ ^ 2 - 1) * sin θ = 0 := by
  have h : ∀ θ : ℝ, HasDerivAt (fun θ => cos θ - cos θ ^ 3) ((3 * cos θ ^ 2 - 1) * sin θ) θ :=
    fun θ => by
      refine ((hasDerivAt_cos θ).sub ((hasDerivAt_cos θ).pow 3)).congr_deriv ?_
      push_cast
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [cos_pi, cos_zero]
  ring

/-- **The tidal range**: the height under the body minus the height at right angles to it. The
tide is high on both sides: `tideHeight` does not change under `u → -u`. -/
theorem tide_range {M a : ℝ} {u : Space} (hn : ‖n‖ = 1) (hu : ⟪n, u⟫_ℝ = 0) :
    tideHeight m M a d n n - tideHeight m M a d n u = 3 / 2 * (m / M) * (a / d) ^ 3 * a ∧
      tideHeight m M a d n (-n) = tideHeight m M a d n n := by
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  constructor
  · rw [tideHeight, tideHeight, hnn, hu]
    ring
  · rw [tideHeight, tideHeight, inner_neg_right, neg_sq]

/-- **The tide of the moon**: between `0.52` and `0.55` m (masses in kg, lengths in m). -/
theorem moon_tide_range {u : Space} (hn : ‖n‖ = 1) (hu : ⟪n, u⟫_ℝ = 0) :
    tideHeight 7.342e22 5.972e24 6.371e6 3.844e8 n n
      - tideHeight 7.342e22 5.972e24 6.371e6 3.844e8 n u ∈ Set.Ioo (0.52 : ℝ) 0.55 := by
  rw [(tide_range hn hu).1]
  constructor <;> norm_num

/-- **The tide of the sun**: between `0.24` and `0.25` m. -/
theorem sun_tide_range {u : Space} (hn : ‖n‖ = 1) (hu : ⟪n, u⟫_ℝ = 0) :
    tideHeight 1.989e30 5.972e24 6.371e6 1.496e11 n n
      - tideHeight 1.989e30 5.972e24 6.371e6 1.496e11 n u ∈ Set.Ioo (0.24 : ℝ) 0.25 := by
  rw [(tide_range hn hu).1]
  constructor <;> norm_num

end PhysicsMath.ClassicalMechanics.ThreeBodies
