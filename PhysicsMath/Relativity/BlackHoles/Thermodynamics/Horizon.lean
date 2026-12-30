module

public import PhysicsMath.Relativity.BlackHoles.Charged.ReissnerNordstrom
public import PhysicsMath.Relativity.General.Basic

/-!
# The horizons of the charged black hole and their surface gravity

For `Λ = 0`, `f(r) = 1 - r_s/r + r_q²/r² = (r - r_+)(r - r_-)/r²` with
`r_± = (r_s ± √(r_s² - 4 r_q²))/2`. There is a horizon exactly if `2 |r_q| ≤ r_s` and `0 < r_s`;
otherwise `f > 0` for all `r > 0` (a naked singularity, or flat space).

An observer at rest at the radius `r` has the proper acceleration `|f'| / (2 √f)`. It diverges at
the horizon, but its product with the redshift factor `√f` tends to the **surface gravity**
`k = f'(r_+)/2 = (r_+ - r_-)/(2 r_+²)`.

Units of length: `k` is the usual surface gravity divided by `c²`.

## Physical assumptions
- The metric is the solution of the Einstein–Maxwell equations of `Charged/ReissnerNordstrom.lean`.

## Main definitions
- `rPlus`, `rMinus`, `surfaceGravity`
- `staticVelocity`, `properAcceleration`

## Main results
- `exists_horizon_iff`, `reissnerNordstromFunction_pos_of_not_horizon`
- `properAcceleration_staticProfile`
- `tendsto_redshift_mul_properAcceleration`
- `surfaceGravity_eq_zero_iff`: the surface gravity vanishes exactly for the extremal black hole

## References
- J. M. Bardeen, B. Carter, S. W. Hawking, *The four laws of black hole mechanics*,
  Commun. Math. Phys. 31, 161 (1973)
- L. Smarr, *Mass Formula for Kerr Black Holes*, Phys. Rev. Lett. 30, 71 (1973)
-/

@[expose] public section

open scoped Matrix Topology
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

/-- The radius `r_+ = (r_s + √(r_s² - 4 r_q²))/2` of the outer horizon. It is a horizon only if
`2 |r_q| ≤ r_s`. -/
noncomputable def rPlus (rs rq : ℝ) : ℝ := (rs + √(rs ^ 2 - 4 * rq ^ 2)) / 2

/-- The radius `r_- = (r_s - √(r_s² - 4 r_q²))/2` of the inner horizon. -/
noncomputable def rMinus (rs rq : ℝ) : ℝ := (rs - √(rs ^ 2 - 4 * rq ^ 2)) / 2

/-- The **surface gravity** `k = (r_+ - r_-)/(2 r_+²)` of the horizon `r_+`, in units of
`1/length`. -/
noncomputable def surfaceGravity (rp rm : ℝ) : ℝ := (rp - rm) / (2 * rp ^ 2)

theorem rPlus_add_rMinus (rs rq : ℝ) : rPlus rs rq + rMinus rs rq = rs := by
  rw [rPlus, rMinus]
  ring

private theorem discriminant_nonneg {rs rq : ℝ} (h : 2 * |rq| ≤ rs) : 0 ≤ rs ^ 2 - 4 * rq ^ 2 := by
  have h1 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_abs] at h1
  linarith

theorem rPlus_mul_rMinus {rs rq : ℝ} (h : 2 * |rq| ≤ rs) : rPlus rs rq * rMinus rs rq = rq ^ 2 := by
  rw [rPlus, rMinus]
  linear_combination (-1 / 4 : ℝ) * Real.sq_sqrt (discriminant_nonneg h)

theorem rMinus_le_rPlus (rs rq : ℝ) : rMinus rs rq ≤ rPlus rs rq := by
  rw [rPlus, rMinus]
  linarith [Real.sqrt_nonneg (rs ^ 2 - 4 * rq ^ 2)]

theorem rPlus_pos {rs rq : ℝ} (hrs : 0 < rs) : 0 < rPlus rs rq := by
  rw [rPlus]
  linarith [Real.sqrt_nonneg (rs ^ 2 - 4 * rq ^ 2)]

theorem rMinus_nonneg {rs rq : ℝ} (h : 2 * |rq| ≤ rs) : 0 ≤ rMinus rs rq := by
  have hrs : 0 ≤ rs := le_trans (by positivity) h
  rw [rMinus]
  have : √(rs ^ 2 - 4 * rq ^ 2) ≤ rs :=
    Real.sqrt_le_iff.2 ⟨hrs, by linarith [sq_nonneg rq]⟩
  linarith

/-- `f(r) = (r - r_+)(r - r_-)/r²` for `r_s = r_+ + r_-` and `r_q² = r_+ r_-`. -/
theorem reissnerNordstromFunction_factorized {rp rm rq r : ℝ} (hq : rq ^ 2 = rp * rm)
    (hr : r ≠ 0) :
    reissnerNordstromFunction (rp + rm) rq 0 r = (r - rp) * (r - rm) / r ^ 2 := by
  rw [reissnerNordstromFunction, hq]
  field_simp
  ring

/-- Without the condition `2 |r_q| ≤ r_s`, `0 < r_s` the function `f` is positive for all `r > 0`:
there is no horizon. -/
theorem reissnerNordstromFunction_pos_of_not_horizon {rs rq r : ℝ}
    (h : ¬(2 * |rq| ≤ rs ∧ 0 < rs)) (hr : 0 < r) : 0 < reissnerNordstromFunction rs rq 0 r := by
  have e : reissnerNordstromFunction rs rq 0 r = (r ^ 2 - rs * r + rq ^ 2) / r ^ 2 := by
    rw [reissnerNordstromFunction]
    field_simp
    ring
  rw [e]
  refine div_pos ?_ (pow_pos hr 2)
  rcases le_or_gt rs 0 with hrs | hrs
  · nlinarith [mul_nonneg (neg_nonneg.2 hrs) hr.le, sq_nonneg rq]
  · have h1 : rs < 2 * |rq| := not_le.1 fun h1 => h ⟨h1, hrs⟩
    have h2 := pow_lt_pow_left₀ h1 hrs.le two_ne_zero
    rw [mul_pow, sq_abs] at h2
    nlinarith [sq_nonneg (r - rs / 2)]

/-- **There is a horizon exactly if `2 |r_q| ≤ r_s` and `r_s > 0`.** -/
theorem exists_horizon_iff (rs rq : ℝ) :
    (∃ r, 0 < r ∧ reissnerNordstromFunction rs rq 0 r = 0) ↔ 2 * |rq| ≤ rs ∧ 0 < rs := by
  constructor
  · rintro ⟨r, hr, h0⟩
    by_contra h
    exact (reissnerNordstromFunction_pos_of_not_horizon h hr).ne' h0
  · rintro ⟨h, hrs⟩
    have hp : 0 < rPlus rs rq := rPlus_pos hrs
    refine ⟨rPlus rs rq, hp, ?_⟩
    have e := reissnerNordstromFunction_factorized (rp := rPlus rs rq) (rm := rMinus rs rq)
      (rPlus_mul_rMinus h).symm hp.ne'
    rw [rPlus_add_rMinus] at e
    rw [e, sub_self, zero_mul, zero_div]

/-- **The surface gravity vanishes exactly for the extremal black hole** `r_s = 2 |r_q|`. -/
theorem surfaceGravity_eq_zero_iff {rs rq : ℝ} (h : 2 * |rq| ≤ rs) (hrs : 0 < rs) :
    surfaceGravity (rPlus rs rq) (rMinus rs rq) = 0 ↔ rs = 2 * |rq| := by
  have hp := (rPlus_pos (rq := rq) hrs).ne'
  have hd : rPlus rs rq - rMinus rs rq = √(rs ^ 2 - 4 * rq ^ 2) := by
    rw [rPlus, rMinus]
    ring
  have h2 : rs ^ 2 - 4 * rq ^ 2 = rs ^ 2 - (2 * |rq|) ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [surfaceGravity, div_eq_zero_iff, or_iff_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp)), hd,
    Real.sqrt_eq_zero (discriminant_nonneg h), h2, sub_eq_zero]
  exact sq_eq_sq₀ hrs.le (by positivity)

/-- `f'(r_+) = 2 k`. -/
theorem hasDerivAt_reissnerNordstromFunction_horizon {rp rm rq : ℝ} (hq : rq ^ 2 = rp * rm)
    (hrp : rp ≠ 0) :
    HasDerivAt (reissnerNordstromFunction (rp + rm) rq 0) (2 * surfaceGravity rp rm) rp := by
  have h : reissnerNordstromFunction (rp + rm) rq 0
      =ᶠ[𝓝 rp] fun r => (r - rp) * (r - rm) / r ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hrp] with r hr
    exact reissnerNordstromFunction_factorized hq hr
  refine HasDerivAt.congr_of_eventuallyEq ?_ h
  refine ((((hasDerivAt_id rp).sub_const rp).fun_mul ((hasDerivAt_id rp).sub_const rm)).fun_div
    (hasDerivAt_pow 2 rp) (pow_ne_zero 2 hrp)).congr_deriv ?_
  simp only [id_eq, surfaceGravity]
  push_cast
  field_simp
  ring

/-! ### The observer at rest -/

/-- The velocity `(1/√f, 0, 0, 0)` of an observer at rest at the radius `r = y¹`. -/
noncomputable def staticVelocity (f : ℝ → ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Pi.single 0 (√(f (y 1)))⁻¹

/-- The magnitude of the proper acceleration of a worldline with the constant velocity `u` at the
event `y`: its acceleration is `a = Γ u u`, and `a` is spacelike. -/
noncomputable def properAcceleration (g : ChartMetric 4) (y u : Fin 4 → ℝ) : ℝ :=
  √(-(geodesicTerm g y u ⬝ᵥ (g.toFun y *ᵥ geodesicTerm g y u)))

variable {f : ℝ → ℝ} {J : Set ℝ} {hJ : IsOpen J} {hr : ∀ r ∈ J, 0 < r}
  {hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f J} {hpos : ∀ r ∈ J, 0 < f r} {y : Fin 4 → ℝ}

/-- The Christoffel symbols `Γ^a_00` of the static metric. -/
private theorem christoffel_static {f' : ℝ} (hd : HasDerivAt f f' (y 1))
    (hy : y ∈ (staticProfile f J hJ hr hf hpos).domain) (a : Fin 4) :
    (sphericalMetric (staticProfile f J hJ hr hf hpos)).christoffel y 0 a 0
      = if a = 1 then f (y 1) * f' / 2 else 0 := by
  set P := staticProfile f J hJ hr hf hpos with hP
  have hf0 : f (y 1) ≠ 0 := (hpos _ hy.2.1).ne'
  have h0 : ∀ z ∈ P.domain, sphericalDiagonal P 0 z = f (z 1) := fun z hz =>
    congrFun (sphericalDiagonal_staticProfile hz) 0
  have hder : ∀ c, partialDeriv c (sphericalDiagonal P 0) y = if c = 1 then f' else 0 :=
    fun c => by
    have h : sphericalDiagonal P 0 =ᶠ[𝓝 y] fun z => f (z 1) :=
      Filter.eventually_of_mem (P.isOpen_domain.mem_nhds hy) h0
    rw [partialDeriv_congr h, partialDeriv_coord hd]
  have h1 : sphericalDiagonal P 1 y = -(f (y 1))⁻¹ :=
    congrFun (sphericalDiagonal_staticProfile hy) 1
  rw [sphericalMetric, ChartMetric.christoffel_ofDiagonal hy]
  fin_cases a <;> simp [hder, h1]
  field_simp

/-- **The proper acceleration of an observer at rest** in the metric `f dt² - dr²/f - r² dΩ²`: the
velocity is normalized, and the acceleration has the magnitude `|f'| / (2 √f)`. -/
theorem properAcceleration_staticProfile {f' : ℝ} (hd : HasDerivAt f f' (y 1))
    (hy : y ∈ (staticProfile f J hJ hr hf hpos).domain) :
    staticVelocity f y ⬝ᵥ ((sphericalMetric (staticProfile f J hJ hr hf hpos)).toFun y
        *ᵥ staticVelocity f y) = 1
      ∧ properAcceleration (sphericalMetric (staticProfile f J hJ hr hf hpos)) y
        (staticVelocity f y) = |f'| / (2 * √(f (y 1))) := by
  set P := staticProfile f J hJ hr hf hpos with hP
  have hfp : 0 < f (y 1) := hpos _ hy.2.1
  have hs := Real.sqrt_pos.2 hfp
  have hss : √(f (y 1)) ^ 2 = f (y 1) := Real.sq_sqrt hfp.le
  have hg : (sphericalMetric P).toFun y
      = Matrix.diagonal ![f (y 1), -(f (y 1))⁻¹, -(y 1) ^ 2, -(y 1) ^ 2 * Real.sin (y 2) ^ 2] := by
    rw [sphericalMetric_toFun, sphericalDiagonal_staticProfile hy]
  have ha : geodesicTerm (sphericalMetric P) y (staticVelocity f y) = Pi.single 1 (f' / 2) := by
    funext a
    have hsum : geodesicTerm (sphericalMetric P) y (staticVelocity f y) a
        = (√(f (y 1)))⁻¹ * ((√(f (y 1)))⁻¹ * (sphericalMetric P).christoffel y 0 a 0) := by
      rw [geodesicTerm, Finset.sum_apply, Finset.sum_eq_single 0]
      · rw [Pi.smul_apply, staticVelocity, Pi.single_eq_same, Matrix.mulVec_single, smul_eq_mul]
        simp [mul_comm]
      · intro b _ hb
        simp [staticVelocity, hb]
      · simp
    rw [hsum, christoffel_static hd hy, Pi.single_apply]
    split_ifs
    · rw [← mul_assoc, ← mul_inv, ← sq, hss]
      field_simp
    · rw [mul_zero, mul_zero]
  constructor
  · rw [hg, staticVelocity, Matrix.mulVec_single, single_dotProduct]
    simp only [Pi.smul_apply, Matrix.col_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      op_smul_eq_smul, smul_eq_mul]
    field_simp
    exact hss.symm
  · rw [properAcceleration, ha, hg, Matrix.mulVec_single, single_dotProduct]
    simp only [Pi.smul_apply, Matrix.col_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_zero, op_smul_eq_smul, smul_eq_mul]
    have e : -(f' / 2 * (f' / 2 * -(f (y 1))⁻¹)) = (f' / (2 * √(f (y 1)))) ^ 2 := by
      rw [div_pow, mul_pow, hss]
      field_simp
    rw [e, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (mul_pos two_pos hs)]

/-- **The surface gravity**: for the charged black hole with the horizons `r_+ ≥ r_- ≥ 0`, the
proper acceleration of an observer at rest at `r` times the redshift factor `√f` tends to
`k = (r_+ - r_-)/(2 r_+²)` as `r` approaches the horizon from outside. -/
theorem tendsto_redshift_mul_properAcceleration {rp rm rq : ℝ} (hq : rq ^ 2 = rp * rm)
    (hrp : 0 < rp) (hle : rm ≤ rp) :
    Tendsto (fun r => √(reissnerNordstromFunction (rp + rm) rq 0 r)
        * properAcceleration (sphericalMetric (reissnerNordstromProfile (rp + rm) rq 0))
          ![0, r, Real.pi / 2, 0]
          (staticVelocity (reissnerNordstromFunction (rp + rm) rq 0) ![0, r, Real.pi / 2, 0]))
      (𝓝[>] rp) (𝓝 (surfaceGravity rp rm)) := by
  set f := reissnerNordstromFunction (rp + rm) rq 0 with hf
  have hfs : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (Ioi 0) := contDiffOn_reissnerNordstromFunction _ _ _
  have hdf : ContinuousOn (deriv f) (Ioi 0) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hfs).2.continuousOn
  have hk : 0 ≤ surfaceGravity rp rm := div_nonneg (sub_nonneg.2 hle) (by positivity)
  have hlim : Tendsto (fun r => |deriv f r| / 2) (𝓝[>] rp) (𝓝 (surfaceGravity rp rm)) := by
    have h := ((hdf.continuousAt (isOpen_Ioi.mem_nhds hrp)).abs.div_const 2).tendsto
    rw [(hasDerivAt_reissnerNordstromFunction_horizon hq hrp.ne').deriv,
      abs_of_nonneg (mul_nonneg two_pos.le hk), mul_div_cancel_left₀ _ two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : rp < r)
  have hr0 : 0 < r := hrp.trans hr
  have hfp : 0 < f r := by
    rw [hf, reissnerNordstromFunction_factorized hq hr0.ne']
    exact div_pos (mul_pos (sub_pos.2 hr) (sub_pos.2 (hle.trans_lt hr))) (pow_pos hr0 2)
  have hy : (![0, r, Real.pi / 2, 0] : Fin 4 → ℝ)
      ∈ (reissnerNordstromProfile (rp + rm) rq 0).domain :=
    ⟨mem_univ _, ⟨hr0, hfp⟩, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hd : HasDerivAt f (deriv f r) r :=
    ((hfs.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hr0)).hasDerivAt
  have h := (properAcceleration_staticProfile (y := ![0, r, Real.pi / 2, 0]) hd hy).2
  have e1 : (![0, r, Real.pi / 2, 0] : Fin 4 → ℝ) 1 = r := rfl
  rw [e1] at h
  change _ = √(f r) * properAcceleration (sphericalMetric (staticProfile f _ _ _ _ _)) _ _
  rw [h]
  have := Real.sqrt_pos.2 hfp
  field_simp

end PhysicsMath.Relativity.BlackHoles
