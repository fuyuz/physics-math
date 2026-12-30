module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Relativity.BlackHoles.Charged.RadialField

/-!
# The Reissner–Nordström metric

With a cosmological constant: `f(r) = 1 - r_s/r + r_q²/r² - Λ r²/3`, and on `f > 0` the metric
`g = diag(f, -1/f, -r², -r² sin² θ)` in the coordinates `(t, r, θ, φ)`, with the radial field
`F_01 = Q/(4π r²)`. The field solves Maxwell's equations without charges, and the metric solves
Einstein's equation with the stress-energy tensor of this field exactly if `r_q² = κ Q²/(32 π²)`:
this is the gravitational field of a charged black hole. `Q = 0` and `Λ = 0` is the Schwarzschild
metric.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`), and Maxwell's equations without charges,
  `SolvesVacuumMaxwell`, which for a field with a potential follow from stationary action
  (`General/Electromagnetism/StationaryAction.lean`).

## Main definitions
- `staticProfile`: the metric `f dt² - dr²/f - r² dΩ²`
- `reissnerNordstromFunction`, `reissnerNordstromProfile`, `coulombField`

## Main results
- `einstein_staticProfile`: the Einstein tensor for any `f > 0`
- `solvesVacuumMaxwell_reissnerNordstrom`
- `satisfiesEinsteinEquation_reissnerNordstrom_iff`
- `isStationaryAction_reissnerNordstrom`

## Not covered
The region `f ≤ 0` in these coordinates (see `Horizons/`), the singularity at `r = 0`, the maximal
extension and the source of the field.

## References
- H. Reissner, *Über die Eigengravitation des elektrischen Feldes nach der Einsteinschen
  Theorie*, Ann. Phys. 355, 106 (1916)
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

/-! ### Static metrics with `g_tt g_rr = -1` -/

/-- The profile of the metric `f dt² - dr²/f - r² dΩ²` for a smooth positive function `f` on an
open set `J` of positive radii: `ν = log f`, `λ = -log f`. -/
noncomputable def staticProfile (f : ℝ → ℝ) (J : Set ℝ) (hJ : IsOpen J) (hr : ∀ r ∈ J, 0 < r)
    (hf : ContDiffOn ℝ ∞ f J) (hpos : ∀ r ∈ J, 0 < f r) : SphericalProfile where
  times := Set.univ
  radii := J
  isOpen_times := isOpen_univ
  isOpen_radii := hJ
  radii_pos := hr
  nu _ r := Real.log (f r)
  lam _ r := -Real.log (f r)
  smooth_nu := (hf.comp (contDiffOn_snd (s := Set.univ ×ˢ J))
    fun _ (hp : _ ∈ Set.univ ×ˢ J) => hp.2).log fun _ hp => (hpos _ hp.2).ne'
  smooth_lam := ((hf.comp (contDiffOn_snd (s := Set.univ ×ˢ J))
    fun _ (hp : _ ∈ Set.univ ×ˢ J) => hp.2).log fun _ hp => (hpos _ hp.2).ne').neg

variable {f f' : ℝ → ℝ} {J : Set ℝ} {hJ : IsOpen J} {hr : ∀ r ∈ J, 0 < r}
  {hf : ContDiffOn ℝ ∞ f J} {hpos : ∀ r ∈ J, 0 < f r} {y : Fin 4 → ℝ}

theorem sphericalDiagonal_staticProfile (hy : y ∈ (staticProfile f J hJ hr hf hpos).domain) :
    (fun a => sphericalDiagonal (staticProfile f J hJ hr hf hpos) a y)
      = ![f (y 1), -(f (y 1))⁻¹, -(y 1) ^ 2, -(y 1) ^ 2 * Real.sin (y 2) ^ 2] := by
  have h := hpos _ hy.2.1
  funext a
  fin_cases a <;> simp [sphericalDiagonal, SphericalProfile.timeExponent,
    SphericalProfile.radialExponent, staticProfile, Real.exp_log h, Real.exp_neg]

/-- **The Einstein tensor of `f dt² - dr²/f - r² dΩ²`**:
`G = diag(f T/r², -T/(r² f), r² H, r² H sin² θ)` with `T = 1 - f - r f'` and
`H = f''/2 + f'/r`. -/
theorem einstein_staticProfile (hd : ∀ r ∈ J, HasDerivAt f (f' r) r)
    (hy : y ∈ (staticProfile f J hJ hr hf hpos).domain) {f'' : ℝ} (hd' : HasDerivAt f' f'' (y 1)) :
    (sphericalMetric (staticProfile f J hJ hr hf hpos)).einstein y
      = Matrix.diagonal
        ![f (y 1) * (1 - f (y 1) - y 1 * f' (y 1)) / (y 1) ^ 2,
          -((1 - f (y 1) - y 1 * f' (y 1)) / ((y 1) ^ 2 * f (y 1))),
          (y 1) ^ 2 * (f'' / 2 + f' (y 1) / y 1),
          (y 1) ^ 2 * (f'' / 2 + f' (y 1) / y 1) * Real.sin (y 2) ^ 2] := by
  set P := staticProfile f J hJ hr hf hpos with hP
  have hy1 : y 1 ∈ J := hy.2.1
  have h1 : y 1 ≠ 0 := (hr _ hy1).ne'
  have h2 : Real.sin (y 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hy.2.2.1 hy.2.2.2).ne'
  have h3 : f (y 1) ≠ 0 := (hpos _ hy1).ne'
  have hlog : ∀ r ∈ J, HasDerivAt (fun s => Real.log (f s)) (f' r / f r) r :=
    fun r h => (hd r h).log (hpos r h).ne'
  have hp : ∀ z ∈ P.domain, ∀ c, partialDeriv c P.timeExponent z
      = if c = 1 then f' (z 1) / f (z 1) else 0 := fun z hz c =>
    partialDeriv_coord (F := fun s => Real.log (f s)) (hlog _ hz.2.1) c
  have hq : ∀ z ∈ P.domain, ∀ c, partialDeriv c P.radialExponent z
      = if c = 1 then -(f' (z 1) / f (z 1)) else 0 := fun z hz c =>
    partialDeriv_coord (F := fun s => -Real.log (f s)) (hlog _ hz.2.1).fun_neg c
  have hqtt : partialDeriv 0 (partialDeriv 0 P.radialExponent) y = 0 := by
    have h0 : partialDeriv 0 P.radialExponent =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.eventually_of_mem (P.isOpen_domain.mem_nhds hy) fun z hz => by simp [hq z hz]
    rw [partialDeriv_congr h0, partialDeriv_const]
  have hprr : partialDeriv 1 (partialDeriv 1 P.timeExponent) y
      = (f'' * f (y 1) - f' (y 1) * f' (y 1)) / f (y 1) ^ 2 := by
    have h0 : partialDeriv 1 P.timeExponent =ᶠ[𝓝 y] fun z => f' (z 1) / f (z 1) :=
      Filter.eventually_of_mem (P.isOpen_domain.mem_nhds hy) fun z hz => by simp [hp z hz]
    rw [partialDeriv_congr h0, partialDeriv_coord (F := fun s => f' s / f s)
      (hd'.fun_div (hd _ hy1) h3), ite_eq_left rfl]
  have hE : Real.exp (P.timeExponent y - P.radialExponent y) = f (y 1) ^ 2 := by
    change Real.exp (Real.log (f (y 1)) - -Real.log (f (y 1))) = _
    rw [sub_neg_eq_add, Real.exp_add, Real.exp_log (hpos _ hy1), sq]
  have hm : Real.exp (-P.radialExponent y) = f (y 1) := by
    change Real.exp (- -Real.log (f (y 1))) = _
    rw [neg_neg, Real.exp_log (hpos _ hy1)]
  have hg : (sphericalMetric P).toFun y
      = Matrix.diagonal ![f (y 1), -(f (y 1))⁻¹, -(y 1) ^ 2, -(y 1) ^ 2 * Real.sin (y 2) ^ 2] := by
    rw [sphericalMetric_toFun, sphericalDiagonal_staticProfile hy]
  have hinv : (sphericalMetric P).inverse y
      = Matrix.diagonal ![(f (y 1))⁻¹, -f (y 1), -((y 1) ^ 2)⁻¹,
        -((y 1) ^ 2 * Real.sin (y 2) ^ 2)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg _ (funext fun a => ?_)
    fin_cases a <;> simp [h1, h3]; field_simp
  have hric : (sphericalMetric P).ricci y
      = Matrix.diagonal
        ![f (y 1) * (f'' / 2 + f' (y 1) / y 1), -((f'' / 2 + f' (y 1) / y 1) / f (y 1)),
          1 - f (y 1) - y 1 * f' (y 1),
          Real.sin (y 2) ^ 2 * (1 - f (y 1) - y 1 * f' (y 1))] := by
    rw [ricci_sphericalMetric P hy]
    simp only [hp y hy, hq y hy, hqtt, hprr, hE, hm]
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring_nf
    exact Or.inl trivial
  rw [ChartMetric.einstein, ChartMetric.scalarCurvature, hinv, hric, hg,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four] <;> field_simp <;> ring_nf

/-! ### Reissner–Nordström -/

/-- `f(r) = 1 - r_s/r + r_q²/r² - Λ r²/3`. -/
noncomputable def reissnerNordstromFunction (rs rq Λ r : ℝ) : ℝ :=
  1 - rs / r + rq ^ 2 / r ^ 2 - Λ * r ^ 2 / 3

theorem contDiffOn_reissnerNordstromFunction (rs rq Λ : ℝ) :
    ContDiffOn ℝ ∞ (reissnerNordstromFunction rs rq Λ) (Set.Ioi 0) := by
  have h : ∀ r ∈ Set.Ioi (0 : ℝ), r ≠ 0 := fun r hr => ne_of_gt hr
  exact ((contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id h)).add
    (contDiffOn_const.div (contDiffOn_id.pow 2) fun r hr => pow_ne_zero 2 (h r hr))).sub
      ((contDiffOn_const.mul (contDiffOn_id.pow 2)).div_const 3)

/-- `f'(r) = r_s/r² - 2 r_q²/r³ - 2 Λ r/3`. -/
theorem hasDerivAt_reissnerNordstromFunction (rs rq Λ : ℝ) {r : ℝ} (h0 : r ≠ 0) :
    HasDerivAt (reissnerNordstromFunction rs rq Λ)
      (rs / r ^ 2 - 2 * rq ^ 2 / r ^ 3 - 2 * Λ * r / 3) r := by
  refine (((((hasDerivAt_const r rs).fun_div (hasDerivAt_id r) h0).const_sub 1).fun_add
    ((hasDerivAt_const r (rq ^ 2)).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 h0))).fun_sub
    (((hasDerivAt_pow 2 r).const_mul Λ).div_const 3)).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

/-- `f''(r) = -2 r_s/r³ + 6 r_q²/r⁴ - 2 Λ/3`. -/
theorem hasDerivAt_deriv_reissnerNordstromFunction (rs rq Λ : ℝ) {r : ℝ} (h0 : r ≠ 0) :
    HasDerivAt (fun r => rs / r ^ 2 - 2 * rq ^ 2 / r ^ 3 - 2 * Λ * r / 3)
      (-2 * rs / r ^ 3 + 6 * rq ^ 2 / r ^ 4 - 2 * Λ / 3) r := by
  refine ((((hasDerivAt_const r rs).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 h0)).fun_sub
    ((hasDerivAt_const r (2 * rq ^ 2)).fun_div (hasDerivAt_pow 3 r) (pow_ne_zero 3 h0))).fun_sub
    (((hasDerivAt_id r).const_mul (2 * Λ)).div_const 3)).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- `1 - f - r f' = r_q²/r² + Λ r²`, the combination in the angular components of Einstein's
tensor. -/
theorem one_sub_reissnerNordstromFunction_sub_mul_deriv (rs rq Λ : ℝ) {r : ℝ} (h0 : r ≠ 0) :
    1 - reissnerNordstromFunction rs rq Λ r
        - r * (rs / r ^ 2 - 2 * rq ^ 2 / r ^ 3 - 2 * Λ * r / 3)
      = rq ^ 2 / r ^ 2 + Λ * r ^ 2 := by
  rw [reissnerNordstromFunction]
  field_simp
  ring

/-- The energy density of the Coulomb field in the units of Einstein's equation, if
`r_q² = κ Q²/(32 π²)`. -/
theorem mul_coulomb_energy {rq κ Q r : ℝ} (h : rq ^ 2 = κ * Q ^ 2 / (32 * Real.pi ^ 2))
    (h0 : r ≠ 0) (a : ℝ) :
    κ * ((Q / (4 * Real.pi * r ^ 2)) ^ 2 / 2 * a) = rq ^ 2 / r ^ 4 * a := by
  have e : κ * ((Q / (4 * Real.pi * r ^ 2)) ^ 2 / 2 * a)
      = κ * Q ^ 2 / (32 * Real.pi ^ 2) / r ^ 4 * a := by
    field_simp
    ring
  rw [e, ← h]

/-- The radii `r > 0` with `f(r) > 0`. -/
noncomputable def reissnerNordstromRadii (rs rq Λ : ℝ) : Set ℝ :=
  Set.Ioi 0 ∩ reissnerNordstromFunction rs rq Λ ⁻¹' Set.Ioi 0

theorem isOpen_reissnerNordstromRadii (rs rq Λ : ℝ) : IsOpen (reissnerNordstromRadii rs rq Λ) :=
  (contDiffOn_reissnerNordstromFunction rs rq Λ).continuousOn.isOpen_inter_preimage isOpen_Ioi
    isOpen_Ioi

/-- The **Reissner–Nordström profile**: the metric `f dt² - dr²/f - r² dΩ²` with
`f = 1 - r_s/r + r_q²/r² - Λ r²/3` where `f > 0`. -/
noncomputable def reissnerNordstromProfile (rs rq Λ : ℝ) : SphericalProfile :=
  staticProfile (reissnerNordstromFunction rs rq Λ) (reissnerNordstromRadii rs rq Λ)
    (isOpen_reissnerNordstromRadii rs rq Λ) (fun _ h => h.1)
    ((contDiffOn_reissnerNordstromFunction rs rq Λ).mono Set.inter_subset_left) (fun _ h => h.2)

/-- The **Coulomb field** `F_01 = Q/(4π r²)` of the charge `Q`. -/
noncomputable def coulombField (Q : ℝ) : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  radialField fun _ r => Q / (4 * Real.pi * r ^ 2)

private theorem smooth_coulomb (P : SphericalProfile) (Q : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Q / (4 * Real.pi * p.2 ^ 2)) (P.times ×ˢ P.radii) :=
  contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_snd.pow 2)) fun _ hp =>
    mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) (pow_ne_zero 2 (P.radii_pos _ hp.2).ne')

/-- **The Coulomb field solves Maxwell's equations** in the Reissner–Nordström metric. -/
theorem solvesVacuumMaxwell_reissnerNordstrom (rs rq Λ Q : ℝ) :
    SolvesVacuumMaxwell (sphericalMetric (reissnerNordstromProfile rs rq Λ)) (coulombField Q) := by
  refine solvesVacuumMaxwell_radialField _ (smooth_coulomb _ Q) (c := Q / (4 * Real.pi))
    fun t _ r hrJ => ?_
  have h : r ≠ 0 := ((reissnerNordstromProfile rs rq Λ).radii_pos r hrJ).ne'
  have he : (reissnerNordstromProfile rs rq Λ).nu t r
      + (reissnerNordstromProfile rs rq Λ).lam t r = 0 := add_neg_cancel _
  rw [SphericalProfile.radialFlux, he, neg_zero, zero_div, Real.exp_zero, mul_one]
  field_simp

/-- Einstein's equation at one point reduces to `r_q² = κ Q²/(32 π²)`. -/
private theorem einsteinEquation_reissnerNordstrom_iff_at {rs rq Λ κ Q : ℝ}
    (hy : y ∈ (reissnerNordstromProfile rs rq Λ).domain) :
    (sphericalMetric (reissnerNordstromProfile rs rq Λ)).einstein y
        - Λ • (sphericalMetric (reissnerNordstromProfile rs rq Λ)).toFun y
      = κ • electromagneticStressEnergy (sphericalMetric (reissnerNordstromProfile rs rq Λ))
          (coulombField Q) y
      ↔ rq ^ 2 = κ * Q ^ 2 / (32 * Real.pi ^ 2) := by
  set P := reissnerNordstromProfile rs rq Λ with hP
  have hy1 : y 1 ∈ reissnerNordstromRadii rs rq Λ := hy.2.1
  have h1 : y 1 ≠ 0 := (ne_of_gt hy1.1)
  have h2 : Real.sin (y 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hy.2.2.1 hy.2.2.2).ne'
  have h3 : reissnerNordstromFunction rs rq Λ (y 1) ≠ 0 := (ne_of_gt hy1.2)
  have hd : ∀ r ∈ reissnerNordstromRadii rs rq Λ,
      HasDerivAt (reissnerNordstromFunction rs rq Λ)
        (rs / r ^ 2 - 2 * rq ^ 2 / r ^ 3 - 2 * Λ * r / 3) r := fun r h =>
    hasDerivAt_reissnerNordstromFunction rs rq Λ (ne_of_gt h.1)
  have hd' := hasDerivAt_deriv_reissnerNordstromFunction rs rq Λ h1
  have hG := einstein_staticProfile (hJ := isOpen_reissnerNordstromRadii rs rq Λ)
    (hr := fun _ h => h.1)
    (hf := (contDiffOn_reissnerNordstromFunction rs rq Λ).mono Set.inter_subset_left)
    (hpos := fun _ h => h.2) hd hy hd'
  have hg : (sphericalMetric P).toFun y
      = Matrix.diagonal ![reissnerNordstromFunction rs rq Λ (y 1),
          -(reissnerNordstromFunction rs rq Λ (y 1))⁻¹, -(y 1) ^ 2,
          -(y 1) ^ 2 * Real.sin (y 2) ^ 2] := by
    rw [sphericalMetric_toFun]
    exact congrArg _ (sphericalDiagonal_staticProfile hy)
  have hT : electromagneticStressEnergy (sphericalMetric P) (coulombField Q) y
      = ((Q / (4 * Real.pi * y 1 ^ 2)) ^ 2 / 2)
        • Matrix.diagonal ![reissnerNordstromFunction rs rq Λ (y 1),
          -(reissnerNordstromFunction rs rq Λ (y 1))⁻¹, (y 1) ^ 2,
          (y 1) ^ 2 * Real.sin (y 2) ^ 2] := by
    have he : P.nu (y 0) (y 1) + P.lam (y 0) (y 1) = 0 := add_neg_cancel _
    have hν : Real.exp (P.nu (y 0) (y 1)) =
      reissnerNordstromFunction rs rq Λ (y 1) := Real.exp_log hy1.2
    have hl : Real.exp (P.lam (y 0) (y 1)) = (reissnerNordstromFunction rs rq Λ (y 1))⁻¹ :=
      (Real.exp_neg _).trans (congrArg _ (Real.exp_log hy1.2))
    rw [coulombField, electromagneticStressEnergy_radialField P hy, he, neg_zero, Real.exp_zero,
      mul_one, hν, hl]
  have hPG : (sphericalMetric P).einstein y = _ := hG
  rw [hPG, hg, hT]
  have hπ := Real.pi_ne_zero
  constructor
  · intro h
    have h22 := congrFun (congrFun h 2) 2
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
      Matrix.cons_val] at h22
    have e : (y 1) ^ 2 * ((-2 * rs / y 1 ^ 3 + 6 * rq ^ 2 / y 1 ^ 4 - 2 * Λ / 3) / 2
          + (rs / y 1 ^ 2 - 2 * rq ^ 2 / y 1 ^ 3 - 2 * Λ * y 1 / 3) / y 1) - Λ * -(y 1) ^ 2
        = rq ^ 2 / (y 1) ^ 2 := by
      field_simp
      ring
    rw [e] at h22
    have e' : κ * ((Q / (4 * Real.pi * y 1 ^ 2)) ^ 2 / 2 * (y 1) ^ 2)
        = κ * Q ^ 2 / (32 * Real.pi ^ 2) / (y 1) ^ 2 := by
      field_simp
      ring
    rw [e'] at h22
    exact (div_left_inj₀ (pow_ne_zero 2 h1)).1 h22
  · intro h
    have hsm := mul_coulomb_energy h h1
    have hT0 := one_sub_reissnerNordstromFunction_sub_mul_deriv rs rq Λ h1
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hsm, hT0]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

/-- **The Reissner–Nordström metric solves Einstein's equation** with the stress-energy tensor of
the Coulomb field if `r_q² = κ Q²/(32 π²)`. -/
theorem satisfiesEinsteinEquation_reissnerNordstrom {rs rq Λ κ Q : ℝ}
    (h : rq ^ 2 = κ * Q ^ 2 / (32 * Real.pi ^ 2)) :
    SatisfiesEinsteinEquation (sphericalMetric (reissnerNordstromProfile rs rq Λ)) Λ κ
      (electromagneticStressEnergy (sphericalMetric (reissnerNordstromProfile rs rq Λ))
        (coulombField Q)) :=
  fun _ hy => (einsteinEquation_reissnerNordstrom_iff_at hy).2 h

/-- **Einstein's equation fixes the charge radius**: if the region `f > 0` is not empty, the
equation holds exactly if `r_q² = κ Q²/(32 π²)`. -/
theorem satisfiesEinsteinEquation_reissnerNordstrom_iff {rs rq Λ κ Q : ℝ}
    (hne : (reissnerNordstromRadii rs rq Λ).Nonempty) :
    SatisfiesEinsteinEquation (sphericalMetric (reissnerNordstromProfile rs rq Λ)) Λ κ
        (electromagneticStressEnergy (sphericalMetric (reissnerNordstromProfile rs rq Λ))
          (coulombField Q))
      ↔ rq ^ 2 = κ * Q ^ 2 / (32 * Real.pi ^ 2) := by
  refine ⟨fun h => ?_, satisfiesEinsteinEquation_reissnerNordstrom⟩
  obtain ⟨r, hrJ⟩ := hne
  have hy : (![0, r, Real.pi / 2, 0] : Fin 4 → ℝ) ∈ (reissnerNordstromProfile rs rq Λ).domain :=
    ⟨Set.mem_univ _, hrJ, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  exact (einsteinEquation_reissnerNordstrom_iff_at hy).1 (h _ hy)

/-- **The charged black hole makes the action stationary**: gravity together with the
electromagnetic field, at fixed `F_ab`. -/
theorem isStationaryAction_reissnerNordstrom {rs rq Λ κ Q : ℝ} (hκ : κ ≠ 0)
    (h : rq ^ 2 = κ * Q ^ 2 / (32 * Real.pi ^ 2)) :
    IsStationaryAction (sphericalMetric (reissnerNordstromProfile rs rq Λ)) Λ κ
      (electromagneticActionChange (sphericalMetric (reissnerNordstromProfile rs rq Λ))
        (coulombField Q)) := by
  have hF := solvesVacuumMaxwell_reissnerNordstrom rs rq Λ Q
  exact (isStationaryAction_electromagneticField_iff hF.antisymm hF.smooth hκ).2
    (satisfiesEinsteinEquation_reissnerNordstrom h)

end PhysicsMath.Relativity.BlackHoles
