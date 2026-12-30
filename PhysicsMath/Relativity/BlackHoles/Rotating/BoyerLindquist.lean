module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.PseudoRiemannian.CoordinateChange
public import PhysicsMath.Mathematics.PseudoRiemannian.Coordinates
public import PhysicsMath.Relativity.BlackHoles.Rotating.Horizons
public import PhysicsMath.Relativity.BlackHoles.Rotating.Vacuum

/-!
# The coordinates of Boyer and Lindquist

Outside the outer horizon of a black hole with `|a| < M` the change of coordinates

`v = t + F(r)`, `φ = φ_BL + G(r)`, `F' = (r² + a²)/Δ`, `G' = a/Δ`

brings Kerr's metric of `Metric.lean` into the form of Boyer and Lindquist in `(t, r, u, φ_BL)`,

- `g_tt = 1 - 2 M r/Σ`, `g_tφ = 2 M a r (1 - u²)/Σ`, `g_rr = -Σ/Δ`, `g_uu = -Σ/(1 - u²)`,
- `g_φφ = -(1 - u²) (r² + a² + 2 M a² r (1 - u²)/Σ)`.

So this metric has no Ricci curvature. Far from the hole `g_tt = 1 - 2M/r + O(1/r³)` and
`g_tφ = 2 M a (1 - u²)/r + O(1/r³)`: the mass is `M` and the angular momentum `J = M a`.

## Physical assumptions
- Einstein's equation in the vacuum is what is verified.

## Main definitions
- `kerrBLMatrix`, `kerrTortoise`, `kerrTwist`, `kerrBLMap`, `kerrBoyerLindquist`

## Main results
- `kerrBoyerLindquist_pullback`, `ricci_kerrBoyerLindquist`,
  `satisfiesEinsteinEquation_kerrBoyerLindquist`
- `kerrBLMatrix_tt_farField`, `kerrBLMatrix_tφ_farField`

## Not covered
The extremal case `|a| = M` and the region inside the horizon.

## References
- R. H. Boyer, R. W. Lindquist, *Maximal Analytic Extension of the Kerr Metric*, J. Math. Phys. 8,
  265 (1967), doi 10.1063/1.1705193
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Asymptotics PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

/-- The components of Kerr's metric in the coordinates `(t, r, u, φ)` of **Boyer and
Lindquist**. -/
noncomputable def kerrBLMatrix (M a r u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 - 2 * M * r / kerrSigma a r u, 0, 0, 2 * M * a * r * (1 - u ^ 2) / kerrSigma a r u;
    0, -kerrSigma a r u / kerrDelta M a r, 0, 0;
    0, 0, -kerrSigma a r u / (1 - u ^ 2), 0;
    2 * M * a * r * (1 - u ^ 2) / kerrSigma a r u, 0, 0,
      -(1 - u ^ 2) * (r ^ 2 + a ^ 2 + 2 * M * a ^ 2 * r * (1 - u ^ 2) / kerrSigma a r u)]

/-- The primitive `F` of `(r² + a²)/Δ`. -/
noncomputable def kerrTortoise (M a r : ℝ) : ℝ :=
  r + 2 * M / (kerrRPlus M a - kerrRMinus M a)
    * (kerrRPlus M a * Real.log (r - kerrRPlus M a)
      - kerrRMinus M a * Real.log (r - kerrRMinus M a))

/-- The primitive `G` of `a/Δ`. -/
noncomputable def kerrTwist (M a r : ℝ) : ℝ :=
  a / (kerrRPlus M a - kerrRMinus M a)
    * (Real.log (r - kerrRPlus M a) - Real.log (r - kerrRMinus M a))

variable {M a r u : ℝ}

private theorem horizon_facts (h : a ^ 2 < M ^ 2) (hr : kerrRPlus M a < r) :
    r - kerrRPlus M a ≠ 0 ∧ r - kerrRMinus M a ≠ 0 ∧ kerrRPlus M a - kerrRMinus M a ≠ 0 := by
  have hs : 0 < √(M ^ 2 - a ^ 2) := Real.sqrt_pos.2 (sub_pos.2 h)
  have hlt : kerrRMinus M a < kerrRPlus M a := by
    unfold kerrRMinus kerrRPlus
    linarith
  exact ⟨(sub_pos.2 hr).ne', (sub_pos.2 (hlt.trans hr)).ne', (sub_pos.2 hlt).ne'⟩

/-- Outside the outer horizon `Δ > 0`. -/
theorem kerrDelta_pos_of_outside (h : a ^ 2 < M ^ 2) (hr : kerrRPlus M a < r) :
    0 < kerrDelta M a r := by
  rw [kerrDelta_eq_mul h.le]
  exact mul_pos (sub_pos.2 hr) (sub_pos.2 ((kerrRMinus_le_kerrRPlus M a).trans_lt hr))

theorem hasDerivAt_kerrTortoise (h : a ^ 2 < M ^ 2) (hr : kerrRPlus M a < r) :
    HasDerivAt (kerrTortoise M a) ((r ^ 2 + a ^ 2) / kerrDelta M a r) r := by
  obtain ⟨h1, h2, h3⟩ := horizon_facts h hr
  have hl : ∀ c : ℝ, r - c ≠ 0 → HasDerivAt (fun s => Real.log (s - c)) (r - c)⁻¹ r :=
    fun c hc => by simpa using ((hasDerivAt_id' r).sub_const c).log hc
  refine ((hasDerivAt_id' r).fun_add ((((hl _ h1).const_mul (kerrRPlus M a)).fun_sub
    ((hl _ h2).const_mul (kerrRMinus M a))).const_mul
      (2 * M / (kerrRPlus M a - kerrRMinus M a)))).congr_deriv ?_
  have hsum : kerrRPlus M a + kerrRMinus M a = 2 * M := by
    unfold kerrRPlus kerrRMinus
    ring
  have hprod : kerrRPlus M a * kerrRMinus M a = a ^ 2 := by
    unfold kerrRPlus kerrRMinus
    linear_combination -Real.sq_sqrt (sub_nonneg.2 h.le)
  rw [kerrDelta_eq_mul h.le, ← hprod, ← hsum]
  field_simp
  ring

theorem hasDerivAt_kerrTwist (h : a ^ 2 < M ^ 2) (hr : kerrRPlus M a < r) :
    HasDerivAt (kerrTwist M a) (a / kerrDelta M a r) r := by
  obtain ⟨h1, h2, h3⟩ := horizon_facts h hr
  have hl : ∀ c : ℝ, r - c ≠ 0 → HasDerivAt (fun s => Real.log (s - c)) (r - c)⁻¹ r :=
    fun c hc => by simpa using ((hasDerivAt_id' r).sub_const c).log hc
  refine (((hl _ h1).fun_sub (hl _ h2)).const_mul
    (a / (kerrRPlus M a - kerrRMinus M a))).congr_deriv ?_
  rw [kerrDelta_eq_mul h.le]
  field_simp
  ring

private theorem contDiffAt_log_sub {c : ℝ} (hc : r - c ≠ 0) :
    ContDiffAt ℝ ∞ (fun s => Real.log (s - c)) r :=
  (contDiffAt_id.sub contDiffAt_const).log hc

private theorem contDiffAt_primitives (h : a ^ 2 < M ^ 2) (hr : kerrRPlus M a < r) :
    ContDiffAt ℝ ∞ (kerrTortoise M a) r ∧ ContDiffAt ℝ ∞ (kerrTwist M a) r := by
  obtain ⟨h1, h2, -⟩ := horizon_facts h hr
  exact ⟨contDiffAt_id.add (contDiffAt_const.mul
      ((contDiffAt_const.mul (contDiffAt_log_sub h1)).sub
        (contDiffAt_const.mul (contDiffAt_log_sub h2)))),
    contDiffAt_const.mul ((contDiffAt_log_sub h1).sub (contDiffAt_log_sub h2))⟩

/-- The old coordinates `(v, r, u, φ)` as functions of those of Boyer and Lindquist. -/
noncomputable def kerrBLMap (M a : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![y 0 + kerrTortoise M a (y 1), y 1, y 2, y 3 + kerrTwist M a (y 1)]

private theorem jacobian_kerrBLMap (h : a ^ 2 < M ^ 2) {y : Fin 4 → ℝ} (hr : kerrRPlus M a < y 1) :
    jacobian (kerrBLMap M a) y
      = !![1, (y 1 ^ 2 + a ^ 2) / kerrDelta M a (y 1), 0, 0; 0, 1, 0, 0; 0, 0, 1, 0;
          0, a / kerrDelta M a (y 1), 0, 1] := by
  have hc : ∀ k j : Fin 4, partialDeriv j (fun z : Fin 4 → ℝ => z k) y = if j = k then 1 else 0 :=
    fun k j => partialDeriv_coord (F := fun s => s) (hasDerivAt_id' (y k)) j
  have hsum : ∀ (k j : Fin 4) (F : ℝ → ℝ) (F' : ℝ), HasDerivAt F F' (y 1) →
      partialDeriv j (fun z : Fin 4 → ℝ => z k + F (z 1)) y
        = (if j = k then 1 else 0) + (if j = 1 then F' else 0) := fun k j F F' hF => by
    rw [partialDeriv_add (differentiableAt_apply k y), hc, partialDeriv_coord hF]
    exact hF.differentiableAt.comp y (differentiableAt_apply 1 y)
  ext i j
  fin_cases i <;> simp only [jacobian, Matrix.of_apply, kerrBLMap, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [hsum 0 j _ _ (hasDerivAt_kerrTortoise h hr)]
    fin_cases j <;> simp
  · rw [hc]
    fin_cases j <;> simp
  · rw [hc]
    fin_cases j <;> simp
  · rw [hsum 3 j _ _ (hasDerivAt_kerrTwist h hr)]
    fin_cases j <;> simp

/-- The region `r > r_+`, `|u| < 1` outside the horizon. -/
def kerrExteriorDomain (M a : ℝ) : Set (Fin 4 → ℝ) := {y | kerrRPlus M a < y 1 ∧ y 2 ^ 2 < 1}

theorem isOpen_kerrExteriorDomain (M a : ℝ) : IsOpen (kerrExteriorDomain M a) :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_lt ((continuous_apply 2).pow 2) continuous_const)

/-- The change of coordinates from those of Boyer and Lindquist to the ingoing ones of
`Metric.lean`, outside the horizon of a hole with `|a| < M`. -/
noncomputable def kerrBoyerLindquist (M a : ℝ) (hM : 0 ≤ M) (h : a ^ 2 < M ^ 2) :
    (kerrMetric M a).CoordChange where
  domain := kerrExteriorDomain M a
  isOpen_domain := isOpen_kerrExteriorDomain M a
  toFun := kerrBLMap M a
  smooth y hy i := by
    have hk : ∀ k : Fin 4, ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z k) y := fun k =>
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) k).contDiffAt
    obtain ⟨hF, hG⟩ := contDiffAt_primitives h hy.1
    fin_cases i
    · exact (hk 0).add (ContDiffAt.comp (g := kerrTortoise M a) (f := fun z : Fin 4 → ℝ => z 1) y
        hF (hk 1))
    · exact hk 1
    · exact hk 2
    · exact (hk 3).add (ContDiffAt.comp (g := kerrTwist M a) (f := fun z : Fin 4 → ℝ => z 1) y
        hG (hk 1))
  mapsTo y hy := by
    refine ⟨?_, hy.2⟩
    have hr : 0 < y 1 := by
      refine lt_of_le_of_lt ?_ hy.1
      exact add_nonneg hM (Real.sqrt_nonneg _)
    change 0 < kerrSigma a (y 1) (y 2)
    exact add_pos_of_pos_of_nonneg (pow_pos hr 2) (by positivity)
  det_ne_zero y hy := by
    rw [jacobian_kerrBLMap h hy.1]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- **Outside the horizon Kerr's metric has the form of Boyer and Lindquist.** -/
theorem kerrBoyerLindquist_pullback (hM : 0 ≤ M) (h : a ^ 2 < M ^ 2) {y : Fin 4 → ℝ}
    (hy : y ∈ kerrExteriorDomain M a) :
    ((kerrMetric M a).pullback (kerrBoyerLindquist M a hM h)).toFun y
      = kerrBLMatrix M a (y 1) (y 2) := by
  have hS : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pow_pos (lt_of_le_of_lt
      (add_nonneg hM (Real.sqrt_nonneg _)) hy.1) 2) (by positivity)).ne'
  have hu : 1 - y 2 ^ 2 ≠ 0 := (sub_pos.2 hy.2).ne'
  have hD := (kerrDelta_pos_of_outside h hy.1).ne'
  have e : kerrMatrix M a (kerrBLMap M a y 1) (kerrBLMap M a y 2) = kerrMatrix M a (y 1) (y 2) := by
    simp [kerrBLMap]
  change (jacobian (kerrBLMap M a) y)ᵀ * kerrMatrix M a (kerrBLMap M a y 1) (kerrBLMap M a y 2)
    * jacobian (kerrBLMap M a) y = _
  rw [e, jacobian_kerrBLMap h hy.1]
  generalize hΔ : kerrDelta M a (y 1) = D at hD ⊢
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [kerrMatrix, kerrBLMatrix, kerrSigma, hΔ] <;>
    generalize hT : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 = T at * <;> field_simp <;> subst hT hΔ <;>
    unfold kerrDelta <;> ring

/-- **The metric of Boyer and Lindquist has no Ricci curvature.** -/
theorem ricci_kerrBoyerLindquist (hM : 0 ≤ M) (h : a ^ 2 < M ^ 2) {y : Fin 4 → ℝ}
    (hy : y ∈ kerrExteriorDomain M a) :
    ((kerrMetric M a).pullback (kerrBoyerLindquist M a hM h)).ricci y = 0 := by
  rw [(kerrMetric M a).ricci_pullback _ hy,
    ricci_kerrMetric ((kerrBoyerLindquist M a hM h).mapsTo y hy), Matrix.mul_zero,
    Matrix.zero_mul]

/-- The metric of Boyer and Lindquist solves Einstein's equation in the vacuum. -/
theorem satisfiesEinsteinEquation_kerrBoyerLindquist (hM : 0 ≤ M) (h : a ^ 2 < M ^ 2) (κ : ℝ) :
    SatisfiesEinsteinEquation ((kerrMetric M a).pullback (kerrBoyerLindquist M a hM h)) 0 κ 0 :=
  fun x hx => by
    rw [(einstein_eq_zero_iff_ricci_eq_zero (by norm_num) hx).2
      (ricci_kerrBoyerLindquist hM h hx)]
    simp

/-! ### Far from the hole -/

private theorem isBigO_inv_cube_of_le {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ᶠ r in atTop, |f r| ≤ C / r ^ 3) : f =O[atTop] fun r => (r ^ 3)⁻¹ := by
  refine IsBigO.of_bound C ((h.and (eventually_gt_atTop 0)).mono fun r ⟨hr, h0⟩ => ?_)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos h0 3)),
    ← div_eq_mul_inv]

private theorem abs_div_sigma_sub_le (hr : 0 < r) (hu : u ^ 2 ≤ 1) :
    |r / kerrSigma a r u - 1 / r| ≤ a ^ 2 / r ^ 3 := by
  have hS : 0 < kerrSigma a r u := add_pos_of_pos_of_nonneg (pow_pos hr 2) (by positivity)
  have e : r / kerrSigma a r u - 1 / r = -(a ^ 2 * u ^ 2 / (r * kerrSigma a r u)) := by
    unfold kerrSigma at hS ⊢
    have := hS.ne'
    field_simp
    ring
  rw [e, abs_neg, abs_of_nonneg (div_nonneg (by positivity) (mul_pos hr hS).le)]
  refine div_le_div₀ (sq_nonneg a) (mul_le_of_le_one_right (sq_nonneg a) hu) (pow_pos hr 3) ?_
  have : r ^ 2 ≤ kerrSigma a r u := le_add_of_nonneg_right (by positivity)
  calc r ^ 3 = r * r ^ 2 := by ring
    _ ≤ r * kerrSigma a r u := mul_le_mul_of_nonneg_left this hr.le

/-- **The mass**: `g_tt = 1 - 2M/r + O(1/r³)`. -/
theorem kerrBLMatrix_tt_farField (M a : ℝ) (hu : u ^ 2 ≤ 1) :
    (fun r => kerrBLMatrix M a r u 0 0 - (1 - 2 * M / r)) =O[atTop] fun r => (r ^ 3)⁻¹ := by
  refine isBigO_inv_cube_of_le (C := |2 * M| * a ^ 2) ((eventually_gt_atTop 0).mono fun r hr => ?_)
  have e : kerrBLMatrix M a r u 0 0 - (1 - 2 * M / r)
      = -(2 * M) * (r / kerrSigma a r u - 1 / r) := by
    simp [kerrBLMatrix]
    ring
  rw [e, abs_mul, abs_neg, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (abs_div_sigma_sub_le hr hu) (abs_nonneg _)

/-- **The angular momentum** `J = M a`: `g_tφ = 2 J (1 - u²)/r + O(1/r³)`. -/
theorem kerrBLMatrix_tφ_farField (M a : ℝ) (hu : u ^ 2 ≤ 1) :
    (fun r => kerrBLMatrix M a r u 0 3 - 2 * (M * a) * (1 - u ^ 2) / r)
      =O[atTop] fun r => (r ^ 3)⁻¹ := by
  refine isBigO_inv_cube_of_le (C := |2 * (M * a) * (1 - u ^ 2)| * a ^ 2)
    ((eventually_gt_atTop 0).mono fun r hr => ?_)
  have e : kerrBLMatrix M a r u 0 3 - 2 * (M * a) * (1 - u ^ 2) / r
      = 2 * (M * a) * (1 - u ^ 2) * (r / kerrSigma a r u - 1 / r) := by
    simp [kerrBLMatrix]
    ring
  rw [e, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (abs_div_sigma_sub_le hr hu) (abs_nonneg _)

end PhysicsMath.Relativity.BlackHoles
