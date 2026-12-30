module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Relativity.BlackHoles.Rotating.EquatorialOrbits

/-!
# Circular orbits around a rotating black hole

The circles `u = 0`, `r = const` with constant velocity `(u^v, 0, 0, u^φ)` are geodesics exactly if
`M (u^v - a u^φ)² = r³ (u^φ)²`, so `Ω = u^φ/u^v = ±√M/(r^{3/2} ± a √M)` (Kepler's third law). The
formulas are written for the orbit with `Ω = √M/(r^{3/2} + a √M)`: it goes in the sense of the
rotation for `a > 0` and against it for `a < 0`; the other orbit is its mirror image, `a → -a`.

With `Z = 1 - 3M/r + 2 a √M/r^{3/2} > 0` the orbit is timelike, with the energy
`E = (1 - 2M/r + a √M/r^{3/2})/√Z`; the orbit of light has `r^{3/2} - 3 M √r + 2 a √M = 0`.
Stability is in `LastStableOrbit.lean`.

## Physical assumptions
- Free fall follows geodesics. Test particles and light: their own gravity is neglected.

## Main definitions
- `kerrCircle`, `kerrKeplerOmega`, `kerrCircularZ`, `kerrCircularVelocity`
- `kerrCircularEnergy`, `kerrCircularAngularMomentum`

## Main results
- `isGeodesic_kerrCircle_iff`, `kerr_circle_omega_iff`
- `kerrCircularVelocity_spec`, `kerrCircularVelocity_mirror_spec`, `kerr_photon_orbit_iff`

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

variable {M a r w₀ w₃ v₀ φ₀ : ℝ}

/-- The circle `u = 0`, `r = const`, run with the constant velocity `(w₀, 0, 0, w₃)`. -/
def kerrCircle (v₀ r φ₀ w₀ w₃ : ℝ) (l : ℝ) : Fin 4 → ℝ := ![v₀ + w₀ * l, r, 0, φ₀ + w₃ * l]

private theorem hasDerivAt_kerrCircle (l : ℝ) :
    HasDerivAt (kerrCircle v₀ r φ₀ w₀ w₃) ![w₀, 0, 0, w₃] l := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;> simp only [kerrCircle, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · simpa using ((hasDerivAt_id' l).const_mul w₀).const_add v₀
  · exact hasDerivAt_const l r
  · exact hasDerivAt_const l (0 : ℝ)
  · simpa using ((hasDerivAt_id' l).const_mul w₃).const_add φ₀

private theorem kerrCircle_mem (hr : r ≠ 0) (l : ℝ) :
    kerrCircle v₀ r φ₀ w₀ w₃ l ∈ kerrDomain a := by
  refine ⟨?_, ?_⟩
  · simpa [kerrCircle, kerrSigma] using pow_two_pos_of_ne_zero hr
  · simp [kerrCircle]

/-- The acceleration term of a circle: `Γ u u` is a multiple of `(r² + a², Δ, 0, a)`. -/
private theorem geodesicTerm_circle {y : Fin 4 → ℝ} (hr : y 1 ≠ 0) (hu : y 2 = 0) :
    geodesicTerm (kerrMetric M a) y ![w₀, 0, 0, w₃]
      = ((M * (w₀ - a * w₃) ^ 2 - y 1 ^ 3 * w₃ ^ 2) / y 1 ^ 4)
        • ![y 1 ^ 2 + a ^ 2, kerrDelta M a (y 1), 0, a] := by
  have hy : y ∈ (kerrMetric M a).domain := by
    refine ⟨?_, by simp [hu]⟩
    simpa [kerrSigma, hu] using pow_two_pos_of_ne_zero hr
  ext i
  simp only [geodesicTerm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four, christoffel_kerrMetric hy, hu]
  fin_cases i <;> simp [kerrChristoffel, kerrSigma, kerrDelta] <;> field_simp <;> ring

/-- **A circle in the equatorial plane is a geodesic** exactly for
`M (w₀ - a w₃)² = r³ w₃²`. -/
theorem isGeodesic_kerrCircle_iff (hr : r ≠ 0) :
    IsGeodesic (kerrMetric M a) (kerrCircle v₀ r φ₀ w₀ w₃)
      ↔ M * (w₀ - a * w₃) ^ 2 = r ^ 3 * w₃ ^ 2 := by
  set x := kerrCircle v₀ r φ₀ w₀ w₃ with hx
  have hd : deriv x = fun _ => ![w₀, 0, 0, w₃] := funext fun l => (hasDerivAt_kerrCircle l).deriv
  have hterm : ∀ l, geodesicTerm (kerrMetric M a) (x l) (deriv x l)
      = ((M * (w₀ - a * w₃) ^ 2 - r ^ 3 * w₃ ^ 2) / r ^ 4)
        • ![r ^ 2 + a ^ 2, kerrDelta M a r, 0, a] := fun l => by
    have h1 : x l 1 = r := by simp [hx, kerrCircle]
    have h2 : x l 2 = 0 := by simp [hx, kerrCircle]
    rw [hd, geodesicTerm_circle (by rwa [h1]) h2, h1]
  have hzero : ∀ l : ℝ, HasDerivAt (deriv x) 0 l := fun l => by
    rw [hd]
    exact hasDerivAt_const l _
  constructor
  · intro h
    have h0 := (h.equation 0).unique (hzero 0)
    rw [neg_eq_zero, hterm] at h0
    have h00 := congrFun h0 0
    have hpos : r ^ 2 + a ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero hr) (sq_nonneg a)).ne'
    simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, Pi.zero_apply, mul_eq_zero,
      or_iff_left hpos, div_eq_zero_iff, or_iff_left (pow_ne_zero 4 hr), sub_eq_zero] at h00
    exact h00
  · intro h
    refine ⟨?_, fun l => kerrCircle_mem hr l, fun l => ?_⟩
    · refine contDiff_pi.2 fun i => ?_
      fin_cases i <;> simp only [hx, kerrCircle, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
    · refine (hzero l).congr_deriv ?_
      rw [hterm, h, sub_self, zero_div, zero_smul, neg_zero]

/-- The angular velocity `Ω = √M/(r^{3/2} + a √M)` of a circular orbit (Kepler's third law), in
units of `1/length`. -/
noncomputable def kerrKeplerOmega (M a r : ℝ) : ℝ := √M / (r * √r + a * √M)

/-- The two angular velocities of the circles that are geodesics: `√M/(r^{3/2} + a √M)` and
`-√M/(r^{3/2} - a √M)`. -/
theorem kerr_circle_omega_iff (hM : 0 ≤ M) (hr : 0 ≤ r) (hp : r * √r + a * √M ≠ 0)
    (hn : r * √r - a * √M ≠ 0) (Ω : ℝ) :
    M * (1 - a * Ω) ^ 2 = r ^ 3 * Ω ^ 2
      ↔ Ω = kerrKeplerOmega M a r ∨ Ω = -kerrKeplerOmega M (-a) r := by
  have e : M * (1 - a * Ω) ^ 2 = r ^ 3 * Ω ^ 2
      ↔ (√M * (1 - a * Ω)) ^ 2 = (r * √r * Ω) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM, Real.sq_sqrt hr]
    ring_nf
  have h1 : √M * (1 - a * Ω) = r * √r * Ω ↔ Ω = kerrKeplerOmega M a r := by
    rw [kerrKeplerOmega, eq_div_iff hp]
    constructor <;> intro h <;> linear_combination -h
  have h2 : √M * (1 - a * Ω) = -(r * √r * Ω) ↔ Ω = -kerrKeplerOmega M (-a) r := by
    rw [kerrKeplerOmega, neg_mul, ← sub_eq_add_neg, ← neg_div, eq_div_iff hn]
    constructor <;> intro h <;> linear_combination h
  rw [e, sq_eq_sq_iff_eq_or_eq_neg, h1, h2]

/-- `Z = 1 - 3M/r + 2 a √M/r^{3/2}`; the circular orbit is timelike for `Z > 0`. -/
noncomputable def kerrCircularZ (M a r : ℝ) : ℝ := 1 - 3 * M / r + 2 * a * √M / (r * √r)

/-- The velocity `(u^v, 0, 0, u^φ)` of the circular orbit of a body with proper time as
parameter. -/
noncomputable def kerrCircularVelocity (M a r : ℝ) : Fin 4 → ℝ :=
  ![(r * √r + a * √M) / (r * √r * √(kerrCircularZ M a r)), 0, 0,
    √M / (r * √r * √(kerrCircularZ M a r))]

/-- The energy per mass `E = (1 - 2M/r + a √M/r^{3/2})/√Z` of a circular orbit (in units of
`c²`). -/
noncomputable def kerrCircularEnergy (M a r : ℝ) : ℝ :=
  (1 - 2 * M / r + a * √M / (r * √r)) / √(kerrCircularZ M a r)

/-- The angular momentum per mass `L = √M (r² - 2 a √(M r) + a²)/(r^{3/2} √Z)` of a circular
orbit. -/
noncomputable def kerrCircularAngularMomentum (M a r : ℝ) : ℝ :=
  √M * (r ^ 2 - 2 * a * √M * √r + a ^ 2) / (r * √r * √(kerrCircularZ M a r))

/-- The square roots that occur in the formulas of the orbits. -/
theorem exists_kerr_sqrts (hM : 0 ≤ M) (hr : 0 < r) :
    ∃ m q : ℝ, 0 ≤ m ∧ 0 < q ∧ M = m ^ 2 ∧ r = q ^ 2 :=
  ⟨√M, √r, Real.sqrt_nonneg _, Real.sqrt_pos.2 hr, (Real.sq_sqrt hM).symm,
    (Real.sq_sqrt hr.le).symm⟩

/-- **The circular orbit of a body**: for `Z > 0` the circle with the velocity
`kerrCircularVelocity` is a geodesic, run with proper time, with the energy and angular momentum
above. -/
theorem kerrCircularVelocity_spec (hM : 0 ≤ M) (hr : 0 < r) (hZ : 0 < kerrCircularZ M a r)
    (v₀ φ₀ : ℝ) :
    let w := kerrCircularVelocity M a r
    let y := kerrCircle v₀ r φ₀ (w 0) (w 3) 0
    IsGeodesic (kerrMetric M a) (kerrCircle v₀ r φ₀ (w 0) (w 3))
      ∧ w ⬝ᵥ (kerrMatrix M a r 0 *ᵥ w) = 1
      ∧ kerrEnergy M a y w = kerrCircularEnergy M a r
      ∧ kerrAngularMomentum M a y w = kerrCircularAngularMomentum M a r := by
  obtain ⟨m, q, hm, hq, hMm, hrq⟩ := exists_kerr_sqrts hM hr
  have hsM : √M = m := by rw [hMm, Real.sqrt_sq hm]
  have hsr : √r = q := by rw [hrq, Real.sqrt_sq hq.le]
  intro w y
  have hy1 : y 1 = r := by simp [y, kerrCircle]
  have hy2 : y 2 = 0 := by simp [y, kerrCircle]
  set z := √(kerrCircularZ M a r) with hz
  have hz0 : z ≠ 0 := (Real.sqrt_pos.2 hZ).ne'
  have hz2 : z ^ 2 = 1 - 3 * m ^ 2 / q ^ 2 + 2 * a * m / (q ^ 2 * q) := by
    rw [hz, Real.sq_sqrt hZ.le, kerrCircularZ, hsM, hsr, hMm, hrq]
  have hz2' : z ^ 2 * q ^ 3 = q ^ 3 - 3 * m ^ 2 * q + 2 * a * m := by
    rw [hz2]
    field_simp
  have hw0 : w 0 = (q ^ 2 * q + a * m) / (q ^ 2 * q * z) := by
    simp [w, kerrCircularVelocity, ← hz, hsM, hsr]
    rw [hrq]
  have hw3 : w 3 = m / (q ^ 2 * q * z) := by
    simp [w, kerrCircularVelocity, ← hz, hsM, hsr]
    rw [hrq]
  have hw : w = ![w 0, 0, 0, w 3] := by
    ext i
    fin_cases i <;> simp [w, kerrCircularVelocity]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isGeodesic_kerrCircle_iff hr.ne', hw0, hw3]
    simp only [hMm, hrq]
    field_simp
    ring
  · rw [hw]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta, hw0,
      hw3]
    simp only [hMm, hrq]
    field_simp
    linear_combination -q ^ 7 * hz2'
  · rw [kerrEnergy, hy1, hy2, hw, kerrCircularEnergy, ← hz, hsM, hsr]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, kerrSigma, hw0, hw3]
    simp only [hMm, hrq]
    field_simp
    ring
  · rw [kerrAngularMomentum, hy1, hy2, hw, kerrCircularAngularMomentum, ← hz, hsM, hsr]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta, hw0,
      hw3]
    simp only [hMm, hrq]
    field_simp
    ring

/-- **The circular orbit against the rotation** is the mirror image: the formulas with `-a`, and
the velocity `u^φ` and the angular momentum with the opposite sign. -/
theorem kerrCircularVelocity_mirror_spec (hM : 0 ≤ M) (hr : 0 < r)
    (hZ : 0 < kerrCircularZ M (-a) r) (v₀ φ₀ : ℝ) :
    let w := kerrCircularVelocity M (-a) r
    let w' : Fin 4 → ℝ := ![w 0, 0, 0, -w 3]
    let y := kerrCircle v₀ r φ₀ (w 0) (-w 3) 0
    IsGeodesic (kerrMetric M a) (kerrCircle v₀ r φ₀ (w 0) (-w 3))
      ∧ w' ⬝ᵥ (kerrMatrix M a r 0 *ᵥ w') = 1
      ∧ kerrEnergy M a y w' = kerrCircularEnergy M (-a) r
      ∧ kerrAngularMomentum M a y w' = -kerrCircularAngularMomentum M (-a) r := by
  intro w w' y
  obtain ⟨hgeo, hnorm, hE, hL⟩ := kerrCircularVelocity_spec hM hr hZ v₀ (-φ₀)
  have hw : kerrCircularVelocity M (-a) r = ![w 0, 0, 0, w 3] := by
    ext i
    fin_cases i <;> simp [w, kerrCircularVelocity]
  have hy1 : y 1 = r := by simp [y, kerrCircle]
  have hy2 : y 2 = 0 := by simp [y, kerrCircle]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isGeodesic_kerrCircle_iff hr.ne'] at hgeo ⊢
    linear_combination hgeo
  · rw [← hnorm]
    rw [hw]
    simp [w', dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta]
    ring
  · rw [← hE]
    rw [hw]
    simp [w', kerrEnergy, hy1, hy2, kerrCircle, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      kerrMatrix, kerrSigma]
    ring
  · rw [← hL]
    rw [hw]
    simp [w', kerrAngularMomentum, hy1, hy2, kerrCircle, dotProduct, Matrix.mulVec,
      Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta]
    ring

/-- **The circular orbit of light**: the circle with `Ω = √M/(r^{3/2} + a √M)` is null exactly for
`r^{3/2} - 3 M √r + 2 a √M = 0`. -/
theorem kerr_photon_orbit_iff (hM : 0 ≤ M) (hr : 0 < r) (h : r * √r + a * √M ≠ 0) :
    ![1, 0, 0, kerrKeplerOmega M a r] ⬝ᵥ
        (kerrMatrix M a r 0 *ᵥ ![1, 0, 0, kerrKeplerOmega M a r]) = 0
      ↔ r * √r - 3 * M * √r + 2 * a * √M = 0 := by
  obtain ⟨m, q, hm, hq, hMm, hrq⟩ := exists_kerr_sqrts hM hr
  have hsM : √M = m := by rw [hMm, Real.sqrt_sq hm]
  have hsr : √r = q := by rw [hrq, Real.sqrt_sq hq.le]
  rw [hsM, hsr, hrq] at h
  have h' : q ^ 2 * q + a * m ≠ 0 := fun h0 => h (by linear_combination h0)
  have h'' : q ^ 3 + m * a ≠ 0 := fun h0 => h' (by linear_combination h0)
  have e : ![1, 0, 0, kerrKeplerOmega M a r] ⬝ᵥ
      (kerrMatrix M a r 0 *ᵥ ![1, 0, 0, kerrKeplerOmega M a r])
      = q ^ 3 * (q ^ 3 - 3 * m ^ 2 * q + 2 * a * m) / (q ^ 2 * q + a * m) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta,
      kerrKeplerOmega, hsM, hsr]
    simp only [hMm, hrq]
    field_simp
    ring
  have e' : r * √r - 3 * M * √r + 2 * a * √M = q ^ 3 - 3 * m ^ 2 * q + 2 * a * m := by
    rw [hsM, hsr, hrq, hMm]
    ring
  rw [e, e', div_eq_zero_iff, or_iff_left (pow_ne_zero 2 h'), mul_eq_zero,
    or_iff_right (pow_ne_zero 3 hq.ne')]

end PhysicsMath.Relativity.BlackHoles
