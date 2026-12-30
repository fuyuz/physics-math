module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv
public import PhysicsMath.Relativity.BlackHoles.Rotating.EquatorialOrbits

/-!
# Circular orbits around a rotating black hole and the last stable one

The circles `u = 0`, `r = const` with constant velocity `(u^v, 0, 0, u^φ)` are geodesics exactly if
`M (u^v - a u^φ)² = r³ (u^φ)²`, so `Ω = u^φ/u^v = ±√M/(r^{3/2} ± a √M)` (Kepler's third law). The
formulas are written for the orbit with `Ω = √M/(r^{3/2} + a √M)`: it goes in the sense of the
rotation for `a > 0` and against it for `a < 0`; the other orbit is its mirror image, `a → -a`.

With `Z = 1 - 3M/r + 2 a √M/r^{3/2} > 0` the orbit is timelike, with the energy
`E = (1 - 2M/r + a √M/r^{3/2})/√Z`; the orbit of light has `r^{3/2} - 3 M √r + 2 a √M = 0`. The
orbit is stable against radial perturbations exactly if `r² - 6 M r + 8 a √(M r) - 3 a² > 0`. The
**last stable orbit** is `6 M` for `a = 0`, `M` for `a = M`, `9 M` for `a = -M`, and it decreases
with `a`. On the way there a body radiates `1 - √(8/9) = 5.7 %` of its energy for `a = 0` and
`1 - 1/√3 = 42.3 %` for `a = M`.

## Physical assumptions
- Free fall follows geodesics. Test particles and light: their own gravity is neglected. That a
  body slowly spirals from circle to circle down to the last stable one, so that the difference of
  the energies is radiated, is an input (an approximation for a small body).

## Main definitions
- `kerrCircle`, `kerrKeplerOmega`, `kerrCircularZ`, `kerrCircularVelocity`
- `kerrCircularEnergy`, `kerrCircularAngularMomentum`, `kerrMarginal`

## Main results
- `isGeodesic_kerrCircle_iff`, `kerr_circle_omega_iff`
- `kerrCircularVelocity_spec`, `kerrCircularVelocity_mirror_spec`, `kerr_photon_orbit_iff`
- `deriv_deriv_kerrRadialPotential_circular`
- `kerrMarginal_existsUnique`, `kerrMarginal_antitone`
- `kerrCircularEnergy_sq_of_marginal`, `tendsto_kerrCircularEnergy_extremal`

## Not covered
Orbits outside the equatorial plane, and the stability against perturbations out of the plane.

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

private theorem exists_sqrts (hM : 0 ≤ M) (hr : 0 < r) :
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
  obtain ⟨m, q, hm, hq, hMm, hrq⟩ := exists_sqrts hM hr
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
  obtain ⟨m, q, hm, hq, hMm, hrq⟩ := exists_sqrts hM hr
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

/-! ### Stability and the last stable orbit -/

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
  obtain ⟨m, q, hm, hq, hMm, hrq⟩ := exists_sqrts hM hr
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
  obtain ⟨m, q, hm, hq, hMm, hrq⟩ := exists_sqrts hM hr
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
