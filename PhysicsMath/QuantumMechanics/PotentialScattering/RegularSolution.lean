module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import PhysicsMath.Mathematics.RadialLaplacianPointwise
public import PhysicsMath.Mathematics.SecondOrderParameter
public import PhysicsMath.QuantumMechanics.OneDimension.Stationary

/-!
# The s-wave in a potential of finite range, and its phase shift

A particle of mass `m` in space in a spherical potential `V(r)` that vanishes for `r > a`. With
`U = 2mV/ħ²` and the energy `E = ħ²e/2m`, a state of angular momentum zero is `ψ = u(r)/r` with

`u'' = (U - e) u`, `u(0) = 0`.

The **regular solution** is the one with `u'(0) = 1`. For `e = k² > 0` it is `A sin(kr + δ)` with
`A > 0` for `r ≥ a`; `δ` is the **phase shift**.

## Physical assumptions
- The time-independent Schrödinger equation with a real spherical potential of finite range, which
  may jump at `r = a` (so that the square well is included).
- The state is regular at the origin: `u(0) = 0`.
These describe the system; no postulate is added.

## Main definitions
- `ShortRangePotential`: the reduced potential `U` and its range `a`
- `ShortRangePotential.IsRegular P e u v`: `u` with the derivative `v` is the regular solution
- `ShortRangePotential.u`, `ShortRangePotential.du`: the regular solution
- `ShortRangePotential.IsPhaseShift P k δ`

## Main results
- `exists_isRegular`, `IsRegular.unique`: existence and uniqueness
- `isStationaryState`: it is a stationary state in the sense of `OneDimension/Stationary.lean`
- `laplacian_radial`: `u(r)/r` solves the Schrödinger equation in space
- `u_outside`: the form of the solution outside the range
- `exists_isPhaseShift`, `IsPhaseShift.eq_add_two_pi_mul`: the phase shift exists and is unique
  modulo `2π`

## Not covered
Higher angular momenta, potentials of long range (Coulomb), potentials that are singular at the
origin, and the completeness of the partial waves.

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §33 and §132
- H. Faxén, J. Holtsmark, *Beitrag zur Theorie des Durchganges langsamer Elektronen durch Gase*,
  Z. Phys. **45**, 307 (1927)
-/

@[expose] public section

open Set Real Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

/-- A spherical potential of finite range, in the reduced form `U = 2mV/ħ²`. -/
structure ShortRangePotential where
  /-- The reduced potential as a function of the distance from the centre. -/
  U : ℝ → ℝ
  /-- The range. -/
  range : ℝ
  /-- The range is positive. -/
  range_pos : 0 < range
  /-- Inside the range the potential is continuous, up to the edge. Negative arguments have no
  meaning. -/
  continuousOn : ContinuousOn U (Iic range)
  /-- Outside the range the potential vanishes. -/
  eq_zero : ∀ r, range < r → U r = 0

namespace ShortRangePotential

variable (P : ShortRangePotential) (e : ℝ)

/-- The continuous function that agrees with `U` up to the edge. -/
def extension (r : ℝ) : ℝ := P.U (min r P.range)

theorem continuous_extension : Continuous P.extension :=
  P.continuousOn.comp_continuous (continuous_id.min continuous_const) fun _ => min_le_right _ _

theorem extension_of_le {r : ℝ} (hr : r ≤ P.range) : P.extension r = P.U r := by
  rw [extension, min_eq_left hr]

theorem isRegularCoefficient : IsRegularCoefficient fun r => P.U r - e := by
  classical
  have h := (isRegularCoefficient_of_continuous
    (P.continuous_extension.sub (continuous_const (y := e)))).piecewise
    (isRegularCoefficient_of_continuous (q := fun _ => -e) continuous_const)
    (Iic P.range) measurableSet_Iic
  have E : (fun r => P.U r - e)
      = (Iic P.range).piecewise (fun r => P.extension r - e) fun _ => -e := by
    funext r
    by_cases hr : r ∈ Iic P.range
    · rw [piecewise_eq_of_mem _ _ _ hr, P.extension_of_le hr]
    · rw [piecewise_eq_of_notMem _ _ _ hr, P.eq_zero r (not_le.1 hr), zero_sub]
  rwa [E]

/-- **The regular solution** of `u'' = (U - e) u`: `u(0) = 0` and `u'(0) = 1`. -/
structure IsRegular (u v : ℝ → ℝ) : Prop where
  /-- The radial Schrödinger equation. -/
  solution : IsSecondOrderSolution (fun r => P.U r - e) u v
  /-- The wave function `u/r` is finite at the origin. -/
  zero : u 0 = 0
  /-- Normalization of the slope. -/
  one : v 0 = 1

/-- **Existence** of the regular solution. -/
theorem exists_isRegular : ∃ u v, P.IsRegular e u v := by
  have h₁ : HasSecondOrderSolutions ℝ fun r => P.extension r - e :=
    hasSecondOrderSolutions_of_continuous (P.continuous_extension.sub continuous_const)
  have h₂ : HasSecondOrderSolutions ℝ fun _ => -e :=
    hasSecondOrderSolutions_of_continuous continuous_const
  obtain ⟨u, v, h, h0, h1⟩ := h₁.piecewise h₂ P.range 0 0 1
  have E : (Iic P.range).piecewise (fun r => P.extension r - e) (fun _ => -e)
      = fun r => P.U r - e := by
    funext r
    by_cases hr : r ∈ Iic P.range
    · rw [piecewise_eq_of_mem _ _ _ hr, P.extension_of_le hr]
    · rw [piecewise_eq_of_notMem _ _ _ hr, P.eq_zero r (not_le.1 hr), zero_sub]
  rw [E] at h
  exact ⟨u, v, h, h0, h1⟩

/-- The regular solution of energy `e`. -/
noncomputable def u : ℝ → ℝ := (P.exists_isRegular e).choose

/-- The derivative of the regular solution. -/
noncomputable def du : ℝ → ℝ := (P.exists_isRegular e).choose_spec.choose

theorem isRegular : P.IsRegular e (P.u e) (P.du e) := (P.exists_isRegular e).choose_spec.choose_spec

theorem hasDerivAt_u (r : ℝ) : HasDerivAt (P.u e) (P.du e r) r :=
  (P.isRegular e).solution.hasDerivAt r

theorem continuous_u : Continuous (P.u e) := (P.isRegular e).solution.continuous

theorem continuous_du : Continuous (P.du e) := (P.isRegular e).solution.continuous_deriv

@[simp] theorem u_zero : P.u e 0 = 0 := (P.isRegular e).zero

@[simp] theorem du_zero : P.du e 0 = 1 := (P.isRegular e).one

/-- **Uniqueness** of the regular solution. -/
theorem IsRegular.unique {u v : ℝ → ℝ} (h : P.IsRegular e u v) : u = P.u e ∧ v = P.du e :=
  h.solution.ext (P.isRegular e).solution (P.isRegularCoefficient e) (x₀ := 0)
    (by rw [h.zero, u_zero]) (by rw [h.one, du_zero])

/-- The regular solution does not vanish identically. -/
theorem u_ne_zero : P.u e ≠ 0 := fun h => by
  have h1 := P.hasDerivAt_u e 0
  rw [h, du_zero] at h1
  exact zero_ne_one ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique h1)

/-! ### Inside the range -/

theorem exists_inside :
    ∃ u v : ℝ → ℝ, IsSecondOrderSolution (fun r => P.extension r - e) u v ∧ u 0 = 0 ∧ v 0 = 1 :=
  hasSecondOrderSolutions_of_continuous (P.continuous_extension.sub continuous_const) 0 0 1

/-- The solution for the continuous extension of the potential; inside the range it is the
regular solution. -/
noncomputable def inside : ℝ → ℝ := (P.exists_inside e).choose

/-- The derivative of `inside`. -/
noncomputable def dinside : ℝ → ℝ := (P.exists_inside e).choose_spec.choose

theorem inside_spec : IsSecondOrderSolution (fun r => P.extension r - e) (P.inside e) (P.dinside e)
    ∧ P.inside e 0 = 0 ∧ P.dinside e 0 = 1 := (P.exists_inside e).choose_spec.choose_spec

theorem u_eq_inside {r : ℝ} (hr : r ∈ Icc 0 P.range) :
    P.u e r = P.inside e r ∧ P.du e r = P.dinside e r :=
  (P.isRegular e).solution.eqOn_Icc_of_eq_left (P.inside_spec e).1 (P.isRegularCoefficient e)
    (b := 0) (c := P.range) (fun x hx => by simp only [P.extension_of_le hx.2.le])
    (by rw [u_zero, (P.inside_spec e).2.1]) (by rw [du_zero, (P.inside_spec e).2.2]) r hr

/-- Inside the range the regular solution depends continuously on the energy and the point. -/
theorem continuousOn_u_du :
    ContinuousOn (fun p : ℝ × ℝ => (P.u p.1 p.2, P.du p.1 p.2)) (univ ×ˢ Icc 0 P.range) := by
  refine (continuousOn_secondOrder_shift (U := P.inside) (V := P.dinside) P.continuous_extension
    (fun e => (P.inside_spec e).1) (fun e => (P.inside_spec e).2.1)
    (fun e => (P.inside_spec e).2.2)).congr fun p hp => ?_
  rw [(P.u_eq_inside p.1 hp.2).1, (P.u_eq_inside p.1 hp.2).2]

/-! ### Continuity in the energy and the point -/

theorem range_mem_Icc : P.range ∈ Icc 0 P.range := ⟨P.range_pos.le, le_rfl⟩

/-- The point of `[0, a]` that is nearest to `r`. It is used to extend the solution inside the
range to a continuous function of all radii. -/
def clamp (r : ℝ) : ℝ := max 0 (min r P.range)

theorem clamp_mem_Icc (r : ℝ) : P.clamp r ∈ Icc 0 P.range :=
  ⟨le_max_left _ _, max_le P.range_pos.le (min_le_right _ _)⟩

theorem clamp_of_mem {r : ℝ} (hr : r ∈ Icc 0 P.range) : P.clamp r = r := by
  rw [clamp, min_eq_left hr.2, max_eq_right hr.1]

theorem continuous_clamp : Continuous P.clamp :=
  continuous_const.max (continuous_id.min continuous_const)

section

variable {X : Type*} [TopologicalSpace X] {f g : X → ℝ}

theorem continuous_u_du_clamp (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (P.u (f x) (P.clamp (g x)), P.du (f x) (P.clamp (g x))) :=
  P.continuousOn_u_du.comp_continuous (f := fun x => (f x, P.clamp (g x)))
    (hf.prodMk (P.continuous_clamp.comp hg)) fun _ => ⟨mem_univ _, P.clamp_mem_Icc _⟩

theorem continuous_u_clamp (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => P.u (f x) (P.clamp (g x)) := (P.continuous_u_du_clamp hf hg).fst

theorem continuous_du_clamp (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => P.du (f x) (P.clamp (g x)) := (P.continuous_u_du_clamp hf hg).snd

/-- The value at the edge of the potential depends continuously on the energy. -/
theorem continuous_u_range (hf : Continuous f) : Continuous fun x => P.u (f x) P.range := by
  simpa only [P.clamp_of_mem P.range_mem_Icc] using
    P.continuous_u_clamp hf (continuous_const (y := P.range))

theorem continuous_du_range (hf : Continuous f) : Continuous fun x => P.du (f x) P.range := by
  simpa only [P.clamp_of_mem P.range_mem_Icc] using
    P.continuous_du_clamp hf (continuous_const (y := P.range))

/-- An integral over the range is continuous in a parameter, if the integrand is jointly
continuous after the radius is restricted to the range. -/
theorem continuous_integral_of_clamp {F : X → ℝ → ℝ}
    (h : Continuous fun p : X × ℝ => F p.1 (P.clamp p.2)) :
    Continuous fun x => ∫ r in (0 : ℝ)..P.range, F x r := by
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) (f := fun x r => F x (P.clamp r)) h 0 P.range).congr fun x =>
      intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le P.range_pos.le] at hr
  simp only [P.clamp_of_mem hr]

end

/-- Near a given energy the regular solution changes at most in proportion to the energy. -/
theorem exists_norm_u_sub_le (e₀ : ℝ) :
    ∃ C, ∀ e, |e - e₀| ≤ 1 → ∀ r ∈ Icc 0 P.range,
      ‖(P.u e r - P.u e₀ r, P.du e r - P.du e₀ r)‖ ≤ C * |e - e₀| := by
  obtain ⟨C, hC⟩ := exists_norm_sub_le_of_shift (U := P.inside) (V := P.dinside)
    P.continuous_extension (fun e => (P.inside_spec e).1) (fun e => (P.inside_spec e).2.1)
    (fun e => (P.inside_spec e).2.2) e₀ P.range
  refine ⟨C, fun e he r hr => ?_⟩
  rw [(P.u_eq_inside e hr).1, (P.u_eq_inside e hr).2, (P.u_eq_inside e₀ hr).1,
    (P.u_eq_inside e₀ hr).2]
  exact hC e he r hr

/-! ### The equation and the form outside the range -/

/-- Away from the edge of the potential the radial equation holds. -/
theorem hasDerivAt_du {r : ℝ} (hr0 : 0 < r) (hr : r ≠ P.range) :
    HasDerivAt (P.du e) ((P.U r - e) * P.u e r) r := by
  rcases lt_or_gt_of_ne hr with h | h
  · have hmem : r ∈ Icc 0 P.range := ⟨hr0.le, h.le⟩
    have key := (P.inside_spec e).1.hasDerivAt_deriv
      (P.continuous_extension.sub continuous_const) r
    rw [P.extension_of_le h.le, ← (P.u_eq_inside e hmem).1] at key
    refine key.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr0 h] with x hx
    exact (P.u_eq_inside e (Ioo_subset_Icc_self hx)).2
  · obtain ⟨η, ξ, hη, h0, h1⟩ := hasSecondOrderSolutions_of_continuous (E := ℝ)
      (q := fun _ => -e) continuous_const P.range (P.u e P.range) (P.du e P.range)
    have E := (P.isRegular e).solution.eqOn_Ici hη (P.isRegularCoefficient e) (b := P.range)
      (fun x hx => by rw [P.eq_zero x hx, zero_sub]) h0.symm h1.symm
    have key := hη.hasDerivAt_deriv continuous_const r
    rw [← E.1 (le_of_lt h)] at key
    rw [P.eq_zero r h, zero_sub]
    refine key.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact E.2 (le_of_lt hx)

/-- **The s-wave in space**: `ψ = u(r)/r` solves `Δψ = (U - e) ψ` away from the origin and from
the edge of the potential. -/
theorem laplacian_radial {x : Fin 3 → ℝ} (hx : x ≠ 0) (hxa : radius x ≠ P.range) :
    laplacian (fun y => P.u e (radius y) / radius y) x
      = (P.U (radius x) - e) * (P.u e (radius x) / radius x) := by
  have hr : 0 < radius x := radius_pos hx
  have h1 : ∀ᶠ r in 𝓝 (radius x), HasDerivAt (fun r => P.u e r / r)
      (P.du e r / r - P.u e r / r ^ 2) r := by
    filter_upwards [isOpen_ne.mem_nhds hr.ne'] with r hr
    refine ((P.hasDerivAt_u e r).div (hasDerivAt_id' r) hr).congr_deriv ?_
    field_simp
  have h2 : HasDerivAt (fun r => P.du e r / r - P.u e r / r ^ 2)
      ((P.U (radius x) - e) * P.u e (radius x) / radius x
        - 2 * P.du e (radius x) / radius x ^ 2 + 2 * P.u e (radius x) / radius x ^ 3)
      (radius x) := by
    refine (((P.hasDerivAt_du e hr hxa).div (hasDerivAt_id' _) hr.ne').sub
      ((P.hasDerivAt_u e _).div (hasDerivAt_pow 2 _) (pow_ne_zero 2 hr.ne'))).congr_deriv ?_
    field_simp
    ring
  rw [laplacian_comp_radius (u := fun r => P.u e r / r) hx h1 h2]
  push_cast
  field_simp
  ring

/-- **The stationary state** of `OneDimension/Stationary.lean` with the potential
`V = ħ²U/2m` and the energy `ħ²e/2m`. -/
theorem isStationaryState {m ħ : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) :
    OneDimension.IsStationaryState m ħ (fun r => ħ ^ 2 / (2 * m) * P.U r)
      (ħ ^ 2 * e / (2 * m)) (fun r => (P.u e r : ℂ)) fun r => (P.du e r : ℂ) := by
  have E : OneDimension.waveCoefficient m ħ (fun r => ħ ^ 2 / (2 * m) * P.U r)
      (ħ ^ 2 * e / (2 * m)) = fun r => P.U r - e := by
    funext r
    rw [OneDimension.waveCoefficient]
    field_simp
  unfold OneDimension.IsStationaryState
  rw [E]
  exact (P.isRegular e).solution.map Complex.ofRealCLM

variable {k : ℝ}

/-- `A sin δ` in terms of the values at the edge. -/
noncomputable def sinCoeff (k : ℝ) : ℝ :=
  P.u (k ^ 2) P.range * cos (k * P.range) - P.du (k ^ 2) P.range * sin (k * P.range) / k

/-- `A cos δ` in terms of the values at the edge. -/
noncomputable def cosCoeff (k : ℝ) : ℝ :=
  P.u (k ^ 2) P.range * sin (k * P.range) + P.du (k ^ 2) P.range * cos (k * P.range) / k

/-- **Outside the range** the solution is a free wave. -/
theorem u_outside (hk : k ≠ 0) {r : ℝ} (hr : P.range ≤ r) :
    P.u (k ^ 2) r = P.sinCoeff k * cos (k * r) + P.cosCoeff k * sin (k * r)
      ∧ P.du (k ^ 2) r = k * (P.cosCoeff k * cos (k * r) - P.sinCoeff k * sin (k * r)) := by
  have E := (P.isRegular (k ^ 2)).solution.eqOn_Ici
    (isSecondOrderSolution_real_cos P.range (P.u (k ^ 2) P.range) (P.du (k ^ 2) P.range) hk)
    (P.isRegularCoefficient _) (b := P.range) (fun x hx => by rw [P.eq_zero x hx, zero_sub])
    (by simp) (by simp)
  rw [E.1 hr, E.2 hr]
  have hc : cos (k * (r - P.range))
      = cos (k * r) * cos (k * P.range) + sin (k * r) * sin (k * P.range) := by
    rw [mul_sub, cos_sub]
  have hs : sin (k * (r - P.range))
      = sin (k * r) * cos (k * P.range) - cos (k * r) * sin (k * P.range) := by
    rw [mul_sub, sin_sub]
  simp only [sinCoeff, cosCoeff, hc, hs]
  constructor <;> field_simp <;> ring

theorem sinCoeff_sq_add_cosCoeff_sq (k : ℝ) :
    P.sinCoeff k ^ 2 + P.cosCoeff k ^ 2
      = P.u (k ^ 2) P.range ^ 2 + (P.du (k ^ 2) P.range / k) ^ 2 := by
  rw [sinCoeff, cosCoeff]
  linear_combination (P.u (k ^ 2) P.range ^ 2 + (P.du (k ^ 2) P.range / k) ^ 2)
    * sin_sq_add_cos_sq (k * P.range)

/-- The regular solution and its derivative do not vanish together. -/
theorem u_du_ne_zero (r : ℝ) : P.u e r ≠ 0 ∨ P.du e r ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  exact P.u_ne_zero e ((P.isRegular e).solution.ext (isSecondOrderSolution_zero _)
    (P.isRegularCoefficient e) (x₀ := r) h.1 h.2).1

/-- `u'² + c u²` never vanishes for `c > 0`. -/
theorem du_sq_add_mul_u_sq_pos {c : ℝ} (hc : 0 < c) (r : ℝ) :
    0 < P.du e r ^ 2 + c * P.u e r ^ 2 := by
  rcases P.u_du_ne_zero e r with h | h
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hc (pow_two_pos_of_ne_zero h))
  · exact add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero h) (mul_nonneg hc.le (sq_nonneg _))

theorem sinCoeff_sq_add_cosCoeff_sq_pos (hk : k ≠ 0) :
    0 < P.sinCoeff k ^ 2 + P.cosCoeff k ^ 2 := by
  rw [sinCoeff_sq_add_cosCoeff_sq]
  rcases P.u_du_ne_zero (k ^ 2) P.range with h | h
  · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

/-! ### The phase shift -/

/-- **`δ` is a phase shift** at the wave number `k`: outside the range the regular solution is
`A sin(kr + δ)` with `A > 0`. -/
def IsPhaseShift (k δ : ℝ) : Prop :=
  ∃ A > 0, ∀ r, P.range ≤ r → P.u (k ^ 2) r = A * sin (k * r + δ)

theorem isPhaseShift_iff (hk : 0 < k) {δ : ℝ} :
    P.IsPhaseShift k δ ↔
      ∃ A > 0, P.sinCoeff k = A * sin δ ∧ P.cosCoeff k = A * cos δ := by
  constructor
  · rintro ⟨A, hA, h⟩
    refine ⟨A, hA, ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (k * P.range / (2 * π))
    set r : ℝ := n * (2 * π) / k with hr
    have hkr : k * r = n * (2 * π) := by rw [hr]; field_simp
    have hra : P.range ≤ r := by
      rw [hr, le_div_iff₀ hk, mul_comm]
      exact (div_le_iff₀ two_pi_pos).1 hn
    set r' : ℝ := r + π / 2 / k with hr'
    have hkr' : k * r' = π / 2 + n * (2 * π) := by rw [hr', mul_add, hkr]; field_simp; ring
    have hra' : P.range ≤ r' := hra.trans (le_add_of_nonneg_right (by positivity))
    have h1 := h r hra
    have h2 := h r' hra'
    have hsin : sin (n * (2 * π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 n
    rw [(P.u_outside hk.ne' hra).1, hkr, cos_nat_mul_two_pi, hsin, add_comm _ δ,
      sin_add_nat_mul_two_pi] at h1
    rw [(P.u_outside hk.ne' hra').1, hkr', cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi,
      cos_pi_div_two, sin_pi_div_two, add_right_comm, sin_add_nat_mul_two_pi, add_comm _ δ,
      sin_add_pi_div_two] at h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  · rintro ⟨A, hA, hs, hc⟩
    refine ⟨A, hA, fun r hr => ?_⟩
    rw [(P.u_outside hk.ne' hr).1, hs, hc, sin_add]
    ring

/-- **A phase shift exists.** -/
theorem exists_isPhaseShift (hk : 0 < k) : ∃ δ, P.IsPhaseShift k δ := by
  set z : ℂ := ⟨P.cosCoeff k, P.sinCoeff k⟩ with hz
  have hz0 : z ≠ 0 := fun h => by
    have h1 : P.cosCoeff k = 0 := congrArg Complex.re h
    have h2 : P.sinCoeff k = 0 := congrArg Complex.im h
    have := P.sinCoeff_sq_add_cosCoeff_sq_pos hk.ne'
    rw [h1, h2] at this
    norm_num at this
  refine ⟨z.arg, (P.isPhaseShift_iff hk).2 ⟨‖z‖, norm_pos_iff.2 hz0, ?_, ?_⟩⟩
  · exact (Complex.norm_mul_sin_arg z).symm
  · exact (Complex.norm_mul_cos_arg z).symm

/-- **The phase shift is unique modulo `2π`.** -/
theorem IsPhaseShift.eq_add_two_pi_mul (hk : 0 < k) {δ δ' : ℝ} (h : P.IsPhaseShift k δ)
    (h' : P.IsPhaseShift k δ') : ∃ n : ℤ, δ' = δ + 2 * π * n := by
  obtain ⟨A, hA, hs, hc⟩ := (P.isPhaseShift_iff hk).1 h
  obtain ⟨B, hB, hs', hc'⟩ := (P.isPhaseShift_iff hk).1 h'
  have hsq : A ^ 2 = B ^ 2 := by
    have e1 : A ^ 2 = P.sinCoeff k ^ 2 + P.cosCoeff k ^ 2 := by
      rw [hs, hc]
      linear_combination -A ^ 2 * sin_sq_add_cos_sq δ
    have e2 : B ^ 2 = P.sinCoeff k ^ 2 + P.cosCoeff k ^ 2 := by
      rw [hs', hc']
      linear_combination -B ^ 2 * sin_sq_add_cos_sq δ'
    rw [e1, e2]
  have hAB : A = B := (pow_left_inj₀ hA.le hB.le two_ne_zero).1 hsq
  subst hAB
  have e : (δ' : Angle) = (δ : Angle) := Angle.cos_sin_inj
    (mul_left_cancel₀ hA.ne' (hc'.symm.trans hc)) (mul_left_cancel₀ hA.ne' (hs'.symm.trans hs))
  obtain ⟨n, hn⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 e
  exact ⟨n, by linear_combination hn⟩

end ShortRangePotential

end PhysicsMath.QuantumMechanics.PotentialScattering
