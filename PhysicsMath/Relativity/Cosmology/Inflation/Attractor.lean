module

public import Mathlib.Analysis.Calculus.Darboux
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.InverseOnOpen
public import PhysicsMath.Relativity.Cosmology.Inflation.ScalarField

/-!
# The inflationary attractor

In a flat universe with a scalar field, `H` is a function of `φ` as long as `φ'` does not vanish,
with `φ' = -(2/κ) H_φ` and the Hamilton–Jacobi equation `H_φ² = (3κ/2) H² - (κ²/2) V(φ)`
(Salopek and Bond). Two solutions of this equation in the same potential with `H_φ < 0` and `H > 0`
approach each other as `φ` grows: their difference obeys
`(H₁ - H₂)_φ = (3κ/2) (H₁ + H₂)/(H₁_φ + H₂_φ) (H₁ - H₂)`, so that
`|H₁ - H₂|` decreases at least by `e^(-3 ∫ min(dN₁, dN₂))`, where
`dN_i/dφ = -κ H_i/(2 H_i_φ)` counts the e-folds of the solution `i`. If `V ≥ 0`, one of the two
rates is the smaller one everywhere, and `|H₁ - H₂|` decreases at least by `e^(-3 min(N₁, N₂))`.
No slow-roll approximation is made.

The case `H_φ > 0`, with `φ` decreasing, is that of the field `-φ` in the potential `V(-φ)`.

## Physical assumptions
- Einstein's equation, through `FriedmannEquations`.

## Inputs
The symmetric form of the metric and a homogeneous scalar field with the potential `V`.

## Main definitions
- `hubbleOfField`, `efoldsPerField`, `IsHamiltonJacobi`

## Main results
- `continuousOn_deriv_scalarField`: `φ'` is continuous for `κ ≠ 0`
- `hubbleOfField_isHamiltonJacobi`
- `integral_efoldsPerField_eq_log`: `∫ dN/dφ = log (a₂/a₁)`
- `IsHamiltonJacobi.sub_eq_mul_exp`
- `IsHamiltonJacobi.abs_sub_le_exp_integral_min`, `IsHamiltonJacobi.abs_sub_le_exp_min`

## Not covered
Spatial curvature, turning points of the field and perturbations that depend on the position.

## References
- D. S. Salopek, J. R. Bond, *Nonlinear evolution of long-wavelength metric fluctuations in
  inflationary models*, Phys. Rev. D 42, 3936 (1990)
-/

@[expose] public section

open Set Real Filter Function MeasureTheory intervalIntegral PhysicsMath.Mathematics
open scoped Topology Interval ContDiff

namespace PhysicsMath.Relativity.Cosmology

/-- The Hubble rate as a function of the field: `𝓗(φ(t)) = H(t)` for `t ∈ s`. -/
noncomputable def hubbleOfField (a : ScaleFactor) (φ : ℝ → ℝ) (s : Set ℝ) (u : ℝ) : ℝ :=
  hubbleRate a (invFunOn φ s u)

/-- The number of **e-folds per unit of the field**, `dN/dφ = -κ 𝓗/(2 𝓗_φ)`. -/
noncomputable def efoldsPerField (κ : ℝ) (H D : ℝ → ℝ) (u : ℝ) : ℝ := -(κ * H u) / (2 * D u)

/-- `H` with the derivative `D = H_φ` solves the **Hamilton–Jacobi equation**
`H_φ² = (3κ/2) H² - (κ²/2) V(φ)` at the values `u` of the field. -/
def IsHamiltonJacobi (κ : ℝ) (V H D : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ u ∈ S, HasDerivAt H (D u) u ∧ D u ^ 2 = 3 * κ / 2 * H u ^ 2 - κ ^ 2 / 2 * V u

variable {a : ScaleFactor} {κ t t₁ t₂ : ℝ} {V φ : ℝ → ℝ} {s : Set ℝ}

/-! ### From the Friedmann equations to the Hamilton–Jacobi equation -/

-- by Rolle's theorem a field with `φ' ≠ 0` takes no value twice
private theorem injOn_field (hs' : IsPreconnected s) (hφ : ∀ t ∈ s, DifferentiableAt ℝ φ t)
    (h0 : ∀ t ∈ s, deriv φ t ≠ 0) : InjOn φ s := by
  intro x hx y hy hxy
  by_contra hne
  have key : ∀ x ∈ s, ∀ y ∈ s, x < y → φ x = φ y → False := fun x hx y hy hlt h => by
    have hsub : Icc x y ⊆ s := hs'.Icc_subset hx hy
    obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero hlt
      (fun t ht => (hφ t (hsub ht)).continuousAt.continuousWithinAt) h
    exact h0 c (hsub (Ioo_subset_Icc_self hc)) hd
  rcases lt_or_gt_of_ne hne with h | h
  · exact key x hx y hy h hxy
  · exact key y hy x hx h hxy.symm

/-- The Friedmann equations make `φ'` continuous for `κ ≠ 0`: `φ'² = -2 H'/κ`, and the sign of
`φ'` is constant. -/
theorem continuousOn_deriv_scalarField (hs' : IsPreconnected s) (hsa : s ⊆ a.times)
    (hF : ∀ t ∈ s, FriedmannEquations a 0 0 κ (fieldEnergyDensity V φ) (fieldPressure V φ) t)
    (hφ : ∀ t ∈ s, DifferentiableAt ℝ φ t) (h0 : ∀ t ∈ s, deriv φ t ≠ 0) (hκ : κ ≠ 0) :
    ContinuousOn (deriv φ) s := by
  set c : ℝ → ℝ := fun t => -(2 / κ) * (deriv (deriv a.toFun) t / a.toFun t - hubbleRate a t ^ 2)
    with hc
  have hcc : ContinuousOn c s := by
    have h1 : ContinuousOn (deriv (deriv a.toFun)) a.times :=
      (a.contDiffOn_deriv.deriv_of_isOpen (m := ∞) a.isOpen_times le_rfl).continuousOn
    have h2 : ContinuousOn (hubbleRate a) a.times :=
      HasDerivAt.continuousOn fun t ht => hasDerivAt_hubbleRate a ht
    exact (continuousOn_const.mul (((h1.div a.smooth.continuousOn fun t ht => a.ne_zero ht).sub
      (h2.pow 2)).mono hsa))
  have hsq : ∀ t ∈ s, deriv φ t ^ 2 = c t := fun t ht => by
    have h := hasDerivAt_hubbleRate_scalarField (hF t ht) (hsa ht)
    rw [zero_div, add_zero] at h
    simp only [hc, (hasDerivAt_hubbleRate a (hsa ht)).unique h]
    field_simp
  have hsign := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hs'.ordConnected.convex
    (fun t ht => (hφ t ht).hasDerivAt.hasDerivWithinAt) h0
  rcases hsign with h | h
  · refine hcc.sqrt.neg.congr fun t ht => ?_
    simp only [Pi.neg_apply, ← hsq t ht, sqrt_sq_eq_abs, abs_of_neg (h t ht), neg_neg]
  · refine hcc.sqrt.congr fun t ht => ?_
    simp only [← hsq t ht, sqrt_sq (h t ht).le]

/-- **The Hubble rate as a function of the field** satisfies `𝓗_φ = -κ φ'/2`, that is,
`φ' = -(2/κ) 𝓗_φ`, and the Hamilton–Jacobi equation on the values of the field. -/
theorem hubbleOfField_isHamiltonJacobi (hs : IsOpen s) (hs' : IsPreconnected s)
    (hsa : s ⊆ a.times)
    (hF : ∀ t ∈ s, FriedmannEquations a 0 0 κ (fieldEnergyDensity V φ) (fieldPressure V φ) t)
    (hφ : ∀ t ∈ s, DifferentiableAt ℝ φ t) (h0 : ∀ t ∈ s, deriv φ t ≠ 0) :
    IsOpen (φ '' s) ∧ (∀ t ∈ s, hubbleOfField a φ s (φ t) = hubbleRate a t) ∧
      IsHamiltonJacobi κ V (hubbleOfField a φ s)
        (fun u => -(κ * deriv φ (invFunOn φ s u)) / 2) (φ '' s) := by
  have hinj := injOn_field hs' hφ h0
  have hd : ∀ t ∈ s, HasDerivAt φ (deriv φ t) t := fun t ht => (hφ t ht).hasDerivAt
  refine ⟨isOpen_image_of_injOn hs (HasDerivAt.continuousOn hd) hinj, fun t ht => ?_, ?_⟩
  · rw [hubbleOfField, hinj.leftInvOn_invFunOn ht]
  rintro _ ⟨t, ht, rfl⟩
  have hinv : invFunOn φ s (φ t) = t := hinj.leftInvOn_invFunOn ht
  have hH := hasDerivAt_hubbleRate_scalarField (hF t ht) (hsa ht)
  rw [zero_div, add_zero] at hH
  have hi := hasDerivAt_invFunOn hs hinj hd h0 (mem_image_of_mem φ ht)
  rw [hinv] at hi
  refine ⟨?_, ?_⟩
  · have h := HasDerivAt.comp (φ t) (h₂ := hubbleRate a) (h := invFunOn φ s)
      (by rwa [hinv]) hi
    refine h.congr_deriv ?_
    have := h0 t ht
    simp only [hinv]
    field_simp
  · have h1 := (hF t ht).first_hubbleRate
    rw [mul_zero, zero_div, add_zero, sub_zero, fieldEnergyDensity] at h1
    simp only [hubbleOfField, hinv]
    linear_combination (-(κ / 2)) * h1

/-- **The e-folds counted in the field** are those of the scale factor: along a solution with
`φ' ≠ 0`, `∫_{φ(t₁)}^{φ(t₂)} dN/dφ = log a(t₂) - log a(t₁)`. -/
theorem integral_efoldsPerField_eq_log (hs : IsOpen s) (hs' : IsPreconnected s)
    (hsa : s ⊆ a.times)
    (hF : ∀ t ∈ s, FriedmannEquations a 0 0 κ (fieldEnergyDensity V φ) (fieldPressure V φ) t)
    (hφ : ∀ t ∈ s, DifferentiableAt ℝ φ t) (hne : ∀ t ∈ s, deriv φ t ≠ 0) (hκ : κ ≠ 0)
    (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    ∫ u in φ t₁..φ t₂,
        efoldsPerField κ (hubbleOfField a φ s) (fun u => -(κ * deriv φ (invFunOn φ s u)) / 2) u
      = log (a.toFun t₂) - log (a.toFun t₁) := by
  have hinj := injOn_field hs' hφ hne
  obtain ⟨hopen, -, hHJ⟩ := hubbleOfField_isHamiltonJacobi hs hs' hsa hF hφ hne
  have hφc := continuousOn_deriv_scalarField hs' hsa hF hφ hne hκ
  set n := efoldsPerField κ (hubbleOfField a φ s)
    (fun u => -(κ * deriv φ (invFunOn φ s u)) / 2) with hn
  have hnc : ContinuousOn n (φ '' s) := by
    have hinvc : ContinuousOn (invFunOn φ s) (φ '' s) := fun u hu =>
      (continuousAt_invFunOn hs (fun t ht => (hφ t ht).continuousAt.continuousWithinAt) hinj
        hu).continuousWithinAt
    have hDc : ContinuousOn (fun u => -(κ * deriv φ (invFunOn φ s u)) / 2) (φ '' s) :=
      ((hφc.comp hinvc fun u hu => invFunOn_mem hu).const_smul κ).neg.div_const 2
    refine ((HasDerivAt.continuousOn fun u hu => (hHJ u hu).1).const_smul κ).neg.div
      (hDc.const_smul (2 : ℝ)) fun u hu => ?_
    have := hne _ (invFunOn_mem hu)
    exact mul_ne_zero two_ne_zero (div_ne_zero (neg_ne_zero.2 (mul_ne_zero hκ this)) two_ne_zero)
  have himg : IsPreconnected (φ '' s) :=
    hs'.image φ fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hd : ∀ t ∈ s, HasDerivAt (fun t => (∫ u in φ t₁..φ t, n u) - log (a.toFun t)) 0 t := by
    intro t ht
    have hmem := mem_image_of_mem φ ht
    have hsub : uIcc (φ t₁) (φ t) ⊆ φ '' s :=
      himg.ordConnected.uIcc_subset (mem_image_of_mem φ h₁) hmem
    have h := (integral_hasDerivAt_right (hnc.mono hsub).intervalIntegrable
      (hnc.stronglyMeasurableAtFilter hopen _ hmem)
      (hnc.continuousAt (hopen.mem_nhds hmem))).comp t (hφ t ht).hasDerivAt
    refine (h.fun_sub ((a.hasDerivAt (hsa ht)).log (a.ne_zero (hsa ht)))).congr_deriv ?_
    have hinv : invFunOn φ s (φ t) = t := hinj.leftInvOn_invFunOn ht
    simp only [hn, efoldsPerField, hubbleOfField, hinv, hubbleRate]
    have := hne t ht
    field_simp
    ring
  have h := hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) h₂ h₁
  simp only [integral_same] at h
  linarith

/-! ### Two solutions in the same potential -/

variable {H₁ H₂ D₁ D₂ : ℝ → ℝ} {u₀ u₁ : ℝ}

/-- The coefficient of the equation of the difference. -/
private noncomputable def rate (κ : ℝ) (H₁ H₂ D₁ D₂ : ℝ → ℝ) (u : ℝ) : ℝ :=
  3 * κ / 2 * (H₁ u + H₂ u) / (D₁ u + D₂ u)

private theorem continuousOn_derivative {H D : ℝ → ℝ} {S : Set ℝ}
    (h : IsHamiltonJacobi κ V H D S) (hV : ContinuousOn V S) (hD : ∀ u ∈ S, D u < 0) :
    ContinuousOn H S ∧ ContinuousOn D S := by
  have hH : ContinuousOn H S := HasDerivAt.continuousOn fun u hu => (h u hu).1
  refine ⟨hH, ?_⟩
  refine (((continuousOn_const (c := 3 * κ / 2)).mul (hH.pow 2)).sub
    ((continuousOn_const (c := κ ^ 2 / 2)).mul hV)).sqrt.neg.congr fun u hu => ?_
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  rw [← (h u hu).2, sqrt_sq_eq_abs, abs_of_neg (hD u hu), neg_neg]

/-- **The difference of two solutions** of the Hamilton–Jacobi equation:
`H₁ - H₂` at `u₁` is its value at `u₀` times
`exp ∫ (3κ/2) (H₁ + H₂)/(H₁_φ + H₂_φ) dφ`. -/
theorem IsHamiltonJacobi.sub_eq_mul_exp (h₁ : IsHamiltonJacobi κ V H₁ D₁ (Icc u₀ u₁))
    (h₂ : IsHamiltonJacobi κ V H₂ D₂ (Icc u₀ u₁)) (hV : ContinuousOn V (Icc u₀ u₁))
    (hD₁ : ∀ u ∈ Icc u₀ u₁, D₁ u < 0) (hD₂ : ∀ u ∈ Icc u₀ u₁, D₂ u < 0) {u : ℝ}
    (hu : u ∈ Icc u₀ u₁) :
    H₁ u - H₂ u = (H₁ u₀ - H₂ u₀)
      * exp (∫ x in u₀..u, 3 * κ / 2 * (H₁ x + H₂ x) / (D₁ x + D₂ x)) := by
  have h₀ : u₀ ∈ Icc u₀ u₁ := left_mem_Icc.2 (hu.1.trans hu.2)
  obtain ⟨hH₁, hc₁⟩ := continuousOn_derivative h₁ hV hD₁
  obtain ⟨hH₂, hc₂⟩ := continuousOn_derivative h₂ hV hD₂
  have hsum : ∀ x ∈ Icc u₀ u₁, D₁ x + D₂ x ≠ 0 := fun x hx =>
    (add_neg (hD₁ x hx) (hD₂ x hx)).ne
  have hc : ContinuousOn (rate κ H₁ H₂ D₁ D₂) (Icc u₀ u₁) :=
    ((hH₁.add hH₂).const_smul (3 * κ / 2)).div (hc₁.add hc₂) hsum
  set I : ℝ → ℝ := fun x => ∫ y in u₀..x, rate κ H₁ H₂ D₁ D₂ y with hI
  have hIc : ContinuousOn I (Icc u₀ u₁) := by
    have := continuousOn_primitive_interval (μ := volume) (f := rate κ H₁ H₂ D₁ D₂)
      (a := u₀) (b := u₁) (by
        rw [uIcc_of_le (hu.1.trans hu.2)]
        exact hc.integrableOn_Icc)
    rwa [uIcc_of_le (hu.1.trans hu.2)] at this
  have hId : ∀ x ∈ Ioo u₀ u₁, HasDerivAt I (rate κ H₁ H₂ D₁ D₂ x) x := fun x hx => by
    have hsub : uIcc u₀ x ⊆ Icc u₀ u₁ := uIcc_subset_Icc h₀ (Ioo_subset_Icc_self hx)
    exact integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
      ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hx)
      (hc.continuousAt (Icc_mem_nhds hx.1 hx.2))
  set F : ℝ → ℝ := fun x => (H₁ x - H₂ x) * exp (-I x) with hF
  have hFd : ∀ x ∈ Ioo u₀ u₁, HasDerivAt F 0 x := fun x hx => by
    have hx' := Ioo_subset_Icc_self hx
    refine (((h₁ x hx').1.fun_sub (h₂ x hx').1).fun_mul (hId x hx).fun_neg.exp).congr_deriv ?_
    have hdiff : D₁ x - D₂ x = rate κ H₁ H₂ D₁ D₂ x * (H₁ x - H₂ x) := by
      have := hsum x hx'
      rw [rate, div_mul_eq_mul_div, eq_div_iff this]
      linear_combination (h₁ x hx').2 - (h₂ x hx').2
    rw [hdiff]
    ring
  have hFc : ContinuousOn F (Icc u₀ u₁) := (hH₁.sub hH₂).mul hIc.neg.rexp
  have hconst : F u = F u₀ := by
    rcases hu.1.eq_or_lt with h | h
    · rw [h]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) h
      (hFc.mono (Icc_subset_Icc_right hu.2))
      (fun x hx => hFd x ⟨hx.1, hx.2.trans_le hu.2⟩)
    rw [eq_comm, div_eq_zero_iff, sub_eq_zero] at hslope
    exact hslope.resolve_right (sub_pos.2 h).ne'
  have h0 : I u₀ = 0 := integral_same
  simp only [hF, h0, neg_zero, exp_zero, mul_one] at hconst
  change H₁ u - H₂ u = (H₁ u₀ - H₂ u₀) * exp (I u)
  rw [← hconst, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

private theorem continuousOn_efolds {H D : ℝ → ℝ} (h : IsHamiltonJacobi κ V H D (Icc u₀ u₁))
    (hV : ContinuousOn V (Icc u₀ u₁)) (hD : ∀ u ∈ Icc u₀ u₁, D u < 0) :
    ContinuousOn (efoldsPerField κ H D) (Icc u₀ u₁) := by
  obtain ⟨hH, hc⟩ := continuousOn_derivative h hV hD
  exact (hH.const_smul κ).neg.div (hc.const_smul (2 : ℝ)) fun u hu =>
    mul_ne_zero two_ne_zero (hD u hu).ne

/-- **The inflationary attractor**: `|H₁ - H₂|` decreases at least by the factor
`exp (-3 ∫ min(dN₁/dφ, dN₂/dφ) dφ)`. -/
theorem IsHamiltonJacobi.abs_sub_le_exp_integral_min
    (h₁ : IsHamiltonJacobi κ V H₁ D₁ (Icc u₀ u₁)) (h₂ : IsHamiltonJacobi κ V H₂ D₂ (Icc u₀ u₁))
    (hV : ContinuousOn V (Icc u₀ u₁)) (hD₁ : ∀ u ∈ Icc u₀ u₁, D₁ u < 0)
    (hD₂ : ∀ u ∈ Icc u₀ u₁, D₂ u < 0) (hu : u₀ ≤ u₁) :
    |H₁ u₁ - H₂ u₁| ≤ |H₁ u₀ - H₂ u₀|
      * exp (-3 * ∫ u in u₀..u₁, min (efoldsPerField κ H₁ D₁ u) (efoldsPerField κ H₂ D₂ u)) := by
  rw [h₁.sub_eq_mul_exp h₂ hV hD₁ hD₂ (right_mem_Icc.2 hu), abs_mul, abs_exp]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (abs_nonneg _)
  rw [← intervalIntegral.integral_const_mul]
  obtain ⟨hH₁, hc₁⟩ := continuousOn_derivative h₁ hV hD₁
  obtain ⟨hH₂, hc₂⟩ := continuousOn_derivative h₂ hV hD₂
  have hc : ContinuousOn (rate κ H₁ H₂ D₁ D₂) (Icc u₀ u₁) :=
    ((hH₁.add hH₂).const_smul (3 * κ / 2)).div (hc₁.add hc₂) fun x hx =>
      (add_neg (hD₁ x hx) (hD₂ x hx)).ne
  have hm := (continuousOn_const (c := (-3 : ℝ))).mul
    ((continuousOn_efolds h₁ hV hD₁).inf (continuousOn_efolds h₂ hV hD₂))
  refine integral_mono_on (f := rate κ H₁ H₂ D₁ D₂) hu (hc.intervalIntegrable_of_Icc hu)
    (hm.intervalIntegrable_of_Icc hu) fun u hu => ?_
  -- the quotient of the sums lies above the smaller quotient
  set m := min (efoldsPerField κ H₁ D₁ u) (efoldsPerField κ H₂ D₂ u) with hm'
  have key : ∀ {H D : ℝ → ℝ}, D u < 0 → m ≤ efoldsPerField κ H D u →
      2 * -(D u) * m ≤ κ * H u := fun {H D} hD h => by
    rw [efoldsPerField, ← neg_div_neg_eq, neg_neg, le_div_iff₀ (by linarith)] at h
    linarith
  have k1 := key (hD₁ u hu) (min_le_left _ _)
  have k2 := key (hD₂ u hu) (min_le_right _ _)
  have hneg : D₁ u + D₂ u < 0 := add_neg (hD₁ u hu) (hD₂ u hu)
  rw [rate, div_le_iff_of_neg hneg]
  nlinarith

/-- **The attractor with the numbers of e-folds**: for `V ≥ 0` and `H > 0`, `|H₁ - H₂|` decreases at
least by the factor `e^(-3 min(N₁, N₂))`. -/
theorem IsHamiltonJacobi.abs_sub_le_exp_min
    (h₁ : IsHamiltonJacobi κ V H₁ D₁ (Icc u₀ u₁)) (h₂ : IsHamiltonJacobi κ V H₂ D₂ (Icc u₀ u₁))
    (hV : ContinuousOn V (Icc u₀ u₁)) (hV0 : ∀ u ∈ Icc u₀ u₁, 0 ≤ V u)
    (hH₁ : ∀ u ∈ Icc u₀ u₁, 0 < H₁ u) (hH₂ : ∀ u ∈ Icc u₀ u₁, 0 < H₂ u)
    (hD₁ : ∀ u ∈ Icc u₀ u₁, D₁ u < 0) (hD₂ : ∀ u ∈ Icc u₀ u₁, D₂ u < 0) (hκ : 0 ≤ κ)
    (hu : u₀ ≤ u₁) :
    |H₁ u₁ - H₂ u₁| ≤ |H₁ u₀ - H₂ u₀|
      * exp (-3 * min (∫ u in u₀..u₁, efoldsPerField κ H₁ D₁ u)
          (∫ u in u₀..u₁, efoldsPerField κ H₂ D₂ u)) := by
  -- it suffices to treat `H₂ < H₁`
  have key : ∀ {H₁ H₂ D₁ D₂ : ℝ → ℝ}, IsHamiltonJacobi κ V H₁ D₁ (Icc u₀ u₁) →
      IsHamiltonJacobi κ V H₂ D₂ (Icc u₀ u₁) → (∀ u ∈ Icc u₀ u₁, 0 < H₁ u) →
      (∀ u ∈ Icc u₀ u₁, 0 < H₂ u) → (∀ u ∈ Icc u₀ u₁, D₁ u < 0) →
      (∀ u ∈ Icc u₀ u₁, D₂ u < 0) → H₂ u₀ < H₁ u₀ →
      |H₁ u₁ - H₂ u₁| ≤ |H₁ u₀ - H₂ u₀|
        * exp (-3 * ∫ u in u₀..u₁, efoldsPerField κ H₁ D₁ u) := by
    intro H₁ H₂ D₁ D₂ h₁ h₂ hH₁ hH₂ hD₁ hD₂ hlt
    have h := h₁.abs_sub_le_exp_integral_min h₂ hV hD₁ hD₂ hu
    have hmin : EqOn (fun u => min (efoldsPerField κ H₁ D₁ u) (efoldsPerField κ H₂ D₂ u))
        (efoldsPerField κ H₁ D₁) (uIcc u₀ u₁) := fun u hu' => by
      rw [uIcc_of_le hu] at hu'
      refine min_eq_left ?_
      have hgt : H₂ u < H₁ u := by
        have := h₁.sub_eq_mul_exp h₂ hV hD₁ hD₂ hu'
        have := mul_pos (sub_pos.2 hlt)
          (exp_pos (∫ x in u₀..u, 3 * κ / 2 * (H₁ x + H₂ x) / (D₁ x + D₂ x)))
        linarith
      have hp₁ := hH₁ u hu'
      have hp₂ := hH₂ u hu'
      have hd₁ : 0 < -D₁ u := neg_pos.2 (hD₁ u hu')
      have hd₂ : 0 < -D₂ u := neg_pos.2 (hD₂ u hu')
      -- `H₁/|H₁_φ| ≤ H₂/|H₂_φ|`
      have hsq : (H₁ u * -D₂ u) ^ 2 ≤ (H₂ u * -D₁ u) ^ 2 := by
        have e : (H₂ u * -D₁ u) ^ 2 - (H₁ u * -D₂ u) ^ 2
            = κ ^ 2 / 2 * V u * ((H₁ u - H₂ u) * (H₁ u + H₂ u)) := by
          rw [mul_pow, mul_pow, neg_sq, neg_sq, (h₁ u hu').2, (h₂ u hu').2]
          ring
        have : 0 ≤ κ ^ 2 / 2 * V u * ((H₁ u - H₂ u) * (H₁ u + H₂ u)) :=
          mul_nonneg (mul_nonneg (by positivity) (hV0 u hu'))
            (mul_nonneg (sub_pos.2 hgt).le (add_pos hp₁ hp₂).le)
        linarith
      have hle := (pow_le_pow_iff_left₀ (mul_pos hp₁ hd₂).le (mul_pos hp₂ hd₁).le
        two_ne_zero).1 hsq
      rw [efoldsPerField, efoldsPerField, ← neg_div_neg_eq, ← neg_div_neg_eq (-(κ * H₂ u)),
        neg_neg, neg_neg, div_le_div_iff₀ (by linarith) (by linarith)]
      linear_combination (2 * κ) * hle
    rwa [intervalIntegral.integral_congr hmin] at h
  have hmono : ∀ {N M : ℝ}, M ≤ N → exp (-3 * N) ≤ exp (-3 * M) := fun h =>
    exp_le_exp.2 (by linarith)
  rcases lt_trichotomy (H₂ u₀) (H₁ u₀) with hlt | heq | hlt
  · exact (key h₁ h₂ hH₁ hH₂ hD₁ hD₂ hlt).trans
      (mul_le_mul_of_nonneg_left (hmono (min_le_left _ _)) (abs_nonneg _))
  · rw [h₁.sub_eq_mul_exp h₂ hV hD₁ hD₂ (right_mem_Icc.2 hu), heq, sub_self, zero_mul, abs_zero,
      zero_mul]
  · rw [abs_sub_comm, abs_sub_comm (H₁ u₀)]
    exact (key h₂ h₁ hH₂ hH₁ hD₂ hD₁ hlt).trans
      (mul_le_mul_of_nonneg_left (hmono (min_le_right _ _)) (abs_nonneg _))

end PhysicsMath.Relativity.Cosmology
