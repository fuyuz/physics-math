module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.RadialLaplacianPointwise
public import PhysicsMath.QuantumMechanics.ManyElectrons.ThomasFermi

/-!
# The equation of Thomas and Fermi

The minimum of the energy of `ThomasFermi.lean` has `(5/3) c ρ^{2/3} = V`, where `V` is the
potential that an electron feels, and `ΔV = 4πρ` away from the nucleus. With
`V = (Z/r) φ(r/b)` and `b = (3π)^{2/3}/(2^{7/3} Z^{1/3})` this is the **universal equation**

`φ''(x) = φ(x)^{3/2}/√x`, `φ(0) = 1`, `φ(∞) = 0`.

A solution `φ ≥ 0` is positive, convex, strictly decreasing and unique, it lies below the
solution `144/x³` of Sommerfeld, and `∫₀^∞ φ^{3/2} √x dx = 1`: the atom is neutral.

## Physical assumptions
- Those of `ThomasFermi.lean` (**the approximation of Thomas and Fermi**). The relation
  `(5/3) c ρ^{2/3} = V` between density and potential and Poisson's equation are hypotheses of
  `thomasFermi_equation`; that a minimizer of `ℰ` satisfies them is not proven here.
- Spherical symmetry.

## Main definitions
- `IsScreeningFunction φ`: a solution of the problem above
- `thomasFermiLength Z`

## Main results
- `thomasFermi_equation`
- `IsScreeningFunction.pos`, `.convexOn`, `.strictAntiOn`
- `IsScreeningFunction.eq`: **uniqueness**
- `IsScreeningFunction.le_sommerfeld`: `φ ≤ 144/x³`
- `IsScreeningFunction.integral_eq_one`

## Not covered
Existence of the solution.

## References
- L. H. Thomas, *The calculation of atomic fields*, Proc. Camb. Philos. Soc. 23, 542 (1927)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §70
- E. H. Lieb, *Thomas-Fermi and related theories of atoms and molecules*, Rev. Mod. Phys. 53,
  603 (1981)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Real Topology

/-! ### From Poisson's equation to the universal equation -/

/-- The length `b = (3π)^{2/3}/(2^{7/3} Z^{1/3}) ≈ 0.885 Z^{-1/3}` of the atom. -/
noncomputable def thomasFermiLength (Z : ℝ) : ℝ :=
  (3 * π) ^ (2 / 3 : ℝ) / (2 ^ (7 / 3 : ℝ) * Z ^ (1 / 3 : ℝ))

theorem thomasFermiLength_pos {Z : ℝ} (hZ : 0 < Z) : 0 < thomasFermiLength Z := by
  unfold thomasFermiLength
  positivity

private theorem thomasFermiLength_rpow {Z : ℝ} (hZ : 0 < Z) :
    thomasFermiLength Z ^ (3 / 2 : ℝ) = 3 * π / (2 ^ (7 / 2 : ℝ) * √Z) := by
  rw [thomasFermiLength, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (x := 2 ^ (7 / 3 : ℝ)) (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * π), ← Real.rpow_mul zero_le_two,
    ← Real.rpow_mul hZ.le, Real.sqrt_eq_rpow]
  norm_num

/-- The density with `(5/3) c ρ^{2/3} = V` is `(2V)^{3/2}/(3π²)`. -/
private theorem density_of_potential {ρ V : ℝ} (hρ : 0 ≤ ρ)
    (h : 5 / 3 * thomasFermiCoefficient * ρ ^ (2 / 3 : ℝ) = V) :
    ρ = (2 * V) ^ (3 / 2 : ℝ) / (3 * π ^ 2) := by
  have π0 := Real.pi_pos
  have e : 2 * V = (3 * π ^ 2 * ρ) ^ (2 / 3 : ℝ) := by
    rw [← h, thomasFermiCoefficient, Real.mul_rpow (by positivity) hρ]
    ring
  rw [e, ← Real.rpow_mul (by positivity)]
  norm_num

/-- **The equation of Thomas and Fermi**: for the potential `V = (Z/r) φ(r/b)` and the density
with `(5/3) c ρ^{2/3} = V`, Poisson's equation `ΔV = 4πρ` at a point `y` is
`φ'' = φ^{3/2}/√x` at `x = |y|/b`. -/
theorem thomasFermi_equation {Z : ℝ} (hZ : 0 < Z) {φ φ' : ℝ → ℝ} {φ'' : ℝ} {y : Fin 3 → ℝ}
    (hy : y ≠ 0) (hφ : ∀ x, 0 < x → HasDerivAt φ (φ' x) x)
    (hφ' : HasDerivAt φ' φ'' (radius y / thomasFermiLength Z))
    (hpos : 0 ≤ φ (radius y / thomasFermiLength Z)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hV : 5 / 3 * thomasFermiCoefficient * ρ ^ (2 / 3 : ℝ)
      = Z / radius y * φ (radius y / thomasFermiLength Z)) :
    laplacian (fun z => Z / radius z * φ (radius z / thomasFermiLength Z)) y = 4 * π * ρ
      ↔ φ'' = φ (radius y / thomasFermiLength Z) ^ (3 / 2 : ℝ)
        / √(radius y / thomasFermiLength Z) := by
  set b := thomasFermiLength Z with hb
  have b0 : 0 < b := thomasFermiLength_pos hZ
  have r0 : 0 < radius y := radius_pos hy
  set r := radius y with hr
  set u : ℝ → ℝ := fun s => Z / s * φ (s / b) with hu
  set u' : ℝ → ℝ := fun s => -Z / s ^ 2 * φ (s / b) + Z / s * (φ' (s / b) / b) with hu'
  have dq : ∀ s : ℝ, HasDerivAt (fun s => s / b) (1 / b) s := fun s =>
    (hasDerivAt_id s).div_const b
  have dinv : ∀ s : ℝ, s ≠ 0 → HasDerivAt (fun s => Z / s) (-Z / s ^ 2) s := fun s hs => by
    refine ((hasDerivAt_const s Z).div (hasDerivAt_id s) hs).congr_deriv ?_
    simp only [id]
    ring
  have d1 : ∀ s, 0 < s → HasDerivAt u (u' s) s := fun s s0 => by
    have h := (dinv s s0.ne').mul ((hφ _ (div_pos s0 b0)).comp s (dq s))
    refine h.congr_deriv ?_
    simp only [hu', Function.comp_apply]
    ring
  have dinv2 : HasDerivAt (fun s => -Z / s ^ 2) (2 * Z / r ^ 3) r := by
    refine ((hasDerivAt_const r (-Z)).div (hasDerivAt_pow 2 r)
      (pow_ne_zero 2 r0.ne')).congr_deriv ?_
    have := r0.ne'
    push_cast
    field_simp
    ring
  have d2 : HasDerivAt u' (2 * Z / r ^ 3 * φ (r / b) + -Z / r ^ 2 * (φ' (r / b) / b)
      + (-Z / r ^ 2 * (φ' (r / b) / b) + Z / r * (φ'' / b ^ 2))) r := by
    have h1 := dinv2.mul ((hφ _ (div_pos r0 b0)).comp r (dq r))
    have h2 := (dinv r r0.ne').mul ((hφ'.comp r (dq r)).div_const b)
    refine (h1.add h2).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have lap : laplacian (fun z => u (radius z)) y = Z / (b ^ 2 * r) * φ'' := by
    rw [laplacian_comp_radius (u := u) (u' := u') hy
      ((eventually_gt_nhds r0).mono fun s hs => d1 s hs) d2, ← hr]
    have := r0.ne'
    have := b0.ne'
    simp only [hu']
    push_cast
    field_simp
    ring
  change laplacian (fun z => u (radius z)) y = 4 * π * ρ ↔ _
  rw [lap]
  set x := r / b with hx
  have x0 : 0 < x := div_pos r0 b0
  have rx : r = b * x := by
    rw [hx]
    field_simp
  -- the density in terms of `φ`
  have source : 4 * π * ρ = Z / (b ^ 2 * r) * (φ x ^ (3 / 2 : ℝ) / √x) := by
    have π0 := Real.pi_pos
    rw [density_of_potential hρ hV]
    have e : 2 * (Z / r * φ x) = 2 * Z * φ x / r := by ring
    have s2 : (2 : ℝ) ^ (7 / 2 : ℝ) = 8 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (7 / 2 : ℝ) = (3 : ℕ) + 1 / 2 by norm_num, Real.rpow_add two_pos,
        Real.rpow_natCast]
      norm_num
    have h32 : ∀ a : ℝ, 0 < a → a ^ (3 / 2 : ℝ) = a * √a := fun a a0 => by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add a0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have bb : b * √b = 3 * π / (8 * √2 * √Z) := by
      rw [← h32 b b0, hb, thomasFermiLength_rpow hZ, s2, ← Real.sqrt_eq_rpow]
    have num : (2 * Z * φ x) ^ (3 / 2 : ℝ)
        = 2 * √2 * (Z * √Z) * φ x ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hpos, Real.mul_rpow zero_le_two hZ.le, h32 2 two_pos,
        h32 Z hZ]
    rw [e, Real.div_rpow (by positivity) r0.le, num, h32 r r0, rx, Real.sqrt_mul b0.le]
    have sb : √b ≠ 0 := (Real.sqrt_pos.2 b0).ne'
    have sx : √x ≠ 0 := (Real.sqrt_pos.2 x0).ne'
    have sZ : √Z ≠ 0 := (Real.sqrt_pos.2 hZ).ne'
    have s2' : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    have b' : √b = 3 * π / (8 * √2 * √Z) / b := by
      rw [← bb]
      field_simp
    rw [b']
    have sq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have sqZ : √Z ^ 2 = Z := Real.sq_sqrt hZ.le
    have := b0.ne'
    have := x0.ne'
    field_simp
    have b3 : b ^ 3 = 9 * π ^ 2 / (128 * Z) := by
      rw [show b ^ 3 = (b * √b) ^ 2 by rw [mul_pow, Real.sq_sqrt b0.le]; ring, bb,
        div_pow, mul_pow, mul_pow, mul_pow, sq2, sqZ]
      ring
    rw [sq2, sqZ, b3]
    field_simp
    ring
  rw [source]
  have c0 : Z / (b ^ 2 * r) ≠ 0 := (div_pos hZ (mul_pos (pow_pos b0 2) r0)).ne'
  exact ⟨fun h => mul_left_cancel₀ c0 h, fun h => by rw [h]⟩

/-! ### The universal function -/

/-- A solution of **the problem of Thomas and Fermi** `φ'' = φ^{3/2}/√x`, `φ(0) = 1`,
`φ(∞) = 0`, with `φ ≥ 0`. The derivative is `φ'`. -/
structure IsScreeningFunction (φ φ' : ℝ → ℝ) : Prop where
  /-- `φ` is continuous up to the nucleus. -/
  continuousOn : ContinuousOn φ (Ici 0)
  /-- At the nucleus the charge is not screened. -/
  zero : φ 0 = 1
  /-- Far away it is screened completely. -/
  tendsto : Tendsto φ atTop (𝓝 0)
  /-- The function is not negative. -/
  nonneg : ∀ x, 0 ≤ x → 0 ≤ φ x
  /-- `φ'` is the derivative. -/
  hasDerivAt : ∀ x, 0 < x → HasDerivAt φ (φ' x) x
  /-- The differential equation. -/
  ode : ∀ x, 0 < x → HasDerivAt φ' (φ x ^ (3 / 2 : ℝ) / √x) x

/-- A continuous function on `[0, ∞)` that is positive somewhere, at most `ε` near `0` and at
infinity for every `ε > 0`, has a positive maximum inside. -/
private theorem exists_pos_max {d : ℝ → ℝ} (hc : ContinuousOn d (Ioi 0))
    (h0 : ∀ ε > 0, ∀ᶠ x in 𝓝[>] 0, d x ≤ ε) (htop : ∀ ε > 0, ∀ᶠ x in atTop, d x ≤ ε)
    {x₁ : ℝ} (hx₁ : 0 < x₁) (hd : 0 < d x₁) :
    ∃ x₀, 0 < x₀ ∧ 0 < d x₀ ∧ IsLocalMax d x₀ := by
  obtain ⟨δ, δ0, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (h0 _ (half_pos hd))
  obtain ⟨R, hR⟩ := eventually_atTop.1 (htop _ (half_pos hd))
  set a := min (δ / 2) x₁ with ha
  set b := max R (x₁ + 1) with hb
  have a0 : 0 < a := lt_min (half_pos δ0) hx₁
  have x1ab : x₁ ∈ Icc a b := ⟨min_le_right _ _, (le_add_of_nonneg_right zero_le_one).trans
    (le_max_right _ _)⟩
  obtain ⟨x₀, hx₀, max⟩ := isCompact_Icc.exists_isMaxOn ⟨x₁, x1ab⟩
    (hc.mono fun x hx => a0.trans_le hx.1)
  have big : d x₁ ≤ d x₀ := max x1ab
  have inner : x₀ ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hx₀.1 fun e => ?_, lt_of_le_of_ne hx₀.2 fun e => ?_⟩
    · have : d a ≤ d x₁ / 2 := by
        rcases le_total (δ / 2) x₁ with h | h
        · rw [ha, min_eq_left h]
          exact hδ ⟨half_pos δ0, half_lt_self δ0⟩
        · have : a = x₁ := min_eq_right h
          have l : d x₁ ≤ d x₁ / 2 := by
            refine hδ ⟨hx₁, h.trans_lt (half_lt_self δ0)⟩
          linarith
      rw [e] at this
      linarith
    · have : d b ≤ d x₁ / 2 := hR b (le_max_left _ _)
      rw [← e] at this
      linarith
  exact ⟨x₀, a0.trans inner.1, hd.trans_le big, max.isLocalMax (Icc_mem_nhds inner.1 inner.2)⟩

/-- At a local maximum the second derivative is not positive. -/
private theorem secondDeriv_nonpos_of_isLocalMax {d d' : ℝ → ℝ} {x₀ c : ℝ}
    (hd : ∀ᶠ x in 𝓝 x₀, HasDerivAt d (d' x) x) (hd' : HasDerivAt d' c x₀)
    (max : IsLocalMax d x₀) : c ≤ 0 := by
  by_contra! hc
  have z : d' x₀ = 0 := max.hasDerivAt_eq_zero hd.self_of_nhds
  -- to the right of `x₀` the derivative is positive
  have slope : ∀ᶠ x in 𝓝[>] x₀, 0 < d' x := by
    have t := (hasDerivAt_iff_tendsto_slope.1 hd').mono_left
      (nhdsWithin_mono x₀ (show Ioi x₀ ⊆ {x₀}ᶜ from fun _ hx => ne_of_gt hx))
    filter_upwards [t.eventually (eventually_gt_nhds hc), self_mem_nhdsWithin] with x h (hx : x₀ < x)
    rw [slope_def_field, z, sub_zero] at h
    exact (div_pos_iff_of_pos_right (sub_pos.2 hx)).1 h
  have all : ∀ᶠ x in 𝓝[>] x₀, 0 < d' x ∧ HasDerivAt d (d' x) x ∧ d x ≤ d x₀ :=
    slope.and ((hd.and max).filter_mono nhdsWithin_le_nhds)
  obtain ⟨u, u0, hu⟩ := (nhdsGT_basis x₀).eventually_iff.1 all
  set y := (x₀ + u) / 2 with hy
  have y0 : x₀ < y := by
    rw [hy]
    linarith
  have yu : y < u := by
    rw [hy]
    linarith
  have cont : ContinuousOn d (Icc x₀ y) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | h
    · exact hd.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hu ⟨h, hx.2.trans_lt yu⟩).2.1.continuousAt.continuousWithinAt
  have mono : StrictMonoOn d (Icc x₀ y) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := d') (convex_Icc _ _) cont
      (fun x hx => ?_) fun x hx => ?_
    all_goals rw [interior_Icc] at hx
    · exact (hu ⟨hx.1, hx.2.trans yu⟩).2.1.hasDerivWithinAt
    · exact (hu ⟨hx.1, hx.2.trans yu⟩).1
  have l := mono (left_mem_Icc.2 y0.le) (right_mem_Icc.2 y0.le) y0
  exact absurd (hu ⟨y0, yu⟩).2.2 (not_le.2 l)

/-- The comparison principle for `φ'' = φ^{3/2}/√x`. -/
private theorem le_of_ode {u u' v v' : ℝ → ℝ} (hu : ∀ x, 0 < x → HasDerivAt u (u' x) x)
    (hv : ∀ x, 0 < x → HasDerivAt v (v' x) x)
    (hu' : ∀ x, 0 < x → HasDerivAt u' (u x ^ (3 / 2 : ℝ) / √x) x)
    (hv' : ∀ x, 0 < x → HasDerivAt v' (v x ^ (3 / 2 : ℝ) / √x) x)
    (vn : ∀ x, 0 < x → 0 ≤ v x) (h0 : ∀ ε > 0, ∀ᶠ x in 𝓝[>] 0, u x - v x ≤ ε)
    (htop : ∀ ε > 0, ∀ᶠ x in atTop, u x - v x ≤ ε) {x : ℝ} (hx : 0 < x) : u x ≤ v x := by
  by_contra! h
  obtain ⟨x₀, x0, pos, max⟩ := exists_pos_max (d := fun x => u x - v x)
    (fun y hy => ((hu y hy).sub (hv y hy)).continuousAt.continuousWithinAt) h0 htop hx
    (sub_pos.2 h)
  have c := secondDeriv_nonpos_of_isLocalMax (d' := fun x => u' x - v' x)
    ((eventually_gt_nhds x0).mono fun y hy => (hu y hy).sub (hv y hy))
    ((hu' x₀ x0).sub (hv' x₀ x0)) max
  have lt : v x₀ ^ (3 / 2 : ℝ) < u x₀ ^ (3 / 2 : ℝ) :=
    Real.rpow_lt_rpow (vn x₀ x0) (sub_pos.1 pos) (by norm_num)
  exact absurd c (not_le.2 (sub_pos.2 (div_lt_div_of_pos_right lt (Real.sqrt_pos.2 x0))))

namespace IsScreeningFunction

variable {φ φ' : ℝ → ℝ} (h : IsScreeningFunction φ φ')

include h

private theorem continuousOn_Ioi : ContinuousOn φ (Ioi 0) := h.continuousOn.mono Ioi_subset_Ici_self

/-- **The function is convex.** -/
theorem convexOn : ConvexOn ℝ (Ici 0) φ := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := φ') (f'' := fun x => φ x ^ (3 / 2 : ℝ) / √x)
    (convex_Ici 0) h.continuousOn (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
  all_goals rw [interior_Ici] at hx
  · exact (h.hasDerivAt x hx).hasDerivWithinAt
  · exact (h.ode x hx).hasDerivWithinAt
  · exact div_nonneg (Real.rpow_nonneg (h.nonneg x (le_of_lt hx)) _) (Real.sqrt_nonneg _)

private theorem monotoneOn_deriv : MonotoneOn φ' (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => φ x ^ (3 / 2 : ℝ) / √x)
    (convex_Ioi 0) (fun x hx => (h.ode x hx).continuousAt.continuousWithinAt)
    (fun x hx => ?_) fun x hx => ?_
  all_goals rw [interior_Ioi] at hx
  · exact (h.ode x hx).hasDerivWithinAt
  · exact div_nonneg (Real.rpow_nonneg (h.nonneg x (le_of_lt hx)) _) (Real.sqrt_nonneg _)

/-- The mean value theorem for `φ`. -/
private theorem exists_slope {a b : ℝ} (a0 : 0 < a) (ab : a < b) :
    ∃ c ∈ Ioo a b, φ b - φ a = φ' c * (b - a) := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope φ φ' ab
    (h.continuousOn.mono fun x hx => a0.le.trans hx.1) fun x hx => h.hasDerivAt x (a0.trans hx.1)
  exact ⟨c, hc, ((eq_div_iff (sub_pos.2 ab).ne').1 e).symm⟩

theorem deriv_nonpos {x : ℝ} (hx : 0 < x) : φ' x ≤ 0 := by
  by_contra! pos
  -- else `φ` grows at least linearly
  have line : ∀ y, x < y → φ x + φ' x * (y - x) ≤ φ y := by
    intro y xy
    obtain ⟨c, hc, e⟩ := h.exists_slope hx xy
    have m := h.monotoneOn_deriv hx (hx.trans hc.1) hc.1.le
    nlinarith [mul_le_mul_of_nonneg_right m (sub_pos.2 xy).le]
  have grow : Tendsto (fun y => φ x + φ' x * (y - x)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_atTop_add_const_right _ (-x) tendsto_id).const_mul_atTop pos)
  have far : Tendsto φ atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_gt_atTop x).mono line) grow
  exact not_tendsto_atTop_of_tendsto_nhds h.tendsto far

theorem antitoneOn : AntitoneOn φ (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := φ') (convex_Ici 0) h.continuousOn
    (fun x hx => ?_) fun x hx => ?_
  all_goals rw [interior_Ici] at hx
  · exact (h.hasDerivAt x hx).hasDerivWithinAt
  · exact h.deriv_nonpos hx

theorem le_one {x : ℝ} (hx : 0 ≤ x) : φ x ≤ 1 :=
  h.zero ▸ h.antitoneOn self_mem_Ici hx hx

/-- **The function is positive**: the density of the atom reaches to infinity. -/
theorem pos {x : ℝ} (hx : 0 ≤ x) : 0 < φ x := by
  refine (h.nonneg x hx).lt_of_ne' fun zero => ?_
  -- the first zero `a`
  set s : Set ℝ := Ici 0 ∩ φ ⁻¹' {0} with hs
  have closed : IsClosed s :=
    h.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have bdd : BddBelow s := ⟨0, fun y hy => hy.1⟩
  set a := sInf s with ha
  have mem : a ∈ s := closed.csInf_mem ⟨x, hx, zero⟩ bdd
  have za : φ a = 0 := mem.2
  have a0 : 0 < a := by
    refine lt_of_le_of_ne mem.1 fun e => ?_
    rw [← e, h.zero] at za
    exact one_ne_zero za
  have before : ∀ y ∈ Ioo 0 a, 0 < φ y := fun y hy =>
    (h.nonneg y hy.1.le).lt_of_ne' fun e =>
      (csInf_le bdd (show y ∈ s from ⟨le_of_lt hy.1, e⟩)).not_gt hy.2
  have da : φ' a = 0 := by
    have m : IsLocalMin φ a := by
      filter_upwards [eventually_gt_nhds a0] with y hy
      rw [za]
      exact h.nonneg y hy.le
    exact m.hasDerivAt_eq_zero (h.hasDerivAt a a0)
  -- before `a` the function is too small
  have small : ∀ y ∈ Ioo 0 a, √y ≤ (a - y) ^ 2 * √(φ y) := by
    intro y hy
    have py := before y hy
    have sy : 0 < √y := Real.sqrt_pos.2 hy.1
    obtain ⟨c, hc, e⟩ := h.exists_slope hy.1 hy.2
    obtain ⟨c', hc', e'⟩ := exists_hasDerivAt_eq_slope φ' (fun z => φ z ^ (3 / 2 : ℝ) / √z) hy.2
      (fun z hz => (h.ode z (hy.1.trans_le hz.1)).continuousAt.continuousWithinAt)
      fun z hz => h.ode z (hy.1.trans hz.1)
    have d : -φ' y ≤ (a - y) * (φ y ^ (3 / 2 : ℝ) / √y) := by
      have e'' := (eq_div_iff (sub_pos.2 hy.2).ne').1 e'
      rw [da, zero_sub] at e''
      rw [← e'', mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sub_pos.2 hy.2).le
      have c0 : 0 < c' := hy.1.trans hc'.1
      exact div_le_div₀ (Real.rpow_nonneg py.le _)
        (Real.rpow_le_rpow (h.nonneg c' c0.le) (h.antitoneOn hy.1.le c0.le hc'.1.le)
          (by norm_num)) sy (Real.sqrt_le_sqrt hc'.1.le)
    have m := h.monotoneOn_deriv hy.1 (hy.1.trans hc.1) hc.1.le
    have main : φ y ≤ (a - y) ^ 2 * (φ y ^ (3 / 2 : ℝ) / √y) := by
      rw [za, zero_sub] at e
      calc φ y = -φ' c * (a - y) := by rw [neg_mul, ← e, neg_neg]
        _ ≤ (a - y) * (φ y ^ (3 / 2 : ℝ) / √y) * (a - y) :=
          mul_le_mul_of_nonneg_right ((neg_le_neg m).trans d) (sub_pos.2 hy.2).le
        _ = _ := by ring
    have p32 : φ y ^ (3 / 2 : ℝ) = φ y * √(φ y) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add py, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [p32] at main
    have : φ y * √y ≤ φ y * ((a - y) ^ 2 * √(φ y)) := by
      have := mul_le_mul_of_nonneg_right main sy.le
      refine this.trans_eq ?_
      field_simp
    exact le_of_mul_le_mul_left this py
  have bound : ∀ᶠ y in 𝓝[<] a, √y ≤ (a - y) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsLT a0] with y hy
    refine (small y hy).trans (mul_le_of_le_one_right (sq_nonneg _) ?_)
    exact Real.sqrt_le_one.2 (h.le_one hy.1.le)
  have l : √a ≤ (a - a) ^ 2 :=
    le_of_tendsto_of_tendsto
      (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((continuous_const.sub continuous_id).pow 2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) bound
  rw [sub_self, zero_pow two_ne_zero] at l
  exact (Real.sqrt_pos.2 a0).not_ge l

/-- **The function decreases strictly.** -/
theorem deriv_neg {x : ℝ} (hx : 0 < x) : φ' x < 0 := by
  refine (h.deriv_nonpos hx).lt_of_ne fun zero => ?_
  have x1 : (0 : ℝ) < x + 1 := by positivity
  have z : φ' (x + 1) = 0 :=
    le_antisymm (h.deriv_nonpos x1)
      (zero ▸ h.monotoneOn_deriv hx x1 (le_add_of_nonneg_right zero_le_one))
  have flat : φ' =ᶠ[𝓝 (x + 1)] fun _ => 0 := by
    filter_upwards [eventually_gt_nhds (lt_add_one x)] with y hy
    have y0 := hx.trans hy
    exact le_antisymm (h.deriv_nonpos y0) (zero ▸ h.monotoneOn_deriv hx y0 hy.le)
  have d := ((h.ode _ x1).congr_of_eventuallyEq flat.symm).unique (hasDerivAt_const _ (0 : ℝ))
  exact (div_pos (Real.rpow_pos_of_pos (h.pos x1.le) _) (Real.sqrt_pos.2 x1)).ne' d

theorem strictAntiOn : StrictAntiOn φ (Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := φ') (convex_Ici 0) h.continuousOn
    (fun x hx => ?_) fun x hx => ?_
  all_goals rw [interior_Ici] at hx
  · exact (h.hasDerivAt x hx).hasDerivWithinAt
  · exact h.deriv_neg hx

private theorem tendsto_nhdsGT : Tendsto φ (𝓝[>] 0) (𝓝 1) :=
  h.zero ▸ (h.continuousOn 0 self_mem_Ici).mono Ioi_subset_Ici_self

/-- **The solution is unique.** -/
theorem eq {ψ ψ' : ℝ → ℝ} (g : IsScreeningFunction ψ ψ') {x : ℝ} (hx : 0 ≤ x) : φ x = ψ x := by
  have key : ∀ {u u' v v' : ℝ → ℝ}, IsScreeningFunction u u' → IsScreeningFunction v v' →
      ∀ {x}, 0 < x → u x ≤ v x := by
    intro u u' v v' hu hv x hx
    refine le_of_ode hu.hasDerivAt hv.hasDerivAt hu.ode hv.ode (fun y hy => hv.nonneg y hy.le)
      (fun ε ε0 => ?_) (fun ε ε0 => ?_) hx
    · have t := hu.tendsto_nhdsGT.sub hv.tendsto_nhdsGT
      rw [sub_self] at t
      exact t.eventually (eventually_le_nhds ε0)
    · have t := hu.tendsto.sub hv.tendsto
      rw [sub_zero] at t
      exact t.eventually (eventually_le_nhds ε0)
  rcases hx.eq_or_lt with rfl | x0
  · rw [h.zero, g.zero]
  · exact le_antisymm (key h g x0) (key g h x0)

/-- **The bound of Sommerfeld**: `φ(x) ≤ 144/x³`, the solution that is singular at `0`. -/
theorem le_sommerfeld {x : ℝ} (hx : 0 < x) : φ x ≤ 144 / x ^ 3 := by
  have d1 : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => 144 / y ^ 3) (-432 / y ^ 4) y := by
    intro y y0
    refine ((hasDerivAt_const y (144 : ℝ)).div (hasDerivAt_pow 3 y)
      (pow_ne_zero 3 y0.ne')).congr_deriv ?_
    have := y0.ne'
    push_cast
    field_simp
    ring
  have d2 : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun y => -432 / y ^ 4) ((144 / y ^ 3) ^ (3 / 2 : ℝ) / √y) y := by
    intro y y0
    refine ((hasDerivAt_const y (-432 : ℝ)).div (hasDerivAt_pow 4 y)
      (pow_ne_zero 4 y0.ne')).congr_deriv ?_
    have p32 : (144 / y ^ 3) ^ (3 / 2 : ℝ) = 1728 / (y ^ 4 * √y) := by
      have s : √(144 / y ^ 3) = 12 / (y * √y) := by
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, mul_pow,
          Real.sq_sqrt y0.le]
        ring
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
        ← Real.sqrt_eq_rpow, s]
      ring
    have := y0.ne'
    have := (Real.sqrt_pos.2 y0).ne'
    rw [p32]
    push_cast
    field_simp
    rw [Real.sq_sqrt y0.le]
    ring
  refine le_of_ode h.hasDerivAt d1 h.ode d2 (fun y y0 => by positivity)
    (fun ε ε0 => ?_) (fun ε ε0 => ?_) hx
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    have : (1 : ℝ) ≤ 144 / y ^ 3 := by
      rw [le_div_iff₀ (pow_pos hy.1 3), one_mul]
      exact (pow_le_one₀ hy.1.le hy.2.le).trans (by norm_num)
    linarith [h.le_one hy.1.le]
  · filter_upwards [h.tendsto.eventually (eventually_le_nhds ε0), eventually_gt_atTop 0]
      with y hy y0
    have : (0 : ℝ) ≤ 144 / y ^ 3 := by positivity
    linarith

/-- `x |φ'(x)| ≤ 2 (φ(x/2) - φ(x))`, by convexity. -/
private theorem abs_mul_deriv_le {x : ℝ} (hx : 0 < x) :
    |x * φ' x| ≤ 2 * (φ (x / 2) - φ x) := by
  obtain ⟨c, hc, e⟩ := h.exists_slope (half_pos hx) (half_lt_self hx)
  have m := h.monotoneOn_deriv ((half_pos hx).trans hc.1) hx hc.2.le
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx.le (h.deriv_nonpos hx))]
  nlinarith [mul_le_mul_of_nonneg_right m (half_pos hx).le]

/-- **The atom is neutral**: `∫₀^∞ φ^{3/2} √x dx = 1`. -/
theorem integral_eq_one :
    IntegrableOn (fun x => φ x ^ (3 / 2 : ℝ) * √x) (Ioi 0) ∧
      ∫ x in Ioi 0, φ x ^ (3 / 2 : ℝ) * √x = 1 := by
  set g : ℝ → ℝ := fun x => if x = 0 then -1 else x * φ' x - φ x with hg
  have eg : ∀ x, 0 < x → g x = x * φ' x - φ x := fun x hx => ite_eq_right hx.ne'
  have d : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (φ x ^ (3 / 2 : ℝ) * √x) x := by
    intro x (hx : 0 < x)
    have e : g =ᶠ[𝓝 x] fun y => y * φ' y - φ y := (eventually_gt_nhds hx).mono eg
    refine ((((hasDerivAt_id x).mul (h.ode x hx)).sub (h.hasDerivAt x hx)).congr_of_eventuallyEq
      e).congr_deriv ?_
    have s := Real.mul_self_sqrt hx.le
    have := (Real.sqrt_pos.2 hx).ne'
    simp only [id]
    field_simp
    rw [show √x ^ 2 = x by rw [sq, s]]
    ring
  have half : ∀ {l : Filter ℝ}, Tendsto (fun x : ℝ => x / 2) l l → ∀ {a : ℝ},
      Tendsto φ l (𝓝 a) → (∀ᶠ x in l, 0 < x) → Tendsto (fun x => x * φ' x) l (𝓝 0) := by
    intro l hl a hφ hpos
    have t : Tendsto (fun x => 2 * (φ (x / 2) - φ x)) l (𝓝 (2 * (a - a))) :=
      ((hφ.comp hl).sub hφ).const_mul 2
    rw [sub_self, mul_zero] at t
    exact squeeze_zero_norm' (hpos.mono fun x hx => h.abs_mul_deriv_le hx) t
  have zero : Tendsto g (𝓝[>] 0) (𝓝 (-1)) := by
    have hl : Tendsto (fun x : ℝ => x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have t : Tendsto (fun x : ℝ => x / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
        rw [zero_div] at t
        exact t.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) => half_pos hx
    have t := (half hl h.tendsto_nhdsGT eventually_mem_nhdsWithin).sub h.tendsto_nhdsGT
    rw [zero_sub] at t
    exact t.congr' (eventually_mem_nhdsWithin.mono fun x hx => (eg x hx).symm)
  have top : Tendsto g atTop (𝓝 0) := by
    have t := (half (tendsto_id.atTop_div_const two_pos) h.tendsto (eventually_gt_atTop 0)).sub
      h.tendsto
    rw [sub_zero] at t
    exact t.congr' ((eventually_gt_atTop 0).mono fun x hx => (eg x hx).symm)
  have cont : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show g 0 = -1 from ite_eq_left rfl]
    exact zero
  have nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ φ x ^ (3 / 2 : ℝ) * √x := fun x (hx : 0 < x) =>
    mul_nonneg (Real.rpow_nonneg (h.nonneg x hx.le) _) (Real.sqrt_nonneg _)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg cont d nn top, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg cont d nn top, show g 0 = -1 from ite_eq_left rfl]
  ring

end IsScreeningFunction

end PhysicsMath.QuantumMechanics.ManyElectrons
