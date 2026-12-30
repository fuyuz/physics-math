module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.SqrtDeriv
public import PhysicsMath.Elasticity.Statics.PlaneFields

/-!
# A crack in antiplane shear

A long body with a flat crack `-a ≤ x ≤ a`, `y = 0`, sheared along the crack front by the stress
`σ_yz = τ` far away. The solution is the potential `f = τ √(z² - a²)`, with the root that is
holomorphic off the crack and behaves like `z` at infinity, `z √(1 - a²/z²)`. The faces of the
crack are free, and ahead of the tip the stress grows like `K / √(2πr)` with the **stress
intensity factor** `K = τ √(πa)`: it is infinite at the tip for every load.

## Physical assumptions
- The equation of equilibrium of linear elasticity (`Statics/Basic.lean`), in antiplane strain.
- The faces of the crack are free of traction and the crack does not close.

## Main definitions
- `crackRoot a z = z √(1 - a²/z²)`
- `crackDisp mu τ a`: the displacement along the front
- `crackStress τ a z = σ_yz + i σ_xz`

## Main results
- `isEquilibriumAt_crackDisp`, `antiplaneStress_crackDisp`
- `tendsto_crackStress_cocompact`: the load far away
- `tendsto_crackStress_above`, `tendsto_crackStress_below`: the faces are free
- `tendsto_crackDisp_above`, `tendsto_crackDisp_below`: the opening is `(2τ/mu) √(a² - x²)`
- `crackStress_ahead`, `tendsto_sqrt_mul_crackStress`: the stress intensity factor

## Not covered
Uniqueness of the solution (it is the one with an integrable energy at the tips), tension across
the crack, and plastic deformation at the tip.

## References
- A. A. Griffith, *The Phenomena of Rupture and Flow in Solids*,
  Philos. Trans. R. Soc. Lond. A **221**, 163 (1921)
- G. R. Irwin, *Analysis of Stresses and Strains Near the End of a Crack Traversing a Plate*,
  J. Appl. Mech. **24**, 361 (1957)
-/

@[expose] public section

open Complex Filter Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.Elasticity.Linear PhysicsMath.Elasticity.Statics
open Real hiding sqrt
open scoped Topology

namespace PhysicsMath.Elasticity.Cracks

variable {a τ mu lam x : ℝ} {z : ℂ}

/-- The complex plane without the crack, the segment `[-a, a]` of the real axis. -/
def offCrack (a : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ a < |z.re|}

/-- The root `√(z² - a²)` that is holomorphic off the crack and behaves like `z` at infinity. -/
noncomputable def crackRoot (a : ℝ) (z : ℂ) : ℂ := z * sqrt (1 - (a : ℂ) ^ 2 / z ^ 2)

/-- The stress `σ_yz + i σ_xz = f'(z) = τ z / √(z² - a²)`. -/
noncomputable def crackStress (τ a : ℝ) (z : ℂ) : ℂ := τ * z / crackRoot a z

/-- The displacement along the crack front, `Im (τ √(z² - a²)) / mu`. -/
noncomputable def crackDisp (mu τ a : ℝ) (z : ℂ) : ℝ := ((τ : ℂ) * crackRoot a z).im / mu

private theorem sq_sqrt_eq (w : ℂ) : sqrt w ^ 2 = w := by
  rw [Complex.sqrt]
  exact cpow_nat_inv_pow w two_ne_zero

theorem isOpen_offCrack (a : ℝ) : IsOpen (offCrack a) :=
  (isOpen_ne.preimage continuous_im).union
    (isOpen_lt continuous_const (continuous_abs.comp continuous_re))

theorem ne_zero_of_mem_offCrack (ha : 0 ≤ a) (hz : z ∈ offCrack a) : z ≠ 0 := by
  rintro rfl
  rcases hz with h | h
  · exact h rfl
  · rw [zero_re, abs_zero] at h
    exact absurd h (not_lt.2 ha)

private theorem mem_slitPlane_of_mem_offCrack (ha : 0 ≤ a) (hz : z ∈ offCrack a) :
    1 - (a : ℂ) ^ 2 / z ^ 2 ∈ slitPlane := by
  have hz0 := ne_zero_of_mem_offCrack ha hz
  by_contra h
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
  obtain ⟨t, ht, htw⟩ : ∃ t : ℝ, 0 ≤ t ∧ 1 - (a : ℂ) ^ 2 / z ^ 2 = -(t : ℂ) :=
    ⟨-(1 - (a : ℂ) ^ 2 / z ^ 2).re, neg_nonneg.2 h.1,
      Complex.ext (by simp) (by simpa using h.2)⟩
  have h1 : (1 + t : ℝ) ≠ 0 := by positivity
  have h2 : z ^ 2 = ((a ^ 2 / (1 + t) : ℝ) : ℂ) := by
    have h3 : ((1 + t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1
    have h4 : (a : ℂ) ^ 2 = (1 + t) * z ^ 2 := by
      have : (a : ℂ) ^ 2 / z ^ 2 = 1 + t := by linear_combination -htw
      rwa [div_eq_iff (pow_ne_zero 2 hz0)] at this
    push_cast at h3 ⊢
    rw [eq_div_iff h3, h4, mul_comm]
  set r := √(a ^ 2 / (1 + t)) with hr
  have hr2 : (r : ℂ) ^ 2 = z ^ 2 := by
    rw [h2, ← ofReal_pow, hr, sq_sqrt (by positivity)]
  have hra : |r| ≤ a := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left ha]
    exact div_le_self (sq_nonneg a) (by linarith)
  have hzr : z = r ∨ z = -r := sq_eq_sq_iff_eq_or_eq_neg.1 hr2.symm
  rcases hz with h5 | h5
  · rcases hzr with h6 | h6 <;> exact h5 (by simp [h6])
  · rcases hzr with h6 | h6 <;>
      · rw [h6] at h5
        simp only [neg_re, ofReal_re, abs_neg] at h5
        exact absurd h5 (not_lt.2 hra)

/-- `√(z² - a²)² = z² - a²` for every `z ≠ 0`. -/
theorem crackRoot_sq (hz : z ≠ 0) : crackRoot a z ^ 2 = z ^ 2 - (a : ℂ) ^ 2 := by
  rw [crackRoot, mul_pow, sq_sqrt_eq]
  field_simp

private theorem sqrt_ne_zero_of_mem (ha : 0 ≤ a) (hz : z ∈ offCrack a) :
    sqrt (1 - (a : ℂ) ^ 2 / z ^ 2) ≠ 0 := by
  intro h
  have h1 := sq_sqrt_eq (1 - (a : ℂ) ^ 2 / z ^ 2)
  rw [h, zero_pow two_ne_zero] at h1
  exact slitPlane_ne_zero (mem_slitPlane_of_mem_offCrack ha hz) h1.symm

/-- Off the crack the derivative of `√(z² - a²)` is `z / √(z² - a²)`. -/
theorem hasDerivAt_crackRoot (ha : 0 ≤ a) (hz : z ∈ offCrack a) :
    HasDerivAt (crackRoot a) (z / crackRoot a z) z := by
  have hz0 := ne_zero_of_mem_offCrack ha hz
  have hw := mem_slitPlane_of_mem_offCrack ha hz
  have hs := sqrt_ne_zero_of_mem ha hz
  have h1 : HasDerivAt (fun y : ℂ => 1 - (a : ℂ) ^ 2 / y ^ 2) (2 * (a : ℂ) ^ 2 / z ^ 3) z := by
    refine (((hasDerivAt_const z ((a : ℂ) ^ 2)).div (hasDerivAt_pow 2 z)
      (pow_ne_zero 2 hz0)).const_sub 1).congr_deriv ?_
    field_simp
    ring
  have h2 := (hasDerivAt_id z).mul ((hasDerivAt_sqrt hw).comp z h1)
  refine h2.congr_deriv ?_
  have h3 : (1 - (a : ℂ) ^ 2 / z ^ 2) ^ (-1 / 2 : ℂ) = (sqrt (1 - (a : ℂ) ^ 2 / z ^ 2))⁻¹ := by
    rw [Complex.sqrt, ← cpow_neg]
    congr 1
    ring
  have h4 := sq_sqrt_eq (1 - (a : ℂ) ^ 2 / z ^ 2)
  simp only [id, Function.comp_apply, h3, crackRoot]
  generalize hs' : sqrt (1 - (a : ℂ) ^ 2 / z ^ 2) = s at hs h4 ⊢
  field_simp at h4 ⊢
  linear_combination h4

theorem differentiableOn_crackRoot (ha : 0 ≤ a) : DifferentiableOn ℂ (crackRoot a) (offCrack a) :=
  fun _ hz => (hasDerivAt_crackRoot ha hz).differentiableAt.differentiableWithinAt

/-- **The crack is in equilibrium** at all points off the crack. -/
theorem isEquilibriumAt_crackDisp (lam mu τ : ℝ) (ha : 0 ≤ a) {e : Event}
    (he : complexCoord e ∈ offCrack a) :
    IsEquilibriumAt lam mu (antiplane (crackDisp mu τ a)) e :=
  isEquilibriumAt_antiplane_im ((differentiableOn_crackRoot ha).const_mul (τ : ℂ))
    (isOpen_offCrack a) he mu

/-- The stresses of the displacement `crackDisp` are `crackStress`. -/
theorem antiplaneStress_crackDisp (lam τ : ℝ) (hmu : mu ≠ 0) (ha : 0 ≤ a) {e : Event}
    (he : complexCoord e ∈ offCrack a) :
    antiplaneStress lam mu (crackDisp mu τ a) e = crackStress τ a (complexCoord e) := by
  have h := antiplaneStress_im (lam := lam) hmu
    ((hasDerivAt_crackRoot ha he).const_mul (τ : ℂ))
  rw [crackStress, mul_div_assoc]
  exact h

/-- Off the point `z = 0` the stress is `τ / √(1 - a²/z²)`. -/
theorem crackStress_eq (hz : z ≠ 0) :
    crackStress τ a z = τ / sqrt (1 - (a : ℂ) ^ 2 / z ^ 2) := by
  rw [crackStress, crackRoot, mul_comm (τ : ℂ), mul_div_mul_left _ _ hz]

/-- **Far from the crack** the stress is the load, `σ_yz = τ` and `σ_xz = 0`. -/
theorem tendsto_crackStress_cocompact (τ a : ℝ) :
    Tendsto (crackStress τ a) (cocompact ℂ) (𝓝 τ) := by
  have h0 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have h1 : Tendsto (fun z : ℂ => 1 - (a : ℂ) ^ 2 / z ^ 2) (cocompact ℂ) (𝓝 1) := by
    have := ((h0.pow 2).const_mul ((a : ℂ) ^ 2)).const_sub 1
    simpa [div_eq_mul_inv, inv_pow] using this
  have h2 : Tendsto (fun z : ℂ => sqrt (1 - (a : ℂ) ^ 2 / z ^ 2)) (cocompact ℂ) (𝓝 1) := by
    have := (continuousAt_sqrt (z := 1) (Or.inl (by simp))).tendsto.comp h1
    rw [Complex.sqrt_one] at this
    exact this
  have h3 := (tendsto_const_nhds (x := (τ : ℂ))).div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  have h4 : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 :=
    (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
  filter_upwards [h4] with z hz
  rw [crackStress_eq hz]
  rfl

/-- Above the crack `√(z² - a²) = i √(a² - z²)`. -/
theorem crackRoot_of_im_pos (ha : 0 ≤ a) (hz : 0 < z.im) :
    crackRoot a z = I * sqrt ((a : ℂ) ^ 2 - z ^ 2) := by
  set S : Set ℂ := {w | 0 < w.im} with hS
  have hSc : IsPreconnected S := (convex_halfSpace_im_gt 0).isPreconnected
  have hmem : ∀ w ∈ S, w ∈ offCrack a := fun w hw => Or.inl (ne_of_gt hw)
  have hslit : ∀ w ∈ S, (a : ℂ) ^ 2 - w ^ 2 ∈ slitPlane := by
    intro w hw
    have hw' : 0 < w.im := hw
    rw [mem_slitPlane_iff]
    rcases eq_or_ne w.re 0 with h | h
    · left
      simp only [sub_re, sq, mul_re, ofReal_re, ofReal_im, h]
      nlinarith
    · right
      simp only [sub_im, sq, mul_im, ofReal_re, ofReal_im]
      have : w.re * w.im ≠ 0 := mul_ne_zero h hw'.ne'
      intro h1
      apply this
      linarith
  have hf : ContinuousOn (crackRoot a) S :=
    (differentiableOn_crackRoot ha).continuousOn.mono hmem
  have hg : ContinuousOn (fun w => I * sqrt ((a : ℂ) ^ 2 - w ^ 2)) S := fun w hw =>
    (continuousAt_const.mul ((continuousAt_sqrt ((hslit w hw).imp le_of_lt id)).comp
      (f := fun w : ℂ => (a : ℂ) ^ 2 - w ^ 2) (by fun_prop))).continuousWithinAt
  have hsq : EqOn (crackRoot a ^ 2) ((fun w => I * sqrt ((a : ℂ) ^ 2 - w ^ 2)) ^ 2) S := by
    intro w hw
    simp only [Pi.pow_apply, mul_pow, I_sq, sq_sqrt_eq,
      crackRoot_sq (ne_zero_of_mem_offCrack ha (hmem w hw))]
    ring
  have hne : ∀ {w : ℂ}, w ∈ S → I * sqrt ((a : ℂ) ^ 2 - w ^ 2) ≠ 0 := by
    intro w hw h
    have h1 := sq_sqrt_eq ((a : ℂ) ^ 2 - w ^ 2)
    rw [(mul_eq_zero.1 h).resolve_left I_ne_zero, zero_pow two_ne_zero] at h1
    exact slitPlane_ne_zero (hslit w hw) h1.symm
  have hI : I ∈ S := by simp [hS]
  have hbase : crackRoot a I = I * sqrt ((a : ℂ) ^ 2 - I ^ 2) := by
    rw [crackRoot, I_sq, div_neg, div_one, sub_neg_eq_add, sub_neg_eq_add, add_comm]
  exact hSc.eq_of_sq_eq hf hg hsq hne hI hbase hz

/-- Below the crack `√(z² - a²) = -i √(a² - z²)`. -/
theorem crackRoot_of_im_neg (ha : 0 ≤ a) (hz : z.im < 0) :
    crackRoot a z = -(I * sqrt ((a : ℂ) ^ 2 - z ^ 2)) := by
  have h := crackRoot_of_im_pos (z := -z) ha (by simpa using hz)
  rw [neg_sq] at h
  rw [← h, crackRoot, crackRoot, neg_sq, neg_mul, neg_neg]

private theorem tendsto_sqrt_face (hx : |x| < a) :
    Tendsto (fun z : ℂ => sqrt ((a : ℂ) ^ 2 - z ^ 2)) (𝓝 x) (𝓝 (√(a ^ 2 - x ^ 2) : ℂ)) := by
  have h0 : 0 < a ^ 2 - x ^ 2 := by
    have := sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2
    linarith
  have h1 : (a : ℂ) ^ 2 - (x : ℂ) ^ 2 = ((a ^ 2 - x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ContinuousAt (fun z : ℂ => sqrt ((a : ℂ) ^ 2 - z ^ 2)) x := by
    refine (continuousAt_sqrt (Or.inl ?_)).comp (f := fun z : ℂ => (a : ℂ) ^ 2 - z ^ 2)
      (by fun_prop)
    rw [h1, ofReal_re]
    exact h0.le
  have h3 : sqrt ((a : ℂ) ^ 2 - (x : ℂ) ^ 2) = (√(a ^ 2 - x ^ 2) : ℂ) := by
    rw [h1, sqrt_of_nonneg (by exact_mod_cast h0.le), ofReal_re]
  exact h3 ▸ h2.tendsto

private theorem sqrt_face_ne_zero (hx : |x| < a) : (√(a ^ 2 - x ^ 2) : ℂ) ≠ 0 := by
  have := sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2
  exact ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by linarith))

/-- **The upper face**: the stress tends to `σ_yz = 0`, so the face is free of traction, and
`σ_xz = -τ x / √(a² - x²)`. -/
theorem tendsto_crackStress_above (τ : ℝ) (hx : |x| < a) :
    Tendsto (crackStress τ a) (𝓝[{z | 0 < z.im}] x)
      (𝓝 (-(I * (τ * x / √(a ^ 2 - x ^ 2) : ℝ)))) := by
  have ha : 0 ≤ a := (abs_nonneg x).trans hx.le
  have h : Tendsto (fun z : ℂ => τ * z / (I * sqrt ((a : ℂ) ^ 2 - z ^ 2))) (𝓝 x)
      (𝓝 (τ * x / (I * √(a ^ 2 - x ^ 2)))) :=
    (tendsto_id.const_mul _).div ((tendsto_sqrt_face hx).const_mul I)
      (mul_ne_zero I_ne_zero (sqrt_face_ne_zero hx))
  have hv : τ * (x : ℂ) / (I * √(a ^ 2 - x ^ 2))
      = -(I * (τ * x / √(a ^ 2 - x ^ 2) : ℝ)) := by
    push_cast
    rw [div_mul_eq_div_div_swap, div_I]
    ring
  rw [← hv]
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [crackStress, crackRoot_of_im_pos ha hz]

/-- **The lower face** is free of traction as well, with `σ_xz` of the opposite sign. -/
theorem tendsto_crackStress_below (τ : ℝ) (hx : |x| < a) :
    Tendsto (crackStress τ a) (𝓝[{z | z.im < 0}] x)
      (𝓝 (I * (τ * x / √(a ^ 2 - x ^ 2) : ℝ))) := by
  have ha : 0 ≤ a := (abs_nonneg x).trans hx.le
  have h : Tendsto (fun z : ℂ => τ * z / -(I * sqrt ((a : ℂ) ^ 2 - z ^ 2))) (𝓝 x)
      (𝓝 (τ * x / -(I * √(a ^ 2 - x ^ 2)))) :=
    (tendsto_id.const_mul _).div ((tendsto_sqrt_face hx).const_mul I).neg
      (neg_ne_zero.2 (mul_ne_zero I_ne_zero (sqrt_face_ne_zero hx)))
  have hv : τ * (x : ℂ) / -(I * √(a ^ 2 - x ^ 2))
      = I * (τ * x / √(a ^ 2 - x ^ 2) : ℝ) := by
    push_cast
    rw [div_neg, div_mul_eq_div_div_swap, div_I]
    ring
  rw [← hv]
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [crackStress, crackRoot_of_im_neg ha hz]

/-- The displacement of the upper face is `(τ/mu) √(a² - x²)`. -/
theorem tendsto_crackDisp_above (mu τ : ℝ) (hx : |x| < a) :
    Tendsto (crackDisp mu τ a) (𝓝[{z | 0 < z.im}] x) (𝓝 (τ / mu * √(a ^ 2 - x ^ 2))) := by
  have ha : 0 ≤ a := (abs_nonneg x).trans hx.le
  have h : Tendsto (fun z : ℂ => ((τ : ℂ) * (I * sqrt ((a : ℂ) ^ 2 - z ^ 2))).im / mu) (𝓝 x)
      (𝓝 (((τ : ℂ) * (I * √(a ^ 2 - x ^ 2))).im / mu)) :=
    ((continuous_im.tendsto _).comp (((tendsto_sqrt_face hx).const_mul I).const_mul _)).div_const _
  have hv : ((τ : ℂ) * (I * √(a ^ 2 - x ^ 2))).im / mu = τ / mu * √(a ^ 2 - x ^ 2) := by
    simp
    ring
  rw [← hv]
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [crackDisp, crackRoot_of_im_pos ha hz]

/-- The displacement of the lower face is `-(τ/mu) √(a² - x²)`, so the **opening** of the crack is
`(2τ/mu) √(a² - x²)`. -/
theorem tendsto_crackDisp_below (mu τ : ℝ) (hx : |x| < a) :
    Tendsto (crackDisp mu τ a) (𝓝[{z | z.im < 0}] x) (𝓝 (-(τ / mu * √(a ^ 2 - x ^ 2)))) := by
  have ha : 0 ≤ a := (abs_nonneg x).trans hx.le
  have h : Tendsto (fun z : ℂ => ((τ : ℂ) * -(I * sqrt ((a : ℂ) ^ 2 - z ^ 2))).im / mu) (𝓝 x)
      (𝓝 (((τ : ℂ) * -(I * √(a ^ 2 - x ^ 2))).im / mu)) :=
    ((continuous_im.tendsto _).comp
      (((tendsto_sqrt_face hx).const_mul I).neg.const_mul _)).div_const _
  have hv : ((τ : ℂ) * -(I * √(a ^ 2 - x ^ 2))).im / mu = -(τ / mu * √(a ^ 2 - x ^ 2)) := by
    simp
    ring
  rw [← hv]
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [crackDisp, crackRoot_of_im_neg ha hz]

/-- **Ahead of the crack**, on the real axis beyond the tip, `σ_yz = τ x / √(x² - a²)` and
`σ_xz = 0`. -/
theorem crackStress_ahead (τ : ℝ) (ha : 0 ≤ a) (hx : a < x) :
    crackStress τ a x = ((τ * x / √(x ^ 2 - a ^ 2) : ℝ) : ℂ) := by
  have hx0 : 0 < x := ha.trans_lt hx
  have h0 : 0 < x ^ 2 - a ^ 2 := by
    have := pow_lt_pow_left₀ hx ha two_ne_zero
    linarith
  have h1 : (1 : ℂ) - (a : ℂ) ^ 2 / (x : ℂ) ^ 2 = ((1 - a ^ 2 / x ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have h2 : √(1 - a ^ 2 / x ^ 2) = √(x ^ 2 - a ^ 2) / x := by
    rw [show 1 - a ^ 2 / x ^ 2 = (x ^ 2 - a ^ 2) / x ^ 2 by field_simp, Real.sqrt_div h0.le,
      Real.sqrt_sq hx0.le]
  have h3 : 0 ≤ 1 - a ^ 2 / x ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  rw [crackStress, crackRoot, h1, sqrt_of_nonneg (by exact_mod_cast h3), ofReal_re, h2]
  have h4 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
  push_cast
  rw [mul_div_cancel₀ _ h4]

/-- **The stress intensity factor**: `√(2π (x - a)) σ_yz → τ √(πa)` at the tip. The stress is
infinite at the tip for every load `τ ≠ 0`. -/
theorem tendsto_sqrt_mul_crackStress (τ : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => √(2 * π * (x - a)) * (crackStress τ a x).re) (𝓝[>] a)
      (𝓝 (τ * √(π * a))) := by
  have h : Tendsto (fun x : ℝ => τ * x * √(2 * π) / √(x + a)) (𝓝 a)
      (𝓝 (τ * a * √(2 * π) / √(a + a))) :=
    ((tendsto_id.const_mul τ).mul_const _).div
      ((continuous_sqrt.tendsto _).comp (tendsto_id.add_const a))
      (Real.sqrt_ne_zero'.2 (by linarith))
  have hv : τ * a * √(2 * π) / √(a + a) = τ * √(π * a) := by
    have h1 : √(a + a) = √2 * √a := by
      rw [← two_mul, Real.sqrt_mul zero_le_two]
    have h2 : √(2 * π) = √2 * √π := Real.sqrt_mul zero_le_two _
    have h3 : √(π * a) = √π * √a := Real.sqrt_mul Real.pi_pos.le _
    have h4 : √a ≠ 0 := Real.sqrt_ne_zero'.2 ha
    rw [h1, h2, h3]
    field_simp
    rw [Real.sq_sqrt ha.le]
  rw [← hv]
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
  have h1 : 0 < x - a := sub_pos.2 hx
  have h2 : √(x ^ 2 - a ^ 2) = √(x - a) * √(x + a) := by
    rw [← Real.sqrt_mul h1.le]
    congr 1
    ring
  have h3 : √(2 * π * (x - a)) = √(2 * π) * √(x - a) := Real.sqrt_mul (by positivity) _
  have h4 : √(x - a) ≠ 0 := Real.sqrt_ne_zero'.2 h1
  have h5 : √(x + a) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  rw [crackStress_ahead τ ha.le hx, ofReal_re, h2, h3]
  field_simp

end PhysicsMath.Elasticity.Cracks
