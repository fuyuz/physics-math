module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.QuantumMechanics.PotentialScattering.Resonance

/-!
# Two atoms with an interaction of zero range

The relative motion of two atoms of mass `m` in the s-wave, `u(r) = r ψ(r)` on `(0, ∞)`, in units
with `ħ²/m = 1`: `-u'' = E u`. An interaction whose range is much smaller than all other lengths
acts only as a condition at contact (Bethe and Peierls),

`u'(0) = -u(0)/a`,

with the scattering length `a`. Then `k cot δ = -1/a`, the cross section is
`4πa²/(1 + k²a²)`, which tends to `4πa²` at low energy and to `4π/k²` at the resonance
`a = ±∞`, and there is a bound state exactly for `a > 0`: it is `e^{-r/a}` with the energy
`-1/a²`.

## Physical assumptions
- Input: the condition at contact (an idealization of zero range).
- s-wave only; the cross section `4π sin²δ/k²` of distinguishable particles.

## Not covered
Identical particles (a factor `2`), higher partial waves, a finite effective range.

## Main definitions
- `IsContactSolution`, `IsContactPhase`, `IsContactBoundState`

## Main results
- `isContactPhase_iff`: `k cos δ = -sin δ/a`
- `IsContactPhase.crossSection_eq`, `tendsto_contactCrossSection_zero`,
  `tendsto_contactCrossSection_resonance`
- `exists_isContactBoundState_iff`: **a bound state exactly for `a > 0`, with `E = -1/a²`**

## References
- H. Bethe, R. Peierls, *Quantum theory of the diplon*, Proc. R. Soc. Lond. A **148**, 146 (1935)
-/

@[expose] public section

open Real Set Filter
open scoped Topology
open Bornology

namespace PhysicsMath.AtomicPhysics.ResonantCollisions

open QuantumMechanics.PotentialScattering

/-- A solution of `-u'' = E u` with the condition `u'(0) = -u(0)/a` at contact. The equation is
asked for all real `r`, since every solution on `(0, ∞)` extends. The condition means something only
for `a ≠ 0`: for `a = 0` the division gives `u'(0) = 0`, the condition of the resonance. -/
structure IsContactSolution (a E : ℝ) (u : ℝ → ℝ) : Prop where
  /-- `u` is differentiable. -/
  hasDerivAt : ∀ r, HasDerivAt u (deriv u r) r
  /-- The free equation of the relative motion. -/
  equation : ∀ r, HasDerivAt (deriv u) (-E * u r) r
  /-- The condition at contact. -/
  contact : deriv u 0 = -u 0 / a

variable {a E k δ A : ℝ} {u : ℝ → ℝ}

private theorem hasDerivAt_wave (A k δ r : ℝ) :
    HasDerivAt (fun r => A * sin (k * r + δ)) (A * k * cos (k * r + δ)) r := by
  have h : HasDerivAt (fun r => k * r + δ) k r := by
    simpa using ((hasDerivAt_id r).const_mul k).add_const δ
  refine (h.sin.const_mul A).congr_deriv ?_
  ring

private theorem hasDerivAt_wave' (A k δ r : ℝ) :
    HasDerivAt (fun r => A * k * cos (k * r + δ)) (-k ^ 2 * (A * sin (k * r + δ))) r := by
  have h : HasDerivAt (fun r => k * r + δ) k r := by
    simpa using ((hasDerivAt_id r).const_mul k).add_const δ
  refine (h.cos.const_mul (A * k)).congr_deriv ?_
  ring

private theorem deriv_wave (A k δ : ℝ) :
    deriv (fun r => A * sin (k * r + δ)) = fun r => A * k * cos (k * r + δ) :=
  funext fun r => (hasDerivAt_wave A k δ r).deriv

/-- A scattering state `A sin(kr + δ)` with the **phase shift** `δ`. -/
def IsContactPhase (a k δ : ℝ) : Prop :=
  ∃ A ≠ 0, IsContactSolution a (k ^ 2) fun r => A * sin (k * r + δ)

/-- **`k cot δ = -1/a`**. -/
theorem isContactPhase_iff : IsContactPhase a k δ ↔ k * cos δ = -sin δ / a := by
  have key : ∀ A : ℝ, A ≠ 0 → (IsContactSolution a (k ^ 2) (fun r => A * sin (k * r + δ))
      ↔ k * cos δ = -sin δ / a) := by
    intro A hA
    have e : (A * k * cos (k * 0 + δ) = -(A * sin (k * 0 + δ)) / a)
        ↔ k * cos δ = -sin δ / a := by
      rw [mul_zero, zero_add, show -(A * sin δ) / a = A * (-sin δ / a) by ring, mul_assoc]
      exact mul_right_inj' hA
    constructor
    · intro h
      have hc := h.contact
      rw [deriv_wave] at hc
      exact e.1 hc
    · intro h
      refine ⟨fun r => ?_, fun r => ?_, ?_⟩
      · rw [deriv_wave]
        exact hasDerivAt_wave A k δ r
      · rw [deriv_wave]
        exact hasDerivAt_wave' A k δ r
      · rw [deriv_wave]
        exact e.2 h
  constructor
  · rintro ⟨A, hA, h⟩
    exact (key A hA).1 h
  · exact fun h => ⟨1, one_ne_zero, (key 1 one_ne_zero).2 h⟩

/-- At every wave number there is a scattering state. -/
theorem exists_isContactPhase (ha : a ≠ 0) (k : ℝ) : ∃ δ, IsContactPhase a k δ := by
  refine ⟨-arctan (k * a), isContactPhase_iff.2 ?_⟩
  rw [cos_neg, sin_neg, neg_neg, sin_arctan, cos_arctan]
  field_simp

/-- The cross section of the interaction of zero range. -/
noncomputable def contactCrossSection (a k : ℝ) : ℝ :=
  4 * π * a ^ 2 / (1 + k ^ 2 * a ^ 2)

/-- `σ = 4πa²/(1 + k²a²)`. -/
theorem IsContactPhase.crossSection_eq (h : IsContactPhase a k δ) (ha : a ≠ 0) (hk : k ≠ 0) :
    sWaveCrossSection k δ = contactCrossSection a k := by
  have h1 := isContactPhase_iff.1 h
  rw [eq_div_iff ha] at h1
  have h2 : sin δ = -(k * a) * cos δ := by linear_combination h1
  have h3 : sin δ ^ 2 * (1 + k ^ 2 * a ^ 2) = k ^ 2 * a ^ 2 := by
    have := sin_sq_add_cos_sq δ
    rw [h2] at this ⊢
    linear_combination (k ^ 2 * a ^ 2) * this
  have h4 : (0 : ℝ) < 1 + k ^ 2 * a ^ 2 := by positivity
  unfold sWaveCrossSection contactCrossSection
  rw [div_eq_div_iff (pow_ne_zero 2 hk) h4.ne']
  linear_combination (4 * π) * h3

/-- At low energy the cross section tends to `4πa²`. -/
theorem tendsto_contactCrossSection_zero (a : ℝ) :
    Tendsto (contactCrossSection a) (𝓝 0) (𝓝 (4 * π * a ^ 2)) := by
  have hc : Continuous (contactCrossSection a) := by
    unfold contactCrossSection
    exact continuous_const.div (by fun_prop) fun k => by positivity
  have h := hc.tendsto 0
  have e : contactCrossSection a 0 = 4 * π * a ^ 2 := by simp [contactCrossSection]
  rwa [e] at h

/-- **At the resonance** `a → ±∞` it tends to the largest value `4π/k²`. -/
theorem tendsto_contactCrossSection_resonance (hk : k ≠ 0) :
    Tendsto (fun a => contactCrossSection a k) (cobounded ℝ) (𝓝 (4 * π / k ^ 2)) := by
  have hinv : Tendsto (fun a : ℝ => (a ^ 2)⁻¹ + k ^ 2) (cobounded ℝ) (𝓝 (0 + k ^ 2)) := by
    have h := (tendsto_inv₀_cobounded (α := ℝ)).pow 2
    rw [zero_pow two_ne_zero] at h
    simp only [inv_pow] at h
    exact h.add_const _
  rw [zero_add] at hinv
  have h := (tendsto_const_nhds (x := 4 * π)).div hinv (pow_ne_zero 2 hk)
  refine h.congr' ?_
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℝ)).eventually_gt_atTop 0] with a ha0
  have ha : a ≠ 0 := norm_pos_iff.1 ha0
  simp only [Pi.div_apply]
  unfold contactCrossSection
  field_simp

/-- A bound state: a solution of negative energy, not zero, that vanishes at infinity. -/
structure IsContactBoundState (a E : ℝ) (u : ℝ → ℝ) : Prop extends IsContactSolution a E u where
  /-- The energy is negative. -/
  energy_neg : E < 0
  /-- The state is bound. -/
  decays : Tendsto u atTop (𝓝 0)
  /-- The state is not zero. -/
  ne_zero : u ≠ 0

/-- A solution of `u'' = κ² u` that vanishes at infinity is `u(0) e^{-κr}`. -/
theorem eq_mul_exp_of_tendsto {κ : ℝ} {u' : ℝ → ℝ} (hκ : 0 < κ)
    (h : ∀ r, HasDerivAt u (u' r) r) (h' : ∀ r, HasDerivAt u' (κ ^ 2 * u r) r)
    (h0 : Tendsto u atTop (𝓝 0)) (r : ℝ) : u r = u 0 * exp (-(κ * r)) := by
  -- `u' + κu` grows like `e^{κr}`
  set w := fun r => u' r + κ * u r with hw
  set C := w 0 with hC
  have hexp : ∀ (c r : ℝ), HasDerivAt (fun r => exp (c * r)) (exp (c * r) * c) r := fun c r => by
    simpa using ((hasDerivAt_id r).const_mul c).exp
  have const : ∀ (f : ℝ → ℝ), (∀ r, HasDerivAt f 0 r) → ∀ r, f r = f 0 := fun f hf r =>
    is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt) (fun x => (hf x).deriv) r 0
  have h1 : ∀ r, w r = C * exp (κ * r) := by
    intro r
    have d : ∀ x, HasDerivAt (fun x => w x * exp (-κ * x)) 0 x := fun x => by
      refine (((h' x).add ((h x).const_mul κ)).mul (hexp (-κ) x)).congr_deriv ?_
      simp only [Pi.add_apply]
      ring
    have h2 := const _ d r
    simp only [mul_zero, exp_zero, mul_one] at h2
    rw [← hC, neg_mul, exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_pos _).ne'] at h2
    exact h2
  have h2 : ∀ r, u r * exp (κ * r) = u 0 + C / (2 * κ) * (exp (2 * κ * r) - 1) := by
    intro r
    have d : ∀ x, HasDerivAt
        (fun x => u x * exp (κ * x) - C / (2 * κ) * (exp (2 * κ * x) - 1)) 0 x := fun x => by
      refine (((h x).mul (hexp κ x)).sub
        (((hexp (2 * κ) x).sub_const 1).const_mul (C / (2 * κ)))).congr_deriv ?_
      have e : u' x = C * exp (κ * x) - κ * u x := by
        have := h1 x
        simp only [hw] at this
        linarith
      have e2 : exp (2 * κ * x) = exp (κ * x) * exp (κ * x) := by
        rw [← exp_add]
        ring_nf
      rw [e, e2]
      field_simp
      ring
    have h3 := const _ d r
    simp only [mul_zero, exp_zero, mul_one, sub_self, sub_zero] at h3
    linarith
  -- the growing part must vanish
  have hC0 : C = 0 := by
    have e : ∀ r, u r = (u 0 - C / (2 * κ)) * exp (-(κ * r)) + C / (2 * κ) * exp (κ * r) := by
      intro r
      have h3 := h2 r
      have e2 : exp (2 * κ * r) = exp (κ * r) * exp (κ * r) := by
        rw [← exp_add]
        ring_nf
      rw [e2] at h3
      rw [exp_neg]
      have := (exp_pos (κ * r)).ne'
      field_simp at h3 ⊢
      linear_combination h3
    have dec : Tendsto (fun r => exp (-(κ * r))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
    have l1 := (h0.sub (dec.const_mul (u 0 - C / (2 * κ)))).mul dec
    rw [mul_zero] at l1
    have l2 : Tendsto (fun _ : ℝ => C / (2 * κ)) atTop (𝓝 0) := by
      refine l1.congr fun r => ?_
      rw [e r, exp_neg]
      have := (exp_pos (κ * r)).ne'
      field_simp
      ring
    have h4 := tendsto_nhds_unique tendsto_const_nhds l2
    exact (div_eq_zero_iff.1 h4).resolve_right (by positivity)
  have h3 := h2 r
  rw [hC0, zero_div, zero_mul, add_zero] at h3
  rw [exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos _).ne']
  exact h3

private theorem hasDerivAt_decay (c κ r : ℝ) :
    HasDerivAt (fun r => c * exp (-(κ * r))) (-κ * (c * exp (-(κ * r)))) r := by
  have h : HasDerivAt (fun r => -(κ * r)) (-κ) r := by
    have := ((hasDerivAt_id r).const_mul κ).neg
    rw [mul_one] at this
    exact this
  refine (h.exp.const_mul c).congr_deriv ?_
  ring

private theorem isContactSolution_exp (ha : 0 < a) (c : ℝ) :
    IsContactSolution a (-(1 / a ^ 2)) fun r => c * exp (-(a⁻¹ * r)) := by
  have d : deriv (fun r => c * exp (-(a⁻¹ * r))) = fun r => -a⁻¹ * (c * exp (-(a⁻¹ * r))) :=
    funext fun r => (hasDerivAt_decay c a⁻¹ r).deriv
  refine ⟨fun r => ?_, fun r => ?_, ?_⟩
  · rw [d]
    exact hasDerivAt_decay c a⁻¹ r
  · rw [d]
    refine ((hasDerivAt_decay c a⁻¹ r).const_mul (-a⁻¹)).congr_deriv ?_
    have := ha.ne'
    field_simp
  · rw [d]
    have := ha.ne'
    field_simp

/-- **A bound state exists exactly for `a > 0`**, it has the energy `-1/a²` and is a multiple of
`e^{-r/a}`. -/
theorem isContactBoundState_iff (ha : a ≠ 0) :
    IsContactBoundState a E u ↔
      0 < a ∧ E = -(1 / a ^ 2) ∧ u 0 ≠ 0 ∧ u = fun r => u 0 * exp (-(r / a)) := by
  constructor
  · intro h
    set κ := √(-E) with hκdef
    have hκ : 0 < κ := sqrt_pos.2 (neg_pos.2 h.energy_neg)
    have hκ2 : κ ^ 2 = -E := sq_sqrt (neg_pos.2 h.energy_neg).le
    have form := eq_mul_exp_of_tendsto hκ h.hasDerivAt
      (fun r => hκ2 ▸ h.equation r) h.decays
    have h0 : u 0 ≠ 0 := by
      intro h0
      refine h.ne_zero (funext fun r => ?_)
      rw [form r, h0, zero_mul]
      rfl
    have d0 : deriv u 0 = -κ * u 0 := by
      have e : u = fun r => u 0 * exp (-(κ * r)) := funext form
      have h1 := (hasDerivAt_decay (u 0) κ 0).deriv
      rw [← e, mul_zero, neg_zero, exp_zero, mul_one] at h1
      exact h1
    have hka : κ = a⁻¹ := by
      have h1 := h.contact
      rw [d0, eq_div_iff ha] at h1
      have h2 : κ * a = 1 := by
        refine mul_right_cancel₀ h0 ?_
        linear_combination -h1
      exact eq_inv_of_mul_eq_one_left h2
    have ha0 : 0 < a := inv_pos.1 (hka ▸ hκ)
    refine ⟨ha0, ?_, h0, funext fun r => ?_⟩
    · rw [hka, inv_pow, ← one_div] at hκ2
      linarith
    · rw [form r, hka, ← div_eq_inv_mul]
  · rintro ⟨ha0, rfl, h0, hu⟩
    have e : u = fun r => u 0 * exp (-(a⁻¹ * r)) := by
      conv_lhs => rw [hu]
      simp only [div_eq_inv_mul]
    have sol := isContactSolution_exp ha0 (u 0)
    rw [← e] at sol
    refine ⟨sol, neg_neg_of_pos (by positivity), ?_, fun hz => h0 (by rw [hz]; rfl)⟩
    rw [e]
    have := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (inv_pos.2 ha0))).const_mul (u 0)
    rwa [mul_zero] at this

theorem exists_isContactBoundState_iff (ha : a ≠ 0) :
    (∃ E u, IsContactBoundState a E u) ↔ 0 < a := by
  constructor
  · rintro ⟨E, u, h⟩
    exact ((isContactBoundState_iff ha).1 h).1
  · intro ha0
    refine ⟨-(1 / a ^ 2), fun r => exp (-(r / a)), (isContactBoundState_iff ha).2
      ⟨ha0, rfl, by simp, by simp⟩⟩

end PhysicsMath.AtomicPhysics.ResonantCollisions
