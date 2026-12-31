module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.AtomicPhysics.Molecules.London
public import PhysicsMath.AtomicPhysics.Molecules.PhotonExchange
public import PhysicsMath.Mathematics.PowerExponentialIntegrals

/-!
# The force between two atoms at distances where light needs time (Casimir and Polder)

Two atoms with the polarizabilities `α₁(iu)`, `α₂(iu)` at the imaginary frequency `iu` exchange
two photons. Their energy is

`U(r) = -(1/2π) ∫₀^∞ α₁(iu) α₂(iu) tr G(iu, r)² du`,

with the tensor `G` of `PhotonExchange.lean`. It is negative and increases with `r`: the atoms
attract. At small distances `r⁶ U → -(3/16π³) ∫ α₁ α₂ du`, which for one oscillator each is
London's law (`London.lean`); at large distances `r⁷ U → -(23/4π)(α₁(0)/4π)(α₂(0)/4π)`: because
light needs time, the force falls with one power of the distance more.

## Physical assumptions
The formula for `U` from the exchange of two photons between two polarizable points, an input of
fourth order in the charges: the atoms are small against `r`, isotropic, at rest and in their
ground states, at zero temperature. The polarizabilities are inputs: nonnegative bounded
functions of `u > 0`. Heaviside–Lorentz units with `ħ = c = 1`, in which `α/4π` is the
polarizability of Gaussian units.

## Main definitions
- `casimirPolderEnergy`, `IsPolarizability`, `oscillatorPolarizability`

## Main results
- `casimirPolderEnergy_nonpos`, `casimirPolderEnergy_neg`, `monotoneOn_casimirPolderEnergy`,
  `strictMonoOn_casimirPolderEnergy`: **the atoms attract**
- `tendsto_casimirPolderEnergy_near`: **`r⁶U → -(3/16π³) ∫ α₁α₂`**
- `tendsto_casimirPolderEnergy_near_oscillator`, `tendsto_londonShift_mul_pow`: **London's law**
- `tendsto_casimirPolderEnergy_far`: **`r⁷U → -(23/4π)(α₁(0)/4π)(α₂(0)/4π)`**

## References
- H. B. G. Casimir, D. Polder, *The Influence of Retardation on the London-van der Waals Forces*,
  Phys. Rev. **73**, 360 (1948)
-/

@[expose] public section

namespace PhysicsMath.AtomicPhysics.Molecules

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

/-- The polarizability at imaginary frequencies of an atom: nonnegative, bounded, measurable. -/
structure IsPolarizability (α : ℝ → ℝ) : Prop where
  /-- Measurable. -/
  measurable : Measurable α
  /-- Nonnegative. -/
  nonneg : ∀ u, 0 ≤ α u
  /-- Bounded. -/
  bounded : ∃ M, ∀ u, α u ≤ M

/-- **The energy of two atoms** at the distance `r` from the exchange of two photons. -/
noncomputable def casimirPolderEnergy (α₁ α₂ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(2 * π)⁻¹ * ∫ u in Ioi (0 : ℝ), α₁ u * α₂ u * dipoleTrace u r

/-- The polarizability `α₀ω₀²/(ω₀² + u²)` of one oscillator of frequency `ω₀` with the static
polarizability `α₀`. -/
noncomputable def oscillatorPolarizability (α₀ ω₀ u : ℝ) : ℝ := α₀ * ω₀ ^ 2 / (ω₀ ^ 2 + u ^ 2)

/-- The oscillator is an example of a polarizability. -/
theorem isPolarizability_oscillator {α₀ ω₀ : ℝ} (hα : 0 ≤ α₀) (hω : ω₀ ≠ 0) :
    IsPolarizability (oscillatorPolarizability α₀ ω₀) := by
  have hω2 := pow_two_pos_of_ne_zero hω
  refine ⟨by unfold oscillatorPolarizability; fun_prop, fun u => ?_, α₀, fun u => ?_⟩
  · exact div_nonneg (mul_nonneg hα (sq_nonneg _)) (by positivity)
  · rw [oscillatorPolarizability, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg u)) hα

/-- The function `e^(-2x) (x⁴ + 2x³ + 5x² + 6x + 3)`. -/
private noncomputable def shape (x : ℝ) : ℝ :=
  exp (-(2 * x)) * (x ^ 4 + 2 * x ^ 3 + 5 * x ^ 2 + 6 * x + 3)

private theorem dipoleTrace_eq (u r : ℝ) :
    dipoleTrace u r = shape (u * r) / (8 * π ^ 2 * r ^ 6) := rfl

private theorem continuous_shape : Continuous shape := by
  unfold shape
  fun_prop

private theorem shape_pos {x : ℝ} (hx : 0 ≤ x) : 0 < shape x :=
  mul_pos (exp_pos _) (by positivity)

private theorem strictAntiOn_shape : StrictAntiOn shape (Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) continuous_shape.continuousOn
    (f' := fun x => -(exp (-(2 * x)) * (2 * x ^ 4 + 4 * x ^ 2 + 2 * x))) (fun x _ => ?_)
    (fun x hx => ?_)
  · have h := ((((hasDerivAt_id x).const_mul 2).neg).exp).mul
      (((((hasDerivAt_pow 4 x).add ((hasDerivAt_pow 3 x).const_mul 2)).add
        ((hasDerivAt_pow 2 x).const_mul 5)).add ((hasDerivAt_id x).const_mul 6)).add_const 3)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [Pi.neg_apply, Pi.add_apply, id_eq, Nat.cast_ofNat]
    ring
  · rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    exact neg_neg_of_pos (mul_pos (exp_pos _) (by positivity))

private theorem shape_le {x : ℝ} (hx : 0 ≤ x) : shape x ≤ 3 := by
  have h := strictAntiOn_shape.antitoneOn self_mem_Ici hx hx
  have e : shape 0 = 3 := by simp [shape]
  rwa [e] at h

/-- `∫₀^∞ e^(-2x) (x⁴ + 2x³ + 5x² + 6x + 3) dx = 23/4`. -/
private theorem integral_shape :
    IntegrableOn shape (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), shape x = 23 / 4 := by
  have hi : ∀ (c : ℝ) (n : ℕ), IntegrableOn (fun x : ℝ => c * (x ^ n * exp (-(2 * x))))
      (Ioi 0) := fun c n => (integrableOn_pow_mul_exp_neg two_pos n).const_mul c
  have e : shape = fun x => 1 * (x ^ 4 * exp (-(2 * x))) + 2 * (x ^ 3 * exp (-(2 * x)))
      + 5 * (x ^ 2 * exp (-(2 * x))) + 6 * (x ^ 1 * exp (-(2 * x)))
      + 3 * (x ^ 0 * exp (-(2 * x))) := by
    funext x
    rw [shape]
    ring
  have h4 := ((hi 1 4).add (hi 2 3)).add (hi 5 2)
  have h5 := h4.add (hi 6 1)
  rw [e]
  refine ⟨h5.add (hi 3 0), ?_⟩
  rw [integral_add, integral_add, integral_add, integral_add]
  rotate_left
  · exact hi 1 4
  · exact hi 2 3
  · exact (hi 1 4).add (hi 2 3)
  · exact hi 5 2
  · exact h4
  · exact hi 6 1
  · exact h5
  · exact hi 3 0
  simp only [integral_const_mul, integral_Ioi_pow_mul_exp_neg two_pos]
  norm_num [Nat.factorial]

variable {α₁ α₂ : ℝ → ℝ} {r : ℝ}

private theorem integrableOn_energy (h₁ : IsPolarizability α₁) (h₂ : IsPolarizability α₂)
    (hr : 0 < r) :
    IntegrableOn (fun u => α₁ u * α₂ u * dipoleTrace u r) (Ioi 0) := by
  obtain ⟨M₁, hM₁⟩ := h₁.bounded
  obtain ⟨M₂, hM₂⟩ := h₂.bounded
  have h := (integrableOn_Ioi_comp_mul_right_iff shape 0 hr).2
    (by rw [zero_mul]; exact integral_shape.1)
  have h2 := h.div_const (8 * π ^ 2 * r ^ 6)
  refine h2.bdd_mul (c := M₁ * M₂)
    (h₁.measurable.mul h₂.measurable).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (h₁.nonneg u) (h₂.nonneg u))]
  exact mul_le_mul (hM₁ u) (hM₂ u) (h₂.nonneg u) ((h₁.nonneg u).trans (hM₁ u))

private theorem dipoleTrace_pos {u : ℝ} (hu : 0 ≤ u) (hr : 0 < r) : 0 < dipoleTrace u r := by
  rw [dipoleTrace_eq]
  have := pi_pos
  exact div_pos (shape_pos (mul_nonneg hu hr.le)) (by positivity)

private theorem dipoleTrace_lt {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 < a) (hab : a < b) :
    dipoleTrace u b < dipoleTrace u a := by
  have hb : 0 < b := ha.trans hab
  have := pi_pos
  rw [dipoleTrace_eq, dipoleTrace_eq]
  have h1 : shape (u * b) ≤ shape (u * a) := strictAntiOn_shape.antitoneOn
    (mul_nonneg hu ha.le) (mul_nonneg hu hb.le) (mul_le_mul_of_nonneg_left hab.le hu)
  have h2 : 8 * π ^ 2 * a ^ 6 < 8 * π ^ 2 * b ^ 6 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha.le (by norm_num)) (by positivity)
  exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_lt
    (div_lt_div_of_pos_left (shape_pos (mul_nonneg hu ha.le)) (by positivity) h2)

/-- The energy of two atoms is not positive. -/
theorem casimirPolderEnergy_nonpos (h₁ : IsPolarizability α₁) (h₂ : IsPolarizability α₂)
    (hr : 0 < r) : casimirPolderEnergy α₁ α₂ r ≤ 0 := by
  have := pi_pos
  refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) ?_
  exact setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) =>
    mul_nonneg (mul_nonneg (h₁.nonneg u) (h₂.nonneg u)) (dipoleTrace_pos hu.le hr).le

private theorem setIntegral_pos_of_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (h : ∀ u, 0 < u → 0 < f u) : 0 < ∫ u in Ioi (0 : ℝ), f u := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hf).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (h u hu).le
  · have e : Function.support f ∩ Ioi 0 = Ioi 0 :=
      inter_eq_right.2 fun u hu => (h u hu).ne'
    rw [e, volume_Ioi]
    exact ENNReal.zero_lt_top

/-- **The atoms attract**: for positive polarizabilities the energy is negative. -/
theorem casimirPolderEnergy_neg (h₁ : IsPolarizability α₁) (h₂ : IsPolarizability α₂)
    (hp₁ : ∀ u, 0 < u → 0 < α₁ u) (hp₂ : ∀ u, 0 < u → 0 < α₂ u) (hr : 0 < r) :
    casimirPolderEnergy α₁ α₂ r < 0 := by
  have := pi_pos
  refine mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) ?_
  exact setIntegral_pos_of_pos (integrableOn_energy h₁ h₂ hr) fun u hu =>
    mul_pos (mul_pos (hp₁ u hu) (hp₂ u hu)) (dipoleTrace_pos hu.le hr)

/-- The energy increases with the distance. -/
theorem monotoneOn_casimirPolderEnergy (h₁ : IsPolarizability α₁) (h₂ : IsPolarizability α₂) :
    MonotoneOn (casimirPolderEnergy α₁ α₂) (Ioi 0) := by
  intro a ha b hb hab
  have := pi_pos
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 (by positivity))
  exact setIntegral_mono_on (integrableOn_energy h₁ h₂ hb) (integrableOn_energy h₁ h₂ ha)
    measurableSet_Ioi fun u (hu : 0 < u) => mul_le_mul_of_nonneg_left
      (dipoleTrace_lt hu.le ha hlt).le (mul_nonneg (h₁.nonneg u) (h₂.nonneg u))

/-- **The force is attractive**: for positive polarizabilities the energy increases strictly with
the distance. -/
theorem strictMonoOn_casimirPolderEnergy (h₁ : IsPolarizability α₁) (h₂ : IsPolarizability α₂)
    (hp₁ : ∀ u, 0 < u → 0 < α₁ u) (hp₂ : ∀ u, 0 < u → 0 < α₂ u) :
    StrictMonoOn (casimirPolderEnergy α₁ α₂) (Ioi 0) := by
  intro a ha b hb hab
  have := pi_pos
  refine mul_lt_mul_of_neg_left ?_ (neg_neg_of_pos (by positivity))
  have h := setIntegral_pos_of_pos ((integrableOn_energy h₁ h₂ ha).sub
    (integrableOn_energy h₁ h₂ hb)) fun u hu => by
      rw [Pi.sub_apply, sub_pos]
      exact mul_lt_mul_of_pos_left (dipoleTrace_lt hu.le ha hab)
        (mul_pos (hp₁ u hu) (hp₂ u hu))
  rw [integral_sub' (integrableOn_energy h₁ h₂ ha) (integrableOn_energy h₁ h₂ hb),
    sub_pos] at h
  exact h

/-- **At small distances** `r⁶ U → -(3/16π³) ∫₀^∞ α₁ α₂ du`. -/
theorem tendsto_casimirPolderEnergy_near (h₁ : IsPolarizability α₁) (h₂ : IsPolarizability α₂)
    (hi : IntegrableOn (fun u => α₁ u * α₂ u) (Ioi 0)) :
    Tendsto (fun r => r ^ 6 * casimirPolderEnergy α₁ α₂ r) (𝓝[>] 0)
      (𝓝 (-(3 / (16 * π ^ 3)) * ∫ u in Ioi (0 : ℝ), α₁ u * α₂ u)) := by
  have hpi := pi_ne_zero
  have hlim : Tendsto (fun r => ∫ u in Ioi (0 : ℝ), α₁ u * α₂ u * shape (u * r)) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0 : ℝ), α₁ u * α₂ u * 3)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => α₁ u * α₂ u * 3)
      (Eventually.of_forall fun r => ?_) ?_ (hi.mul_const 3) (Eventually.of_forall fun u => ?_)
    · exact ((h₁.measurable.mul h₂.measurable).mul
        (continuous_shape.comp (by fun_prop : Continuous fun u : ℝ => u * r)).measurable
        ).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have h0 := mul_nonneg (h₁.nonneg u) (h₂.nonneg u)
      have h3 : 0 ≤ u * r := (mul_pos hu hr).le
      rw [Real.norm_of_nonneg (mul_nonneg h0 (shape_pos h3).le)]
      exact mul_le_mul_of_nonneg_left (shape_le h3) h0
    · have h3 : Tendsto (fun r : ℝ => shape (u * r)) (𝓝[>] 0) (𝓝 3) := by
        have h4 := (continuous_shape.comp (by fun_prop : Continuous fun r : ℝ => u * r)).tendsto 0
        have e : (shape ∘ fun r => u * r) 0 = 3 := by simp [shape]
        rw [e] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      exact h3.const_mul _
  have h := hlim.const_mul (-(2 * π)⁻¹ * (8 * π ^ 2)⁻¹)
  have e : -(2 * π)⁻¹ * (8 * π ^ 2)⁻¹ * (∫ u in Ioi (0 : ℝ), α₁ u * α₂ u * 3)
      = -(3 / (16 * π ^ 3)) * ∫ u in Ioi (0 : ℝ), α₁ u * α₂ u := by
    rw [integral_mul_const]
    field_simp
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have e2 : ∀ u, α₁ u * α₂ u * dipoleTrace u r
      = (8 * π ^ 2 * r ^ 6)⁻¹ * (α₁ u * α₂ u * shape (u * r)) := fun u => by
    rw [dipoleTrace_eq]
    ring
  rw [casimirPolderEnergy]
  simp only [e2]
  rw [integral_const_mul]
  have := hr.ne'
  field_simp
  simp only [mul_comm r]

/-- **At large distances** `r⁷ U → -(23/4π) (α₁(0)/4π) (α₂(0)/4π)`, for polarizabilities that are
continuous at `u = 0`. -/
theorem tendsto_casimirPolderEnergy_far (h₁ : IsPolarizability α₁) (h₂ : IsPolarizability α₂)
    (hc₁ : ContinuousWithinAt α₁ (Ici 0) 0) (hc₂ : ContinuousWithinAt α₂ (Ici 0) 0) :
    Tendsto (fun r => r ^ 7 * casimirPolderEnergy α₁ α₂ r) atTop
      (𝓝 (-(23 / (4 * π)) * (α₁ 0 / (4 * π)) * (α₂ 0 / (4 * π)))) := by
  obtain ⟨M₁, hM₁⟩ := h₁.bounded
  obtain ⟨M₂, hM₂⟩ := h₂.bounded
  have hpi := pi_ne_zero
  have hlim : Tendsto (fun r => ∫ x in Ioi (0 : ℝ), α₁ (x / r) * α₂ (x / r) * shape x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), α₁ 0 * α₂ 0 * shape x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => M₁ * M₂ * shape x)
      (Eventually.of_forall fun r => ?_) (Eventually.of_forall fun r => ?_)
      (integral_shape.1.const_mul _) ?_
    · exact (((h₁.measurable.comp (measurable_id.div_const r)).mul
        (h₂.measurable.comp (measurable_id.div_const r))).mul
        continuous_shape.measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have h0 := mul_nonneg (h₁.nonneg (x / r)) (h₂.nonneg (x / r))
      rw [Real.norm_of_nonneg (mul_nonneg h0 (shape_pos hx.le).le)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hM₁ _) (hM₂ _) (h₂.nonneg _)
        ((h₁.nonneg 0).trans (hM₁ 0))) (shape_pos hx.le).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have h0 : Tendsto (fun r : ℝ => x / r) atTop (𝓝[Ici 0] 0) := by
        refine tendsto_nhdsWithin_iff.2
          ⟨Tendsto.div_atTop tendsto_const_nhds tendsto_id, ?_⟩
        filter_upwards [eventually_gt_atTop 0] with r hr
        exact (div_pos hx hr).le
      exact ((hc₁.tendsto.comp h0).mul (hc₂.tendsto.comp h0)).mul_const _
  have h := hlim.const_mul (-(2 * π)⁻¹ * (8 * π ^ 2)⁻¹)
  have e : -(2 * π)⁻¹ * (8 * π ^ 2)⁻¹ * (∫ x in Ioi (0 : ℝ), α₁ 0 * α₂ 0 * shape x)
      = -(23 / (4 * π)) * (α₁ 0 / (4 * π)) * (α₂ 0 / (4 * π)) := by
    rw [integral_const_mul, integral_shape.2]
    field_simp
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have e2 : ∀ u, α₁ u * α₂ u * dipoleTrace u r
      = (8 * π ^ 2 * r ^ 6)⁻¹ * (α₁ (u * r / r) * α₂ (u * r / r) * shape (u * r)) := fun u => by
    rw [mul_div_cancel_right₀ _ hr.ne', dipoleTrace_eq]
    ring
  rw [casimirPolderEnergy]
  simp only [e2]
  rw [integral_const_mul, integral_comp_mul_right_Ioi
    (fun x => α₁ (x / r) * α₂ (x / r) * shape x) 0 hr, zero_mul, smul_eq_mul]
  have := hr.ne'
  field_simp

/-! ### London's law -/

/-- `∫₀^∞ du/(ω² + u²)² = π/(4ω³)`. -/
private theorem integral_inv_sq_add_sq {ω : ℝ} (hω : 0 < ω) :
    IntegrableOn (fun u => ((ω ^ 2 + u ^ 2) ^ 2)⁻¹) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), ((ω ^ 2 + u ^ 2) ^ 2)⁻¹ = π / (4 * ω ^ 3) := by
  set F : ℝ → ℝ := fun u => u / (ω ^ 2 + u ^ 2) / (2 * ω ^ 2) + arctan (u / ω) / (2 * ω ^ 3)
    with hF
  have hd : ∀ u : ℝ, HasDerivAt F ((ω ^ 2 + u ^ 2) ^ 2)⁻¹ u := by
    intro u
    have h0 : ω ^ 2 + u ^ 2 ≠ 0 := by positivity
    have h := (((hasDerivAt_id u).div ((hasDerivAt_pow 2 u).const_add (ω ^ 2)) h0).div_const
      (2 * ω ^ 2)).add ((((hasDerivAt_id u).div_const ω).arctan).div_const (2 * ω ^ 3))
    refine h.congr_deriv ?_
    have := hω.ne'
    have h1 : 1 + (u / ω) ^ 2 = (ω ^ 2 + u ^ 2) / ω ^ 2 := by field_simp
    simp only [id_eq, Nat.cast_ofNat, h1]
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 (0 / (2 * ω ^ 2) + π / 2 / (2 * ω ^ 3))) := by
    refine Tendsto.add (Tendsto.div_const ?_ _) (Tendsto.div_const ?_ _)
    · refine squeeze_zero' (g := fun u : ℝ => u⁻¹) ?_ ?_ tendsto_inv_atTop_zero
      · filter_upwards [eventually_gt_atTop 0] with u hu
        positivity
      · filter_upwards [eventually_gt_atTop 0] with u hu
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hu, ← sq]
        exact le_add_of_nonneg_left (sq_nonneg ω)
    · exact (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_id.atTop_div_const hω)
  have h0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ ((ω ^ 2 + u ^ 2) ^ 2)⁻¹ := fun u _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun u _ => hd u) h0 hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ => hd u) h0 hlim, hF]
  simp only [zero_div, zero_add, arctan_zero, add_zero, sub_zero]
  field_simp
  ring

/-- **London's law** for two equal oscillators:
`r⁶ U → -(3/4) ω₀ (α₀/4π)²`. -/
theorem tendsto_casimirPolderEnergy_near_oscillator {α₀ ω₀ : ℝ} (hα : 0 ≤ α₀) (hω : 0 < ω₀) :
    Tendsto (fun r => r ^ 6 * casimirPolderEnergy (oscillatorPolarizability α₀ ω₀)
        (oscillatorPolarizability α₀ ω₀) r) (𝓝[>] 0)
      (𝓝 (-(3 / 4) * ω₀ * (α₀ / (4 * π)) ^ 2)) := by
  have h := isPolarizability_oscillator hα hω.ne'
  obtain ⟨hi, hv⟩ := integral_inv_sq_add_sq hω
  have e : ∀ u, oscillatorPolarizability α₀ ω₀ u * oscillatorPolarizability α₀ ω₀ u
      = (α₀ * ω₀ ^ 2) ^ 2 * ((ω₀ ^ 2 + u ^ 2) ^ 2)⁻¹ := fun u => by
    rw [oscillatorPolarizability, ← inv_pow]
    ring
  have h2 := tendsto_casimirPolderEnergy_near h h (by
    simp only [e]
    exact hi.const_mul _)
  simp only [e] at h2
  rw [integral_const_mul, hv] at h2
  have e2 : -(3 / (16 * π ^ 3)) * ((α₀ * ω₀ ^ 2) ^ 2 * (π / (4 * ω₀ ^ 3)))
      = -(3 / 4) * ω₀ * (α₀ / (4 * π)) ^ 2 := by
    have := pi_ne_zero
    have := hω.ne'
    field_simp
    ring
  rwa [e2] at h2

/-- The exact shift of London's model, with `q = (α₀/4π)/r³`, has the same limit of `r⁶ ΔE`,
`-(3/4) ω₀ (α₀/4π)²`, now at large distances (`ħ = 1`): retardation is left out there. -/
theorem tendsto_londonShift_mul_pow {α₀ ω₀ : ℝ} (hα : α₀ ≠ 0) :
    Tendsto (fun r => r ^ 6 * (londonGroundEnergy 1 ω₀ (α₀ / (4 * π) / r ^ 3) - 3 * 1 * ω₀))
      atTop (𝓝 (-(3 / 4) * ω₀ * (α₀ / (4 * π)) ^ 2)) := by
  set a := α₀ / (4 * π) with ha
  have ha0 : a ≠ 0 := div_ne_zero hα (by positivity)
  have hq : Tendsto (fun r : ℝ => a / r ^ 3) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨Tendsto.div_atTop tendsto_const_nhds (tendsto_pow_atTop three_ne_zero), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact div_ne_zero ha0 (pow_ne_zero 3 hr.ne')
  have h := ((tendsto_londonShift_div_sq 1 ω₀).comp hq).mul_const (a ^ 2)
  have e : -(3 / 4) * 1 * ω₀ * a ^ 2 = -(3 / 4) * ω₀ * a ^ 2 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have := hr.ne'
  simp only [Function.comp_apply]
  field_simp

end PhysicsMath.AtomicPhysics.Molecules
