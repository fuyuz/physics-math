module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.BoundedHalfLineSolution
public import PhysicsMath.Mathematics.HeatKernel

/-!
# The cable equation of a dendrite

A thin fibre with a leaky membrane, below the threshold: the voltage obeys
`λ² V_xx = τ V_t + V`, with the length constant `λ` and the time constant `τ` of the membrane
(Rall). A steady voltage at one end decays exponentially into the fibre; a closed end raises it; a
charge that is deposited at a point spreads like heat and leaks away.

## Physical assumptions
The linear cable equation is an input that describes the system: a uniform cylinder with a passive
membrane, no voltage differences across the cross section. It does not describe the pulse.

## Main results
- `cable_steady_eq`: the only bounded steady voltage on a half line is `V₀ e^{-x/λ}`
- `cable_closedEnd_eq`, `cable_closedEnd`: with a closed end at `ℓ` it is
  `V₀ cosh ((ℓ - x)/λ) / cosh (ℓ/λ)`
- `cable_pointCharge`, `integral_pointCharge`, `tendsto_integral_pointCharge_mul`: the solution
  for a point charge is the heat kernel times `e^{-t/τ}`

## References
- W. Rall, *Branching dendritic trees and motoneuron membrane resistivity*, Exp. Neurol. **1**,
  491 (1959), doi 10.1016/0014-4886(59)90046-9
-/

@[expose] public section

open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ExcitableMedia

open Mathematics

variable {lam ℓ τ V₀ : ℝ} {V V' : ℝ → ℝ}

/-- **The steady voltage of a long fibre**: a bounded solution of `λ² V'' = V` on `x > 0` is
`V(0) e^{-x/λ}`. -/
theorem cable_steady_eq (hlam : 0 < lam) (hV : ContinuousOn V (Ici 0))
    (hV' : ContinuousOn V' (Ici 0)) (h1 : ∀ x, 0 < x → HasDerivAt V (V' x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt V' (V x / lam ^ 2) x) {M : ℝ} (hM : ∀ x, 0 ≤ x → |V x| ≤ M)
    {x : ℝ} (hx : 0 ≤ x) : V x = V 0 * exp (-x / lam) := by
  have hmaps : MapsTo (fun t => lam * t) (Ici 0) (Ici 0) := fun t ht => mul_nonneg hlam.le ht
  have hc : ContinuousOn (fun t => lam * t) (Ici 0) := by fun_prop
  have hl : ∀ t, HasDerivAt (fun t => lam * t) lam t := fun t => by
    simpa using (hasDerivAt_id t).const_mul lam
  have h := (eq_mul_exp_of_bounded (c := 0) (M := M) (u := fun t => V (lam * t))
    (u' := fun t => lam * V' (lam * t)) (hV.comp hc hmaps)
    ((hV'.comp hc hmaps).const_smul lam)
    (fun t ht => ((h1 _ (mul_pos hlam ht)).comp t (hl t)).congr_deriv (mul_comm _ _))
    (fun t ht => by
      refine (((h2 _ (mul_pos hlam ht)).comp t (hl t)).const_mul lam).congr_deriv ?_
      have := hlam.ne'
      field_simp
      ring)
    (fun t ht => hM _ (mul_nonneg hlam.le ht))).1 (x / lam) (div_nonneg hx hlam.le)
  have hroot : decayRoot 0 = -1 := by
    have h4 : √((0 : ℝ) ^ 2 + 4) = 2 := by
      rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
    rw [decayRoot, h4]
    norm_num
  rw [mul_div_cancel₀ _ hlam.ne', mul_zero, hroot, neg_one_mul, ← neg_div] at h
  exact h

/-- **A closed end**: the voltage `V₀ cosh ((ℓ - x)/λ) / cosh (ℓ/λ)` solves `λ² V'' = V`, has the
value `V₀` at `0` and no current at `ℓ`. -/
theorem cable_closedEnd (hlam : lam ≠ 0) (ℓ V₀ : ℝ) :
    ∃ V V' : ℝ → ℝ, V = (fun x => V₀ * cosh ((ℓ - x) / lam) / cosh (ℓ / lam)) ∧
      (∀ x, HasDerivAt V (V' x) x) ∧ (∀ x, HasDerivAt V' (V x / lam ^ 2) x) ∧ V 0 = V₀ ∧
      V' ℓ = 0 := by
  have hu : ∀ x, HasDerivAt (fun x => (ℓ - x) / lam) (-1 / lam) x := fun x => by
    simpa using ((hasDerivAt_id x).const_sub ℓ).div_const lam
  refine ⟨_, fun x => V₀ * (sinh ((ℓ - x) / lam) * (-1 / lam)) / cosh (ℓ / lam), rfl,
    fun x => (((hu x).cosh).const_mul V₀).div_const _, fun x => ?_, ?_, ?_⟩
  · refine (((((hu x).sinh).mul_const (-1 / lam)).const_mul V₀).div_const _).congr_deriv ?_
    field_simp
  · rw [sub_zero, mul_div_assoc, div_self (cosh_pos _).ne', mul_one]
  · simp only [sub_self, zero_div, sinh_zero, zero_mul, mul_zero]

/-- **The solution with a closed end is unique.** -/
theorem cable_closedEnd_eq (hlam : lam ≠ 0) (h1 : ∀ x, HasDerivAt V (V' x) x)
    (h2 : ∀ x, HasDerivAt V' (V x / lam ^ 2) x) (h0 : V 0 = V₀) (hend : V' ℓ = 0) (x : ℝ) :
    V x = V₀ * cosh ((ℓ - x) / lam) / cosh (ℓ / lam) := by
  -- `V' + s V` is a multiple of `e^{s x}` for both signs `s = ±1/λ`
  have key : ∀ s : ℝ, s ^ 2 = (lam ^ 2)⁻¹ → ∀ y,
      V' y + s * V y = s * V ℓ * exp (s * (y - ℓ)) := fun s hs y => by
    have d : ∀ z, HasDerivAt (fun z => (V' z + s * V z) * exp (-(s * z))) 0 z := fun z => by
      refine (((h2 z).fun_add ((h1 z).const_mul s)).fun_mul
        ((hasDerivAt_id' z).const_mul s).fun_neg.exp).congr_deriv ?_
      rw [div_eq_mul_inv, ← hs]
      ring
    have h := is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt)
      (fun z => (d z).deriv) y ℓ
    rw [hend, zero_add] at h
    rw [show s * (y - ℓ) = -(s * ℓ) + s * y by ring, exp_add, ← mul_assoc, ← h, mul_assoc,
      ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hsq : lam⁻¹ ^ 2 = (lam ^ 2)⁻¹ := inv_pow _ _
  have hV : ∀ y, V y = V ℓ * cosh ((ℓ - y) / lam) := fun y => by
    have hp := key lam⁻¹ hsq y
    have hm := key (-lam⁻¹) (by rw [neg_sq, hsq]) y
    rw [show (ℓ - y) / lam = -(lam⁻¹ * (y - ℓ)) by ring, cosh_neg, cosh_eq]
    rw [neg_mul lam⁻¹ (y - ℓ)] at hm
    apply mul_left_cancel₀ (inv_ne_zero hlam)
    linear_combination (hp - hm) / 2
  have h := hV 0
  rw [h0, sub_zero] at h
  rw [hV x, h, mul_div_right_comm, mul_div_cancel_right₀ _ (cosh_pos _).ne']

/-- The voltage of a charge `Q` (in units of voltage times length) deposited at `x = 0` at the time
`0`: the heat kernel with `D = λ²/τ`, times `e^{-t/τ}`. -/
noncomputable def pointCharge (lam τ Q t x : ℝ) : ℝ :=
  Q * exp (-t / τ) * heatKernel (lam ^ 2 / τ) t x

/-- **The point charge solves the cable equation** `λ² V_xx = τ V_t + V` for `t > 0`. -/
theorem cable_pointCharge (hlam : lam ≠ 0) (hτ : 0 < τ) (Q : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∃ Vx : ℝ → ℝ, ∃ Vxx Vt : ℝ,
      (∀ y, HasDerivAt (pointCharge lam τ Q t) (Vx y) y) ∧ HasDerivAt Vx Vxx x ∧
      HasDerivAt (fun s => pointCharge lam τ Q s x) Vt t ∧
      lam ^ 2 * Vxx = τ * Vt + pointCharge lam τ Q t x := by
  have hD : 0 < lam ^ 2 / τ := by positivity
  refine ⟨fun y => Q * exp (-t / τ) * heatKernelDeriv (lam ^ 2 / τ) t y,
    Q * exp (-t / τ) * heatKernelDeriv₂ (lam ^ 2 / τ) t x, _,
    fun y => (hasDerivAt_heatKernel_space hD.ne' ht.ne' y).const_mul _,
    (hasDerivAt_heatKernelDeriv hD.ne' ht.ne' x).const_mul _,
    ((((hasDerivAt_neg t).div_const τ).exp.const_mul Q).mul
      (hasDerivAt_heatKernel_time hD ht x)), ?_⟩
  unfold pointCharge
  have := hτ.ne'
  field_simp
  ring

/-- **The charge leaks away**: what is left at the time `t` is `Q e^{-t/τ}`. -/
theorem integral_pointCharge (hlam : lam ≠ 0) (hτ : 0 < τ) (Q : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x, pointCharge lam τ Q t x = Q * exp (-t / τ) := by
  have hD : 0 < lam ^ 2 / τ := by positivity
  have hv : (2 * (lam ^ 2 / τ) * t).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (by positivity)).ne'
  simp only [pointCharge, integral_const_mul,
    heatKernel_eq_gaussianPDFReal (mul_pos hD ht).le, integral_gaussianPDFReal_eq_one 0 hv,
    mul_one]

/-- **At the time `0` the charge is at the point `0`**: the voltage, weighted with a bounded
function `f` that is continuous there, tends to `Q f(0)`. -/
theorem tendsto_integral_pointCharge_mul (hlam : lam ≠ 0) (hτ : 0 < τ) (Q : ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) (h0 : ContinuousAt f 0) :
    Tendsto (fun t => ∫ x, pointCharge lam τ Q t x * f x) (𝓝[>] 0) (𝓝 (Q * f 0)) := by
  have hD : 0 < lam ^ 2 / τ := by positivity
  have he : Tendsto (fun t => Q * exp (-t / τ)) (𝓝[>] 0) (𝓝 Q) := by
    have h : Continuous fun t => Q * exp (-t / τ) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (he.mul (tendsto_heatSolution hD hf hC h0)).congr fun t => ?_
  have hsym : ∀ y, heatKernel (lam ^ 2 / τ) t (0 - y) = heatKernel (lam ^ 2 / τ) t y :=
    fun y => by rw [heatKernel, heatKernel, zero_sub, neg_sq]
  simp only [heatSolution, hsym, pointCharge, mul_assoc, integral_const_mul]

end PhysicsMath.StatisticalMechanics.ExcitableMedia
