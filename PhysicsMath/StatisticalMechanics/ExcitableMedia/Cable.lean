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
    (h2 : ∀ x, HasDerivAt V' (V x / lam ^ 2) x) (h0 : V 0 = V₀) (hend : V' ℓ = 0) {x : ℝ}
    (hx : x ∈ Icc 0 ℓ) : V x = V₀ * cosh ((ℓ - x) / lam) / cosh (ℓ / lam) := by
  obtain ⟨W, W', hW, hW1, hW2, hW0, hWend⟩ := cable_closedEnd hlam ℓ V₀
  set u := V - W with hu
  set u' := V' - W' with hu'
  have d1 : ∀ x, HasDerivAt u (u' x) x := fun x => (h1 x).sub (hW1 x)
  have d2 : ∀ x, HasDerivAt u' (u x / lam ^ 2) x := fun x =>
    ((h2 x).sub (hW2 x)).congr_deriv (by rw [hu, Pi.sub_apply, sub_div])
  -- `u u'` increases and vanishes at both ends
  set g : ℝ → ℝ := fun x => u x * u' x with hg
  have dg : ∀ x, HasDerivAt g (u' x ^ 2 + (u x / lam) ^ 2) x := fun x =>
    ((d1 x).mul (d2 x)).congr_deriv (by rw [div_pow]; ring)
  have hmono : Monotone g := monotone_of_hasDerivAt_nonneg dg fun x =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hg0 : g 0 = 0 := by simp [hg, hu, h0, hW0]
  have hgl : g ℓ = 0 := by simp [hg, hu', hend, hWend]
  have hzero : ∀ y ∈ Icc 0 ℓ, g y = 0 := fun y hy =>
    le_antisymm (hgl ▸ hmono hy.2) (hg0 ▸ hmono hy.1)
  have huz : ∀ y ∈ Ioo 0 ℓ, u y = 0 := fun y hy => by
    have h := (dg y).unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz => hzero z (Ioo_subset_Icc_self hz)))
    have h3 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    exact (div_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 h3.2)).resolve_right hlam
  have hux : u x = 0 := by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h]
      simp [hu, h0, hW0]
    have hcl : x ∈ closure (Ioo 0 ℓ) := by
      rw [closure_Ioo (h.trans_le hx.2).ne]
      exact hx
    have hc : Continuous u := continuous_iff_continuousAt.2 fun z => (d1 z).continuousAt
    exact closure_minimal (fun z hz => huz z hz) (isClosed_eq hc continuous_const) hcl
  rw [hu, Pi.sub_apply, sub_eq_zero, hW] at hux
  exact hux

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
