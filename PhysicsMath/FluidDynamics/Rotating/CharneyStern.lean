module

public import PhysicsMath.FluidDynamics.Rotating.EadyFlow
public import PhysicsMath.Mathematics.ComplexSecondOrderUnique
public import PhysicsMath.Mathematics.RayleighIdentity

/-!
# The theorem of Charney and Stern

Modes `φ(z) e^{ik(x − ct)}` of the linear quasi-geostrophic equations for a zonal flow `U(z)`
between plates at `z = 0` and `z = L`, with a gradient `q(z)` of the potential vorticity towards
the pole, obey in suitable units
`φ'' − μ² φ + (q/(U − c)) φ = 0`, `(U − c) φ' = U' φ` at both ends.
If a nonzero mode with `Im c ≠ 0` exists, then `q`, `−U'(0)` and `U'(L)` cannot all have the same
sign unless all of them vanish. So without temperature gradients at the plates (`U' = 0` there)
and with `q` of one sign the flow is stable. Eady's flow `U = z`, `q = 0` has `−U'(0) < 0 < U'(L)`,
which allows its instability.

## Physical assumptions
The linear **quasi-geostrophic** problem above (`IsCharneySternMode`) is an input that describes
the system.

## Main definitions
- `IsCharneySternMode`

## Main results
- `IsCharneySternMode.eq_zero_of_nonneg`, `eq_zero_of_nonpos`
- `IsEadyMode.isCharneySternMode`: Eady's problem is a case

## Not covered
Neutral disturbances, the existence of growing modes and jets that depend on the latitude.

## References
- J. G. Charney, M. E. Stern, *On the Stability of Internal Baroclinic Jets in a Rotating
  Atmosphere*, J. Atmos. Sci. **19**, 159 (1962)
-/

@[expose] public section

open MeasureTheory Set Complex intervalIntegral PhysicsMath.Mathematics
open scoped ComplexConjugate Topology

namespace PhysicsMath.FluidDynamics.Rotating

/-- A mode of the quasi-geostrophic problem for the flow `U` with the gradient `q` of potential
vorticity: `φ'' = (μ² − q/(U − c)) φ` on `[0, L]` and `(U − c) φ' = U' φ` at both ends. -/
structure IsCharneySternMode (L μ : ℝ) (c : ℂ) (U q : ℝ → ℝ) (φ : ℝ → ℂ) : Prop where
  width_pos : 0 < L
  contDiff_flow : ContDiff ℝ 1 U
  continuous_gradient : Continuous q
  contDiff_amplitude : ContDiff ℝ 2 φ
  /-- The potential vorticity of the disturbance. -/
  eq : ∀ z ∈ Icc 0 L, deriv (deriv φ) z = (μ ^ 2 - q z / (U z - c)) * φ z
  lower : ((U 0 : ℂ) - c) * deriv φ 0 = (deriv U 0 : ℝ) * φ 0
  upper : ((U L : ℂ) - c) * deriv φ L = (deriv U L : ℝ) * φ L

/-- Eady's problem is the case `U = z`, `q = 0`. -/
theorem IsEadyMode.isCharneySternMode {μ : ℝ} {c : ℂ} {φ : ℝ → ℂ} (h : IsEadyMode μ c φ) :
    IsCharneySternMode 1 μ c id 0 φ where
  width_pos := one_pos
  contDiff_flow := contDiff_id
  continuous_gradient := continuous_const
  contDiff_amplitude := h.contDiff_amplitude
  eq z hz := by simpa using h.eq z hz
  lower := by simpa using h.lower
  upper := by simpa using h.upper

namespace IsCharneySternMode

variable {L μ : ℝ} {c : ℂ} {U q : ℝ → ℝ} {φ : ℝ → ℂ}

/-- A nonzero mode with `Im c ≠ 0` has only simple zeros. -/
private theorem deriv_ne_zero_of_eq_zero (H : IsCharneySternMode L μ c U q φ)
    (ne : ∀ z, (U z : ℂ) - c ≠ 0) (hφ : ∃ z ∈ Icc 0 L, φ z ≠ 0) :
    ∀ z ∈ Icc 0 L, φ z = 0 → deriv φ z ≠ 0 := by
  intro z hz h h'
  have ca : ContinuousOn (fun z => (μ : ℂ) ^ 2 - q z / (U z - c)) (Icc 0 L) :=
    (continuous_const.sub ((continuous_ofReal.comp H.continuous_gradient).div
      ((continuous_ofReal.comp H.contDiff_flow.continuous).sub continuous_const) ne)).continuousOn
  obtain ⟨w, hw, hne⟩ := hφ
  exact hne (eq_zero_of_deriv_deriv_eq_mul H.contDiff_amplitude ca H.eq hz h h' w hw)

/-- A continuous `q` that vanishes wherever a function with only simple zeros does not, vanishes
everywhere. -/
private theorem eq_zero_of_simple_zeros {f : ℝ → ℂ} {q : ℝ → ℝ} (hl : 0 < L)
    (hf : Differentiable ℝ f) (hq : Continuous q)
    (nozero : ∀ z ∈ Icc 0 L, f z = 0 → deriv f z ≠ 0)
    (away : ∀ z ∈ Icc 0 L, f z ≠ 0 → q z = 0) : ∀ z ∈ Icc 0 L, q z = 0 := by
  intro z hz
  by_cases h : f z = 0
  swap
  · exact away z hz h
  have ev : ∀ᶠ w in 𝓝[Icc 0 L \ {z}] z, q w = 0 := by
    have h1 : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := (hf z).hasDerivAt.eventually_ne (nozero z hz h)
    have h2 : 𝓝[Icc 0 L \ {z}] z ≤ 𝓝[≠] z := nhdsWithin_mono _ fun w hw => hw.2
    filter_upwards [h2 h1, self_mem_nhdsWithin] with w hw hw'
    exact away w hw'.1 hw
  have : (𝓝[Icc 0 L \ {z}] z).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have acc := (uniqueDiffOn_Icc hl z hz).accPt
    rwa [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at acc
  exact tendsto_nhds_unique (hq.continuousAt.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (ev.mono fun w hw => hw.symm))

/-- **The theorem of Charney and Stern**: if a nonzero mode with `Im c ≠ 0` has `q ≥ 0` inside,
`U'(0) ≤ 0` and `U'(L) ≥ 0`, then all three vanish. -/
theorem eq_zero_of_nonneg (H : IsCharneySternMode L μ c U q φ) (hc : c.im ≠ 0)
    (hφ : ∃ z ∈ Icc 0 L, φ z ≠ 0) (hq : ∀ z ∈ Icc 0 L, 0 ≤ q z) (h0 : deriv U 0 ≤ 0)
    (hL : 0 ≤ deriv U L) : (∀ z ∈ Icc 0 L, q z = 0) ∧ deriv U 0 = 0 ∧ deriv U L = 0 := by
  have hl := H.width_pos
  have cU := H.contDiff_flow.continuous
  have cq := H.continuous_gradient
  have ne : ∀ z, (U z : ℂ) - c ≠ 0 := fun z e => hc (by
    have := congrArg Complex.im e
    simpa using this)
  have nne : ∀ z, normSq ((U z : ℂ) - c) ≠ 0 := fun z => (normSq_pos.2 (ne z)).ne'
  have cφ := H.contDiff_amplitude.continuous
  set Q : ℝ → ℝ := fun z => normSq (φ z) / normSq ((U z : ℂ) - c) with hQ
  have cQ : Continuous Q := (continuous_normSq.comp cφ).div
    (continuous_normSq.comp ((continuous_ofReal.comp cU).sub continuous_const)) nne
  have Q0 : ∀ z, 0 ≤ Q z := fun z => div_nonneg (normSq_nonneg _) (normSq_nonneg _)
  have nozero := H.deriv_ne_zero_of_eq_zero ne hφ
  have ends : ∀ z ∈ Icc 0 L, ((U z : ℂ) - c) * deriv φ z = (deriv U z : ℝ) * φ z →
      0 < Q z := by
    intro z hz e
    have h : φ z ≠ 0 := fun h => by
      rw [h, mul_zero, mul_eq_zero] at e
      exact nozero z hz h (e.resolve_left (ne z))
    exact div_pos (normSq_pos.2 h) (normSq_pos.2 (ne z))
  have Qa := ends 0 ⟨le_rfl, hl.le⟩ H.lower
  have Qb := ends L ⟨hl.le, le_rfl⟩ H.upper
  have id := conj_mul_deriv_sub_eq hl.le hc cU cq H.contDiff_amplitude H.eq
  have bdry : ∀ z, ((U z : ℂ) - c) * deriv φ z = (deriv U z : ℝ) * φ z →
      (conj (φ z) * deriv φ z).im = deriv U z * Q z * c.im := by
    intro z e
    have h : conj (φ z) * deriv φ z
        = ((deriv U z * Q z : ℝ) : ℂ) * conj ((U z : ℂ) - c) := by
      have d : deriv φ z = (deriv U z : ℝ) * φ z / ((U z : ℂ) - c) := by
        rw [eq_div_iff (ne z), mul_comm, e]
      have n : (normSq ((U z : ℂ) - c) : ℂ) ≠ 0 := ofReal_ne_zero.2 (nne z)
      rw [d, hQ]
      push_cast
      rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
      have : conj ((U z : ℂ) - c) ≠ 0 := (map_ne_zero _).2 (ne z)
      have := ne z
      field_simp
    rw [h, im_ofReal_mul, conj_im, sub_im, ofReal_im, zero_sub, neg_neg]
  have im := congrArg Complex.im id
  rw [sub_im, bdry L H.upper, bdry 0 H.lower] at im
  simp only [sub_im, ofReal_im, ofReal_re, mul_im, I_im, I_re, mul_one, mul_zero, add_zero,
    zero_sub] at im
  set J := ∫ z in (0 : ℝ)..L, q z * Q z with hJ
  have J0 : 0 ≤ J := integral_nonneg hl.le fun z hz => mul_nonneg (hq z hz) (Q0 z)
  have sum : deriv U L * Q L + -deriv U 0 * Q 0 + J = 0 := by
    have : c.im * (deriv U L * Q L + -deriv U 0 * Q 0 + J) = 0 := by linear_combination im
    exact (mul_eq_zero.1 this).resolve_left hc
  have tL : 0 ≤ deriv U L * Q L := mul_nonneg hL Qb.le
  have t0 : 0 ≤ -deriv U 0 * Q 0 := mul_nonneg (neg_nonneg.2 h0) Qa.le
  have eL : deriv U L * Q L = 0 := by linarith
  have e0 : -deriv U 0 * Q 0 = 0 := by linarith
  have eJ : J = 0 := by linarith
  refine ⟨?_, neg_eq_zero.1 ((mul_eq_zero.1 e0).resolve_right Qa.ne'),
    (mul_eq_zero.1 eL).resolve_right Qb.ne'⟩
  have cG : Continuous fun z => q z * Q z := cq.mul cQ
  have qQ : ∀ z ∈ Icc 0 L, q z * Q z = 0 := by
    intro z hz
    by_contra hne
    have := integral_pos hl cG.continuousOn
      (fun w hw => mul_nonneg (hq w (Ioc_subset_Icc_self hw)) (Q0 w))
      ⟨z, hz, lt_of_le_of_ne (mul_nonneg (hq z hz) (Q0 z)) (Ne.symm hne)⟩
    exact this.ne' eJ
  have away : ∀ z ∈ Icc 0 L, φ z ≠ 0 → q z = 0 := by
    intro z hz h
    have : Q z ≠ 0 := div_ne_zero (normSq_pos.2 h).ne' (nne z)
    exact (mul_eq_zero.1 (qQ z hz)).resolve_right this
  exact eq_zero_of_simple_zeros hl (H.contDiff_amplitude.differentiable two_ne_zero) cq nozero away

/-- The same with the opposite signs: `q ≤ 0`, `U'(0) ≥ 0` and `U'(L) ≤ 0`. -/
theorem eq_zero_of_nonpos (H : IsCharneySternMode L μ c U q φ) (hc : c.im ≠ 0)
    (hφ : ∃ z ∈ Icc 0 L, φ z ≠ 0) (hq : ∀ z ∈ Icc 0 L, q z ≤ 0) (h0 : 0 ≤ deriv U 0)
    (hL : deriv U L ≤ 0) : (∀ z ∈ Icc 0 L, q z = 0) ∧ deriv U 0 = 0 ∧ deriv U L = 0 := by
  -- the equations do not change if `U`, `c` and `q` change their signs
  have H' : IsCharneySternMode L μ (-c) (fun z => -U z) (fun z => -q z) φ := by
    refine ⟨H.width_pos, H.contDiff_flow.neg, H.continuous_gradient.neg, H.contDiff_amplitude,
      fun z hz => ?_, ?_, ?_⟩
    · rw [H.eq z hz]
      have e : ((-q z : ℝ) : ℂ) / (((-U z : ℝ) : ℂ) - -c) = q z / (U z - c) := by
        rw [ofReal_neg, ofReal_neg, neg_sub_neg, ← neg_sub (U z : ℂ), neg_div_neg_eq]
      rw [e]
    · rw [deriv.fun_neg, ofReal_neg, ofReal_neg, neg_sub_neg, neg_mul, ← H.lower]
      ring
    · rw [deriv.fun_neg, ofReal_neg, ofReal_neg, neg_sub_neg, neg_mul, ← H.upper]
      ring
  obtain ⟨a, b, d⟩ := H'.eq_zero_of_nonneg (by simpa using hc) hφ
    (fun z hz => neg_nonneg.2 (hq z hz)) (by rw [deriv.fun_neg]; exact neg_nonpos.2 h0)
    (by rw [deriv.fun_neg]; exact neg_nonneg.2 hL)
  rw [deriv.fun_neg, neg_eq_zero] at b d
  exact ⟨fun z hz => neg_eq_zero.1 (a z hz), b, d⟩

end IsCharneySternMode

end PhysicsMath.FluidDynamics.Rotating
