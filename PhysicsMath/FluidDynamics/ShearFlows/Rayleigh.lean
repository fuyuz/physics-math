module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.FluidDynamics.ShearFlows.LinearizedEuler

/-!
# Rayleigh's and Fjørtoft's criteria and Howard's semicircle

A growing or decaying mode `φ(x₃) e^{ik(x₁ − ct)}`, `Im c ≠ 0`, of the parallel flow `V(x₃) e₁`
between the walls `x₃ = 0` and `x₃ = h` can exist only if
* `V''` takes both signs, so the profile has an inflection point (Rayleigh);
* for every constant `K` there is a point with `V'' (V − K) < 0` (Fjørtoft);
* `c` lies in the disc whose diameter is the range of `V` (Howard), so that the growth rate is at
  most `|k| (max V − min V)/2`.

So the flows of Couette and of Poiseuille have no such mode. With viscosity Poiseuille flow does
have growing modes above a Reynolds number near `5772` (a numerical value, not covered here):
viscosity can destabilize.

## Physical assumptions
Rayleigh's equation with `φ = 0` at the walls; see `LinearizedEuler.lean`.

## Main definitions
- `IsRayleighSolution`

## Main results
- `IsRayleighSolution.exists_inflection`, `fjortoft`, `howard`, `growth_rate_le`
- `IsRayleighSolution.eq_zero_of_const_second_deriv`

## Not covered
The existence of growing modes, and the continuous spectrum of neutral disturbances.

## References
- Lord Rayleigh, *On the Stability, or Instability, of certain Fluid Motions*, Proc. Lond. Math.
  Soc. **s1-11**, 57 (1879)
- L. N. Howard, *Note on a paper of John W. Miles*, J. Fluid Mech. **10**, 509 (1961)
-/

@[expose] public section

open MeasureTheory Set Complex intervalIntegral
open scoped ComplexConjugate

namespace PhysicsMath.FluidDynamics.ShearFlows

/-- A solution of Rayleigh's equation `(V − c)(φ'' − k²φ) = V'' φ` on `[0, h]` with `φ = 0` at the
walls. -/
structure IsRayleighSolution (h k : ℝ) (c : ℂ) (V : ℝ → ℝ) (φ : ℝ → ℂ) : Prop where
  height_pos : 0 < h
  contDiff_profile : ContDiff ℝ 2 V
  contDiff_amplitude : ContDiff ℝ 2 φ
  /-- Rayleigh's equation. -/
  eq : ∀ z ∈ Icc 0 h,
    ((V z : ℂ) - c) * (deriv (deriv φ) z - k ^ 2 * φ z) = ((deriv (deriv V) z : ℝ) : ℂ) * φ z
  lower : φ 0 = 0
  upper : φ h = 0

namespace IsRayleighSolution

variable {h k : ℝ} {c : ℂ} {V : ℝ → ℝ} {φ : ℝ → ℂ}

/-- A continuous nonnegative function with vanishing integral vanishes. -/
private theorem eq_zero_of_integral_eq_zero {f : ℝ → ℝ} (hh : 0 < h) (hf : Continuous f)
    (h0 : ∀ z ∈ Icc 0 h, 0 ≤ f z) (hi : ∫ z in (0 : ℝ)..h, f z = 0) : ∀ z ∈ Icc 0 h, f z = 0 := by
  intro z hz
  by_contra hne
  have := integral_pos hh hf.continuousOn (fun w hw => h0 w (Ioc_subset_Icc_self hw))
    ⟨z, hz, lt_of_le_of_ne (h0 z hz) (Ne.symm hne)⟩
  exact this.ne' hi

/-- A function that vanishes at the lower wall and has no derivative in the layer vanishes. -/
private theorem eq_zero_of_deriv_eq_zero {f f' : ℝ → ℂ} (hf : ∀ z, HasDerivAt f (f' z) z)
    (h0 : f 0 = 0) (hd : ∀ z ∈ Icc 0 h, f' z = 0) : ∀ z ∈ Icc 0 h, f z = 0 := by
  intro z hz
  have c : Continuous f := continuous_iff_continuousAt.2 fun w => (hf w).continuousAt
  rw [constant_of_has_deriv_right_zero (a := 0) (b := h) c.continuousOn (fun w hw => by
    have d := hf w
    rw [hd w (Ico_subset_Icc_self hw)] at d
    exact d.hasDerivWithinAt) z hz, h0]

/-- Integration by parts for a function that vanishes at both walls. -/
private theorem integral_conj_mul_deriv {F F' P P' : ℝ → ℂ} (hF : ∀ z, HasDerivAt F (F' z) z)
    (hP : ∀ z, HasDerivAt P (P' z) z) (cF' : Continuous F') (cP' : Continuous P') (h0 : F 0 = 0)
    (h1 : F h = 0) :
    ∫ z in (0 : ℝ)..h, conj (F z) * P' z = -∫ z in (0 : ℝ)..h, conj (F' z) * P z := by
  have hc : ∀ z, HasDerivAt (fun z => conj (F z)) (conj (F' z)) z := fun z =>
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z (hF z)
  rw [integral_mul_deriv_eq_deriv_mul (fun z _ => hc z) (fun z _ => hP z)
    ((continuous_conj.comp cF').intervalIntegrable _ _) (cP'.intervalIntegrable _ _), h0, h1,
    map_zero, zero_mul, zero_mul, sub_zero, zero_sub]

private theorem facts (H : IsRayleighSolution h k c V φ) (hc : c.im ≠ 0) :
    (∀ z : ℝ, (V z : ℂ) - c ≠ 0) ∧ Differentiable ℝ V ∧ Differentiable ℝ φ
      ∧ Differentiable ℝ (deriv V) ∧ Differentiable ℝ (deriv φ) ∧ Continuous (deriv (deriv V))
      ∧ Continuous (deriv (deriv φ)) := by
  have V1 := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) V from H.contDiff_profile)).2.2
  have φ1 := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) φ from H.contDiff_amplitude)).2.2
  refine ⟨fun z e => hc ?_, H.contDiff_profile.differentiable two_ne_zero,
    H.contDiff_amplitude.differentiable two_ne_zero, V1.differentiable one_ne_zero,
    φ1.differentiable one_ne_zero, V1.continuous_deriv_one, φ1.continuous_deriv_one⟩
  have := congrArg Complex.im e
  simpa using this

/-- The two identities of Rayleigh: with `Q = |φ|²/|V − c|²`, `∫V'' Q = 0` and
`∫ V'' (V − Re c) Q = −∫(|φ'|² + k²|φ|²)`. -/
private theorem rayleigh_identities (H : IsRayleighSolution h k c V φ) (hc : c.im ≠ 0) :
    (∫ z in (0 : ℝ)..h, deriv (deriv V) z * (normSq (φ z) / normSq ((V z : ℂ) - c))) = 0
      ∧ (∫ z in (0 : ℝ)..h,
          deriv (deriv V) z * (V z - c.re) * (normSq (φ z) / normSq ((V z : ℂ) - c)))
        = -∫ z in (0 : ℝ)..h, (normSq (deriv φ z) + k ^ 2 * normSq (φ z)) := by
  obtain ⟨ne, dV, dφ, -, ddφ, cV, cφ⟩ := H.facts hc
  have hh := H.height_pos.le
  have cVc : Continuous fun z => (V z : ℂ) - c :=
    (continuous_ofReal.comp dV.continuous).sub continuous_const
  have nne : ∀ z, normSq ((V z : ℂ) - c) ≠ 0 := fun z => (normSq_pos.2 (ne z)).ne'
  set Q : ℝ → ℝ := fun z => normSq (φ z) / normSq ((V z : ℂ) - c) with hQ
  have cQ : Continuous Q := (continuous_normSq.comp dφ.continuous).div
    (continuous_normSq.comp cVc) nne
  set A : ℝ → ℝ := fun z => normSq (deriv φ z) + k ^ 2 * normSq (φ z) with hA
  have cA : Continuous A := (continuous_normSq.comp ddφ.continuous).add
    (continuous_const.mul (continuous_normSq.comp dφ.continuous))
  set B : ℝ → ℝ := fun z => deriv (deriv V) z * (V z - c.re) * Q z with hB
  set C : ℝ → ℝ := fun z => deriv (deriv V) z * Q z with hC
  have cB : Continuous B := (cV.mul (dV.continuous.sub continuous_const)).mul cQ
  have cC : Continuous C := cV.mul cQ
  have ibp := integral_conj_mul_deriv (h := h) (F := φ) (F' := deriv φ) (P := deriv φ)
    (P' := deriv (deriv φ)) (fun z => (dφ z).hasDerivAt) (fun z => (ddφ z).hasDerivAt)
    ddφ.continuous cφ H.lower H.upper
  have pt : ∀ z ∈ uIcc 0 h, conj (φ z) * deriv (deriv φ) z + conj (deriv φ z) * deriv φ z
      = ((A z + B z : ℝ) : ℂ) + ((c.im * C z : ℝ) : ℂ) * I := by
    intro z hz
    rw [uIcc_of_le hh] at hz
    have e : deriv (deriv φ) z = k ^ 2 * φ z
        + ((deriv (deriv V) z : ℝ) : ℂ) * φ z / ((V z : ℂ) - c) := by
      rw [← H.eq z hz, mul_div_cancel_left₀ _ (ne z)]
      ring
    have inv : ((V z : ℂ) - c)⁻¹ = (((V z - c.re : ℝ) : ℂ) + (c.im : ℂ) * I)
        / (normSq ((V z : ℂ) - c) : ℂ) := by
      rw [inv_def, div_eq_mul_inv, ofReal_inv]
      congr 1
      apply Complex.ext <;> simp
    have m : ∀ w : ℂ, conj w * w = (normSq w : ℂ) := fun w => by
      rw [mul_comm, mul_conj]
    rw [m, e, div_eq_mul_inv, inv]
    simp only [hA, hB, hC, hQ]
    push_cast
    rw [← m (φ z), ← m (deriv φ z)]
    ring
  have i1 : IntervalIntegrable (fun z => conj (φ z) * deriv (deriv φ) z) volume 0 h :=
    ((continuous_conj.comp dφ.continuous).mul cφ).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun z => conj (deriv φ z) * deriv φ z) volume 0 h :=
    ((continuous_conj.comp ddφ.continuous).mul ddφ.continuous).intervalIntegrable _ _
  have zero : (∫ z in (0 : ℝ)..h, (((A z + B z : ℝ) : ℂ) + ((c.im * C z : ℝ) : ℂ) * I)) = 0 := by
    rw [← integral_congr pt, intervalIntegral.integral_add i1 i2, ibp, neg_add_cancel]
  have r1 : IntervalIntegrable (fun z => ((A z + B z : ℝ) : ℂ)) volume 0 h :=
    (continuous_ofReal.comp (cA.add cB)).intervalIntegrable _ _
  have r2 : IntervalIntegrable (fun z => ((c.im * C z : ℝ) : ℂ) * I) volume 0 h :=
    ((continuous_ofReal.comp (continuous_const.mul cC)).mul continuous_const).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_add r1 r2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (cA.intervalIntegrable _ _) (cB.intervalIntegrable _ _)] at zero
  have re := congrArg Complex.re zero
  have im := congrArg Complex.im zero
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
    sub_self, add_zero, zero_add, zero_re, zero_im] at re im
  exact ⟨(mul_eq_zero.1 im).resolve_left hc, by linear_combination re⟩

/-- **The criterion of Fjørtoft**: if a mode with `Im c ≠ 0` exists, then for every constant `K`
there is a point in the layer with `V'' (V − K) < 0`. -/
theorem fjortoft (H : IsRayleighSolution h k c V φ) (hc : c.im ≠ 0)
    (hφ : ∃ z ∈ Icc 0 h, φ z ≠ 0) (K : ℝ) : ∃ z ∈ Ioo 0 h, deriv (deriv V) z * (V z - K) < 0 := by
  obtain ⟨ne, dV, dφ, -, ddφ, cV, -⟩ := H.facts hc
  have hh := H.height_pos
  obtain ⟨h1, h2⟩ := H.rayleigh_identities hc
  have cVc : Continuous fun z => (V z : ℂ) - c :=
    (continuous_ofReal.comp dV.continuous).sub continuous_const
  have nne : ∀ z, normSq ((V z : ℂ) - c) ≠ 0 := fun z => (normSq_pos.2 (ne z)).ne'
  set Q : ℝ → ℝ := fun z => normSq (φ z) / normSq ((V z : ℂ) - c) with hQ
  have cQ : Continuous Q := (continuous_normSq.comp dφ.continuous).div
    (continuous_normSq.comp cVc) nne
  have Q0 : ∀ z, 0 ≤ Q z := fun z => div_nonneg (normSq_nonneg _) (normSq_nonneg _)
  by_contra hne
  push Not at hne
  set G : ℝ → ℝ := fun z => deriv (deriv V) z * (V z - K) * Q z with hG
  have cG : Continuous G := (cV.mul (dV.continuous.sub continuous_const)).mul cQ
  have G0 : ∀ z ∈ Icc 0 h, 0 ≤ G z := by
    have inner : ∀ z ∈ Ioo 0 h, 0 ≤ deriv (deriv V) z * (V z - K) := hne
    have cl : Icc 0 h ⊆ {z | 0 ≤ deriv (deriv V) z * (V z - K)} := by
      rw [← closure_Ioo hh.ne]
      exact closure_minimal inner (isClosed_le continuous_const
        (cV.mul (dV.continuous.sub continuous_const)))
    exact fun z hz => mul_nonneg (cl hz) (Q0 z)
  -- `∫ G` is at once nonnegative and equal to `−∫(|φ'|² + k²|φ|²)`
  have eG : (∫ z in (0 : ℝ)..h, G z)
      = -∫ z in (0 : ℝ)..h, (normSq (deriv φ z) + k ^ 2 * normSq (φ z)) := by
    have i1 : IntervalIntegrable (fun z => deriv (deriv V) z * (V z - c.re) * Q z) volume 0 h :=
      ((cV.mul (dV.continuous.sub continuous_const)).mul cQ).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun z => (c.re - K) * (deriv (deriv V) z * Q z)) volume 0 h :=
      (continuous_const.mul (cV.mul cQ)).intervalIntegrable _ _
    have e : ∀ z, G z = deriv (deriv V) z * (V z - c.re) * Q z
        + (c.re - K) * (deriv (deriv V) z * Q z) := fun z => by
      simp only [hG]
      ring
    simp only [e]
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, h1, h2,
      mul_zero, add_zero]
  set A : ℝ → ℝ := fun z => normSq (deriv φ z) + k ^ 2 * normSq (φ z) with hA
  have cA : Continuous A := (continuous_normSq.comp ddφ.continuous).add
    (continuous_const.mul (continuous_normSq.comp dφ.continuous))
  have A0 : ∀ z, 0 ≤ A z := fun z =>
    add_nonneg (normSq_nonneg _) (mul_nonneg (sq_nonneg _) (normSq_nonneg _))
  have iA : ∫ z in (0 : ℝ)..h, A z = 0 := by
    have a := integral_nonneg (μ := volume) hh.le fun z _ => A0 z
    have b := integral_nonneg (μ := volume) hh.le G0
    linarith
  have dzero : ∀ z ∈ Icc 0 h, deriv φ z = 0 := by
    intro z hz
    have h0 := eq_zero_of_integral_eq_zero hh cA (fun z _ => A0 z) iA z hz
    have := (add_eq_zero_iff_of_nonneg (normSq_nonneg _)
      (mul_nonneg (sq_nonneg k) (normSq_nonneg _))).1 h0
    exact normSq_eq_zero.1 this.1
  obtain ⟨z, hz, hz0⟩ := hφ
  exact hz0 (eq_zero_of_deriv_eq_zero (fun z => (dφ z).hasDerivAt) H.lower dzero z hz)

/-- **Rayleigh's criterion**: if a mode with `Im c ≠ 0` exists, then `V''` takes both signs inside
the layer, and so vanishes there: the profile has an inflection point. -/
theorem exists_inflection (H : IsRayleighSolution h k c V φ) (hc : c.im ≠ 0)
    (hφ : ∃ z ∈ Icc 0 h, φ z ≠ 0) :
    (∃ z ∈ Ioo 0 h, deriv (deriv V) z < 0) ∧ (∃ z ∈ Ioo 0 h, 0 < deriv (deriv V) z)
      ∧ ∃ z ∈ Ioo 0 h, deriv (deriv V) z = 0 := by
  obtain ⟨-, dV, -, -, -, cV, -⟩ := H.facts hc
  have hh := H.height_pos
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := h)).exists_bound_of_continuousOn
    dV.continuous.continuousOn
  have range : ∀ z ∈ Ioo 0 h, -B ≤ V z ∧ V z ≤ B := fun z hz =>
    abs_le.1 (hB z (Ioo_subset_Icc_self hz))
  have neg : ∃ z ∈ Ioo 0 h, deriv (deriv V) z < 0 := by
    obtain ⟨z, hz, h'⟩ := H.fjortoft hc hφ (-B - 1)
    refine ⟨z, hz, neg_of_mul_neg_left h' ?_⟩
    linarith [(range z hz).1]
  have pos : ∃ z ∈ Ioo 0 h, 0 < deriv (deriv V) z := by
    obtain ⟨z, hz, h'⟩ := H.fjortoft hc hφ (B + 1)
    refine ⟨z, hz, pos_of_mul_neg_left h' ?_⟩
    linarith [(range z hz).2]
  refine ⟨neg, pos, ?_⟩
  obtain ⟨a, ha, ha'⟩ := neg
  obtain ⟨b, hb, hb'⟩ := pos
  obtain ⟨z, hz, h0⟩ := intermediate_value_uIcc (a := a) (b := b) cV.continuousOn
    (show (0 : ℝ) ∈ uIcc (deriv (deriv V) a) (deriv (deriv V) b) from
      mem_uIcc_of_le ha'.le hb'.le)
  exact ⟨z, ordConnected_Ioo.uIcc_subset ha hb hz, h0⟩

/-- A profile with constant curvature, as those of Couette and of Poiseuille, has no mode with
`Im c ≠ 0`. -/
theorem eq_zero_of_const_second_deriv (H : IsRayleighSolution h k c V φ) (hc : c.im ≠ 0) {a : ℝ}
    (hV : ∀ z ∈ Ioo 0 h, deriv (deriv V) z = a) : ∀ z ∈ Icc 0 h, φ z = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨z, hz, h1⟩, ⟨w, hw, h2⟩, -⟩ := H.exists_inflection hc hne
  rw [hV z hz] at h1
  rw [hV w hw] at h2
  exact lt_asymm h1 h2

/-- A disc from a vanishing weighted mean: if `∫ (V − c)² Q = 0` with a weight `Q ≥ 0` of positive
integral, `Im c ≠ 0` and `a ≤ V ≤ b`, then `c` lies in the disc with the diameter `[a, b]`. -/
private theorem norm_sub_le_of_integral_sq_sub_mul_eq_zero {a b : ℝ} (hh : 0 < h) (hc : c.im ≠ 0)
    {Q : ℝ → ℝ} (cV : Continuous V) (cQ : Continuous Q) (Q0 : ∀ z, 0 ≤ Q z)
    (I0pos : 0 < ∫ z in (0 : ℝ)..h, Q z) (hV : ∀ z ∈ Icc 0 h, V z ∈ Icc a b)
    (zero : (∫ z in (0 : ℝ)..h, ((V z : ℂ) - c) ^ 2 * (Q z : ℂ)) = 0) :
    ‖c - ((a + b) / 2 : ℝ)‖ ≤ (b - a) / 2 := by
  -- the real and the imaginary part
  set I0 := ∫ z in (0 : ℝ)..h, Q z with hI0
  set I1 := ∫ z in (0 : ℝ)..h, V z * Q z with hI1
  set I2 := ∫ z in (0 : ℝ)..h, V z ^ 2 * Q z with hI2
  have i0 : IntervalIntegrable Q volume 0 h := cQ.intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun z => V z * Q z) volume 0 h :=
    (cV.mul cQ).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun z => V z ^ 2 * Q z) volume 0 h :=
    ((cV.pow 2).mul cQ).intervalIntegrable _ _
  have expand : (∫ z in (0 : ℝ)..h, ((V z : ℂ) - c) ^ 2 * (Q z : ℂ))
      = (I2 : ℂ) - 2 * c * (I1 : ℂ) + c ^ 2 * (I0 : ℂ) := by
    have j0 : IntervalIntegrable (fun z => c ^ 2 * (Q z : ℂ)) volume 0 h :=
      (continuous_const.mul (continuous_ofReal.comp cQ)).intervalIntegrable _ _
    have j1 : IntervalIntegrable (fun z => 2 * c * ((V z * Q z : ℝ) : ℂ)) volume 0 h :=
      (continuous_const.mul (continuous_ofReal.comp
        (cV.mul cQ))).intervalIntegrable _ _
    have j2 : IntervalIntegrable (fun z => ((V z ^ 2 * Q z : ℝ) : ℂ)) volume 0 h :=
      (continuous_ofReal.comp ((cV.pow 2).mul cQ)).intervalIntegrable _ _
    rw [integral_congr (g := fun z => ((V z ^ 2 * Q z : ℝ) : ℂ) - 2 * c * ((V z * Q z : ℝ) : ℂ)
        + c ^ 2 * (Q z : ℂ)) fun z _ => by
          push_cast
          ring,
      intervalIntegral.integral_add (j2.sub j1) j0, intervalIntegral.integral_sub j2 j1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  rw [expand] at zero
  have im := congrArg Complex.im zero
  have re := congrArg Complex.re zero
  simp only [pow_two c, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat, mul_zero, zero_mul, sub_zero, add_zero, zero_add, zero_re,
    zero_im] at re im
  have E1 : I1 = c.re * I0 := by
    have : c.im * (I1 - c.re * I0) = 0 := by linear_combination (-1 / 2 : ℝ) * im
    linear_combination (mul_eq_zero.1 this).resolve_left hc
  have E2 : I2 = (c.re ^ 2 + c.im ^ 2) * I0 := by
    linear_combination re + 2 * c.re * E1
  -- `∫(V − a)(V − b) Q ≤ 0`
  have neg : I2 - (a + b) * I1 + a * b * I0 ≤ 0 := by
    have le : (∫ z in (0 : ℝ)..h, (V z ^ 2 * Q z - (a + b) * (V z * Q z) + a * b * Q z))
        ≤ ∫ z in (0 : ℝ)..h, (0 : ℝ) := by
      refine integral_mono_on hh.le ((i2.sub (i1.const_mul _)).add (i0.const_mul _))
        intervalIntegrable_const fun z hz => ?_
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hV z hz).1)
        (sub_nonpos.2 (hV z hz).2)
      have := mul_nonpos_of_nonpos_of_nonneg this (Q0 z)
      linear_combination this
    rwa [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) (i0.const_mul _),
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_zero] at le
  have disc : c.re ^ 2 + c.im ^ 2 - (a + b) * c.re + a * b ≤ 0 := by
    refine nonpos_of_mul_nonpos_left ?_ I0pos
    rw [E1, E2] at neg
    linear_combination neg
  have ab : a ≤ b := by
    have := hV 0 (left_mem_Icc.2 hh.le)
    exact this.1.trans this.2
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [Complex.sq_norm, normSq_apply]
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  linear_combination disc

/-- **Howard's identity**: `F = φ/(V − c)` satisfies `∫ (V − c)² (|F'|² + k²|F|²) = 0`, and the
weight `|F'|² + k²|F|²` has a positive integral. -/
private theorem exists_howard_weight (H : IsRayleighSolution h k c V φ) (hc : c.im ≠ 0)
    (hφ : ∃ z ∈ Icc 0 h, φ z ≠ 0) :
    ∃ Q : ℝ → ℝ, Continuous Q ∧ (∀ z, 0 ≤ Q z) ∧ (0 < ∫ z in (0 : ℝ)..h, Q z)
      ∧ (∫ z in (0 : ℝ)..h, ((V z : ℂ) - c) ^ 2 * (Q z : ℂ)) = 0 := by
  obtain ⟨ne, dV, dφ, ddV, ddφ, cV, cφ⟩ := H.facts hc
  have hh := H.height_pos
  have cVc : Continuous fun z => (V z : ℂ) - c :=
    (continuous_ofReal.comp dV.continuous).sub continuous_const
  have dVc : ∀ z, HasDerivAt (fun z => (V z : ℂ) - c) ((deriv V z : ℝ) : ℂ) z := fun z =>
    (dV z).hasDerivAt.ofReal_comp.sub_const c
  set F : ℝ → ℂ := fun z => φ z / ((V z : ℂ) - c) with hF
  set F' : ℝ → ℂ := fun z => (deriv φ z * ((V z : ℂ) - c) - φ z * ((deriv V z : ℝ) : ℂ))
    / ((V z : ℂ) - c) ^ 2 with hF'
  have dF : ∀ z, HasDerivAt F (F' z) z := fun z => (dφ z).hasDerivAt.div (dVc z) (ne z)
  have cF : Continuous F := continuous_iff_continuousAt.2 fun z => (dF z).continuousAt
  have cF' : Continuous F' :=
    ((ddφ.continuous.mul cVc).sub (dφ.continuous.mul
      (continuous_ofReal.comp ddV.continuous))).div (cVc.pow 2) fun z => pow_ne_zero 2 (ne z)
  set P : ℝ → ℂ := fun z => ((V z : ℂ) - c) * deriv φ z - ((deriv V z : ℝ) : ℂ) * φ z with hP
  set P' : ℝ → ℂ := fun z => ((V z : ℂ) - c) * deriv (deriv φ) z
    - ((deriv (deriv V) z : ℝ) : ℂ) * φ z with hP'
  have dP : ∀ z, HasDerivAt P (P' z) z := fun z => by
    refine (((dVc z).mul (ddφ z).hasDerivAt).sub
      ((ddV z).hasDerivAt.ofReal_comp.mul (dφ z).hasDerivAt)).congr_deriv ?_
    rw [hP']
    ring
  have cP' : Continuous P' := (cVc.mul cφ).sub ((continuous_ofReal.comp cV).mul dφ.continuous)
  have ibp := integral_conj_mul_deriv (h := h) dF dP cF' cP'
    (by simp only [hF, H.lower, zero_div]) (by simp only [hF, H.upper, zero_div])
  set Q : ℝ → ℝ := fun z => normSq (F' z) + k ^ 2 * normSq (F z) with hQ
  have cQ : Continuous Q := (continuous_normSq.comp cF').add
    (continuous_const.mul (continuous_normSq.comp cF))
  have Q0 : ∀ z, 0 ≤ Q z := fun z =>
    add_nonneg (normSq_nonneg _) (mul_nonneg (sq_nonneg _) (normSq_nonneg _))
  -- `∫(V − c)² Q = 0`
  have zero : (∫ z in (0 : ℝ)..h, ((V z : ℂ) - c) ^ 2 * (Q z : ℂ)) = 0 := by
    have i1 : IntervalIntegrable (fun z => conj (F z) * P' z) volume 0 h :=
      ((continuous_conj.comp cF).mul cP').intervalIntegrable _ _
    have cP : Continuous P := continuous_iff_continuousAt.2 fun z => (dP z).continuousAt
    have i2 : IntervalIntegrable (fun z => conj (F' z) * P z) volume 0 h :=
      ((continuous_conj.comp cF').mul cP).intervalIntegrable _ _
    have pt : ∀ z ∈ uIcc 0 h, ((V z : ℂ) - c) ^ 2 * (Q z : ℂ)
        = conj (F z) * P' z + conj (F' z) * P z := by
      intro z hz
      rw [uIcc_of_le hh.le] at hz
      have eP : P z = ((V z : ℂ) - c) ^ 2 * F' z := by
        simp only [hP, hF']
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 (ne z))]
        ring
      have eP' : P' z = ((V z : ℂ) - c) ^ 2 * ((k : ℂ) ^ 2 * F z) := by
        have e : (V z : ℂ) - c ≠ 0 := ne z
        have r := H.eq z hz
        simp only [hP', hF]
        field_simp
        linear_combination r
      have m : ∀ w : ℂ, (normSq w : ℂ) = conj w * w := fun w => by rw [mul_comm, mul_conj]
      rw [eP, eP']
      simp only [hQ]
      push_cast
      rw [m, m]
      ring
    rw [integral_congr pt, intervalIntegral.integral_add i1 i2, ibp, neg_add_cancel]
  refine ⟨Q, cQ, Q0, ?_, zero⟩
  refine lt_of_le_of_ne (integral_nonneg hh.le fun z _ => Q0 z) fun e => ?_
  have F0 : ∀ z ∈ Icc 0 h, F' z = 0 := by
    intro z hz
    have h0 := eq_zero_of_integral_eq_zero hh cQ (fun z _ => Q0 z) e.symm z hz
    have := (add_eq_zero_iff_of_nonneg (normSq_nonneg _)
      (mul_nonneg (sq_nonneg k) (normSq_nonneg _))).1 h0
    exact normSq_eq_zero.1 this.1
  have Fz := eq_zero_of_deriv_eq_zero dF (by simp only [hF, H.lower, zero_div]) F0
  obtain ⟨z, hz, hz0⟩ := hφ
  exact hz0 ((div_eq_zero_iff.1 (Fz z hz)).resolve_right (ne z))

/-- **Howard's semicircle theorem**: if a mode with `Im c ≠ 0` exists and `a ≤ V ≤ b` in the layer,
then `c` lies in the disc with the diameter `[a, b]`. -/
theorem howard (H : IsRayleighSolution h k c V φ) (hc : c.im ≠ 0) (hφ : ∃ z ∈ Icc 0 h, φ z ≠ 0)
    {a b : ℝ} (hV : ∀ z ∈ Icc 0 h, V z ∈ Icc a b) :
    ‖c - ((a + b) / 2 : ℝ)‖ ≤ (b - a) / 2 := by
  obtain ⟨Q, cQ, Q0, Qpos, zero⟩ := H.exists_howard_weight hc hφ
  exact norm_sub_le_of_integral_sq_sub_mul_eq_zero H.height_pos hc
    H.contDiff_profile.continuous cQ Q0 Qpos hV zero

/-- The growth rate `|k Im c|` of a mode is at most `|k| (b − a)/2` if `a ≤ V ≤ b`. -/
theorem growth_rate_le (H : IsRayleighSolution h k c V φ) (hc : c.im ≠ 0)
    (hφ : ∃ z ∈ Icc 0 h, φ z ≠ 0) {a b : ℝ} (hV : ∀ z ∈ Icc 0 h, V z ∈ Icc a b) :
    |k * c.im| ≤ |k| * ((b - a) / 2) := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (H.howard hc hφ hV)) (abs_nonneg k)
  have h := abs_im_le_norm (c - ((a + b) / 2 : ℝ))
  rwa [sub_im, ofReal_im, sub_zero] at h

end IsRayleighSolution

end PhysicsMath.FluidDynamics.ShearFlows
