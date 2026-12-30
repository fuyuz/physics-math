module

public import PhysicsMath.FluidDynamics.Rotating.RossbyWaves
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.RayleighIdentity

/-!
# The criterion of Rayleigh and Kuo

Small disturbances `ψ = φ(x₂) e^{ik(x₁ − ct)}` of a zonal current `U(x₂)` in the channel
`0 ≤ x₂ ≤ L` on the beta plane obey `(U − c)(φ'' − k²φ) + (β − U'') φ = 0`. If a mode with
`Im c ≠ 0` exists, then for every constant `K` there is a point with `(β − U'')(U − K) > 0`
(the analogue of Fjørtoft's criterion), and hence `β − U''` takes both signs (**Kuo**). So the
rotation of the planet stabilizes: a current with `U'' < β` everywhere has no such mode. With
`β = 0` this is Rayleigh's criterion (`ShearFlows/Rayleigh.lean`), where `U''` itself must change
its sign.

## Physical assumptions
The barotropic vorticity equation on the beta plane (`RossbyWaves.lean`), linearized about the
current `U` (`IsLinearBarotropic`), with `ψ = 0` at the walls; these are inputs.

## Main definitions
- `IsLinearBarotropic`, `barotropicMode`, `IsKuoSolution`

## Main results
- `isLinearBarotropic_barotropicMode_iff`: a mode solves the linearized equation iff Kuo's
  equation holds
- `IsKuoSolution.exists_mul_pos`, `exists_sign_change`, `eq_zero_of_deriv_deriv_lt`

## Not covered
Fjørtoft's second criterion, bounds on the growth rate and the existence of growing modes.

## References
- H.-L. Kuo, *Dynamic instability of two-dimensional nondivergent flow in a barotropic
  atmosphere*, J. Meteorol. **6**, 105 (1949)
-/

@[expose] public section

open MeasureTheory Set Complex intervalIntegral PhysicsMath.Mathematics
  PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Rotating

/-- A solution of Kuo's equation `(U − c)(φ'' − k²φ) + (β − U'') φ = 0` on `[0, L]` with `φ = 0`
at the walls. -/
structure IsKuoSolution (L k β : ℝ) (c : ℂ) (U : ℝ → ℝ) (φ : ℝ → ℂ) : Prop where
  width_pos : 0 < L
  contDiff_current : ContDiff ℝ 2 U
  contDiff_amplitude : ContDiff ℝ 2 φ
  /-- Kuo's equation. -/
  eq : ∀ z ∈ Icc 0 L, ((U z : ℂ) - c) * (deriv (deriv φ) z - k ^ 2 * φ z)
    + ((β - deriv (deriv U) z : ℝ) : ℂ) * φ z = 0
  lower : φ 0 = 0
  upper : φ L = 0

namespace IsKuoSolution

variable {L k β : ℝ} {c : ℂ} {U : ℝ → ℝ} {φ : ℝ → ℂ}

private theorem continuous_potential (H : IsKuoSolution L k β c U φ) :
    Continuous fun z => β - deriv (deriv U) z := by
  have V1 := (contDiff_succ_iff_deriv.1
    (show ContDiff ℝ (1 + 1) U from H.contDiff_current)).2.2
  exact continuous_const.sub V1.continuous_deriv_one

/-- **The analogue of Fjørtoft's criterion** on the beta plane: if a mode with `Im c ≠ 0` exists,
then for every constant `K` there is a point of the channel with `(β − U'')(U − K) > 0`. -/
theorem exists_mul_pos (H : IsKuoSolution L k β c U φ) (hc : c.im ≠ 0)
    (hφ : ∃ z ∈ Icc 0 L, φ z ≠ 0) (K : ℝ) :
    ∃ z ∈ Ioo 0 L, 0 < (β - deriv (deriv U) z) * (U z - K) := by
  have hL := H.width_pos
  have cU := H.contDiff_current.continuous
  have cq := H.continuous_potential
  set q : ℝ → ℝ := fun z => β - deriv (deriv U) z with hqdef
  have ne : ∀ z, (U z : ℂ) - c ≠ 0 := fun z e => hc (by
    have := congrArg Complex.im e
    simpa using this)
  have id := conj_mul_deriv_sub_eq (L := L) (μ := k) (c := c) (U := U) (q := q) (φ := φ)
    hL.le hc cU cq H.contDiff_amplitude fun z hz => by
      have e := H.eq z hz
      have h : deriv (deriv φ) z - k ^ 2 * φ z = -(((q z : ℝ) : ℂ) * φ z) / ((U z : ℂ) - c) := by
        rw [eq_div_iff (ne z)]
        linear_combination e
      linear_combination h
  rw [H.lower, H.upper, map_zero, zero_mul, zero_mul, sub_zero] at id
  have re := congrArg Complex.re id
  have im := congrArg Complex.im id
  simp only [zero_re, zero_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, add_zero, sub_self, zero_sub] at re im
  have h1 : ∫ z in (0 : ℝ)..L, q z * (normSq (φ z) / normSq ((U z : ℂ) - c)) = 0 := by
    have := neg_eq_zero.1 im.symm
    exact (mul_eq_zero.1 this).resolve_left hc
  by_contra hne
  push Not at hne
  have cQ : Continuous fun z => normSq (φ z) / normSq ((U z : ℂ) - c) :=
    (continuous_normSq.comp H.contDiff_amplitude.continuous).div
      (continuous_normSq.comp ((continuous_ofReal.comp cU).sub continuous_const))
      fun z => (normSq_pos.2 (ne z)).ne'
  have cG : Continuous fun z => q z * (U z - K) * (normSq (φ z) / normSq ((U z : ℂ) - c)) :=
    (cq.mul (cU.sub continuous_const)).mul cQ
  have G0 : ∀ z ∈ Icc 0 L, q z * (U z - K) * (normSq (φ z) / normSq ((U z : ℂ) - c)) ≤ 0 := by
    have cl : Icc 0 L ⊆ {z | q z * (U z - K) ≤ 0} := by
      rw [← closure_Ioo hL.ne]
      exact closure_minimal hne (isClosed_le (cq.mul (cU.sub continuous_const)) continuous_const)
    exact fun z hz => mul_nonpos_of_nonpos_of_nonneg (cl hz)
      (div_nonneg (normSq_nonneg _) (normSq_nonneg _))
  have eG : (∫ z in (0 : ℝ)..L, q z * (U z - K) * (normSq (φ z) / normSq ((U z : ℂ) - c)))
      = ∫ z in (0 : ℝ)..L, (normSq (deriv φ z) + k ^ 2 * normSq (φ z)) := by
    have i1 : IntervalIntegrable
        (fun z => q z * (U z - c.re) * (normSq (φ z) / normSq ((U z : ℂ) - c))) volume 0 L :=
      ((cq.mul (cU.sub continuous_const)).mul cQ).intervalIntegrable _ _
    have i2 : IntervalIntegrable
        (fun z => (c.re - K) * (q z * (normSq (φ z) / normSq ((U z : ℂ) - c)))) volume 0 L :=
      (continuous_const.mul (cq.mul cQ)).intervalIntegrable _ _
    have e : ∀ z, q z * (U z - K) * (normSq (φ z) / normSq ((U z : ℂ) - c))
        = q z * (U z - c.re) * (normSq (φ z) / normSq ((U z : ℂ) - c))
          + (c.re - K) * (q z * (normSq (φ z) / normSq ((U z : ℂ) - c))) := fun z => by ring
    simp only [e]
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, h1, mul_zero,
      add_zero]
    linarith [re]
  have iA : ∫ z in (0 : ℝ)..L, (normSq (deriv φ z) + k ^ 2 * normSq (φ z)) = 0 := by
    have a : 0 ≤ ∫ z in (0 : ℝ)..L, (normSq (deriv φ z) + k ^ 2 * normSq (φ z)) :=
      integral_nonneg hL.le fun z _ =>
        add_nonneg (normSq_nonneg _) (mul_nonneg (sq_nonneg _) (normSq_nonneg _))
    have b := integral_nonneg (μ := volume) hL.le
      (f := fun z => -(q z * (U z - K) * (normSq (φ z) / normSq ((U z : ℂ) - c))))
      fun z hz => neg_nonneg.2 (G0 z hz)
    rw [intervalIntegral.integral_neg] at b
    linarith
  obtain ⟨z, hz, hz0⟩ := hφ
  exact hz0 (eq_zero_of_integral_sq_eq_zero hL (H.contDiff_amplitude.of_le one_le_two) H.lower
    iA z hz)

/-- **The criterion of Rayleigh and Kuo**: if a mode with `Im c ≠ 0` exists, then `β − U''` takes
both signs inside the channel, and so vanishes there. -/
theorem exists_sign_change (H : IsKuoSolution L k β c U φ) (hc : c.im ≠ 0)
    (hφ : ∃ z ∈ Icc 0 L, φ z ≠ 0) :
    (∃ z ∈ Ioo 0 L, β - deriv (deriv U) z < 0) ∧ (∃ z ∈ Ioo 0 L, 0 < β - deriv (deriv U) z)
      ∧ ∃ z ∈ Ioo 0 L, deriv (deriv U) z = β := by
  have hL := H.width_pos
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    H.contDiff_current.continuous.continuousOn
  have range : ∀ z ∈ Ioo 0 L, -B ≤ U z ∧ U z ≤ B := fun z hz =>
    abs_le.1 (hB z (Ioo_subset_Icc_self hz))
  have pos : ∃ z ∈ Ioo 0 L, 0 < β - deriv (deriv U) z := by
    obtain ⟨z, hz, h⟩ := H.exists_mul_pos hc hφ (-B - 1)
    exact ⟨z, hz, pos_of_mul_pos_left h (by linarith [(range z hz).1])⟩
  have neg : ∃ z ∈ Ioo 0 L, β - deriv (deriv U) z < 0 := by
    obtain ⟨z, hz, h⟩ := H.exists_mul_pos hc hφ (B + 1)
    refine ⟨z, hz, neg_of_mul_pos_left h (by linarith [(range z hz).2])⟩
  refine ⟨neg, pos, ?_⟩
  obtain ⟨a, ha, ha'⟩ := neg
  obtain ⟨b, hb, hb'⟩ := pos
  obtain ⟨z, hz, h0⟩ := intermediate_value_uIcc (a := a) (b := b)
    H.continuous_potential.continuousOn
    (show (0 : ℝ) ∈ uIcc (β - deriv (deriv U) a) (β - deriv (deriv U) b) from
      mem_uIcc_of_le ha'.le hb'.le)
  exact ⟨z, ordConnected_Ioo.uIcc_subset ha hb hz, (sub_eq_zero.1 h0).symm⟩

/-- **The planet's rotation stabilizes**: a current with `U'' < β` everywhere has no mode with
`Im c ≠ 0`. -/
theorem eq_zero_of_deriv_deriv_lt (H : IsKuoSolution L k β c U φ) (hc : c.im ≠ 0)
    (h : ∀ z ∈ Ioo 0 L, deriv (deriv U) z < β) : ∀ z ∈ Icc 0 L, φ z = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨z, hz, h'⟩, -⟩ := H.exists_sign_change hc hne
  linarith [h z hz]

end IsKuoSolution

/-- The barotropic vorticity equation on the beta plane linearized about the current `U(x₂)`, in
the channel `0 ≤ x₂ ≤ L`:
`∂ₜζ + U ∂₁ζ + (β − U'') ∂₁ψ = 0` with `ζ = (∂₁² + ∂₂²) ψ`. -/
structure IsLinearBarotropic (β L : ℝ) (U : ℝ → ℝ) (ψ : Event → ℂ) : Prop where
  contDiff_stream : ContDiff ℝ 3 ψ
  eq : ∀ x : Event, x 2 ∈ Icc 0 L →
    let ζ := fun y => partialDeriv 1 (partialDeriv 1 ψ) y + partialDeriv 2 (partialDeriv 2 ψ) y
    partialDeriv 0 ζ x + U (x 2) * partialDeriv 1 ζ x
      + (β - deriv (deriv U) (x 2) : ℝ) * partialDeriv 1 ψ x = 0

/-- The mode `φ(x₂) e^{ik(x₁ − ct)}` with a complex speed `c`. -/
noncomputable def barotropicMode (k : ℝ) (c : ℂ) (φ : ℝ → ℂ) : Event → ℂ :=
  fun x => φ (x 2) * exp (I * k * ((x 1 : ℂ) - c * x 0))

private theorem partialDeriv_mode {k : ℝ} {c : ℂ} {g g' : ℝ → ℂ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (κ : Fin 4) (x : Event) :
    partialDeriv κ (barotropicMode k c g) x
      = barotropicMode k c g' x * (Pi.single κ 1 : Event) 2
        + barotropicMode k c g x
          * (I * k * (((Pi.single κ 1 : Event) 1 : ℂ) - c * (Pi.single κ 1 : Event) 0)) := by
  have p : ∀ i : Fin 4, HasFDerivAt (fun y : Event => ((y i : ℝ) : ℂ))
      (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)) x :=
    fun i => ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_apply i x)
  have h1 := (hg (x 2)).hasFDerivAt.comp x
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 2 x)
  have h2 := (((p 1).sub ((p 0).const_mul c)).const_mul (I * k)).cexp
  have h : HasFDerivAt (barotropicMode k c g) _ x := h1.mul h2
  rw [partialDeriv, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ofRealCLM_apply, smul_eq_mul, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,
    Pi.sub_apply, real_smul, barotropicMode]
  ring

/-- **A mode solves the linearized equation iff Kuo's equation holds**, for `k ≠ 0`. -/
theorem isLinearBarotropic_barotropicMode_iff {β L k : ℝ} (hk : k ≠ 0) {c : ℂ} {U : ℝ → ℝ}
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 3 φ) :
    IsLinearBarotropic β L U (barotropicMode k c φ) ↔
      ∀ z ∈ Icc 0 L, ((U z : ℂ) - c) * (deriv (deriv φ) z - k ^ 2 * φ z)
        + ((β - deriv (deriv U) z : ℝ) : ℂ) * φ z = 0 := by
  have φ2 := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (2 + 1) φ from hφ)).2.2
  have φ1 := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) (deriv φ) from φ2)).2.2
  have d0 : ∀ z, HasDerivAt φ (deriv φ z) z := fun z =>
    (hφ.differentiable (by norm_num) z).hasDerivAt
  have d1 : ∀ z, HasDerivAt (deriv φ) (deriv (deriv φ) z) z := fun z =>
    (φ2.differentiable two_ne_zero z).hasDerivAt
  have d2 : ∀ z, HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) z) z := fun z =>
    (φ1.differentiable one_ne_zero z).hasDerivAt
  set χ : ℝ → ℂ := fun z => deriv (deriv φ) z - k ^ 2 * φ z with hχ
  have dχ : ∀ z, HasDerivAt χ (deriv (deriv (deriv φ)) z - k ^ 2 * deriv φ z) z := fun z =>
    (d2 z).sub ((d0 z).const_mul _)
  have sm : ContDiff ℝ 3 (barotropicMode k c φ) := by
    have p : ∀ i : Fin 4, ContDiff ℝ 3 fun y : Event => ((y i : ℝ) : ℂ) := fun i =>
      ofRealCLM.contDiff.comp (contDiff_pi.1 contDiff_id i)
    exact (hφ.comp (contDiff_pi.1 contDiff_id 2)).mul
      ((contDiff_const.mul ((p 1).sub (contDiff_const.mul (p 0)))).cexp)
  have dx : ∀ {g g' : ℝ → ℂ}, (∀ z, HasDerivAt g (g' z) z) →
      partialDeriv 1 (barotropicMode k c g) = barotropicMode k c fun z => g z * (I * k) := by
    intro g g' hg
    funext x
    rw [partialDeriv_mode hg]
    simp [barotropicMode]
    ring
  have dy : ∀ {g g' : ℝ → ℂ}, (∀ z, HasDerivAt g (g' z) z) →
      partialDeriv 2 (barotropicMode k c g) = barotropicMode k c g' := by
    intro g g' hg
    funext x
    rw [partialDeriv_mode hg]
    simp [barotropicMode]
  have dt : ∀ {g g' : ℝ → ℂ}, (∀ z, HasDerivAt g (g' z) z) → ∀ x,
      partialDeriv 0 (barotropicMode k c g) x = barotropicMode k c g x * (I * k * -c) := by
    intro g g' hg x
    rw [partialDeriv_mode hg]
    simp
  have zeta : (fun y => partialDeriv 1 (partialDeriv 1 (barotropicMode k c φ)) y
      + partialDeriv 2 (partialDeriv 2 (barotropicMode k c φ)) y) = barotropicMode k c χ := by
    funext y
    rw [dx d0, dx fun z => (d0 z).mul_const _, dy d0, dy d1]
    simp only [barotropicMode, hχ]
    linear_combination ((k : ℂ) ^ 2 * φ (y 2) * exp (I * k * ((y 1 : ℂ) - c * y 0))) * I_sq
  have key : ∀ x : Event,
      partialDeriv 0 (barotropicMode k c χ) x
        + U (x 2) * partialDeriv 1 (barotropicMode k c χ) x
        + (β - deriv (deriv U) (x 2) : ℝ) * partialDeriv 1 (barotropicMode k c φ) x
      = I * k * exp (I * k * ((x 1 : ℂ) - c * x 0))
        * (((U (x 2) : ℂ) - c) * χ (x 2) + ((β - deriv (deriv U) (x 2) : ℝ) : ℂ) * φ (x 2)) := by
    intro x
    rw [dt dχ, dx dχ, dx d0]
    simp only [barotropicMode]
    ring
  have ne : ∀ x : Event, I * k * exp (I * k * ((x 1 : ℂ) - c * x 0)) ≠ 0 := fun x =>
    mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hk)) (exp_ne_zero _)
  constructor
  · intro H z hz
    have h := H.eq ![0, 0, z, 0] (by simpa using hz)
    simp only [zeta, key] at h
    simpa only [Matrix.cons_val] using (mul_eq_zero.1 h).resolve_left (ne _)
  · intro H
    refine ⟨sm, fun x hx => ?_⟩
    simp only [zeta, key]
    exact mul_eq_zero_of_right _ (H _ hx)

end PhysicsMath.FluidDynamics.Rotating
