module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.CondensedMatter.Superconductivity.Basic
public import PhysicsMath.Mathematics.PhaseLift

/-!
# Quantization of the fluxoid and of the magnetic flux

Along a closed loop on which `ψ ≠ 0` the phase of `ψ` changes by a multiple of `2π`. With the
formula for the supercurrent this gives
`∮ (A + m j/(q²|ψ|²))·dl = 2πħ n/q`. Where the current vanishes on the loop, `∮ A·dl` is a
multiple of `h/|q|`, `h = 2πħ`.

## Physical assumptions
- None beyond the definitions of the order parameter and of the supercurrent: the field equations
  are not used. That `ψ` is a single-valued function is what makes `n` an integer.

The flux through a surface spanned by the loop is `∮ A·dl` by Stokes' theorem. That is proved here
only for a rectangle parallel to the coordinate axes (`flux_rectangle`,
`flux_quantization_rectangle`);
general surfaces are not covered. In a sample with a hole, `ψ ≠ 0` on the loop while `B` need not
have a potential in a region where `ψ` vanishes; here `A` is defined on all of space.

## Main definitions
- `circulation A γ a b`: `∫ A·dl`
- `fluxoid M ψ A γ`: `∮ (A + m j/(q²|ψ|²))·dl`
- `phaseDifference M ψ A γ a b`: the gauge invariant phase difference along a piece of the loop

## Main results
- `exists_int_fluxoid`, `exists_int_circulation`, `abs_circulation`
- `phaseDifference_add`: two junctions in a loop
- `flux_rectangle`, `flux_quantization_rectangle`
- `fluxoid_vortex`: a loop with `n = 1`

## References
- F. London, *Superfluids*, vol. 1 (1950), the fluxoid
- M. Tinkham, *Introduction to Superconductivity*, ch. 4
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate Real

namespace PhysicsMath.CondensedMatter.Superconductivity

variable {M : Material} {ψ : Space → ℂ} {A : Space → Space} {γ : ℝ → Space} {t a b : ℝ}

/-- The line integral `∫ A·dl` along the curve `γ` from the parameter `a` to `b`. -/
noncomputable def circulation (A : Space → Space) (γ : ℝ → Space) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ∑ i, A (γ t) i * deriv γ t i

/-- The **fluxoid** `∮ (A + m j/(q²|ψ|²))·dl` of the loop `γ`, parametrized by `[0, 1]`. -/
noncomputable def fluxoid (M : Material) (ψ : Space → ℂ) (A : Space → Space) (γ : ℝ → Space) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    ∑ i, (A (γ t) i + M.m / (M.q ^ 2 * ‖ψ (γ t)‖ ^ 2) * supercurrent M ψ A (γ t) i) * deriv γ t i

/-- The logarithmic derivative of `ψ` along `γ`, whose imaginary part is the rate of change of the
phase. -/
noncomputable def phaseRate (ψ : Space → ℂ) (γ : ℝ → Space) (t : ℝ) : ℝ :=
  (deriv (fun s => ψ (γ s)) t / ψ (γ t)).im

/-- The **gauge invariant phase difference** `∫ (∇θ - (q/ħ) A)·dl` along a piece of `γ`. -/
noncomputable def phaseDifference (M : Material) (ψ : Space → ℂ) (A : Space → Space)
    (γ : ℝ → Space) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (phaseRate ψ γ t - M.q / M.ħ * ∑ i, A (γ t) i * deriv γ t i)

theorem clm_apply_eq_sum (L : Space →L[ℝ] ℂ) (v : Space) :
    L v = ∑ i, (v i : ℂ) * L (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Complex.real_smul]

theorem hasDerivAt_order_comp (hψ : DifferentiableAt ℝ ψ (γ t)) (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s => ψ (γ s)) (∑ i, (deriv γ t i : ℂ) * partialDeriv i ψ (γ t)) t := by
  refine (hψ.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).congr_deriv ?_
  rw [clm_apply_eq_sum]
  simp only [partialDeriv]

theorem continuous_deriv_order_comp (hψ : ContDiff ℝ 1 ψ) (hγ : ContDiff ℝ 1 γ) :
    Continuous (deriv fun s => ψ (γ s)) :=
  (hψ.comp hγ).continuous_deriv le_rfl

/-- `(A + m j/(q²|ψ|²))·γ' = (ħ/q) dθ/dt`. -/
theorem fluxoid_integrand (hψ : DifferentiableAt ℝ ψ (γ t)) (hγ : DifferentiableAt ℝ γ t)
    (h0 : ψ (γ t) ≠ 0) :
    ∑ i, (A (γ t) i + M.m / (M.q ^ 2 * ‖ψ (γ t)‖ ^ 2) * supercurrent M ψ A (γ t) i) * deriv γ t i
      = M.ħ / M.q * phaseRate ψ γ t := by
  have hn : ‖ψ (γ t)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  have hm := M.m_pos.ne'
  have hq := M.q_ne_zero
  have h : ∀ i, A (γ t) i + M.m / (M.q ^ 2 * ‖ψ (γ t)‖ ^ 2) * supercurrent M ψ A (γ t) i
      = M.ħ / M.q * (partialDeriv i ψ (γ t) / ψ (γ t)).im := by
    intro i
    have h1 : (conj (ψ (γ t)) * kineticMomentum M A ψ i (γ t)).re
        = M.ħ * (conj (ψ (γ t)) * partialDeriv i ψ (γ t)).im
          - M.q * A (γ t) i * ‖ψ (γ t)‖ ^ 2 := by
      simp only [kineticMomentum, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im]
      ring
    have h2 : (partialDeriv i ψ (γ t) / ψ (γ t)).im
        = (conj (ψ (γ t)) * partialDeriv i ψ (γ t)).im / ‖ψ (γ t)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.div_im]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [supercurrent, h1, h2]
    field_simp
    ring
  have hr : phaseRate ψ γ t = ∑ i, deriv γ t i * (partialDeriv i ψ (γ t) / ψ (γ t)).im := by
    rw [phaseRate, (hasDerivAt_order_comp hψ hγ).deriv, Finset.sum_div, Complex.im_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_div_assoc, Complex.im_ofReal_mul]
  rw [hr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h]; ring

/-- The total change of the phase around a loop is `2πn`. -/
theorem exists_int_integral_phaseRate (hψ : ContDiff ℝ 1 ψ) (hγ : ContDiff ℝ 1 γ)
    (hloop : γ 0 = γ 1) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ t) ≠ 0) :
    ∃ n : ℤ, ∫ t in (0 : ℝ)..1, phaseRate ψ γ t = 2 * π * n := by
  have hd : ∀ t, HasDerivAt (fun s => ψ (γ s)) (deriv (fun s => ψ (γ s)) t) t := fun t =>
    ((hψ.comp hγ).differentiable one_ne_zero t).hasDerivAt
  have hc := continuous_deriv_order_comp hψ hγ
  obtain ⟨n, hn⟩ := exists_int_integral_logDeriv zero_le_one (fun t _ => hd t) hc.continuousOn h0
    (by rw [hloop])
  refine ⟨n, ?_⟩
  have hi : IntervalIntegrable (fun t => deriv (fun s => ψ (γ s)) t / ψ (γ t)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hc.continuousOn.div (hψ.comp hγ).continuous.continuousOn h0
  have h := Complex.imCLM.intervalIntegral_comp_comm (μ := volume) hi
  simp only [Complex.imCLM_apply] at h
  simp only [phaseRate]
  rw [h, hn]
  simp [Complex.mul_im, mul_comm]

/-- **Quantization of the fluxoid**: for a closed `C¹` loop on which `ψ ≠ 0`,
`∮ (A + m j/(q²|ψ|²))·dl = 2πħ n/q` with an integer `n`. -/
theorem exists_int_fluxoid (hψ : ContDiff ℝ 1 ψ) (hγ : ContDiff ℝ 1 γ) (hloop : γ 0 = γ 1)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ t) ≠ 0) :
    ∃ n : ℤ, fluxoid M ψ A γ = 2 * π * M.ħ * n / M.q := by
  obtain ⟨n, hn⟩ := exists_int_integral_phaseRate hψ hγ hloop h0
  refine ⟨n, ?_⟩
  have h : fluxoid M ψ A γ = ∫ t in (0 : ℝ)..1, M.ħ / M.q * phaseRate ψ γ t :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      exact fluxoid_integrand (hψ.differentiable one_ne_zero _) (hγ.differentiable one_ne_zero t)
        (h0 t ht)
  rw [h, intervalIntegral.integral_const_mul, hn]
  ring

/-- **Flux quantization**: if the supercurrent vanishes on the loop, `∮ A·dl = 2πħ n/q`. -/
theorem exists_int_circulation (hψ : ContDiff ℝ 1 ψ) (hγ : ContDiff ℝ 1 γ) (hloop : γ 0 = γ 1)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ t) ≠ 0)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, supercurrent M ψ A (γ t) = 0) :
    ∃ n : ℤ, circulation A γ 0 1 = 2 * π * M.ħ * n / M.q := by
  obtain ⟨n, hn⟩ := exists_int_fluxoid (M := M) (A := A) hψ hγ hloop h0
  refine ⟨n, ?_⟩
  rw [← hn]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp [hj t ht]

/-- The flux through such a loop is a multiple of the flux quantum `h/|q| = 2πħ/|q|`. -/
theorem abs_circulation (hψ : ContDiff ℝ 1 ψ) (hγ : ContDiff ℝ 1 γ) (hloop : γ 0 = γ 1)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ t) ≠ 0)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, supercurrent M ψ A (γ t) = 0) :
    ∃ n : ℕ, |circulation A γ 0 1| = n * (2 * π * M.ħ / |M.q|) := by
  obtain ⟨n, hn⟩ := exists_int_circulation hψ hγ hloop h0 hj
  refine ⟨n.natAbs, ?_⟩
  have h2 : |2 * π * M.ħ| = 2 * π * M.ħ :=
    abs_of_pos (mul_pos Real.two_pi_pos M.ħ_pos)
  rw [hn, abs_div, abs_mul, h2, Nat.cast_natAbs, Int.cast_abs]
  ring

/-- **Two junctions in a loop.** If the supercurrent vanishes on the loop outside the two pieces
`[a, b]` and `[c, d]` (the junctions), the gauge invariant phase differences across them add up to
`2πn - (q/ħ) Φ`, where `Φ = ∮ A·dl`. -/
theorem phaseDifference_add {c d : ℝ} (hψ : ContDiff ℝ 1 ψ) (hA : Continuous A)
    (hγ : ContDiff ℝ 1 γ) (hloop : γ 0 = γ 1) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ t) ≠ 0)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1)
    (hj : ∀ t ∈ Icc 0 a ∪ Icc b c ∪ Icc d 1, supercurrent M ψ A (γ t) = 0) :
    ∃ n : ℤ, phaseDifference M ψ A γ a b + phaseDifference M ψ A γ c d
      = 2 * π * n - M.q / M.ħ * circulation A γ 0 1 := by
  obtain ⟨n, hn⟩ := exists_int_integral_phaseRate hψ hγ hloop h0
  refine ⟨n, ?_⟩
  set f : ℝ → ℝ := fun t => phaseRate ψ γ t - M.q / M.ħ * ∑ i, A (γ t) i * deriv γ t i with hf
  have hAc : Continuous fun t => ∑ i, A (γ t) i * deriv γ t i :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (hA.comp hγ.continuous)).mul
      ((continuous_apply i).comp (hγ.continuous_deriv le_rfl))
  have hrc : ContinuousOn (phaseRate ψ γ) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn
      ((continuous_deriv_order_comp hψ hγ).continuousOn.div
        (hψ.comp hγ).continuous.continuousOn h0)
  have hfc : ContinuousOn f (Icc 0 1) := hrc.sub (continuousOn_const.mul hAc.continuousOn)
  have hi : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → IntervalIntegrable f volume x y := by
    intro x y hx hxy hy
    refine ContinuousOn.intervalIntegrable (hfc.mono ?_)
    rw [uIcc_of_le hxy]
    exact Icc_subset_Icc hx hy
  have hzero : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → Icc x y ⊆ Icc 0 a ∪ Icc b c ∪ Icc d 1 →
      ∫ t in x..y, f t = 0 := by
    intro x y hx hxy hy hsub
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hxy] at ht
    have ht1 : t ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc hx hy ht
    have h := fluxoid_integrand (M := M) (A := A) (hψ.differentiable one_ne_zero _)
      (hγ.differentiable one_ne_zero t) (h0 t ht1)
    simp only [hj t (hsub ht), Pi.zero_apply, mul_zero, add_zero] at h
    have hq := M.q_ne_zero
    have hħ := M.ħ_pos.ne'
    simp only [hf, h]
    field_simp
    ring
  have hb1 : b ≤ 1 := hbc.trans (hcd.trans hd)
  have hc1 : c ≤ 1 := hcd.trans hd
  have ha1 : a ≤ 1 := hab.trans hb1
  have hb0 : 0 ≤ b := ha.trans hab
  have hc0 : 0 ≤ c := hb0.trans hbc
  have hd0 : 0 ≤ d := hc0.trans hcd
  have h1 := hzero 0 a le_rfl ha ha1 fun t ht => Or.inl (Or.inl ht)
  have h2 := hzero b c hb0 hbc hc1 fun t ht => Or.inl (Or.inr ht)
  have h3 := hzero d 1 hd0 hd le_rfl fun t ht => Or.inr ht
  have htot : ∫ t in (0 : ℝ)..1, f t
      = (∫ t in a..b, f t) + ∫ t in c..d, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a le_rfl ha ha1)
        (hi a 1 ha ha1 le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (hi a b ha hab hb1)
        (hi b 1 hb0 hb1 le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (hi b c hb0 hbc hc1)
        (hi c 1 hc0 hc1 le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (hi c d hc0 hcd hd)
        (hi d 1 hd0 hd le_rfl), h1, h2, h3]
    ring
  have hsplit : ∫ t in (0 : ℝ)..1, f t
      = 2 * π * n - M.q / M.ħ * circulation A γ 0 1 := by
    have hir : IntervalIntegrable (phaseRate ψ γ) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [uIcc_of_le zero_le_one]
    simp only [hf]
    rw [intervalIntegral.integral_sub hir ((hAc.intervalIntegrable 0 1).const_mul _),
      intervalIntegral.integral_const_mul, hn, circulation]
  have h : phaseDifference M ψ A γ a b + phaseDifference M ψ A γ c d
      = (∫ t in a..b, f t) + ∫ t in c..d, f t := by
    simp only [phaseDifference, hf]
  rw [h, ← htot, hsplit]

/-! ### Stokes' theorem and quantization on a rectangle -/

section Rectangle

variable (z x₀ x₁ y₀ y₁ : ℝ)

/-- The line integral of `A` around the rectangle `[x₀, x₁] × [y₀, y₁]` at height `z`,
counterclockwise. -/
noncomputable def rectangleCirculation (A : Space → Space) : ℝ :=
  (∫ x in x₀..x₁, A ![x, y₀, z] 0) + (∫ y in y₀..y₁, A ![x₁, y, z] 1)
    - (∫ x in x₀..x₁, A ![x, y₁, z] 0) - ∫ y in y₀..y₁, A ![x₀, y, z] 1

theorem hasDerivAt_along_first (y x : ℝ) : HasDerivAt (fun s : ℝ => (![s, y, z] : Space))
    (Pi.single 0 1) x := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa using hasDerivAt_id' x
  · simpa using hasDerivAt_const x y
  · simpa using hasDerivAt_const x z

theorem hasDerivAt_along_second (x y : ℝ) : HasDerivAt (fun s : ℝ => (![x, s, z] : Space))
    (Pi.single 1 1) y := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa using hasDerivAt_const y x
  · simpa using hasDerivAt_id' y
  · simpa using hasDerivAt_const y z

/-- **Stokes' theorem on a rectangle**: the flux of `∇×A` through it is the line integral of `A`
around it. -/
theorem flux_rectangle (hA : ContDiff ℝ 1 A) :
    ∫ y in y₀..y₁, ∫ x in x₀..x₁, curl A ![x, y, z] 2
      = rectangleCirculation z x₀ x₁ y₀ y₁ A := by
  have hAk : ∀ k, ContDiff ℝ 1 fun p => A p k := contDiff_pi.1 hA
  have hcont : ∀ i k : Fin 3, Continuous fun p : ℝ × ℝ =>
      partialDeriv i (fun q => A q k) ![p.1, p.2, z] := by
    intro i k
    refine (continuous_partialDeriv (hAk k)).comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hx : ∀ y, ∫ x in x₀..x₁, partialDeriv 0 (fun q => A q 1) ![x, y, z]
      = A ![x₁, y, z] 1 - A ![x₀, y, z] 1 := by
    intro y
    have hc : Continuous fun x => partialDeriv 0 (fun q => A q 1) ![x, y, z] :=
      (hcont 0 1).comp (continuous_id.prodMk continuous_const)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => A ![x, y, z] 1)
      (fun x _ => ?_) (hc.intervalIntegrable _ _)
    exact ((hAk 1).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_along_first z y x)
  have hy : ∀ x, ∫ y in y₀..y₁, partialDeriv 1 (fun q => A q 0) ![x, y, z]
      = A ![x, y₁, z] 0 - A ![x, y₀, z] 0 := by
    intro x
    have hc : Continuous fun y => partialDeriv 1 (fun q => A q 0) ![x, y, z] :=
      (hcont 1 0).comp (continuous_const.prodMk continuous_id)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => A ![x, y, z] 0)
      (fun y _ => ?_) (hc.intervalIntegrable _ _)
    exact ((hAk 0).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_along_second z x y)
  have hAx : ∀ y, Continuous fun x => A ![x, y, z] 0 := fun y =>
    (hAk 0).continuous.comp (continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_along_first z y x).continuousAt)
  have hAy : ∀ x, Continuous fun y => A ![x, y, z] 1 := fun x =>
    (hAk 1).continuous.comp (continuous_iff_continuousAt.2 fun y =>
      (hasDerivAt_along_second z x y).continuousAt)
  have hI : ∀ i k : Fin 3, Continuous fun y =>
      ∫ x in x₀..x₁, partialDeriv i (fun q => A q k) ![x, y, z] := fun i k =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => partialDeriv i (fun q => A q k) ![x, y, z])
      ((hcont i k).comp continuous_swap) x₀ x₁
  have hsplit : ∀ y, ∫ x in x₀..x₁, curl A ![x, y, z] 2
      = (∫ x in x₀..x₁, partialDeriv 0 (fun q => A q 1) ![x, y, z])
        - ∫ x in x₀..x₁, partialDeriv 1 (fun q => A q 0) ![x, y, z] := by
    intro y
    rw [← intervalIntegral.integral_sub]
    · simp only [curl, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · exact ((hcont 0 1).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    · exact ((hcont 1 0).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hswap : ∫ y in y₀..y₁, ∫ x in x₀..x₁, partialDeriv 1 (fun q => A q 0) ![x, y, z]
      = ∫ x in x₀..x₁, ∫ y in y₀..y₁, partialDeriv 1 (fun q => A q 0) ![x, y, z] := by
    refine intervalIntegral_intervalIntegral_swap ?_
    have h : Continuous (Function.uncurry fun y x : ℝ =>
        partialDeriv 1 (fun q => A q 0) ![x, y, z]) := (hcont 1 0).comp continuous_swap
    exact (h.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc
        uIoc_subset_uIcc)
  simp only [hsplit]
  rw [intervalIntegral.integral_sub ((hI 0 1).intervalIntegrable _ _)
    ((hI 1 0).intervalIntegrable _ _), hswap]
  simp only [hx, hy]
  rw [intervalIntegral.integral_sub ((hAy x₁).intervalIntegrable _ _)
      ((hAy x₀).intervalIntegrable _ _),
    intervalIntegral.integral_sub ((hAx y₁).intervalIntegrable _ _)
      ((hAx y₀).intervalIntegrable _ _), rectangleCirculation]
  ring

/-- The case `a ≤ b`. -/
private theorem order_eq_mul_exp_of_le {c : ℝ → Space} {i : Fin 3} {a b : ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hA : Continuous A) (hc : ∀ s, HasDerivAt c (Pi.single i 1) s)
    (hab : a ≤ b) (h0 : ∀ s ∈ Icc a b, ψ (c s) ≠ 0)
    (hj : ∀ s ∈ Icc a b, supercurrent M ψ A (c s) i = 0) :
    ψ (c b) = ψ (c a)
      * Complex.exp ((M.q / M.ħ * ∫ s in a..b, A (c s) i : ℝ) * Complex.I
        + (∫ s in a..b, (partialDeriv i ψ (c s) / ψ (c s)).re : ℝ)) := by
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun s => (hc s).continuousAt
  have hd : ∀ s, HasDerivAt (fun s => ψ (c s)) (partialDeriv i ψ (c s)) s := fun s =>
    (hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (hc s)
  have hdc : Continuous fun s => partialDeriv i ψ (c s) := (continuous_partialDeriv hψ).comp hcc
  have h := eq_mul_exp_integral_logDeriv hab (fun s _ => hd s) hdc.continuousOn h0
  have hq : ContinuousOn (fun s => partialDeriv i ψ (c s) / ψ (c s)) (Icc a b) :=
    hdc.continuousOn.div (hψ.continuous.comp hcc).continuousOn h0
  have hre : IntervalIntegrable (fun s => (partialDeriv i ψ (c s) / ψ (c s)).re) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact Complex.continuous_re.comp_continuousOn hq
  have hAi : Continuous fun s => A (c s) i := (continuous_apply i).comp (hA.comp hcc)
  have hint : ∫ s in a..b, partialDeriv i ψ (c s) / ψ (c s)
      = (M.q / M.ħ * ∫ s in a..b, A (c s) i : ℝ) * Complex.I
        + (∫ s in a..b, (partialDeriv i ψ (c s) / ψ (c s)).re : ℝ) := by
    have he : ∀ s ∈ uIcc a b, partialDeriv i ψ (c s) / ψ (c s)
        = ((M.q / M.ħ * A (c s) i : ℝ) : ℂ) * Complex.I
          + ((partialDeriv i ψ (c s) / ψ (c s)).re : ℂ) := by
      intro s hs
      rw [uIcc_of_le hab] at hs
      have hn : ‖ψ (c s)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 s hs))
      have h1 : (conj (ψ (c s)) * kineticMomentum M A ψ i (c s)).re
          = M.ħ * (conj (ψ (c s)) * partialDeriv i ψ (c s)).im
            - M.q * A (c s) i * ‖ψ (c s)‖ ^ 2 := by
        simp only [kineticMomentum, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
          Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im]
        ring
      have h2 : (partialDeriv i ψ (c s) / ψ (c s)).im
          = (conj (ψ (c s)) * partialDeriv i ψ (c s)).im / ‖ψ (c s)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.div_im]
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have h3 := hj s hs
      rw [supercurrent, h1, mul_eq_zero, or_iff_right
        (div_ne_zero M.q_ne_zero M.m_pos.ne'), sub_eq_zero] at h3
      have him : (partialDeriv i ψ (c s) / ψ (c s)).im = M.q / M.ħ * A (c s) i := by
        have hħ := M.ħ_pos.ne'
        rw [h2, div_eq_iff hn, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hħ]
        linear_combination h3
      rw [← him, add_comm, Complex.re_add_im]
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_add,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    · exact ((Complex.continuous_ofReal.comp (continuous_const.mul hAi)).mul
        continuous_const).intervalIntegrable _ _
    · exact ⟨hre.1.ofReal, hre.2.ofReal⟩
  rwa [hint] at h


/-- Along a side of the rectangle without supercurrent the phase follows the potential: from one
end to the other the phase of `ψ` changes by `(q/ħ) ∫ A_i`; the second term of the exponent is the
change of the modulus. -/
theorem order_eq_mul_exp_of_supercurrent_eq_zero {c : ℝ → Space} {i : Fin 3} {a b : ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hA : Continuous A) (hc : ∀ s, HasDerivAt c (Pi.single i 1) s)
    (h0 : ∀ s ∈ uIcc a b, ψ (c s) ≠ 0)
    (hj : ∀ s ∈ uIcc a b, supercurrent M ψ A (c s) i = 0) :
    ψ (c b) = ψ (c a)
      * Complex.exp ((M.q / M.ħ * ∫ s in a..b, A (c s) i : ℝ) * Complex.I
        + (∫ s in a..b, (partialDeriv i ψ (c s) / ψ (c s)).re : ℝ)) := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at h0 hj
    exact order_eq_mul_exp_of_le hψ hA hc hab h0 hj
  · rw [uIcc_of_ge hab] at h0 hj
    rw [order_eq_mul_exp_of_le hψ hA hc hab h0 hj, mul_assoc, ← Complex.exp_add,
      intervalIntegral.integral_symm b a,
      intervalIntegral.integral_symm (f := fun s => (partialDeriv i ψ (c s) / ψ (c s)).re) b a]
    push_cast
    ring_nf
    rw [Complex.exp_zero, mul_one]

/-- **Flux quantization through a rectangle**: if `ψ ≠ 0` and the supercurrent vanishes on its
boundary, the flux of `∇×A` through it is `2πħ n/q`. -/
theorem flux_quantization_rectangle (hψ : ContDiff ℝ 1 ψ) (hA : ContDiff ℝ 1 A)
    (h0x : ∀ x ∈ uIcc x₀ x₁, ψ ![x, y₀, z] ≠ 0 ∧ ψ ![x, y₁, z] ≠ 0)
    (h0y : ∀ y ∈ uIcc y₀ y₁, ψ ![x₀, y, z] ≠ 0 ∧ ψ ![x₁, y, z] ≠ 0)
    (hjx : ∀ x ∈ uIcc x₀ x₁, supercurrent M ψ A ![x, y₀, z] 0 = 0
      ∧ supercurrent M ψ A ![x, y₁, z] 0 = 0)
    (hjy : ∀ y ∈ uIcc y₀ y₁, supercurrent M ψ A ![x₀, y, z] 1 = 0
      ∧ supercurrent M ψ A ![x₁, y, z] 1 = 0) :
    ∃ n : ℤ, ∫ y in y₀..y₁, ∫ x in x₀..x₁, curl A ![x, y, z] 2 = 2 * π * M.ħ * n / M.q := by
  have hAc := hA.continuous
  have bottom := order_eq_mul_exp_of_supercurrent_eq_zero (M := M) hψ hAc
    (hasDerivAt_along_first z y₀) (fun x h => (h0x x h).1) fun x h => (hjx x h).1
  have right := order_eq_mul_exp_of_supercurrent_eq_zero (M := M) hψ hAc
    (hasDerivAt_along_second z x₁) (fun y h => (h0y y h).2) fun y h => (hjy y h).2
  have top := order_eq_mul_exp_of_supercurrent_eq_zero (M := M) hψ hAc
    (hasDerivAt_along_first z y₁) (fun x h => (h0x x h).2) fun x h => (hjx x h).2
  have left := order_eq_mul_exp_of_supercurrent_eq_zero (M := M) hψ hAc
    (hasDerivAt_along_second z x₀) (fun y h => (h0y y h).1) fun y h => (hjy y h).1
  have h00 : ψ ![x₀, y₀, z] ≠ 0 := (h0x x₀ (left_mem_uIcc)).1
  rw [flux_rectangle z x₀ x₁ y₀ y₁ hA]
  rw [right, bottom] at top
  rw [left] at top
  simp only [mul_assoc, ← Complex.exp_add] at top
  have h := mul_left_cancel₀ h00 top
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero, add_zero, zero_mul,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at him
  have hq := M.q_ne_zero
  have hħ := M.ħ_pos.ne'
  have key : M.q / M.ħ * rectangleCirculation z x₀ x₁ y₀ y₁ A = 2 * π * n := by
    rw [rectangleCirculation]
    linear_combination him
  field_simp at key ⊢
  linear_combination key

end Rectangle

/-! ### A loop with winding number one -/

/-- The order parameter `x₀ + i x₁`, which vanishes on the third axis and winds once around it. -/
def vortexOrder (x : Space) : ℂ :=
  x 0 + x 1 * Complex.I

/-- The unit circle around the third axis. -/
noncomputable def unitCircle (t : ℝ) : Space :=
  ![Real.cos (2 * π * t), Real.sin (2 * π * t), 0]

theorem contDiff_vortexOrder {n : ℕ∞ω} : ContDiff ℝ n vortexOrder := by
  have h : ∀ i : Fin 3, ContDiff ℝ n fun x : Space => (x i : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff
  exact (h 0).add ((h 1).mul contDiff_const)

theorem contDiff_unitCircle {n : ℕ∞ω} : ContDiff ℝ n unitCircle := by
  have h : ContDiff ℝ n fun t : ℝ => 2 * π * t := contDiff_const.mul contDiff_id
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact h.cos
  · exact h.sin
  · exact contDiff_const

/-- The vortex has the fluxoid `2πħ/q`, so `n = 1` occurs. It is not claimed to be stationary. -/
theorem fluxoid_vortex (M : Material) : fluxoid M vortexOrder 0 unitCircle = 2 * π * M.ħ / M.q := by
  have he : ∀ t, vortexOrder (unitCircle t) = Complex.exp ((2 * π * t : ℝ) * Complex.I) := by
    intro t
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [vortexOrder, unitCircle]
  have h0 : ∀ t, vortexOrder (unitCircle t) ≠ 0 := fun t => by
    rw [he]
    exact Complex.exp_ne_zero _
  have hr : ∀ t, phaseRate vortexOrder unitCircle t = 2 * π := by
    intro t
    have hd : HasDerivAt (fun s => vortexOrder (unitCircle s))
        (Complex.exp ((2 * π * t : ℝ) * Complex.I) * ((2 * π : ℝ) * Complex.I)) t := by
      have h := ((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
      rw [mul_one] at h
      have h' := h.cexp
      simp only [id_eq] at h'
      rwa [funext he]
    rw [phaseRate, hd.deriv, he, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
      Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have h : fluxoid M vortexOrder 0 unitCircle = ∫ _ in (0 : ℝ)..1, M.ħ / M.q * (2 * π) :=
    intervalIntegral.integral_congr fun t _ => by
      rw [← hr t]
      exact fluxoid_integrand (contDiff_vortexOrder.differentiable (n := 1) one_ne_zero _)
        (contDiff_unitCircle.differentiable (n := 1) one_ne_zero t) (h0 t)
  rw [h, intervalIntegral.integral_const, sub_zero, one_smul]
  ring

end PhysicsMath.CondensedMatter.Superconductivity
