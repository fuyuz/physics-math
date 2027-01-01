module

public import PhysicsMath.Mathematics.ChernGauge

/-!
# Chern integrals of families with a twisted translation symmetry

Let `P(x, y)` be a smooth family of projections of period `2π` in both variables, such that a
translation by `2π/q` in `y` is a conjugation by a unitary `U(x)`, and `U(x)^q = e^{imx}`. Then the
Chern integral of `P` is `-m` times the rank of `P`, modulo `q`.

The proof compares the curvature on the `q` strips of width `2π/q`. The first strip with its
twisted boundary condition becomes an ordinary torus after the twist is undone continuously inside
a space of twice the dimension.

## Main results
- `IsPeriodicIdempotent.exists_chernIntegral_eq_of_twisted`: `chernIntegral P ∈ qℤ - m · rank P`

## References
- I. Dana, J. E. Avron, J. Zak, *Quantised Hall conductance in a perfect crystal*, J. Phys. C
  **18**, L679 (1985)
-/

@[expose] public section

open Matrix MeasureTheory Set Filter Complex
open scoped Real Topology ContDiff

namespace PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Twist

variable {P : ℝ × ℝ → Matrix n n ℂ} {U : ℝ → Matrix n n ℂ} {T : ℝ}

/-- At the upper edge the connection of the homotopy is minus that of the twist at the lower
edge. -/
theorem IsTwisted.gaugeForm_isometry_top (h : IsTwisted P U T) (hT0 : 0 < T) (x : ℝ) :
    gaugeForm P (isometry U T) (fun k => (isometry U T k)ᴴ) (1, 0) (x, T) = -form P U (x, 0) := by
  have hUU := h.unitary
  have hshift := h.shift
  set V : ℝ × ℝ → Matrix n n ℂ := fun k => U k.1 with hV
  have hVs : ∀ k, SmoothMatrixAt 2 V k := smooth_fst h.smooth
  set g := isometry U T with hg
  have hgs : ∀ k, SmoothMatrixAt 2 g k := smooth_isometry h.smooth
  have hge : 2 * T / 3 ≤ T := by linarith
  have hgT : g (x, T) = fromRows (U x)ᴴ 0 := isometry_of_ge hT0 hge
  have hdg : matrixDeriv (1, 0) g (x, T)
      = fromRows (matrixDeriv (1, 0) (fun k => (V k)ᴴ) (x, T)) 0 := by
    have hline : ∀ (f : ℝ × ℝ → ℂ), DifferentiableAt ℝ f (x, T) →
        fderiv ℝ f (x, T) (1, 0) = deriv (fun t => f (t, T)) x := fun f hf =>
      ((hf.hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x T))).deriv).symm
    ext i i'
    have hgd := (hgs (x, T)).differentiableAt two_ne_zero i i'
    rcases i with i | i
    · rw [matrixDeriv_apply, fromRows_apply_inl, matrixDeriv_apply, hline _ hgd,
        hline _ (((hVs (x, T)).conjTranspose).differentiableAt two_ne_zero i i')]
      exact congrArg (deriv · x) (funext fun t =>
        congrFun (congrFun (isometry_of_ge (U := U) (k := (t, T)) hT0 hge) (Sum.inl i)) i')
    · rw [matrixDeriv_apply, fromRows_apply_inr, hline _ hgd]
      have : (fun t => g (t, T) (Sum.inr i) i') = fun _ => 0 := funext fun t =>
        congrFun (congrFun (isometry_of_ge (U := U) (k := (t, T)) hT0 hge) (Sum.inr i)) i'
      rw [this, deriv_const, Matrix.zero_apply]
  have hd0 : matrixDeriv (1, 0) (fun k => (V k)ᴴ) (x, T)
      = matrixDeriv (1, 0) (fun k => (V k)ᴴ) (x, 0) := by
    ext i i'
    have h := fderiv_comp_add_right ((0 : ℝ), T) (𝕜 := ℝ) (f := fun k => (V k)ᴴ i i')
      (x := (x, (0 : ℝ)))
    have e : (fun k : ℝ × ℝ => (V (k + (0, T)))ᴴ i i') = fun k => (V k)ᴴ i i' := by
      simp [hV]
    have e' : (x, (0 : ℝ)) + (0, T) = (x, T) := by simp
    rw [e, e'] at h
    rw [matrixDeriv_apply, matrixDeriv_apply, h]
  have hPT : P (x, T) = U x * P (x, 0) * (U x)ᴴ := by
    have := hshift x 0
    rwa [zero_add] at this
  -- `∂U† U = -U† ∂U`
  have hdUU : matrixDeriv (1, 0) (fun k => (V k)ᴴ) (x, 0) * U x
      = -((U x)ᴴ * matrixDeriv (1, 0) V (x, 0)) := by
    have hd := fun k => (hVs k).differentiableAt two_ne_zero
    have hd' := fun k => ((hVs k).conjTranspose).differentiableAt two_ne_zero
    refine eq_neg_of_add_eq_zero_left ?_
    change _ * V (x, 0) + (V (x, 0))ᴴ * _ = 0
    rw [← matrixDeriv_mul (hd' _) (hd _), show (fun k => (V k)ᴴ * V k) = fun _ => 1 from
      funext fun k => hUU k.1, matrixDeriv_const]
  rw [form, gaugeForm, gaugeForm, hdg, hgT,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_conjTranspose, Matrix.mul_zero, add_zero, hd0, hPT]
  change (U x * _ * (U x * P (x, 0) * (U x)ᴴ)).trace = -((U x)ᴴ * _ * P (x, 0)).trace
  rw [Matrix.mul_assoc (U x), Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc (U x * P (x, 0)), hUU, Matrix.mul_one, ← Matrix.mul_assoc, hdUU,
    Matrix.neg_mul, Matrix.trace_neg]

/-- The connection of the homotopy has period `2π` in the first variable. -/
theorem IsTwisted.gaugeForm_isometry_periodic (h : IsTwisted P U T) (y : ℝ) :
    gaugeForm P (isometry U T) (fun k => (isometry U T k)ᴴ) (0, 1) (2 * π, y)
      = gaugeForm P (isometry U T) (fun k => (isometry U T k)ᴴ) (0, 1) (0, y) := by
  have hP := h.idempotent
  have hper := h.periodic
  set g := isometry U T with hg
  have hga : ∀ k : ℝ × ℝ, g (k + (2 * π, 0)) = g k := fun k => by
    simp only [hg, isometry, Prod.fst_add, Prod.snd_add, add_zero, hper k.1]
  have hdg : matrixDeriv (0, 1) g (2 * π, y) = matrixDeriv (0, 1) g (0, y) := by
    ext i i'
    have h := fderiv_comp_add_right (2 * π, (0 : ℝ)) (𝕜 := ℝ) (f := fun x => g x i i')
      (x := ((0 : ℝ), y))
    simp only [hga] at h
    have e : ((0 : ℝ), y) + (2 * π, 0) = (2 * π, y) := by simp
    rw [e] at h
    rw [matrixDeriv_apply, matrixDeriv_apply, h]
  have e : ((0 : ℝ), y) + (2 * π, 0) = (2 * π, y) := by simp
  have h1 := hga (0, y)
  have h2 := hP.periodic_fst (0, y)
  rw [e] at h1 h2
  simp only [gaugeForm, hdg, h1, h2]

/-- The curvature of the first strip with the twist undone. -/
theorem IsTwisted.integral_curvature_strip (h : IsTwisted P U T) (hT0 : 0 < T) :
    (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..T, projectionCurvature (torus P U T) (x, y))
      = (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..T, projectionCurvature P (x, y))
        + ∫ x in (0 : ℝ)..2 * π, form P U (x, 0) := by
  have hP := h.idempotent
  have hUU := h.unitary
  have hper := h.periodic
  have hshift := h.shift
  obtain ⟨r, hframe⟩ := h.exists_frame
  set Φ := form P U with hΦ
  set g := isometry U T with hg
  have hgs : ∀ k, SmoothMatrixAt 2 g k := smooth_isometry h.smooth
  have hgg : ∀ k, (g k)ᴴ * g k = 1 := conjTranspose_isometry_mul h.unitary
  set Q := torus P U T with hQ
  set a := gaugeForm P g (fun k => (g k)ᴴ) with ha
  have has : ∀ e k, ContDiffAt ℝ 1 (a e) k := fun e k =>
    contDiffAt_gaugeForm (hP.smooth k) (hgs k) (hgs k).conjTranspose
  have hQcurv : ∀ k, projectionCurvature Q k = projectionCurvature P k
      + (fderiv ℝ (a (0, 1)) k (1, 0) - fderiv ℝ (a (1, 0)) k (0, 1)) := by
    intro k
    obtain ⟨S, hk, ⟨F⟩⟩ := hframe k
    exact F.curvature_gauge hgs (fun k => (hgs k).conjTranspose) hgg hP.smooth hk
  set A := ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..T, projectionCurvature P (x, y) with hA
  have h2 := continuous_fderiv_apply_of_contDiffAt (has (0, 1)) (1, 0)
  have h1 := continuous_fderiv_apply_of_contDiffAt (has (1, 0)) (0, 1)
  have hii := fun (f : ℝ × ℝ → ℂ) (hf : Continuous f) =>
    intervalIntegrable_of_continuous₂ hf 0 T
  have hPc : Continuous (projectionCurvature P) := hP.continuous_curvature
  have hx : (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..T, fderiv ℝ (a (0, 1)) (x, y) (1, 0))
      = 0 := by
    rw [intervalIntegral_intervalIntegral_swap]
    · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun y _ => ?_).trans
        intervalIntegral.integral_zero
      have hap : a (0, 1) (2 * π, y) = a (0, 1) (0, y) := h.gaugeForm_isometry_periodic y
      change (∫ x in (0 : ℝ)..2 * π, fderiv ℝ (a (0, 1)) (x, y) (1, 0)) = 0
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => a (0, 1) (x, y))
        (f' := fun x => fderiv ℝ (a (0, 1)) (x, y) (1, 0))
        (fun x _ => hasDerivAt_line_fst (has (0, 1)) x y)
        ((h2.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _), hap,
        sub_self]
    · exact (h2.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have ha0 : ∀ x, a (1, 0) (x, 0) = 0 := by
    intro x
    have hev : g =ᶠ[𝓝 (x, 0)] fun _ => fromRows 1 0 := by
      have : ∀ᶠ k : ℝ × ℝ in 𝓝 (x, 0), k.2 ∈ Iio (T / 3) :=
        continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by positivity))
      filter_upwards [this] with k hk using isometry_of_le hT0 (le_of_lt hk)
    rw [ha, gaugeForm, matrixDeriv_congr hev, matrixDeriv_const, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.trace_zero]
  have haT : ∀ x, a (1, 0) (x, T) = -Φ (x, 0) := h.gaugeForm_isometry_top hT0
  have hy : (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..T, fderiv ℝ (a (1, 0)) (x, y) (0, 1))
      = -∫ x in (0 : ℝ)..2 * π, Φ (x, 0) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    change _ = -Φ (x, 0)
    rw [integral_line_snd (has _), haT, ha0, sub_zero]
  have h21 := fun x => intervalIntegral.integral_sub ((hii _ h2).1 x) ((hii _ h1).1 x)
  have hsum : ∀ x, (∫ y in (0 : ℝ)..T, projectionCurvature Q (x, y))
      = (∫ y in (0 : ℝ)..T, projectionCurvature P (x, y))
        + ((∫ y in (0 : ℝ)..T, fderiv ℝ (a (0, 1)) (x, y) (1, 0))
          - ∫ y in (0 : ℝ)..T, fderiv ℝ (a (1, 0)) (x, y) (0, 1)) := by
    intro x
    simp only [hQcurv]
    rw [← h21, ← intervalIntegral.integral_add ((hii _ hPc).1 x)
      (((hii _ h2).1 x).sub ((hii _ h1).1 x))]
  have h22 := ((hii _ h2).2 0 (2 * π)).sub ((hii _ h1).2 0 (2 * π))
  rw [intervalIntegral.integral_congr fun x _ => hsum x,
    intervalIntegral.integral_add ((hii _ hPc).2 0 (2 * π)) h22,
    intervalIntegral.integral_sub ((hii _ h2).2 0 (2 * π)) ((hii _ h1).2 0 (2 * π)), hx, hy,
    zero_sub, neg_neg, hA]

/-- **The twists of the `q` strips add up to the winding of `U^q`.** -/
theorem IsTwisted.sum_form {q r : ℕ} {m : ℤ} (h : IsTwisted P U T)
    (hpow : ∀ x, U x ^ q = exp (I * m * x) • 1) (hr : (P 0).trace = r) (x : ℝ) :
    (∑ l ∈ Finset.range q, form P U (x, l * T)) = I * m * r := by
  have hP := h.idempotent
  have hUU := h.unitary
  have hshift := h.shift
  set V : ℝ × ℝ → Matrix n n ℂ := fun k => U k.1 with hV
  have hVs : ∀ k, SmoothMatrixAt 2 V k := smooth_fst h.smooth
  set Φ := form P U with hΦ
  have hd := fun (l : ℕ) (k : ℝ × ℝ) (i j : n) =>
    (show SmoothMatrixAt 2 (fun k => V k ^ l) k by
      induction l with
      | zero => simpa using smoothMatrixAt_const (1 : Matrix n n ℂ)
      | succ l ih => simpa only [pow_succ] using ih.mul (hVs k)).differentiableAt two_ne_zero i j
  set Ω : Matrix n n ℂ := (U x)ᴴ * matrixDeriv (1, 0) V (x, 0) with hΩ
  have hΩy : ∀ y, matrixDeriv (1, 0) V (x, y) = matrixDeriv (1, 0) V (x, 0) := by
    intro y
    ext i i'
    have h := fderiv_comp_add_right ((0 : ℝ), y) (𝕜 := ℝ) (f := fun k => V k i i')
      (x := (x, (0 : ℝ)))
    have e : (fun k : ℝ × ℝ => V (k + (0, y)) i i') = fun k => V k i i' := by simp [hV]
    have e' : (x, (0 : ℝ)) + (0, y) = (x, y) := by simp
    rw [e, e'] at h
    rw [matrixDeriv_apply, matrixDeriv_apply, h]
  have hΦeq : ∀ y, Φ (x, y) = (Ω * P (x, y)).trace := fun y => by
    rw [hΦ, form, gaugeForm, hΩy]
  have hpowU : ∀ l : ℕ, (U x ^ l)ᴴ * U x ^ l = 1 := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U x ^ l)ᴴ, ih,
        Matrix.one_mul, hUU]
  set S : ℕ → Matrix n n ℂ := fun l => (U x ^ l)ᴴ * matrixDeriv (1, 0) (fun k => V k ^ l) (x, 0)
    with hS
  have hSs : ∀ l, S (l + 1) = (U x)ᴴ * S l * U x + Ω := by
    intro l
    have h : matrixDeriv (1, 0) (fun k => V k ^ (l + 1)) (x, 0)
        = matrixDeriv (1, 0) (fun k => V k ^ l) (x, 0) * U x
          + U x ^ l * matrixDeriv (1, 0) V (x, 0) := by
      simp only [pow_succ]
      exact matrixDeriv_mul (hd l _) ((hVs _).differentiableAt two_ne_zero)
    have e : (U x ^ (l + 1))ᴴ = (U x)ᴴ * (U x ^ l)ᴴ := by rw [pow_succ, conjTranspose_mul]
    simp only [hS, h, e, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U x ^ l)ᴴ (U x ^ l), hpowU, Matrix.one_mul, hΩ]
  have htr : ∀ (l : ℕ) (y : ℝ),
      (S l * P (x, y)).trace = ∑ j ∈ Finset.range l, Φ (x, y + j * T) := by
    intro l
    induction l with
    | zero =>
      intro y
      have : S 0 = 0 := by
        simp only [hS, pow_zero, matrixDeriv_const, Matrix.mul_zero]
      simp [this]
    | succ l ih =>
      intro y
      rw [hSs, Matrix.add_mul, Matrix.trace_add, Finset.sum_range_succ', ← hΦeq]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      congr 1
      have h : ((U x)ᴴ * S l * U x * P (x, y)).trace = (S l * P (x, y + T)).trace := by
        rw [hshift, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [h, ih]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      push_cast
      ring
  have hSq : S q = (I * m) • 1 := by
    have e : (fun k => V k ^ q) = fun k => exp (I * m * k.1) • (1 : Matrix n n ℂ) :=
      funext fun k => hpow k.1
    have hD : matrixDeriv (1, 0) (fun k => V k ^ q) (x, 0)
        = (I * m * exp (I * m * x)) • (1 : Matrix n n ℂ) := by
      ext i i'
      rw [e, matrixDeriv_apply]
      have h1 : HasFDerivAt (fun k : ℝ × ℝ => (k.1 : ℂ))
          (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (x, 0) :=
        (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
      have h := ((h1.const_mul (I * m)).cexp).mul_const ((1 : Matrix n n ℂ) i i')
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [h.fderiv]
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ofRealCLM_apply, ofReal_one, smul_eq_mul, mul_one]
      ring
    have hUq : U x ^ q = exp (I * m * x) • (1 : Matrix n n ℂ) := hpow x
    have hc : star (exp (I * m * x)) * exp (I * m * x) = 1 := by
      rw [star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp
    simp only [hS, hD, hUq, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    linear_combination (I * m) * hc
  have h := htr q 0
  simp only [zero_add] at h
  rw [← h, hSq, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hP.trace_eq (x, 0) 0, hr,
    smul_eq_mul]

end Twist

open Twist in
/-- **The Chern integral of a family with a twisted translation symmetry**: if a translation by
`2π/q` in the second variable is the conjugation by a unitary `U(x)` with `U(x)^q = e^{imx}`, then
the Chern integral is `-m` times the rank, modulo `q`. -/
theorem IsPeriodicIdempotent.exists_chernIntegral_eq_of_twisted
    {P : ℝ × ℝ → Matrix n n ℂ} (hP : IsPeriodicIdempotent P) {q : ℕ} (hq : 0 < q) {m : ℤ}
    {U : ℝ → Matrix n n ℂ} (hU : ∀ x, SmoothMatrixAt 2 U x) (hUU : ∀ x, (U x)ᴴ * U x = 1)
    (hper : Function.Periodic U (2 * π)) (hpow : ∀ x, U x ^ q = exp (I * m * x) • 1)
    (hshift : ∀ x y, P (x, y + 2 * π / q) = U x * P (x, y) * (U x)ᴴ) {r : ℕ}
    (hr : (P 0).trace = r) : ∃ s : ℤ, chernIntegral P = q * s - m * r := by
  set T : ℝ := 2 * π / q with hT
  have h : IsTwisted P U T := ⟨hP, hU, hUU, hper, hshift⟩
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hT0 : 0 < T := div_pos Real.two_pi_pos (by positivity)
  have hqT : (q : ℝ) * T = 2 * π := by rw [hT]; field_simp
  set Φ := form P U with hΦ
  have hΦs : ∀ k, ContDiffAt ℝ 1 Φ k := h.contDiffAt_form
  have hii := fun (f : ℝ × ℝ → ℂ) (hf : Continuous f) =>
    intervalIntegrable_of_continuous₂ hf 0 T
  have hPc : Continuous (projectionCurvature P) := hP.continuous_curvature
  have hΦc : Continuous Φ := (contDiff_iff_contDiffAt.2 hΦs).continuous
  set A := ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..T, projectionCurvature P (x, y) with hA
  have hΦi : ∀ y, IntervalIntegrable (fun x => Φ (x, y)) volume 0 (2 * π) := fun y =>
    (hΦc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hstrip : ∀ l : ℕ, (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..T,
        projectionCurvature P (x, y + l * T))
      = A - ∫ x in (0 : ℝ)..2 * π, (Φ (x, l * T) - Φ (x, 0)) := by
    intro l
    induction l with
    | zero => simp [hA]
    | succ l ih =>
      have h : ∀ x : ℝ, (∫ y in (0 : ℝ)..T, projectionCurvature P (x, y + (l + 1 : ℕ) * T))
          = (∫ y in (0 : ℝ)..T, projectionCurvature P (x, y + l * T))
            - (Φ (x, (l + 1 : ℕ) * T) - Φ (x, l * T)) := by
        intro x
        have e : ∀ y : ℝ, projectionCurvature P (x, y + (l + 1 : ℕ) * T)
            = projectionCurvature P (x, y + l * T) - fderiv ℝ Φ (x, y + l * T) (0, 1) := by
          intro y
          have : (x, y + (l + 1 : ℕ) * T) = (x, y + l * T) + (0, T) :=
            Prod.ext (by simp) (by simp; ring)
          rw [this, h.curvature_add]
        have hc1 : Continuous fun y : ℝ => projectionCurvature P (x, y + l * T) :=
          hPc.comp (by fun_prop)
        have hc2 : Continuous fun y : ℝ => fderiv ℝ Φ (x, y + l * T) (0, 1) :=
          (continuous_fderiv_apply_of_contDiffAt hΦs _).comp (by fun_prop)
        rw [intervalIntegral.integral_congr fun y _ => e y,
          intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
          intervalIntegral.integral_comp_add_right (fun y => fderiv ℝ Φ (x, y) (0, 1)),
          integral_line_snd hΦs, zero_add]
        congr 3
        push_cast
        ring_nf
      have hi1 : IntervalIntegrable
          (fun x => ∫ y in (0 : ℝ)..T, projectionCurvature P (x, y + l * T)) volume 0 (2 * π) :=
        (hii (fun k => projectionCurvature P (k.1, k.2 + l * T)) (hPc.comp (by fun_prop))).2 _ _
      rw [intervalIntegral.integral_congr fun x _ => h x,
        intervalIntegral.integral_sub hi1 ((hΦi _).sub (hΦi _)), ih,
        intervalIntegral.integral_sub (hΦi _) (hΦi _), intervalIntegral.integral_sub (hΦi _)
        (hΦi _), intervalIntegral.integral_sub (hΦi _) (hΦi _)]
      ring
  have htot : (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, projectionCurvature P (x, y))
      = q * (A + ∫ x in (0 : ℝ)..2 * π, Φ (x, 0)) - 2 * π * I * (m * r) := by
    have hsplit : ∀ x : ℝ, (∫ y in (0 : ℝ)..2 * π, projectionCurvature P (x, y))
        = ∑ l ∈ Finset.range q, ∫ y in (0 : ℝ)..T, projectionCurvature P (x, y + l * T) := by
      intro x
      have hc : Continuous fun y : ℝ => projectionCurvature P (x, y) := hPc.comp (by fun_prop)
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun l : ℕ => (l : ℝ) * T) (n := q) (μ := volume)
        (f := fun y => projectionCurvature P (x, y)) fun _ _ => hc.intervalIntegrable _ _
      simp only [Nat.cast_zero, zero_mul, hqT] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [intervalIntegral.integral_comp_add_right (fun y => projectionCurvature P (x, y)),
        zero_add]
      congr 1
      push_cast
      ring
    have hi : ∀ l : ℕ, IntervalIntegrable
        (fun x => ∫ y in (0 : ℝ)..T, projectionCurvature P (x, y + l * T)) volume 0 (2 * π) :=
      fun l => (hii (fun k => projectionCurvature P (k.1, k.2 + l * T)) (hPc.comp (by fun_prop))).2
        _ _
    rw [intervalIntegral.integral_congr fun x _ => hsplit x,
      intervalIntegral.integral_finsetSum fun l _ => hi l]
    simp only [hstrip, intervalIntegral.integral_sub (hΦi _) (hΦi 0), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← intervalIntegral.integral_finsetSum fun l _ => hΦi _,
      intervalIntegral.integral_congr fun x _ => h.sum_form hpow hr x,
    intervalIntegral.integral_const,
      sub_zero, Complex.real_smul]
    push_cast
    ring
  -- quantization on the first strip
  obtain ⟨s, hs⟩ := Complex.exp_eq_one_iff.1
    (h.isPeriodicIdempotent_torus hq).exp_integral_curvature
  rw [h.integral_curvature_torus hq, h.integral_curvature_strip hT0] at hs
  refine ⟨s, ?_⟩
  rw [chernIntegral, htot, hs]
  have := Complex.two_pi_I_ne_zero
  field_simp

end PhysicsMath.Mathematics
