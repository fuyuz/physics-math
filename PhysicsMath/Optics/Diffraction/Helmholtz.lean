module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Electromagnetism.Maxwell.Wave
public import PhysicsMath.Mathematics.VectorLaplacian

/-!
# The Helmholtz equation of monochromatic light

In vacuum every component of the electromagnetic field satisfies the wave equation. For a
monochromatic component `Re (U(r) e^{-iωt})` this is `ΔU + k² U = 0` with `k = ω` (`c = 1`).
Plane waves and the outgoing spherical wave `e^{ikr}/r` are solutions; so is the derivative of
the latter along `z`, which is the kernel of diffraction by a plane screen.

## Physical assumptions
- The field equations `SolvesMaxwell` without sources, which follow from stationary action
  (`Electromagnetism/Maxwell/`).
- The light is monochromatic: a stationary component of frequency `ω ≠ 0`.

## Main results
- `helmholtz_of_solvesMaxwell`: **`ΔU + ω² U = 0`**
- `isHelmholtzOn_planeWaveZ`, `isHelmholtzOn_pointWave`, `isHelmholtzOn_diffractionKernel`
- `diffractionKernel_eq`: `-(1/2π) ∂_z (e^{ikr}/r) = (z/(2πr²)) (1/r - ik) e^{ikr}`

## References
- M. Born, E. Wolf, *Principles of Optics*
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell Filter
open scoped Topology Real

namespace PhysicsMath.Optics.Diffraction

/-- `U` is twice continuously differentiable and solves `ΔU + k² U = 0` at every point of `s`. -/
def IsHelmholtzOn (k : ℝ) (U : (Fin 3 → ℝ) → ℂ) (s : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ s, ContDiffAt ℝ 2 U x ∧ vecLaplacian U x + (k : ℂ) ^ 2 * U x = 0

theorem IsHelmholtzOn.mono {k : ℝ} {U : (Fin 3 → ℝ) → ℂ} {s t : Set (Fin 3 → ℝ)}
    (h : IsHelmholtzOn k U s) (hts : t ⊆ s) : IsHelmholtzOn k U t :=
  fun x hx => h x (hts hx)

theorem vecLaplacian_const_mul (c : ℂ) {f : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    vecLaplacian (fun y => c * f y) x = c * vecLaplacian f x :=
  vecLaplacian_clm_comp (ContinuousLinearMap.mul ℝ ℂ c) hf

theorem IsHelmholtzOn.const_mul {k : ℝ} {U : (Fin 3 → ℝ) → ℂ} {s : Set (Fin 3 → ℝ)}
    (h : IsHelmholtzOn k U s) (c : ℂ) : IsHelmholtzOn k (fun x => c * U x) s := by
  intro x hx
  refine ⟨contDiffAt_const.mul (h x hx).1, ?_⟩
  rw [vecLaplacian_const_mul c (h x hx).1]
  linear_combination c * (h x hx).2

theorem IsHelmholtzOn.sub {k : ℝ} {U V : (Fin 3 → ℝ) → ℂ} {s : Set (Fin 3 → ℝ)}
    (hU : IsHelmholtzOn k U s) (hV : IsHelmholtzOn k V s) :
    IsHelmholtzOn k (fun x => U x - V x) s := by
  intro x hx
  refine ⟨(hU x hx).1.sub (hV x hx).1, ?_⟩
  rw [vecLaplacian_sub (hU x hx).1 (hV x hx).1]
  linear_combination (hU x hx).2 - (hV x hx).2

/-- **Superposition** of finitely many solutions. -/
theorem IsHelmholtzOn.sum {ι : Type*} {k : ℝ} {U : ι → (Fin 3 → ℝ) → ℂ} {s : Set (Fin 3 → ℝ)}
    {t : Finset ι} (h : ∀ j ∈ t, IsHelmholtzOn k (U j) s) :
    IsHelmholtzOn k (fun x => ∑ j ∈ t, U j x) s := by
  intro x hx
  refine ⟨ContDiffAt.sum fun j hj => (h j hj x hx).1, ?_⟩
  rw [vecLaplacian_sum fun j hj => (h j hj x hx).1, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j hj => (h j hj x hx).2

/-- A translated solution solves the equation on the translated set. -/
theorem IsHelmholtzOn.comp_sub {k : ℝ} {U : (Fin 3 → ℝ) → ℂ} {s : Set (Fin 3 → ℝ)}
    (h : IsHelmholtzOn k U s) (a : Fin 3 → ℝ) :
    IsHelmholtzOn k (fun x => U (x - a)) {x | x - a ∈ s} := by
  intro x hx
  refine ⟨(h _ hx).1.comp x (contDiffAt_id.sub contDiffAt_const), ?_⟩
  rw [vecLaplacian_comp_sub]
  exact (h _ hx).2

/-! ### From Maxwell's equations -/

/-- The position part of an event, as a linear map. -/
private noncomputable def tailCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

private theorem tailCLM_single_zero : tailCLM (Pi.single 0 1) = 0 := by
  funext i
  simp [tailCLM, Fin.succ_ne_zero]

private theorem tailCLM_single_succ (j : Fin 3) :
    tailCLM (Pi.single j.succ 1) = Pi.single j 1 := by
  funext i
  simp [tailCLM, Pi.single_apply, Fin.succ_inj]

/-- The derivatives of `V(position) e(t)`. -/
private theorem partialDeriv_separated {V : (Fin 3 → ℝ) → ℂ} {e : ℝ → ℂ} {e' : ℂ}
    {x : Fin 4 → ℝ} (hV : DifferentiableAt ℝ V (tailCLM x)) (he : HasDerivAt e e' (x 0))
    (μ : Fin 4) :
    partialDeriv μ (fun y => V (tailCLM y) * e (y 0)) x
      = V (tailCLM x) * ((Pi.single μ 1 : Fin 4 → ℝ) 0 • e')
        + e (x 0) * fderiv ℝ V (tailCLM x) (tailCLM (Pi.single μ 1)) := by
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => V (tailCLM y))
      ((fderiv ℝ V (tailCLM x)).comp tailCLM) x := hV.hasFDerivAt.comp x tailCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin 4 → ℝ => e (y 0))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight e') x :=
    he.hasFDerivAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt |>.congr_fderiv
      (ContinuousLinearMap.ext fun y => by simp)
  have h3 : HasFDerivAt (fun y : Fin 4 → ℝ => V (tailCLM y) * e (y 0))
      (V (tailCLM x)
          • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight e'
        + e (x 0) • (fderiv ℝ V (tailCLM x)).comp tailCLM) x := h1.mul h2
  rw [partialDeriv, h3.fderiv]
  simp

/-- `Re (w e^{-iωt}) = 0` for all times only for `w = 0`, if `ω ≠ 0`. -/
private theorem eq_zero_of_forall_re_mul_exp {ω : ℝ} (hω : ω ≠ 0) {w : ℂ}
    (h : ∀ t : ℝ, (w * exp (-(I * ω * t))).re = 0) : w = 0 := by
  have h1 := h 0
  have h2 := h (π / (2 * ω))
  have e1 : exp (-(I * ω * ((π / (2 * ω) : ℝ) : ℂ))) = -I := by
    have : -(I * ω * ((π / (2 * ω) : ℝ) : ℂ)) = -(π / 2 : ℂ) * I := by
      have : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
      push_cast
      field_simp
    rw [this, neg_mul, ← neg_mul, exp_mul_I, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
    ring
  rw [ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one] at h1
  rw [e1] at h2
  simp only [mul_re, neg_re, I_re, mul_zero, I_im, mul_neg, mul_one,
    zero_sub, neg_neg] at h2
  exact Complex.ext h1 h2

/-- The d'Alembertian of a monochromatic field:
`□ Re (U e^{-iωt}) = -Re ((ΔU + ω² U) e^{-iωt})`. -/
private theorem dalembertian_re_mul_exp (ω : ℝ) {U : (Fin 3 → ℝ) → ℂ} (hU : ContDiff ℝ 2 U)
    (x : FourVector) :
    dalembertian (fun y => (U (tailCLM y) * exp (-(I * ω * y 0))).re) x
      = -((∑ j : Fin 3, partialDeriv j (partialDeriv j U) (tailCLM x)
          + (ω : ℂ) ^ 2 * U (tailCLM x)) * exp (-(I * ω * x 0))).re := by
  set e : ℝ → ℂ := fun t => exp (-(I * ω * t)) with he
  have hde : ∀ t, HasDerivAt e (-(I * ω) * e t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -(I * ω * t)) (-(I * ω)) t := by
      have := (hasDerivAt_id t).ofReal_comp.const_mul (-(I * ω))
      simpa only [neg_mul, id_eq, ofReal_one, mul_one] using this
    exact h1.cexp.congr_deriv (by rw [he, mul_comm])
  have hd : Differentiable ℝ U := hU.differentiable two_ne_zero
  have hd1 : ∀ i, Differentiable ℝ (partialDeriv i U) := fun i =>
    (contDiff_partialDeriv (n := 1) hU).differentiable one_ne_zero
  have hdiff : ∀ {V : (Fin 3 → ℝ) → ℂ}, Differentiable ℝ V → ∀ {c : ℝ → ℂ},
      Differentiable ℝ c → Differentiable ℝ fun y : Fin 4 → ℝ => V (tailCLM y) * c (y 0) := by
    intro V hV c hc
    exact (hV.comp tailCLM.differentiable).mul
      (hc.comp (differentiable_apply 0))
  have hed : Differentiable ℝ e := fun t => (hde t).differentiableAt
  -- the first derivatives
  have h0 : partialDeriv 0 (fun y => U (tailCLM y) * e (y 0))
      = fun y => U (tailCLM y) * (-(I * ω) * e (y 0)) := by
    funext y
    rw [partialDeriv_separated (hd _) (hde _), tailCLM_single_zero]
    simp
  have hs : ∀ (j : Fin 3) (V : (Fin 3 → ℝ) → ℂ), Differentiable ℝ V →
      partialDeriv j.succ (fun y => V (tailCLM y) * e (y 0))
        = fun y => partialDeriv j V (tailCLM y) * e (y 0) := by
    intro j V hV
    funext y
    rw [partialDeriv_separated (hV _) (hde _), tailCLM_single_succ,
      Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, zero_smul, mul_zero, zero_add, partialDeriv,
      mul_comm]
  have h00 : partialDeriv 0 (fun y => U (tailCLM y) * (-(I * ω) * e (y 0)))
      = fun y => U (tailCLM y) * (-(ω : ℂ) ^ 2 * e (y 0)) := by
    funext y
    rw [partialDeriv_separated (e := fun t => -(I * ω) * e t) (hd _)
      ((hde _).const_mul _), tailCLM_single_zero]
    simp only [Pi.single_eq_same, one_smul, map_zero, mul_zero, add_zero]
    linear_combination (U (tailCLM y) * (ω : ℂ) ^ 2 * e (y 0)) * I_sq
  have hre : ∀ (i : Fin 4) (V : (Fin 4 → ℝ) → ℂ), Differentiable ℝ V →
      partialDeriv i (fun y => reCLM (V y)) = fun y => reCLM (partialDeriv i V y) :=
    fun i V hV => funext fun y => partialDeriv_clm_comp reCLM (hV y) i
  have h2 : ∀ j : Fin 3, partialDeriv j.succ (partialDeriv j.succ
      (fun y => reCLM (U (tailCLM y) * e (y 0)))) x
      = (partialDeriv j (partialDeriv j U) (tailCLM x) * e (x 0)).re := by
    intro j
    rw [hre _ _ (hdiff hd hed), hs j U hd, hre _ _ (hdiff (hd1 j) hed), hs j _ (hd1 j)]
    simp only [reCLM_apply]
  have h3 : partialDeriv 0 (partialDeriv 0 (fun y => reCLM (U (tailCLM y) * e (y 0))))
      x = (U (tailCLM x) * (-(ω : ℂ) ^ 2 * e (x 0))).re := by
    rw [hre _ _ (hdiff hd hed), h0, hre _ _ (hdiff hd (hed.const_mul _)), h00]
    simp only [reCLM_apply]
  have m0 : metricSign 0 = 1 := by simp [metricSign]
  have ms : ∀ j : Fin 3, metricSign j.succ = -1 := by
    intro j
    fin_cases j <;> simp [metricSign]
  have hf : (fun y : FourVector => (U (tailCLM y) * exp (-(I * ω * y 0))).re)
      = fun y => reCLM (U (tailCLM y) * e (y 0)) := by
    funext y
    rfl
  rw [dalembertian, hf, Fin.sum_univ_succ]
  simp only [h2, h3, m0, ms, one_mul, neg_one_mul, Finset.sum_neg_distrib]
  change _ = -((_ + _) * e (x 0)).re
  rw [add_mul, add_re, Finset.sum_mul, re_sum]
  have e3 : (U (tailCLM x) * (-(ω : ℂ) ^ 2 * e (x 0))).re
      = -((ω : ℂ) ^ 2 * U (tailCLM x) * e (x 0)).re := by
    rw [← neg_re]
    congr 1
    ring
  rw [e3]
  ring

/-- **The Helmholtz equation of a monochromatic field**: if a component of the field strength of a
solution of the vacuum Maxwell equations is `Re (U(r) e^{-iωt})` with `ω ≠ 0`, then
`ΔU + ω² U = 0`. -/
theorem helmholtz_of_solvesMaxwell {A : Potential} (h : SolvesMaxwell 0 A)
    (hA : ContDiff ℝ 3 A) {ω : ℝ} (hω : ω ≠ 0) {U : (Fin 3 → ℝ) → ℂ} (hU : ContDiff ℝ 2 U)
    (μ ν : Fin 4)
    (hF : ∀ x : FourVector, fieldStrength A x μ ν
      = (U (Fin.tail x) * exp (-(I * ω * x 0))).re) :
    IsHelmholtzOn ω U Set.univ := by
  refine fun r _ => ⟨hU.contDiffAt, ?_⟩
  refine eq_zero_of_forall_re_mul_exp hω fun t => ?_
  have hx := h.dalembertian_fieldStrength_vacuum hA μ ν (Fin.cons t r)
  have htail : tailCLM (Fin.cons t r) = r := by
    funext i
    simp [tailCLM]
  have hf : (fun y : FourVector => fieldStrength A y μ ν)
      = fun y => (U (tailCLM y) * exp (-(I * ω * y 0))).re := by
    funext y
    rw [hF y]
    rfl
  rw [hf, dalembertian_re_mul_exp ω hU, htail, Fin.cons_zero, neg_eq_zero] at hx
  exact hx

/-! ### Plane and spherical waves -/

/-- The plane wave `e^{ikz}`. -/
noncomputable def planeWaveZ (k : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  exp (I * k * x 2)

theorem contDiff_planeWaveZ (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (planeWaveZ k) :=
  (contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_pi.1 contDiff_id (2 : Fin 3)))).cexp

theorem partialDeriv_planeWaveZ (k : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv i (planeWaveZ k) x
      = (if i = 2 then I * k else 0) * planeWaveZ k x := by
  have h : HasFDerivAt (planeWaveZ k) (planeWaveZ k x • ((I * k)
      • ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2))) x :=
    ((ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      2)).hasFDerivAt.const_mul (I * k)).cexp
  rw [partialDeriv, h.fderiv]
  by_cases hi : i = 2
  · subst hi
    simp [mul_comm]
  · simp [hi]

/-- The plane wave solves the Helmholtz equation. -/
theorem isHelmholtzOn_planeWaveZ (k : ℝ) : IsHelmholtzOn k (planeWaveZ k) Set.univ := by
  refine fun x _ => ⟨(contDiff_planeWaveZ k).contDiffAt, ?_⟩
  have h : ∀ i : Fin 3, partialDeriv i (partialDeriv i (planeWaveZ k)) x
      = (if i = 2 then I * k else 0) * ((if i = 2 then I * k else 0) * planeWaveZ k x) := by
    intro i
    have e : partialDeriv i (planeWaveZ k)
        = fun y => (if i = 2 then I * k else 0) * planeWaveZ k y :=
      funext (partialDeriv_planeWaveZ k i)
    have hd : DifferentiableAt ℝ (planeWaveZ k) x :=
      (contDiff_planeWaveZ k (n := 1)).differentiable one_ne_zero x
    rw [e, show (fun y => (if i = 2 then I * k else 0) * planeWaveZ k y) = fun y =>
      ContinuousLinearMap.mul ℝ ℂ (if i = 2 then I * k else 0) (planeWaveZ k y) from rfl,
      partialDeriv_clm_comp _ hd, partialDeriv_planeWaveZ]
    rfl
  simp only [vecLaplacian, h, Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte]
  linear_combination ((k : ℂ) ^ 2 * planeWaveZ k x) * I_sq

/-- The outgoing spherical wave `e^{ikr}/r` of a point source at the origin. -/
noncomputable def pointWave (k : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  exp (I * k * radius x) / radius x

private theorem hasDerivAt_exp_I_mul (k r : ℝ) :
    HasDerivAt (fun r : ℝ => exp (I * k * r)) (I * k * exp (I * k * r)) r := by
  have := ((hasDerivAt_id r).ofReal_comp.const_mul (I * k)).cexp
  simpa [mul_comm] using this

private theorem hasDerivAt_wave_radial (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => exp (I * k * r) / r)
      (exp (I * k * r) * (I * k * r - 1) / r ^ 2) r := by
  have h := (hasDerivAt_exp_I_mul k r).div (hasDerivAt_id r).ofReal_comp
    (ofReal_ne_zero.2 hr)
  refine h.congr_deriv ?_
  simp only [id_eq, ofReal_one, mul_one]
  ring

theorem contDiffAt_pointWave (k : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (pointWave k) x := by
  have hr : ContDiffAt ℝ n (radius (d := 3)) x :=
    contDiff_radiusSq.contDiffAt.sqrt (radiusSq_pos hx).ne'
  have hc : ContDiffAt ℝ n (fun y : Fin 3 → ℝ => (radius y : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x hr
  have he : ContDiffAt ℝ n (fun y : Fin 3 → ℝ => exp (I * k * radius y)) x :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp x (contDiffAt_const.mul hc)
  exact he.mul (hc.inv (ofReal_ne_zero.2 (radius_pos hx).ne'))

/-- **The spherical wave solves the Helmholtz equation** away from its source. -/
theorem isHelmholtzOn_pointWave (k : ℝ) : IsHelmholtzOn k (pointWave k) {x | x ≠ 0} := by
  intro x hx
  refine ⟨contDiffAt_pointWave k hx, ?_⟩
  have hr : 0 < radius x := radius_pos hx
  have hu : ∀ᶠ r : ℝ in 𝓝 (radius x), HasDerivAt (fun r : ℝ => exp (I * k * r) / r)
      (exp (I * k * r) * (I * k * r - 1) / r ^ 2) r := by
    filter_upwards [isOpen_ne.mem_nhds hr.ne'] with r hr
    exact hasDerivAt_wave_radial k hr
  have hu' : HasDerivAt (fun r : ℝ => exp (I * k * r) * (I * k * r - 1) / r ^ 2)
      (exp (I * k * radius x) * (-(k : ℂ) ^ 2 * radius x ^ 2 - 2 * I * k * radius x + 2)
        / radius x ^ 3) (radius x) := by
    have h1 := (hasDerivAt_exp_I_mul k (radius x)).mul
      (((hasDerivAt_id (radius x)).ofReal_comp.const_mul (I * k)).sub_const 1)
    have h2 := (hasDerivAt_pow 2 (radius x)).ofReal_comp
    have h := h1.div h2 (by exact_mod_cast pow_ne_zero 2 hr.ne')
    have e : (fun r : ℝ => exp (I * k * r) * (I * k * r - 1) / (r : ℂ) ^ 2)
        = fun r : ℝ => (exp (I * k * r) * (I * k * (id r : ℝ) - 1)) / ((r ^ 2 : ℝ) : ℂ) := by
      funext r
      simp
    rw [e]
    refine h.congr_deriv ?_
    have : (radius x : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    simp only [Pi.mul_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ofReal_one,
      ofReal_mul, ofReal_pow, ofReal_ofNat, mul_one]
    field_simp
    linear_combination ((k : ℂ) ^ 2 * radius x ^ 2) * I_sq
  have h := vecLaplacian_comp_radius (d := 3) (u := fun r : ℝ => exp (I * k * r) / r)
    (u' := fun r : ℝ => exp (I * k * r) * (I * k * r - 1) / r ^ 2) hx hu hu'
    (contDiffAt_pointWave k hx)
  change vecLaplacian (pointWave k) x = _ at h
  rw [h, pointWave]
  have : (radius x : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  push_cast
  field_simp
  ring

theorem hasFDerivAt_pointWave (k : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    HasFDerivAt (pointWave k)
      (((radius x)⁻¹ • ∑ i, x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
        ).smulRight (exp (I * k * radius x) * (I * k * radius x - 1) / (radius x : ℂ) ^ 2)) x :=
  ((hasDerivAt_wave_radial k (radius_pos hx).ne').hasFDerivAt.comp x
    (hasFDerivAt_radius hx)).congr_fderiv (ContinuousLinearMap.ext fun y => by
      simp [Finset.sum_mul, mul_assoc])

/-! ### The kernel of diffraction by a plane screen -/

/-- **The kernel** `K = -(1/2π) ∂_z (e^{ikr}/r)` of Rayleigh and Sommerfeld. -/
noncomputable def diffractionKernel (k : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  -(1 / (2 * π)) * partialDeriv 2 (pointWave k) x

/-- `K = (z/(2πr²)) (1/r - ik) e^{ikr}`. -/
theorem diffractionKernel_eq (k : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    diffractionKernel k x
      = x 2 / (2 * π * radius x ^ 2) * ((radius x : ℂ)⁻¹ - I * k) * exp (I * k * radius x) := by
  have hr : (radius x : ℂ) ≠ 0 := ofReal_ne_zero.2 (radius_pos hx).ne'
  have h : partialDeriv 2 (pointWave k) x
      = (x 2 / radius x : ℝ) * (exp (I * k * radius x) * (I * k * radius x - 1)
        / (radius x : ℂ) ^ 2) := by
    rw [partialDeriv, (hasFDerivAt_pointWave k hx).fderiv]
    simp [Fin.sum_univ_three, div_eq_inv_mul]
  rw [diffractionKernel, h]
  push_cast
  field_simp
  ring

/-- `K = (z/(2πr)) (1/r - ik) e^{ikr}/r`: the kernel as a multiple of the spherical wave. -/
theorem diffractionKernel_eq_mul_pointWave (k : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    diffractionKernel k x
      = (x 2 / (2 * π * radius x) : ℝ) * (((radius x)⁻¹ : ℝ) - I * k) * pointWave k x := by
  have hr : (radius x : ℂ) ≠ 0 := ofReal_ne_zero.2 (radius_pos hx).ne'
  rw [diffractionKernel_eq k hx, pointWave]
  push_cast
  field_simp

theorem contDiffOn_diffractionKernel (k : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (diffractionKernel k) {x | x ≠ 0} := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  have h : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (partialDeriv 2 (pointWave k)) x :=
    ((contDiffAt_pointWave k hx (n := ⊤)).fderiv_right (m := ⊤) le_rfl).clm_apply
      contDiffAt_const
  exact (contDiffAt_const.mul h).of_le le_top

/-- The kernel solves the Helmholtz equation away from the origin. -/
theorem isHelmholtzOn_diffractionKernel (k : ℝ) :
    IsHelmholtzOn k (diffractionKernel k) {x | x ≠ 0} := by
  refine IsHelmholtzOn.const_mul (fun x hx => ?_) _
  have h3 : ContDiffAt ℝ 3 (pointWave k) x := contDiffAt_pointWave k hx
  refine ⟨((contDiffAt_pointWave k hx (n := 3)).fderiv_right (m := 2) (by norm_num)).clm_apply
    contDiffAt_const, ?_⟩
  have e : vecLaplacian (pointWave k)
      =ᶠ[𝓝 x] fun y => ContinuousLinearMap.mul ℝ ℂ (-(k : ℂ) ^ 2) (pointWave k y) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have := (isHelmholtzOn_pointWave k y hy).2
    rw [ContinuousLinearMap.mul_apply']
    linear_combination this
  rw [vecLaplacian_partialDeriv h3, partialDeriv_congr_of_eventuallyEq e,
    partialDeriv_clm_comp _ ((contDiffAt_pointWave k hx (n := 1)).differentiableAt one_ne_zero),
    ContinuousLinearMap.mul_apply']
  ring

end PhysicsMath.Optics.Diffraction
