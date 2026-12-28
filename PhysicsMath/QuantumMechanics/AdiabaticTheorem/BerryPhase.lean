module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import PhysicsMath.Mathematics.RankOneSmooth
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.Basic

/-!
# Berry's phase

A state that starts in a non-degenerate level `E s` with the normalized eigenvector `n s` of the
slowly changing Hamiltonian follows the eigenvector, and it picks up two phases: the dynamical
phase `-(1/ħ) ∫ E dt` and Berry's phase `γ(s) = i ∫₀ˢ ⟨n, n'⟩`. Around a closed loop `γ(1)` does
not depend on the choice of the eigenvectors, up to a multiple of `2π`, nor on the speed at which
the loop is run through.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian,
`LinearResponse.IsVonNeumannEvolution`; its unitary propagator is used here. The family `K`, the
energy `E` and the eigenvectors `n` describe the system (`IsGappedEigenvector`).

## Main definitions
- `IsGappedEigenvector K E n g`: a non-degenerate level separated by a gap
- `berryPhase n s`: the phase `γ(s)`
- `adiabaticPhase E n ħ T t`: the product of the dynamical and Berry's phase factors

## Main results
- `IsGappedEigenvector.exists_norm_sub_le`:
  `‖U(t) n(0) - exp(-(i/ħ) ∫₀ᵗ E) exp(iγ(t/T)) n(t/T)‖ ≤ C ħ / T`
- `exp_berryPhase_mul_inner`: how `γ` changes with the choice of the eigenvectors
- `exp_berryPhase_eq_of_loop`: around a loop `exp(iγ(1))` is independent of this choice
- `berryPhase_comp`: it is independent of the parametrization

## Not covered
Degenerate levels, where the phase is replaced by a unitary matrix (F. Wilczek, A. Zee), and the
formula as a surface integral of the curvature.

## References
- M. V. Berry, *Quantal phase factors accompanying adiabatic changes*, Proc. R. Soc. Lond. A
  **392**, 45 (1984)
- B. Simon, *Holonomy, the quantum adiabatic theorem, and Berry's phase*, Phys. Rev. Lett. **51**,
  2167 (1983)
-/

@[expose] public section

open Set InnerProductSpace
open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Berry's phase** `γ(s) = i ∫₀ˢ ⟨n, n'⟩` of the unit vectors `n`, see `coe_berryPhase`. -/
noncomputable def berryPhase (n : ℝ → H) (s : ℝ) : ℝ :=
  -∫ u in (0 : ℝ)..s, (⟪n u, deriv n u⟫_ℂ).im

/-- `⟨n, n'⟩` is purely imaginary for unit vectors. -/
theorem re_inner_deriv_eq_zero {n : ℝ → H} (hn : ∀ s, ‖n s‖ = 1) {s : ℝ}
    (hd : DifferentiableAt ℝ n s) : (⟪n s, deriv n s⟫_ℂ).re = 0 := by
  have h1 := hd.hasDerivAt.inner ℂ hd.hasDerivAt
  have h2 : (fun u => ⟪n u, n u⟫_ℂ) = fun _ => 1 := funext fun u => by
    rw [inner_self_eq_norm_sq_to_K, hn]
    norm_num
  rw [h2] at h1
  have h3 := congrArg Complex.re (h1.unique (hasDerivAt_const s (1 : ℂ)))
  rw [Complex.add_re, Complex.zero_re] at h3
  have h4 : (⟪deriv n s, n s⟫_ℂ).re = (⟪n s, deriv n s⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  linarith

/-- `⟨n, n'⟩ = i Im ⟨n, n'⟩`. -/
theorem inner_deriv_eq_mul_I {n : ℝ → H} (hn : ∀ s, ‖n s‖ = 1) {s : ℝ}
    (hd : DifferentiableAt ℝ n s) :
    ⟪n s, deriv n s⟫_ℂ = (⟪n s, deriv n s⟫_ℂ).im * Complex.I := by
  conv_lhs => rw [← Complex.re_add_im ⟪n s, deriv n s⟫_ℂ]
  rw [re_inner_deriv_eq_zero hn hd, Complex.ofReal_zero, zero_add]

/-- Berry's phase is `i ∫ ⟨n, n'⟩`, and this is real. -/
theorem coe_berryPhase {n : ℝ → H} (hn : ∀ s, ‖n s‖ = 1) (hd : Differentiable ℝ n) (s : ℝ) :
    (berryPhase n s : ℂ) = Complex.I * ∫ u in (0 : ℝ)..s, ⟪n u, deriv n u⟫_ℂ := by
  have h : (fun u => ⟪n u, deriv n u⟫_ℂ)
      = fun u => ((⟪n u, deriv n u⟫_ℂ).im : ℂ) * Complex.I :=
    funext fun u => inner_deriv_eq_mul_I hn (hd u)
  rw [h, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, berryPhase,
    Complex.ofReal_neg, mul_left_comm, Complex.I_mul_I, mul_neg_one]

theorem continuous_im_inner_deriv {n : ℝ → H} (hn : ContDiff ℝ 1 n) :
    Continuous fun u => (⟪n u, deriv n u⟫_ℂ).im :=
  Complex.continuous_im.comp (hn.continuous.inner (hn.continuous_deriv le_rfl))

/-- `γ' = -Im ⟨n, n'⟩`. -/
theorem hasDerivAt_berryPhase {n : ℝ → H} (hn : ContDiff ℝ 1 n) (s : ℝ) :
    HasDerivAt (berryPhase n) (-(⟪n s, deriv n s⟫_ℂ).im) s :=
  ((continuous_im_inner_deriv hn).integral_hasStrictDerivAt 0 s).hasDerivAt.neg

/-- **Berry's phase does not depend on the speed**: it is unchanged by a reparametrization `f` of
the path. -/
theorem berryPhase_comp {n : ℝ → H} {f : ℝ → ℝ} (hn : ContDiff ℝ 1 n) (hf : ContDiff ℝ 1 f)
    (h0 : f 0 = 0) (s : ℝ) : berryPhase (n ∘ f) s = berryPhase n (f s) := by
  have hd : ∀ u, deriv (n ∘ f) u = deriv f u • deriv n (f u) := fun u =>
    ((((hn.differentiable one_ne_zero) (f u)).hasDerivAt).scomp u
      ((hf.differentiable one_ne_zero) u).hasDerivAt).deriv
  have h1 : (fun u => (⟪(n ∘ f) u, deriv (n ∘ f) u⟫_ℂ).im)
      = fun u => ((fun v => (⟪n v, deriv n v⟫_ℂ).im) ∘ f) u * deriv f u := by
    funext u
    rw [hd, ← Complex.coe_smul (deriv f u), inner_smul_right, Complex.im_ofReal_mul, mul_comm]
    simp only [Function.comp_apply]
  rw [berryPhase, berryPhase, h1, intervalIntegral.integral_comp_mul_deriv
    (fun u _ => ((hf.differentiable one_ne_zero) u).hasDerivAt)
    (hf.continuous_deriv le_rfl).continuousOn (continuous_im_inner_deriv hn), h0]

/-- **Change of the eigenvectors**: if `m s` is a multiple of `n s`, the two Berry phases differ by
the change of the phase of `⟨n, m⟩`. -/
theorem exp_berryPhase_mul_inner {m n : ℝ → H} (hm : ContDiff ℝ 1 m) (hn : ContDiff ℝ 1 n)
    (hm1 : ∀ s, ‖m s‖ = 1) (hn1 : ∀ s, ‖n s‖ = 1) (hmn : ∀ s, m s = ⟪n s, m s⟫_ℂ • n s)
    (s : ℝ) :
    Complex.exp (Complex.I * berryPhase m s) * ⟪n s, m s⟫_ℂ
      = Complex.exp (Complex.I * berryPhase n s) * ⟪n 0, m 0⟫_ℂ := by
  set z : ℝ → ℂ := fun s => ⟪n s, m s⟫_ℂ with hz
  have hmz : m = fun s => z s • n s := funext hmn
  have hzn : ∀ s, ‖z s‖ = 1 := fun s => by
    have := congrArg norm (hmn s)
    rwa [norm_smul, hm1, hn1, mul_one, eq_comm] at this
  have hzd : Differentiable ℝ z :=
    (hn.differentiable one_ne_zero).inner ℂ (hm.differentiable one_ne_zero)
  set F : ℝ → ℂ := fun s =>
    Complex.exp (Complex.I * ((berryPhase m s : ℂ) - berryPhase n s)) * z s with hF
  have hFd : ∀ u, HasDerivAt F 0 u := by
    intro u
    have hnu := ((hn.differentiable one_ne_zero) u).hasDerivAt
    have hzu := (hzd u).hasDerivAt
    have hmu : deriv m u = z u • deriv n u + deriv z u • n u := by
      conv_lhs => rw [hmz]
      exact (hzu.smul hnu).deriv
    have hconj : starRingEnd ℂ (z u) * z u = 1 := by
      rw [Complex.conj_mul', hzn]
      norm_num
    have hinner : ⟪m u, deriv m u⟫_ℂ
        = ⟪n u, deriv n u⟫_ℂ + starRingEnd ℂ (z u) * deriv z u := by
      rw [hmu, hmn u]
      change ⟪z u • n u, _⟫_ℂ = _
      rw [inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hn1, mul_add, ← mul_assoc, hconj]
      norm_num
    -- `conj z z'` is purely imaginary
    have hre : (starRingEnd ℂ (z u) * deriv z u).re = 0 := by
      have h1 := congrArg Complex.re hinner
      rw [Complex.add_re, re_inner_deriv_eq_zero hm1 ((hm.differentiable one_ne_zero) u),
        re_inner_deriv_eq_zero hn1 hnu.differentiableAt, zero_add] at h1
      exact h1.symm
    have him : starRingEnd ℂ (z u) * deriv z u
        = ((⟪m u, deriv m u⟫_ℂ).im - (⟪n u, deriv n u⟫_ℂ).im : ℝ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im (starRingEnd ℂ (z u) * deriv z u)]
      rw [hre, Complex.ofReal_zero, zero_add, hinner, Complex.add_im, add_sub_cancel_left]
    have hphase := ((((hasDerivAt_berryPhase hm u).ofReal_comp.sub
      (hasDerivAt_berryPhase hn u).ofReal_comp).const_mul Complex.I).cexp).mul hzu
    refine hphase.congr_deriv ?_
    have h2 : Complex.I * (((-(⟪m u, deriv m u⟫_ℂ).im : ℝ) : ℂ)
        - ((-(⟪n u, deriv n u⟫_ℂ).im : ℝ) : ℂ))
        = -(starRingEnd ℂ (z u) * deriv z u) := by
      rw [him]
      push_cast
      ring
    rw [h2]
    simp only [Pi.sub_apply]
    linear_combination
      (-(Complex.exp (Complex.I * ((berryPhase m u : ℂ) - berryPhase n u)) * deriv z u)) * hconj
  have hconst := is_const_of_deriv_eq_zero (fun u => (hFd u).differentiableAt)
    (fun u => (hFd u).deriv) s 0
  have h0 : F 0 = z 0 := by simp [hF, berryPhase]
  rw [h0] at hconst
  change Complex.exp (Complex.I * berryPhase m s) * z s
    = Complex.exp (Complex.I * berryPhase n s) * z 0
  rw [← hconst, hF]
  simp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- **Berry's phase is a property of the loop**: for two closed families of eigenvectors that span
the same lines, `exp(iγ(1))` is the same. -/
theorem exp_berryPhase_eq_of_loop {m n : ℝ → H} (hm : ContDiff ℝ 1 m) (hn : ContDiff ℝ 1 n)
    (hm1 : ∀ s, ‖m s‖ = 1) (hn1 : ∀ s, ‖n s‖ = 1) (hmn : ∀ s, m s = ⟪n s, m s⟫_ℂ • n s)
    (hml : m 1 = m 0) (hnl : n 1 = n 0) :
    Complex.exp (Complex.I * berryPhase m 1) = Complex.exp (Complex.I * berryPhase n 1) := by
  have h := exp_berryPhase_mul_inner hm hn hm1 hn1 hmn 1
  rw [hml, hnl] at h
  refine mul_right_cancel₀ (fun h0 => ?_) h
  have h1 := hmn 0
  rw [h0, zero_smul] at h1
  simpa [h1] using hm1 0

variable [CompleteSpace H]

/-- A non-degenerate energy level `E s` of the Hamiltonians `K s` with the normalized eigenvector
`n s`, separated from the rest of the spectrum by a gap `g`. This describes the system; it is not a
postulate. -/
structure IsGappedEigenvector (K : ℝ → Observable H) (E : ℝ → ℝ) (n : ℝ → H) (g : ℝ) : Prop where
  /-- The Hamiltonian depends continuously differentiably on the parameter. -/
  contDiff_K : ContDiff ℝ 1 fun s => (K s : H →L[ℂ] H)
  /-- The energy of the level is continuously differentiable. -/
  contDiff_E : ContDiff ℝ 1 E
  /-- The eigenvector is twice continuously differentiable. -/
  contDiff_vec : ContDiff ℝ 2 n
  /-- The eigenvector is normalized. -/
  norm_vec : ∀ s, ‖n s‖ = 1
  /-- `|n⟩⟨n|` projects onto eigenvectors of `K s` with the eigenvalue `E s`, and the rest of the
  spectrum has at least the distance `g` from `E s`. -/
  gapped : ∀ s, IsGappedProjection (K s : H →L[ℂ] H) (rankOne ℂ (n s) (n s)) (E s) g

/-- A non-degenerate level is a level in the sense of `IsGappedLevel`. -/
theorem IsGappedEigenvector.isGappedLevel {K : ℝ → Observable H} {E : ℝ → ℝ} {n : ℝ → H} {g : ℝ}
    (h : IsGappedEigenvector K E n g) :
    IsGappedLevel K E (fun s => rankOne ℂ (n s) (n s)) g :=
  ⟨h.contDiff_K, h.contDiff_E, contDiff_rankOne h.contDiff_vec h.contDiff_vec, h.gapped⟩

/-- The phase factor of a state that follows the eigenvector: the dynamical phase
`exp(-(i/ħ) ∫₀ᵗ E(t'/T) dt')` times Berry's phase `exp(iγ(t/T))`. -/
noncomputable def adiabaticPhase (E : ℝ → ℝ) (n : ℝ → H) (ħ T t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I / ħ) * (∫ u in (0 : ℝ)..t, E (u / T) : ℝ))
    * Complex.exp (Complex.I * berryPhase n (t / T))

omit [CompleteSpace H] in
/-- The phase factor has modulus one. -/
theorem norm_adiabaticPhase (E : ℝ → ℝ) (n : ℝ → H) (ħ T t : ℝ) :
    ‖adiabaticPhase E n ħ T t‖ = 1 := by
  have h1 : -(Complex.I / ħ) * (∫ u in (0 : ℝ)..t, E (u / T) : ℝ)
      = ((-(∫ u in (0 : ℝ)..t, E (u / T)) / ħ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [adiabaticPhase, norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm,
    Complex.norm_exp_ofReal_mul_I]

/-- **The adiabatic theorem with Berry's phase**: the state that starts in the eigenvector `n 0`
is, up to an error of order `ħ / T`, the eigenvector `n (t / T)` times the dynamical phase and
Berry's phase. -/
theorem IsGappedEigenvector.exists_norm_sub_le {K : ℝ → Observable H} {E : ℝ → ℝ} {n : ℝ → H}
    {g : ℝ} (h : IsGappedEigenvector K E n g) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T → ∀ t ∈ Icc 0 T,
      ‖propagator ħ (slowHamiltonian K T) t (n 0)
        - adiabaticPhase E n ħ T t • n (t / T)‖ ≤ C * ħ / T := by
  obtain ⟨C, hC0, hC⟩ := h.isGappedLevel.exists_norm_leakage_apply_le
  have hn1 : ContDiff ℝ 1 n := h.contDiff_vec.of_le one_le_two
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hn1.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨C * (M + 1), by positivity, fun ħ T hħ hT t ht => ?_⟩
  set ε : ℝ := ħ / T with hεdef
  have hε : 0 < ε := div_pos hħ hT
  set ψ : ℝ → H := fun s => propagator ħ (slowHamiltonian K T) (s * T) (n 0) with hψ
  have hψd : ∀ s, HasDerivAt ψ ((-(Complex.I / ε)) • (K s : H →L[ℂ] H) (ψ s)) s := fun s =>
    ((ContinuousLinearMap.apply ℂ H (n 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_slowPropagator h.contDiff_K.continuous ħ hT.ne' s)
  have hψ0 : ψ 0 = n 0 := by simp [hψ, propagator_zero]
  have hQ : ∀ s ∈ Icc (0 : ℝ) 1, ‖ψ s - ⟪n s, ψ s⟫_ℂ • n s‖ ≤ C * ε := by
    intro s hs
    have hsT : s * T ∈ Icc 0 T :=
      ⟨mul_nonneg hs.1 hT.le, mul_le_of_le_one_left hT.le hs.2⟩
    have hP0 : rankOne ℂ (n 0) (n 0) (n 0) = n 0 := by
      rw [rankOne_apply, inner_self_eq_norm_sq_to_K, h.norm_vec]
      simp
    have h1 := hC ħ T hħ hT (s * T) hsT (n 0) hP0
    rwa [mul_div_cancel_right₀ s hT.ne', sub_apply, one_apply_eq_self, rankOne_apply,
      h.norm_vec, mul_one, mul_div_assoc] at h1
  set θ : ℝ → ℝ := fun s => (∫ u in (0 : ℝ)..s, E u) / ε - berryPhase n s with hθ
  have hθd : ∀ s, HasDerivAt θ (E s / ε + (⟪n s, deriv n s⟫_ℂ).im) s := fun s => by
    have h1 := (h.contDiff_E.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
    exact ((h1.div_const ε).sub (hasDerivAt_berryPhase hn1 s)).congr_deriv (by ring)
  set c : ℝ → ℂ := fun s => ⟪n s, ψ s⟫_ℂ * Complex.exp (θ s * Complex.I) with hc
  have hcd : ∀ s, HasDerivAt c
      (⟪deriv n s, ψ s - ⟪n s, ψ s⟫_ℂ • n s⟫_ℂ * Complex.exp (θ s * Complex.I)) s := by
    intro s
    have hnd := ((hn1.differentiable one_ne_zero) s).hasDerivAt
    refine ((hnd.inner ℂ (hψd s)).mul
      (((hθd s).ofReal_comp.mul_const Complex.I).cexp)).congr_deriv ?_
    have heigen : (K s : H →L[ℂ] H) (n s) = (E s : ℂ) • n s := by
      have h1 := DFunLike.congr_fun (h.gapped s).eigen (n s)
      have h2 : rankOne ℂ (n s) (n s) (n s) = n s := by
        rw [rankOne_apply, inner_self_eq_norm_sq_to_K, h.norm_vec]
        simp
      rwa [mul_apply_eq_comp, smul_apply, h2] at h1
    have hsymm : ⟪n s, (K s : H →L[ℂ] H) (ψ s)⟫_ℂ = (E s : ℂ) * ⟪n s, ψ s⟫_ℂ := by
      have h1 : ⟪n s, (K s : H →L[ℂ] H) (ψ s)⟫_ℂ = ⟪(K s : H →L[ℂ] H) (n s), ψ s⟫_ℂ :=
        ((K s).2.isSymmetric (n s) (ψ s)).symm
      rw [h1, heigen, inner_smul_left, Complex.conj_ofReal]
    have hskew : ⟪deriv n s, n s⟫_ℂ = -⟪n s, deriv n s⟫_ℂ := by
      rw [← inner_conj_symm, inner_deriv_eq_mul_I h.norm_vec hnd.differentiableAt]
      simp
    have him := inner_deriv_eq_mul_I h.norm_vec hnd.differentiableAt
    rw [inner_smul_right, hsymm, inner_sub_right, inner_smul_right, hskew]
    push_cast
    linear_combination (-(⟪n s, ψ s⟫_ℂ) * Complex.exp (θ s * Complex.I)) * him
  have hs : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  set s := t / T with hsdef
  have hc0 : c 0 = 1 := by
    simp [hc, hθ, hψ0, berryPhase, h.norm_vec]
  have hcs : ‖c s - 1‖ ≤ M * (C * ε) := by
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (fun u _ => (hcd u).hasDerivWithinAt) (C := M * (C * ε)) (fun u hu => by
        have hu' := Ico_subset_Icc_self hu
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul (hM u hu') (hQ u hu') (norm_nonneg _) hM0)) s hs
    rw [hc0, sub_zero] at hmv
    exact hmv.trans (mul_le_of_le_one_right (by positivity) hs.2)
  have hphase : adiabaticPhase E n ħ T t = Complex.exp (-(θ s * Complex.I)) := by
    have hint : ∫ u in (0 : ℝ)..t, E (u / T) = T * ∫ u in (0 : ℝ)..s, E u := by
      rw [intervalIntegral.integral_comp_div E hT.ne', zero_div, smul_eq_mul]
    rw [adiabaticPhase, ← Complex.exp_add, hint, ← hsdef]
    congr 1
    simp only [hθ, hεdef]
    push_cast
    have : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
    have : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    field_simp
    ring
  have hψt : ψ s = propagator ħ (slowHamiltonian K T) t (n 0) := by
    simp only [hψ, hsdef, div_mul_cancel₀ t hT.ne']
  have hsplit : ψ s - adiabaticPhase E n ħ T t • n s
      = (ψ s - ⟪n s, ψ s⟫_ℂ • n s)
        + (adiabaticPhase E n ħ T t * (c s - 1)) • n s := by
    have h1 : adiabaticPhase E n ħ T t * c s = ⟪n s, ψ s⟫_ℂ := by
      rw [hphase, hc]
      simp only
      rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [mul_sub, mul_one, h1, sub_smul]
    abel
  rw [← hψt, hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_mul, norm_adiabaticPhase, one_mul, h.norm_vec, mul_one]
  refine (add_le_add (hQ s hs) hcs).trans (le_of_eq ?_)
  rw [mul_div_assoc, ← hεdef]
  ring

end PhysicsMath.QuantumMechanics.AdiabaticTheorem
