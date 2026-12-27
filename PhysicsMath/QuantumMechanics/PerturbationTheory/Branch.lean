module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Sequences
public import PhysicsMath.QuantumMechanics.Foundations.Basic

/-!
# The perturbed eigenvalue and eigenvector

For `H(λ) = H₀ + λV` and a simple eigenvalue `E₀` of `H₀` there are, near `λ = 0`, an eigenvalue
`E(λ)` and an eigenvector of `H(λ)` that depend analytically on `λ`, and near `E₀` there is no other
eigenvalue. Nothing of this is assumed: it follows from the analytic implicit function theorem
applied to the equations `H(λ) φ = E φ`, `⟨ψ₀, φ⟩ = 1`.

## Main definitions
- `perturbed H₀ V λ`: the Hamiltonian `H₀ + λV`
- `IsSimpleLevel H₀ E₀ ψ₀`: `E₀` is a simple eigenvalue of `H₀` with the eigenvector `ψ₀`
- `IsPerturbationBranch`: analytic `E(λ)`, `φ(λ)` that continue `E₀`, `ψ₀`, with the
  intermediate normalization `⟨ψ₀, φ(λ)⟩ = 1`

## Main results
- `exists_isPerturbationBranch`: the branch exists
- `IsPerturbationBranch.eventually_unique`: every eigenvalue of `H(λ)` near `E₀`, for small `λ`, is
  `E(λ)`, and its eigenvectors are multiples of `φ(λ)`
- `IsPerturbationBranch.eventuallyEq_energy`: every eigenvalue branch that is continuous at `0` with
  the value `E₀` is `E`
- `exists_normalized_branch`: the branch with unit eigenvectors

## Not covered
Infinite dimension, continuous spectrum, the radius of convergence of the expansion, and degenerate
levels (see `Degenerate`).

## References
- T. Kato, *Perturbation Theory for Linear Operators*, Ch. II
- J. J. Sakurai, *Modern Quantum Mechanics*, §5.1
-/

@[expose] public section

open scoped InnerProductSpace Topology ContDiff
open Filter

namespace PhysicsMath.QuantumMechanics.PerturbationTheory

open Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

/-- The Hamiltonian `H₀ + λV`: an unperturbed Hamiltonian and a perturbation of strength `λ`. -/
noncomputable def perturbed (H₀ V : Observable H) (l : ℝ) : H →L[ℂ] H :=
  (H₀ : H →L[ℂ] H) + (l : ℂ) • (V : H →L[ℂ] H)

/-- `E₀` is a simple (non-degenerate) eigenvalue of `H₀` with the unit eigenvector `ψ₀`. -/
structure IsSimpleLevel (H₀ : Observable H) (E₀ : ℝ) (ψ₀ : State H) : Prop where
  /-- `ψ₀` is an eigenvector with the energy `E₀`. -/
  eigen : (H₀ : H →L[ℂ] H) ψ₀.vec = (E₀ : ℂ) • ψ₀.vec
  /-- Every eigenvector with the energy `E₀` is a multiple of `ψ₀`. -/
  simple : ∀ φ : H, (H₀ : H →L[ℂ] H) φ = (E₀ : ℂ) • φ → ∃ c : ℂ, φ = c • ψ₀.vec

/-- A perturbation branch: an eigenvalue `E(λ)` and an eigenvector `φ(λ)` of `H₀ + λV`, analytic at
`λ = 0`, that continue `E₀` and `ψ₀`. The eigenvector is normalized by `⟨ψ₀, φ(λ)⟩ = 1`. -/
structure IsPerturbationBranch (H₀ V : Observable H) (E₀ : ℝ) (ψ₀ : State H) (E : ℝ → ℝ)
    (φ : ℝ → H) : Prop where
  /-- The energy is analytic in `λ`. -/
  analytic_energy : AnalyticAt ℝ E 0
  /-- The eigenvector is analytic in `λ`. -/
  analytic_vector : AnalyticAt ℝ φ 0
  /-- At `λ = 0` the energy is the unperturbed one. -/
  energy_zero : E 0 = E₀
  /-- At `λ = 0` the eigenvector is the unperturbed one. -/
  vector_zero : φ 0 = ψ₀.vec
  /-- The eigenvalue equation for small `λ`. -/
  eigen : ∀ᶠ l in 𝓝 0, perturbed H₀ V l (φ l) = (E l : ℂ) • φ l
  /-- The intermediate normalization. -/
  overlap : ∀ᶠ l in 𝓝 0, ⟪ψ₀.vec, φ l⟫_ℂ = 1

variable {H₀ V : Observable H} {E₀ : ℝ} {ψ₀ : State H}

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- `⟨ψ₀, ψ₀⟩ = 1`. -/
theorem inner_vec_self (ψ₀ : State H) : ⟪ψ₀.vec, ψ₀.vec⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, ψ₀.norm_vec]
  norm_num

omit [FiniteDimensional ℂ H] in
/-- `H₀ + λV` is symmetric for real `λ`. -/
theorem inner_perturbed (l : ℝ) (v w : H) :
    ⟪perturbed H₀ V l v, w⟫_ℂ = ⟪v, perturbed H₀ V l w⟫_ℂ := by
  have h₀ : ⟪(H₀ : H →L[ℂ] H) v, w⟫_ℂ = ⟪v, (H₀ : H →L[ℂ] H) w⟫_ℂ := H₀.2.isSymmetric v w
  have h₁ : ⟪(V : H →L[ℂ] H) v, w⟫_ℂ = ⟪v, (V : H →L[ℂ] H) w⟫_ℂ := V.2.isSymmetric v w
  simp only [perturbed, add_apply, smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, h₀, h₁]

omit [FiniteDimensional ℂ H] in
/-- The eigenvalues of `H₀ + λV` are real. -/
theorem eigenvalue_eq_re {l : ℝ} {μ : ℂ} {v : H} (hv : v ≠ 0)
    (h : perturbed H₀ V l v = μ • v) : (μ.re : ℂ) = μ := by
  have h1 := inner_perturbed (H₀ := H₀) (V := V) l v v
  rw [h, inner_smul_left, inner_smul_right] at h1
  exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ (inner_self_ne_zero.mpr hv) h1)

/-- The equations of the perturbed eigenvalue problem, for complex `λ`: the unknowns are the
eigenvector and the eigenvalue. -/
private noncomputable def equations (H₀ V : Observable H) (ψ₀ : State H) (p : ℂ × H × ℂ) : H × ℂ :=
  ((H₀ : H →L[ℂ] H) p.2.1 + p.1 • (V : H →L[ℂ] H) p.2.1 - p.2.2 • p.2.1, ⟪ψ₀.vec, p.2.1⟫_ℂ - 1)

omit [FiniteDimensional ℂ H] in
/-- The equations are analytic. -/
private theorem contDiff_equations : ContDiff ℂ ω (equations H₀ V ψ₀) := by
  have hφ : ContDiff ℂ ω fun p : ℂ × H × ℂ => p.2.1 := contDiff_fst.comp contDiff_snd
  have he : ContDiff ℂ ω fun p : ℂ × H × ℂ => p.2.2 := contDiff_snd.comp contDiff_snd
  refine ContDiff.prodMk ?_ ?_
  · exact (((H₀ : H →L[ℂ] H).contDiff.comp hφ).add
      (contDiff_fst.smul ((V : H →L[ℂ] H).contDiff.comp hφ))).sub (he.smul hφ)
  · exact (((innerSL ℂ ψ₀.vec).contDiff.comp hφ)).sub contDiff_const

/-- The derivative of the equations with respect to the unknowns, at the unperturbed solution, is
invertible because the level is simple. -/
private theorem isInvertible_derivative (h : IsSimpleLevel H₀ E₀ ψ₀) :
    (fderiv ℂ (equations H₀ V ψ₀) (0, ψ₀.vec, (E₀ : ℂ)) ∘L
      .inr ℂ ℂ (H × ℂ)).IsInvertible := by
  set u : ℂ × H × ℂ := (0, ψ₀.vec, (E₀ : ℂ)) with hu
  set D : H × ℂ →L[ℂ] H × ℂ :=
    (((H₀ : H →L[ℂ] H) - (E₀ : ℂ) • 1).comp (.fst ℂ H ℂ)
      - (ContinuousLinearMap.snd ℂ H ℂ).smulRight ψ₀.vec).prod
    ((innerSL ℂ ψ₀.vec).comp (.fst ℂ H ℂ)) with hD
  have hderiv : fderiv ℂ (equations H₀ V ψ₀) u ∘L .inr ℂ ℂ (H × ℂ) = D := by
    have h1 : HasFDerivAt (equations H₀ V ψ₀) (fderiv ℂ (equations H₀ V ψ₀) u) u :=
      ((contDiff_equations.differentiable (by simp)) u).hasFDerivAt
    have h2 : HasFDerivAt (fun q : H × ℂ => equations H₀ V ψ₀ (0, q))
        (fderiv ℂ (equations H₀ V ψ₀) u ∘L .inr ℂ ℂ (H × ℂ)) (ψ₀.vec, (E₀ : ℂ)) :=
      h1.comp (ψ₀.vec, (E₀ : ℂ)) (hasFDerivAt_prodMk_right _ _)
    have h3 : HasFDerivAt (fun q : H × ℂ => equations H₀ V ψ₀ (0, q)) D (ψ₀.vec, (E₀ : ℂ)) := by
      have hfst : HasFDerivAt (fun q : H × ℂ => q.1) (.fst ℂ H ℂ) (ψ₀.vec, (E₀ : ℂ)) :=
        hasFDerivAt_fst
      have hsnd : HasFDerivAt (fun q : H × ℂ => q.2) (.snd ℂ H ℂ) (ψ₀.vec, (E₀ : ℂ)) :=
        hasFDerivAt_snd
      have h4 := (((H₀ : H →L[ℂ] H).hasFDerivAt.comp _ hfst).sub (hsnd.smul hfst)).prodMk
        (((innerSL ℂ ψ₀.vec).hasFDerivAt.comp _ hfst).sub_const 1)
      have h5 : (fun q : H × ℂ => equations H₀ V ψ₀ (0, q))
          = fun q => ((H₀ : H →L[ℂ] H) q.1 - q.2 • q.1, ⟪ψ₀.vec, q.1⟫_ℂ - 1) := by
        funext q
        simp [equations]
      rw [h5]
      refine h4.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun q => Prod.ext ?_ rfl
      simp only [hD, ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
      abel
    exact h2.unique h3
  have hinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, a⟩ hx
    rw [hD] at hx
    simp only [ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, Prod.mk_eq_zero,
      innerSL_apply_apply] at hx
    obtain ⟨h1, h2⟩ := hx
    have hsymm : ⟪ψ₀.vec, (H₀ : H →L[ℂ] H) x⟫_ℂ = ⟪(H₀ : H →L[ℂ] H) ψ₀.vec, x⟫_ℂ :=
      (H₀.2.isSymmetric ψ₀.vec x).symm
    have ha : a = 0 := by
      have h3 := congrArg (fun y => ⟪ψ₀.vec, y⟫_ℂ) h1
      simp only [inner_sub_right, inner_smul_right, hsymm, h.eigen, inner_smul_left,
        Complex.conj_ofReal, h2, inner_vec_self, inner_zero_right] at h3
      linear_combination -h3
    rw [ha, zero_smul, sub_zero, sub_eq_zero] at h1
    obtain ⟨c, hc⟩ := h.simple x h1
    rw [hc, inner_smul_right, inner_vec_self, mul_one] at h2
    rw [hc, h2, zero_smul, ha]
    rfl
  rw [hderiv]
  refine ⟨(LinearEquiv.ofInjectiveEndo (D : H × ℂ →ₗ[ℂ] H × ℂ) hinj).toContinuousLinearEquiv, ?_⟩
  exact ContinuousLinearMap.ext fun q => rfl

/-- The branch together with the statement that it gives all nearby solutions of the equations. -/
private theorem exists_branch_aux (h : IsSimpleLevel H₀ E₀ ψ₀) :
    ∃ (E : ℝ → ℝ) (φ : ℝ → H), IsPerturbationBranch H₀ V E₀ ψ₀ E φ ∧
      ∀ᶠ q : (ℝ × ℝ) × H in 𝓝 (0, E₀) ×ˢ 𝓝 ψ₀.vec,
        perturbed H₀ V q.1.1 q.2 = (q.1.2 : ℂ) • q.2 → ⟪ψ₀.vec, q.2⟫_ℂ = 1 →
          q.1.2 = E q.1.1 ∧ q.2 = φ q.1.1 := by
  set u : ℂ × H × ℂ := (0, ψ₀.vec, (E₀ : ℂ)) with hu
  have cdf : ContDiffAt ℂ ω (equations H₀ V ψ₀) u := contDiff_equations.contDiffAt
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hinv := isInvertible_derivative (V := V) h
  set g := cdf.implicitFunction hω hinv with hg
  have hu0 : equations H₀ V ψ₀ u = 0 := by
    simp [equations, hu, h.eigen, ψ₀.norm_vec]
  have hg0 : g 0 = (ψ₀.vec, (E₀ : ℂ)) := cdf.implicitFunction_apply_self hω hinv
  have hgan : AnalyticAt ℂ g 0 := (cdf.contDiffAt_implicitFunction hω hinv).analyticAt
  -- restriction to real `λ`
  have hreal : AnalyticAt ℝ (fun l : ℝ => (l : ℂ)) 0 := Complex.ofRealCLM.analyticAt 0
  have hg' : AnalyticAt ℝ (fun l : ℝ => g l) 0 := by
    have : AnalyticAt ℝ g ((fun l : ℝ => (l : ℂ)) 0) := by
      simpa using hgan.restrictScalars (𝕜 := ℝ)
    exact this.comp hreal
  have hφ : AnalyticAt ℝ (fun l : ℝ => (g l).1) 0 :=
    ((ContinuousLinearMap.fst ℂ H ℂ).restrictScalars ℝ).analyticAt _ |>.comp hg'
  have he : AnalyticAt ℝ (fun l : ℝ => (g l).2) 0 :=
    ((ContinuousLinearMap.snd ℂ H ℂ).restrictScalars ℝ).analyticAt _ |>.comp hg'
  have hE : AnalyticAt ℝ (fun l : ℝ => (g l).2.re) 0 := (Complex.reCLM.analyticAt _).comp he
  have htend : Tendsto (fun l : ℝ => (l : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have hsol : ∀ᶠ l : ℝ in 𝓝 0, equations H₀ V ψ₀ (l, g l) = 0 := by
    have := htend.eventually (cdf.eventually_apply_implicitFunction hω hinv)
    exact this.mono fun l hl => hl.trans hu0
  have hboth : ∀ᶠ l : ℝ in 𝓝 0, perturbed H₀ V l (g l).1 = ((g l).2.re : ℂ) • (g l).1 ∧
      ⟪ψ₀.vec, (g l).1⟫_ℂ = 1 ∧ (((g l).2.re : ℝ) : ℂ) = (g l).2 := by
    refine hsol.mono fun l hl => ?_
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp hl
    have heig : perturbed H₀ V l (g l).1 = (g l).2 • (g l).1 := by
      simpa [perturbed, sub_eq_zero] using h1
    have hov : ⟪ψ₀.vec, (g l).1⟫_ℂ = 1 := sub_eq_zero.mp h2
    have hne : (g l).1 ≠ 0 := fun h0 => by
      rw [h0, inner_zero_right] at hov
      exact zero_ne_one hov
    have hre := eigenvalue_eq_re hne heig
    exact ⟨by rw [hre]; exact heig, hov, hre⟩
  refine ⟨fun l => (g l).2.re, fun l => (g l).1,
    ⟨hE, hφ, by simp [hg0], by simp [hg0], hboth.mono fun l hl => hl.1,
      hboth.mono fun l hl => hl.2.1⟩, ?_⟩
  -- uniqueness
  have hiff := cdf.eventually_apply_eq_iff_implicitFunction hω hinv
  rw [← hg, hu0] at hiff
  have hmap : Tendsto (fun q : (ℝ × ℝ) × H => (((q.1.1 : ℂ), q.2, (q.1.2 : ℂ)) : ℂ × H × ℂ))
      (𝓝 (0, E₀) ×ˢ 𝓝 ψ₀.vec) (𝓝 u) := by
    rw [← nhds_prod_eq]
    have hc : Continuous fun q : (ℝ × ℝ) × H =>
        (((q.1.1 : ℂ), q.2, (q.1.2 : ℂ)) : ℂ × H × ℂ) := by fun_prop
    exact hc.tendsto _
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, E₀), ((g p.1).2.re : ℂ) = (g p.1).2 := by
    have : Tendsto Prod.fst (𝓝 ((0 : ℝ), E₀)) (𝓝 0) := continuous_fst.tendsto _
    exact this.eventually (hboth.mono fun l hl => hl.2.2)
  filter_upwards [hmap.eventually hiff, tendsto_fst.eventually h2] with q hx hre heig hov
  have h3 : equations H₀ V ψ₀ (q.1.1, q.2, q.1.2) = 0 := by
    refine Prod.mk_eq_zero.mpr ⟨?_, sub_eq_zero.mpr hov⟩
    simpa [perturbed, sub_eq_zero] using heig
  have h4 := hx.mp h3
  have h5 : (g q.1.1).1 = q.2 := congrArg Prod.fst h4
  have h6 : (g q.1.1).2 = (q.1.2 : ℂ) := congrArg Prod.snd h4
  exact ⟨by simp [h6], h5.symm⟩

/-- **The perturbed eigenvalue and eigenvector exist** and are analytic in `λ`. -/
theorem exists_isPerturbationBranch (h : IsSimpleLevel H₀ E₀ ψ₀) :
    ∃ (E : ℝ → ℝ) (φ : ℝ → H), IsPerturbationBranch H₀ V E₀ ψ₀ E φ := by
  obtain ⟨E, φ, hb, -⟩ := exists_branch_aux (V := V) h
  exact ⟨E, φ, hb⟩

/-- All eigenvalues near `E₀` of the perturbed Hamiltonian lie on the branch: statement for the
branch constructed by the implicit function theorem. -/
private theorem eventually_unique_aux (h : IsSimpleLevel H₀ E₀ ψ₀) {E : ℝ → ℝ} {φ : ℝ → H}
    (hg : ∀ᶠ q : (ℝ × ℝ) × H in 𝓝 (0, E₀) ×ˢ 𝓝 ψ₀.vec,
      perturbed H₀ V q.1.1 q.2 = (q.1.2 : ℂ) • q.2 → ⟪ψ₀.vec, q.2⟫_ℂ = 1 →
        q.1.2 = E q.1.1 ∧ q.2 = φ q.1.1) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, E₀), ∀ χ : H, χ ≠ 0 → perturbed H₀ V p.1 χ = (p.2 : ℂ) • χ →
      p.2 = E p.1 ∧ ∃ c : ℂ, χ = c • φ p.1 := by
  by_contra hcon
  -- a sequence of counterexamples with unit eigenvectors
  have hfreq : ∃ᶠ p : ℝ × ℝ in 𝓝 (0, E₀), ∃ χ : H, ‖χ‖ = 1 ∧
      perturbed H₀ V p.1 χ = (p.2 : ℂ) • χ ∧ ¬(p.2 = E p.1 ∧ ∃ c : ℂ, χ = c • φ p.1) := by
    refine (not_eventually.mp hcon).mono fun p hp => ?_
    push Not at hp
    obtain ⟨χ, hχ, heig, hbad⟩ := hp
    have hn : (‖χ‖ : ℂ) ≠ 0 := by simpa using hχ
    refine ⟨(‖χ‖ : ℂ)⁻¹ • χ, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hχ)]
    · rw [map_smul, heig, smul_comm]
    · rintro ⟨h1, c, hc⟩
      refine hbad h1 ((‖χ‖ : ℂ) * c) ?_
      rw [mul_smul, ← hc, smul_inv_smul₀ hn]
  -- extract a sequence, and a convergent subsequence of the eigenvectors
  obtain ⟨p, hp, hbad⟩ := exists_seq_forall_of_frequently hfreq
  choose χ hn heig hbad using hbad
  have : ProperSpace H := FiniteDimensional.proper ℂ H
  obtain ⟨x, hx, k, hk, hlim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq
    (x := χ) (fun n => by simpa using hn n)
  have hxn : ‖x‖ = 1 := by simpa using hx
  have hpk : Tendsto (p ∘ k) atTop (𝓝 (0, E₀)) := hp.comp hk.tendsto_atTop
  have hxeig : (H₀ : H →L[ℂ] H) x = (E₀ : ℂ) • x := by
    have hc : Continuous fun q : (ℝ × ℝ) × H =>
        perturbed H₀ V q.1.1 q.2 - (q.1.2 : ℂ) • q.2 := by
      unfold perturbed
      simp only [add_apply, smul_apply]
      fun_prop
    have h1 := (hc.tendsto ((0, E₀), x)).comp (hpk.prodMk_nhds hlim)
    have h2 : Tendsto (fun _ : ℕ => (0 : H)) atTop
        (𝓝 (perturbed H₀ V 0 x - (E₀ : ℂ) • x)) := by
      refine h1.congr fun n => ?_
      simp [Function.comp, heig]
    have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
    rw [sub_eq_zero] at h3
    simpa [perturbed] using h3
  obtain ⟨c, hc⟩ := h.simple x hxeig
  have hc0 : c ≠ 0 := fun h0 => by
    rw [hc, h0, zero_smul, norm_zero] at hxn
    exact zero_ne_one hxn
  have hov : Tendsto (fun n => ⟪ψ₀.vec, χ (k n)⟫_ℂ) atTop (𝓝 c) := by
    have h1 := ((innerSL ℂ ψ₀.vec).continuous.tendsto x).comp hlim
    have h2 : innerSL ℂ ψ₀.vec x = c := by
      rw [innerSL_apply_apply, hc, inner_smul_right, inner_vec_self, mul_one]
    rw [h2] at h1
    exact h1
  have hξ : Tendsto (fun n => (⟪ψ₀.vec, χ (k n)⟫_ℂ)⁻¹ • χ (k n)) atTop (𝓝 ψ₀.vec) := by
    have h1 := (hov.inv₀ hc0).smul hlim
    rwa [hc, inv_smul_smul₀ hc0] at h1
  have hgood := (hpk.prodMk hξ).eventually hg
  obtain ⟨n, h1, h2⟩ := (hgood.and (hov.eventually_ne hc0)).exists
  have heig' : perturbed H₀ V (p (k n)).1 ((⟪ψ₀.vec, χ (k n)⟫_ℂ)⁻¹ • χ (k n))
      = ((p (k n)).2 : ℂ) • (⟪ψ₀.vec, χ (k n)⟫_ℂ)⁻¹ • χ (k n) := by
    rw [map_smul, heig, smul_comm]
  obtain ⟨h3, h4⟩ := h1 heig' (by rw [inner_smul_right, inv_mul_cancel₀ h2])
  refine hbad (k n) ⟨h3, ⟪ψ₀.vec, χ (k n)⟫_ℂ, ?_⟩
  change _ = φ (p (k n)).1 at h4
  rw [← h4, smul_inv_smul₀ h2]

namespace IsPerturbationBranch

variable {E : ℝ → ℝ} {φ : ℝ → H}

omit [FiniteDimensional ℂ H] in
/-- The eigenvector of a branch is not zero near `λ = 0`. -/
theorem eventually_ne_zero (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ) : ∀ᶠ l in 𝓝 0, φ l ≠ 0 :=
  hb.overlap.mono fun l hl h0 => by
    rw [h0, inner_zero_right] at hl
    exact zero_ne_one hl

/-- **Uniqueness**: for small `λ` and `E` near `E₀`, every eigenvalue of `H₀ + λV` is `E(λ)`, and
every eigenvector is a multiple of `φ(λ)`. -/
theorem eventually_unique (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ)
    (h : IsSimpleLevel H₀ E₀ ψ₀) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, E₀), ∀ χ : H, χ ≠ 0 → perturbed H₀ V p.1 χ = (p.2 : ℂ) • χ →
      p.2 = E p.1 ∧ ∃ c : ℂ, χ = c • φ p.1 := by
  obtain ⟨E', φ', hb', hg⟩ := exists_branch_aux (V := V) h
  have huniq := eventually_unique_aux h hg
  -- the given branch agrees with the constructed one
  have htend : Tendsto (fun l => (l, E l)) (𝓝 0) (𝓝 (0, E₀)) := by
    rw [← hb.energy_zero]
    exact continuousAt_id.prodMk hb.analytic_energy.continuousAt
  have hsame : ∀ᶠ l in 𝓝 0, E l = E' l ∧ φ l = φ' l := by
    filter_upwards [htend.eventually huniq, hb.eigen, hb.overlap, hb'.overlap,
      hb.eventually_ne_zero] with l h1 h2 h3 h4 h5
    obtain ⟨h6, c, hc⟩ := h1 (φ l) h5 h2
    refine ⟨h6, ?_⟩
    have : c = 1 := by
      rw [hc, inner_smul_right, h4, mul_one] at h3
      exact h3
    rw [hc, this, one_smul]
  have hfst : Tendsto Prod.fst (𝓝 ((0 : ℝ), E₀)) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [huniq, hfst.eventually hsame] with p h1 h2
  rw [h2.1, h2.2]
  exact h1

/-- **Every continuous eigenvalue branch through `E₀` is `E`**: if `E'` is continuous at `0`,
`E'(0) = E₀`, and `E'(λ)` is an eigenvalue of `H₀ + λV` for small `λ`, then `E' = E` near `0`. -/
theorem eventuallyEq_energy (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ)
    (h : IsSimpleLevel H₀ E₀ ψ₀) {E' : ℝ → ℝ} (hc : ContinuousAt E' 0) (h0 : E' 0 = E₀)
    (he : ∀ᶠ l in 𝓝 0, ∃ χ : H, χ ≠ 0 ∧ perturbed H₀ V l χ = (E' l : ℂ) • χ) :
    E' =ᶠ[𝓝 0] E := by
  have htend : Tendsto (fun l => (l, E' l)) (𝓝 0) (𝓝 (0, E₀)) := by
    rw [← h0]
    exact continuousAt_id.prodMk hc
  filter_upwards [htend.eventually (hb.eventually_unique h), he] with l h1 ⟨χ, hχ, h2⟩
  exact (h1 χ hχ h2).1

end IsPerturbationBranch

/-- **The perturbed eigenstate**: there are `E(λ)` and unit vectors `ψ(λ)`, analytic in `λ`, with
`H(λ) ψ(λ) = E(λ) ψ(λ)`, `E(0) = E₀`, `ψ(0) = ψ₀`; the phase is fixed by `⟨ψ₀, ψ(λ)⟩ > 0`. -/
theorem exists_normalized_branch (h : IsSimpleLevel H₀ E₀ ψ₀) :
    ∃ (E : ℝ → ℝ) (ψ : ℝ → H), E 0 = E₀ ∧ ψ 0 = ψ₀.vec ∧ AnalyticAt ℝ E 0 ∧ AnalyticAt ℝ ψ 0 ∧
      ∀ᶠ l in 𝓝 0, ‖ψ l‖ = 1 ∧ perturbed H₀ V l (ψ l) = (E l : ℂ) • ψ l ∧
        ∃ a : ℝ, 0 < a ∧ ⟪ψ₀.vec, ψ l⟫_ℂ = a := by
  obtain ⟨E, φ, hb⟩ := exists_isPerturbationBranch (V := V) h
  have hn0 : ‖φ 0‖ = 1 := by rw [hb.vector_zero, ψ₀.norm_vec]
  have hsq : AnalyticAt ℝ (fun l => (⟪φ l, φ l⟫_ℂ).re) 0 := by
    have h1 : ContDiffAt ℝ ω φ 0 := hb.analytic_vector.contDiffAt
    exact (Complex.reCLM.analyticAt _).comp (h1.inner ℂ h1).analyticAt
  have hnorm : AnalyticAt ℝ (fun l => ‖φ l‖) 0 := by
    have heq : (fun l => ‖φ l‖) = fun l => √((⟪φ l, φ l⟫_ℂ).re) := by
      funext l
      rw [← RCLike.re_to_complex, ← norm_eq_sqrt_re_inner]
    have hpos : (⟪φ 0, φ 0⟫_ℂ).re ≠ 0 := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, hn0, one_pow]
      exact one_ne_zero
    have hsqrt : AnalyticAt ℝ Real.sqrt ((⟪φ 0, φ 0⟫_ℂ).re) :=
      (Real.contDiffAt_sqrt (n := ω) hpos).analyticAt
    rw [heq]
    exact AnalyticAt.comp (f := fun l => (⟪φ l, φ l⟫_ℂ).re) (x := 0) hsqrt hsq
  have hinv : AnalyticAt ℝ (fun l => ‖φ l‖⁻¹) 0 := hnorm.inv (by rw [hn0]; exact one_ne_zero)
  refine ⟨E, fun l => ‖φ l‖⁻¹ • φ l, hb.energy_zero, ?_, hb.analytic_energy,
    hinv.smul hb.analytic_vector, ?_⟩
  · change ‖φ 0‖⁻¹ • φ 0 = ψ₀.vec
    rw [hn0, inv_one, one_smul, hb.vector_zero]
  · filter_upwards [hb.eigen, hb.overlap, hb.eventually_ne_zero] with l h1 h2 h3
    have hpos : 0 < ‖φ l‖ := norm_pos_iff.mpr h3
    refine ⟨?_, ?_, ‖φ l‖⁻¹, inv_pos.mpr hpos, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    · rw [← Complex.coe_smul, map_smul, h1, smul_comm]
    · rw [← Complex.coe_smul, inner_smul_right, h2, mul_one]

end PhysicsMath.QuantumMechanics.PerturbationTheory
