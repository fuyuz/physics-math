module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Stone's theorem

The strongly continuous one-parameter unitary groups on a complex Hilbert space are exactly the
groups `U(t) = e^{-itK}` with `K` self-adjoint. Here `K ψ = i dU(t)ψ/dt` at `t = 0`, defined on the
vectors for which the derivative exists. Pure mathematics; no physical assumption is used.

For a group, `ψ = ∫₀^∞ e^{-t} U(t) φ dt` solves `(K - i) ψ = -iφ`, and a symmetric operator for
which `K - i` and `K + i` are surjective is self-adjoint. For a self-adjoint operator, the group is
the limit of the exponentials of the bounded Yosida approximations (`Mathematics/Yosida.lean`).

## Main definitions
- `UnitaryGroup H`: a strongly continuous one-parameter group of unitary operators
- `UnitaryGroup.generator`

## Main results
- `isSelfAdjoint_of_symmetric_of_surjective`
- `UnitaryGroup.isSelfAdjoint_generator`: the generator is self-adjoint
- `UnitaryGroup.eq_of_generator_eq`: the group is determined by its generator

## References
- M. H. Stone, *On one-parameter unitary groups in Hilbert space*, Ann. of Math. 33, 643 (1932)
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.4
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Topology
open MeasureTheory Filter Set

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A criterion for self-adjointness**: a symmetric operator `T` for which `T - i` and `T + i` are
surjective is self-adjoint. -/
theorem isSelfAdjoint_of_symmetric_of_surjective {T : H →ₗ.[ℂ] H} (hsym : T.IsFormalAdjoint T)
    (hm : ∀ χ : H, ∃ ψ : T.domain, T ψ - Complex.I • (ψ : H) = χ)
    (hp : ∀ χ : H, ∃ ψ : T.domain, T ψ + Complex.I • (ψ : H) = χ) : IsSelfAdjoint T := by
  have hd : Dense (T.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro χ hχ
    obtain ⟨ψ, hψ⟩ := hm χ
    have h0 : ⟪(ψ : H), χ⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal ψ.2 hχ
    rw [← hψ, inner_sub_right, inner_smul_right, sub_eq_zero] at h0
    have hreal : conj ⟪(ψ : H), T ψ⟫_ℂ = ⟪(ψ : H), T ψ⟫_ℂ := by
      rw [inner_conj_symm]
      exact hsym ψ ψ
    rw [h0, inner_self_eq_norm_sq_to_K, map_mul, map_pow, Complex.conj_I] at hreal
    have hn : ((‖(ψ : H)‖ : ℂ)) ^ 2 = 0 := by
      have h2 : (2 * Complex.I) * ((‖(ψ : H)‖ : ℂ)) ^ 2 = 0 := by
        have hc : conj ((‖(ψ : H)‖ : ℂ)) = (‖(ψ : H)‖ : ℂ) := Complex.conj_ofReal _
        change -Complex.I * (conj ((‖(ψ : H)‖ : ℂ))) ^ 2
          = Complex.I * ((‖(ψ : H)‖ : ℂ)) ^ 2 at hreal
        rw [hc] at hreal
        linear_combination -hreal
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have hψ0 : (ψ : H) = 0 := by simpa using hn
    have hψ0' : ψ = 0 := Subtype.ext hψ0
    rw [← hψ, hψ0', LinearPMap.map_zero, ZeroMemClass.coe_zero, smul_zero, sub_zero]
  have hle : T ≤ T.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hd hsym
  have hdom : T.adjoint.domain ≤ T.domain := by
    intro y hy
    set w := T.adjoint ⟨y, hy⟩ with hw
    obtain ⟨ψ, hψ⟩ := hm (w - Complex.I • y)
    obtain ⟨x, hx⟩ := hp (y - ψ)
    have h1 : ⟪T x, y⟫_ℂ = ⟪(x : H), w⟫_ℂ := by
      have h := LinearPMap.adjoint_isFormalAdjoint hd ⟨y, hy⟩ x
      rw [← inner_conj_symm, ← h, inner_conj_symm]
    have h2 : ⟪T x, (ψ : H)⟫_ℂ = ⟪(x : H), w - Complex.I • y + Complex.I • (ψ : H)⟫_ℂ := by
      rw [hsym x ψ, ← hψ, sub_add_cancel]
    have h3 : ⟪y - (ψ : H), y - ψ⟫_ℂ = 0 := by
      nth_rw 1 [← hx]
      rw [inner_add_left, inner_sub_right, inner_smul_left, inner_sub_right, h1, h2,
        Complex.conj_I, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right]
      ring
    rw [inner_self_eq_zero, sub_eq_zero] at h3
    rw [h3]
    exact ψ.2
  rw [LinearPMap.isSelfAdjoint_def]
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

/-- A strongly continuous one-parameter group of unitary operators. -/
structure UnitaryGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The operator at the parameter `t`. -/
  U : ℝ → H ≃ₗᵢ[ℂ] H
  /-- The group law `U(s + t) = U(s) U(t)`. -/
  add_apply : ∀ s t ψ, U (s + t) ψ = U s (U t ψ)
  /-- Strong continuity. -/
  continuous_apply : ∀ ψ, Continuous fun t => U t ψ

namespace UnitaryGroup

variable (G : UnitaryGroup H)

omit [CompleteSpace H] in
/-- `U(0) = 1`. -/
theorem zero_apply (ψ : H) : G.U 0 ψ = ψ := by
  refine (G.U 0).injective ?_
  rw [← G.add_apply, add_zero]

/-- The generator `K ψ = i dU(t)ψ/dt` at `t = 0`, so that `U(t) = e^{-itK}`. Its domain consists of
the vectors for which the derivative exists. -/
noncomputable def generator : H →ₗ.[ℂ] H where
  domain :=
    { carrier := {ψ | DifferentiableAt ℝ (fun t => G.U t ψ) 0}
      zero_mem' := by simp
      add_mem' := fun hx hy => by
        simp only [mem_ofPred_eq, map_add] at hx hy ⊢
        exact hx.fun_add hy
      smul_mem' := fun c x hx => by
        simp only [mem_ofPred_eq, map_smul] at hx ⊢
        exact hx.fun_const_smul c }
  toFun :=
    { toFun := fun ψ => Complex.I • deriv (fun t => G.U t ψ.1) 0
      map_add' := fun x y => by
        simp only [Submodule.coe_add, map_add]
        rw [deriv_fun_add x.2 y.2, smul_add]
      map_smul' := fun c x => by
        simp only [SetLike.val_smul, map_smul, RingHom.id_apply]
        rw [deriv_fun_const_smul c x.2, smul_comm] }

omit [CompleteSpace H] in
/-- The derivative at zero of a vector of the domain. -/
theorem hasDerivAt_zero (ψ : G.generator.domain) :
    HasDerivAt (fun t => G.U t ψ) ((-Complex.I) • G.generator ψ) 0 := by
  have h : (-Complex.I) • G.generator ψ = deriv (fun t => G.U t ψ) 0 := by
    change (-Complex.I) • (Complex.I • deriv (fun t => G.U t ψ) 0) = _
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [h]
  exact DifferentiableAt.hasDerivAt ψ.2

omit [CompleteSpace H] in
/-- If `t ↦ U(t)ψ` has the derivative `v` at zero, then `ψ` is in the domain and `K ψ = i v`. -/
theorem mem_domain_of_hasDerivAt {ψ v : H} (h : HasDerivAt (fun t => G.U t ψ) v 0) :
    ∃ hψ : ψ ∈ G.generator.domain, G.generator ⟨ψ, hψ⟩ = Complex.I • v := by
  refine ⟨h.differentiableAt, ?_⟩
  change Complex.I • deriv (fun t => G.U t ψ) 0 = _
  rw [h.deriv]

omit [CompleteSpace H] in
/-- The derivative at any time: `dU(t)ψ/dt = U(t) (-iKψ)`. -/
theorem hasDerivAt (ψ : G.generator.domain) (t : ℝ) :
    HasDerivAt (fun s => G.U s ψ) (G.U t ((-Complex.I) • G.generator ψ)) t := by
  have h0 := ((G.U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (G.hasDerivAt_zero ψ)
  have h1 : HasDerivAt (fun s => G.U t (G.U (s - t) ψ))
      (G.U t ((-Complex.I) • G.generator ψ)) t :=
    HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h0)
  have h2 : (fun s => G.U t (G.U (s - t) ψ)) = fun s => G.U s ψ := by
    funext s
    rw [← G.add_apply, add_sub_cancel]
  rwa [h2] at h1

omit [CompleteSpace H] in
/-- The generator is symmetric. -/
theorem isFormalAdjoint_generator : G.generator.IsFormalAdjoint G.generator := by
  intro x y
  have h := (G.hasDerivAt_zero x).inner ℂ (G.hasDerivAt_zero y)
  have hc : (fun t => ⟪G.U t x, G.U t y⟫_ℂ) = fun _ => ⟪(x : H), y⟫_ℂ := by
    funext t
    rw [LinearIsometryEquiv.inner_map_map]
  rw [hc, G.zero_apply, G.zero_apply, inner_smul_left, inner_smul_right, map_neg,
    Complex.conj_I, neg_neg] at h
  have h0 := h.unique (hasDerivAt_const 0 _)
  have : Complex.I * (⟪G.generator x, (y : H)⟫_ℂ - ⟪(x : H), G.generator y⟫_ℂ) = 0 := by
    rw [← h0]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left Complex.I_ne_zero)

/-- The group with the reversed parameter. -/
def reverse : UnitaryGroup H where
  U t := G.U (-t)
  add_apply s t ψ := by rw [neg_add, G.add_apply]
  continuous_apply ψ := (G.continuous_apply ψ).comp continuous_neg

/-- `K - i` is surjective: `∫₀^∞ e^{-t} U(t) φ dt` is in the domain and solves the equation. -/
theorem surjective_sub_I (χ : H) :
    ∃ ψ : G.generator.domain, G.generator ψ - Complex.I • (ψ : H) = χ := by
  set φ := Complex.I • χ with hφ
  set g : ℝ → H := fun u => Real.exp (-u) • G.U u φ with hg
  have hgc : Continuous g :=
    (Real.continuous_exp.comp continuous_neg).smul (G.continuous_apply φ)
  have hint0 : IntegrableOn g (Ioi 0) := by
    refine ((integrableOn_exp_neg_Ioi 0).mul_const ‖φ‖).mono'
      hgc.aestronglyMeasurable (Eventually.of_forall fun u => le_of_eq ?_)
    rw [hg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, LinearIsometryEquiv.norm_map]
  have hint : ∀ s, IntegrableOn g (Ioi s) := by
    intro s
    have h1 : IntegrableOn g (Ioc s 0) := hgc.integrableOn_Ioc
    refine (h1.union hint0).mono_set fun x hx => ?_
    rcases le_or_gt x 0 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  set R := ∫ u in Ioi 0, g u with hR
  have hshift : ∀ s, G.U s R = Real.exp s • (R - ∫ u in (0 : ℝ)..s, g u) := by
    intro s
    have h1 : G.U s R = ∫ t in Ioi 0, Real.exp s • g (t + s) := by
      have := ((G.U s).toContinuousLinearEquiv.toContinuousLinearMap).integral_comp_comm hint0
      change ∫ t in Ioi 0, G.U s (g t) = G.U s R at this
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      change G.U s (Real.exp (-t) • G.U t φ)
        = Real.exp s • (Real.exp (-(t + s)) • G.U (t + s) φ)
      rw [smul_smul, ← Real.exp_add, show s + -(t + s) = -t by ring, add_comm t s, G.add_apply]
      exact ((G.U s).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul
        _ _
    have h2 : ∫ t in Ioi 0, g (t + s) = ∫ u in Ioi s, g u := by
      have := (measurePreserving_add_right volume s).setIntegral_preimage_emb
        (MeasurableEquiv.addRight s).measurableEmbedding g (Ioi s)
      rwa [preimage_add_const_Ioi, sub_self] at this
    have h3 : (∫ u in (0 : ℝ)..s, g u) + ∫ u in Ioi s, g u = R :=
      intervalIntegral.integral_interval_add_Ioi hint0 (hint s)
    rw [h1, integral_smul, h2, ← h3, add_sub_cancel_left]
  have hderiv : HasDerivAt (fun s => G.U s R) (R - φ) 0 := by
    have hF : HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, g u) (g 0) 0 :=
      (hgc.integral_hasStrictDerivAt 0 0).hasDerivAt
    have hg0 : g 0 = φ := by
      rw [hg]
      simp only [neg_zero, Real.exp_zero, one_smul, G.zero_apply]
    have h := (Real.hasDerivAt_exp 0).smul (hF.const_sub R)
    rw [funext hshift]
    refine h.congr_deriv ?_
    rw [Real.exp_zero, one_smul, one_smul, intervalIntegral.integral_same, sub_zero, hg0]
    abel
  obtain ⟨hmem, hK⟩ := G.mem_domain_of_hasDerivAt hderiv
  refine ⟨⟨R, hmem⟩, ?_⟩
  rw [hK, smul_sub, sub_sub_cancel_left, hφ, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
    neg_neg]

/-- `K + i` is surjective. -/
theorem surjective_add_I (χ : H) :
    ∃ ψ : G.generator.domain, G.generator ψ + Complex.I • (ψ : H) = χ := by
  obtain ⟨ψ, hψ⟩ := G.reverse.surjective_sub_I (-χ)
  have h0 := G.reverse.hasDerivAt_zero ψ
  have h1 : HasDerivAt (fun t => G.U t ψ) (-((-Complex.I) • G.reverse.generator ψ)) 0 := by
    have h2 : HasDerivAt (fun t => G.reverse.U (0 - t) ψ)
        (-((-Complex.I) • G.reverse.generator ψ)) 0 :=
      HasDerivAt.comp_const_sub (f := fun t => G.reverse.U t ψ) 0 0 (by rwa [sub_zero])
    simp only [zero_sub] at h2
    have h3 : (fun t => G.reverse.U (-t) (ψ : H)) = fun t => G.U t ψ := by
      funext t
      change G.U (- -t) (ψ : H) = _
      rw [neg_neg]
    rwa [h3] at h2
  obtain ⟨hmem, hK⟩ := G.mem_domain_of_hasDerivAt h1
  refine ⟨⟨ψ, hmem⟩, ?_⟩
  rw [hK, smul_neg, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  change -(G.reverse.generator ψ) + Complex.I • (ψ : H) = χ
  rw [← neg_neg χ, ← hψ]
  abel

/-- **Stone's theorem**: the generator of a strongly continuous unitary group is self-adjoint. -/
theorem isSelfAdjoint_generator : IsSelfAdjoint G.generator :=
  isSelfAdjoint_of_symmetric_of_surjective G.isFormalAdjoint_generator G.surjective_sub_I
    G.surjective_add_I

omit [CompleteSpace H] in
/-- `U(t)` preserves the domain of the generator and commutes with it. -/
theorem generator_apply (ψ : G.generator.domain) (t : ℝ) :
    ∃ h : G.U t ψ ∈ G.generator.domain,
      G.generator ⟨G.U t ψ, h⟩ = G.U t (G.generator ψ) := by
  have h1 : HasDerivAt (fun s => G.U s (G.U t ψ))
      (G.U t ((-Complex.I) • G.generator ψ)) 0 := by
    have h2 := HasDerivAt.comp_add_const (f := fun s => G.U s ψ)
      (f' := G.U t ((-Complex.I) • G.generator ψ)) 0 t (by rw [zero_add]; exact G.hasDerivAt ψ t)
    simpa only [G.add_apply] using h2
  obtain ⟨hmem, hK⟩ := G.mem_domain_of_hasDerivAt h1
  refine ⟨hmem, ?_⟩
  rw [hK, map_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- A unitary group is determined by its generator. -/
theorem eq_of_generator_eq {G G' : UnitaryGroup H} (h : G.generator = G'.generator) :
    G.U = G'.U := by
  have hdense : Dense (G.generator.domain : Set H) := G.isSelfAdjoint_generator.dense_domain
  have hmain : ∀ (t : ℝ), ∀ ψ ∈ G.generator.domain, G.U t ψ = G'.U t ψ := by
    intro t ψ hψ
    -- The norm of `f s = U(s)ψ - U'(s)ψ` is constant.
    set f : ℝ → H := fun s => G.U s ψ - G'.U s ψ with hf
    have key : ∀ s, HasDerivAt (fun s => ⟪f s, f s⟫_ℂ) 0 s := by
      intro s
      have hψ' : ψ ∈ G'.generator.domain := h ▸ hψ
      obtain ⟨hm, hK⟩ := G.generator_apply ⟨ψ, hψ⟩ s
      obtain ⟨hm', hK'⟩ := G'.generator_apply ⟨ψ, hψ'⟩ s
      have h1 := G.hasDerivAt ⟨ψ, hψ⟩ s
      have h2 := G'.hasDerivAt ⟨ψ, hψ'⟩ s
      rw [map_smul, ← hK] at h1
      rw [map_smul, ← hK'] at h2
      have hle : ∀ (x : G'.generator.domain),
          ∃ hx : (x : H) ∈ G.generator.domain, G.generator ⟨x, hx⟩ = G'.generator x := by
        rw [h]
        exact fun x => ⟨x.2, rfl⟩
      obtain ⟨hm'', hK''⟩ := hle ⟨_, hm'⟩
      rw [← hK''] at h2
      have hd := h1.sub h2
      rw [← smul_sub, ← LinearPMap.map_sub] at hd
      have h3 := hd.inner ℂ hd
      refine h3.congr_deriv ?_
      have hsym := G.isFormalAdjoint_generator
        (⟨G.U s ψ, hm⟩ - ⟨G'.U s ψ, hm''⟩) (⟨G.U s ψ, hm⟩ - ⟨G'.U s ψ, hm''⟩)
      simp only [Pi.sub_apply, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I,
        neg_neg]
      change -Complex.I * _ + Complex.I * _ = 0
      rw [show (G.U s ψ - G'.U s ψ)
        = ((⟨G.U s ψ, hm⟩ - ⟨G'.U s ψ, hm''⟩ : G.generator.domain) : H) from rfl, hsym]
      ring
    have hconst := is_const_of_deriv_eq_zero (fun s => (key s).differentiableAt)
      (fun s => (key s).deriv) t 0
    have h0 : f 0 = 0 := by rw [hf]; simp only [zero_apply, sub_self]
    rw [h0, inner_zero_left, inner_self_eq_zero] at hconst
    exact sub_eq_zero.mp hconst
  funext t
  refine LinearIsometryEquiv.ext fun ψ => ?_
  exact congrFun (Continuous.ext_on hdense (G.U t).continuous (G'.U t).continuous
    (hmain t)) ψ

end UnitaryGroup

end PhysicsMath.Mathematics
