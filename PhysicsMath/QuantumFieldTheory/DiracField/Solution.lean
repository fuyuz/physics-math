module

public import PhysicsMath.Mathematics.ConeEnergy
public import PhysicsMath.ParticlePhysics.DiracEquation.Equation
public import PhysicsMath.QuantumFieldTheory.DiracField.Dynamics
public import PhysicsMath.QuantumFieldTheory.FreeField.FourierSolution

/-!
# The Cauchy problem of the Dirac equation and its finite speed of propagation

`u(τ, x) = ∫ e^{2πiξ·x} e^{-ih(ξ)τ} ĝ(ξ) dξ` solves `i ∂ₜu = (-i α·∇ + β M) u` with `u = g` at
`τ = 0`. For every solution the density `|u|²` and the flux `u† αᵢ u` satisfy a continuity
equation, and the flux is not larger than the density. So the solution vanishes in the cone over a
ball on which its initial data vanish: nothing moves faster than light.

## Physical assumptions
- The free Dirac equation with the matrices `α`, `β`.

## Main definitions
- `SolvesDiracSpace α β M u`: `u` is a `C¹` solution of `i ∂ₜu = (-i α·∇ + β M) u`
- `diracSolution α β M g`: the solution with the initial data `g`

## Main results
- `solvesDiracSpace_diracSolution`, `diracSolution_zero`
- `SolvesDiracSpace.solvesDirac`: it solves `i γ^μ ∂_μ ψ = M ψ` of the Dirac theory
- `SolvesDiracSpace.eq_zero_of_cone`: **finite speed of propagation**
- `diracSolution_eq_zero_of_spacelike`

## Not covered
External fields.

## References
- P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. Lond. A **117**, 610 (1928)
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Matrix SchwartzMap FourierTransform
open PhysicsMath.Mathematics PhysicsMath.ParticlePhysics.DiracEquation
open PhysicsMath.QuantumFieldTheory.FreeField PhysicsMath.SpaceTime.Minkowski
open scoped InnerProductSpace ComplexConjugate Real ContDiff Distributions

namespace PhysicsMath.QuantumFieldTheory.DiracField

variable {m : Type} [Fintype m] [DecidableEq m]
  {α : Fin 3 → Matrix m m ℂ} {β : Matrix m m ℂ} {M : ℝ}

/-- A continuously differentiable solution of the **Dirac equation**
`i ∂ₜu = -i ∑ αᵢ ∂ᵢu + β M u`. -/
structure SolvesDiracSpace (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M : ℝ)
    (u : ℝ → Space 3 → Spinor m) : Prop where
  /-- The solution is `C¹` in time and space. -/
  contDiff : ContDiff ℝ 1 fun p : ℝ × Space 3 => u p.1 p.2
  /-- The equation. -/
  equation : ∀ t x, Complex.I • fderiv ℝ (fun p : ℝ × Space 3 => u p.1 p.2) (t, x) (1, 0)
    = -Complex.I • ∑ i, toEuclideanCLM (𝕜 := ℂ) (α i)
        (fderiv ℝ (fun p : ℝ × Space 3 => u p.1 p.2) (t, x) (0, unitVec i))
      + (M : ℂ) • toEuclideanCLM (𝕜 := ℂ) β (u t x)

/-! ### Relation to the covariant form -/

/-- The position of the event `x` with the components `x^μ`. -/
def spaceOf : FourVector →L[ℝ] Space 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
    ∘L ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

/-- The components of a solution as a spinor field on Minkowski space. -/
def spinorField (u : ℝ → Space 3 → Spinor m) : SpinorField m :=
  fun x => (u (x 0) (spaceOf x)).ofLp

/-- **The Dirac equation in covariant form**: the spinor field of a solution solves
`i γ^μ ∂_μ ψ = M ψ` with `γ⁰ = β`, `γⁱ = β αᵢ`. -/
theorem SolvesDiracSpace.solvesDirac (h : IsHermitianDirac α β)
    {u : ℝ → Space 3 → Spinor m} (hu : SolvesDiracSpace α β M u) :
    SolvesDirac (gammaOf α β) M 0 0 (spinorField u) := by
  set U : ℝ × Space 3 → Spinor m := fun p => u p.1 p.2 with hU
  set c : FourVector →L[ℝ] ℝ × Space 3 :=
    (ContinuousLinearMap.proj 0).prod spaceOf with hc
  set e : Spinor m →L[ℝ] (m → ℂ) :=
    ((EuclideanSpace.equiv m ℂ).toContinuousLinearMap).restrictScalars ℝ with he
  have hd : ∀ x, HasFDerivAt (spinorField u) (e ∘L fderiv ℝ U (c x) ∘L c) x := by
    intro x
    exact e.hasFDerivAt.comp x
      (((hu.contDiff.differentiable one_ne_zero (c x)).hasFDerivAt).comp x c.hasFDerivAt)
  refine ⟨fun x => (hd x).differentiableAt, fun x => ?_⟩
  have h0 : c (Pi.single 0 1) = (1, 0) := by
    refine Prod.ext (by simp [hc]) (PiLp.ext fun i => ?_)
    change (Pi.single 0 1 : FourVector) i.succ = 0
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
  have hs : ∀ i : Fin 3, c (Pi.single i.succ 1) = (0, unitVec i) := by
    intro i
    refine Prod.ext ?_ (PiLp.ext fun j => ?_)
    · change (Pi.single i.succ 1 : FourVector) 0 = 0
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm]
    · change (Pi.single i.succ 1 : FourVector) j.succ = (unitVec i) j
      simp [Pi.single_apply, Fin.succ_inj]
  have hp : ∀ μ, partialDeriv μ (spinorField u) x
      = (fderiv ℝ U (c x) (c (Pi.single μ 1))).ofLp := by
    intro μ
    rw [partialDeriv, (hd x).fderiv]
    rfl
  have heq := congrArg (fun v : Spinor m => v.ofLp) (hu.equation (x 0) (spaceOf x))
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sum, ofLp_toEuclideanCLM] at heq
  have hcx : c x = (x 0, spaceOf x) := rfl
  have hux : spinorField u x = (u (x 0) (spaceOf x)).ofLp := rfl
  have hbb : β * β = 1 := h.beta_mul_self
  have h1 := congrArg (β *ᵥ ·) heq
  simp only [mulVec_smul, mulVec_add, mulVec_sum, mulVec_mulVec, hbb, one_mulVec] at h1
  rw [diracResidual, sub_eq_zero]
  simp only [covD_zero, hp]
  rw [Fin.sum_univ_succ, h0]
  simp only [hs, gammaOf, Fin.cons_zero, Fin.cons_succ, hcx, hux]
  rw [smul_add, h1]
  simp only [neg_smul]
  abel

/-! ### Finite speed of propagation -/

/-- `‖∑ nᵢ αᵢ v‖ ≤ ‖v‖` for `|n| ≤ 1`, so the flux is not larger than the density. -/
theorem flux_le (h : IsHermitianDirac α β) (v : Spinor m) (n : Fin 3 → ℝ)
    (hn : ∑ i, n i ^ 2 ≤ 1) :
    0 ≤ (⟪v, v⟫_ℂ).re + ∑ i, n i * (⟪v, toEuclideanCLM (𝕜 := ℂ) (α i) v⟫_ℂ).re := by
  set A : Spinor m →L[ℂ] Spinor m :=
    toEuclideanCLM (𝕜 := ℂ) (diracMatrix α β 0 n) with hA
  have hAsum : A v = ∑ i, (n i : ℂ) • toEuclideanCLM (𝕜 := ℂ) (α i) v := by
    simp only [hA, diracMatrix, Complex.ofReal_zero, zero_smul, add_zero, map_sum, map_smul,
      _root_.sum_apply, _root_.smul_apply]
  have hstar : star A = A := by
    rw [hA, ← map_star, star_eq_conjTranspose]
    congr 1
    simp only [diracMatrix, conjTranspose_add, conjTranspose_sum, conjTranspose_smul,
      (h.alpha_hermitian _).eq, h.beta_hermitian.eq, ← starRingEnd_apply, Complex.conj_ofReal]
  have hsq : A * A = ((∑ i, n i ^ 2 : ℝ) : ℂ) • 1 := by
    rw [hA, ← map_mul, h.sq_diracMatrix, map_smul, map_one, zero_pow two_ne_zero, add_zero]
  have hnorm : ‖A v‖ ≤ ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h1 : ⟪A v, A v⟫_ℂ = ((∑ i, n i ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hstar, ← mul_apply_eq_comp, hsq, _root_.smul_apply, one_apply_eq_self, inner_smul_right]
    have h2 : ‖A v‖ ^ 2 = (∑ i, n i ^ 2) * ‖v‖ ^ 2 := by
      rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, h1, RCLike.re_to_complex,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
    rw [h2]
    exact mul_le_of_le_one_left (sq_nonneg _) hn
  have h3 : (⟪v, A v⟫_ℂ).re = ∑ i, n i * (⟪v, toEuclideanCLM (𝕜 := ℂ) (α i) v⟫_ℂ).re := by
    simp only [hAsum, inner_sum, inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul]
  have h4 : ‖⟪v, A v⟫_ℂ‖ ≤ ‖v‖ ^ 2 :=
    (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq (sq _).symm)
  have h5 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, RCLike.re_to_complex]
  rw [← h3, h5]
  have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h4)).1
  linarith

/-- Hermitian Dirac matrices stay Hermitian Dirac matrices if their signs are changed. -/
theorem IsHermitianDirac.neg (h : IsHermitianDirac α β) : IsHermitianDirac (-α) (-β) where
  alpha_mul_self i := by rw [Pi.neg_apply, neg_mul_neg, h.alpha_mul_self]
  beta_mul_self := by rw [neg_mul_neg, h.beta_mul_self]
  alpha_anticomm i j hij := by
    simp only [Pi.neg_apply, neg_mul_neg, h.alpha_anticomm i j hij]
  alpha_beta_anticomm i := by
    simp only [Pi.neg_apply, neg_mul_neg, h.alpha_beta_anticomm i]
  alpha_hermitian i := (h.alpha_hermitian i).neg
  beta_hermitian := h.beta_hermitian.neg

/-- **Time reversal**: `u(-t, x)` solves the equation with the matrices `-αᵢ`, `-β`. -/
theorem SolvesDiracSpace.neg_time {u : ℝ → Space 3 → Spinor m}
    (hu : SolvesDiracSpace α β M u) : SolvesDiracSpace (-α) (-β) M fun t x => u (-t) x := by
  set L : ℝ × Space 3 →L[ℝ] ℝ × Space 3 :=
    (-ContinuousLinearMap.fst ℝ ℝ (Space 3)).prod (ContinuousLinearMap.snd ℝ ℝ (Space 3))
    with hL
  have hD : ∀ (p v : ℝ × Space 3),
      fderiv ℝ (fun p : ℝ × Space 3 => u (-p.1) p.2) p v
        = fderiv ℝ (fun p : ℝ × Space 3 => u p.1 p.2) (L p) (L v) := fun p v =>
    DFunLike.congr_fun ((hu.contDiff.differentiable one_ne_zero (L p)).hasFDerivAt.comp p
      L.hasFDerivAt).fderiv v
  refine ⟨hu.contDiff.comp L.contDiff, fun t x => ?_⟩
  have hLt : L (1, 0) = -(1, 0) := by
    refine Prod.ext ?_ ?_ <;> simp [hL]
  have hLx : ∀ i : Fin 3, L (0, unitVec i) = (0, unitVec i) := by
    intro i
    refine Prod.ext ?_ ?_ <;> simp [hL]
  have h1 := hu.equation (-t) x
  have hLp : L (t, x) = (-t, x) := rfl
  simp only [hD, hLp, hLt, hLx, map_neg, Pi.neg_apply, _root_.neg_apply, Finset.sum_neg_distrib,
    smul_neg]
  change -(Complex.I • fderiv ℝ (fun p : ℝ × Space 3 => u p.1 p.2) (-t, x) (1, 0)) = _
  rw [h1, neg_add, neg_smul, neg_neg]

/-- Finite speed of propagation, forward in time. -/
private theorem SolvesDiracSpace.eq_zero_of_cone_of_nonneg (h : IsHermitianDirac α β)
    {u : ℝ → Space 3 → Spinor m} (hu : SolvesDiracSpace α β M u) {x₀ x : Space 3} {R s : ℝ}
    (h0 : ∀ y, ‖y - x₀‖ < R → u 0 y = 0) (hs : 0 ≤ s) (hsx : s + ‖x - x₀‖ < R) : u s x = 0 := by
  set V : ℝ × Space 3 → Spinor m := fun p => u p.1 p.2 with hV
  have hVc : ContDiff ℝ 1 V := hu.contDiff
  set A : Fin 3 → Spinor m →L[ℂ] Spinor m := fun i => toEuclideanCLM (𝕜 := ℂ) (α i) with hA
  have hAsym : ∀ i (v w : Spinor m), ⟪A i v, w⟫_ℂ = ⟪v, A i w⟫_ℂ := by
    intro i v w
    have hs : star (A i) = A i := by
      rw [hA, ← map_star, star_eq_conjTranspose, (h.alpha_hermitian i).eq]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hs]
  set e : ℝ × Space 3 → ℝ := fun p => (⟪V p, V p⟫_ℂ).re with he
  set S : Fin 3 → ℝ × Space 3 → ℝ := fun i p => (⟪V p, A i (V p)⟫_ℂ).re with hS
  have hec : ContDiff ℝ 1 e :=
    Complex.reCLM.contDiff.comp (hVc.inner ℂ hVc)
  have hSc : ∀ i, ContDiff ℝ 1 (S i) := fun i =>
    Complex.reCLM.contDiff.comp (hVc.inner ℂ (((A i).restrictScalars ℝ).contDiff.comp hVc))
  have h1 : e (s, x) = 0 := by
    refine eq_zero_of_cone_of_conservation (EuclideanSpace.basisFun (Fin 3) ℝ) hec hSc
      (fun p n hn => ?_) (x₀ := x₀) (x := x) (R := R) (t := s) (fun q y _ _ => ?_)
      (fun y hy => ?_) hs hsx
    · exact flux_le h (V p) n hn
    · -- the continuity equation
      set D := fderiv ℝ V (q, y) with hD
      have hline : ∀ v : ℝ × Space 3,
          HasDerivAt (fun r : ℝ => V ((q, y) + r • v)) (D v) 0 := fun v =>
        (hVc.differentiable one_ne_zero (q, y)).hasFDerivAt.hasLineDerivAt v
      have hfd : ∀ (f : ℝ × Space 3 → ℝ), ContDiff ℝ 1 f → ∀ v d,
          HasDerivAt (fun r : ℝ => f ((q, y) + r • v)) d 0 → fderiv ℝ f (q, y) v = d :=
        fun f hf v d hd =>
          ((hf.differentiable one_ne_zero (q, y)).hasFDerivAt.hasLineDerivAt v).unique hd
      have h0' : (q, y) + (0 : ℝ) • (0 : ℝ × Space 3) = (q, y) := by simp
      have hde : ∀ v, fderiv ℝ e (q, y) v = 2 * (⟪V (q, y), D v⟫_ℂ).re := by
        intro v
        refine hfd e hec v _ ?_
        have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hline v).inner ℂ (hline v))
        refine h2.congr_deriv ?_
        rw [zero_smul, add_zero, Complex.reCLM_apply, Complex.add_re,
          ← inner_conj_symm (D v), Complex.conj_re, two_mul]
      have hdS : ∀ i v, fderiv ℝ (S i) (q, y) v
          = 2 * (⟪V (q, y), A i (D v)⟫_ℂ).re := by
        intro i v
        refine hfd (S i) (hSc i) v _ ?_
        set w := V (q, y) with hw
        have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hline v).inner ℂ
            (((A i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline v)))
        refine h2.congr_deriv ?_
        simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', zero_smul,
          add_zero, Complex.reCLM_apply, Complex.add_re]
        have e1 : (⟪D v, A i w⟫_ℂ).re = (⟪w, A i (D v)⟫_ℂ).re := by
          rw [← inner_conj_symm (D v), Complex.conj_re, hAsym]
        rw [two_mul]
        exact congrArg _ e1
      set w := V (q, y) with hw
      set dt := D (1, 0) with hdt
      set dx := fun i => D (0, unitVec i) with hdx
      have heq : dt = -∑ i, A i (dx i) - (Complex.I * M) • toEuclideanCLM (𝕜 := ℂ) β w := by
        have h2 := congrArg (fun z : Spinor m => -Complex.I • z) (hu.equation q y)
        have h3 : -Complex.I * Complex.I = 1 := by
          rw [neg_mul, Complex.I_mul_I, neg_neg]
        have h4 : -Complex.I * -Complex.I = -1 := by
          rw [neg_mul_neg, Complex.I_mul_I]
        simp only [smul_add, smul_smul, h3, h4, one_smul, neg_one_smul] at h2
        rw [neg_mul, neg_smul, ← sub_eq_add_neg] at h2
        exact h2
      have hβ : (⟪w, (Complex.I * M) • toEuclideanCLM (𝕜 := ℂ) β w⟫_ℂ).re = 0 := by
        set B := toEuclideanCLM (𝕜 := ℂ) β with hB
        have hs : star B = B := by
          rw [hB, ← map_star, star_eq_conjTranspose, h.beta_hermitian.eq]
        have h2 : conj ⟪w, B w⟫_ℂ = ⟪w, B w⟫_ℂ := by
          rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, hs]
        have h3 : (⟪w, B w⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.1 h2
        rw [inner_smul_right, mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul, h3, mul_zero,
          neg_zero]
      have hsum : ∑ i, fderiv ℝ (S i) (q, y) (0, EuclideanSpace.basisFun (Fin 3) ℝ i)
          = 2 * (⟪w, ∑ i, A i (dx i)⟫_ℂ).re := by
        rw [inner_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [EuclideanSpace.basisFun_apply, hdS]
      rw [hde, hsum, ← hdt, heq, inner_sub_right, inner_neg_right, Complex.sub_re,
        Complex.neg_re, hβ]
      ring
    · have h2 : V (0, y) = 0 := h0 y hy
      simp only [he, h2, inner_zero_left, Complex.zero_re]
  have h3 : ‖V (s, x)‖ ^ 2 = 0 := by
    rw [@norm_sq_eq_re_inner ℂ]
    exact h1
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)

/-- **Finite speed of propagation**: a solution whose initial data vanish on the ball of radius
`R` around `x₀` vanishes at `(t, x)` if `|t| + |x - x₀| < R`. -/
theorem SolvesDiracSpace.eq_zero_of_cone (h : IsHermitianDirac α β)
    {u : ℝ → Space 3 → Spinor m} (hu : SolvesDiracSpace α β M u) {x₀ x : Space 3} {R t : ℝ}
    (h0 : ∀ y, ‖y - x₀‖ < R → u 0 y = 0) (hx : |t| + ‖x - x₀‖ < R) : u t x = 0 := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hx
    exact hu.eq_zero_of_cone_of_nonneg h h0 ht hx
  · rw [abs_of_nonpos ht] at hx
    simpa using hu.neg_time.eq_zero_of_cone_of_nonneg h.neg (x := x) (x₀ := x₀) (R := R)
      (fun y hy => by simpa using h0 y hy) (neg_nonneg.2 ht) hx

/-! ### The solution with given initial data -/

/-- The solution `u(τ, x) = ∫ e^{2πiξ·x} e^{-ih(ξ)τ} ĝ(ξ) dξ` with the initial data `g`. -/
def diracSolution (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M : ℝ) (g : SpinorTest m)
    (t : ℝ) (x : Space 3) : Spinor m :=
  ∫ ξ, (𝐞 ⟪ξ, x⟫_ℝ : ℂ) • evolution α β M (-t) ξ (𝓕 (spinorSchwartz g) ξ)

omit [DecidableEq m] in
/-- The plane waves `e^{2πiξ·x ∓ iω t}` with the amplitude `A(ξ) ĝ(ξ)`. -/
theorem hasIntegrableMoments_dirac (hM : 0 < M) {σ : ℝ} (hσ : |σ| = 1) (g : SpinorTest m)
    {A : Space 3 → Spinor m →L[ℂ] Spinor m} (hA : IsBddContinuous A) :
    HasIntegrableMoments volume (waveCovector M σ)
      fun ξ => A ξ (𝓕 (spinorSchwartz g) ξ) := by
  obtain ⟨C, hC⟩ := hA.bounded
  exact hasIntegrableMoments_waveCovector hM hσ
    (hA.continuous.clm_apply (𝓕 (spinorSchwartz g)).continuous) (𝓕 (spinorSchwartz g))
    fun ξ => (A ξ).le_of_opNorm_le (hC ξ) _

/-- **The solution solves the Dirac equation.** -/
theorem solvesDiracSpace_diracSolution (h : IsHermitianDirac α β) (hM : 0 < M)
    (g : SpinorTest m) : SolvesDiracSpace α β M (diracSolution α β M g) := by
  have hP := isBddContinuous_energyProj h hM
  have hQ := isBddContinuous_one_sub_energyProj h hM
  set G := 𝓕 (spinorSchwartz g) with hG
  set c₁ : Space 3 → Spinor m := fun ξ => energyProj α β M ξ (G ξ) with hc₁
  set c₂ : Space 3 → Spinor m := fun ξ => (1 - energyProj α β M ξ) (G ξ) with hc₂
  have h1 : HasIntegrableMoments volume (waveCovector M (-1)) c₁ :=
    hasIntegrableMoments_dirac hM (by rw [abs_neg, abs_one]) g hP
  have h2 : HasIntegrableMoments volume (waveCovector M 1) c₂ :=
    hasIntegrableMoments_dirac hM abs_one g hQ
  have hphase : ∀ (σ t : ℝ) (x ξ : Space 3),
      Complex.exp (((waveCovector M σ ξ (t, x) : ℝ) : ℂ) * Complex.I)
        = (𝐞 ⟪ξ, x⟫_ℝ : ℂ) * freqPhase M (σ * t) ξ := by
    intro σ t x ξ
    rw [Real.fourierChar_apply, freqPhase, ← Complex.exp_add, waveCovector_apply]
    congr 1
    push_cast
    ring
  have hsol : (fun p : ℝ × Space 3 => diracSolution α β M g p.1 p.2)
      = fun p => phaseIntegral volume (waveCovector M (-1)) c₁ p
        + phaseIntegral volume (waveCovector M 1) c₂ p := by
    funext p
    rw [diracSolution, phaseIntegral, phaseIntegral,
      ← integral_add (h1.integrable p) (h2.integrable p)]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    obtain ⟨t, x⟩ := p
    simp only [hphase, neg_one_mul, one_mul, evolution, neg_neg, _root_.add_apply,
      _root_.smul_apply, smul_add, smul_smul, hc₁, hc₂, hG]
  have hc : ∀ n : ℕ, ContDiff ℝ n fun p : ℝ × Space 3 => diracSolution α β M g p.1 p.2 := by
    intro n
    rw [hsol]
    exact (contDiff_phaseIntegral h1 n).add (contDiff_phaseIntegral h2 n)
  refine ⟨by exact_mod_cast hc 1, fun t x => ?_⟩
  -- the derivatives
  have hd : ∀ v : ℝ × Space 3,
      fderiv ℝ (fun p : ℝ × Space 3 => diracSolution α β M g p.1 p.2) (t, x) v
        = phaseIntegral volume (waveCovector M (-1))
            (fun ξ => (((waveCovector M (-1) ξ v : ℝ) : ℂ) * Complex.I) • c₁ ξ) (t, x)
          + phaseIntegral volume (waveCovector M 1)
            (fun ξ => (((waveCovector M 1 ξ v : ℝ) : ℂ) * Complex.I) • c₂ ξ) (t, x) := by
    intro v
    have h3 := ((hc 1).differentiable (by simp) (t, x)).hasFDerivAt.hasLineDerivAt v
    have h4 := (hasDerivAt_phaseIntegral_line h1 (t, x) v 0).add
      (hasDerivAt_phaseIntegral_line h2 (t, x) v 0)
    rw [zero_smul, add_zero] at h4
    refine h3.unique (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
    exact congrFun hsol _
  have hu : diracSolution α β M g t x = phaseIntegral volume (waveCovector M (-1)) c₁ (t, x)
      + phaseIntegral volume (waveCovector M 1) c₂ (t, x) := congrFun hsol (t, x)
  -- the equation for each of the two signs of the frequency
  have key : ∀ (σ : ℝ) (c : Space 3 → Spinor m),
      HasIntegrableMoments volume (waveCovector M σ) c →
      (∀ ξ, hamil α β M ξ (c ξ) = (-(σ * freq M ξ) : ℂ) • c ξ) →
      Complex.I • phaseIntegral volume (waveCovector M σ)
          (fun ξ => (((waveCovector M σ ξ (1, 0) : ℝ) : ℂ) * Complex.I) • c ξ) (t, x)
        = -Complex.I • ∑ i, toEuclideanCLM (𝕜 := ℂ) (α i) (phaseIntegral volume
              (waveCovector M σ) (fun ξ =>
                (((waveCovector M σ ξ (0, unitVec i) : ℝ) : ℂ) * Complex.I) • c ξ) (t, x))
          + (M : ℂ) • toEuclideanCLM (𝕜 := ℂ) β
            (phaseIntegral volume (waveCovector M σ) c (t, x)) := by
    intro σ c hc hh
    have hi : ∀ i, Integrable fun ξ => toEuclideanCLM (𝕜 := ℂ) (α i)
        (Complex.exp (((waveCovector M σ ξ (t, x) : ℝ) : ℂ) * Complex.I)
          • (((waveCovector M σ ξ (0, unitVec i) : ℝ) : ℂ) * Complex.I) • c ξ) := fun i =>
      ContinuousLinearMap.integrable_comp _ ((hc.lineDeriv (0, unitVec i)).integrable (t, x))
    have hs : Integrable fun ξ => -Complex.I • ∑ i, toEuclideanCLM (𝕜 := ℂ) (α i)
        (Complex.exp (((waveCovector M σ ξ (t, x) : ℝ) : ℂ) * Complex.I)
          • (((waveCovector M σ ξ (0, unitVec i) : ℝ) : ℂ) * Complex.I) • c ξ) :=
      (integrable_finsetSum _ fun i _ => hi i).smul (-Complex.I)
    have hb : Integrable fun ξ => (M : ℂ) • toEuclideanCLM (𝕜 := ℂ) β
        (Complex.exp (((waveCovector M σ ξ (t, x) : ℝ) : ℂ) * Complex.I) • c ξ) :=
      (ContinuousLinearMap.integrable_comp _ (hc.integrable (t, x))).smul (M : ℂ)
    simp only [phaseIntegral]
    rw [Finset.sum_congr rfl fun i _ => ((toEuclideanCLM (𝕜 := ℂ) (α i)).integral_comp_comm
        ((hc.lineDeriv (0, unitVec i)).integrable (t, x))).symm,
      ← (toEuclideanCLM (𝕜 := ℂ) β).integral_comp_comm (hc.integrable (t, x)),
      ← integral_finsetSum _ fun i _ => hi i, ← integral_smul, ← integral_smul,
      ← integral_smul, ← integral_add hs hb]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    beta_reduce
    have h6 := hh ξ
    rw [hamil_eq_sum, _root_.add_apply, _root_.sum_apply, _root_.smul_apply] at h6
    simp only [_root_.smul_apply] at h6
    have ht : waveCovector M σ ξ (1, 0) = σ * freq M ξ := by
      rw [waveCovector_apply, inner_zero_right, mul_zero, add_zero, mul_one]
    have hx : ∀ i, waveCovector M σ ξ (0, unitVec i) = 2 * π * ξ i := by
      intro i
      rw [waveCovector_apply, mul_zero, zero_add]
      simp [EuclideanSpace.inner_single_right]
    set z := Complex.exp (((waveCovector M σ ξ (t, x) : ℝ) : ℂ) * Complex.I) with hz
    have h7 : ∑ i, toEuclideanCLM (𝕜 := ℂ) (α i)
          (z • (((waveCovector M σ ξ (0, unitVec i) : ℝ) : ℂ) * Complex.I) • c ξ)
        = (z * Complex.I)
          • ∑ i, ((2 * π * ξ i : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ) (α i) (c ξ) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx, map_smul, map_smul, smul_smul, smul_smul]
      congr 1
      ring
    have h8 : -Complex.I * (z * Complex.I) = z := by
      linear_combination (-z) * Complex.I_mul_I
    have h9 : Complex.I * z * (((σ * freq M ξ : ℝ) : ℂ) * Complex.I)
        = z * (-((σ : ℂ) * (freq M ξ : ℂ))) := by
      push_cast
      linear_combination (z * σ * freq M ξ) * Complex.I_mul_I
    rw [h7, smul_smul (-Complex.I), h8, map_smul, smul_comm (M : ℂ) z, ← smul_add, h6, ht,
      smul_smul, smul_smul, smul_smul, h9]
  have hk1 := key (-1) c₁ h1 fun ξ => by
    rw [hc₁, ← mul_apply_eq_comp, hamil_mul_energyProj h hM, _root_.smul_apply,
      Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_neg]
  have hk2 := key 1 c₂ h2 fun ξ => by
    rw [hc₂, ← mul_apply_eq_comp, hamil_mul_one_sub_energyProj h hM, _root_.smul_apply,
      Complex.ofReal_one, one_mul]
  simp only [hd, hu, map_add, smul_add, Finset.sum_add_distrib]
  rw [hk1, hk2]
  abel

/-- At `t = 0` the solution is `g`. -/
theorem diracSolution_zero (g : SpinorTest m) (x : Space 3) : diracSolution α β M g 0 x = g x := by
  have h1 : 𝓕⁻ (𝓕 (spinorSchwartz g)) = spinorSchwartz g :=
    FourierTransform.fourierInv_fourier_eq _
  have h2 := congrArg (fun f : 𝓢(Space 3, Spinor m) => f x) h1
  simp only [spinorSchwartz_apply] at h2
  rw [← h2, diracSolution, fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [neg_zero, evolution_zero, one_apply_eq_self, Circle.smul_def]

/-- The solution vanishes at the points that are spacelike to the support of its initial data. -/
theorem diracSolution_eq_zero_of_spacelike (h : IsHermitianDirac α β) (hM : 0 < M)
    (g : SpinorTest m) {t : ℝ} {x : Space 3} (hs : ∀ y ∈ tsupport g, |t| < ‖x - y‖) :
    diracSolution α β M g t x = 0 := by
  obtain ⟨R, hR, hR0⟩ := exists_lt_forall_ball_eq_zero g.hasCompactSupport hs
  exact (solvesDiracSpace_diracSolution h hM g).eq_zero_of_cone h (x₀ := x) (R := R)
    (fun y hy => by rw [diracSolution_zero, hR0 y hy]) (by rwa [sub_self, norm_zero, add_zero])

end PhysicsMath.QuantumFieldTheory.DiracField
