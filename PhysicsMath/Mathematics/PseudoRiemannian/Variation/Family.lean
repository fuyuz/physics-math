module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import PhysicsMath.Mathematics.PseudoRiemannian.Calculus

/-!
# Fields that depend smoothly on a parameter

What the first variation of a metric uses: a family `f ε x` of functions that is smooth in `(ε, x)`,
the fact that `∂/∂ε` commutes with `∂_c`, and the derivatives of the determinant and of the inverse
of a matrix along a curve. Pure analysis; no physical assumption is used.

## Main results
- `contDiffAt_partialDeriv_family`: `(ε, x) ↦ ∂_c f ε x` is smooth
- `hasDerivAt_partialDeriv_family`: `∂_ε ∂_c f = ∂_c ∂_ε f`
- `hasDerivAt_det`: **Jacobi's formula** `d(det M) = det M · tr(M⁻¹ dM)`
- `HasEntryDerivAt.inv`: `d(M⁻¹) = -M⁻¹ (dM) M⁻¹`
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter

namespace PhysicsMath.Mathematics.PseudoRiemannian

/-! ### Determinant and inverse of a smooth matrix field -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ} {x : E} {n : ℕ∞ω}
  {M : E → Matrix (Fin p) (Fin p) ℝ}

/-- The determinant of a smooth matrix field on a normed space is smooth. -/
theorem contDiffAt_det_of_entries (hM : ∀ a b, ContDiffAt ℝ n (fun y => M y a b) x) :
    ContDiffAt ℝ n (fun y => (M y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_prod fun k _ => hM (σ k) k)

/-- The inverse of a smooth matrix field on a normed space is smooth where the determinant does not
vanish. -/
theorem contDiffAt_inv_of_entries (hM : ∀ a b, ContDiffAt ℝ n (fun y => M y a b) x)
    (h : (M x).det ≠ 0) (a b : Fin p) : ContDiffAt ℝ n (fun y => (M y)⁻¹ a b) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  refine ((contDiffAt_det_of_entries hM).inv h).mul ?_
  simp only [Matrix.adjugate_apply]
  refine contDiffAt_det_of_entries fun k l => ?_
  simp only [Matrix.updateRow_apply]
  by_cases hk : k = b
  · simp only [hk, ite_true]; exact contDiffAt_const
  · simp only [hk, ite_false]; exact hM k l

end Smooth

/-! ### Derivatives of matrices along a curve -/

/-- `M'` is the derivative of the matrix-valued curve `M` at `t`, entry by entry. -/
def HasEntryDerivAt {p q : ℕ} (M : ℝ → Matrix (Fin p) (Fin q) ℝ)
    (M' : Matrix (Fin p) (Fin q) ℝ) (t : ℝ) : Prop :=
  ∀ a b, HasDerivAt (fun s => M s a b) (M' a b) t

namespace HasEntryDerivAt

variable {p q r : ℕ} {t : ℝ} {M N : ℝ → Matrix (Fin p) (Fin q) ℝ}
  {M' N' : Matrix (Fin p) (Fin q) ℝ}

theorem const (A : Matrix (Fin p) (Fin q) ℝ) : HasEntryDerivAt (fun _ => A) 0 t :=
  fun _ _ => hasDerivAt_const _ _

theorem add (hM : HasEntryDerivAt M M' t) (hN : HasEntryDerivAt N N' t) :
    HasEntryDerivAt (fun s => M s + N s) (M' + N') t := fun a b => (hM a b).add (hN a b)

theorem sub (hM : HasEntryDerivAt M M' t) (hN : HasEntryDerivAt N N' t) :
    HasEntryDerivAt (fun s => M s - N s) (M' - N') t := fun a b => (hM a b).sub (hN a b)

theorem mul {N : ℝ → Matrix (Fin q) (Fin r) ℝ} {N' : Matrix (Fin q) (Fin r) ℝ}
    (hM : HasEntryDerivAt M M' t) (hN : HasEntryDerivAt N N' t) :
    HasEntryDerivAt (fun s => M s * N s) (M' * N t + M t * N') t := fun a b => by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hM a k).mul (hN k b)

theorem congr_of_eventuallyEq (hM : HasEntryDerivAt M M' t) (h : N =ᶠ[𝓝 t] M) :
    HasEntryDerivAt N M' t := fun a b =>
  (hM a b).congr_of_eventuallyEq (h.fun_comp fun A => A a b)

theorem unique (hM : HasEntryDerivAt M M' t) (hN : HasEntryDerivAt M N' t) : M' = N' := by
  ext a b
  exact (hM a b).unique (hN a b)

theorem trace {M : ℝ → Matrix (Fin p) (Fin p) ℝ} {M' : Matrix (Fin p) (Fin p) ℝ}
    (hM : HasEntryDerivAt M M' t) : HasDerivAt (fun s => (M s).trace) M'.trace t :=
  HasDerivAt.fun_sum fun k _ => hM k k

/-- `d(M⁻¹) = -M⁻¹ (dM) M⁻¹`, for an invertible matrix whose inverse is differentiable. -/
theorem inv {M : ℝ → Matrix (Fin p) (Fin p) ℝ} {M' : Matrix (Fin p) (Fin p) ℝ}
    (hM : HasEntryDerivAt M M' t) (h : (M t).det ≠ 0)
    (hi : ∀ a b, DifferentiableAt ℝ (fun s => (M s)⁻¹ a b) t) :
    HasEntryDerivAt (fun s => (M s)⁻¹) (-((M t)⁻¹ * M' * (M t)⁻¹)) t := by
  set N' : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun a b => deriv (fun s => (M s)⁻¹ a b) t
  have hN : HasEntryDerivAt (fun s => (M s)⁻¹) N' t := fun a b => (hi a b).hasDerivAt
  have hdet : ∀ᶠ s in 𝓝 t, (M s).det ≠ 0 := by
    have hc : ContinuousAt (fun s => (M s).det) t := by
      simp only [Matrix.det_apply']
      exact tendsto_finsetSum _ fun σ _ =>
        (tendsto_finsetProd _ fun k _ => (hM (σ k) k).continuousAt).const_mul _
    exact hc.eventually_ne h
  have h1 : HasEntryDerivAt (fun s => M s * (M s)⁻¹) 0 t :=
    (const (1 : Matrix (Fin p) (Fin p) ℝ)).congr_of_eventuallyEq
      (hdet.mono fun s hs => Matrix.mul_nonsing_inv _ hs.isUnit)
  have h2 := (hM.mul hN).unique h1
  have h3 := congrArg ((M t)⁻¹ * ·) (eq_neg_of_add_eq_zero_right h2)
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h.isUnit, Matrix.one_mul,
    Matrix.mul_neg] at h3
  rwa [h3] at hN

end HasEntryDerivAt

private theorem hasDerivAt_det_one_add_smul {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    HasDerivAt (fun s : ℝ => (1 + s • A).det) A.trace 0 := by
  have h : (fun s : ℝ => (1 + s • A).det) = fun s => 1 + A.trace * s
      + ((Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)).divX.divX).eval s
        * s ^ 2 := funext fun s => Matrix.det_one_add_smul s A
  rw [h]
  generalize ((Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)).divX.divX) = P
  have h1 : HasDerivAt (fun s : ℝ => 1 + A.trace * s) A.trace 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul A.trace).const_add 1
  have h2 : HasDerivAt (fun s : ℝ => P.eval s * s ^ 2) 0 0 :=
    ((P.hasDerivAt 0).fun_mul (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by simp)
  simpa using h1.fun_add h2

/-- **Jacobi's formula**: `d(det M) = det M · tr(M⁻¹ dM)` for an invertible matrix. -/
theorem hasDerivAt_det {p : ℕ} {t : ℝ} {M : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {M' : Matrix (Fin p) (Fin p) ℝ} (hM : HasEntryDerivAt M M' t) (h : (M t).det ≠ 0) :
    HasDerivAt (fun s => (M s).det) ((M t).det * ((M t)⁻¹ * M').trace) t := by
  set Φ : (Fin p → Fin p → ℝ) → ℝ := fun A => (Matrix.of A).det with hΦdef
  set c₀ : Fin p → Fin p → ℝ := fun a b => M t a b with hc₀
  have hΦ : DifferentiableAt ℝ Φ c₀ :=
    (contDiffAt_det_of_entries (n := 1) (M := fun A : Fin p → Fin p → ℝ => Matrix.of A)
      fun a b => by
        simp only [Matrix.of_apply]
        exact contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_id a) b).differentiableAt one_ne_zero
  have hcurve : ∀ (c : ℝ → Fin p → Fin p → ℝ) (s : ℝ), c s = c₀ →
      (∀ a b, HasDerivAt (fun r => c r a b) (M' a b) s) →
      HasDerivAt (fun r => Φ (c r)) (fderiv ℝ Φ c₀ fun a b => M' a b) s := fun c s hc hd => by
    have hc' : HasDerivAt c (fun a b => M' a b) s :=
      hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => hd a b
    have hf : HasFDerivAt Φ (fderiv ℝ Φ c₀) (c s) := hc ▸ hΦ.hasFDerivAt
    exact hf.comp_hasDerivAt s hc'
  -- the derivative along the straight line, from the expansion of `det (1 + s A)`
  have hline : HasDerivAt (fun s : ℝ => Φ (fun a b => M t a b + s * M' a b))
      ((M t).det * ((M t)⁻¹ * M').trace) 0 := by
    have hfun : (fun s : ℝ => Φ (fun a b => M t a b + s * M' a b))
        = fun s => (M t).det * (1 + s • ((M t)⁻¹ * M')).det := by
      funext s
      have hmat : M t + s • M' = M t * (1 + s • ((M t)⁻¹ * M')) := by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
          Matrix.mul_nonsing_inv_cancel_left _ _ h.isUnit]
      rw [← Matrix.det_mul, ← hmat]
      rfl
    rw [hfun]
    exact (hasDerivAt_det_one_add_smul _).const_mul _
  have h0 := hcurve (fun s a b => M t a b + s * M' a b) 0 (by funext a b; simp [hc₀])
    fun a b => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M' a b)).const_add (M t a b)
  rw [hline.unique h0]
  exact hcurve (fun s a b => M s a b) t rfl hM

/-! ### Families of functions -/

section Family

variable {d : ℕ} {f : ℝ → (Fin d → ℝ) → ℝ} {t : ℝ} {x : Fin d → ℝ} {c : Fin d}

private theorem hasFDerivAt_slice_right {F : ℝ × (Fin d → ℝ) → ℝ}
    (hF : DifferentiableAt ℝ F (t, x)) :
    HasFDerivAt (fun y => F (t, y))
      ((fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) x :=
  hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

private theorem hasDerivAt_slice_left {F : ℝ × (Fin d → ℝ) → ℝ}
    (hF : DifferentiableAt ℝ F (t, x)) :
    HasDerivAt (fun s => F (s, x)) (fderiv ℝ F (t, x) (1, 0)) t :=
  hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private theorem eventually_differentiableAt
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => f p.1 p.2) (t, x)) :
    ∀ᶠ p in 𝓝 (t, x), DifferentiableAt ℝ (fun p : ℝ × (Fin d → ℝ) => f p.1 p.2) p := by
  have h : ContDiffAt ℝ 1 (fun p : ℝ × (Fin d → ℝ) => f p.1 p.2) (t, x) :=
    hf.of_le (WithTop.coe_le_coe.2 le_top)
  exact (h.eventually (by simp)).mono fun p hp => hp.differentiableAt one_ne_zero

/-- A family that is smooth in `(ε, x)` is differentiable in the parameter. -/
theorem hasDerivAt_family
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => f p.1 p.2) (t, x)) :
    HasDerivAt (fun s => f s x) (deriv (fun s => f s x) t) t :=
  (hasDerivAt_slice_left (F := fun p : ℝ × (Fin d → ℝ) => f p.1 p.2)
    (hf.differentiableAt (by simp))).differentiableAt.hasDerivAt

/-- The partial derivatives of a smooth family are smooth in `(ε, x)`. -/
theorem contDiffAt_partialDeriv_family
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => f p.1 p.2) (t, x)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => partialDeriv c (f p.1) p.2) (t, x) := by
  set F : ℝ × (Fin d → ℝ) → ℝ := fun p => f p.1 p.2 with hF
  have h : ContDiffAt ℝ ∞ (fun p => fderiv ℝ F p (0, Pi.single c 1)) (t, x) :=
    (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  refine h.congr_of_eventuallyEq ((eventually_differentiableAt hf).mono fun p hp => ?_)
  change fderiv ℝ (fun y => F (p.1, y)) p.2 (Pi.single c 1) = _
  rw [(hasFDerivAt_slice_right (F := F) (t := p.1) (x := p.2) hp).fderiv]
  rfl

/-- **The derivative with respect to the parameter commutes with `∂_c`**, for a family that is
smooth in `(ε, x)`. -/
theorem hasDerivAt_partialDeriv_family
    (hf : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => f p.1 p.2) (t, x)) :
    HasDerivAt (fun s => partialDeriv c (f s) x)
      (partialDeriv c (fun y => deriv (fun s => f s y) t) x) t := by
  set F : ℝ × (Fin d → ℝ) → ℝ := fun p => f p.1 p.2 with hF
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (t, x) :=
    (hf.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have hev := eventually_differentiableAt hf
  -- the two mixed derivatives
  have h1 : HasDerivAt (fun s => partialDeriv c (f s) x)
      (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, Pi.single c 1)) t := by
    have h : HasDerivAt (fun s => fderiv ℝ F (s, x) (0, Pi.single c 1))
        (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, Pi.single c 1)) t := by
      have hline : HasDerivAt (fun s => fderiv ℝ F (s, x))
          (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0)) t :=
        hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
      simpa using hline.clm_apply (hasDerivAt_const t ((0 : ℝ), Pi.single c (1 : ℝ)))
    refine h.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun s : ℝ => (s, x)) t :=
      continuousAt_id.prodMk continuousAt_const
    refine (hcont.eventually hev).mono fun s hs => ?_
    change fderiv ℝ (fun y => F (s, y)) x (Pi.single c 1) = _
    rw [(hasFDerivAt_slice_right (F := F) hs).fderiv]
    rfl
  have h2 : partialDeriv c (fun y => deriv (fun s => f s y) t) x
      = fderiv ℝ (fderiv ℝ F) (t, x) (0, Pi.single c 1) (1, 0) := by
    have heq : (fun y => deriv (fun s => f s y) t) =ᶠ[𝓝 x] fun y => fderiv ℝ F (t, y) (1, 0) := by
      have hcont : ContinuousAt (fun y : Fin d → ℝ => (t, y)) x :=
        continuousAt_const.prodMk continuousAt_id
      exact (hcont.eventually hev).mono fun y hy => (hasDerivAt_slice_left (F := F) hy).deriv
    have h : HasFDerivAt (fun y => fderiv ℝ F (t, y))
        ((fderiv ℝ (fderiv ℝ F) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) x :=
      hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    rw [partialDeriv, heq.fderiv_eq, fderiv_clm_apply h.differentiableAt
      (differentiableAt_const _), h.fderiv]
    simp
  have hsymm : IsSymmSndFDerivAt ℝ F (t, x) :=
    (hf.of_le (WithTop.coe_le_coe.2 le_top) : ContDiffAt ℝ 2 F (t, x)).isSymmSndFDerivAt (by simp)
  rw [h2, hsymm.eq]
  exact h1

end Family

end PhysicsMath.Mathematics.PseudoRiemannian
