module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Energy
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Momentum
public import PhysicsMath.Relativity.General.Postulates

/-!
# Free fall is motion along geodesics

The statements for a part of a worldline, `IsFreeFallOn`, are in `General/LocalGeodesic.lean`.

## Physical assumptions
- Free fall is motion of stationary action, `IsFreeFall` (from `General/Postulates.lean`).

## Main results
- `isFreeFall_iff_isGeodesic`: free fall ↔ the geodesic equation
- `hasDerivAt_momentum_freeFall_iff`: the same at one parameter value
- `IsGeodesic.metric_velocity_eq`: `g_μν u^μ u^ν` is constant
- `IsGeodesic.momentum_eq`: if `g` does not depend on the coordinate `x^k`, then `g_kν u^ν` is
  conserved

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §87
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open PhysicsMath.ClassicalMechanics PhysicsMath.ClassicalMechanics.Lagrangian
open PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ} {g : ChartMetric n} {x : ℝ → Fin n → ℝ} {y v e : Fin n → ℝ}

/-- The momentum conjugate to `x^μ` is `g_μν u^ν`. -/
theorem momentum_freeFall (hy : y ∈ g.domain) (t : ℝ) :
    (freeFallLagrangian g).momentum t y v e = (g.toFun y *ᵥ v) ⬝ᵥ e := by
  have hd : DifferentiableAt ℝ (fun w => (freeFallLagrangian g).toFun t y w) v := by
    simp only [freeFallLagrangian, dotProduct, Matrix.mulVec]
    fun_prop
  have hline : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
  have h1 : HasDerivAt (fun s : ℝ => (freeFallLagrangian g).toFun t y (v + s • e))
      ((freeFallLagrangian g).momentum t y v e) 0 := by
    have := hd.hasFDerivAt
    rw [show v = v + (0 : ℝ) • e by simp] at this
    have h := this.comp_hasDerivAt (0 : ℝ) hline
    simpa only [zero_smul, add_zero, Function.comp_def, Lagrangian.momentum] using h
  have hsymm : v ⬝ᵥ (g.toFun y *ᵥ e) = (g.toFun y *ᵥ v) ⬝ᵥ e := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, g.transpose_eq hy]
  have h2 : HasDerivAt (fun s : ℝ => (freeFallLagrangian g).toFun t y (v + s • e))
      ((g.toFun y *ᵥ v) ⬝ᵥ e) 0 := by
    have hfun : (fun s : ℝ => (freeFallLagrangian g).toFun t y (v + s • e))
        = fun s => 1 / 2 * (v ⬝ᵥ (g.toFun y *ᵥ v) + s * (2 * ((g.toFun y *ᵥ v) ⬝ᵥ e))
          + s ^ 2 * (e ⬝ᵥ (g.toFun y *ᵥ e))) := by
      funext s
      simp only [freeFallLagrangian, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm,
        dotProduct_comm e (g.toFun y *ᵥ v)]
      ring
    rw [hfun]
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (2 * ((g.toFun y *ᵥ v) ⬝ᵥ e))).const_add
      (v ⬝ᵥ (g.toFun y *ᵥ v))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (e ⬝ᵥ (g.toFun y *ᵥ e)))).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    simp
  exact h1.unique h2

/-- The force is `∂L/∂x^c = ½ ∂_c g_μν u^μ u^ν`. -/
theorem force_freeFall (hy : y ∈ g.domain) (t : ℝ) :
    (freeFallLagrangian g).force t y v e
      = ∑ c, e c * (1 / 2 * (v ⬝ᵥ (matrixDeriv c g.toFun y *ᵥ v))) := by
  have hg : ∀ a b, DifferentiableAt ℝ (fun z => g.toFun z a b) y := fun a b =>
    differentiableAt_of_smooth (g.smooth y hy a b)
  have h : HasFDerivAt (fun z => (freeFallLagrangian g).toFun t z v)
      ((1 / 2 : ℝ) • ∑ a, v a • ∑ b, v b • fderiv ℝ (fun z => g.toFun z a b) y) y := by
    simp only [freeFallLagrangian, dotProduct, Matrix.mulVec]
    exact (HasFDerivAt.fun_sum fun a _ => (HasFDerivAt.fun_sum fun b _ =>
      (hg a b).hasFDerivAt.mul_const (v b)).const_mul (v a)).const_mul (1 / 2 : ℝ)
  rw [Lagrangian.force, h.fderiv]
  simp only [_root_.smul_apply, _root_.sum_apply, fderiv_apply_eq_sum, smul_eq_mul, dotProduct,
    Matrix.mulVec, matrixDeriv_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- `d/dλ g_μν(x(λ)) = x'^c ∂_c g_μν`. -/
private theorem hasDerivAt_metric_comp {l : ℝ} (hx : DifferentiableAt ℝ x l)
    (hl : x l ∈ g.domain) (a b : Fin n) :
    HasDerivAt (fun s => g.toFun (x s) a b)
      ((∑ c, deriv x l c • matrixDeriv c g.toFun (x l)) a b) l := by
  have h := (differentiableAt_of_smooth (g.smooth _ hl a b)).hasFDerivAt.comp_hasDerivAt l
    hx.hasDerivAt
  simp only [fderiv_apply_eq_sum, smul_eq_mul] at h
  simpa only [Function.comp_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    matrixDeriv_apply] using h

/-- The identity behind the geodesic equation: with `v` the velocity and `a` the acceleration,
`d/dλ (g v) - ∂L/∂x = g (a + Γ v v)`. -/
private theorem eulerLagrange_identity (hy : y ∈ g.domain) (v a : Fin n → ℝ) (i : Fin n) :
    ((∑ c, v c • matrixDeriv c g.toFun y) *ᵥ v + g.toFun y *ᵥ a) i
        - 1 / 2 * (v ⬝ᵥ (matrixDeriv i g.toFun y *ᵥ v))
      = (g.toFun y *ᵥ (a + geodesicTerm g y v)) i := by
  have hsymm : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      v ⬝ᵥ ((Mᵀ * g.toFun y) *ᵥ v) = v ⬝ᵥ ((g.toFun y * M) *ᵥ v) := fun M => by
    have h : Mᵀ * g.toFun y = (g.toFun y * M)ᵀ := by
      rw [Matrix.transpose_mul, g.transpose_eq hy]
    rw [h, Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  have hforce : 1 / 2 * (v ⬝ᵥ (matrixDeriv i g.toFun y *ᵥ v))
      = ∑ c, v c * ((g.christoffel y c)ᵀ *ᵥ (g.toFun y *ᵥ v)) i := by
    rw [g.matrixDeriv_metric hy, Matrix.add_mulVec, dotProduct_add, hsymm, ← two_mul,
      ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, g.transpose_eq hy]
    set u := g.toFun y *ᵥ v
    have hR : ∀ c, v c * ((g.christoffel y c)ᵀ *ᵥ u) i
        = ∑ d, u d * (g.christoffel y i d c * v c) := fun c => by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Matrix.transpose_apply, g.christoffel_symm hy i d c]
      ring
    simp only [hR]
    rw [Finset.sum_comm, dotProduct]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hdot : ((∑ c, v c • matrixDeriv c g.toFun y) *ᵥ v) i
      = (∑ c, v c * ((g.christoffel y c)ᵀ *ᵥ (g.toFun y *ᵥ v)) i)
        + (g.toFun y *ᵥ geodesicTerm g y v) i := by
    rw [geodesicTerm, Matrix.mulVec_sum, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.smul_mulVec, g.matrixDeriv_metric hy, Matrix.add_mulVec, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]
  rw [Pi.add_apply, hdot, hforce, Matrix.mulVec_add, Pi.add_apply]
  ring

/-- At one parameter value, the Euler–Lagrange equation of `½ g_μν u^μ u^ν` is the geodesic
equation. -/
theorem hasDerivAt_momentum_freeFall_iff {l : ℝ} (hx1 : DifferentiableAt ℝ x l)
    (hx2 : DifferentiableAt ℝ (deriv x) l) (hmem : x l ∈ g.domain) :
    HasDerivAt (fun s => (freeFallLagrangian g).momentum s (x s) (deriv x s))
        ((freeFallLagrangian g).force l (x l) (deriv x l)) l
      ↔ HasDerivAt (deriv x) (-geodesicTerm g (x l) (deriv x l)) l := by
  have hvel : HasDerivAt (deriv x) (deriv (deriv x) l) l := hx2.hasDerivAt
  set v := deriv x l with hv
  set a := deriv (deriv x) l
  set w := (∑ c, v c • matrixDeriv c g.toFun (x l)) *ᵥ v + g.toFun (x l) *ᵥ a with hw
  -- the derivative of the momentum
  have hp : (fun s => (freeFallLagrangian g).momentum s (x s) (deriv x s))
      =ᶠ[𝓝 l] fun s => ∑ i, (g.toFun (x s) *ᵥ deriv x s) i
        • ContinuousLinearMap.proj (R := ℝ) i := by
    filter_upwards [hx1.continuousAt.preimage_mem_nhds (g.isOpen_domain.mem_nhds hmem)] with s hs
    ext e
    rw [momentum_freeFall hs]
    simp [dotProduct]
  have hcomp : ∀ i, HasDerivAt (fun s => (g.toFun (x s) *ᵥ deriv x s) i) (w i) l := fun i => by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_metric_comp hx1 hmem i j).mul (hasDerivAt_pi.1 hvel j)
    refine h.congr_deriv ?_
    rw [hw, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      ← Finset.sum_add_distrib]
  have hpd : HasDerivAt (fun s => (freeFallLagrangian g).momentum s (x s) (deriv x s))
      (∑ i, w i • ContinuousLinearMap.proj (R := ℝ) i) l := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hp
    exact HasDerivAt.fun_sum fun i _ => (hcomp i).smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
  have hforce : (freeFallLagrangian g).force l (x l) v
      = ∑ i, (1 / 2 * (v ⬝ᵥ (matrixDeriv i g.toFun (x l) *ᵥ v)))
          • ContinuousLinearMap.proj (R := ℝ) i := by
    ext e
    rw [force_freeFall hmem]
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have heq : (∑ i, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
        = (freeFallLagrangian g).force l (x l) v
      ↔ a = -geodesicTerm g (x l) v := by
    have h1 : (∑ i, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
          = (freeFallLagrangian g).force l (x l) v
        ↔ ∀ i, w i = 1 / 2 * (v ⬝ᵥ (matrixDeriv i g.toFun (x l) *ᵥ v)) := by
      rw [hforce]
      constructor
      · intro h i
        have := DFunLike.congr_fun h (Pi.single i 1)
        simpa [Pi.single_apply] using this
      · intro h
        exact Finset.sum_congr rfl fun i _ => by rw [h i]
    have h2 : (∀ i, w i = 1 / 2 * (v ⬝ᵥ (matrixDeriv i g.toFun (x l) *ᵥ v)))
        ↔ g.toFun (x l) *ᵥ (a + geodesicTerm g (x l) v) = 0 := by
      rw [funext_iff]
      refine forall_congr' fun i => ?_
      rw [← eulerLagrange_identity hmem, ← hw, Pi.zero_apply, sub_eq_zero]
    rw [h1, h2, ← add_eq_zero_iff_eq_neg]
    constructor
    · intro h
      exact Matrix.eq_zero_of_mulVec_eq_zero (g.det_ne_zero _ hmem) h
    · intro h
      rw [h, Matrix.mulVec_zero]
  constructor
  · intro h
    rw [← heq.1 (hpd.unique h)]
    exact hvel
  · intro h
    rw [← heq.2 (hvel.unique h)]
    exact hpd

/-- The Euler–Lagrange equation of `½ g_μν u^μ u^ν` is the geodesic equation. -/
theorem solvesEulerLagrange_freeFall_iff :
    SolvesEulerLagrange (freeFallLagrangian g) x ↔ IsGeodesic g x := by
  -- for a path in the chart, both sides reduce to one equation at each parameter value
  have key : ContDiff ℝ 2 x → (∀ l, x l ∈ g.domain) → ∀ l,
      (HasDerivAt (fun s => (freeFallLagrangian g).momentum s (x s) (deriv x s))
          ((freeFallLagrangian g).force l (x l) (deriv x l)) l
        ↔ HasDerivAt (deriv x) (-geodesicTerm g (x l) (deriv x l)) l) :=
    fun hx hmem l => hasDerivAt_momentum_freeFall_iff (hx.differentiable two_ne_zero l)
      (hx.differentiable_deriv_two l) (hmem l)
  constructor
  · intro h
    exact ⟨h.contDiff, h.mem_domain, fun l => (key h.contDiff h.mem_domain l).1 (h.equation l)⟩
  · intro h
    exact ⟨h.contDiff, h.mem_domain, fun l => (key h.contDiff h.mem_domain l).2 (h.equation l)⟩

/-- **Free fall is motion along geodesics.** -/
theorem isFreeFall_iff_isGeodesic : IsFreeFall g x ↔ IsGeodesic g x :=
  isStationary_iff_solvesEulerLagrange.trans solvesEulerLagrange_freeFall_iff

/-- **`g_μν u^μ u^ν` is constant along a geodesic.** It is the conserved energy function of the
Lagrangian, which does not depend on the parameter. In particular a timelike, null or spacelike
geodesic stays so. -/
theorem IsGeodesic.metric_velocity_eq (hx : IsGeodesic g x) (l₁ l₂ : ℝ) :
    deriv x l₁ ⬝ᵥ (g.toFun (x l₁) *ᵥ deriv x l₁)
      = deriv x l₂ ⬝ᵥ (g.toFun (x l₂) *ᵥ deriv x l₂) := by
  have h := energyFunction_eq (L := freeFallLagrangian g) (fun _ _ _ _ _ _ => rfl)
    (solvesEulerLagrange_freeFall_iff.2 hx) l₁ l₂
  have he : ∀ l, (freeFallLagrangian g).energyFunction l (x l) (deriv x l)
      = 1 / 2 * (deriv x l ⬝ᵥ (g.toFun (x l) *ᵥ deriv x l)) := fun l => by
    rw [energyFunction, momentum_freeFall (hx.mem_domain l), dotProduct_comm]
    simp only [freeFallLagrangian]
    ring
  rw [he, he] at h
  linarith

/-- **Conserved momentum**: if `g` does not depend on the coordinate `x^k`, then `g_kν u^ν` is the
same at any two points of a geodesic. -/
theorem IsGeodesic.momentum_eq (hx : IsGeodesic g x) (k : Fin n)
    (hg : ∀ (s : ℝ) (y : Fin n → ℝ), y ∈ g.domain → y + s • Pi.single k 1 ∈ g.domain →
      g.toFun (y + s • Pi.single k 1) = g.toFun y) (l₁ l₂ : ℝ) :
    (g.toFun (x l₁) *ᵥ deriv x l₁) k = (g.toFun (x l₂) *ᵥ deriv x l₂) k := by
  have h := momentum_apply_eq_of_translation_invariant (L := freeFallLagrangian g)
    (e := Pi.single k 1)
    (fun s _ y v h1 h2 => by
      change 1 / 2 * (v ⬝ᵥ (g.toFun (y + s • Pi.single k 1) *ᵥ v)) = _
      rw [hg s y h1 h2]
      rfl)
    (solvesEulerLagrange_freeFall_iff.2 hx) l₁ l₂
  simpa only [momentum_freeFall (hx.mem_domain _), dotProduct_single, mul_one] using h

end PhysicsMath.Relativity.General
