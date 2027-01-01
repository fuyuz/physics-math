module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.ClassicalMechanics.Hamiltonian.Evolution

/-!
# The equation of Hamilton and Jacobi

A function `S(t, q)` solves the **equation of Hamilton and Jacobi** `∂_t S + H(t, q, ∂_q S) = 0`.
Then the curves with `q' = ∂H/∂p(t, q, ∂_q S)` carry solutions `(q, ∂_q S)` of Hamilton's
equations, and `S` grows along them by the action `∫ (p q' - H) dt`. A family of solutions
`S(t, q, α)` with a nondegenerate mixed derivative `∂²S/∂q∂α` gives the motions without solving a
differential equation: along `p = ∂_q S` a curve solves Hamilton's equations exactly if `∂_α S`
stays constant (Jacobi). That every motion is obtained from some `α` is not proved here.

## Physical assumptions
- Hamilton's equations (`Hamiltonian/Basic.lean`; that they describe nature follows from the
  principle of stationary action, `Hamiltonian/PhaseSpaceAction.lean`).

The Hamiltonian is an input that describes the system.

## Main definitions
- `IsHamiltonJacobiSolution H U S`
- `IsCompleteIntegral H U S`

## Main results
- `IsHamiltonJacobiSolution.isHamiltonSolutionOn`: the paths of `S` solve Hamilton's equations
- `IsHamiltonJacobiSolution.hasDerivAt_along`: `dS/dt = p q' - H`
- `IsCompleteIntegral.isHamiltonSolutionOn_iff`: **Jacobi's theorem**

## Not covered
Existence of solutions of the equation of Hamilton and Jacobi, caustics, and solutions that are
not twice continuously differentiable.

## References
- W. R. Hamilton, *On a general method in dynamics*, Phil. Trans. R. Soc. Lond. **124**, 247
  (1834); *Second essay on a general method in dynamics*, **125**, 95 (1835)
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §47
-/

@[expose] public section

open Set
open scoped Topology

namespace PhysicsMath.ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- `S` is a twice continuously differentiable solution of the **equation of Hamilton and Jacobi**
`∂_t S + H(t, q, ∂_q S) = 0` on the open set `U` of times and positions. -/
structure IsHamiltonJacobiSolution (H : Hamiltonian E) (U : Set (ℝ × E)) (S : ℝ → E → ℝ) :
    Prop where
  /-- The set of times and positions is open. -/
  isOpen : IsOpen U
  /-- `S` is twice continuously differentiable in time and position. -/
  contDiffOn : ContDiffOn ℝ 2 (fun z : ℝ × E => S z.1 z.2) U
  /-- The state `(t, q, ∂_q S)` is one that `H` describes. -/
  mem_domain : ∀ t q, (t, q) ∈ U → (t, q, fderiv ℝ (S t) q) ∈ H.domain
  /-- The equation. -/
  equation : ∀ t q, (t, q) ∈ U → deriv (fun s => S s q) t + H.toFun t q (fderiv ℝ (S t) q) = 0

/-- A **complete integral**: solutions of the equation of Hamilton and Jacobi for all values of a
parameter `α`, twice continuously differentiable in all variables, such that the mixed derivative
`∂²S/∂q∂α`, from variations of `α` to momenta, is surjective. -/
structure IsCompleteIntegral (H : Hamiltonian E) (U : Set (ℝ × E × A)) (S : ℝ → E → A → ℝ) :
    Prop where
  /-- The set of times, positions and parameters is open. -/
  isOpen : IsOpen U
  /-- `S` is twice continuously differentiable in all variables. -/
  contDiffOn : ContDiffOn ℝ 2 (fun z : ℝ × E × A => S z.1 z.2.1 z.2.2) U
  /-- The state `(t, q, ∂_q S)` is one that `H` describes. -/
  mem_domain : ∀ t q α, (t, q, α) ∈ U → (t, q, fderiv ℝ (fun y => S t y α) q) ∈ H.domain
  /-- The equation, for every `α`. -/
  equation : ∀ t q α, (t, q, α) ∈ U →
    deriv (fun s => S s q α) t + H.toFun t q (fderiv ℝ (fun y => S t y α) q) = 0
  /-- `∂²S/∂q∂α` is nondegenerate. -/
  surjective_mixed : ∀ t q α, (t, q, α) ∈ U →
    Function.Surjective (fderiv ℝ (fun a => fderiv ℝ (fun y => S t y a) q) α)

omit [FiniteDimensional ℝ E] in
/-- The derivative of `H` along variations of position and momentum. -/
private theorem hasFDerivAt_comp_hamiltonian {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (H : Hamiltonian E) {t : ℝ} {Q : G → E} {P : G → StrongDual ℝ E} {Q' : G →L[ℝ] E}
    {P' : G →L[ℝ] StrongDual ℝ E} {x : G} (hQ : HasFDerivAt Q Q' x) (hP : HasFDerivAt P P' x)
    (h : (t, Q x, P x) ∈ H.domain) :
    HasFDerivAt (fun y => H.toFun t (Q y) (P y))
      ((H.positionDeriv t (Q x) (P x)).comp Q' + (H.momentumDeriv t (Q x) (P x)).comp P') x := by
  have hH := ((H.contDiffAt h).differentiableAt two_ne_zero).hasFDerivAt
  have hy := (hasFDerivAt_const t x).prodMk (hQ.prodMk hP)
  refine (hH.comp x hy).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [H.positionDeriv_eq_fderiv_comp h, H.momentumDeriv_eq_fderiv_comp h]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.prod_apply, zero_apply]
  rw [← map_add, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, zero_add]

/-- The velocity `∂H/∂p`, as a vector. -/
private theorem momentumDeriv_eq_apply_velocity (H : Hamiltonian E) (t : ℝ) (q : E)
    (p π : StrongDual ℝ E) :
    H.momentumDeriv t q p π = π ((evalDual E).symm (H.momentumDeriv t q p)) := by
  conv_lhs => rw [← (evalDual E).apply_symm_apply (H.momentumDeriv t q p), evalDual_apply]

/-- Symmetry of the second derivative. -/
private theorem snd_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ}
    {U : Set F} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {z : F} (hz : z ∈ U) (v w : F) :
    fderiv ℝ (fderiv ℝ f) z v w = fderiv ℝ (fderiv ℝ f) z w v :=
  (hf.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp) v w

private theorem hasFDerivAt_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {U : Set F} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {z : F} (hz : z ∈ U) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
  (((hf.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt

namespace IsHamiltonJacobiSolution

variable {H : Hamiltonian E} {U : Set (ℝ × E)} {S : ℝ → E → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_joint (h : IsHamiltonJacobiSolution H U S) {z : ℝ × E} (hz : z ∈ U) :
    HasFDerivAt (fun w : ℝ × E => S w.1 w.2) (fderiv ℝ (fun w : ℝ × E => S w.1 w.2) z) z :=
  ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt

omit [FiniteDimensional ℝ E] in
/-- `∂_q S` is the derivative of `S` in the direction of the position. -/
private theorem fderiv_position (h : IsHamiltonJacobiSolution H U S) {t : ℝ} {q : E}
    (hz : (t, q) ∈ U) :
    fderiv ℝ (S t) q
      = (fderiv ℝ (fun w : ℝ × E => S w.1 w.2) (t, q)).comp (.inr ℝ ℝ E) :=
  ((h.hasFDerivAt_joint hz).comp q (hasFDerivAt_prodMk_right t q)).fderiv

omit [FiniteDimensional ℝ E] in
private theorem deriv_time (h : IsHamiltonJacobiSolution H U S) {t : ℝ} {q : E}
    (hz : (t, q) ∈ U) :
    deriv (fun s => S s q) t = fderiv ℝ (fun w : ℝ × E => S w.1 w.2) (t, q) (1, 0) := by
  have p : HasDerivAt (fun s : ℝ => (s, q)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t q)
  have c : HasDerivAt (fun s => S s q)
      (fderiv ℝ (fun w : ℝ × E => S w.1 w.2) (t, q) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (l := fun w : ℝ × E => S w.1 w.2) (f := fun s : ℝ => (s, q))
      t (h.hasFDerivAt_joint hz) p
  exact c.deriv

/-- Along a curve with the velocity `∂H/∂p` the momentum `∂_q S` obeys `p' = -∂H/∂q`. -/
theorem hasDerivAt_momentum (h : IsHamiltonJacobiSolution H U S) {q : ℝ → E} {t : ℝ}
    (hz : (t, q t) ∈ U)
    (hq : HasDerivAt q ((evalDual E).symm (H.momentumDeriv t (q t) (fderiv ℝ (S t) (q t)))) t) :
    HasDerivAt (fun s => fderiv ℝ (S s) (q s))
      (-H.positionDeriv t (q t) (fderiv ℝ (S t) (q t))) t := by
  obtain ⟨v, hv⟩ : ∃ v, v = (evalDual E).symm
    (H.momentumDeriv t (q t) (fderiv ℝ (S t) (q t))) := ⟨_, rfl⟩
  rw [← hv] at hq
  obtain ⟨F, hF⟩ : ∃ F : ℝ × E → ℝ, F = fun w => S w.1 w.2 := ⟨_, rfl⟩
  set D2 := fderiv ℝ (fderiv ℝ F) (t, q t)
  have d2 : HasFDerivAt (fderiv ℝ F) D2 (t, q t) := by
    subst hF
    exact hasFDerivAt_fderiv h.isOpen h.contDiffOn hz
  have path : HasDerivAt (fun s => (s, q s)) (1, v) t := (hasDerivAt_id t).prodMk hq
  have near : ∀ᶠ s in 𝓝 t, (s, q s) ∈ U :=
    path.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hz)
  have dp : HasDerivAt (fun s => (fderiv ℝ F (s, q s)).comp (.inr ℝ ℝ E))
      ((D2 (1, v)).comp (.inr ℝ ℝ E)) t := by
    have c := (HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ F) (f := fun s => (s, q s))
      t d2 path).clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ E))
    rwa [ContinuousLinearMap.comp_zero, add_zero] at c
  have fp : ∀ s y, (s, y) ∈ U → fderiv ℝ (S s) y = (fderiv ℝ F (s, y)).comp (.inr ℝ ℝ E) :=
    fun s y hs => by
      subst hF
      exact h.fderiv_position hs
  have tm : ∀ s y, (s, y) ∈ U → deriv (fun r => S r y) s = fderiv ℝ F (s, y) (1, 0) :=
    fun s y hs => by
      subst hF
      exact h.deriv_time hs
  refine (dp.congr_of_eventuallyEq (near.mono fun s hs => fp _ _ hs)).congr_deriv
    (ContinuousLinearMap.ext fun k => ?_)
  -- the equation, differentiated with respect to the position
  have pos : HasFDerivAt (fun y => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) (q t) :=
    hasFDerivAt_prodMk_right t (q t)
  have nearq : ∀ᶠ y in 𝓝 (q t), (t, y) ∈ U :=
    pos.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hz)
  have D := d2.comp (q t) pos
  have P := (((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip
    (.inr ℝ ℝ E)).hasFDerivAt).comp (q t) D
  have dom := h.mem_domain t (q t) hz
  rw [fp _ _ hz] at dom
  have hH := hasFDerivAt_comp_hamiltonian H (hasFDerivAt_id (q t)) P dom
  have total := (D.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) (q t))).add hH
  have zero : (fun y => fderiv ℝ F (t, y) (1, 0)
      + H.toFun t y ((fderiv ℝ F (t, y)).comp (.inr ℝ ℝ E))) =ᶠ[𝓝 (q t)] fun _ => 0 :=
    nearq.mono fun y hy => by
      simp only
      rw [← tm _ _ hy, ← fp _ _ hy]
      exact h.equation t y hy
  have key := congrArg (fun L => L k)
    (total.unique ((hasFDerivAt_const (0 : ℝ) (q t)).congr_of_eventuallyEq zero))
  simp only [Function.comp_apply, id_eq, ContinuousLinearMap.comp_zero, zero_add,
    _root_.add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.coe_id', zero_apply] at key
  rw [← fp _ _ hz, momentumDeriv_eq_apply_velocity, ← hv] at key
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at key
  have split : ((1 : ℝ), v) = (1, 0) + (0, v) := by simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, neg_apply]
  have sym : D2 (1, v) (0, k) = D2 (0, k) (1, v) := by
    simp only [D2, hF]
    exact snd_symm h.isOpen h.contDiffOn hz _ _
  rw [sym, split, map_add]
  linear_combination key

/-- **The paths of a solution of the equation of Hamilton and Jacobi** solve Hamilton's
equations: if `q' = ∂H/∂p(t, q, ∂_q S)`, then `(q, ∂_q S)` is a motion. -/
theorem isHamiltonSolutionOn (h : IsHamiltonJacobiSolution H U S) {I : Set ℝ} {q : ℝ → E}
    (hq : ∀ t ∈ I, (t, q t) ∈ U ∧
      HasDerivAt q ((evalDual E).symm (H.momentumDeriv t (q t) (fderiv ℝ (S t) (q t)))) t) :
    IsHamiltonSolutionOn H I fun t => (q t, fderiv ℝ (S t) (q t)) := by
  intro t ht
  obtain ⟨hz, d⟩ := hq t ht
  have dom := h.mem_domain t (q t) hz
  refine ⟨dom, ?_⟩
  rw [H.vectorField_eq dom]
  exact d.prodMk (h.hasDerivAt_momentum hz d)

/-- Along `p = ∂_q S` a curve with velocity `q'` solves Hamilton's equations exactly if
`q' = ∂H/∂p(t, q, ∂_q S)`. -/
theorem isHamiltonSolutionOn_iff_velocity (h : IsHamiltonJacobiSolution H U S) {I : Set ℝ}
    {q q' : ℝ → E} (hq : ∀ t ∈ I, (t, q t) ∈ U ∧ HasDerivAt q (q' t) t) :
    IsHamiltonSolutionOn H I (fun t => (q t, fderiv ℝ (S t) (q t)))
      ↔ ∀ t ∈ I, q' t = (evalDual E).symm (H.momentumDeriv t (q t) (fderiv ℝ (S t) (q t))) := by
  constructor
  · intro m t ht
    obtain ⟨dom, d⟩ := m t ht
    rw [H.vectorField_eq dom] at d
    exact (hq t ht).2.unique d.fst
  · intro e
    exact h.isHamiltonSolutionOn fun t ht => ⟨(hq t ht).1, (hq t ht).2.congr_deriv (e t ht)⟩

omit [FiniteDimensional ℝ E] in
/-- **`S` grows by the action** along its paths: `dS/dt = p q' - H`. -/
theorem hasDerivAt_along (h : IsHamiltonJacobiSolution H U S) {q : ℝ → E} {v : E} {t : ℝ}
    (hz : (t, q t) ∈ U) (hq : HasDerivAt q v t) :
    HasDerivAt (fun s => S s (q s))
      (fderiv ℝ (S t) (q t) v - H.toFun t (q t) (fderiv ℝ (S t) (q t))) t := by
  refine ((h.hasFDerivAt_joint hz).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk hq)).congr_deriv ?_
  have split : ((1 : ℝ), v) = (1, 0) + (0, v) := by simp
  have e := h.equation t (q t) hz
  rw [h.deriv_time hz] at e
  rw [split, map_add, h.fderiv_position hz] at *
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at e ⊢
  linear_combination e

end IsHamiltonJacobiSolution

namespace IsCompleteIntegral

variable {H : Hamiltonian E} {U : Set (ℝ × E × A)} {S : ℝ → E → A → ℝ}

omit [FiniteDimensional ℝ E] in
/-- Every member of a complete integral is a solution. -/
theorem isHamiltonJacobiSolution (h : IsCompleteIntegral H U S) (α : A) :
    IsHamiltonJacobiSolution H {z | (z.1, z.2, α) ∈ U} fun t q => S t q α where
  isOpen := h.isOpen.preimage (by fun_prop)
  contDiffOn := h.contDiffOn.comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn fun _ hz => hz
  mem_domain t q hz := h.mem_domain t q α hz
  equation t q hz := h.equation t q α hz

/-! ### The derivatives of a complete integral

`S` as one function of `(t, q, α)`, and its partial derivatives in terms of the derivative of this
function. -/

private def joint (S : ℝ → E → A → ℝ) (w : ℝ × E × A) : ℝ := S w.1 w.2.1 w.2.2

private noncomputable def positionIncl : E →L[ℝ] ℝ × E × A :=
  (ContinuousLinearMap.inr ℝ ℝ (E × A)).comp (.inl ℝ E A)

private noncomputable def parameterIncl : A →L[ℝ] ℝ × E × A :=
  (ContinuousLinearMap.inr ℝ ℝ (E × A)).comp (.inr ℝ E A)

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_position (t : ℝ) (y : E) (a : A) :
    HasFDerivAt (fun y : E => (t, y, a)) (positionIncl (E := E) (A := A)) y :=
  (hasFDerivAt_prodMk_right t (y, a)).comp y (hasFDerivAt_prodMk_left y a)

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_parameter (t : ℝ) (y : E) (a : A) :
    HasFDerivAt (fun a : A => (t, y, a)) (parameterIncl (E := E) (A := A)) a :=
  (hasFDerivAt_prodMk_right t (y, a)).comp a (hasFDerivAt_prodMk_right y a)

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_joint (h : IsCompleteIntegral H U S) {z : ℝ × E × A} (hz : z ∈ U) :
    HasFDerivAt (joint S) (fderiv ℝ (joint S) z) z :=
  ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt

omit [FiniteDimensional ℝ E] in
private theorem fderiv_position (h : IsCompleteIntegral H U S) {t : ℝ} {y : E} {a : A}
    (hz : (t, y, a) ∈ U) :
    fderiv ℝ (fun y => S t y a) y = (fderiv ℝ (joint S) (t, y, a)).comp positionIncl :=
  (HasFDerivAt.comp (g := joint S) (f := fun y => (t, y, a)) y (h.hasFDerivAt_joint hz)
    (hasFDerivAt_position t y a)).fderiv

omit [FiniteDimensional ℝ E] in
private theorem fderiv_parameter (h : IsCompleteIntegral H U S) {t : ℝ} {y : E} {a : A}
    (hz : (t, y, a) ∈ U) :
    fderiv ℝ (fun a => S t y a) a = (fderiv ℝ (joint S) (t, y, a)).comp parameterIncl :=
  (HasFDerivAt.comp (g := joint S) (f := fun a => (t, y, a)) a (h.hasFDerivAt_joint hz)
    (hasFDerivAt_parameter t y a)).fderiv

omit [FiniteDimensional ℝ E] in
private theorem deriv_time (h : IsCompleteIntegral H U S) {t : ℝ} {y : E} {a : A}
    (hz : (t, y, a) ∈ U) :
    deriv (fun s => S s y a) t = fderiv ℝ (joint S) (t, y, a) (1, 0, 0) := by
  have p : HasDerivAt (fun s : ℝ => (s, y, a)) (1, 0, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (y, a))
  exact (HasFDerivAt.comp_hasDerivAt (l := joint S) (f := fun s : ℝ => (s, y, a)) t
    (h.hasFDerivAt_joint hz) p).deriv

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_fderiv_parameter (h : IsCompleteIntegral H U S) {t : ℝ} {y : E}
    {a : A} (hz : (t, y, a) ∈ U) :
    HasFDerivAt (fun a => fderiv ℝ (joint S) (t, y, a))
      ((fderiv ℝ (fderiv ℝ (joint S)) (t, y, a)).comp parameterIncl) a :=
  HasFDerivAt.comp (g := fderiv ℝ (joint S)) (f := fun a => (t, y, a)) a
    (hasFDerivAt_fderiv h.isOpen h.contDiffOn hz) (hasFDerivAt_parameter t y a)

omit [FiniteDimensional ℝ E] in
/-- The mixed derivative `∂_α ∂_q S` in terms of the second derivative of `S`. -/
private theorem hasFDerivAt_mixed (h : IsCompleteIntegral H U S) {t : ℝ} {y : E} {a : A}
    (hz : (t, y, a) ∈ U) :
    HasFDerivAt (fun a => fderiv ℝ (fun y => S t y a) y)
      (((ContinuousLinearMap.compL ℝ E (ℝ × E × A) ℝ).flip positionIncl).comp
        ((fderiv ℝ (fderiv ℝ (joint S)) (t, y, a)).comp parameterIncl)) a := by
  have nearα : ∀ᶠ b in 𝓝 a, (t, y, b) ∈ U :=
    (hasFDerivAt_parameter t y a).continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hz)
  refine (HasFDerivAt.comp
    (g := (ContinuousLinearMap.compL ℝ E (ℝ × E × A) ℝ).flip positionIncl)
    (f := fun a => fderiv ℝ (joint S) (t, y, a)) a
    (((ContinuousLinearMap.compL ℝ E (ℝ × E × A) ℝ).flip positionIncl).hasFDerivAt)
    (h.hasFDerivAt_fderiv_parameter hz)).congr_of_eventuallyEq
    (nearα.mono fun b hb => h.fderiv_position hb)

/-- The equation differentiated with respect to the parameter: along a curve with velocity `w`,
the rate of change of `∂_α S` is the mixed derivative applied to the difference of `w` from
`∂H/∂p`. -/
private theorem mixed_equation (h : IsCompleteIntegral H U S) {t : ℝ} {y w : E} {α : A}
    (hz : (t, y, α) ∈ U) (a : A) :
    fderiv ℝ (fderiv ℝ (joint S)) (t, y, α) (1, w, 0) (parameterIncl a)
      = fderiv ℝ (fderiv ℝ (joint S)) (t, y, α) (parameterIncl a)
        (positionIncl (w - (evalDual E).symm
          (H.momentumDeriv t y (fderiv ℝ (fun y => S t y α) y)))) := by
  set v := (evalDual E).symm
    (H.momentumDeriv t y (fderiv ℝ (fun y => S t y α) y)) with hv
  set D2 := fderiv ℝ (fderiv ℝ (joint S)) (t, y, α) with hD2
  have D := h.hasFDerivAt_fderiv_parameter hz
  rw [← hD2] at D
  have P : HasFDerivAt (fun a => (fderiv ℝ (joint S) (t, y, a)).comp positionIncl)
      (((ContinuousLinearMap.compL ℝ E (ℝ × E × A) ℝ).flip positionIncl).comp
        (D2.comp parameterIncl)) α :=
    HasFDerivAt.comp (g := (ContinuousLinearMap.compL ℝ E (ℝ × E × A) ℝ).flip positionIncl)
      (f := fun a => fderiv ℝ (joint S) (t, y, a)) α
      (((ContinuousLinearMap.compL ℝ E (ℝ × E × A) ℝ).flip positionIncl).hasFDerivAt) D
  have nearα : ∀ᶠ a in 𝓝 α, (t, y, a) ∈ U :=
    (hasFDerivAt_parameter t y α).continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hz)
  have dom := h.mem_domain t y α hz
  rw [h.fderiv_position hz] at dom
  have hH := hasFDerivAt_comp_hamiltonian H (hasFDerivAt_const y α) P dom
  have total := (D.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E), (0 : A)) α)).add hH
  have zero : (fun a => fderiv ℝ (joint S) (t, y, a) (1, 0, 0)
      + H.toFun t y ((fderiv ℝ (joint S) (t, y, a)).comp positionIncl)) =ᶠ[𝓝 α] fun _ => 0 :=
    nearα.mono fun a ha => by
      simp only
      rw [← h.deriv_time ha, ← h.fderiv_position ha]
      exact h.equation t y a ha
  have e := congrArg (fun L => L a)
    (total.unique ((hasFDerivAt_const (0 : ℝ) α).congr_of_eventuallyEq zero))
  simp only [ContinuousLinearMap.comp_zero, zero_add,
    _root_.add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, zero_apply] at e
  rw [← h.fderiv_position hz, momentumDeriv_eq_apply_velocity, ← hv] at e
  simp only [ContinuousLinearMap.comp_apply] at e
  have split : ((1 : ℝ), w, (0 : A))
      = (1, 0, 0) + positionIncl v + positionIncl (w - v) := by
    rw [add_assoc, ← map_add, add_sub_cancel]
    simp [positionIncl]
  have sym : D2 (1, w, 0) (parameterIncl a) = D2 (parameterIncl a) (1, w, 0) :=
    snd_symm h.isOpen h.contDiffOn hz _ _
  rw [sym, split, map_add, map_add]
  linear_combination e

/-- The derivative of `∂_α S` along a curve exists, and it vanishes exactly if the velocity of the
curve is `∂H/∂p`. -/
private theorem exists_hasDerivAt_fderiv_parameter (h : IsCompleteIntegral H U S) {t : ℝ}
    {q : ℝ → E} {w : E} {α : A} (hz : (t, q t, α) ∈ U) (hd : HasDerivAt q w t) :
    ∃ β' : StrongDual ℝ A,
      HasDerivAt (fun s => fderiv ℝ (fun a => S s (q s) a) α) β' t ∧
      (β' = 0 ↔ w = (evalDual E).symm
        (H.momentumDeriv t (q t) (fderiv ℝ (fun y => S t y α) (q t)))) := by
  set D2 := fderiv ℝ (fderiv ℝ (joint S)) (t, q t, α) with hD2
  have d2 : HasFDerivAt (fderiv ℝ (joint S)) D2 (t, q t, α) :=
    hasFDerivAt_fderiv h.isOpen h.contDiffOn hz
  have path : HasDerivAt (fun s => (s, q s, α)) (1, w, 0) t :=
    (hasDerivAt_id t).prodMk (hd.prodMk (hasDerivAt_const t α))
  have near : ∀ᶠ s in 𝓝 t, (s, q s, α) ∈ U :=
    path.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hz)
  have dβ : HasDerivAt (fun s => (fderiv ℝ (joint S) (s, q s, α)).comp parameterIncl)
      ((D2 (1, w, 0)).comp parameterIncl) t := by
    have c := (HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ (joint S)) (f := fun s => (s, q s, α))
      t d2 path).clm_comp (hasDerivAt_const t parameterIncl)
    rwa [ContinuousLinearMap.comp_zero, add_zero] at c
  refine ⟨_, dβ.congr_of_eventuallyEq (near.mono fun s hs => h.fderiv_parameter hs), ?_⟩
  have val := h.mixed_equation (w := w) hz
  rw [← hD2] at val
  constructor
  · intro zero
    by_contra hne
    obtain ⟨π, hπ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.2 hne)
    obtain ⟨a, ha⟩ := h.surjective_mixed t (q t) α hz π
    rw [(h.hasFDerivAt_mixed hz).fderiv, ← hD2] at ha
    have h0 := congrArg (fun L => L a) zero
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0
    rw [val] at h0
    apply hπ
    rw [← ha]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply] using h0
  · intro e
    refine ContinuousLinearMap.ext fun a => ?_
    rw [ContinuousLinearMap.comp_apply, val, e, sub_self, map_zero, map_zero, zero_apply]

/-- **Jacobi's theorem**: along `p = ∂_q S(t, q, α)` a curve solves Hamilton's equations exactly
if `∂_α S(t, q(t), α)` does not change. -/
theorem isHamiltonSolutionOn_iff (h : IsCompleteIntegral H U S) {I : Set ℝ} (hI : IsOpen I)
    (hI' : IsPreconnected I) {α : A} {q q' : ℝ → E}
    (hq : ∀ t ∈ I, (t, q t, α) ∈ U ∧ HasDerivAt q (q' t) t) :
    IsHamiltonSolutionOn H I (fun t => (q t, fderiv ℝ (fun y => S t y α) (q t)))
      ↔ ∃ β : StrongDual ℝ A, ∀ t ∈ I, fderiv ℝ (fun a => S t (q t) a) α = β := by
  rw [(h.isHamiltonJacobiSolution α).isHamiltonSolutionOn_iff_velocity
    fun t ht => ⟨(hq t ht).1, (hq t ht).2⟩]
  have key := fun t ht => h.exists_hasDerivAt_fderiv_parameter (hq t ht).1 (hq t ht).2
  constructor
  · intro e
    refine hI.exists_is_const_of_deriv_eq_zero hI' (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨β', d, -⟩ := key t ht
      exact d.differentiableAt.differentiableWithinAt
    · obtain ⟨β', d, iff⟩ := key t ht
      rw [d.deriv, iff.2 (e t ht), Pi.zero_apply]
  · rintro ⟨β, hβ⟩ t ht
    obtain ⟨β', d, iff⟩ := key t ht
    refine iff.1 (d.unique ((hasDerivAt_const t β).congr_of_eventuallyEq ?_))
    filter_upwards [hI.mem_nhds ht] with s hs
    exact hβ s hs

end IsCompleteIntegral

end PhysicsMath.ClassicalMechanics
