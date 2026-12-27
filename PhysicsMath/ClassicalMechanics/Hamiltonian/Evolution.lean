module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.ExistUnique
public import PhysicsMath.ClassicalMechanics.Hamiltonian.PhaseSpace

/-!
# Time evolution of observables and conserved quantities

An **observable** is a function `F(t, q, p)`. Along solutions of Hamilton's equations
`dF/dt = {F, H} + ∂F/∂t`
(sign convention of `Hamiltonian/PhaseSpace.lean`). The observable is **conserved** if it is
constant along every solution, including solutions defined only on an interval of time. Local
solutions exist through every state of the domain (Picard–Lindelöf), so `F` is conserved exactly
if `{F, H} + ∂F/∂t = 0` on the domain. **Poisson's theorem**: the bracket of two conserved
quantities is conserved.

Hamilton's equations follow from stationary action (`Hamiltonian/Legendre.lean`); no new physical
assumption is used.

## Not covered
Global existence of solutions: a solution may leave every bounded set, or the domain, in a finite
time.

## Main definitions
- `IsHamiltonSolutionOn`: a solution `x' = X_H(x)` on a set of times
- `IsConserved`

## Main results
- `exists_isHamiltonSolutionOn`: local solutions through every state
- `hasDerivAt_observable`: `dF/dt = {F, H} + ∂F/∂t`
- `isConserved_iff`: `F` is conserved iff `{F, H} + ∂F/∂t = 0`
- `isConserved_energy`: conservation of energy for a time-independent `H`
- `IsConserved.poissonBracket`: Poisson's theorem

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §42
-/

@[expose] public section

open PhysicsMath.Mathematics Set
open scoped ContDiff Topology

namespace PhysicsMath.ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The curve `z = (q, p)` solves Hamilton's equations `z' = X_H(z)` at all times in `I`. -/
def IsHamiltonSolutionOn (H : Hamiltonian E) (I : Set ℝ) (z : ℝ → Phase E) : Prop :=
  ∀ t ∈ I, (t, z t) ∈ H.domain ∧ HasDerivAt z (H.vectorField t (z t)) t

/-- A solution for all times is a solution on every set of times. -/
theorem SolvesHamilton.isHamiltonSolutionOn {H : Hamiltonian E} {q : ℝ → E}
    {p : ℝ → StrongDual ℝ E} (h : SolvesHamilton H q p) (I : Set ℝ) :
    IsHamiltonSolutionOn H I fun t => (q t, p t) :=
  fun t _ => (solvesHamilton_iff_hasDerivAt H q p).1 h t

private theorem contDiffAt_poissonTensor_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞ω} {w : F} {g : F → StrongDual ℝ (Phase E)} (hg : ContDiffAt ℝ n g w) :
    ContDiffAt ℝ n (fun w => poissonTensor (g w)) w := by
  simp only [poissonTensor_apply]
  have h1 : ContDiffAt ℝ n
      (fun w => (g w).comp (ContinuousLinearMap.inr ℝ E (StrongDual ℝ E))) w :=
    hg.clm_comp contDiffAt_const
  have h2 : ContDiffAt ℝ n
      (fun w => (g w).comp (ContinuousLinearMap.inl ℝ E (StrongDual ℝ E))) w :=
    hg.clm_comp contDiffAt_const
  exact ((evalDual E).symm.comp_contDiffAt_iff.2 h1).prodMk h2.neg

private theorem hasDerivAt_poissonTensor_comp {t : ℝ} {g : ℝ → StrongDual ℝ (Phase E)}
    {g' : StrongDual ℝ (Phase E)} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => poissonTensor (g s)) (poissonTensor g') t := by
  simp only [poissonTensor_apply]
  have h1 := hg.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ E (StrongDual ℝ E)))
  have h2 := hg.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inl ℝ E (StrongDual ℝ E)))
  simp only [ContinuousLinearMap.comp_zero, add_zero] at h1 h2
  exact (((evalDual E).symm.hasFDerivAt).comp_hasDerivAt t h1).prodMk h2.neg

variable {H : Hamiltonian E}

/-- The Hamiltonian vector field is `C¹` in time and state together. -/
theorem contDiffAt_vectorField {z : ℝ × Phase E} (hz : z ∈ H.domain) :
    ContDiffAt ℝ 1 (fun w : ℝ × Phase E => H.vectorField w.1 w.2) z := by
  have hH : ∀ w ∈ H.domain, fderiv ℝ (H.slice w.1) w.2
      = (fderiv ℝ (fun z : ℝ × E × StrongDual ℝ E => H.toFun z.1 z.2.1 z.2.2) w).comp
          (.inr ℝ ℝ (Phase E)) := fun w hw =>
    (HasFDerivAt.comp (g := fun z : ℝ × E × StrongDual ℝ E => H.toFun z.1 z.2.1 z.2.2)
      (f := fun x : Phase E => (w.1, x)) w.2
      ((H.contDiffAt hw).differentiableAt two_ne_zero).hasFDerivAt
      (hasFDerivAt_prodMk_right w.1 w.2)).fderiv
  have h : ContDiffAt ℝ 1 (fun w : ℝ × Phase E =>
      poissonTensor ((fderiv ℝ (fun z : ℝ × E × StrongDual ℝ E => H.toFun z.1 z.2.1 z.2.2) w).comp
        (.inr ℝ ℝ (Phase E)))) z :=
    contDiffAt_poissonTensor_comp
      (((H.contDiffAt hz).fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.isOpen_domain.mem_nhds hz] with w hw
  rw [Hamiltonian.vectorField, hH w hw]

/-- **Local existence**: through every state of the domain, at every time, passes a solution of
Hamilton's equations defined on an interval around that time. -/
theorem exists_isHamiltonSolutionOn {t₀ : ℝ} {x₀ : Phase E} (h : (t₀, x₀) ∈ H.domain) :
    ∃ ε > (0 : ℝ), ∃ z : ℝ → Phase E, z t₀ = x₀ ∧
      IsHamiltonSolutionOn H (Ioo (t₀ - ε) (t₀ + ε)) z := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- time as an additional variable makes the equation autonomous
  set f : ℝ × Phase E → ℝ × Phase E := fun w => (1, H.vectorField w.1 w.2) with hf
  have hfc : ContDiffAt ℝ 1 f (t₀, x₀) := contDiffAt_const.prodMk (contDiffAt_vectorField h)
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hfc.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have hmem : ∀ᶠ t in 𝓝 t₀, α t ∈ H.domain := by
    have hc : ContinuousAt α t₀ :=
      (hα t₀ ⟨by linarith, by linarith⟩).continuousAt
    exact hc.preimage_mem_nhds (H.isOpen_domain.mem_nhds (by rw [hα0]; exact h))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hmem
  rw [Real.ball_eq_Ioo] at hball
  set r := min ε δ with hr
  have hr0 : 0 < r := lt_min hε hδ
  have hsubε : Ioo (t₀ - r) (t₀ + r) ⊆ Ioo (t₀ - ε) (t₀ + ε) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε δ]) (by linarith [min_le_left ε δ])
  have hsubδ : Ioo (t₀ - r) (t₀ + r) ⊆ Ioo (t₀ - δ) (t₀ + δ) :=
    Ioo_subset_Ioo (by linarith [min_le_right ε δ]) (by linarith [min_le_right ε δ])
  have htime : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), (α t).1 = t := by
    intro t ht
    have hd : ∀ s ∈ Ioo (t₀ - r) (t₀ + r), HasDerivAt (fun s => (α s).1 - s) 0 s := by
      intro s hs
      have := ((hα s (hsubε hs)).hasFDerivAt.fst.hasDerivAt).sub (hasDerivAt_id s)
      exact this.congr_deriv (by simp [hf])
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) ht (⟨by linarith, by linarith⟩ : t₀ ∈ Ioo (t₀ - r) (t₀ + r))
    rw [hα0] at this
    simp only [sub_self] at this
    linarith
  refine ⟨r, hr0, fun t => (α t).2, by simp [hα0], fun t ht => ?_⟩
  have heq : α t = (t, (α t).2) := Prod.ext (htime t ht) rfl
  refine ⟨heq ▸ hball t (hsubδ ht), ?_⟩
  have := (hα t (hsubε ht)).hasFDerivAt.snd.hasDerivAt
  simpa [hf, htime t ht] using this

/-- The observable `F` is **conserved** by `H`: it is constant along every solution of Hamilton's
equations, on every open time interval. -/
def IsConserved (H : Hamiltonian E) (F : ℝ → Phase E → ℝ) : Prop :=
  ∀ (I : Set ℝ) (z : ℝ → Phase E), IsOpen I → IsPreconnected I → IsHamiltonSolutionOn H I z →
    ∀ t₁ ∈ I, ∀ t₂ ∈ I, F t₁ (z t₁) = F t₂ (z t₂)

section Observable

variable {F : ℝ → Phase E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The derivative of an observable at fixed time, from its derivative in both variables. -/
theorem fderiv_observable {t : ℝ} {x : Phase E}
    (hF : DifferentiableAt ℝ (fun w : ℝ × Phase E => F w.1 w.2) (t, x)) :
    fderiv ℝ (F t) x
      = (fderiv ℝ (fun w : ℝ × Phase E => F w.1 w.2) (t, x)).comp (.inr ℝ ℝ (Phase E)) :=
  (HasFDerivAt.comp (g := fun w : ℝ × Phase E => F w.1 w.2) (f := fun y : Phase E => (t, y)) x
    hF.hasFDerivAt (hasFDerivAt_prodMk_right t x)).fderiv

omit [FiniteDimensional ℝ E] in
/-- The partial time derivative of an observable, from its derivative in both variables. -/
theorem deriv_observable {t : ℝ} {x : Phase E}
    (hF : DifferentiableAt ℝ (fun w : ℝ × Phase E => F w.1 w.2) (t, x)) :
    deriv (fun s => F s x) t = fderiv ℝ (fun w : ℝ × Phase E => F w.1 w.2) (t, x) (1, 0) := by
  have h : HasDerivAt (fun s => F s x)
      (fderiv ℝ (fun w : ℝ × Phase E => F w.1 w.2) (t, x) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (l := fun w : ℝ × Phase E => F w.1 w.2)
      (f := fun s : ℝ => (s, x)) t hF.hasFDerivAt
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact h.deriv

/-- **The equation of motion of an observable**: `dF/dt = {F, H} + ∂F/∂t` along a solution of
Hamilton's equations. -/
theorem hasDerivAt_observable {I : Set ℝ} {z : ℝ → Phase E} (hz : IsHamiltonSolutionOn H I z)
    {t : ℝ} (ht : t ∈ I)
    (hF : DifferentiableAt ℝ (fun w : ℝ × Phase E => F w.1 w.2) (t, z t)) :
    HasDerivAt (fun s => F s (z s))
      (poissonBracket (F t) (H.slice t) (z t) + deriv (fun s => F s (z t)) t) t := by
  have h : HasDerivAt (fun s => F s (z s))
      (fderiv ℝ (fun w : ℝ × Phase E => F w.1 w.2) (t, z t) (1, H.vectorField t (z t))) t :=
    HasFDerivAt.comp_hasDerivAt (l := fun w : ℝ × Phase E => F w.1 w.2)
      (f := fun s : ℝ => (s, z s)) t hF.hasFDerivAt ((hasDerivAt_id t).prodMk (hz t ht).2)
  refine h.congr_deriv ?_
  rw [deriv_observable hF, poissonBracket, bracket, fderiv_observable hF]
  change _ = fderiv ℝ (fun w : ℝ × Phase E => F w.1 w.2) (t, z t)
      (0, H.vectorField t (z t)) + _
  rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]

/-- `F` is conserved if and only if `{F, H} + ∂F/∂t = 0` on the domain of `H`. -/
theorem isConserved_iff
    (hF : ∀ w ∈ H.domain, DifferentiableAt ℝ (fun w : ℝ × Phase E => F w.1 w.2) w) :
    IsConserved H F ↔ ∀ t x, (t, x) ∈ H.domain →
      poissonBracket (F t) (H.slice t) x + deriv (fun s => F s x) t = 0 := by
  constructor
  · intro h t x hx
    obtain ⟨ε, hε, z, hz0, hz⟩ := exists_isHamiltonSolutionOn hx
    have ht : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    have hd := hasDerivAt_observable hz ht (hF _ (hz t ht).1)
    have hconst : (fun s => F s (z s)) =ᶠ[𝓝 t] fun _ => F t (z t) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact h _ _ isOpen_Ioo isPreconnected_Ioo hz s hs t ht
    have := hd.unique ((hasDerivAt_const t (F t (z t))).congr_of_eventuallyEq hconst)
    rwa [hz0] at this
  · intro h I z hI hI' hz t₁ ht₁ t₂ ht₂
    have hd : ∀ s ∈ I, HasDerivAt (fun s => F s (z s)) 0 s := fun s hs => by
      have := hasDerivAt_observable hz hs (hF _ (hz s hs).1)
      rwa [h s (z s) (hz s hs).1] at this
    exact hI.is_const_of_deriv_eq_zero hI' (fun s hs => (hd s hs).differentiableAt
      |>.differentiableWithinAt) (fun s hs => (hd s hs).deriv) ht₁ ht₂

omit [FiniteDimensional ℝ E] in
/-- A time-independent observable has no partial time derivative. -/
theorem deriv_const_observable (G : Phase E → ℝ) (x : Phase E) (t : ℝ) :
    deriv (fun _ : ℝ => G x) t = 0 :=
  deriv_const _ _

/-- A time-independent observable is conserved if and only if `{F, H} = 0`. -/
theorem isConserved_iff_bracket_eq_zero {G : Phase E → ℝ}
    (hG : ∀ w ∈ H.domain, DifferentiableAt ℝ G w.2) :
    IsConserved H (fun _ => G) ↔
      ∀ t x, (t, x) ∈ H.domain → poissonBracket G (H.slice t) x = 0 := by
  rw [isConserved_iff (F := fun _ => G) fun w hw => (hG w hw).comp w differentiableAt_snd]
  simp only [deriv_const, add_zero]

end Observable

/-- **Conservation of energy**: if `H` does not depend on time, it is conserved. The hypothesis
says that `H` takes the same value at two times whenever both states are in the domain. -/
theorem isConserved_energy
    (hH : ∀ (s t : ℝ) (q : E) (p : StrongDual ℝ E), (s, q, p) ∈ H.domain →
      (t, q, p) ∈ H.domain → H.toFun s q p = H.toFun t q p) :
    IsConserved H H.slice := by
  have hd : ∀ w ∈ H.domain,
      DifferentiableAt ℝ (fun w : ℝ × Phase E => H.slice w.1 w.2) w :=
    fun w hw => (H.contDiffAt hw).differentiableAt two_ne_zero
  rw [isConserved_iff hd]
  intro t x hx
  have hnhds : ∀ᶠ s in 𝓝 t, (s, x) ∈ H.domain :=
    (H.isOpen_domain.preimage (by fun_prop : Continuous fun s : ℝ => (s, x))).mem_nhds hx
  have hconst : (fun s => H.slice s x) =ᶠ[𝓝 t] fun _ => H.slice t x :=
    hnhds.mono fun s hs => hH s t _ _ hs hx
  rw [hconst.deriv_eq, deriv_const, add_zero, poissonBracket_self]

section Poisson

variable {F G : ℝ → Phase E → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_observable_slice {t : ℝ} {x : Phase E}
    (hF : ContDiffAt ℝ 2 (fun w : ℝ × Phase E => F w.1 w.2) (t, x)) : ContDiffAt ℝ 2 (F t) x :=
  hF.comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- The bracket of two `C²` observables is differentiable in time and state together. -/
theorem differentiableAt_bracket_observable {t : ℝ} {x : Phase E}
    (hF : ContDiffAt ℝ 2 (fun w : ℝ × Phase E => F w.1 w.2) (t, x))
    (hG : ContDiffAt ℝ 2 (fun w : ℝ × Phase E => G w.1 w.2) (t, x)) :
    DifferentiableAt ℝ (fun w : ℝ × Phase E => poissonBracket (F w.1) (G w.1) w.2) (t, x) := by
  have hF' := hasFDerivAt_fderiv_of_contDiffAt hF
  have hG' := hasFDerivAt_fderiv_of_contDiffAt hG
  have h : DifferentiableAt ℝ (fun w : ℝ × Phase E =>
      (fderiv ℝ (fun w : ℝ × Phase E => F w.1 w.2) w).comp (.inr ℝ ℝ (Phase E))
        (poissonTensor ((fderiv ℝ (fun w : ℝ × Phase E => G w.1 w.2) w).comp
          (.inr ℝ ℝ (Phase E))))) (t, x) :=
    (hF'.differentiableAt.clm_comp (differentiableAt_const _)).clm_apply
      ((contDiffAt_poissonTensor_comp (n := 1) ((hG.fderiv_right (m := 1) (by norm_num)).clm_comp
        contDiffAt_const)).differentiableAt one_ne_zero)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hF.eventually (by simp), hG.eventually (by simp)] with w hFw hGw
  rw [poissonBracket, bracket, fderiv_observable (hFw.differentiableAt two_ne_zero),
    fderiv_observable (hGw.differentiableAt two_ne_zero)]

/-- `∂{F, G}/∂t = {∂F/∂t, G} + {F, ∂G/∂t}` for `C²` observables. -/
theorem deriv_bracket_observable {t : ℝ} {x : Phase E}
    (hF : ContDiffAt ℝ 2 (fun w : ℝ × Phase E => F w.1 w.2) (t, x))
    (hG : ContDiffAt ℝ 2 (fun w : ℝ × Phase E => G w.1 w.2) (t, x)) :
    deriv (fun s => poissonBracket (F s) (G s) x) t
      = poissonBracket (fun y => deriv (fun s => F s y) t) (G t) x
        + poissonBracket (F t) (fun y => deriv (fun s => G s y) t) x := by
  -- the `x`-derivative of `∂F/∂t` is the `t`-derivative of `∂F/∂x`
  have mixed : ∀ {K : ℝ → Phase E → ℝ},
      ContDiffAt ℝ 2 (fun w : ℝ × Phase E => K w.1 w.2) (t, x) →
      HasDerivAt (fun s => fderiv ℝ (K s) x)
        (fderiv ℝ (fun y => deriv (fun s => K s y) t) x) t := by
    intro K hK
    set D := fderiv ℝ (fderiv ℝ fun w : ℝ × Phase E => K w.1 w.2) (t, x)
    have hK' : HasFDerivAt (fderiv ℝ fun w : ℝ × Phase E => K w.1 w.2) D (t, x) :=
      hasFDerivAt_fderiv_of_contDiffAt hK
    have hev := hK.eventually (by simp)
    have h1 : HasDerivAt (fun s => (fderiv ℝ (fun w : ℝ × Phase E => K w.1 w.2) (s, x)).comp
        (.inr ℝ ℝ (Phase E))) ((D (1, 0)).comp (.inr ℝ ℝ (Phase E))) t := by
      have h0 : HasDerivAt (fun s => fderiv ℝ (fun w : ℝ × Phase E => K w.1 w.2) (s, x))
          (D (1, 0)) t :=
        HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ fun w : ℝ × Phase E => K w.1 w.2)
          (f := fun s : ℝ => (s, x)) t hK' ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
      simpa using h0.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ (Phase E)))
    have h2 : HasFDerivAt (fun y => fderiv ℝ (fun w : ℝ × Phase E => K w.1 w.2) (t, y) (1, 0))
        ((D (1, 0)).comp (.inr ℝ ℝ (Phase E))) x := by
      have h0 := (HasFDerivAt.comp (g := fderiv ℝ fun w : ℝ × Phase E => K w.1 w.2)
        (f := fun y : Phase E => (t, y)) x hK' (hasFDerivAt_prodMk_right t x)).clm_apply
        (hasFDerivAt_const ((1, 0) : ℝ × Phase E) x)
      refine h0.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      have symm := (hK.isSymmSndFDerivAt (by simp)).eq (0, v) (1, 0)
      simpa using symm
    have hderiv : (fun y => deriv (fun s => K s y) t)
        =ᶠ[𝓝 x] fun y => fderiv ℝ (fun w : ℝ × Phase E => K w.1 w.2) (t, y) (1, 0) := by
      have := (Continuous.prodMk_right t).continuousAt.eventually hev
      filter_upwards [this] with y hy
      exact deriv_observable (hy.differentiableAt two_ne_zero)
    have hslice : (fun s => fderiv ℝ (K s) x)
        =ᶠ[𝓝 t] fun s => (fderiv ℝ (fun w : ℝ × Phase E => K w.1 w.2) (s, x)).comp
          (.inr ℝ ℝ (Phase E)) := by
      have := (Continuous.prodMk_left x).continuousAt.eventually hev
      filter_upwards [this] with s hs
      exact fderiv_observable (hs.differentiableAt two_ne_zero)
    rw [hderiv.fderiv_eq, h2.fderiv]
    exact h1.congr_of_eventuallyEq hslice
  have h := (mixed hF).clm_apply (hasDerivAt_poissonTensor_comp (mixed hG))
  exact h.deriv

/-- **Poisson's theorem**: the Poisson bracket of two conserved quantities is conserved. The
observables may depend on time, and are assumed to be `C²`. -/
theorem IsConserved.poissonBracket
    (hF : ∀ w ∈ H.domain, ContDiffAt ℝ 2 (fun w : ℝ × Phase E => F w.1 w.2) w)
    (hG : ∀ w ∈ H.domain, ContDiffAt ℝ 2 (fun w : ℝ × Phase E => G w.1 w.2) w)
    (hFc : IsConserved H F) (hGc : IsConserved H G) :
    IsConserved H fun t => PhysicsMath.ClassicalMechanics.poissonBracket (F t) (G t) := by
  rw [isConserved_iff fun w hw => (hF w hw).differentiableAt two_ne_zero] at hFc
  rw [isConserved_iff fun w hw => (hG w hw).differentiableAt two_ne_zero] at hGc
  rw [isConserved_iff fun w hw => differentiableAt_bracket_observable (hF w hw) (hG w hw)]
  intro t x hx
  have hFx := contDiffAt_observable_slice (hF _ hx)
  have hGx := contDiffAt_observable_slice (hG _ hx)
  have hHx := H.contDiffAt_slice hx
  have hnhds : ∀ᶠ y in 𝓝 x, (t, y) ∈ H.domain :=
    (H.isOpen_domain.preimage (Continuous.prodMk_right t)).mem_nhds hx
  have key : ∀ K : ℝ → Phase E → ℝ,
      (∀ t x, (t, x) ∈ H.domain → PhysicsMath.ClassicalMechanics.poissonBracket (K t)
        (H.slice t) x + deriv (fun s => K s x) t = 0) →
      (fun y => deriv (fun s => K s y) t)
        =ᶠ[𝓝 x] fun y => (-1) * bracket poissonTensor (K t) (H.slice t) y := by
    intro K hK
    filter_upwards [hnhds] with y hy
    linarith [hK t y hy]
  have hFt := key F hFc
  have hGt := key G hGc
  have hFH : DifferentiableAt ℝ (bracket poissonTensor (F t) (H.slice t)) x :=
    (hasFDerivAt_bracket hFx hHx).differentiableAt
  have hGH : DifferentiableAt ℝ (bracket poissonTensor (G t) (H.slice t)) x :=
    (hasFDerivAt_bracket hGx hHx).differentiableAt
  have hHF : DifferentiableAt ℝ (bracket poissonTensor (H.slice t) (F t)) x :=
    (hasFDerivAt_bracket hHx hFx).differentiableAt
  have h1 : PhysicsMath.ClassicalMechanics.poissonBracket
      (fun y => deriv (fun s => F s y) t) (G t) x
      = bracket poissonTensor (bracket poissonTensor (H.slice t) (F t)) (G t) x := by
    have hf : (fun y => deriv (fun s => F s y) t)
        =ᶠ[𝓝 x] bracket poissonTensor (H.slice t) (F t) := by
      filter_upwards [hFt] with y hy
      rw [hy, bracket_antisymm poissonTensor_antisymm (H.slice t), neg_one_mul]
    change fderiv ℝ (fun y => deriv (fun s => F s y) t) x _ = _
    rw [hf.fderiv_eq]
    rfl
  have h2 : PhysicsMath.ClassicalMechanics.poissonBracket (F t)
      (fun y => deriv (fun s => G s y) t) x
      = bracket poissonTensor (bracket poissonTensor (G t) (H.slice t)) (F t) x := by
    change bracket poissonTensor (F t) (fun y => deriv (fun s => G s y) t) x = _
    have : bracket poissonTensor (F t) (fun y => deriv (fun s => G s y) t) x
        = bracket poissonTensor (F t)
          (fun y => (-1) * bracket poissonTensor (G t) (H.slice t) y) x := by
      simp only [bracket, hGt.fderiv_eq]
    rw [this, bracket_smul_right _ hGH, bracket_antisymm poissonTensor_antisymm (F t),
      neg_one_mul, neg_neg]
  rw [deriv_bracket_observable (hF _ hx) (hG _ hx), h1, h2]
  have jacobi := bracket_jacobi poissonTensor_antisymm hFx hGx hHx
  change bracket poissonTensor (bracket poissonTensor (F t) (G t)) (H.slice t) x + _ = 0
  linarith

end Poisson

end PhysicsMath.ClassicalMechanics
