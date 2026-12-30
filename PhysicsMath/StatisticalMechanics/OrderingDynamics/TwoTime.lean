module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.Moves
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Expectations

/-!
# Two-time functions of a jump process

The observables of a jump process with rates that do not depend on time evolve with the semigroup
`P_τ = e^{τL}`, `(L f) x = ∑_y r x y (f y - f x)`: `⟨f(X_t)⟩ = ⟨(P_{t-s} f)(X_s)⟩`. With it the
two-time function `⟨f(t) g(s)⟩` is defined.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process. That the joint mean of
`f` at the time `t` and `g` at the time `s ≤ t` is `∑_x p_s x g x (P_{t-s} f) x` is the Markov
property of the process; it is the definition `twoTime` here.

## Main definitions
- `backwardOp r`: the generator `L` on observables
- `transitionOp r τ`: the semigroup `P_τ`
- `twoTime r p f g t s`: `⟨f(t) g(s)⟩`

## Main results
- `hasDerivAt_transitionOp`, `transitionOp_unique`, `eq_transitionOp_of_hasDerivWithinAt`
- `solvesMasterEquation_comp_equiv`, `apply_equiv_eq_of_solves`: symmetries of the rates
- `hasDerivWithinAt_sum_mul_transitionOp`: the comparison of two processes (Duhamel's formula)
- `backwardOp_moveRates`: the generator of rates given by moves
- `transitionOp_comp_of_invariant`: a symmetry of the rates commutes with the semigroup
- `sum_mul_eq_transitionOp`: `∑ p_t f = ∑ p_s (P_{t-s} f)`
-/

@[expose] public section

open Finset Set NormedSpace
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open StochasticThermodynamics

variable {ι : Type*} [Fintype ι]

/-- The generator on observables, `(L f) x = ∑_y r x y (f y - f x)`. -/
noncomputable def backwardOp (r : ι → ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f x => ∑ y, r x y * (f y - f x)
      map_add' := fun f g => by
        funext x
        simp only [Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by ring
      map_smul' := fun c f => by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun y _ => by ring }

theorem backwardOp_apply (r : ι → ι → ℝ) (f : ι → ℝ) (x : ι) :
    backwardOp r f x = ∑ y, r x y * (f y - f x) := (rfl)

/-- The generator of rates that are given by moves. -/
theorem backwardOp_moveRates {μ : Type*} [Fintype μ] [DecidableEq ι] (f : μ → ι → ι)
    (c : μ → ι → ℝ) (g : ι → ℝ) (x : ι) :
    backwardOp (ExclusionProcesses.moveRates f c) g x
      = ExclusionProcesses.generatorOn f c g x := by
  rw [backwardOp_apply, ExclusionProcesses.sum_moveRates_mul_sub]

/-- The semigroup `P_τ = e^{τL}` of the observables. -/
noncomputable def transitionOp (r : ι → ι → ℝ) (τ : ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  exp (τ • backwardOp r)

theorem transitionOp_zero (r : ι → ι → ℝ) (f : ι → ℝ) : transitionOp r 0 f = f := by
  rw [transitionOp, zero_smul, exp_zero]
  rfl

theorem hasDerivAt_transitionOp (r : ι → ι → ℝ) (f : ι → ℝ) (τ : ℝ) :
    HasDerivAt (fun τ => transitionOp r τ f) (backwardOp r (transitionOp r τ f)) τ := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (backwardOp r) τ
  exact h.clm_apply (hasDerivAt_const τ f) |>.congr_deriv (by
    rw [map_zero, add_zero, mul_apply_eq_comp]
    rfl)

theorem continuous_transitionOp (r : ι → ι → ℝ) (f : ι → ℝ) :
    Continuous fun τ => transitionOp r τ f :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_transitionOp r f τ).continuousAt

/-- `P_τ f` is the only solution of `u' = L u` with `u(0) = f`. -/
theorem transitionOp_unique {r : ι → ι → ℝ} {u : ℝ → ι → ℝ} {f : ι → ℝ} (h0 : u 0 = f)
    (hu : ∀ τ, HasDerivAt u (backwardOp r (u τ)) τ) (τ : ℝ) : u τ = transitionOp r τ f := by
  refine congrFun (ODE_solution_unique_univ (v := fun _ x => backwardOp r x)
    (s := fun _ => univ) (K := ‖backwardOp r‖₊) (t₀ := 0)
    (fun _ => (backwardOp r).lipschitzWith.lipschitzOnWith) (fun τ => ⟨hu τ, mem_univ _⟩)
    (g := fun τ => transitionOp r τ f) (fun τ => ⟨hasDerivAt_transitionOp r f τ, mem_univ _⟩)
    (by rw [h0, transitionOp_zero])) τ

/-- **A symmetry of the rates commutes with the semigroup.** -/
theorem transitionOp_comp_of_invariant {r : ι → ι → ℝ} (e : ι ≃ ι)
    (he : ∀ x y, r (e x) (e y) = r x y) (f : ι → ℝ) (τ : ℝ) :
    transitionOp r τ (f ∘ e) = transitionOp r τ f ∘ e := by
  refine (transitionOp_unique (u := fun τ => transitionOp r τ f ∘ e)
    (by simp only [transitionOp_zero]) (fun τ => hasDerivAt_pi.2 fun x => ?_) τ).symm
  refine (hasDerivAt_pi.1 (hasDerivAt_transitionOp r f τ) (e x)).congr_deriv ?_
  simp only [backwardOp_apply, Function.comp_apply]
  rw [← Equiv.sum_comp e]
  simp only [he]

variable [DecidableEq ι]

/-- **A symmetry of the rates maps solutions of the master equation to solutions.** -/
theorem solvesMasterEquation_comp_equiv {r : ι → ι → ℝ} {p : ℝ → ι → ℝ} {s : Set ℝ} (e : ι ≃ ι)
    (he : ∀ x y, r (e x) (e y) = r x y) (hp : SolvesMasterEquation (fun _ => r) p s) :
    SolvesMasterEquation (fun _ => r) (fun t x => p t (e x)) s := by
  intro t ht x
  refine (hp t ht (e x)).congr_deriv ?_
  unfold masterRHS
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun y _ => ?_
  simp only [flux, e.injective.eq_iff, he]

/-- **A symmetry of the rates and of the initial distribution stays a symmetry.** -/
theorem apply_equiv_eq_of_solves {r : ι → ι → ℝ} {p : ℝ → ι → ℝ} (e : ι ≃ ι)
    (he : ∀ x y, r (e x) (e y) = r x y) (hp : SolvesMasterEquation (fun _ => r) p (Ici 0))
    (h0 : ∀ x, p 0 (e x) = p 0 x) {t : ℝ} (ht : 0 ≤ t) (x : ι) : p t (e x) = p t x := by
  have h := eq_of_solves (r := fun _ => r) (τ := t) (fun _ _ => continuousOn_const)
    (p := fun u x => p u (e x)) (q := p)
    (fun u hu x => (solvesMasterEquation_comp_equiv e he hp u hu.1 x).mono Icc_subset_Ici_self)
    (fun u hu x => (hp u hu.1 x).mono Icc_subset_Ici_self) (funext h0) t ⟨ht, le_rfl⟩
  exact congrFun h x

omit [DecidableEq ι] in
/-- `P_t f` is the only solution of `u' = L u` with `u(0) = f` at the times `t ≥ 0`. -/
theorem eq_transitionOp_of_hasDerivWithinAt {r : ι → ι → ℝ} {u : ℝ → ι → ℝ}
    (hu : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt u (backwardOp r (u τ)) (Ici 0) τ) {t : ℝ}
    (ht : 0 ≤ t) : u t = transitionOp r t (u 0) := by
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ x => backwardOp r x)
    (s := fun _ => univ) (K := ‖backwardOp r‖₊) (a := 0) (b := t)
    (g := fun τ => transitionOp r τ (u 0))
    (fun _ _ => (backwardOp r).lipschitzWith.lipschitzOnWith)
    (fun τ hτ => (hu τ hτ.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun τ hτ => (hu τ hτ.1).mono (Ici_subset_Ici.2 hτ.1)) (fun _ _ => mem_univ _)
    (fun τ _ => (hasDerivAt_transitionOp r (u 0) τ).continuousAt.continuousWithinAt)
    (fun τ _ => (hasDerivAt_transitionOp r (u 0) τ).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (by rw [transitionOp_zero]) ⟨ht, le_rfl⟩

/-- The master equation tested with an observable: `∑ p' f = ∑ p (L f)`. -/
theorem sum_masterRHS_mul_backward (r : ι → ι → ℝ) (p f : ι → ℝ) :
    ∑ x, masterRHS r p x * f x = ∑ x, p x * backwardOp r f x := by
  rw [sum_masterRHS_mul_eq]
  refine sum_congr rfl fun x _ => ?_
  rw [backwardOp_apply, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold flux
  split_ifs with h
  · simp [h]
  · rw [mul_assoc]

/-- The evolved observable of the rates `r`, averaged over a solution with the rates `q`, changes by
the difference of the two generators. -/
theorem hasDerivWithinAt_sum_mul_transitionOp {r : ι → ι → ℝ} {q : ℝ → ι → ι → ℝ}
    {p : ℝ → ι → ℝ} {s : Set ℝ} (hp : SolvesMasterEquation q p s) (f : ι → ℝ) (t : ℝ) {u : ℝ}
    (hu : u ∈ s) :
    HasDerivWithinAt (fun u => ∑ x, p u x * transitionOp r (t - u) f x)
      (∑ x, p u x * ∑ y, (q u x y - r x y)
        * (transitionOp r (t - u) f y - transitionOp r (t - u) f x)) s u := by
  have hP : ∀ x, HasDerivAt (fun u => transitionOp r (t - u) f x)
      (-(backwardOp r (transitionOp r (t - u) f) x)) u := fun x => by
    have h := (hasDerivAt_pi.1 (hasDerivAt_transitionOp r f (t - u)) x).comp u
      ((hasDerivAt_id u).const_sub t)
    rwa [mul_neg_one] at h
  refine (HasDerivWithinAt.fun_sum fun x _ =>
    (hp u hu x).mul (hP x).hasDerivWithinAt).congr_deriv ?_
  rw [sum_add_distrib, sum_masterRHS_mul_backward, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [backwardOp_apply, sub_mul, sum_sub_distrib]
  ring

/-- **The mean at a later time** is the mean of the evolved observable:
`∑ p_t f = ∑ p_s (P_{t-s} f)` for `0 ≤ s ≤ t`. -/
theorem sum_mul_eq_transitionOp {r : ι → ι → ℝ} {p : ℝ → ι → ℝ}
    {s t : ℝ} (hp : SolvesMasterEquation (fun _ => r) p (Icc 0 t)) (hs : 0 ≤ s) (hst : s ≤ t)
    (f : ι → ℝ) : ∑ x, p t x * f x = ∑ x, p s x * transitionOp r (t - s) f x := by
  set G : ℝ → ℝ := fun u => ∑ x, p u x * transitionOp r (t - u) f x with hG
  have hd : ∀ u ∈ Icc 0 t, HasDerivWithinAt G 0 (Icc 0 t) u := fun u hu =>
    (hasDerivWithinAt_sum_mul_transitionOp hp f t hu).congr_deriv (by simp)
  have h := constant_of_has_deriv_right_zero (a := s) (b := t) (f := G)
    (fun u hu => (hd u ⟨hs.trans hu.1, hu.2⟩).continuousWithinAt.mono
      (Icc_subset_Icc_left hs))
    (fun u hu => (hd u ⟨hs.trans hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hs.trans hu.1, hu.2⟩))
    t ⟨hst, le_rfl⟩
  simp only [hG, sub_self, transitionOp_zero] at h
  exact h

/-- **The two-time function** `⟨f(t) g(s)⟩ = ∑_x p_s x g x (P_{t-s} f) x` for `s ≤ t`. -/
noncomputable def twoTime (r : ι → ι → ℝ) (p : ℝ → ι → ℝ) (f g : ι → ℝ) (t s : ℝ) : ℝ :=
  ∑ x, p s x * (g x * transitionOp r (t - s) f x)

end PhysicsMath.StatisticalMechanics.OrderingDynamics
