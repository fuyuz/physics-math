module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PhysicsMath.Mathematics.GaussianIntegrationByParts

/-!
# The zeros of a polynomial have Gaussian measure zero

A polynomial in real variables with complex coefficients that is not zero vanishes only with
probability zero at independent standard Gaussian variables. Pure mathematics; no physical
assumption is used.

## Main results
- `ae_eval_ne_zero_stdGaussianPi`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial

namespace PhysicsMath.Mathematics

private theorem ae_eval_ne_zero_fin : ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), P ≠ 0 →
    ∀ᵐ g ∂stdGaussianPi (Fin n), eval (fun i => (g i : ℂ)) P ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro P hP
    refine .of_forall fun g h => hP ?_
    rw [eq_C_of_isEmpty P] at h ⊢
    rw [eval_C] at h
    rw [h, C_0]
  | succ n ih =>
    intro P hP
    set Q := finSuccEquiv ℂ n P with hQ
    have hQ0 : Q ≠ 0 := fun h => hP ((finSuccEquiv ℂ n).injective (by rw [← hQ, h, map_zero]))
    obtain ⟨d, hd⟩ := Polynomial.support_nonempty.2 hQ0
    rw [Polynomial.mem_support_iff] at hd
    have h := ih (Q.coeff d) hd
    have hev : ∀ (x : ℝ) (t : Fin n → ℝ),
        eval (fun i => ((Fin.cons (α := fun _ => ℝ) x t i : ℝ) : ℂ)) P
          = Polynomial.eval (x : ℂ) (Q.map (eval fun i => (t i : ℂ))) := by
      intro x t
      have e : (fun i => ((Fin.cons (α := fun _ => ℝ) x t i : ℝ) : ℂ))
          = Fin.cons (x : ℂ) fun i => (t i : ℂ) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp
      rw [e, eval_eq_eval_mv_eval']
    have hsec : ∀ᵐ t ∂stdGaussianPi (Fin n), ∀ᵐ x ∂gaussianReal 0 1,
        eval (fun i => ((Fin.cons (α := fun _ => ℝ) x t i : ℝ) : ℂ)) P ≠ 0 := by
      filter_upwards [h] with t ht
      have hR : Q.map (eval fun i => (t i : ℂ)) ≠ 0 := fun h0 => ht (by
        have := congrArg (fun R : Polynomial ℂ => R.coeff d) h0
        simpa [Polynomial.coeff_map] using this)
      have hfin : {x : ℝ | (Q.map (eval fun i => (t i : ℂ))).IsRoot (x : ℂ)}.Finite :=
        (Polynomial.finite_setOfPred_isRoot hR).preimage Complex.ofReal_injective.injOn
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      filter_upwards [hfin.countable.ae_notMem _] with x hx
      rw [hev]
      exact hx
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with he
    have hs : MeasurableSet {p : ℝ × (Fin n → ℝ) |
        eval (fun i => ((Fin.cons (α := fun _ => ℝ) p.1 p.2 i : ℝ) : ℂ)) P ≠ 0} := by
      simp only [hev]
      have hc : Continuous fun p : ℝ × (Fin n → ℝ) =>
          eval (fun i => ((Fin.cons (α := fun _ => ℝ) p.1 p.2 i : ℝ) : ℂ)) P := by
        refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using Complex.continuous_ofReal.comp' continuous_fst
        · simp only [Fin.cons_succ]
          fun_prop
      simp only [hev] at hc
      exact (isOpen_ne.preimage hc).measurableSet
    have hprod : ∀ᵐ p ∂(gaussianReal 0 1).prod (stdGaussianPi (Fin n)),
        eval (fun i => ((Fin.cons (α := fun _ => ℝ) p.1 p.2 i : ℝ) : ℂ)) P ≠ 0 := by
      refine (Measure.ae_prod_iff_ae_ae hs).2 ((Measure.ae_ae_comm ?_).2 hsec)
      exact hs
    have h' := hmp.quasiMeasurePreserving.ae hprod
    refine h'.mono fun g hg => ?_
    have hg' : Fin.cons (α := fun _ => ℝ) (e g).1 (e g).2 = g := by
      simp only [he, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero,
        Fin.consEquiv_symm_apply]
      exact Fin.cons_self_tail g
    rwa [hg'] at hg

/-- **A polynomial that is not zero vanishes with probability zero** at independent standard
Gaussian variables. -/
theorem ae_eval_ne_zero_stdGaussianPi {κ : Type*} [Fintype κ] {P : MvPolynomial κ ℂ}
    (hP : P ≠ 0) : ∀ᵐ g ∂stdGaussianPi κ, eval (fun k => (g k : ℂ)) P ≠ 0 := by
  set e := Fintype.equivFin κ
  have h := ae_eval_ne_zero_fin _ (rename e P) fun h =>
    hP ((rename_injective e e.injective) (by rw [h, map_zero]))
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card κ) => gaussianReal 0 1) e
  have hinv := (MeasurePreserving.symm _ hmp).quasiMeasurePreserving
  have hmap : ∀ᵐ g ∂stdGaussianPi κ,
      eval (fun i => ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) e g i : ℝ) : ℂ))
        (rename e P) ≠ 0 :=
    hmp.quasiMeasurePreserving.ae h
  refine hmap.mono fun g hg => ?_
  rw [eval_rename] at hg
  have e' : ((fun i => ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) e g i : ℝ) : ℂ)) ∘ e)
      = fun k => (g k : ℂ) := by
    funext k
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rwa [e'] at hg

end PhysicsMath.Mathematics
