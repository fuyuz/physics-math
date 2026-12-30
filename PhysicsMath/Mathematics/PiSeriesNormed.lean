module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import PhysicsMath.Mathematics.PiSeries

/-!
# Absolutely convergent series over functions on a finite type

The analogue of `hasSum_pi_prod` for complex terms.

## Main results
- `hasSum_pi_prod_of_summable_norm`: `∑_{n : κ → α} ∏ₖ fₖ (nₖ) = ∏ₖ ∑ₐ fₖ a` if every `∑ₐ ‖fₖ a‖`
  converges
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {α : Type*}

private theorem summable_norm_pi_prod {κ : Type*} [Fintype κ] {f : κ → α → ℂ}
    (hf : ∀ k, Summable fun a => ‖f k a‖) :
    Summable fun n : κ → α => ‖∏ k, f k (n k)‖ :=
  (hasSum_pi_prod (f := fun k a => ‖f k a‖) hf fun _ _ => norm_nonneg _).summable.congr
    fun _ => (norm_prod _ _).symm

private theorem hasSum_fin_prod_of_summable_norm {d : ℕ} {f : Fin d → α → ℂ}
    (hf : ∀ k, Summable fun a => ‖f k a‖) :
    HasSum (fun n : Fin d → α => ∏ k, f k (n k)) (∏ k, ∑' a, f k a) := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique _
  | succ d ih =>
    have h : HasSum (fun n : Fin d → α => ∏ k : Fin d, f k.succ (n k))
        (∏ k : Fin d, ∑' a, f k.succ a) := ih fun k => hf k.succ
    have h0 : HasSum (f 0) (∑' a, f 0 a) := (hf 0).of_norm.hasSum
    have hn : Summable fun n : Fin d → α => ‖∏ k : Fin d, f k.succ (n k)‖ :=
      summable_norm_pi_prod (f := fun k : Fin d => f k.succ) fun k => hf k.succ
    have hfg : Summable fun x : α × (Fin d → α) => f 0 x.1 * ∏ k : Fin d, f k.succ (x.2 k) :=
      summable_mul_of_summable_norm (ι := α) (ι' := Fin d → α) (R := ℂ) (f := fun a => f 0 a)
        (g := fun n => ∏ k : Fin d, f k.succ (n k)) (hf 0) hn
    have hv : ∑' x : α × (Fin d → α), f 0 x.1 * ∏ k : Fin d, f k.succ (x.2 k)
        = (∑' a, f 0 a) * ∏ k : Fin d, ∑' a, f k.succ a := by
      rw [← h.tsum_eq]
      exact (tsum_mul_tsum_of_summable_norm (ι := α) (ι' := Fin d → α) (R := ℂ)
        (f := fun a => f 0 a) (g := fun n => ∏ k : Fin d, f k.succ (n k)) (hf 0) hn).symm
    have hmul := hv ▸ hfg.hasSum
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv fun _ : Fin (d + 1) => α).hasSum_iff]
    refine hmul.congr_fun fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- The series over all functions `n : κ → α` of a product of absolutely summable terms, one for
each `k : κ`, factorizes. -/
theorem hasSum_pi_prod_of_summable_norm {κ : Type*} [Fintype κ] {f : κ → α → ℂ}
    (hf : ∀ k, Summable fun a => ‖f k a‖) :
    HasSum (fun n : κ → α => ∏ k, f k (n k)) (∏ k, ∑' a, f k a) := by
  let e := Fintype.equivFin κ
  have h := hasSum_fin_prod_of_summable_norm (f := fun i => f (e.symm i)) (fun i => hf _)
  rw [e.symm.prod_comp fun k => ∑' a, f k a] at h
  rw [← (Equiv.arrowCongr e.symm (Equiv.refl α)).hasSum_iff]
  refine h.congr_fun fun n => ?_
  rw [Function.comp_apply, ← e.symm.prod_comp]
  simp

end PhysicsMath.Mathematics
