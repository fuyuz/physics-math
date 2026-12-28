module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The relative entropy on an affine subspace of the orthant (Birch's theorem)

`G(x) = ∑ (x (log (x/a) - 1) + a)` for a positive point `a`. On the intersection of the nonnegative
orthant with `x₀ + S`, where `x₀` is positive and `S` a subspace, `G` attains its minimum at a
positive point; that point is the only positive one with `log (x/a) ⊥ S`. Pure analysis; no
physical assumption is used.

## Main results
- `relEntropy_nonneg`, `relEntropy_term_le`
- `existsUnique_birch`

## References
- M. W. Birch, *Maximum likelihood in three-way contingency tables*, J. R. Stat. Soc. B **25**, 220
  (1963)
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace PhysicsMath.Mathematics

variable {σ : Type*} [Fintype σ]

/-- One term `x (log (x/a) - 1) + a` of the relative entropy. -/
noncomputable def relEntropyTerm (a x : ℝ) : ℝ := x * (log x - log a - 1) + a

/-- The relative entropy `∑ (x (log (x/a) - 1) + a)` of `x` with respect to `a`. -/
noncomputable def relEntropy (a x : σ → ℝ) : ℝ := ∑ s, relEntropyTerm (a s) (x s)

theorem relEntropyTerm_zero (a : ℝ) : relEntropyTerm a 0 = a := by
  simp [relEntropyTerm]

theorem continuous_relEntropyTerm (a : ℝ) : Continuous (relEntropyTerm a) := by
  have h : relEntropyTerm a = fun x => x * log x - x * (log a + 1) + a := by
    funext x
    rw [relEntropyTerm]
    ring
  rw [h]
  exact (continuous_mul_log.sub (continuous_id.mul continuous_const)).add continuous_const

theorem continuous_relEntropy (a : σ → ℝ) : Continuous (relEntropy a) :=
  continuous_finsetSum _ fun s _ => (continuous_relEntropyTerm (a s)).comp (continuous_apply s)

/-- The tangent inequality `y - x ≥ x (log y - log x)` in the form used here. -/
theorem relEntropyTerm_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : 0 ≤ relEntropyTerm a x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [relEntropyTerm_zero]
    exact ha.le
  have h := log_le_sub_one_of_pos (div_pos ha hx)
  rw [log_div ha.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at h
  rw [relEntropyTerm]
  linarith

theorem relEntropy_nonneg {a x : σ → ℝ} (ha : ∀ s, 0 < a s) (hx : ∀ s, 0 ≤ x s) :
    0 ≤ relEntropy a x :=
  Finset.sum_nonneg fun s _ => relEntropyTerm_nonneg (ha s) (hx s)

/-- Each term of the relative entropy bounds its argument: `x ≤ G + e² a`. -/
theorem relEntropyTerm_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ≤ relEntropyTerm a x + exp 2 * a := by
  have he : 0 < exp 2 * a := mul_pos (exp_pos _) ha
  have h := relEntropyTerm_nonneg he hx
  rw [relEntropyTerm, log_mul (exp_pos _).ne' ha.ne', log_exp] at h
  rw [relEntropyTerm]
  nlinarith

theorem convexOn_relEntropyTerm (a : ℝ) : ConvexOn ℝ (Ici 0) (relEntropyTerm a) := by
  have h : relEntropyTerm a = (fun x => x * log x) + fun x => (-(log a + 1)) * x + a := by
    funext x
    rw [Pi.add_apply, relEntropyTerm]
    ring
  rw [h]
  refine convexOn_mul_log.add ⟨convex_Ici 0, fun x _ y _ u v _ _ huv => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  linear_combination (-a) * huv

theorem hasDerivAt_relEntropyTerm (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (relEntropyTerm a) (log x - log a) x := by
  have h := ((hasDerivAt_id x).mul
    (((hasDerivAt_log hx).sub_const (log a)).sub_const 1)).add_const a
  refine h.congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

/-- At a minimum along the directions of `S` at a positive point, `log (x/a) ⊥ S`. -/
private theorem sum_mul_log_eq_zero_of_isMin {a x v : σ → ℝ} (hx : ∀ s, 0 < x s)
    (hmin : ∀ t : ℝ, (∀ s, 0 ≤ x s + t * v s) → relEntropy a x ≤ relEntropy a (x + t • v)) :
    ∑ s, v s * (log (x s) - log (a s)) = 0 := by
  have hloc : IsLocalMin (fun t : ℝ => relEntropy a (x + t • v)) 0 := by
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ s, 0 ≤ x s + t * v s := by
      refine eventually_all.mpr fun s => ?_
      have h : Tendsto (fun t : ℝ => x s + t * v s) (𝓝 0) (𝓝 (x s)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by rw [zero_mul, add_zero])
      exact (h.eventually_const_lt (hx s)).mono fun _ => le_of_lt
    refine hpos.mono fun t ht => ?_
    simp only [zero_smul, add_zero]
    exact hmin t ht
  refine hloc.hasDerivAt_eq_zero (HasDerivAt.fun_sum fun s _ => ?_)
  have h1 : HasDerivAt (fun t : ℝ => x s + t * v s) (v s) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v s)).const_add (x s)
  have h2 := (hasDerivAt_relEntropyTerm (a s) (x := x s + 0 * v s)
    (by simpa using (hx s).ne')).comp (0 : ℝ) h1
  refine h2.congr_deriv ?_
  rw [zero_mul, add_zero, mul_comm]

/-- A minimizer of the relative entropy on `(x₀ + S) ∩ orthant` is positive if `x₀` is. -/
private theorem pos_of_isMin {a x x₀ : σ → ℝ} (hx₀ : ∀ s, 0 < x₀ s)
    (hx : ∀ s, 0 ≤ x s)
    (hmin : ∀ t ∈ Ioc (0 : ℝ) 1, relEntropy a x ≤ relEntropy a ((1 - t) • x + t • x₀)) (s : σ) :
    0 < x s := by
  classical
  by_contra hs
  have hs0 : x s = 0 := le_antisymm (not_lt.mp hs) (hx s)
  -- the gain of the other terms is linear in `t`, the one of the term `s` is `t log t`
  set B : ℝ := ∑ u, |relEntropyTerm (a u) (x₀ u) - relEntropyTerm (a u) (x u)| with hB
  set d : ℝ := x₀ s * (log (x₀ s) - log (a s) - 1) with hd
  have key : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ t * (B + d + x₀ s * log t) := by
    intro t ht
    have h1 : ∀ u, relEntropyTerm (a u) ((1 - t) * x u + t * x₀ u) - relEntropyTerm (a u) (x u)
        ≤ t * |relEntropyTerm (a u) (x₀ u) - relEntropyTerm (a u) (x u)| := fun u => by
      have hc := (convexOn_relEntropyTerm (a u)).2
      have h := hc (hx u) (hx₀ u).le (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at h
      nlinarith [le_abs_self (relEntropyTerm (a u) (x₀ u) - relEntropyTerm (a u) (x u)), ht.1]
    have h2 : relEntropyTerm (a s) ((1 - t) * x s + t * x₀ s) - relEntropyTerm (a s) (x s)
        = t * (d + x₀ s * log t) := by
      rw [hs0, mul_zero, zero_add, relEntropyTerm_zero, relEntropyTerm,
        log_mul ht.1.ne' (hx₀ s).ne', hd]
      ring
    have h3 := sub_nonneg.mpr (hmin t ht)
    simp only [relEntropy, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib] at h3
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), h2] at h3
    have h4 : ∑ u ∈ Finset.univ.erase s, (relEntropyTerm (a u) ((1 - t) * x u + t * x₀ u)
        - relEntropyTerm (a u) (x u)) ≤ t * B := by
      rw [hB, Finset.mul_sum]
      exact (Finset.sum_le_sum fun u _ => h1 u).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun u _ _ => mul_nonneg ht.1.le (abs_nonneg _))
    linarith
  set t : ℝ := min 1 (exp (-(B + d + 1) / x₀ s)) with ht
  have htm : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (exp_pos _), min_le_left _ _⟩
  have hlog : log t ≤ -(B + d + 1) / x₀ s :=
    (log_le_iff_le_exp htm.1).mpr (min_le_right _ _)
  rw [le_div_iff₀ (hx₀ s)] at hlog
  have h := nonneg_of_mul_nonneg_right (key t htm) htm.1
  nlinarith

/-- **Birch's theorem.** For positive `a` and `x₀` and a subspace `S` there is exactly one positive
point `x` with `x - x₀ ∈ S` and `log (x/a) ⊥ S`. -/
theorem existsUnique_birch {a x₀ : σ → ℝ} (ha : ∀ s, 0 < a s) (hx₀ : ∀ s, 0 < x₀ s)
    (S : Submodule ℝ (σ → ℝ)) :
    ∃! x : σ → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ S ∧
      ∀ v ∈ S, ∑ s, v s * (log (x s) - log (a s)) = 0 := by
  set K : Set (σ → ℝ) := {x | (∀ s, 0 ≤ x s) ∧ x - x₀ ∈ S ∧ relEntropy a x ≤ relEntropy a x₀}
    with hK
  have hKc : IsCompact K := by
    have hclosed : IsClosed K := by
      have h1 : IsClosed {x : σ → ℝ | ∀ s, 0 ≤ x s} := by
        rw [ofPred_forall]
        exact isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
      have h2 : IsClosed ((fun x => x - x₀) ⁻¹' (S : Set (σ → ℝ))) :=
        S.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
      exact h1.inter (h2.inter (isClosed_le (continuous_relEntropy a) continuous_const))
    refine (isCompact_univ_pi fun s => isCompact_Icc (a := (0 : ℝ))
      (b := relEntropy a x₀ + exp 2 * a s)).of_isClosed_subset hclosed fun x hx s _ => ?_
    refine ⟨hx.1 s, (relEntropyTerm_le (ha s) (hx.1 s)).trans (add_le_add_left ?_ _)⟩
    exact (Finset.single_le_sum (f := fun s => relEntropyTerm (a s) (x s))
      (fun u _ => relEntropyTerm_nonneg (ha u) (hx.1 u)) (Finset.mem_univ s)).trans hx.2.2
  have hx₀K : x₀ ∈ K := ⟨fun s => (hx₀ s).le, by simp, le_rfl⟩
  obtain ⟨x, hx, hmin⟩ := hKc.exists_isMinOn ⟨x₀, hx₀K⟩ (continuous_relEntropy a).continuousOn
  have hmin' : ∀ y : σ → ℝ, (∀ s, 0 ≤ y s) → y - x₀ ∈ S → relEntropy a x ≤ relEntropy a y := by
    intro y hy hyS
    rcases le_total (relEntropy a y) (relEntropy a x₀) with h | h
    · exact hmin ⟨hy, hyS, h⟩
    · exact hx.2.2.trans h
  have hpos : ∀ s, 0 < x s := by
    refine pos_of_isMin (a := a) hx₀ hx.1 fun t ht => hmin' _ (fun s => ?_) ?_
    · have := hx.1 s
      have := (hx₀ s).le
      have : 0 ≤ 1 - t := by linarith [ht.2]
      have := ht.1.le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · have : (1 - t) • x + t • x₀ - x₀ = (1 - t) • (x - x₀) := by module
      rw [this]
      exact S.smul_mem _ hx.2.1
  have horth : ∀ v ∈ S, ∑ s, v s * (log (x s) - log (a s)) = 0 := fun v hv => by
    refine sum_mul_log_eq_zero_of_isMin hpos fun t ht => hmin' _ ht ?_
    have : x + t • v - x₀ = (x - x₀) + t • v := by module
    rw [this]
    exact S.add_mem hx.2.1 (S.smul_mem _ hv)
  refine ⟨x, ⟨hpos, hx.2.1, horth⟩, fun y ⟨hy, hyS, hyo⟩ => ?_⟩
  have hv : y - x ∈ S := by
    have : y - x = (y - x₀) - (x - x₀) := by module
    rw [this]
    exact S.sub_mem hyS hx.2.1
  have h0 : ∑ s, (y s - x s) * (log (y s) - log (x s)) = 0 := by
    have h1 := hyo _ hv
    have h2 := horth _ hv
    rw [← sub_self (0 : ℝ)]
    nth_rewrite 1 [← h1]
    rw [← h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      rw [Pi.sub_apply]
      ring
  have hterm : ∀ s, 0 ≤ (y s - x s) * (log (y s) - log (x s)) := fun s => by
    rcases le_total (x s) (y s) with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log (hpos s) h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (log_le_log (hy s) h))
  funext s
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hterm s).mp h0 s (Finset.mem_univ s)
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exact log_injOn_pos (hy s) (hpos s) (sub_eq_zero.mp h)

end PhysicsMath.Mathematics
