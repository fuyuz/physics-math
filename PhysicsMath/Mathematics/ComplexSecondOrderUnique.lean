module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Uniqueness for `φ'' = a φ` with a complex coefficient

A solution on an interval that vanishes together with its derivative at one point of the interval
vanishes on the whole interval. Pure analysis; no physical assumption is used.

## Main results
- `eq_zero_of_deriv_deriv_eq_mul`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

/-- **Uniqueness for `φ'' = a φ`** with `a` continuous on `[b, c]`: zero data at one point give the
zero solution. -/
theorem eq_zero_of_deriv_deriv_eq_mul {b c z₀ : ℝ} {φ a : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (ha : ContinuousOn a (Icc b c)) (heq : ∀ z ∈ Icc b c, deriv (deriv φ) z = a z * φ z)
    (hz₀ : z₀ ∈ Icc b c) (h0 : φ z₀ = 0) (h1 : deriv φ z₀ = 0) : ∀ z ∈ Icc b c, φ z = 0 := by
  have φ1 := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) φ from hφ)).2.2
  have d0 : ∀ z, HasDerivAt φ (deriv φ z) z := fun z =>
    (hφ.differentiable two_ne_zero z).hasDerivAt
  have d1 : ∀ z, HasDerivAt (deriv φ) (deriv (deriv φ) z) z := fun z =>
    (φ1.differentiable one_ne_zero z).hasDerivAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  set K : NNReal := (max 1 M).toNNReal with hK
  have hKr : (K : ℝ) = max 1 M := Real.coe_toNNReal _ (le_max_of_le_left zero_le_one)
  set v : ℝ → ℂ × ℂ → ℂ × ℂ := fun t p => (p.2, a t * p.1) with hv
  have lip : ∀ t ∈ Icc b c, LipschitzOnWith K (v t) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul fun p q => ?_).lipschitzOnWith
    rw [hKr, Prod.dist_eq, Prod.dist_eq]
    refine max_le ?_ ?_
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left (le_max_of_le_left dist_nonneg)
        (le_max_left _ _))
    · simp only [hv, dist_eq_norm, ← mul_sub, norm_mul]
      exact mul_le_mul ((hM t ht).trans (le_max_right _ _)) (le_max_left _ _) (norm_nonneg _)
        (le_max_of_le_left zero_le_one)
  set F : ℝ → ℂ × ℂ := fun z => (φ z, deriv φ z) with hF
  have cF : Continuous F := hφ.continuous.prodMk φ1.continuous
  have dF : ∀ z ∈ Icc b c, HasDerivAt F (v z (F z)) z := fun z hz =>
    (d0 z).prodMk ((d1 z).congr_deriv (heq z hz))
  have dG : ∀ z, HasDerivAt (fun _ => (0 : ℂ × ℂ)) (v z 0) z := fun z => by
    have : v z 0 = 0 := by simp [hv, Prod.ext_iff]
    rw [this]
    exact hasDerivAt_const z 0
  have at0 : F z₀ = 0 := Prod.ext h0 h1
  have right : EqOn F (fun _ => 0) (Icc z₀ c) := by
    have sub : Ico z₀ c ⊆ Icc b c := fun t ht => ⟨hz₀.1.trans ht.1, ht.2.le⟩
    exact ODE_solution_unique_of_mem_Icc_right (v := v) (s := fun _ => univ) (K := K)
      (fun t ht => lip t (sub ht)) cF.continuousOn
      (fun t ht => (dF t (sub ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      continuousOn_const (fun t _ => (dG t).hasDerivWithinAt) (fun _ _ => mem_univ _) at0
  have left : EqOn F (fun _ => 0) (Icc b z₀) := by
    have sub : Ioc b z₀ ⊆ Icc b c := fun t ht => ⟨ht.1.le, ht.2.trans hz₀.2⟩
    exact ODE_solution_unique_of_mem_Icc_left (v := v) (s := fun _ => univ) (K := K)
      (fun t ht => lip t (sub ht)) cF.continuousOn
      (fun t ht => (dF t (sub ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      continuousOn_const (fun t _ => (dG t).hasDerivWithinAt) (fun _ _ => mem_univ _) at0
  intro z hz
  rcases le_total z z₀ with h | h
  · exact congrArg Prod.fst (left ⟨hz.1, h⟩)
  · exact congrArg Prod.fst (right ⟨h, hz.2⟩)

end PhysicsMath.Mathematics
