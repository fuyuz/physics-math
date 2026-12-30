module

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Relabelling the index set of `ℓ²`

A permutation of the index set acts on `ℓ²` as a linear isometry.

## Main definitions
- `lpReindex e`: `ψ ↦ ψ ∘ e`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [NormedSpace ℂ F] in
/-- A square summable family stays so after relabelling. -/
theorem memℓp_two_comp_equiv (e : ι ≃ ι) (ψ : lp (fun _ : ι => F) 2) :
    Memℓp (fun i => ψ (e i)) 2 := by
  refine memℓp_gen ?_
  exact e.summable_iff.2 ((lp.memℓp ψ).summable (by norm_num))

/-- The isometry `ψ ↦ ψ ∘ e` of `ℓ²` for a permutation `e` of the index set. -/
noncomputable def lpReindex (e : ι ≃ ι) :
    lp (fun _ : ι => F) 2 →ₗᵢ[ℂ] lp (fun _ : ι => F) 2 where
  toFun ψ := ⟨fun i => ψ (e i), memℓp_two_comp_equiv e ψ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    have h : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h, lp.norm_eq_tsum_rpow h]
    congr 1
    exact e.tsum_eq fun i => ‖ψ i‖ ^ (2 : ENNReal).toReal

@[simp] theorem lpReindex_apply (e : ι ≃ ι) (ψ : lp (fun _ : ι => F) 2) (i : ι) :
    lpReindex e ψ i = ψ (e i) := rfl

end PhysicsMath.Mathematics
