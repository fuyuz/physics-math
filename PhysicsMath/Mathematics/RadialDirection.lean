module

public import PhysicsMath.Mathematics.BoseMomentumIntegrals

/-!
# The direction `x/|x|` in integrals over radial functions

The unit vector `x/|x|` of a point `x ≠ 0`, and the isotropy `∫ w(|x|) (x/|x| · v)² d³x
= |v|²/3 ∫ w(|x|) d³x`. Pure analysis; no physical assumption is used.

## Main results
- `dotProduct_self_inv_radius_smul`: `x/|x|` is a unit vector
- `integral_comp_radius_mul_sq_dotProduct`
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace PhysicsMath.Mathematics

theorem dotProduct_self_inv_radius_smul {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    ((radius x)⁻¹ • x) ⬝ᵥ ((radius x)⁻¹ • x) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← radiusSq_eq_dotProduct,
    ← radius_sq]
  have := (radius_pos hx).ne'
  field_simp

/-- **Isotropy**: on average the square of the component of `x/|x|` along `v` is `|v|²/3`. -/
theorem integral_comp_radius_mul_sq_dotProduct {w : ℝ → ℝ}
    (hw : IntegrableOn (fun r => r ^ 2 * w r) (Ioi 0)) (v : Fin 3 → ℝ) :
    Integrable (fun x : Fin 3 → ℝ => w (radius x) * (((radius x)⁻¹ • x) ⬝ᵥ v) ^ 2)
      ∧ ∫ x : Fin 3 → ℝ, w (radius x) * (((radius x)⁻¹ • x) ⬝ᵥ v) ^ 2
        = (v ⬝ᵥ v) * (∫ x : Fin 3 → ℝ, w (radius x)) / 3 := by
  have h4 : IntegrableOn (fun r => r ^ 4 * (w r / r ^ 2)) (Ioi 0) := by
    refine hw.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    have := hr.ne'
    field_simp
  have hint := fun i j => integral_apply_mul_apply_mul_radius (f := fun r => w r / r ^ 2) h4 i j
  have hrr : ∫ p : Fin 3 → ℝ, radius p ^ 2 * (w (radius p) / radius p ^ 2)
      = ∫ p : Fin 3 → ℝ, w (radius p) := by
    refine integral_congr_ae (ae_iff.2 (measure_mono_null (t := {0}) (fun x hx => ?_)
      (measure_singleton 0)))
    by_contra h0
    exact hx (mul_div_cancel₀ _ (pow_ne_zero 2 (radius_pos h0).ne'))
  have e : (fun x : Fin 3 → ℝ => w (radius x) * (((radius x)⁻¹ • x) ⬝ᵥ v) ^ 2)
      = fun x => ∑ i, ∑ j, v i * v j * (x i * x j * (w (radius x) / radius x ^ 2)) := by
    funext x
    simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    ring
  have hi : ∀ i, Integrable fun x : Fin 3 → ℝ =>
      ∑ j, v i * v j * (x i * x j * (w (radius x) / radius x ^ 2)) := fun i =>
    integrable_finsetSum _ fun j _ => (hint i j).1.const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  have h : ∀ i, ∫ x : Fin 3 → ℝ, ∑ j, v i * v j * (x i * x j * (w (radius x) / radius x ^ 2))
      = v i * v i * ((∫ p : Fin 3 → ℝ, w (radius p)) / 3) := by
    intro i
    rw [integral_finsetSum _ fun j _ => (hint i j).1.const_mul _]
    simp only [integral_const_mul, (hint i _).2, hrr, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [h, ← Finset.sum_mul, dotProduct]
  ring

end PhysicsMath.Mathematics
