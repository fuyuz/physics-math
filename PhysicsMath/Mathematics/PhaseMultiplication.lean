module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Multiplication by a phase

Multiplication by a measurable function of modulus one is a unitary operator on `L²`. Pure
mathematics; no physical assumption is used.

## Main definitions
- `phaseMul u`: `f ↦ u f`

## Main results
- `phaseMul_apply`, `inner_phaseMul`: `⟪f, u f⟫ = ∫ u |f|²`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- `u f` is square integrable. -/
theorem memLp_phase {u : X → ℂ} (hu : Measurable u) (h : ∀ x, ‖u x‖ = 1)
    (f : Lp E 2 μ) : MemLp (fun x => u x • f x) 2 μ :=
  (Lp.memLp f).of_le (hu.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x => by rw [norm_smul, h, one_mul])

/-- **Multiplication by a phase**, a unitary operator on `L²`. -/
noncomputable def phaseMul (u : X → ℂ) (hu : Measurable u) (h : ∀ x, ‖u x‖ = 1) :
    Lp E 2 μ ≃ₗᵢ[ℂ] Lp E 2 μ :=
  have hc : ∀ x, ‖conj (u x)‖ = 1 := fun x => by rw [RCLike.norm_conj, h]
  have huc : Measurable fun x => conj (u x) := Complex.continuous_conj.measurable.comp hu
  have hmul : ∀ x, conj (u x) * u x = 1 := fun x => by
    rw [mul_comm, RCLike.mul_conj, h]
    norm_num
  { toFun := fun f => (memLp_phase hu h f).toLp _
    invFun := fun f => (memLp_phase huc hc f).toLp _
    map_add' := fun f g => by
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [Lp.coeFn_add f g] with x hx
      rw [hx, Pi.add_apply, Pi.add_apply, smul_add]
    map_smul' := fun c f => by
      rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx, Pi.smul_apply, Pi.smul_apply, smul_comm]
    left_inv := fun f => by
      refine Lp.ext ?_
      filter_upwards [(memLp_phase huc hc ((memLp_phase hu h f).toLp _)).coeFn_toLp,
        (memLp_phase hu h f).coeFn_toLp] with x h1 h2
      rw [h1, h2, smul_smul, hmul, one_smul]
    right_inv := fun f => by
      refine Lp.ext ?_
      filter_upwards [(memLp_phase hu h ((memLp_phase huc hc f).toLp _)).coeFn_toLp,
        (memLp_phase huc hc f).coeFn_toLp] with x h1 h2
      rw [h1, h2, smul_smul, mul_comm, hmul, one_smul]
    norm_map' := fun f => by
      change ‖(memLp_phase hu h f).toLp _‖ = ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      congr 1
      exact eLpNorm_congr_norm_ae (memLp_phase hu h f).aestronglyMeasurable
        (Lp.aestronglyMeasurable f) (ae_of_all _ fun x => by rw [norm_smul, h, one_mul]) }

theorem phaseMul_apply {u : X → ℂ} (hu : Measurable u) (h : ∀ x, ‖u x‖ = 1) (f : Lp E 2 μ) :
    phaseMul u hu h f =ᵐ[μ] fun x => u x • f x :=
  (memLp_phase hu h f).coeFn_toLp

/-- `⟪f, u f⟫ = ∫ u |f|²`. -/
theorem inner_phaseMul {u : X → ℂ} (hu : Measurable u) (h : ∀ x, ‖u x‖ = 1) (f : Lp E 2 μ) :
    ⟪f, phaseMul u hu h f⟫_ℂ = ∫ x, u x * ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [phaseMul_apply hu h f] with x hx
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K]
  norm_cast

end PhysicsMath.Mathematics
