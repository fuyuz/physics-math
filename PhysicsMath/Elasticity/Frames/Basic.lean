module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Frames of bars: zero modes and states of self-stress

A frame has joints at the points `p i` of a Euclidean space and bars between some of them. A
displacement `u` of the joints changes the lengths of the bars, to first order, by
`(C u) b = n b · (u (t b) - u (s b))`, where `n b` is the unit vector along the bar `b` from its
end `s b` to its end `t b`. The transpose `Q` of the **compatibility map** `C` gives the forces at
the joints from the tensions in the bars.

The zero modes are the displacements with `C u = 0`, the states of self-stress are the tensions
with `Q t = 0`. **Maxwell and Calladine**: `N₀ - N_s = d N - B`, with `d` the dimension of space,
`N` the number of joints and `B` the number of bars.

## Physical assumptions
The bars and springs are inputs that describe the system: the joints are frictionless hinges, the
bars carry only forces along their direction, and a spring stores the energy `k (δℓ)² / 2` with
the change of length `δℓ` to first order. All statements are about small displacements.

## Main definitions
- `Frame E ι β`, `Frame.dir`, `Frame.length`
- `Frame.compat` (the map `C`), `Frame.forces` (the map `Q`), `Frame.springEnergy`

## Main results
- `Frame.hasFDerivAt_length`: `C` is the derivative of the lengths of the bars
- `Frame.sum_inner_forces`: `Q` is the transpose of `C`
- `Frame.range_forces`: a load can be carried exactly if it does no work on any zero mode
- `Frame.maxwell_calladine`: `N₀ + B = d N + N_s`
- `Frame.springEnergy_eq_zero_iff`, `Frame.hasDerivAt_springEnergy`

## Not covered
Large displacements, stresses of second order and prestressed (tensegrity) structures.

## References
- J. C. Maxwell, *On the calculation of the equilibrium and stiffness of frames*,
  Phil. Mag. **27**, 294 (1864)
- C. R. Calladine, *Buckminster Fuller's "Tensegrity" structures and Clerk Maxwell's rules for the
  construction of stiff frames*, Int. J. Solids Struct. **14**, 161 (1978)
-/

@[expose] public section

open Module
open scoped InnerProductSpace

namespace PhysicsMath.Elasticity.Frames

/-- A **frame of bars**: joints `ι` at the points `pos i`, and bars `β`, where the bar `b` joins
the joints `src b` and `tgt b`, which lie at different points. -/
structure Frame (E : Type*) (ι β : Type*) where
  /-- The position of a joint. -/
  pos : ι → E
  /-- The first end of a bar. -/
  src : β → ι
  /-- The second end of a bar. -/
  tgt : β → ι
  /-- The two ends of a bar are at different points. -/
  ne : ∀ b, pos (src b) ≠ pos (tgt b)

namespace Frame

variable {E ι β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (F : Frame E ι β)

/-- The vector along a bar, from its first end to its second end. -/
def edge (b : β) : E := F.pos (F.tgt b) - F.pos (F.src b)

omit [InnerProductSpace ℝ E] in
theorem edge_ne_zero (b : β) : F.edge b ≠ 0 := sub_ne_zero.2 (F.ne b).symm

/-- The unit vector `n b` along the bar `b`. -/
noncomputable def dir (b : β) : E := ‖F.edge b‖⁻¹ • F.edge b

theorem norm_dir (b : β) : ‖F.dir b‖ = 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
  exact norm_ne_zero_iff.2 (F.edge_ne_zero b)

/-- The **compatibility map** `C`: the change of the lengths of the bars, to first order, under a
displacement `u` of the joints. -/
noncomputable def compat : (ι → E) →ₗ[ℝ] (β → ℝ) where
  toFun u b := ⟪F.dir b, u (F.tgt b) - u (F.src b)⟫_ℝ
  map_add' u v := by
    ext b
    simp only [Pi.add_apply]
    rw [← inner_add_right]
    congr 1
    abel
  map_smul' c u := by
    ext b
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← smul_sub, real_inner_smul_right]

theorem compat_apply (u : ι → E) (b : β) :
    F.compat u b = ⟪F.dir b, u (F.tgt b) - u (F.src b)⟫_ℝ := rfl

/-- A bar keeps its length to first order exactly if the relative displacement of its ends is
orthogonal to the bar. -/
theorem compat_apply_eq_zero_iff (u : ι → E) (b : β) :
    F.compat u b = 0 ↔ ⟪F.edge b, u (F.tgt b) - u (F.src b)⟫_ℝ = 0 := by
  rw [compat_apply, dir, real_inner_smul_left, mul_eq_zero, inv_eq_zero, norm_eq_zero]
  exact or_iff_right (F.edge_ne_zero b)

/-- The length of the bar `b` when the joints are at the points `q`. -/
noncomputable def length (q : ι → E) (b : β) : ℝ := ‖q (F.tgt b) - q (F.src b)‖

/-- **The compatibility map is the derivative of the lengths of the bars** at the positions of the
frame. -/
theorem hasFDerivAt_length [Fintype ι] [Finite β] [FiniteDimensional ℝ E] :
    HasFDerivAt F.length F.compat.toContinuousLinearMap F.pos := by
  have := Fintype.ofFinite β
  rw [hasFDerivAt_pi']
  intro b
  have hp : ∀ i : ι, HasFDerivAt (fun q : ι → E => q i)
      (ContinuousLinearMap.proj i : (ι → E) →L[ℝ] E) F.pos :=
    fun i => (ContinuousLinearMap.proj i : (ι → E) →L[ℝ] E).hasFDerivAt
  have h1 : HasFDerivAt (fun q : ι → E => q (F.tgt b) - q (F.src b))
      (ContinuousLinearMap.proj (F.tgt b) - ContinuousLinearMap.proj (F.src b)) F.pos :=
    (hp (F.tgt b)).fun_sub (hp (F.src b))
  have h0 : ‖F.edge b‖ ≠ 0 := norm_ne_zero_iff.2 (F.edge_ne_zero b)
  have h2 := h1.norm_sq.sqrt (pow_ne_zero 2 h0)
  have e : (fun q : ι → E => √(‖q (F.tgt b) - q (F.src b)‖ ^ 2)) = fun q => F.length q b :=
    funext fun q => Real.sqrt_sq (norm_nonneg _)
  rw [e] at h2
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  change _ = F.compat u b
  have hs : √(‖F.edge b‖ ^ 2) = ‖F.edge b‖ := Real.sqrt_sq (norm_nonneg _)
  rw [edge] at hs h0
  simp only [smul_apply, ContinuousLinearMap.comp_apply, two_smul,
    add_apply, sub_apply, ContinuousLinearMap.proj_apply,
    innerSL_apply_apply, smul_eq_mul, hs, compat_apply, dir, real_inner_smul_left, edge]
  field_simp
  ring

section Forces

variable [Fintype β] [DecidableEq ι]

/-- The **transpose** `Q` of the compatibility map: the tension `t b` of a bar contributes
`t b • n b` at its second end and `-t b • n b` at its first end. In equilibrium with an external
load `f` on the joints, `Q t = f`. -/
noncomputable def forces : (β → ℝ) →ₗ[ℝ] (ι → E) :=
  ∑ b, (LinearMap.proj b).smulRight
    (Pi.single (F.tgt b) (F.dir b) - Pi.single (F.src b) (F.dir b))

theorem forces_apply (t : β → ℝ) :
    F.forces t = ∑ b, t b • (Pi.single (F.tgt b) (F.dir b) - Pi.single (F.src b) (F.dir b)) := by
  simp [forces]

variable [Fintype ι]

/-- **`Q` is the transpose of `C`**: the work of the joint forces in a displacement is the sum of
the tensions times the changes of length. -/
theorem sum_inner_forces (t : β → ℝ) (u : ι → E) :
    ∑ i, ⟪F.forces t i, u i⟫_ℝ = ∑ b, t b * F.compat u b := by
  have h : ∀ (j : ι) (x : E), ∑ i, ⟪(Pi.single j x : ι → E) i, u i⟫_ℝ = ⟪x, u j⟫_ℝ := by
    intro j x
    rw [Fintype.sum_eq_single j fun i hi => by rw [Pi.single_eq_of_ne hi, inner_zero_left],
      Pi.single_eq_same]
  simp only [forces_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, sum_inner,
    real_inner_smul_left, inner_sub_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, h, h, compat_apply, inner_sub_right]

end Forces

section Energy

variable [Fintype β] (k : β → ℝ)

/-- The energy `∑ k b (C u) b ² / 2` of springs with the constants `k` along the bars. -/
noncomputable def springEnergy (u : ι → E) : ℝ := ∑ b, k b / 2 * F.compat u b ^ 2

/-- **The energy of the springs vanishes exactly on the zero modes.** -/
theorem springEnergy_eq_zero_iff (hk : ∀ b, 0 < k b) (u : ι → E) :
    F.springEnergy k u = 0 ↔ F.compat u = 0 := by
  have h : ∀ b ∈ Finset.univ, 0 ≤ k b / 2 * F.compat u b ^ 2 := fun b _ =>
    mul_nonneg (half_pos (hk b)).le (sq_nonneg _)
  rw [springEnergy, Finset.sum_eq_zero_iff_of_nonneg h, funext_iff]
  refine ⟨fun H b => ?_, fun H b _ => by simp [H b]⟩
  simpa [(hk b).ne'] using H b (Finset.mem_univ b)

/-- The derivative of the energy of the springs is given by the joint forces of the tensions
`k b (C u) b`. -/
theorem hasDerivAt_springEnergy [DecidableEq ι] [Fintype ι] (u v : ι → E) :
    HasDerivAt (fun s : ℝ => F.springEnergy k (u + s • v))
      (∑ i, ⟪F.forces (fun b => k b * F.compat u b) i, v i⟫_ℝ) 0 := by
  rw [F.sum_inner_forces]
  refine HasDerivAt.fun_sum fun b _ => ?_
  have h : HasDerivAt (fun s : ℝ => F.compat (u + s • v) b) (F.compat v b) 0 := by
    have e : (fun s : ℝ => F.compat (u + s • v) b) = fun s => F.compat u b + s * F.compat v b := by
      funext s
      simp [map_add, map_smul]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (F.compat v b)).const_add (F.compat u b)
  have h2 := (h.fun_pow 2).const_mul (k b / 2)
  refine h2.congr_deriv ?_
  simp only [zero_smul, add_zero]
  push_cast
  ring

end Energy

section Counting

variable [Fintype ι] [Fintype β] [DecidableEq ι]

/-- **The loads that the bars can carry** are exactly those that do no work on any zero mode. -/
theorem range_forces [FiniteDimensional ℝ E] (f : ι → E) :
    f ∈ LinearMap.range F.forces ↔ ∀ u, F.compat u = 0 → ∑ i, ⟪f i, u i⟫_ℝ = 0 := by
  classical
  constructor
  · rintro ⟨t, rfl⟩ u hu
    simp [F.sum_inner_forces, hu]
  · intro h
    let P : (ι → E) →ₗ[ℝ] Dual ℝ (ι → E) :=
      ∑ i, (innerₗ E).compl₂ (LinearMap.proj i) ∘ₗ LinearMap.proj i
    have hP : ∀ f u, P f u = ∑ i, ⟪f i, u i⟫_ℝ := fun f u => by simp [P, LinearMap.sum_apply]
    have hmem : P f ∈ LinearMap.range F.compat.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro u hu
      rw [hP]
      exact h u hu
    obtain ⟨φ, hφ⟩ := hmem
    obtain ⟨t, rfl⟩ := (dotProductEquiv ℝ β).surjective φ
    refine ⟨t, funext fun i => ext_inner_right ℝ fun x => ?_⟩
    have key : ∀ u : ι → E, ∑ j, ⟪F.forces t j, u j⟫_ℝ = ∑ j, ⟪f j, u j⟫_ℝ := by
      intro u
      rw [F.sum_inner_forces, ← hP f u, ← hφ]
      simp [dotProductEquiv, dotProduct]
    have single : ∀ g : ι → E, ∑ j, ⟪g j, (Pi.single i x : ι → E) j⟫_ℝ = ⟪g i, x⟫_ℝ := by
      intro g
      rw [Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, inner_zero_right],
        Pi.single_eq_same]
    rw [← single (F.forces t), ← single f, key]

/-- There is no state of self-stress exactly if every set of changes of length is produced by some
displacement. -/
theorem ker_forces_eq_bot_iff_surjective :
    LinearMap.ker F.forces = ⊥ ↔ Function.Surjective F.compat := by
  classical
  rw [LinearMap.ker_eq_bot']
  constructor
  · intro h
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
      inferInstance
    obtain ⟨t, rfl⟩ := (dotProductEquiv ℝ β).surjective φ
    refine hφ0 ?_
    have ht : t = 0 := by
      refine h t (funext fun i => ext_inner_right ℝ fun x => ?_)
      have h1 : ∑ b, t b * F.compat (Pi.single i x) b = 0 := by
        have : dotProductEquiv ℝ β t (F.compat (Pi.single i x))
            ∈ (LinearMap.range F.compat).map (dotProductEquiv ℝ β t) :=
          Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
        rw [hφ, Submodule.mem_bot] at this
        simpa [dotProductEquiv, dotProduct] using this
      rw [← F.sum_inner_forces, Fintype.sum_eq_single i fun j hj => by
        rw [Pi.single_eq_of_ne hj, inner_zero_right], Pi.single_eq_same] at h1
      simpa using h1
    simp [ht]
  · intro h t ht
    obtain ⟨u, hu⟩ := h t
    have h1 := F.sum_inner_forces t u
    simp only [ht, hu, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (t b)).1 h1.symm
    exact funext fun b => mul_self_eq_zero.1 (h2 b (Finset.mem_univ b))

/-- The number of states of self-stress is the number of bars minus the rank of `C`. -/
theorem finrank_ker_forces_add_rank :
    finrank ℝ (LinearMap.ker F.forces) + finrank ℝ (LinearMap.range F.compat)
      = Fintype.card β := by
  classical
  have key : LinearMap.ker F.forces
      = (LinearMap.ker F.compat.dualMap).comap (dotProductEquiv ℝ β).toLinearMap := by
    ext t
    have h1 : ∀ u, F.compat.dualMap (dotProductEquiv ℝ β t) u = ∑ i, ⟪F.forces t i, u i⟫_ℝ := by
      intro u
      rw [F.sum_inner_forces]
      simp [dotProductEquiv, dotProduct]
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap]
    constructor
    · intro h
      refine LinearMap.ext fun u => ?_
      rw [h1, h]
      simp
    · intro h
      have h2 := h1 (F.forces t)
      rw [h, LinearMap.zero_apply] at h2
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => real_inner_self_nonneg).1 h2.symm
      exact funext fun i => inner_self_eq_zero.1 (h3 i (Finset.mem_univ i))
  rw [key, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  have h1 := F.compat.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    finrank_fintype_fun_eq_card] at h1
  omega

variable [FiniteDimensional ℝ E]

/-- **Maxwell and Calladine**: `N₀ + B = d N + N_s`, that is, the number of zero modes minus the
number of states of self-stress is `d N - B`. -/
theorem maxwell_calladine :
    finrank ℝ (LinearMap.ker F.compat) + Fintype.card β
      = finrank ℝ E * Fintype.card ι + finrank ℝ (LinearMap.ker F.forces) := by
  have h1 := F.compat.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h1
  have h2 := F.finrank_ker_forces_add_rank
  omega

end Counting

end Frame

end PhysicsMath.Elasticity.Frames
