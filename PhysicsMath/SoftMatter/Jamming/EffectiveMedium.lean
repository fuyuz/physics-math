module

public import Mathlib.LinearAlgebra.Trace
public import PhysicsMath.Elasticity.Frames.Basic

/-!
# Networks of springs with missing bonds: the effective medium

Take a frame with springs of the constant `k` along all bars. A unit pair of forces at the ends of
the bar `b` stretches this bar by `h b / k`, where `h b` is the diagonal element of the orthogonal
projection onto the range of the compatibility map; hence **`∑ b, h b` is the rank of `C`**. In a
network in which each bond is present with the probability `p`, the effective medium of Feng,
Thorpe and Garboczi replaces the random springs by equal ones of the constant `k_m`, such that the
change of the extension of one bond, when it is made present or absent, vanishes on average. If
all bonds are equivalent, `k_m / k = (p - p_c) / (1 - p_c)` with `p_c = rank C / B`, which is
`d N / B` if there are no zero modes: Maxwell's count.

## Physical assumptions
Inputs: springs along the bars, small displacements, static loads. The condition of the effective
medium (`mediumCondition`) is an approximation, not derived here, and so is the assumption that all
bonds are equivalent.

## Main definitions
- `IsUnitResponse F k b u`: the response to a unit pair of forces at the bar `b`

## Main results
- `exists_isUnitResponse`
- `sum_unitResponse`: the sum rule
- `equivalent_bonds_of_ker_eq_bot`: `p_c = d N / B`
- `extension_bond_replaced`: the change that one bond makes
- `mediumCondition_iff`: **the effective spring constant**

## Not covered
The accuracy of the effective medium; the exponents near the threshold; the threshold itself for
random networks.

## References
- S. Feng, M. F. Thorpe, E. Garboczi, *Effective-medium theory of percolation on central-force
  elastic networks*, Phys. Rev. B **31**, 276 (1985)
- J. C. Maxwell, *On the calculation of the equilibrium and stiffness of frames*,
  Phil. Mag. **27**, 294 (1864)
-/

@[expose] public section

open Module PhysicsMath.Elasticity.Frames
open scoped InnerProductSpace

namespace PhysicsMath.SoftMatter.Jamming

variable {E ι β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Fintype β]
  [DecidableEq ι] [DecidableEq β] (F : Frame E ι β)

/-- The displacement `u` is the response of the network with all spring constants `k` to a unit
pair of forces at the ends of the bar `b`, pushing them apart: the joint forces of the tensions
`k (C u)` balance that load. -/
def IsUnitResponse (k : ℝ) (b : β) (u : ι → E) : Prop :=
  F.forces (k • F.compat u) = F.forces (Pi.single b 1)

omit [DecidableEq β] in
/-- A set of changes of length that is also a state of self-stress vanishes. -/
private theorem compat_eq_zero_of_forces {u : ι → E} (h : F.forces (F.compat u) = 0) :
    F.compat u = 0 := by
  have h1 := F.sum_inner_forces (F.compat u) u
  simp only [h, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (F.compat u b)).1 h1.symm
  exact funext fun b => mul_self_eq_zero.1 (h2 b (Finset.mem_univ b))

/-- There is a response to every such pair of forces. -/
theorem exists_isUnitResponse [FiniteDimensional ℝ E] {k : ℝ} (hk : k ≠ 0) (b : β) :
    ∃ u, IsUnitResponse F k b u := by
  have le : LinearMap.range (F.forces ∘ₗ F.compat) ≤ LinearMap.range F.forces :=
    LinearMap.range_comp_le_range _ _
  have ker : LinearMap.ker (F.forces ∘ₗ F.compat) = LinearMap.ker F.compat := by
    ext u
    refine ⟨fun h => compat_eq_zero_of_forces F h, fun h => ?_⟩
    rw [LinearMap.mem_ker] at h ⊢
    rw [LinearMap.comp_apply, h, map_zero]
  have e : LinearMap.range (F.forces ∘ₗ F.compat) = LinearMap.range F.forces := by
    refine Submodule.eq_of_le_of_finrank_eq le ?_
    have h1 := (F.forces ∘ₗ F.compat).finrank_range_add_finrank_ker
    have h2 := F.compat.finrank_range_add_finrank_ker
    have h3 := F.forces.finrank_range_add_finrank_ker
    have h4 := F.finrank_ker_forces_add_rank
    rw [ker] at h1
    rw [finrank_fintype_fun_eq_card] at h3
    omega
  have : F.forces (Pi.single b 1) ∈ LinearMap.range (F.forces ∘ₗ F.compat) :=
    e ▸ LinearMap.mem_range_self _ _
  obtain ⟨u, hu⟩ := this
  refine ⟨k⁻¹ • u, ?_⟩
  rw [IsUnitResponse, map_smul F.compat, smul_inv_smul₀ hk]
  exact hu

/-- **The sum rule**: the extensions of the bars under unit pairs of forces at themselves add up
to `rank C / k`. -/
theorem sum_unitResponse {k : ℝ} (hk : k ≠ 0) (u : β → ι → E)
    (hu : ∀ b, IsUnitResponse F k b (u b)) :
    ∑ b, F.compat (u b) b = finrank ℝ (LinearMap.range F.compat) / k := by
  set T : (β → ℝ) →ₗ[ℝ] (β → ℝ) :=
    ∑ b, (LinearMap.proj b).smulRight (k • F.compat (u b)) with hT
  have app : ∀ t, T t = F.compat (∑ b, (t b * k) • u b) := by
    intro t
    simp [hT, map_sum, smul_smul]
  have forces : ∀ t, F.forces (T t) = F.forces t := by
    intro t
    conv_rhs => rw [pi_eq_sum_univ' t]
    simp only [hT, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← map_smul, hu b]
  have proj : LinearMap.IsProj (LinearMap.range F.compat) T := by
    refine ⟨fun t => app t ▸ LinearMap.mem_range_self _ _, ?_⟩
    rintro _ ⟨v, rfl⟩
    set w := ∑ b, (F.compat v b * k) • u b with hw
    have h1 : F.forces (F.compat (w - v)) = 0 := by
      rw [map_sub, map_sub, hw, ← app, forces, sub_self]
    have h2 := compat_eq_zero_of_forces F h1
    rw [map_sub, sub_eq_zero] at h2
    rw [app, ← hw, h2]
  have tr := proj.trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ β), Matrix.trace] at tr
  have diag : ∀ b, Matrix.diag (LinearMap.toMatrix (Pi.basisFun ℝ β) (Pi.basisFun ℝ β) T) b
      = k * F.compat (u b) b := by
    intro b
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, hT,
      LinearMap.sum_apply, Finset.sum_apply, Fintype.sum_eq_single b]
    · simp
    · intro c hc
      simp [hc]
  rw [Finset.sum_congr rfl fun b _ => diag b, ← Finset.mul_sum] at tr
  rw [eq_div_iff hk, mul_comm]
  exact tr

/-- If all bonds are equivalent, the extension of each under its own unit pair of forces, times
`k`, is `rank C / B`. -/
theorem equivalent_bonds [Nonempty β] {k a : ℝ} (hk : k ≠ 0) (u : β → ι → E)
    (hu : ∀ b, IsUnitResponse F k b (u b)) (ha : ∀ b, k * F.compat (u b) b = a) :
    a = finrank ℝ (LinearMap.range F.compat) / Fintype.card β := by
  have h := sum_unitResponse F hk u hu
  have h' : ∑ b, F.compat (u b) b = ∑ _b : β, a / k :=
    Finset.sum_congr rfl fun b _ => by rw [← ha b, mul_div_cancel_left₀ _ hk]
  rw [h', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc', div_left_inj₀ hk] at h
  have h0 : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [eq_div_iff h0, mul_comm]
  exact h

/-- **Maxwell's count**: if all bonds are equivalent and there are no zero modes, then
`a = p_c = d N / B`. -/
theorem equivalent_bonds_of_ker_eq_bot [FiniteDimensional ℝ E] [Nonempty β] {k a : ℝ}
    (hk : k ≠ 0) (u : β → ι → E) (hu : ∀ b, IsUnitResponse F k b (u b))
    (ha : ∀ b, k * F.compat (u b) b = a) (h0 : LinearMap.ker F.compat = ⊥) :
    a = finrank ℝ E * Fintype.card ι / Fintype.card β := by
  have h := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 h0)
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h
  rw [equivalent_bonds F hk u hu ha, h, Nat.cast_mul]

/-- **The change that one bond makes.** In the network with all constants `k_m` under the load `f`
the bar `b` has the extension `(C u₀) b`. If its constant is replaced by `k'`, the extension
becomes `(C u) b` with `(C u) b (1 - h (1 - k'/k_m)) = (C u₀) b`, where `h = k_m (C v) b` comes
from the unit response `v` of the bond. -/
theorem extension_bond_replaced {km k' : ℝ} (hkm : km ≠ 0) (b : β) (f u₀ u v : ι → E)
    (h₀ : F.forces (km • F.compat u₀) = f)
    (h : F.forces (Function.update (fun _ => km) b k' * F.compat u) = f)
    (hv : IsUnitResponse F km b v) :
    F.compat u b * (1 - km * F.compat v b * (1 - k' / km)) = F.compat u₀ b := by
  set s := (km - k') * F.compat u b with hs
  have e : Function.update (fun _ => km) b k' * F.compat u
      = km • F.compat u - s • Pi.single b 1 := by
    funext c
    rcases eq_or_ne c b with rfl | hc
    · simp [hs]
      ring
    · simp [hc]
  have h1 : F.forces (F.compat (km • (u - u₀ - s • v))) = 0 := by
    have hv' : F.forces (km • F.compat v) = F.forces (Pi.single b 1) := hv
    rw [e, map_sub, map_smul F.forces s, sub_eq_iff_eq_add] at h
    rw [map_smul, map_sub, map_sub, map_smul F.compat s, smul_sub, smul_sub, smul_comm km s,
      map_sub, map_sub, map_smul F.forces s, h, h₀, hv']
    abel
  have h2 := congrFun (compat_eq_zero_of_forces F h1) b
  simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply,
    mul_eq_zero, hkm, false_or] at h2
  have h3 : km * F.compat v b * (1 - k' / km) = (km - k') * F.compat v b := by
    field_simp
  rw [h3]
  linear_combination h2 + F.compat v b * hs

/-- **The condition of the effective medium** (an input): the change of the extension `e₀` of a
bond, when its constant `k_m` is replaced by `k` with the probability `p` and by zero with the
probability `1 - p`, vanishes on average. Here `a` is the value of `h` for all bonds, and the
extension after the replacement by `k'` is `e₀ / (1 - a (1 - k'/k_m))`. -/
def mediumCondition (p a k km e₀ : ℝ) : Prop :=
  p * (e₀ / (1 - a * (1 - k / km)) - e₀) + (1 - p) * (e₀ / (1 - a * (1 - 0 / km)) - e₀) = 0

/-- **The effective spring constant**: `k_m / k = (p - p_c) / (1 - p_c)` with `p_c = a`. -/
theorem mediumCondition_iff {p a k km e₀ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hk : 0 < k)
    (hkm : 0 < km) (he : e₀ ≠ 0) :
    mediumCondition p a k km e₀ ↔ km / k = (p - a) / (1 - a) := by
  have h1 : 0 < 1 - a := sub_pos.2 ha1
  have h2 : 1 - a * (1 - k / km) = ((1 - a) * km + a * k) / km := by
    field_simp
    ring
  have h3 : 0 < (1 - a) * km + a * k := by positivity
  have key : p * (e₀ / (1 - a * (1 - k / km)) - e₀)
        + (1 - p) * (e₀ / (1 - a * (1 - 0 / km)) - e₀)
      = e₀ * a * ((1 - a) * km - (p - a) * k) / (((1 - a) * km + a * k) * (1 - a)) := by
    rw [h2, zero_div, sub_zero, mul_one]
    field_simp
    ring
  rw [mediumCondition, key, div_eq_zero_iff, or_iff_left (mul_pos h3 h1).ne', mul_eq_zero,
    or_iff_right (mul_ne_zero he ha.ne'), sub_eq_zero, div_eq_div_iff hk.ne' h1.ne',
    mul_comm (1 - a)]

end PhysicsMath.SoftMatter.Jamming
