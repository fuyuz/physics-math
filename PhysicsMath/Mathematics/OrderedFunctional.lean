module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Module

/-!
# Total Archimedean cones are half-spaces

A convex cone `C` in a real vector space that contains `v` or `-v` for every `v`, and that is closed
along lines, is the set where some linear functional is nonnegative. No topology and no finite
dimension are assumed. Two linear functionals with the same nonnegative set are positive multiples
of each other.

## Main results
- `exists_linearMap_nonneg_iff`: the representation of a total Archimedean cone
- `exists_pos_smul_of_nonneg_iff`: the functional is unique up to a positive factor
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A set that is closed under addition and nonnegative multiples, contains `v` or `-v` for every
`v`, and contains `v` whenever it contains `v + ε • w` for all `ε > 0`, is the nonnegative set of a
linear functional. -/
theorem exists_linearMap_nonneg_iff (C : Set V)
    (add_mem : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    (smul_mem : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ C, c • v ∈ C)
    (total : ∀ v, v ∈ C ∨ -v ∈ C)
    (closed : ∀ v w : V, (∀ ε : ℝ, 0 < ε → v + ε • w ∈ C) → v ∈ C) :
    ∃ f : V →ₗ[ℝ] ℝ, ∀ v, v ∈ C ↔ 0 ≤ f v := by
  by_cases hC : ∀ v, v ∈ C
  · exact ⟨0, fun v => by simp [hC v]⟩
  obtain ⟨u, hu⟩ := not_forall.mp hC
  -- A unit: `e` is in the cone and `-e` is not.
  obtain ⟨e, he, hne⟩ : ∃ e, e ∈ C ∧ -e ∉ C :=
    ⟨-u, (total u).resolve_left hu, by rwa [neg_neg]⟩
  have neg_smul_not_mem : ∀ c : ℝ, c < 0 → c • e ∉ C := by
    intro c hc h
    have := smul_mem (-c)⁻¹ (inv_nonneg.mpr (by linarith)) _ h
    rw [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hc.ne, neg_one_smul] at this
    exact hne this
  have down : ∀ (v : V) (s t : ℝ), s ≤ t → v - t • e ∈ C → v - s • e ∈ C := by
    intro v s t hst h
    have := add_mem _ h _ (smul_mem (t - s) (by linarith) e he)
    convert this using 1
    module
  -- The largest multiple of `e` that can be subtracted from `v`.
  have key : ∀ v : V, ∃ a : ℝ, ∀ t : ℝ, v - t • e ∈ C ↔ t ≤ a := by
    intro v
    set T : Set ℝ := {t | v - t • e ∈ C}
    have hne' : T.Nonempty := by
      by_contra h
      refine hne (closed (-e) (-v) fun ε hε => ?_)
      have h1 : -(v - (-ε⁻¹) • e) ∈ C :=
        (total _).resolve_left fun h' => h ⟨_, h'⟩
      have h2 := smul_mem ε hε.le _ h1
      have h3 : ε • -(v - (-ε⁻¹) • e) = -e + ε • -v := by
        rw [neg_smul, sub_neg_eq_add, neg_add, smul_add, smul_neg ε (ε⁻¹ • e), smul_smul,
          mul_inv_cancel₀ hε.ne', one_smul, add_comm]
      rwa [h3] at h2
    have hbdd : BddAbove T := by
      by_contra h
      refine hne (closed (-e) v fun ε hε => ?_)
      obtain ⟨t, ht, hlt⟩ := not_bddAbove_iff.mp h ε⁻¹
      have h2 := smul_mem ε hε.le _ (down v _ _ hlt.le ht)
      have h3 : ε • (v - ε⁻¹ • e) = -e + ε • v := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, sub_eq_neg_add]
      rwa [h3] at h2
    have hmax : sSup T ∈ T := by
      refine closed _ e fun ε hε => ?_
      obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hne' (show sSup T - ε < sSup T by linarith)
      have := down v _ _ hlt.le ht
      convert this using 1
      module
    exact ⟨sSup T, fun t => ⟨fun h => le_csSup hbdd h, fun h => down v _ _ h hmax⟩⟩
  choose f hf using key
  have mem : ∀ v, v - f v • e ∈ C := fun v => (hf v _).mpr le_rfl
  have map_add : ∀ v w, f (v + w) = f v + f w := by
    intro v w
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun δ hδ => ?_
      have above : ∀ x : V, (f x + δ / 2) • e - x ∈ C := by
        intro x
        have := (total (x - (f x + δ / 2) • e)).resolve_left
          fun h => by have := (hf x _).mp h; linarith
        rwa [neg_sub] at this
      by_contra h
      refine neg_smul_not_mem ((f v + δ / 2) + (f w + δ / 2) - f (v + w)) (by linarith) ?_
      have := add_mem _ (add_mem _ (above v) _ (above w)) _ (mem (v + w))
      convert this using 1
      module
    · refine (hf (v + w) _).mp ?_
      have := add_mem _ (mem v) _ (mem w)
      convert this using 1
      module
  have le_map_smul : ∀ c : ℝ, 0 < c → ∀ v, c * f v ≤ f (c • v) := by
    intro c hc v
    refine (hf _ _).mp ?_
    have := smul_mem c hc.le _ (mem v)
    rwa [smul_sub, smul_smul] at this
  have map_smul_pos : ∀ c : ℝ, 0 < c → ∀ v, f (c • v) = c * f v := by
    intro c hc v
    refine le_antisymm ?_ (le_map_smul c hc v)
    have h := le_map_smul c⁻¹ (inv_pos.mpr hc) (c • v)
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
    have := mul_le_mul_of_nonneg_left h hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  have map_zero : f 0 = 0 := by
    have := map_add 0 0
    rw [add_zero] at this
    linarith
  have map_neg : ∀ v, f (-v) = -f v := by
    intro v
    have := map_add v (-v)
    rw [add_neg_cancel, map_zero] at this
    linarith
  have map_smul : ∀ (c : ℝ) v, f (c • v) = c * f v := by
    intro c v
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h := map_smul_pos (-c) (by linarith) v
      rw [neg_smul, map_neg] at h
      linarith
    · rw [zero_smul, map_zero, zero_mul]
    · exact map_smul_pos c hc v
  refine ⟨{ toFun := f, map_add' := map_add, map_smul' := map_smul }, fun v => ?_⟩
  have := hf v 0
  rwa [zero_smul, sub_zero] at this

/-- Two linear functionals that are nonnegative on the same vectors differ by a positive factor. -/
theorem exists_pos_smul_of_nonneg_iff (f g : V →ₗ[ℝ] ℝ) (h : ∀ v, 0 ≤ f v ↔ 0 ≤ g v) :
    ∃ a : ℝ, 0 < a ∧ ∀ v, g v = a * f v := by
  have ker : ∀ w, f w = 0 → g w = 0 := by
    intro w hw
    have h1 := (h w).mp hw.ge
    have h2 := (h (-w)).mp (by simp [hw])
    rw [map_neg] at h2
    linarith
  by_cases hf : ∀ v, f v = 0
  · exact ⟨1, one_pos, fun v => by rw [ker v (hf v), hf v, mul_zero]⟩
  obtain ⟨u, hu⟩ := not_forall.mp hf
  set e := (f u)⁻¹ • u with he_def
  have he : f e = 1 := by rw [he_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  have hge : 0 < g e := by
    have := (h (-e)).not.mp (by rw [map_neg, he]; norm_num)
    rw [map_neg] at this
    linarith
  refine ⟨g e, hge, fun v => ?_⟩
  have := ker (v - f v • e) (by rw [map_sub, map_smul, smul_eq_mul, he, mul_one, sub_self])
  rw [map_sub, map_smul, smul_eq_mul] at this
  linarith

end PhysicsMath.Mathematics
