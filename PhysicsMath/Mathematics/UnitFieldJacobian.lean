module

public import PhysicsMath.Mathematics.CrossProductCalculus

/-!
# The Jacobian of a field of unit vectors

For a field `M` of unit vectors in `ℝ³`, `M · (∂_j M × ∂_k M)` is the density of the area that `M`
covers on the sphere. Its derivative in a third direction is a divergence, which is why the
integral of this density does not change under deformations. Pure analysis; no physical assumption
is used.

## Main definitions
- `areaDensity M j k x`

## Main results
- `dotProduct_cross_eq_zero_of_orthogonal`: three vectors orthogonal to a unit vector are coplanar
- `partialDeriv_areaDensity`: `∂_i ω_jk = ∂_j ω_ik + ∂_k ω_ji`
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace PhysicsMath.Mathematics

/-- Three vectors that are orthogonal to the same unit vector are linearly dependent. -/
theorem dotProduct_cross_eq_zero_of_orthogonal {m a b c : Fin 3 → ℝ} (hm : m ⬝ᵥ m = 1)
    (ha : m ⬝ᵥ a = 0) (hb : m ⬝ᵥ b = 0) (hc : m ⬝ᵥ c = 0) : a ⬝ᵥ (b ⨯₃ c) = 0 := by
  have h1 : m ⨯₃ (b ⨯₃ c) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', hc, dotProduct_comm b m, hb, zero_smul, zero_smul,
      sub_self]
  have h2 : b ⨯₃ c = (m ⬝ᵥ (b ⨯₃ c)) • m := by
    have h3 := cross_cross_eq_smul_sub_smul' m m (b ⨯₃ c)
    rw [h1, map_zero, hm, one_smul] at h3
    exact (sub_eq_zero.1 h3.symm).symm
  rw [h2, dotProduct_smul, dotProduct_comm a m, ha, smul_zero]

variable {d : ℕ} {M : (Fin d → ℝ) → Fin 3 → ℝ} {x : Fin d → ℝ}

/-- The density `ω_jk = M · (∂_j M × ∂_k M)`. -/
noncomputable def areaDensity (M : (Fin d → ℝ) → Fin 3 → ℝ) (j k : Fin d) (x : Fin d → ℝ) : ℝ :=
  M x ⬝ᵥ (partialDeriv j M x ⨯₃ partialDeriv k M x)

theorem contDiff_areaDensity {n : ℕ∞ω} (hM : ContDiff ℝ (n + 1) M) (j k : Fin d) :
    ContDiff ℝ n (areaDensity M j k) :=
  (hM.of_le le_self_add).dotProduct_three
    ((contDiff_partialDeriv hM).crossProduct (contDiff_partialDeriv hM))

private theorem partialDeriv_areaDensity_expand (hM : ContDiff ℝ 2 M) (i j k : Fin d) :
    partialDeriv i (areaDensity M j k) x
      = partialDeriv i M x ⬝ᵥ (partialDeriv j M x ⨯₃ partialDeriv k M x)
        + M x ⬝ᵥ (partialDeriv i (partialDeriv j M) x ⨯₃ partialDeriv k M x
          + partialDeriv j M x ⨯₃ partialDeriv i (partialDeriv k M) x) := by
  have h1 : DifferentiableAt ℝ M x := hM.differentiable two_ne_zero x
  have h2 : ∀ l, DifferentiableAt ℝ (partialDeriv l M) x := fun l =>
    (contDiff_partialDeriv (n := 1) hM).differentiable one_ne_zero x
  have h3 : DifferentiableAt ℝ (fun y => partialDeriv j M y ⨯₃ partialDeriv k M y) x :=
    ((contDiff_partialDeriv (n := 1) hM).crossProduct
      (contDiff_partialDeriv (n := 1) hM)).differentiable one_ne_zero x
  unfold areaDensity
  rw [partialDeriv_dotProduct h1 h3, partialDeriv_crossProduct (h2 j) (h2 k)]

/-- **The derivative of the area density is a divergence**:
`∂_i ω_jk = ∂_j ω_ik + ∂_k ω_ji` for a `C²` field of unit vectors. -/
theorem partialDeriv_areaDensity (hM : ContDiff ℝ 2 M) (h1 : ∀ y, M y ⬝ᵥ M y = 1)
    (i j k : Fin d) :
    partialDeriv i (areaDensity M j k) x
      = partialDeriv j (areaDensity M i k) x + partialDeriv k (areaDensity M j i) x := by
  have horth := fun l =>
    dotProduct_partialDeriv_eq_zero_of_const (x := x) (hM.differentiable two_ne_zero x) h1 l
  have h0 := dotProduct_cross_eq_zero_of_orthogonal (h1 x) (horth i) (horth j) (horth k)
  have e1 : partialDeriv j M x ⬝ᵥ (partialDeriv i M x ⨯₃ partialDeriv k M x)
      = -(partialDeriv i M x ⬝ᵥ (partialDeriv j M x ⨯₃ partialDeriv k M x)) := by
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val]
    ring
  have e2 : partialDeriv k M x ⬝ᵥ (partialDeriv j M x ⨯₃ partialDeriv i M x)
      = -(partialDeriv i M x ⬝ᵥ (partialDeriv j M x ⨯₃ partialDeriv k M x)) := by
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val]
    ring
  rw [partialDeriv_areaDensity_expand hM, partialDeriv_areaDensity_expand hM,
    partialDeriv_areaDensity_expand hM, e1, e2, h0, partialDeriv_comm hM j i,
    partialDeriv_comm hM k j, partialDeriv_comm hM k i]
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val, Pi.add_apply]
  ring

end PhysicsMath.Mathematics
