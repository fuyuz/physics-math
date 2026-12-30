module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import PhysicsMath.Mathematics.SphereMoments

/-!
# Fourth moments of the unit sphere, and the transverse traceless projection

`∫ n_i n_j n_k n_l dn = (4π/15)(δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk)` over the unit sphere of
three-dimensional space, and the projection `Λ_n M = P M P - ½ tr(P M) P`, `P = 1 - n nᵀ`, of
symmetric matrices onto the symmetric traceless matrices with `M n = 0`. For symmetric traceless
`Q` the mean of `|Λ_n Q|²` is `(2/5) |Q|²`. Pure mathematics; no physical assumption is used.

## Main results
- `integral_sphereMeasure_mul_four`: the fourth moments
- `transverseProjection_*`: `Λ_n` is the orthogonal projection
- `integral_sum_sq_transverseProjection`: `∫ |Λ_n Q|² dn = (8π/5) |Q|²`
-/

@[expose] public section

open MeasureTheory Real Matrix

namespace PhysicsMath.Mathematics

/-! ### Fourth moments -/

theorem integrable_sphereMeasure_of_continuous {F : (Fin 3 → ℝ) → ℝ} (hF : Continuous F) :
    Integrable F (sphereMeasure 3) := by
  obtain ⟨C, hC⟩ := (isCompact_setOf_dotProduct_self_eq_one (d := 3)).exists_bound_of_continuousOn
    hF.continuousOn
  exact Integrable.of_bound hF.aestronglyMeasurable C
    ((ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => hC n hn)

private theorem integral_pow_four_eq (i j : Fin 3) :
    ∫ n, n i ^ 4 ∂sphereMeasure 3 = ∫ n, n j ^ 4 ∂sphereMeasure 3 := by
  set L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) with hL
  have hi : ∀ n : Space3, isometryMap L n i = n j := fun n => by
    simp [isometryMap, hL, Equiv.piCongrLeft', Equiv.symm_swap]
  have h1 := integral_sphereMeasure_comp_isometryMap L (F := fun n => n i ^ 4)
    ((continuous_apply i).pow 4)
  simp only [hi] at h1
  exact h1.symm

private theorem integral_sq_mul_sq_eq {i j k l : Fin 3} (σ : Equiv.Perm (Fin 3)) (hi : σ i = k)
    (hj : σ j = l) :
    ∫ n, n i ^ 2 * n j ^ 2 ∂sphereMeasure 3 = ∫ n, n k ^ 2 * n l ^ 2 ∂sphereMeasure 3 := by
  set L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm with hL
  have h : ∀ (n : Space3) a, isometryMap L n a = n (σ a) := fun n a => by
    simp [isometryMap, hL, Equiv.piCongrLeft']
  have h1 := integral_sphereMeasure_comp_isometryMap L (F := fun n => n i ^ 2 * n j ^ 2)
    (((continuous_apply i).pow 2).mul ((continuous_apply j).pow 2))
  simp only [h, hi, hj] at h1
  exact h1.symm

/-- The reflection that exchanges the first axis with the diagonal `(e₀ + e₁)/√2` shows
`∫ n₀⁴ = 3 ∫ n₀² n₁²`. -/
private theorem integral_pow_four_eq_three_mul :
    ∫ n : Fin 3 → ℝ, n 0 ^ 4 ∂sphereMeasure 3
      = 3 * ∫ n : Fin 3 → ℝ, n 0 ^ 2 * n 1 ^ 2 ∂sphereMeasure 3 := by
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1 with he
  set c : ℝ := (√2)⁻¹ with hc
  have hc2 : c ^ 2 = 1 / 2 := by
    rw [hc, inv_pow, sq_sqrt (by norm_num)]
    norm_num
  set v : EuclideanSpace ℝ (Fin 3) := c • (e 0 + e 1) with hv
  have hn0 : ‖e 0‖ = 1 := by simp [he]
  have hnv : ‖v‖ = 1 := by
    have h : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [hv, he]
      linear_combination 2 * hc2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 h
  set L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Submodule.reflection (ℝ ∙ (v - e 0))ᗮ with hL
  have hLv : L v = e 0 := Submodule.reflection_sub (hnv.trans hn0.symm)
  have hL0 : L (e 0) = v := by rw [← hLv, hL, Submodule.reflection_reflection]
  have hcoord : ∀ n : Space3, isometryMap L n 0 = c * (n 0 + n 1) := fun n => by
    have h : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 = inner ℝ x (e 0) := fun x => by
      simp [he, EuclideanSpace.inner_single_right]
    change L (WithLp.toLp 2 n) 0 = _
    rw [h, ← hLv, L.inner_map_map, hv, real_inner_smul_right, inner_add_right, ← h]
    simp [he, EuclideanSpace.inner_single_right]
  have h1 := integral_sphereMeasure_comp_isometryMap L (F := fun n => n 0 ^ 4)
    ((continuous_apply 0).pow 4)
  have hexp : ∀ n : Space3, isometryMap L n 0 ^ 4 = 1 / 4 * (n 0 ^ 4 + n 1 ^ 4)
      + 3 / 2 * (n 0 ^ 2 * n 1 ^ 2) + (n 0 ^ 3 * n 1 + n 0 * n 1 ^ 3) := fun n => by
    rw [hcoord, mul_pow, show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
    ring
  -- the odd terms vanish
  set M : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ with hM
  have hodd : ∫ n : Fin 3 → ℝ, n 0 ^ 3 * n 1 + n 0 * n 1 ^ 3 ∂sphereMeasure 3 = 0 := by
    have m0 : ∀ n : Space3, isometryMap M n 0 = -n 0 := fun n => by simp [isometryMap, hM]
    have m1 : ∀ n : Space3, isometryMap M n 1 = n 1 := fun n => by simp [isometryMap, hM]
    have h2 := integral_sphereMeasure_comp_isometryMap M
      (F := fun n => n 0 ^ 3 * n 1 + n 0 * n 1 ^ 3) (by fun_prop)
    have e2 : ∀ n : Fin 3 → ℝ, (-n 0) ^ 3 * n 1 + -n 0 * n 1 ^ 3
        = -(n 0 ^ 3 * n 1 + n 0 * n 1 ^ 3) := fun n => by ring
    simp only [m0, m1, e2, integral_neg] at h2
    linarith
  simp only [hexp] at h1
  have i4 : ∀ k : Fin 3, Integrable (fun n : Fin 3 → ℝ => n k ^ 4) (sphereMeasure 3) := fun k =>
    integrable_sphereMeasure_of_continuous ((continuous_apply k).pow 4)
  have i22 : Integrable (fun n : Fin 3 → ℝ => n 0 ^ 2 * n 1 ^ 2) (sphereMeasure 3) :=
    integrable_sphereMeasure_of_continuous (by fun_prop)
  have iodd : Integrable (fun n : Fin 3 → ℝ => n 0 ^ 3 * n 1 + n 0 * n 1 ^ 3) (sphereMeasure 3) :=
    integrable_sphereMeasure_of_continuous (by fun_prop)
  have isum : Integrable (fun n : Fin 3 → ℝ => 1 / 4 * (n 0 ^ 4 + n 1 ^ 4)) (sphereMeasure 3) :=
    ((i4 0).add (i4 1)).const_mul _
  rw [integral_add (isum.fun_add (i22.const_mul _)) iodd,
    integral_add isum (i22.const_mul _), integral_const_mul, integral_const_mul,
    integral_add (i4 0) (i4 1), integral_pow_four_eq 1 0, hodd] at h1
  linarith

private theorem integral_pow_four_and_sq_mul_sq :
    (∀ i : Fin 3, ∫ n, n i ^ 4 ∂sphereMeasure 3 = 4 * π / 5) ∧
      ∀ i j : Fin 3, i ≠ j → ∫ n, n i ^ 2 * n j ^ 2 ∂sphereMeasure 3 = 4 * π / 15 := by
  set a := ∫ n : Fin 3 → ℝ, n 0 ^ 4 ∂sphereMeasure 3 with ha
  set b := ∫ n : Fin 3 → ℝ, n 0 ^ 2 * n 1 ^ 2 ∂sphereMeasure 3 with hb
  have hab : a = 3 * b := integral_pow_four_eq_three_mul
  have h4 : ∀ i : Fin 3, ∫ n, n i ^ 4 ∂sphereMeasure 3 = a := fun i => integral_pow_four_eq i 0
  have h22 : ∀ i j : Fin 3, i ≠ j → ∫ n, n i ^ 2 * n j ^ 2 ∂sphereMeasure 3 = b := by
    intro i j hij
    have : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ i = 0 ∧ σ j = 1 := by decide
    obtain ⟨σ, h0, h1⟩ := this i j hij
    exact integral_sq_mul_sq_eq σ h0 h1
  have hint : ∀ i j : Fin 3, Integrable (fun n : Fin 3 → ℝ => n i ^ 2 * n j ^ 2)
      (sphereMeasure 3) := fun i j => integrable_sphereMeasure_of_continuous (by fun_prop)
  have htot : ∑ i : Fin 3, ∑ j : Fin 3, ∫ n, n i ^ 2 * n j ^ 2 ∂sphereMeasure 3 = 4 * π := by
    simp only [← integral_finsetSum _ fun j _ => hint _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    have h1 : ∀ᵐ n ∂sphereMeasure 3, ∑ i : Fin 3, ∑ j : Fin 3, n i ^ 2 * n j ^ 2 = (1 : ℝ) := by
      refine (ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => ?_
      have h : ∑ i : Fin 3, n i ^ 2 = 1 := by
        rw [← hn, dotProduct]
        exact Finset.sum_congr rfl fun i _ => sq (n i)
      rw [← Finset.sum_mul_sum, h, one_mul]
    rw [integral_congr_ae h1, integral_const, sphereMeasure_three_real_univ, smul_eq_mul, mul_one]
  have hsq : ∀ i : Fin 3, ∫ n, n i ^ 2 * n i ^ 2 ∂sphereMeasure 3 = a := fun i => by
    rw [← h4 i]
    exact integral_congr_ae (ae_of_all _ fun n => by ring)
  simp only [Fin.sum_univ_three, hsq, h22 0 1 (by decide), h22 0 2 (by decide),
    h22 1 0 (by decide), h22 1 2 (by decide), h22 2 0 (by decide), h22 2 1 (by decide)] at htot
  have hb' : b = 4 * π / 15 := by linarith
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [h4, hab, hb']
    ring
  · rw [h22 i j hij, hb']

/-- A monomial in which one coordinate appears an odd number of times integrates to zero. -/
private theorem integral_eq_zero_of_reflect (m : Fin 3) {F : (Fin 3 → ℝ) → ℝ} (hF : Continuous F)
    (hodd : ∀ n : Fin 3 → ℝ, F (fun k => (if k = m then -1 else 1) * n k) = -F n) :
    ∫ n, F n ∂sphereMeasure 3 = 0 := by
  set L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = m then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ with hL
  have h : ∀ n : Space3, isometryMap L n = fun k => (if k = m then -1 else 1) * n k := by
    intro n
    funext k
    rcases eq_or_ne k m with hk | hk <;> simp [isometryMap, hL, hk]
  have h1 := integral_sphereMeasure_comp_isometryMap L hF
  simp only [h, hodd, integral_neg] at h1
  linarith

/-- **Fourth moments of the unit sphere**:
`∫ n_i n_j n_k n_l dn = (4π/15)(δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk)`. -/
theorem integral_sphereMeasure_mul_four (i j k l : Fin 3) :
    ∫ n, n i * n j * n k * n l ∂sphereMeasure 3
      = 4 * π / 15 * ((if i = j then 1 else 0) * (if k = l then 1 else 0)
        + (if i = k then 1 else 0) * (if j = l then 1 else 0)
        + (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  obtain ⟨h4, h22⟩ := integral_pow_four_and_sq_mul_sq
  have hc : Continuous fun n : Fin 3 → ℝ => n i * n j * n k * n l := by fun_prop
  by_cases hp : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  · have key : ∀ a b : Fin 3, ∫ n, n a ^ 2 * n b ^ 2 ∂sphereMeasure 3
        = 4 * π / 15 * (if a = b then 3 else 1) := by
      intro a b
      split_ifs with hab
      · subst hab
        have e : ∀ n : Fin 3 → ℝ, n a ^ 2 * n a ^ 2 = n a ^ 4 := fun n => by ring
        simp only [e, h4]
        ring
      · rw [h22 a b hab, mul_one]
    -- in each of the three pairings the monomial is a product of two squares
    obtain ⟨a, b, hm, hd⟩ : ∃ a b : Fin 3, (∀ n : Fin 3 → ℝ,
        n i * n j * n k * n l = n a ^ 2 * n b ^ 2) ∧
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0)
          + (if i = k then 1 else 0) * (if j = l then 1 else 0)
          + (if i = l then 1 else 0) * (if j = k then 1 else 0))
          = if a = b then 3 else 1 := by
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1 h2
        refine ⟨i, k, fun n => by ring, ?_⟩
        rcases eq_or_ne i k with h | h
        · subst h
          norm_num
        · simp [h]
      · subst h1 h2
        refine ⟨i, j, fun n => by ring, ?_⟩
        rcases eq_or_ne i j with h | h
        · subst h
          norm_num
        · simp [h, h.symm]
      · subst h1 h2
        refine ⟨i, j, fun n => by ring, ?_⟩
        rcases eq_or_ne i j with h | h
        · subst h
          norm_num
        · simp [h, h.symm]
    simp only [hm, key, hd]
  · have hex : ∀ i j k l : Fin 3, ¬((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)) →
        ∃ m : Fin 3, ((if i = m then (-1 : ℤ) else 1) * (if j = m then -1 else 1)
          * (if k = m then -1 else 1) * (if l = m then -1 else 1)) = -1 := by decide
    obtain ⟨m, hm⟩ := hex i j k l hp
    have hm' : ((if i = m then (-1 : ℝ) else 1) * (if j = m then -1 else 1)
        * (if k = m then -1 else 1) * (if l = m then -1 else 1)) = -1 := by
      exact_mod_cast hm
    rw [integral_eq_zero_of_reflect m hc fun n => by
      linear_combination (n i * n j * n k * n l) * hm']
    have hz : ∀ a b c d : Fin 3, ¬(a = b ∧ c = d) →
        (if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) = 0 := fun a b c d h => by
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ h
      all_goals simp
    rw [not_or, not_or] at hp
    rw [hz _ _ _ _ hp.1, hz _ _ _ _ hp.2.1, hz _ _ _ _ hp.2.2]
    ring

/-! ### The transverse traceless projection -/

/-- The projection `P = 1 - n nᵀ` onto the plane orthogonal to the unit vector `n`. -/
def planeProjection (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - vecMulVec n n

/-- `Λ_n M = P M P - ½ tr(P M) P`, `P = 1 - n nᵀ`. -/
noncomputable def transverseProjection (n : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  planeProjection n * M * planeProjection n
    - ((planeProjection n * M).trace / 2) • planeProjection n

variable {n : Fin 3 → ℝ} {M N : Matrix (Fin 3) (Fin 3) ℝ}

theorem planeProjection_isSymm (n : Fin 3 → ℝ) : (planeProjection n).IsSymm :=
  isSymm_one.sub (transpose_vecMulVec n n)

theorem planeProjection_mul_self (hn : n ⬝ᵥ n = 1) :
    planeProjection n * planeProjection n = planeProjection n := by
  have h : vecMulVec n n * vecMulVec n n = vecMulVec n n := by
    rw [vecMulVec_mul_vecMulVec, hn, one_smul]
  rw [planeProjection, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one, sub_self, sub_zero]

theorem planeProjection_mulVec_self (hn : n ⬝ᵥ n = 1) : planeProjection n *ᵥ n = 0 := by
  rw [planeProjection, sub_mulVec, one_mulVec, vecMulVec_mulVec, hn, MulOpposite.op_one,
    one_smul, sub_self]

theorem trace_planeProjection (hn : n ⬝ᵥ n = 1) : (planeProjection n).trace = 2 := by
  rw [planeProjection, trace_sub, trace_one, trace_vecMulVec, hn, Fintype.card_fin]
  norm_num

theorem transverseProjection_add (n : Fin 3 → ℝ) (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    transverseProjection n (M + N) = transverseProjection n M + transverseProjection n N := by
  simp only [transverseProjection, Matrix.mul_add, Matrix.add_mul, trace_add]
  module

theorem transverseProjection_smul (n : Fin 3 → ℝ) (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    transverseProjection n (c • M) = c • transverseProjection n M := by
  simp only [transverseProjection, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  module

theorem transverseProjection_isSymm (n : Fin 3 → ℝ) (hM : M.IsSymm) :
    (transverseProjection n M).IsSymm := by
  have hP := planeProjection_isSymm n
  have h : (planeProjection n * M * planeProjection n).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hP.eq, hM.eq, Matrix.mul_assoc]
  exact h.sub (hP.smul _)

theorem transverseProjection_mulVec (hn : n ⬝ᵥ n = 1) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    transverseProjection n M *ᵥ n = 0 := by
  rw [transverseProjection, sub_mulVec, smul_mulVec, ← mulVec_mulVec,
    planeProjection_mulVec_self hn, mulVec_zero, smul_zero, sub_zero]

theorem trace_transverseProjection (hn : n ⬝ᵥ n = 1) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (transverseProjection n M).trace = 0 := by
  rw [transverseProjection, trace_sub, trace_smul, trace_mul_comm, ← Matrix.mul_assoc,
    planeProjection_mul_self hn, trace_planeProjection hn, smul_eq_mul]
  ring

/-- A symmetric traceless matrix that annihilates `n` is its own projection. -/
theorem transverseProjection_eq_self (hM : M.IsSymm) (hMn : M *ᵥ n = 0) (htr : M.trace = 0) :
    transverseProjection n M = M := by
  have h1 : vecMulVec n n * M = 0 := by
    rw [vecMulVec_mul, ← mulVec_transpose, hM.eq, hMn]
    exact vecMulVec_zero _
  have h2 : M * vecMulVec n n = 0 := by
    rw [mul_vecMulVec, hMn]
    exact zero_vecMulVec _
  have h3 : planeProjection n * M = M := by
    rw [planeProjection, Matrix.sub_mul, Matrix.one_mul, h1, sub_zero]
  have h4 : M * planeProjection n = M := by
    rw [planeProjection, Matrix.mul_sub, Matrix.mul_one, h2, sub_zero]
  rw [transverseProjection, h3, h4, htr, zero_div, zero_smul, sub_zero]

/-- `Λ_n` removes multiples of the unit matrix: only the traceless part of `M` matters. -/
theorem transverseProjection_one (hn : n ⬝ᵥ n = 1) : transverseProjection n 1 = 0 := by
  rw [transverseProjection, Matrix.mul_one, planeProjection_mul_self hn,
    trace_planeProjection hn, div_self two_ne_zero, one_smul, sub_self]

/-- `Λ_n` removes the matrices `n ξᵀ + ξ nᵀ`. -/
theorem transverseProjection_gauge (hn : n ⬝ᵥ n = 1) (ξ : Fin 3 → ℝ) :
    transverseProjection n (vecMulVec n ξ + vecMulVec ξ n) = 0 := by
  have h1 : planeProjection n * vecMulVec n ξ = 0 := by
    rw [mul_vecMulVec, planeProjection_mulVec_self hn]
    exact zero_vecMulVec _
  have h2 : vecMulVec ξ n * planeProjection n = 0 := by
    rw [vecMulVec_mul, ← mulVec_transpose, (planeProjection_isSymm n).eq,
      planeProjection_mulVec_self hn]
    exact vecMulVec_zero _
  have h3 : (planeProjection n * (vecMulVec n ξ + vecMulVec ξ n)).trace = 0 := by
    rw [Matrix.mul_add, h1, zero_add, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
      dotProduct_mulVec, ← mulVec_transpose, (planeProjection_isSymm n).eq,
      planeProjection_mulVec_self hn, zero_dotProduct]
  have h4 : planeProjection n * (vecMulVec n ξ + vecMulVec ξ n) * planeProjection n = 0 := by
    rw [Matrix.mul_add, h1, zero_add, Matrix.mul_assoc, h2, Matrix.mul_zero]
  rw [transverseProjection, h3, h4, zero_div, zero_smul, sub_zero]

/-- `Λ_n` is symmetric for the product `tr(A B)`. -/
theorem trace_transverseProjection_mul (n : Fin 3 → ℝ) (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    (transverseProjection n M * N).trace = (M * transverseProjection n N).trace := by
  set P := planeProjection n with hP
  have h : (P * M * P * N).trace = (M * (P * N * P)).trace := by
    rw [Matrix.mul_assoc (P * M), Matrix.mul_assoc P M, trace_mul_comm, Matrix.mul_assoc M,
      Matrix.mul_assoc P N]
  have h' : (M * P).trace = (P * M).trace := trace_mul_comm _ _
  simp only [transverseProjection, ← hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, h, h']
  ring

/-- `Λ_n` is a projection. -/
theorem transverseProjection_idem (hn : n ⬝ᵥ n = 1) (hM : M.IsSymm) :
    transverseProjection n (transverseProjection n M) = transverseProjection n M :=
  transverseProjection_eq_self (transverseProjection_isSymm n hM)
    (transverseProjection_mulVec hn M) (trace_transverseProjection hn M)

private theorem sum_sq_eq_trace (hM : M.IsSymm) : ∑ i, ∑ j, M i j ^ 2 = (M * M).trace := by
  simp only [trace, diag, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM.apply i j, sq]

/-- `|Λ_n Q|² = |Q|² - 2 |Q n|² + ½ (n·Q n)²` for symmetric traceless `Q` and a unit vector
`n`. -/
theorem sum_sq_transverseProjection (hn : n ⬝ᵥ n = 1) (hM : M.IsSymm) (htr : M.trace = 0) :
    ∑ i, ∑ j, transverseProjection n M i j ^ 2
      = (∑ i, ∑ j, M i j ^ 2) - 2 * ((M *ᵥ n) ⬝ᵥ (M *ᵥ n)) + (n ⬝ᵥ (M *ᵥ n)) ^ 2 / 2 := by
  have hn3 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    rw [← hn, dotProduct, Fin.sum_univ_three]
    ring
  have h10 : M 1 0 = M 0 1 := hM.apply 0 1
  have h20 : M 2 0 = M 0 2 := hM.apply 0 2
  have h21 : M 2 1 = M 1 2 := hM.apply 1 2
  have h22 : M 2 2 = -M 0 0 - M 1 1 := by
    rw [trace_fin_three] at htr
    linear_combination htr
  rw [sum_sq_eq_trace (transverseProjection_isSymm n hM), trace_transverseProjection_mul,
    transverseProjection_idem hn hM, sum_sq_eq_trace hM]
  set P := planeProjection n with hP
  have h1 : (P * M).trace = -(n ⬝ᵥ (M *ᵥ n)) := by
    rw [hP, planeProjection, Matrix.sub_mul, Matrix.one_mul, trace_sub, htr, zero_sub,
      vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]
  have h2 : (M * (P * M * P)).trace
      = (M * M).trace - 2 * ((M *ᵥ n) ⬝ᵥ (M *ᵥ n)) + (n ⬝ᵥ (M *ᵥ n)) ^ 2 := by
    have e : M * (P * M * P) = M * M - M * vecMulVec n n * M - M * M * vecMulVec n n
        + M * vecMulVec n n * M * vecMulVec n n := by
      rw [hP, planeProjection]
      noncomm_ring
    have hv : n ᵥ* M = M *ᵥ n := by rw [← mulVec_transpose, hM.eq]
    have a : (M * vecMulVec n n * M).trace = (M *ᵥ n) ⬝ᵥ (M *ᵥ n) := by
      rw [mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, hv]
    have b : (M * M * vecMulVec n n).trace = (M *ᵥ n) ⬝ᵥ (M *ᵥ n) := by
      rw [mul_vecMulVec, trace_vecMulVec, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, hv]
    have c : (M * vecMulVec n n * M * vecMulVec n n).trace = (n ⬝ᵥ (M *ᵥ n)) ^ 2 := by
      rw [mul_vecMulVec, trace_vecMulVec, ← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec,
        op_smul_eq_smul, mulVec_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm (M *ᵥ n) n,
        sq]
    rw [e, trace_add, trace_sub, trace_sub, a, b, c]
    ring
  have h3 : (M * P).trace = -(n ⬝ᵥ (M *ᵥ n)) := by rw [trace_mul_comm, h1]
  have h4 : (M * transverseProjection n M).trace
      = (M * (P * M * P)).trace - (P * M).trace / 2 * (M * P).trace := by
    rw [transverseProjection, ← hP, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
      smul_eq_mul]
  rw [h4, h1, h2, h3]
  ring

theorem continuous_transverseProjection (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    Continuous fun n => transverseProjection n M i j := by
  have hP : Continuous fun n : Fin 3 → ℝ => planeProjection n := by
    unfold planeProjection
    exact continuous_const.sub (continuous_id.matrix_vecMulVec continuous_id)
  have h : Continuous fun n => transverseProjection n M := by
    unfold transverseProjection
    exact ((hP.matrix_mul continuous_const).matrix_mul hP).sub
      (((hP.matrix_mul continuous_const).matrix_trace.div_const 2).smul hP)
  exact h.matrix_elem i j

/-- **The mean of the transverse traceless part**: `∫ |Λ_n Q|² dn = (8π/5) |Q|²` for symmetric
traceless `Q`. -/
theorem integral_sum_sq_transverseProjection (hM : M.IsSymm) (htr : M.trace = 0) :
    ∫ n, ∑ i, ∑ j, transverseProjection n M i j ^ 2 ∂sphereMeasure 3
      = 8 * π / 5 * ∑ i, ∑ j, M i j ^ 2 := by
  set S := ∑ i, ∑ j, M i j ^ 2 with hS
  -- the second and fourth moments
  have h2 : ∫ n, (M *ᵥ n) ⬝ᵥ (M *ᵥ n) ∂sphereMeasure 3 = 4 * π / 3 * S := by
    have e : ∀ n : Fin 3 → ℝ, (M *ᵥ n) ⬝ᵥ (M *ᵥ n)
        = ∑ i, ∑ j, ∑ k, M i j * M i k * (n j * n k) := fun n => by
      simp only [dotProduct, mulVec, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have hi : ∀ i j k : Fin 3, Integrable (fun n : Fin 3 → ℝ => M i j * M i k * (n j * n k))
        (sphereMeasure 3) := fun i j k => (integrable_sphereMeasure_mul j k).const_mul _
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hi i j k, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi i j k,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hi i j k]
    simp only [integral_const_mul, integral_sphereMeasure_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have h4 : ∫ n, (n ⬝ᵥ (M *ᵥ n)) ^ 2 ∂sphereMeasure 3 = 8 * π / 15 * S := by
    have e : ∀ n : Fin 3 → ℝ, (n ⬝ᵥ (M *ᵥ n)) ^ 2
        = ∑ i, ∑ j, ∑ k, ∑ l, M i j * M k l * (n i * n j * n k * n l) := fun n => by
      have h : n ⬝ᵥ (M *ᵥ n) = ∑ i, ∑ j, M i j * (n i * n j) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hi : ∀ i j k l : Fin 3, Integrable
        (fun n : Fin 3 → ℝ => M i j * M k l * (n i * n j * n k * n l)) (sphereMeasure 3) :=
      fun i j k l => (integrable_sphereMeasure_of_continuous (by fun_prop)).const_mul _
    have hsum : ∫ n, (n ⬝ᵥ (M *ᵥ n)) ^ 2 ∂sphereMeasure 3
        = ∑ i, ∑ j, ∑ k, ∑ l, M i j * M k l
          * ∫ n, n i * n j * n k * n l ∂sphereMeasure 3 := by
      simp only [e]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi i j k l]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun l _ => hi i j k l]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi i j k l]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => hi i j k l]
      exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    have h10 : M 1 0 = M 0 1 := hM.apply 0 1
    have h20 : M 2 0 = M 0 2 := hM.apply 0 2
    have h21 : M 2 1 = M 1 2 := hM.apply 1 2
    have h22 : M 2 2 = -M 0 0 - M 1 1 := by
      rw [trace_fin_three] at htr
      linear_combination htr
    rw [hsum, hS]
    simp only [integral_sphereMeasure_mul_four, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, h10, h20, h21, h22]
    ring
  have i2 : Integrable (fun n : Fin 3 → ℝ => (M *ᵥ n) ⬝ᵥ (M *ᵥ n)) (sphereMeasure 3) :=
    integrable_sphereMeasure_of_continuous
      ((continuous_const.matrix_mulVec continuous_id).dotProduct
        (continuous_const.matrix_mulVec continuous_id))
  have i4 : Integrable (fun n : Fin 3 → ℝ => (n ⬝ᵥ (M *ᵥ n)) ^ 2) (sphereMeasure 3) :=
    integrable_sphereMeasure_of_continuous
      ((continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).pow 2)
  have e : ∀ᵐ n ∂sphereMeasure 3, ∑ i, ∑ j, transverseProjection n M i j ^ 2
      = S - 2 * ((M *ᵥ n) ⬝ᵥ (M *ᵥ n)) + (n ⬝ᵥ (M *ᵥ n)) ^ 2 / 2 :=
    (ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => sum_sq_transverseProjection hn hM htr
  have i2' : Integrable (fun n : Fin 3 → ℝ => S - 2 * ((M *ᵥ n) ⬝ᵥ (M *ᵥ n)))
      (sphereMeasure 3) := (integrable_const S).sub (i2.const_mul 2)
  rw [integral_congr_ae e, integral_add i2' (i4.div_const 2),
    integral_sub (integrable_const S) (i2.const_mul 2), integral_const, integral_const_mul,
    integral_div, sphereMeasure_three_real_univ, h2, h4, smul_eq_mul]
  ring

end PhysicsMath.Mathematics
