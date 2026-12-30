module

public import PhysicsMath.AtomicPhysics.Transitions.TensorOperators
public import PhysicsMath.QuantumMechanics.AngularMomentum.Representations

/-!
# The standard basis of a multiplet

A multiplet of angular momentum `j = n/2` is given by `2j + 1` unit vectors `|j m⟩`,
`m = j, j-1, …, -j`, with the matrix elements of the ladder operators fixed by the usual choice of
the phases. Here `e k` is the state with `m = j - k`, `k = 0, …, n`. Every nonzero invariant
subspace with `J² = ħ² j(j+1)` contains such a basis.

## Physical assumptions
None beyond quantum mechanics. The angular momentum is an input (`AngularMomentum.Triple`).

## Main definitions
- `Multiplet A n`: a standard basis of angular momentum `j = n/2`
- `Multiplet.space`: the space spanned by it

## Main results
- `Multiplet.isMultipletSpace`: the span is invariant and has `J² = ħ² j(j+1)`
- `exists_multiplet`: **every such space contains a standard basis**
- `Multiplet.space_eq_top`: in a space of dimension `2j + 1` it spans everything, e.g.
  `exists_multiplet_spanning_spinRep`

## Not covered
Infinite-dimensional spaces and unbounded operators; the orbital angular momentum of
`L²(ℝ³)` is not built here.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.AtomicPhysics.Transitions

open QuantumMechanics.AngularMomentum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ}

/-- **A multiplet of angular momentum `j = n/2` with its standard basis**: unit vectors `e k`,
`k = 0, …, n`, the state `e k` having `m = j - k`. The values of `e` above `n` play no role. -/
structure Multiplet (A : Triple ħ H) (n : ℕ) where
  /-- The basis vectors `|j, j - k⟩`. -/
  vec : ℕ → H
  /-- They are unit vectors. -/
  norm_vec : ∀ k ≤ n, ‖vec k‖ = 1
  /-- `J₃ |j m⟩ = ħm |j m⟩`. -/
  third : ∀ k ≤ n, A.J 2 (vec k) = ((ħ * (n / 2 - k) : ℝ) : ℂ) • vec k
  /-- `J₊ |j m⟩ = ħ √(j(j+1) - m(m+1)) |j, m+1⟩`. -/
  raise : ∀ k ≤ n, A.raise (vec k)
    = ((ħ * ladderCoeff (n / 2) (n / 2 - k) : ℝ) : ℂ) • vec (k - 1)
  /-- `J₋ |j m⟩ = ħ √(j(j+1) - m(m-1)) |j, m-1⟩`. -/
  lower : ∀ k ≤ n, A.lower (vec k)
    = ((ħ * ladderCoeff (n / 2) (n / 2 - k - 1) : ℝ) : ℂ) • vec (k + 1)

namespace Multiplet

variable {A : Triple ħ H} {n : ℕ} (M : Multiplet A n)

/-- States with different `m` are orthogonal. -/
theorem orthonormal : Orthonormal ℂ fun k : Fin (n + 1) => M.vec k := by
  refine ⟨fun k => M.norm_vec _ (Nat.le_of_lt_succ k.2), fun k l hkl => ?_⟩
  have hk := Nat.le_of_lt_succ k.2
  have hl := Nat.le_of_lt_succ l.2
  have h := A.inner_J 2 (M.vec k) (M.vec l)
  rw [M.third k hk, M.third l hl, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  have h' : (((ħ * (n / 2 - (k : ℕ)) : ℝ) : ℂ) - ((ħ * (n / 2 - (l : ℕ)) : ℝ) : ℂ))
      * ⟪M.vec k, M.vec l⟫_ℂ = 0 := by linear_combination h
  refine (mul_eq_zero.mp h').resolve_left fun h0 => hkl ?_
  have h1 := mul_left_cancel₀ A.hbar_pos.ne' (Complex.ofReal_injective (sub_eq_zero.mp h0))
  exact Fin.ext (by exact_mod_cast (by linarith : ((k : ℕ) : ℝ) = (l : ℕ)))

/-- The space spanned by the standard basis. -/
def space : Submodule ℂ H := Submodule.span ℂ (Set.range fun k : Fin (n + 1) => M.vec k)

theorem vec_mem_space {k : ℕ} (hk : k ≤ n) : M.vec k ∈ M.space :=
  Submodule.subset_span ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩

instance : FiniteDimensional ℂ M.space :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- The dimension of the multiplet is `2j + 1`. -/
theorem finrank_space : Module.finrank ℂ M.space = n + 1 := by
  rw [space, finrank_span_eq_card M.orthonormal.linearIndependent, Fintype.card_fin]

/-- In a space of dimension `2j + 1` the standard basis spans everything. -/
theorem space_eq_top [FiniteDimensional ℂ H] (h : Module.finrank ℂ H = n + 1) : M.space = ⊤ :=
  Submodule.eq_top_of_finrank_eq (M.finrank_space.trans h.symm)

/-- A linear property of the angular momentum is checked on the standard basis: the ladder
operators and `J₃` map the multiplet into itself, and so do the components. -/
theorem J_mem_space (i : Fin 3) {v : H} (hv : v ∈ M.space) : A.J i v ∈ M.space := by
  have key : ∀ (B : H →L[ℂ] H), (∀ k ≤ n, B (M.vec k) ∈ M.space) → ∀ v ∈ M.space,
      B v ∈ M.space := by
    intro B hB v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact hB k (Nat.le_of_lt_succ k.2)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have hr : ∀ k ≤ n, A.raise (M.vec k) ∈ M.space := fun k hk => by
    rw [M.raise k hk]
    exact Submodule.smul_mem _ _ (M.vec_mem_space (le_trans (Nat.sub_le _ _) hk))
  have hl : ∀ k ≤ n, A.lower (M.vec k) ∈ M.space := fun k hk => by
    rw [M.lower k hk]
    rcases hk.lt_or_eq with h | rfl
    · exact Submodule.smul_mem _ _ (M.vec_mem_space h)
    · have e : (k : ℝ) / 2 - k - 1 = -((k : ℝ) / 2) - 1 := by ring
      rw [e, ladderCoeff_neg_sub_one, mul_zero, Complex.ofReal_zero, zero_smul]
      exact zero_mem _
  have h3 : ∀ k ≤ n, A.J 2 (M.vec k) ∈ M.space := fun k hk => by
    rw [M.third k hk]
    exact Submodule.smul_mem _ _ (M.vec_mem_space hk)
  have h0 : A.J 0 = (2⁻¹ : ℂ) • (A.raise + A.lower) := by
    rw [Triple.raise, Triple.lower]; module
  have h1 : A.J 1 = (-(Complex.I / 2)) • (A.raise - A.lower) := by
    rw [Triple.raise, Triple.lower]
    match_scalars <;> ring_nf
    simp
  fin_cases i
  · refine key _ (fun k hk => ?_) v hv
    change A.J 0 (M.vec k) ∈ M.space
    rw [h0, smul_apply, add_apply]
    exact Submodule.smul_mem _ _ (add_mem (hr k hk) (hl k hk))
  · refine key _ (fun k hk => ?_) v hv
    change A.J 1 (M.vec k) ∈ M.space
    rw [h1, smul_apply, sub_apply]
    exact Submodule.smul_mem _ _ (sub_mem (hr k hk) (hl k hk))
  · exact key _ h3 v hv

/-- `J² |j m⟩ = ħ² j(j+1) |j m⟩`. -/
theorem sq_vec {k : ℕ} (hk : k ≤ n) : A.sq (M.vec k) = casimir ħ n • M.vec k := by
  have h : A.sq = A.lower * A.raise + A.J 2 * A.J 2 + (ħ : ℂ) • A.J 2 := by
    rw [A.lower_mul_raise]; abel
  have hlr : A.lower (A.raise (M.vec k))
      = ((ħ ^ 2 * ladderCoeff (n / 2) (n / 2 - k) ^ 2 : ℝ) : ℂ) • M.vec k := by
    rw [M.raise k hk, map_smul]
    cases k with
    | zero => simp [ladderCoeff_self]
    | succ k =>
      rw [Nat.add_sub_cancel, M.lower k (Nat.le_of_succ_le hk), smul_smul]
      have e : (n : ℝ) / 2 - k - 1 = n / 2 - (k + 1 : ℕ) := by push_cast; ring
      rw [e]
      congr 1
      push_cast
      ring
  have hsq : ladderCoeff (n / 2) (n / 2 - k) ^ 2
      = n / 2 * (n / 2 + 1) - (n / 2 - k) * (n / 2 - k + 1) := by
    refine Real.sq_sqrt ?_
    have h1 : (k : ℝ) ≤ n := by exact_mod_cast hk
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : (n : ℝ) / 2 * (n / 2 + 1) - (n / 2 - k) * (n / 2 - k + 1) = k * (n - k + 1) := by
      ring
    rw [e]
    exact mul_nonneg h2 (by linarith)
  rw [h, add_apply, add_apply, mul_apply_eq_comp, mul_apply_eq_comp, smul_apply, hlr, M.third k hk,
    map_smul, M.third k hk, smul_smul, smul_smul, ← add_smul, ← add_smul, hsq, casimir]
  congr 1
  push_cast
  ring

/-- The span of a standard basis is an invariant subspace with `J² = ħ² j(j+1)`. -/
theorem isMultipletSpace [FiniteDimensional ℂ H] : A.IsMultipletSpace (casimir ħ n) M.space where
  mem i _ hv := M.J_mem_space i hv
  sq_apply v hv := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact M.sq_vec (Nat.le_of_lt_succ k.2)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
    | smul c x _ hx => rw [map_smul, hx, smul_comm]

end Multiplet

/-- **Every nonzero invariant subspace with `J² = ħ² j(j+1)` contains a standard basis.** -/
theorem exists_multiplet [FiniteDimensional ℂ H] {A : Triple ħ H} {n : ℕ} {V : Submodule ℂ H}
    (hV : A.IsMultipletSpace (casimir ħ n) V) (hne : V ≠ ⊥) :
    ∃ M : Multiplet A n, ∀ k ≤ n, M.vec k ∈ V := by
  obtain ⟨w, hw, hm⟩ := hV.exists_multiplet hne
  set u : ℕ → H := fun k => (A.lower ^ k) w with hu
  have hu0 : ∀ k ≤ n, ‖u k‖ ≠ 0 := fun k hk => norm_ne_zero_iff.mpr (hm k hk).2.1
  have husucc : ∀ k, u (k + 1) = A.lower (u k) := fun k => by
    simp only [hu, pow_succ', mul_apply_eq_comp]
  have heig : ∀ k ≤ n, A.IsEigenvector (n / 2) (n / 2 - k) (u k) := fun k hk =>
    ⟨hV.sq_apply _ (hm k hk).1, (hm k hk).2.2⟩
  have hsqrt : ∀ k ≤ n, ladderCoeff (n / 2) (n / 2 - k - 1) ^ 2
      = n / 2 * (n / 2 + 1) - (n / 2 - k) * (n / 2 - k - 1) := by
    intro k hk
    have h1 : (k : ℝ) ≤ n := by exact_mod_cast hk
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : (n : ℝ) / 2 * (n / 2 + 1) - (n / 2 - k - 1) * (n / 2 - k - 1 + 1)
        = n / 2 * (n / 2 + 1) - (n / 2 - k) * (n / 2 - k - 1) := by ring
    have e' : (n : ℝ) / 2 * (n / 2 + 1) - (n / 2 - k) * (n / 2 - k - 1) = (k + 1) * (n - k) := by
      ring
    rw [ladderCoeff, Real.sq_sqrt, e]
    rw [e, e']
    exact mul_nonneg (by linarith) (by linarith)
  -- the norms along the ladder
  have hnorm : ∀ k ≤ n, ‖u (k + 1)‖ = ħ * ladderCoeff (n / 2) (n / 2 - k - 1) * ‖u k‖ := by
    intro k hk
    have h := Triple.norm_sq_lower (heig k hk)
    rw [← husucc, ← hsqrt k hk] at h
    have hc : 0 ≤ ladderCoeff (n / 2) (n / 2 - k - 1) := Real.sqrt_nonneg _
    have hb : 0 ≤ ħ * ladderCoeff (n / 2) (n / 2 - k - 1) * ‖u k‖ :=
      mul_nonneg (mul_nonneg A.hbar_pos.le hc) (norm_nonneg _)
    refine (pow_left_inj₀ (norm_nonneg _) hb two_ne_zero).mp ?_
    rw [h]
    ring
  set e : ℕ → H := fun k => ((‖u k‖⁻¹ : ℝ) : ℂ) • u k with he
  have hmem : ∀ k ≤ n, e k ∈ V := fun k hk => V.smul_mem _ (hm k hk).1
  have hlower : ∀ k ≤ n, A.lower (e k)
      = ((ħ * ladderCoeff (n / 2) (n / 2 - k - 1) : ℝ) : ℂ) • e (k + 1) := by
    intro k hk
    simp only [he, map_smul, ← husucc]
    rcases hk.lt_or_eq with h | h
    · rw [smul_smul]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      have h1 := hu0 (k + 1) h
      rw [hnorm k hk] at h1 ⊢
      rw [mul_inv, mul_inv_cancel_left₀ (left_ne_zero_of_mul h1)]
    · have h0 : ladderCoeff (n / 2) (n / 2 - k - 1) = 0 := by
        rw [h, show (n : ℝ) / 2 - n - 1 = -(n / 2) - 1 by ring, ladderCoeff_neg_sub_one]
      have h1 : u (k + 1) = 0 := by
        rw [← norm_eq_zero, hnorm k hk, h0, mul_zero, zero_mul]
      rw [h1, smul_zero, smul_zero, smul_zero]
  have hraise : ∀ k ≤ n, A.raise (e k)
      = ((ħ * ladderCoeff (n / 2) (n / 2 - k) : ℝ) : ℂ) • e (k - 1) := by
    intro k hk
    cases k with
    | zero => simp [he, hu, hw, ladderCoeff_self]
    | succ k =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have h1 := hu0 (k + 1) hk
      rw [hnorm k hk'] at h1
      have hc : ħ * ladderCoeff (n / 2) (n / 2 - k - 1) ≠ 0 := left_ne_zero_of_mul h1
      have ec : (n : ℝ) / 2 - (k + 1 : ℕ) = n / 2 - k - 1 := by push_cast; ring
      rw [Nat.add_sub_cancel, ec]
      have h2 : e (k + 1) = ((ħ * ladderCoeff (n / 2) (n / 2 - k - 1) : ℝ) : ℂ)⁻¹
          • A.lower (e k) := by
        rw [hlower k hk', inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc)]
      have h3 : A.raise (A.lower (e k))
          = (((ħ * ladderCoeff (n / 2) (n / 2 - k - 1)) ^ 2 : ℝ) : ℂ) • e k := by
        have h4 := DFunLike.congr_fun A.raise_mul_lower (e k)
        have h5 : A.sq (e k) = casimir ħ n • e k := hV.sq_apply _ (hmem k hk')
        have h6 : A.J 2 (e k) = ((ħ * (n / 2 - k) : ℝ) : ℂ) • e k := by
          simp only [he, map_smul, (heig k hk').third_apply]
          rw [smul_comm]
        rw [mul_apply_eq_comp] at h4
        generalize e k = x at h4 h5 h6 ⊢
        rw [h4, add_apply, sub_apply, smul_apply, mul_apply_eq_comp, h5, h6, map_smul, h6,
          smul_smul, smul_smul, ← sub_smul, ← add_smul, mul_pow, hsqrt k hk', casimir]
        congr 1
        push_cast
        ring
      rw [h2, map_smul, h3, smul_smul]
      congr 1
      have hc' := Complex.ofReal_ne_zero.mpr hc
      rw [Complex.ofReal_pow, sq, inv_mul_cancel_left₀ hc']
  refine ⟨⟨e, fun k hk => ?_, fun k hk => ?_, hraise, hlower⟩, hmem⟩
  · rw [he]
    simp only [norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hu0 k hk)
  · simp only [he, map_smul, (heig k hk).third_apply]
    rw [smul_comm]

/-- **The representation `spinRep`** on `ℂ^(2j+1)` has a standard basis that spans the whole
space. -/
theorem exists_multiplet_spanning_spinRep (ħ : ℝ) (n : ℕ) (hħ : 0 < ħ) :
    ∃ M : Multiplet (spinRep ħ n hħ) n, M.space = ⊤ := by
  have hV : (spinRep ħ n hħ).IsMultipletSpace (casimir ħ n) ⊤ :=
    ⟨fun _ _ _ => trivial, fun v _ => by rw [spinRep_sq]; rfl⟩
  have hne : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1)))) ≠ ⊥ := top_ne_bot
  obtain ⟨M, -⟩ := exists_multiplet hV hne
  exact ⟨M, M.space_eq_top finrank_euclideanSpace_fin⟩

end PhysicsMath.AtomicPhysics.Transitions
