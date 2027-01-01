module

public import PhysicsMath.StatisticalMechanics.HeatConduction.Correlations

/-!
# The chain of springs and its equilibrium

The quadratic form of the spring matrix `K` of a chain between two walls, its inverse, and the
second moments `C_eq` of the equilibrium at temperature `1`: `⟨pᵢpⱼ⟩ = δᵢⱼ`, `⟨qᵢpⱼ⟩ = 0` and
`k ⟨rₓr_y⟩ = δₓᵧ - 1/(N+1)`.

## Physical assumptions
As in `Basic.lean`.

## Main definitions
- `greenMatrix`, `equilibriumMoments`

## Main results
- `eq_zero_of_forall_wall_one_eq_zero`: a solution of `K v = s v` that vanishes at the first
  particle vanishes
- `springMatrix_mul_greenMatrix`, `stiffness_mul_bondBond_equilibriumMoments`,
  `posDef_equilibriumMoments`

## References
- Z. Rieder, J. L. Lebowitz, E. Lieb, *Properties of a harmonic crystal in a stationary
  nonequilibrium state*, J. Math. Phys. **8**, 1073 (1967)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.StatisticalMechanics.HeatConduction

variable {N : ℕ}

/-! ### The chain of springs -/

/-- **Propagation along the chain**: let a set of states `(u, w)` be mapped into itself by
`(u, w) ↦ (-K w, u - c w)`, where `K` is the matrix of the springs and `c` is diagonal. If `w`
vanishes at the first particle for all states of the set, the set contains only zero. -/
theorem eq_zero_of_forall_wall_one_eq_zero {𝕜 : Type*} [Field 𝕜] {k : 𝕜} (hk : k ≠ 0)
    (c : Fin N → 𝕜) (V : Set ((Fin N → 𝕜) × (Fin N → 𝕜)))
    (hV : ∀ v ∈ V, (-(springMatrix N k *ᵥ v.2), v.1 - c * v.2) ∈ V)
    (h1 : ∀ v ∈ V, wall v.2 1 = 0) : ∀ v ∈ V, v = 0 := by
  have key : ∀ j, (∀ v ∈ V, ∀ m ≤ j, wall v.1 m = 0)
      ∧ ∀ v ∈ V, ∀ m ≤ j + 1, wall v.2 m = 0 := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun v _ m hm => ?_, fun v hv m hm => ?_⟩
      · rw [Nat.le_zero.1 hm, wall_zero]
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
        · exact wall_zero _
        · exact h1 v hv
    | succ j ih =>
      obtain ⟨hu, hw⟩ := ih
      have hu' : ∀ v ∈ V, ∀ m ≤ j + 1, wall v.1 m = 0 := by
        intro v hv m hm
        rcases Nat.le_succ_iff.1 hm with hm | rfl
        · exact hu v hv m hm
        by_cases hN : j + 1 ≤ N
        swap
        · exact wall_of_lt _ (by omega)
        obtain ⟨i, rfl⟩ : ∃ i : Fin N, j = i := ⟨⟨j, by omega⟩, rfl⟩
        have h2 := hw _ (hV v hv) (i + 1) le_rfl
        have h3 := hw v hv (i + 1) le_rfl
        dsimp only at h2
        rw [wall_apply] at h2 h3 ⊢
        rwa [Pi.sub_apply, Pi.mul_apply, h3, mul_zero, sub_zero] at h2
      refine ⟨hu', fun v hv m hm => ?_⟩
      rcases Nat.le_succ_iff.1 hm with hm | rfl
      · exact hw v hv m hm
      rw [Nat.succ_eq_add_one]
      by_cases hN : j + 1 + 1 ≤ N
      swap
      · exact wall_of_lt _ (by omega)
      obtain ⟨i, rfl⟩ : ∃ i : Fin N, j = i := ⟨⟨j, by omega⟩, rfl⟩
      have h2 := hu' _ (hV v hv) (i + 1) le_rfl
      dsimp only at h2
      rw [wall_apply, Pi.neg_apply, neg_eq_zero, springMatrix_mulVec] at h2
      rw [hw v hv i (by omega), hw v hv (i + 1) le_rfl, mul_zero, sub_zero, zero_sub, mul_neg,
        neg_eq_zero] at h2
      exact (mul_eq_zero.1 h2).resolve_left hk
  intro v hv
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := (key N).1 v hv (i + 1) (by omega)
    rwa [wall_apply] at this
  · have := (key N).2 v hv (i + 1) (by omega)
    rwa [wall_apply] at this

/-- The potential energy of the springs, `q·Kq = k ∑ₓ rₓ²`. -/
theorem dotProduct_springMatrix_mulVec {k : ℝ} (v : Fin N → ℝ) :
    v ⬝ᵥ (springMatrix N k *ᵥ v) = k * ∑ x ∈ range (N + 1), (wall v (x + 1) - wall v x) ^ 2 := by
  have h1 : v ⬝ᵥ (springMatrix N k *ᵥ v)
      = k * ∑ m ∈ range N, wall v (m + 1)
        * (2 * wall v (m + 1) - wall v m - wall v (m + 2)) := by
    rw [dotProduct, mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [springMatrix_mulVec, wall_apply]
    ring
  have h2 : ∀ n, ∑ m ∈ range n, wall v (m + 1) * (2 * wall v (m + 1) - wall v m - wall v (m + 2))
      = (∑ x ∈ range (n + 1), (wall v (x + 1) - wall v x) ^ 2)
        - (wall v (n + 1) - wall v n) * wall v (n + 1) := by
    intro n
    induction n with
    | zero => simp [sq]
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ _ (n + 1)]
      ring
  rw [h1, h2, wall_of_lt v (Nat.lt_succ_self N), mul_zero, sub_zero]

theorem eq_zero_of_dotProduct_springMatrix_mulVec {k : ℝ} (hk : 0 < k) {v : Fin N → ℝ}
    (h : v ⬝ᵥ (springMatrix N k *ᵥ v) = 0) : v = 0 := by
  rw [dotProduct_springMatrix_mulVec, mul_eq_zero, or_iff_right hk.ne',
    sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h
  have h0 : ∀ m ≤ N + 1, wall v m = 0 := by
    intro m
    induction m with
    | zero => exact fun _ => wall_zero v
    | succ m ih =>
      intro hm
      have := sq_eq_zero_iff.1 (h m (mem_range.2 (by omega)))
      rw [sub_eq_zero, ih (by omega)] at this
      exact this
  funext i
  rw [← wall_apply v i]
  exact h0 _ (by omega)

theorem dotProduct_springMatrix_mulVec_nonneg {k : ℝ} (hk : 0 ≤ k) (v : Fin N → ℝ) :
    0 ≤ v ⬝ᵥ (springMatrix N k *ᵥ v) := by
  rw [dotProduct_springMatrix_mulVec]
  exact mul_nonneg hk (sum_nonneg fun _ _ => sq_nonneg _)

/-! ### Equilibrium -/

/-- The inverse of the matrix of the springs, between the sites `a`, `b` of `0 … N+1`. -/
noncomputable def green (N : ℕ) (k : ℝ) (a b : ℕ) : ℝ :=
  (min a b : ℕ) * ((N : ℝ) + 1 - (max a b : ℕ)) / (k * ((N : ℝ) + 1))

theorem green_of_le (k : ℝ) {a b : ℕ} (h : a ≤ b) :
    green N k a b = a * ((N : ℝ) + 1 - b) / (k * ((N : ℝ) + 1)) := by
  rw [green, min_eq_left h, max_eq_right h]

theorem green_comm (k : ℝ) (a b : ℕ) : green N k a b = green N k b a := by
  rw [green, green, min_comm, max_comm]

/-- `green` is the response to a unit force at the site `b`. -/
theorem green_laplacian {k : ℝ} (hk : k ≠ 0) {a b : ℕ} (ha : 1 ≤ a) :
    k * (2 * green N k a b - green N k (a - 1) b - green N k (a + 1) b)
      = if a = b then 1 else 0 := by
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases lt_trichotomy (a + 1) b with h | rfl | h
  · rw [ite_eq_right h.ne, green_of_le k h.le, green_of_le k (by omega : a ≤ b),
      green_of_le k (by omega : a + 1 + 1 ≤ b)]
    push_cast
    ring
  · rw [ite_eq_left rfl, green_of_le k le_rfl, green_of_le k (by omega : a ≤ a + 1),
      green_comm k (a + 1 + 1), green_of_le k (by omega : a + 1 ≤ a + 1 + 1)]
    push_cast
    field_simp
    ring
  · rw [ite_eq_right h.ne', green_comm k (a + 1), green_comm k a, green_comm k (a + 1 + 1),
      green_of_le k h.le, green_of_le k (by omega : b ≤ a),
      green_of_le k (by omega : b ≤ a + 1 + 1)]
    push_cast
    ring

/-- The matrix of `green` on the particles: the inverse of the matrix of the springs. -/
noncomputable def greenMatrix (N : ℕ) (k : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  of fun i j => green N k (i + 1) (j + 1)

theorem greenMatrix_transpose (N : ℕ) (k : ℝ) : (greenMatrix N k)ᵀ = greenMatrix N k := by
  ext i j
  exact green_comm k _ _

theorem wall_green (k : ℝ) (b : Fin N) {m : ℕ} (hm : m ≤ N + 1) :
    wall (fun i : Fin N => green N k (i + 1) (b + 1)) m = green N k m (b + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simp [green]
  rcases hm.eq_or_lt with rfl | h
  · rw [wall_of_lt _ (Nat.lt_succ_self N), green_comm, green_of_le k (by omega : b.val + 1 ≤ N + 1)]
    simp
  · obtain ⟨i, rfl⟩ : ∃ i : Fin N, m = i + 1 := ⟨⟨m - 1, by omega⟩, by simp; omega⟩
    rw [wall_apply]

theorem springMatrix_mul_greenMatrix {k : ℝ} (hk : k ≠ 0) :
    springMatrix N k * greenMatrix N k = 1 := by
  ext i j
  have h1 : (springMatrix N k * greenMatrix N k) i j
      = (springMatrix N k *ᵥ fun l : Fin N => green N k (l + 1) (j + 1)) i := rfl
  rw [h1, springMatrix_mulVec, wall_green k j (by omega), wall_green k j (by omega),
    wall_green k j (by omega), Matrix.one_apply]
  have := green_laplacian (N := N) (b := j + 1) hk (Nat.le_add_left 1 i.val)
  rw [Nat.add_sub_cancel] at this
  rw [this]
  exact if_congr (by simp [Fin.val_inj]) rfl rfl

/-- The second moments `C_eq` at temperature `1`: `⟨qq⟩ = K⁻¹`, `⟨qp⟩ = 0`, `⟨pp⟩ = 1`. -/
noncomputable def equilibriumMoments (N : ℕ) (k : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  fromBlocks (greenMatrix N k) 0 0 1

theorem equilibriumMoments_isSymm (N : ℕ) (k : ℝ) : (equilibriumMoments N k).IsSymm := by
  rw [IsSymm, equilibriumMoments, fromBlocks_transpose, greenMatrix_transpose]
  simp

theorem posPos_equilibriumMoments (k : ℝ) {a b : ℕ} (ha : a ≤ N + 1) (hb : b ≤ N + 1) :
    posPos (equilibriumMoments N k) a b = green N k a b := by
  have h : ∀ a b : ℕ, posPos (equilibriumMoments N k) a b
      = siteVec N a ⬝ᵥ (greenMatrix N k *ᵥ siteVec N b) := by
    intro a b
    simp [posPos, corr, posObs, equilibriumMoments, fromBlocks_mulVec, dotProduct,
      Fintype.sum_sum_type]
  have hwall : ∀ a : ℕ, 1 ≤ a → a ≤ N → ∃ i : Fin N, a = i + 1 := fun a h1 h2 =>
    ⟨⟨a - 1, by omega⟩, by simp; omega⟩
  have hg : ∀ a b : ℕ, ¬(1 ≤ a ∧ a ≤ N) → a ≤ N + 1 → b ≤ N + 1 → green N k a b = 0 := by
    intro a b ha ha' hb
    rcases (show a = 0 ∨ a = N + 1 by omega) with rfl | rfl
    · simp [green]
    · rw [green_comm, green_of_le k hb]
      simp
  rw [h]
  by_cases ha1 : 1 ≤ a ∧ a ≤ N
  swap
  · rw [siteVec_eq_zero ha1, zero_dotProduct, hg a b ha1 ha hb]
  by_cases hb1 : 1 ≤ b ∧ b ≤ N
  swap
  · rw [siteVec_eq_zero hb1, mulVec_zero, dotProduct_zero, green_comm, hg b a hb1 hb ha]
  obtain ⟨i, rfl⟩ := hwall a ha1.1 ha1.2
  obtain ⟨j, rfl⟩ := hwall b hb1.1 hb1.2
  rw [siteVec_val, siteVec_val, mulVec_single_one, single_one_dotProduct]
  rfl

/-- In equilibrium at temperature `1`: `k ⟨rₓr_y⟩ = δₓᵧ - 1/(N+1)`. -/
theorem stiffness_mul_bondBond_equilibriumMoments {k : ℝ} (hk : k ≠ 0) {x y : ℕ} (hx : x ≤ N)
    (hy : y ≤ N) :
    k * bondBond (equilibriumMoments N k) x y
      = (if x = y then 1 else 0) - 1 / ((N : ℝ) + 1) := by
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [bondBond_eq, posPos_equilibriumMoments k (by omega) (by omega),
    posPos_equilibriumMoments k (by omega) (by omega),
    posPos_equilibriumMoments k (by omega) (by omega),
    posPos_equilibriumMoments k (by omega) (by omega)]
  have key : ∀ {x y : ℕ}, x < y → k * (green N k (x + 1) (y + 1) - green N k (x + 1) y
      - (green N k x (y + 1) - green N k x y)) = 0 - 1 / ((N : ℝ) + 1) := by
    intro x y h
    rw [green_of_le k (by omega : x + 1 ≤ y + 1), green_of_le k (by omega : x + 1 ≤ y),
      green_of_le k (by omega : x ≤ y + 1), green_of_le k h.le]
    push_cast
    field_simp
    ring
  rcases lt_trichotomy x y with h | rfl | h
  · rw [ite_eq_right h.ne, key h]
  · rw [ite_eq_left rfl, green_of_le k le_rfl, green_of_le k le_rfl,
      green_comm k (x + 1) x, green_of_le k (by omega : x ≤ x + 1)]
    push_cast
    field_simp
    ring
  · rw [ite_eq_right h.ne', ← key h]
    rw [green_comm k (x + 1) (y + 1), green_comm k (x + 1) y, green_comm k x (y + 1),
      green_comm k x y]
    ring

/-- The equilibrium moments are positive definite. -/
theorem posDef_equilibriumMoments {k : ℝ} (hk : 0 < k) : (equilibriumMoments N k).PosDef := by
  have hform : ∀ a b : Fin N → ℝ, Sum.elim a b ⬝ᵥ (equilibriumMoments N k *ᵥ Sum.elim a b)
      = a ⬝ᵥ (greenMatrix N k *ᵥ a) + b ⬝ᵥ b := by
    intro a b
    simp [equilibriumMoments, fromBlocks_mulVec]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun z hz => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact equilibriumMoments_isSymm N k
  rw [star_trivial, ← Sum.elim_comp_inl_inr z, hform]
  set a := z ∘ Sum.inl with ha
  set b := z ∘ Sum.inr with hb
  set c := greenMatrix N k *ᵥ a with hc
  have hKc : springMatrix N k *ᵥ c = a := by
    rw [hc, mulVec_mulVec, springMatrix_mul_greenMatrix hk.ne', one_mulVec]
  have h1 : a ⬝ᵥ c = c ⬝ᵥ (springMatrix N k *ᵥ c) := by rw [hKc, dotProduct_comm]
  have h2 : 0 ≤ a ⬝ᵥ c := h1 ▸ dotProduct_springMatrix_mulVec_nonneg hk.le c
  have h3 : 0 ≤ b ⬝ᵥ b := sum_nonneg fun i _ => mul_self_nonneg _
  refine lt_of_le_of_ne (add_nonneg h2 h3) fun h0 => hz ?_
  obtain ⟨h4, h5⟩ := (add_eq_zero_iff_of_nonneg h2 h3).1 h0.symm
  have hc0 : c = 0 := eq_zero_of_dotProduct_springMatrix_mulVec hk (h1 ▸ h4)
  have ha0 : a = 0 := by rw [← hKc, hc0, mulVec_zero]
  have hb0 : b = 0 := dotProduct_self_eq_zero.1 h5
  rw [← Sum.elim_comp_inl_inr z, ← ha, ← hb, ha0, hb0, Sum.elim_zero_zero]

end PhysicsMath.StatisticalMechanics.HeatConduction
