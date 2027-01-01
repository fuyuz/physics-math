module

public import PhysicsMath.Mathematics.LyapunovMatrixEquation
public import PhysicsMath.StatisticalMechanics.HeatConduction.Correlations

/-!
# The maximum principle for the second moments of the chain

Let the first particle be in contact with a bath. Then the second moments of a stationary state
exist, are unique, and lie between those of the equilibria at the lowest and at the highest
temperature of the baths, as quadratic forms: `m C_eq ≤ C ≤ M C_eq`. Here `C_eq` are the second
moments at temperature `1`: `⟨pᵢpⱼ⟩ = δᵢⱼ`, `⟨qᵢpⱼ⟩ = 0` and `k ⟨rₓr_y⟩ = δₓᵧ - 1/(N+1)`.

The proof: all eigenvalues of the matrix `A` of the moment equations have negative real part, so
`A N + N Aᵀ + D = 0` with `D ≥ 0` implies `N ≥ 0`. Apply this to `N = M C_eq - C`, where `M` is the
largest of the temperatures and of the `⟨pᵢ²⟩`. If some `⟨pᵢ²⟩` is above all temperatures, `N`
has a kernel that is invariant under `Aᵀ` and vanishes at the first velocity, and the chain of
springs then forces it to be zero.

## Physical assumptions
As in `Basic.lean`.

## Main definitions
- `greenMatrix`, `equilibriumMoments`

## Main results
- `Chain.eigenvalue_re_neg`: the stability of the moment equations
- `Chain.IsStationaryMoments.posSemidef_sub_of_le`, `.posSemidef_sub_of_ge`: the maximum principle
- `Chain.IsStationaryMoments.eq`, `Chain.exists_isStationaryMoments`: uniqueness and existence
- `Chain.isStationaryMoments_equilibrium`: equal temperatures give equilibrium
- `Chain.IsStationaryMoments.velVel_self_mem_Icc`, `.stiffness_mul_bondBond_le`,
  `.stiffness_mul_sq_dist_le`, `.posDef`

## References
- Z. Rieder, J. L. Lebowitz, E. Lieb, *Properties of a harmonic crystal in a stationary
  nonequilibrium state*, J. Math. Phys. **8**, 1073 (1967)
- F. Bonetto, J. L. Lebowitz, J. Lukkarinen, *Fourier's law for a harmonic crystal with
  self-consistent stochastic reservoirs*, J. Stat. Phys. **116**, 783 (2004)
-/

@[expose] public section

open Matrix Finset PhysicsMath.Mathematics
open scoped ComplexOrder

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

namespace Chain

variable (S : Chain N)

/-- The matrix `Aᵀ` applied to a state: `(u, w) ↦ (-K w, u - (γ + 2λ) w)`. -/
theorem momentMatrix_transpose_mulVec (u w : Fin N → ℝ) :
    S.momentMatrixᵀ *ᵥ Sum.elim u w = Sum.elim (-(springMatrix N S.stiffness *ᵥ w))
      (u - (fun i => S.friction i + 2 * S.rate) * w) := by
  rw [momentMatrix, fromBlocks_transpose, fromBlocks_mulVec]
  congr 1
  · simp [transpose_neg, springMatrix_transpose, neg_mulVec]
  · funext i
    simp [diagonal_transpose, mulVec_diagonal]
    ring

/-- **Stability**: if the first particle is in contact with a bath, every eigenvalue of `Aᵀ` has
negative real part. -/
theorem eigenvalue_re_neg (h1 : S.HasFirstBath) (μ : ℂ) (v : Fin N ⊕ Fin N → ℂ) (hv : v ≠ 0)
    (he : S.momentMatrixᵀ.map Complex.ofRealHom *ᵥ v = μ • v) : μ.re < 0 := by
  set k : ℂ := (S.stiffness : ℂ) with hk
  set c : Fin N → ℂ := fun i => ((S.friction i + 2 * S.rate : ℝ) : ℂ) with hc
  set u := v ∘ Sum.inl with hu
  set w := v ∘ Sum.inr with hw
  have hK : (springMatrix N S.stiffness).map Complex.ofRealHom = springMatrix N k := by
    ext i j
    simp only [springMatrix, map_apply, of_apply, hk, map_sub, apply_ite Complex.ofRealHom,
      map_mul, map_ofNat, map_zero, Complex.ofRealHom_eq_coe]
  have hM : S.momentMatrixᵀ.map Complex.ofRealHom
      = fromBlocks 0 (-springMatrix N k) 1 (-diagonal c) := by
    rw [momentMatrix, fromBlocks_transpose, fromBlocks_map]
    congr 1
    · rw [transpose_neg, springMatrix_transpose, ← hK]
      ext i j
      simp
    · ext i j
      rcases eq_or_ne i j with rfl | h <;> simp [*]
    · ext i j
      rcases eq_or_ne i j with rfl | h
      · simp [hc]
      · simp [h]
  rw [hM, fromBlocks_mulVec, ← hu, ← hw] at he
  have e1 : -(springMatrix N k *ᵥ w) = μ • u := by
    funext i
    simpa [neg_mulVec, hu] using congrFun he (.inl i)
  have e2 : u - c * w = μ • w := by
    funext i
    simpa [neg_mulVec, mulVec_diagonal, sub_eq_add_neg, hw] using congrFun he (.inr i)
  have eu : ∀ i, u i = (μ + c i) * w i := by
    intro i
    have := congrFun e2 i
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination this
  have hw0 : w ≠ 0 := by
    intro h0
    refine hv ?_
    have hu0 : u = 0 := funext fun i => by simp [eu, h0]
    rw [← Sum.elim_comp_inl_inr v, ← hu, ← hw, h0, hu0, Sum.elim_zero_zero]
  -- the energy identity `μ² a + μ g + κ = 0`
  set x : Fin N → ℝ := fun i => (w i).re with hx
  set y : Fin N → ℝ := fun i => (w i).im with hy
  set a : ℝ := x ⬝ᵥ x + y ⬝ᵥ y with ha
  set g : ℝ := ∑ i, (S.friction i + 2 * S.rate) * (x i ^ 2 + y i ^ 2) with hg
  set κ : ℝ := x ⬝ᵥ (springMatrix N S.stiffness *ᵥ x)
    + y ⬝ᵥ (springMatrix N S.stiffness *ᵥ y) with hκ
  have hwxy : ∀ i, w i = (x i : ℂ) + (y i : ℂ) * Complex.I := fun i => (Complex.re_add_im _).symm
  have hκc : star w ⬝ᵥ (springMatrix N k *ᵥ w) = (κ : ℂ) := by
    have hw' : w = (fun i => (x i : ℂ)) + Complex.I • fun i => (y i : ℂ) :=
      funext fun i => by simp [hwxy i, mul_comm]
    have hw'' : star w = (fun i => (x i : ℂ)) - Complex.I • fun i => (y i : ℂ) := by
      funext i
      simp [hwxy i, sub_eq_add_neg, mul_comm]
    have hr : ∀ p q : Fin N → ℝ, (fun i => (p i : ℂ)) ⬝ᵥ
        (springMatrix N k *ᵥ fun i => (q i : ℂ))
          = ((p ⬝ᵥ (springMatrix N S.stiffness *ᵥ q) : ℝ) : ℂ) := by
      intro p q
      rw [← hK]
      simp only [dotProduct, mulVec, map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum,
        Complex.ofReal_mul]
    have hsym : x ⬝ᵥ (springMatrix N S.stiffness *ᵥ y)
        = y ⬝ᵥ (springMatrix N S.stiffness *ᵥ x) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, springMatrix_transpose, dotProduct_comm]
    rw [hw'', hw', mulVec_add, mulVec_smul]
    simp only [sub_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hr, smul_eq_mul,
      hsym, hκ, Complex.ofReal_add]
    linear_combination (-((y ⬝ᵥ (springMatrix N S.stiffness *ᵥ y) : ℝ) : ℂ)) * Complex.I_sq
  have hwc : ∀ i, star (w i) * w i = ((x i ^ 2 + y i ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_apply, sq, sq]
  have hquad : μ ^ 2 * (a : ℂ) + μ * (g : ℂ) + (κ : ℂ) = 0 := by
    have h2 : springMatrix N k *ᵥ w = fun i => -(μ * ((μ + c i) * w i)) := by
      funext i
      have := congrFun e1 i
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, eu] at this
      linear_combination -this
    have h3 : star w ⬝ᵥ (springMatrix N k *ᵥ w)
        = -(μ ^ 2 * (a : ℂ) + μ * (g : ℂ)) := by
      have ha' : a = ∑ i, (x i ^ 2 + y i ^ 2) := by
        simp only [ha, dotProduct, ← sum_add_distrib, sq]
      rw [h2, ha', hg]
      simp only [Complex.ofReal_sum, mul_sum, ← sum_add_distrib, ← sum_neg_distrib, dotProduct]
      refine sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_mul, ← hwc, hc, Pi.star_apply]
      ring
    rw [← hκc, h3]
    ring
  have hxy : 0 < a := by
    refine lt_of_le_of_ne (add_nonneg (sum_nonneg fun i _ => mul_self_nonneg _)
      (sum_nonneg fun i _ => mul_self_nonneg _)) fun h0 => hw0 ?_
    obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg (sum_nonneg fun i _ => mul_self_nonneg (x i))
      (sum_nonneg fun i _ => mul_self_nonneg (y i))).1 h0.symm
    funext i
    rw [hwxy, dotProduct_self_eq_zero.1 hx0, dotProduct_self_eq_zero.1 hy0]
    simp
  have hκpos : 0 < κ := by
    have hnx := dotProduct_springMatrix_mulVec_nonneg S.stiffness_pos.le x
    have hny := dotProduct_springMatrix_mulVec_nonneg S.stiffness_pos.le y
    refine lt_of_le_of_ne (add_nonneg hnx hny) fun h0 => hxy.ne' ?_
    obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg hnx hny).1 h0.symm
    rw [ha, eq_zero_of_dotProduct_springMatrix_mulVec S.stiffness_pos hx0,
      eq_zero_of_dotProduct_springMatrix_mulVec S.stiffness_pos hy0]
    simp
  have hci : ∀ i, 0 ≤ S.friction i + 2 * S.rate := fun i =>
    add_nonneg (S.friction_nonneg i) (mul_nonneg zero_le_two S.rate_nonneg)
  have hg0 : 0 ≤ g := sum_nonneg fun i _ =>
    mul_nonneg (hci i) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hre := congrArg Complex.re hquad
  have him := congrArg Complex.im hquad
  simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add, add_zero, Complex.zero_re,
    Complex.zero_im] at hre him
  by_contra hμ
  rw [not_lt] at hμ
  have him' : μ.im * (2 * μ.re * a + g) = 0 := by linear_combination him
  have hμim : μ.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    have h4 : 0 ≤ μ.re * μ.re * a := mul_nonneg (mul_self_nonneg _) hxy.le
    have h5 : 0 ≤ μ.re * g := mul_nonneg hμ hg0
    nlinarith
  have h6 := (mul_eq_zero.1 him').resolve_left hμim
  have h7 : g = 0 := by
    have : 0 ≤ μ.re * a := mul_nonneg hμ hxy.le
    linarith
  -- without damping the eigenvector vanishes at the first particle, hence everywhere
  have hfirst : wall w 1 = 0 := by
    rw [wall]
    split_ifs with hN
    swap
    · rfl
    have h8 := (sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hci i) (add_nonneg (sq_nonneg (x i)) (sq_nonneg (y i)))).1 h7
    have h9 := h8 ⟨1 - 1, by omega⟩ (mem_univ _)
    have h10 : 0 < S.friction ⟨1 - 1, by omega⟩ + 2 * S.rate :=
      add_pos_of_pos_of_nonneg (h1 _ rfl) (mul_nonneg zero_le_two S.rate_nonneg)
    obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
      ((mul_eq_zero.1 h9).resolve_left h10.ne')
    rw [hwxy, sq_eq_zero_iff.1 hx0, sq_eq_zero_iff.1 hy0]
    simp
  have hk0 : k ≠ 0 := by
    rw [hk]
    exact_mod_cast S.stiffness_pos.ne'
  have := eq_zero_of_forall_wall_one_eq_zero hk0 c
    (Set.range fun t : ℂ => (t • u, t • w)) (by
      rintro _ ⟨t, rfl⟩
      refine ⟨t * μ, Prod.ext ?_ ?_⟩
      · change (t * μ) • u = -(springMatrix N k *ᵥ (t • w))
        rw [mulVec_smul, ← smul_neg, e1, mul_smul]
      · change (t * μ) • w = t • u - c * (t • w)
        rw [mul_smul_comm, ← smul_sub, e2, mul_smul])
    (by
      rintro _ ⟨t, rfl⟩
      have h2 : wall (t • w) 1 = t * wall w 1 := by
        unfold wall
        split_ifs <;> simp
      rw [h2, hfirst, mul_zero]) (u, w) ⟨1, by simp⟩
  exact hw0 (Prod.ext_iff.1 this).2

variable {S}

/-- A symmetric solution of `A N + N Aᵀ + D = 0` with `D ≥ 0` is positive semidefinite. -/
theorem posSemidef_of_momentMatrix (h1 : S.HasFirstBath)
    {C D : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hC : C.IsSymm) (hD : D.PosSemidef)
    (h : S.momentMatrix * C + C * S.momentMatrixᵀ + D = 0) : C.PosSemidef :=
  posSemidef_of_lyapunov (S.eigenvalue_re_neg h1) hC hD h

/-- Equal temperatures `T` of all baths: the equilibrium moments `T C_eq` are stationary, with or
without reversals. -/
theorem isStationaryMoments_equilibrium {T : ℝ} (hT : ∀ i, 0 < S.friction i → S.temperature i = T) :
    S.IsStationaryMoments (T • equilibriumMoments N S.stiffness) := by
  refine ⟨(equilibriumMoments_isSymm N _).smul T, ?_⟩
  have hK := springMatrix_mul_greenMatrix (N := N) S.stiffness_pos.ne'
  have hA : S.momentMatrix * equilibriumMoments N S.stiffness
      = fromBlocks 0 1 (-1) (-diagonal fun i => S.friction i + 2 * S.rate) := by
    rw [momentMatrix, equilibriumMoments, fromBlocks_multiply]
    simp [hK]
  have hB : equilibriumMoments N S.stiffness * S.momentMatrixᵀ
      = fromBlocks 0 (-1) 1 (-diagonal fun i => S.friction i + 2 * S.rate) := by
    have := congrArg transpose hA
    rw [transpose_mul, (equilibriumMoments_isSymm N _).eq, fromBlocks_transpose] at this
    simpa [diagonal_transpose] using this
  have hD : S.momentSource (T • equilibriumMoments N S.stiffness)
      = fromBlocks (diagonal 0) 0 0
        (diagonal fun i => 2 * T * (S.friction i + 2 * S.rate)) := by
    rw [momentSource, fromBlocks_diagonal]
    refine congrArg diagonal (funext fun a => ?_)
    rcases a with i | i
    · rfl
    have hθ : S.friction i * S.temperature i = S.friction i * T := by
      rcases (S.friction_nonneg i).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · rw [hT i h]
    have hE : (T • equilibriumMoments N S.stiffness) (.inr i) (.inr i) = T := by
      simp [equilibriumMoments]
    simp only [Sum.elim_inr, hE]
    linear_combination 2 * hθ
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hA, hB, hD, fromBlocks_add, fromBlocks_smul,
    fromBlocks_add, ← fromBlocks_zero]
  congr 1
  · simp
  · simp
  · simp
  · ext i j
    rcases eq_or_ne i j with rfl | h
    · simp
      ring
    · simp [h]

namespace IsStationaryMoments

variable {C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}

/-- `N = M C_eq - C` solves `A N + N Aᵀ + D = 0` with the source
`2γᵢ (M - θᵢ) + 4λ (M - ⟨pᵢ²⟩)`. -/
theorem balance_sub_equilibrium (h : S.IsStationaryMoments C) (M : ℝ) :
    S.momentMatrix * (M • equilibriumMoments N S.stiffness - C)
      + (M • equilibriumMoments N S.stiffness - C) * S.momentMatrixᵀ
      + diagonal (Sum.elim 0 fun i => 2 * S.friction i * (M - S.temperature i)
        + 4 * S.rate * (M - C (.inr i) (.inr i))) = 0 := by
  set S' : Chain N := { S with temperature := fun _ => M } with hS'
  have hq := (isStationaryMoments_equilibrium (S := S') (T := M) fun _ _ => rfl).balance
  have hA : S'.momentMatrix = S.momentMatrix := rfl
  have hk : S'.stiffness = S.stiffness := rfl
  rw [hA, hk] at hq
  have hsrc : diagonal (Sum.elim 0 fun i => 2 * S.friction i * (M - S.temperature i)
        + 4 * S.rate * (M - C (.inr i) (.inr i)))
      = S'.momentSource (M • equilibriumMoments N S.stiffness) - S.momentSource C := by
    rw [momentSource, momentSource, diagonal_sub]
    refine congrArg diagonal (funext fun a => ?_)
    rcases a with i | i
    · simp
    have hE : equilibriumMoments N S.stiffness (.inr i) (.inr i) = 1 := by
      simp [equilibriumMoments]
    simp only [hS', Sum.elim_inr, Matrix.smul_apply, hE, smul_eq_mul, mul_one]
    ring
  have e : S.momentMatrix * (M • equilibriumMoments N S.stiffness - C)
        + (M • equilibriumMoments N S.stiffness - C) * S.momentMatrixᵀ
        + (S'.momentSource (M • equilibriumMoments N S.stiffness) - S.momentSource C)
      = (S.momentMatrix * (M • equilibriumMoments N S.stiffness)
          + M • equilibriumMoments N S.stiffness * S.momentMatrixᵀ
          + S'.momentSource (M • equilibriumMoments N S.stiffness))
        - (S.momentMatrix * C + C * S.momentMatrixᵀ + S.momentSource C) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hsrc, e, hq, h.balance, sub_zero]

/-- The maximum principle with a sign: `s (M C_eq - C) ≥ 0` if `s (M - θᵢ) ≥ 0` at all baths. -/
private theorem posSemidef_smul_sub (h : S.IsStationaryMoments C) (h1 : S.HasFirstBath) {s M : ℝ}
    (hs : s * s = 1) (hM : ∀ i, 0 < S.friction i → 0 ≤ s * (M - S.temperature i)) :
    (s • (M • equilibriumMoments N S.stiffness - C)).PosSemidef := by
  have hE : ∀ i, equilibriumMoments N S.stiffness (.inr i) (.inr i) = 1 := fun i => by
    simp [equilibriumMoments]
  -- `M'` is the extremal value among `M` and the `⟨pᵢ²⟩`
  set f : Option (Fin N) → ℝ := fun o => o.elim (s * M) (fun i => s * C (.inr i) (.inr i)) with hf
  obtain ⟨o, -, ho⟩ := exists_max_image univ f univ_nonempty
  set M' := s * f o with hM'
  have hsM' : s * M' = f o := by rw [hM', ← mul_assoc, hs, one_mul]
  have hMM : s * M ≤ s * M' := hsM' ▸ ho none (mem_univ _)
  have hY : ∀ i, s * C (.inr i) (.inr i) ≤ s * M' := fun i => hsM' ▸ ho (some i) (mem_univ _)
  set n := s • (M' • equilibriumMoments N S.stiffness - C) with hn
  set d : Fin N → ℝ := fun i => s * (2 * S.friction i * (M' - S.temperature i)
    + 4 * S.rate * (M' - C (.inr i) (.inr i))) with hd
  have hd1 : ∀ i, d i = 2 * (S.friction i * (s * (M' - S.temperature i)))
      + 4 * S.rate * (s * M' - s * C (.inr i) (.inr i)) := fun i => by
    rw [hd]
    ring
  have hbath : ∀ i, s * M' - s * M ≤ s * (M' - S.temperature i) ↔ 0 ≤ s * (M - S.temperature i) :=
    fun i => by
      rw [mul_sub, mul_sub]
      constructor <;> intro <;> linarith
  have hd0 : ∀ i, 0 ≤ d i := by
    intro i
    rw [hd1]
    refine add_nonneg (mul_nonneg zero_le_two ?_)
      (mul_nonneg (mul_nonneg (by norm_num) S.rate_nonneg) (sub_nonneg.2 (hY i)))
    rcases (S.friction_nonneg i).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · exact mul_nonneg h0.le ((sub_nonneg.2 hMM).trans ((hbath i).2 (hM i h0)))
  have hD : (diagonal (Sum.elim (0 : Fin N → ℝ) d)).PosSemidef :=
    posSemidef_diagonal_iff.2 fun a => by
      rcases a with i | i
      · exact le_rfl
      · exact hd0 i
  have hnsymm : n.IsSymm := (((equilibriumMoments_isSymm N _).smul M').sub h.isSymm).smul s
  have heq : S.momentMatrix * n + n * S.momentMatrixᵀ + diagonal (Sum.elim 0 d) = 0 := by
    have hsrc : diagonal (Sum.elim 0 d)
        = s • diagonal (Sum.elim (0 : Fin N → ℝ) fun i => 2 * S.friction i * (M' - S.temperature i)
          + 4 * S.rate * (M' - C (.inr i) (.inr i))) := by
      rw [← diagonal_smul]
      refine congrArg diagonal (funext fun a => ?_)
      rcases a with i | i
      · simp
      simp [hd]
    rw [hsrc, hn, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_add,
      h.balance_sub_equilibrium, smul_zero]
  have hpsd : n.PosSemidef := posSemidef_of_momentMatrix h1 hnsymm hD heq
  suffices s * M' = s * M by
    have hMeq : M' = M := by
      have := congrArg (s * ·) this
      simpa only [← mul_assoc, hs, one_mul] using this
    rwa [hn, hMeq] at hpsd
  refine le_antisymm (le_of_not_gt fun hlt => ?_) hMM
  -- some `⟨pᵢ²⟩` reaches `M'`, so that `n` has a kernel
  obtain ⟨i, hi⟩ : ∃ i, s * C (.inr i) (.inr i) = s * M' := by
    rcases o with _ | i
    · exact absurd (hsM'.trans rfl) hlt.ne'
    · exact ⟨i, (hsM'.trans rfl).symm⟩
  set V : Set ((Fin N → ℝ) × (Fin N → ℝ)) := {v | n *ᵥ Sum.elim v.1 v.2 = 0} with hV
  have hkerV : ∀ v ∈ V, wall v.2 1 = 0 := by
    intro v hv
    have h2 := (mulVec_eq_zero_of_lyapunov hpsd hD heq hv).1
    rw [wall]
    split_ifs with hN
    swap
    · rfl
    set j : Fin N := ⟨1 - 1, by omega⟩ with hj
    have h3 := congrFun h2 (.inr j)
    rw [mulVec_diagonal, Sum.elim_inr, Sum.elim_inr, Pi.zero_apply] at h3
    refine (mul_eq_zero.1 h3).resolve_left (ne_of_gt ?_)
    have h4 : 0 < S.friction j := h1 j rfl
    have h5 : 0 < s * (M' - S.temperature j) :=
      (sub_pos.2 hlt).trans_le ((hbath j).2 (hM j h4))
    rw [hd1]
    exact add_pos_of_pos_of_nonneg (mul_pos zero_lt_two (mul_pos h4 h5))
      (mul_nonneg (mul_nonneg (by norm_num) S.rate_nonneg) (sub_nonneg.2 (hY j)))
  have hinv : ∀ v ∈ V, (-(springMatrix N S.stiffness *ᵥ v.2),
      v.1 - (fun i => S.friction i + 2 * S.rate) * v.2) ∈ V := by
    intro v hv
    have h2 := (mulVec_eq_zero_of_lyapunov hpsd hD heq hv).2
    rwa [momentMatrix_transpose_mulVec] at h2
  have hei : (0, Pi.single i 1) ∈ V := by
    have hq : Pi.single (.inr i) 1 ⬝ᵥ (n *ᵥ Pi.single (.inr i) 1) = 0 := by
      rw [mulVec_single_one, single_one_dotProduct, col_apply, hn, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.smul_apply, hE, smul_eq_mul, smul_eq_mul, mul_one, mul_sub, hi,
        sub_self]
    have h2 : n *ᵥ (Pi.single (.inr i) 1 : PhaseSpace N) = 0 :=
      hpsd.dotProduct_mulVec_zero_iff.1 (by rwa [star_trivial])
    have e : Sum.elim (0 : Fin N → ℝ) (Pi.single i 1) = Pi.single (.inr i) 1 := by
      ext (l | l) <;> simp [Pi.single_apply]
    rw [hV, Set.mem_ofPred_eq, e]
    exact h2
  have := eq_zero_of_forall_wall_one_eq_zero S.stiffness_pos.ne' _ V hinv hkerV _ hei
  have h6 := congrFun (Prod.ext_iff.1 this).2 i
  simp at h6

/-- **Maximum principle, upper bound**: `C ≤ M C_eq` if no bath is hotter than `M`. -/
theorem posSemidef_sub_of_le (h : S.IsStationaryMoments C) (h1 : S.HasFirstBath) {M : ℝ}
    (hM : ∀ i, 0 < S.friction i → S.temperature i ≤ M) :
    (M • equilibriumMoments N S.stiffness - C).PosSemidef := by
  have := h.posSemidef_smul_sub h1 (s := 1) (M := M) (one_mul 1)
    fun i hi => by rw [one_mul]; exact sub_nonneg.2 (hM i hi)
  rwa [one_smul] at this

/-- **Maximum principle, lower bound**: `m C_eq ≤ C` if no bath is colder than `m`. -/
theorem posSemidef_sub_of_ge (h : S.IsStationaryMoments C) (h1 : S.HasFirstBath) {m : ℝ}
    (hm : ∀ i, 0 < S.friction i → m ≤ S.temperature i) :
    (C - m • equilibriumMoments N S.stiffness).PosSemidef := by
  have := h.posSemidef_smul_sub h1 (s := -1) (M := m) (by norm_num)
    fun i hi => by rw [neg_one_mul, neg_sub]; exact sub_nonneg.2 (hm i hi)
  rwa [neg_one_smul, neg_sub] at this

/-- The second moments are positive semidefinite if no temperature is negative. -/
theorem posSemidef (h : S.IsStationaryMoments C) (h1 : S.HasFirstBath)
    (hθ : ∀ i, 0 < S.friction i → 0 ≤ S.temperature i) : C.PosSemidef := by
  have := h.posSemidef_sub_of_ge h1 (m := 0) hθ
  rwa [zero_smul, sub_zero] at this

/-- The second moments are positive definite if all temperatures are positive. -/
theorem posDef (h : S.IsStationaryMoments C) (h1 : S.HasFirstBath) {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ i, 0 < S.friction i → m ≤ S.temperature i) : C.PosDef := by
  have := Matrix.PosDef.add_posSemidef
    (Matrix.PosDef.smul (posDef_equilibriumMoments (N := N) S.stiffness_pos) hm0)
    (h.posSemidef_sub_of_ge h1 hm)
  rwa [add_sub_cancel] at this

/-- `⟨(u·z)²⟩ ≤ M ⟨(u·z)²⟩_eq`. -/
theorem corr_self_le (h : S.IsStationaryMoments C) (h1 : S.HasFirstBath) {M : ℝ}
    (hM : ∀ i, 0 < S.friction i → S.temperature i ≤ M) (u : PhaseSpace N) :
    corr C u u ≤ M * corr (equilibriumMoments N S.stiffness) u u := by
  have := (h.posSemidef_sub_of_le h1 hM).dotProduct_mulVec_nonneg u
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at this
  exact sub_nonneg.1 this

theorem le_corr_self (h : S.IsStationaryMoments C) (h1 : S.HasFirstBath) {m : ℝ}
    (hm : ∀ i, 0 < S.friction i → m ≤ S.temperature i) (u : PhaseSpace N) :
    m * corr (equilibriumMoments N S.stiffness) u u ≤ corr C u u := by
  have := (h.posSemidef_sub_of_ge h1 hm).dotProduct_mulVec_nonneg u
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at this
  exact sub_nonneg.1 this

/-- The temperature `⟨pᵢ²⟩` of each particle lies between the temperatures of the baths. -/
theorem velVel_self_mem_Icc (h : S.IsStationaryMoments C) (h1 : S.HasFirstBath) {m M : ℝ}
    (hm : ∀ i, 0 < S.friction i → m ≤ S.temperature i)
    (hM : ∀ i, 0 < S.friction i → S.temperature i ≤ M) {a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) :
    velVel C a a ∈ Set.Icc m M := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin N, a = i + 1 := ⟨⟨a - 1, by omega⟩, by simp; omega⟩
  have e : corr (equilibriumMoments N S.stiffness) (velObs N (i + 1)) (velObs N (i + 1)) = 1 := by
    change velVel (equilibriumMoments N S.stiffness) (i + 1) (i + 1) = 1
    rw [velVel_val]
    simp [equilibriumMoments]
  constructor
  · have := h.le_corr_self h1 hm (velObs N (i + 1))
    rwa [e, mul_one] at this
  · have := h.corr_self_le h1 hM (velObs N (i + 1))
    rwa [e, mul_one] at this

/-- `k ⟨rₓ²⟩ ≤ M (1 - 1/(N+1))`. -/
theorem stiffness_mul_bondBond_le (h : S.IsStationaryMoments C) (h1 : S.HasFirstBath) {M : ℝ}
    (hM : ∀ i, 0 < S.friction i → S.temperature i ≤ M) {x : ℕ} (hx : x ≤ N) :
    S.stiffness * bondBond C x x ≤ M * (1 - 1 / ((N : ℝ) + 1)) := by
  have h2 := mul_le_mul_of_nonneg_left (h.corr_self_le h1 hM (bondObs N x)) S.stiffness_pos.le
  rw [mul_left_comm] at h2
  have h3 := stiffness_mul_bondBond_equilibriumMoments (N := N) S.stiffness_pos.ne' hx hx
  rw [ite_eq_left rfl] at h3
  rw [← h3]
  exact h2

/-- `M (1 - 1/(N+1))` is also the lower bound at the lowest temperature. -/
theorem le_stiffness_mul_bondBond (h : S.IsStationaryMoments C) (h1 : S.HasFirstBath) {m : ℝ}
    (hm : ∀ i, 0 < S.friction i → m ≤ S.temperature i) {x : ℕ} (hx : x ≤ N) :
    m * (1 - 1 / ((N : ℝ) + 1)) ≤ S.stiffness * bondBond C x x := by
  have h2 := mul_le_mul_of_nonneg_left (h.le_corr_self h1 hm (bondObs N x)) S.stiffness_pos.le
  rw [mul_left_comm] at h2
  have h3 := stiffness_mul_bondBond_equilibriumMoments (N := N) S.stiffness_pos.ne' hx hx
  rw [ite_eq_left rfl] at h3
  rw [← h3]
  exact h2

/-- The mean square of the relative displacement of two particles grows at most linearly with
their distance: `k ⟨(q_{a+n} - qₐ)²⟩ ≤ M n`. -/
theorem stiffness_mul_sq_dist_le (h : S.IsStationaryMoments C) (h1 : S.HasFirstBath) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ i, 0 < S.friction i → S.temperature i ≤ M) {a n : ℕ}
    (han : a + n ≤ N + 1) :
    S.stiffness * corr C (posObs N (a + n) - posObs N a) (posObs N (a + n) - posObs N a)
      ≤ M * n := by
  have h2 := mul_le_mul_of_nonneg_left
    (h.corr_self_le h1 hM (posObs N (a + n) - posObs N a)) S.stiffness_pos.le
  refine h2.trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hM0
  have e : ∀ a b, corr (equilibriumMoments N S.stiffness) (posObs N a) (posObs N b)
      = posPos (equilibriumMoments N S.stiffness) a b := fun _ _ => rfl
  simp only [corr_sub_left, corr_sub_right, e]
  rw [posPos_equilibriumMoments _ han han, posPos_equilibriumMoments _ han (by omega),
    posPos_equilibriumMoments _ (by omega) han,
    posPos_equilibriumMoments _ (by omega) (by omega), green_comm S.stiffness (a + n) a,
    green_of_le _ (Nat.le_add_right a n), green_of_le _ le_rfl, green_of_le _ le_rfl]
  have hk := S.stiffness_pos.ne'
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hid : S.stiffness * (((a + n : ℕ) : ℝ) * ((N : ℝ) + 1 - ((a + n : ℕ) : ℝ))
        / (S.stiffness * ((N : ℝ) + 1))
      - (a : ℝ) * ((N : ℝ) + 1 - ((a + n : ℕ) : ℝ)) / (S.stiffness * ((N : ℝ) + 1))
      - ((a : ℝ) * ((N : ℝ) + 1 - ((a + n : ℕ) : ℝ)) / (S.stiffness * ((N : ℝ) + 1))
        - (a : ℝ) * ((N : ℝ) + 1 - (a : ℝ)) / (S.stiffness * ((N : ℝ) + 1))))
      = (n : ℝ) - (n : ℝ) ^ 2 / ((N : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  rw [hid]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) hN.le)

/-- **Uniqueness** of the second moments of a stationary state. -/
theorem eq (h : S.IsStationaryMoments C) (h1 : S.HasFirstBath)
    {C' : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (h' : S.IsStationaryMoments C') : C = C' := by
  set S₀ : Chain N := { S with temperature := 0 } with hS₀
  have h0 : S₀.IsStationaryMoments (C - C') := by
    refine ⟨h.isSymm.sub h'.isSymm, ?_⟩
    have hA : S₀.momentMatrix = S.momentMatrix := rfl
    have hD : S₀.momentSource (C - C') = S.momentSource C - S.momentSource C' := by
      rw [momentSource, momentSource, momentSource, diagonal_sub]
      congr 1
      funext a
      rcases a with i | i
      · simp
      simp only [hS₀, Sum.elim_inr, Pi.zero_apply, Matrix.sub_apply]
      ring
    have e : S.momentMatrix * (C - C') + (C - C') * S.momentMatrixᵀ
          + (S.momentSource C - S.momentSource C')
        = (S.momentMatrix * C + C * S.momentMatrixᵀ + S.momentSource C)
          - (S.momentMatrix * C' + C' * S.momentMatrixᵀ + S.momentSource C') := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hA, hD, e, h.balance, h'.balance, sub_zero]
  have h2 := h0.posSemidef_sub_of_le h1 (M := 0) fun _ _ => le_rfl
  have h3 := h0.posSemidef_sub_of_ge h1 (m := 0) fun _ _ => le_rfl
  rw [zero_smul, zero_sub] at h2
  rw [zero_smul, sub_zero] at h3
  have h4 : ∀ v, (C - C') *ᵥ v = 0 := by
    intro v
    refine h3.dotProduct_mulVec_zero_iff.1 (le_antisymm ?_ (h3.dotProduct_mulVec_nonneg v))
    have := h2.dotProduct_mulVec_nonneg v
    rw [neg_mulVec, dotProduct_neg] at this
    exact neg_nonneg.1 this
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  have := congrFun (h4 (Pi.single j 1)) i
  rwa [mulVec_single_one] at this

end IsStationaryMoments

/-- **Existence** of the second moments of a stationary state. -/
theorem exists_isStationaryMoments (S : Chain N) (h1 : S.HasFirstBath) :
    ∃ C, S.IsStationaryMoments C := by
  set S₀ : Chain N := { S with temperature := 0 } with hS₀
  -- the linear part of the equation, on symmetric matrices
  let V : Submodule ℝ (Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :=
    { carrier := {C | C.IsSymm}
      add_mem' := fun h h' => h.add h'
      zero_mem' := isSymm_zero
      smul_mem' := fun c _ h => h.smul c }
  have hsrc : ∀ C, S₀.momentSource C
      = diagonal (Sum.elim 0 fun i => 4 * S.rate * C (.inr i) (.inr i)) := by
    intro C
    rw [momentSource]
    congr 1
    funext a
    rcases a with i | i <;> simp [hS₀]
  have hmem : ∀ C : V, S.momentMatrix * C.1 + C.1 * S.momentMatrixᵀ + S₀.momentSource C.1 ∈ V := by
    intro C
    have hC : C.1ᵀ = C.1 := C.2
    change IsSymm _
    rw [IsSymm, transpose_add, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      hC, hsrc, diagonal_transpose, add_comm (C.1 * S.momentMatrixᵀ)]
  let L : V →ₗ[ℝ] V :=
    { toFun := fun C => ⟨_, hmem C⟩
      map_add' := fun C C' => by
        refine Subtype.ext ?_
        have e : S₀.momentSource (C.1 + C'.1)
            = S₀.momentSource C.1 + S₀.momentSource C'.1 := by
          rw [hsrc, hsrc, hsrc, diagonal_add]
          congr 1
          funext a
          rcases a with i | i <;> simp [mul_add]
        change S.momentMatrix * (C.1 + C'.1) + (C.1 + C'.1) * S.momentMatrixᵀ
            + S₀.momentSource (C.1 + C'.1)
          = (S.momentMatrix * C.1 + C.1 * S.momentMatrixᵀ + S₀.momentSource C.1)
            + (S.momentMatrix * C'.1 + C'.1 * S.momentMatrixᵀ + S₀.momentSource C'.1)
        rw [e, Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun c C => by
        refine Subtype.ext ?_
        have e : S₀.momentSource (c • C.1) = c • S₀.momentSource C.1 := by
          rw [hsrc, hsrc, ← diagonal_smul]
          congr 1
          funext a
          rcases a with i | i
          · simp
          simp only [Sum.elim_inr, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
          ring
        change S.momentMatrix * (c • C.1) + (c • C.1) * S.momentMatrixᵀ + S₀.momentSource (c • C.1)
          = c • (S.momentMatrix * C.1 + C.1 * S.momentMatrixᵀ + S₀.momentSource C.1)
        rw [e, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_add] }
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun C hC => Subtype.ext ?_
    have h0 : S₀.IsStationaryMoments C.1 := ⟨C.2, congrArg Subtype.val hC⟩
    have hz : S₀.IsStationaryMoments 0 := by
      refine ⟨V.zero_mem, ?_⟩
      rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hsrc]
      refine (congrArg diagonal (funext fun a => ?_)).trans diagonal_zero
      rcases a with i | i <;> simp
    exact h0.eq h1 hz
  set D : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    diagonal (Sum.elim 0 fun i => 2 * S.friction i * S.temperature i) with hD
  have hDmem : -D ∈ V := by
    change IsSymm _
    rw [IsSymm, transpose_neg, hD, diagonal_transpose]
  obtain ⟨C, hC⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨-D, hDmem⟩
  refine ⟨C.1, C.2, ?_⟩
  have h2 : S.momentMatrix * C.1 + C.1 * S.momentMatrixᵀ + S₀.momentSource C.1 = -D :=
    congrArg Subtype.val hC
  have h3 : S.momentSource C.1 = S₀.momentSource C.1 + D := by
    rw [hsrc, momentSource, hD, diagonal_add]
    congr 1
    funext a
    rcases a with i | i
    · simp
    simp only [Sum.elim_inr]
    ring
  rw [h3, ← add_assoc, h2, neg_add_cancel]

end Chain

end PhysicsMath.StatisticalMechanics.HeatConduction
