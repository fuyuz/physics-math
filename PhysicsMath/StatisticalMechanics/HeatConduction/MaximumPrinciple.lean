module

public import PhysicsMath.StatisticalMechanics.HeatConduction.Stability

/-!
# The maximum principle for the second moments of the chain

Let the first particle be in contact with a bath. Then the second moments of a stationary state
exist, are unique, and lie between those of the equilibria at the lowest and at the highest
temperature of the baths, as quadratic forms: `m C_eq ≤ C ≤ M C_eq`, where `C_eq` are the second
moments at temperature `1` (`Equilibrium.lean`).

The proof: by stability (`Stability.lean`), `A N + N Aᵀ + D = 0` with `D ≥ 0` implies `N ≥ 0`.
Apply this to `N = M C_eq - C`, where `M` is the largest of the temperatures and of the `⟨pᵢ²⟩`.
If some `⟨pᵢ²⟩` is above all temperatures, `N` has a kernel that is invariant under `Aᵀ` and
vanishes at the first velocity, and the chain of springs then forces it to be zero.

## Physical assumptions
As in `Basic.lean`.

## Main results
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

namespace Chain

variable {S : Chain N}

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
