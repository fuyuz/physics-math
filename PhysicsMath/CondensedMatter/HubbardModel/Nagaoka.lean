module

public import PhysicsMath.CondensedMatter.HubbardModel.OneHole
public import PhysicsMath.CondensedMatter.HubbardModel.Spin

/-!
# Nagaoka ferromagnetism: one hole makes all spins parallel

One hole in the half filled Hubbard model with `U = ∞` and `t_xy ≤ 0` (all matrix elements of the
Hamiltonian of the hole are then `-|t_xy|`). The lowest energy is the lowest eigenvalue `e` of the
one-particle matrix `t`, that of a single particle: the hole moves best if the spins are all
parallel and do not get in its way. Hence among the ground states there is one of maximal spin
`S = (N-1)/2` (Nagaoka, Tasaki).

## Physical assumptions
Those of `HubbardModel/Basic.lean`, at `U = ∞` (see `HubbardModel/OneHole.lean`).

## Main results
- `holeHopping_isLeastEnergy`: the lowest energy of the hole is the lowest eigenvalue of `t`
- `nagaoka_ground_state`: there is a ground state with `S² = S (S + 1)`, `S = (N-1)/2`

Uniqueness up to the spin multiplet is in `HubbardModel/NagaokaUnique.lean`. On an open chain the
spin of the ground state is the smallest one instead (`HubbardModel/OpenChain/LiebMattis.lean`).

## References
- Y. Nagaoka, *Ferromagnetism in a narrow, almost half-filled s band*, Phys. Rev. **147**, 392
  (1966)
- H. Tasaki, *Extension of Nagaoka's theorem on the large-U Hubbard model*, Phys. Rev. B **40**,
  9192 (1989)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

variable {N : ℕ}

/-- The sites with spin down. -/
def downSites (c : HoleConfig N) : Finset (Fin N) := univ.filter fun x => c.1.2 x = 1

theorem mem_downSites (c : HoleConfig N) (x : Fin N) : x ∈ downSites c ↔ c.1.2 x = 1 := by
  rw [downSites, mem_filter, and_iff_right (mem_univ x)]

/-- A move of the hole keeps the number of electrons with spin down. -/
theorem card_downSites_move (c : HoleConfig N) (v : Fin N) :
    (downSites (c.move v)).card = (downSites c).card := by
  refine card_equiv (Equiv.swap c.1.1 v) fun x => ?_
  rw [mem_downSites, mem_downSites]
  rfl

/-- The hole can be at any site with any number `k < N` of spins down. -/
theorem exists_holeConfig (x : Fin N) {k : ℕ} (hk : k < N) :
    ∃ c : HoleConfig N, c.1.1 = x ∧ (downSites c).card = k := by
  have h : k ≤ (univ.erase x).card := by
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, hs, hk⟩ := exists_subset_card_eq h
  refine ⟨⟨(x, fun u => if u ∈ s then 1 else 0), ite_eq_right fun h => ?_⟩, rfl, ?_⟩
  · exact (mem_erase.1 (hs h)).1 rfl
  refine (congrArg card ?_).trans hk
  ext u
  rw [mem_downSites]
  dsimp only
  split_ifs with hu
  · simp [hu]
  · simp [hu]

theorem holeHopping_mulVec (t : Matrix (Fin N) (Fin N) ℝ) (ψ : HoleConfig N → ℂ)
    (d : HoleConfig N) :
    ((holeHopping t).map Complex.ofReal *ᵥ ψ) d = ∑ v, (t d.1.1 v : ℂ) * ψ (d.move v) := by
  simp only [mulVec, dotProduct, map_apply, holeHopping, of_apply, Complex.ofReal_sum,
    apply_ite Complex.ofReal, Complex.ofReal_zero, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]

/-- The state with `k` spins down in which the hole has the wave function `φ`, with the same
amplitude for all positions of the spins. -/
def spreadState (φ : Fin N → ℂ) (k : ℕ) : HoleConfig N → ℂ :=
  fun c => if (downSites c).card = k then φ c.1.1 else 0

/-- **A wave function of the hole that is independent of the spins** has the energy of a single
particle. -/
theorem holeHopping_mulVec_spreadState {t : Matrix (Fin N) (Fin N) ℝ} {e : ℂ} {φ : Fin N → ℂ}
    (h : t.map Complex.ofReal *ᵥ φ = e • φ) (k : ℕ) :
    (holeHopping t).map Complex.ofReal *ᵥ spreadState φ k = e • spreadState φ k := by
  funext d
  rw [holeHopping_mulVec, Pi.smul_apply]
  simp only [spreadState, card_downSites_move, mul_ite, mul_zero, smul_eq_mul]
  split_ifs
  · exact congrFun h d.1.1
  · exact sum_const_zero

theorem spreadState_ne_zero {φ : Fin N → ℂ} (hφ : φ ≠ 0) {k : ℕ} (hk : k < N) :
    spreadState φ k ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hφ
  obtain ⟨c, rfl, hc⟩ := exists_holeConfig x hk
  exact Function.ne_iff.2 ⟨c, by rwa [spreadState, ite_eq_left hc]⟩

/-- The configurations with the hole at `x` and at `v` correspond to each other. -/
private theorem sum_fiber_move (f : HoleConfig N → ℝ) (x v : Fin N) :
    ∑ d : HoleConfig N with d.1.1 = x, f (d.move v)
      = ∑ d : HoleConfig N with d.1.1 = v, f d := by
  have h : ∀ (x v : Fin N) (d : HoleConfig N), d.1.1 = x → (d.move v).move x = d := by
    rintro x v d rfl
    exact d.move_move v
  refine sum_nbij' (fun d => d.move v) (fun d => d.move x) (fun d _ => ?_) (fun d _ => ?_)
    (fun d hd => ?_) (fun d hd => ?_) (fun _ _ => rfl)
  · exact mem_filter.2 ⟨mem_univ _, rfl⟩
  · exact mem_filter.2 ⟨mem_univ _, rfl⟩
  · exact h x v d (mem_filter.1 hd).2
  · exact h v x d (mem_filter.1 hd).2

/-- With `t_xy ≤ 0` no state of the hole has less energy than the lowest eigenvalue of `t`. -/
theorem le_quadForm_holeHopping {t : Matrix (Fin N) (Fin N) ℝ} (ht0 : ∀ x y, t x y ≤ 0) {e : ℝ}
    (he : IsLeastEnergy (t.map Complex.ofReal) (fun _ => True) e) (ψ : HoleConfig N → ℂ) :
    e * sqNorm ψ ≤ quadForm ((holeHopping t).map Complex.ofReal) ψ := by
  set φ : Fin N → ℝ := fun x => √(∑ d : HoleConfig N with d.1.1 = x, ‖ψ d‖ ^ 2) with hφ
  have hφ2 : ∀ x, φ x ^ 2 = ∑ d : HoleConfig N with d.1.1 = x, ‖ψ d‖ ^ 2 := fun x =>
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hfib : ∀ f : HoleConfig N → ℝ, ∑ x, ∑ d : HoleConfig N with d.1.1 = x, f d
      = ∑ d, f d := fun f =>
    sum_fiberwise _ _ _
  have hnorm : sqNorm (fun x => (φ x : ℂ)) = sqNorm ψ := by
    rw [sqNorm_eq_sum, sqNorm_eq_sum]
    simp only [Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, hφ2]
    exact hfib _
  have hq : quadForm (t.map Complex.ofReal) (fun x => (φ x : ℂ))
      = ∑ x, ∑ v, t x v * (φ x * φ v) := by
    simp only [quadForm, dotProduct, mulVec, map_apply, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, mul_sum, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact sum_congr rfl fun x _ => sum_congr rfl fun v _ => by ring
  have hlow : ∑ x, ∑ v, t x v * (φ x * φ v)
      ≤ quadForm ((holeHopping t).map Complex.ofReal) ψ := by
    have hH : quadForm ((holeHopping t).map Complex.ofReal) ψ
        = ∑ x, ∑ v, ∑ d : HoleConfig N with d.1.1 = x, t x v * (star (ψ d) * ψ (d.move v)).re := by
      have h : quadForm ((holeHopping t).map Complex.ofReal) ψ
          = ∑ d, ∑ v, t d.1.1 v * (star (ψ d) * ψ (d.move v)).re := by
        simp only [quadForm, dotProduct, holeHopping_mulVec, Pi.star_apply, mul_sum,
          Complex.re_sum]
        refine sum_congr rfl fun d _ => sum_congr rfl fun v _ => ?_
        rw [mul_left_comm, Complex.re_ofReal_mul]
      rw [h, ← hfib]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun d hd => ?_
      rw [(mem_filter.1 hd).2]
    rw [hH]
    refine sum_le_sum fun x _ => sum_le_sum fun v _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonpos_left ?_ (ht0 x v)
    calc ∑ d : HoleConfig N with d.1.1 = x, (star (ψ d) * ψ (d.move v)).re
        ≤ ∑ d : HoleConfig N with d.1.1 = x, ‖ψ d‖ * ‖ψ (d.move v)‖ := sum_le_sum fun d _ => by
          refine (Complex.re_le_norm _).trans_eq ?_
          rw [norm_mul, norm_star]
      _ ≤ √(∑ d : HoleConfig N with d.1.1 = x, ‖ψ d‖ ^ 2)
          * √(∑ d : HoleConfig N with d.1.1 = x, ‖ψ (d.move v)‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = φ x * φ v := by rw [sum_fiber_move (fun d => ‖ψ d‖ ^ 2)]
  refine le_trans ?_ hlow
  rw [← hnorm, ← hq]
  exact he.le_quadForm _ fun _ h => absurd trivial h

/-- **The lowest energy of one hole is that of a single particle**: the lowest eigenvalue `e` of
the matrix `t`. -/
theorem holeHopping_isLeastEnergy {t : Matrix (Fin N) (Fin N) ℝ} (ht0 : ∀ x y, t x y ≤ 0) {e : ℝ}
    (he : IsLeastEnergy (t.map Complex.ofReal) (fun _ => True) e) :
    IsLeastEnergy ((holeHopping t).map Complex.ofReal) (fun _ => True) e := by
  refine ⟨?_, fun ψ _ => le_quadForm_holeHopping ht0 he ψ⟩
  obtain ⟨φ, hφ, -, h⟩ := he.exists_eigenvector
  obtain ⟨x, -⟩ := Function.ne_iff.1 hφ
  exact ⟨spreadState φ 0, spreadState_ne_zero hφ x.pos, fun _ h => absurd trivial h,
    holeHopping_mulVec_spreadState h 0⟩

/-! ### The spin -/

private theorem spinSet_holeState_of_up {c : HoleConfig N} (hc : (downSites c).card = 0) :
    (spinSet (holeState c) 0).card = N - 1 ∧ (spinSet (holeState c) 1).card = 0 := by
  have h1 : spinSet (holeState c) 1 = ∅ := by
    refine eq_empty_of_forall_notMem fun u hu => ?_
    rw [mem_spinSet, mode_mem_holeState] at hu
    have h : u ∈ downSites c := (mem_downSites c u).2 hu.2.symm
    rw [card_eq_zero.1 hc] at h
    exact notMem_empty _ h
  have h := card_eq_card_spinSet (holeState c)
  rw [h1, card_empty, add_zero] at h
  have := card_holeState c
  exact ⟨by omega, by rw [h1, card_empty]⟩

/-- The state with all spins up has maximal spin. -/
theorem electronSpinSq_mulVec_spreadState_zero (φ : Fin N → ℂ) :
    electronSpinSq N *ᵥ (holeEmbedding N *ᵥ spreadState φ 0)
      = ((((N - 1 : ℕ) : ℂ) / 2) * (((N - 1 : ℕ) : ℂ) / 2 + 1))
        • (holeEmbedding N *ᵥ spreadState φ 0) := by
  refine electronSpinSq_mulVec_polarized fun S hS => ?_
  by_cases h : ∃ c, S = holeState c
  · obtain ⟨c, rfl⟩ := h
    rw [holeEmbedding_mulVec_holeState, spreadState, ite_eq_right
      fun hc => hS (spinSet_holeState_of_up hc), mul_zero]
  · exact holeEmbedding_mulVec_of_notMem _ (not_exists.1 h)

/-- **Nagaoka's ferromagnetism** (Nagaoka, Tasaki): for `U = ∞`, one hole and `t_xy ≤ 0`, the
lowest energy is reached by a state of maximal total spin `S = (N-1)/2`. -/
theorem nagaoka_ground_state {t : Matrix (Fin N) (Fin N) ℝ} (ht0 : ∀ x y, t x y ≤ 0) {e : ℝ}
    (he : IsLeastEnergy (t.map Complex.ofReal) (fun _ => True) e) :
    IsLeastEnergy ((holeHopping t).map Complex.ofReal) (fun _ => True) e
      ∧ ∃ v : HoleConfig N → ℂ, v ≠ 0 ∧ (holeHopping t).map Complex.ofReal *ᵥ v = (e : ℂ) • v
        ∧ electronSpinSq N *ᵥ (holeEmbedding N *ᵥ v)
          = ((((N - 1 : ℕ) : ℂ) / 2) * (((N - 1 : ℕ) : ℂ) / 2 + 1)) • (holeEmbedding N *ᵥ v) := by
  refine ⟨holeHopping_isLeastEnergy ht0 he, ?_⟩
  obtain ⟨φ, hφ, -, h⟩ := he.exists_eigenvector
  obtain ⟨x, -⟩ := Function.ne_iff.1 hφ
  exact ⟨spreadState φ 0, spreadState_ne_zero hφ x.pos, holeHopping_mulVec_spreadState h 0,
    electronSpinSq_mulVec_spreadState_zero φ⟩

end PhysicsMath.CondensedMatter.HubbardModel
