module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.ClassicalMechanics.Integrable.LaxPair
public import PhysicsMath.ClassicalMechanics.Integrable.UnitMass
public import PhysicsMath.Mathematics.TridiagonalMatrices

/-!
# The open Toda chain

`N` particles of unit mass on a line, each repelling its neighbours with the force
`e^{q_i - q_{i+1}}`: the Hamiltonian is `H = ½ ∑ pᵢ² + ∑_{i<N-1} e^{qᵢ - qᵢ₊₁}` (indices from
`0`). The exponential interaction of neighbours is an input that describes the system; no new
postulate is used and everything is exact.

Flaschka's variables `a = ½ e^{(q_{k-1} - q_k)/2}` and `b = -p/2` make the symmetric tridiagonal
matrix `L` and the antisymmetric `B` a Lax pair, so that the traces of the powers of `L` are
conserved, and the eigenvalues of `L` are simple.

## Main definitions
- `IsTodaSolution q p`: Hamilton's equations of the chain
- `todaHamiltonian`, `todaL`, `todaB`

## Main results
- `solvesHamilton_toda_iff`: the equations of `IsTodaSolution` are Hamilton's equations
- `IsTodaSolution.isLaxPair`: `L' = [B, L]`
- `trace_todaL`, `trace_todaL_sq`, `trace_todaL_cube`: `tr L = -P/2`, `tr L² = H/2`, and Hénon's
  third integral
- `IsTodaSolution.trace_pow_eq`, `IsTodaSolution.charpoly_eq`: the constants of the motion
- `roots_charpoly_todaL_nodup`: the eigenvalues are simple

The scattering of the particles is in `TodaScattering.lean`, the existence of the solutions for all
times in `TodaExistence.lean`, and the involution of the invariants in `TodaInvolution.lean`.

## Not covered
The periodic chain, action-angle variables and the theorem of Liouville and Arnold, and the quantum
Toda chain.

## References
- M. Toda, *Vibration of a Chain with Nonlinear Interaction*, J. Phys. Soc. Jpn. **22**, 431 (1967)
- H. Flaschka, *The Toda lattice. II. Existence of integrals*, Phys. Rev. B **9**, 1924 (1974)
- M. Hénon, *Integrals of the Toda lattice*, Phys. Rev. B **9**, 1921 (1974)
-/

@[expose] public section

open Matrix Finset PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.ClassicalMechanics.Integrable

variable {N : ℕ}

/-- The component `v_k` of a vector, extended by zero beyond the last index. -/
def extendZero (v : Fin N → ℝ) (k : ℕ) : ℝ := if h : k < N then v ⟨k, h⟩ else 0

theorem extendZero_fin (v : Fin N → ℝ) (i : Fin N) : extendZero v i = v i := by
  simp [extendZero]

/-- The force `e^{q_{k-1} - q_k}` between the particles `k - 1` and `k`; zero if one of them does
not exist. -/
noncomputable def todaBond (q : Fin N → ℝ) (k : ℕ) : ℝ :=
  if h : 0 < k ∧ k < N then Real.exp (q ⟨k - 1, by omega⟩ - q ⟨k, h.2⟩) else 0

/-- The potential energy `∑ e^{q_{k-1} - q_k}` of the chain. -/
noncomputable def todaPotential (q : Fin N → ℝ) : ℝ := ∑ k ∈ range N, todaBond q k

/-- The energy `½ ∑ pᵢ² + ∑ e^{q_{k-1} - q_k}`. -/
noncomputable def todaEnergy (q p : Fin N → ℝ) : ℝ := (∑ i, p i ^ 2) / 2 + todaPotential q

theorem todaBond_nonneg (q : Fin N → ℝ) (k : ℕ) : 0 ≤ todaBond q k := by
  unfold todaBond
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

theorem todaBond_zero (q : Fin N → ℝ) : todaBond q 0 = 0 := by simp [todaBond]

theorem todaBond_length (q : Fin N → ℝ) : todaBond q N = 0 := by simp [todaBond]

theorem todaBond_of_mem (q : Fin N → ℝ) {k : ℕ} (h0 : 0 < k) (h : k < N) :
    todaBond q k = Real.exp (q ⟨k - 1, by omega⟩ - q ⟨k, h⟩) := by
  simp [todaBond, h0, h]

/-- The derivative of a bond along a curve of positions with the velocities `v`. -/
theorem hasDerivAt_todaBond {q : ℝ → Fin N → ℝ} {v : Fin N → ℝ} {t : ℝ}
    (hq : ∀ i, HasDerivAt (fun s => q s i) (v i) t) (k : ℕ) :
    HasDerivAt (fun s => todaBond (q s) k)
      (todaBond (q t) k * (extendZero v (k - 1) - extendZero v k)) t := by
  by_cases h : 0 < k ∧ k < N
  · have h1 : k - 1 < N := by omega
    have e : ∀ s, todaBond (q s) k = Real.exp (q s ⟨k - 1, h1⟩ - q s ⟨k, h.2⟩) := fun s =>
      todaBond_of_mem (q s) h.1 h.2
    simp only [e, extendZero, dite_eq_left h1, dite_eq_left h.2]
    exact ((hq _).sub (hq _)).exp
  · have e : ∀ s, todaBond (q s) k = 0 := fun s => dite_eq_right h
    simpa only [e, zero_mul] using hasDerivAt_const t (0 : ℝ)

theorem contDiff_todaPotential : ContDiff ℝ 2 (todaPotential (N := N)) := by
  refine ContDiff.sum fun k _ => ?_
  by_cases h : 0 < k ∧ k < N
  · have e : (fun q : Fin N → ℝ => todaBond q k)
        = fun q => Real.exp (q ⟨k - 1, by omega⟩ - q ⟨k, h.2⟩) :=
      funext fun q => todaBond_of_mem q h.1 h.2
    rw [e]
    have c : ∀ i : Fin N, ContDiff ℝ 2 fun q : Fin N → ℝ => q i := contDiff_pi.1 contDiff_id
    exact ((c _).sub (c _)).exp
  · have e : (fun q : Fin N → ℝ => todaBond q k) = fun _ => 0 := funext fun q => dite_eq_right h
    rw [e]
    exact contDiff_const

/-- `-∂V/∂qᵢ = e^{q_{i-1} - q_i} - e^{q_i - q_{i+1}}`. -/
theorem fderiv_todaPotential (q : Fin N → ℝ) (i : Fin N) :
    fderiv ℝ todaPotential q (Pi.single i 1) = -(todaBond q i - todaBond q (i + 1)) := by
  set v : Fin N → ℝ := Pi.single i 1 with hv
  have hline : ∀ j, HasDerivAt (fun s : ℝ => (q + s • v) j) (v j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (q j)
  have h1 := HasDerivAt.fun_sum (u := range N) fun k _ => hasDerivAt_todaBond hline k
  have h2 : HasDerivAt (fun s : ℝ => todaPotential (q + s • v)) (fderiv ℝ todaPotential q v) 0 := by
    have hf := (contDiff_todaPotential.differentiable two_ne_zero q).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have hf' : HasFDerivAt todaPotential (fderiv ℝ todaPotential q) (q + (0 : ℝ) • v) := by
      simpa using hf
    exact hf'.comp_hasDerivAt 0 hl
  rw [h2.unique h1]
  simp only [zero_smul, add_zero]
  have hext : ∀ k, extendZero v k = if k = (i : ℕ) then 1 else 0 := by
    intro k
    unfold extendZero
    split_ifs with h h' h'
    · simp [hv, show (⟨k, h⟩ : Fin N) = i from Fin.ext h']
    · rw [hv, Pi.single_eq_of_ne fun e => h' (Fin.val_eq_of_eq e)]
    · exact absurd (h' ▸ i.2) h
    · rfl
  have e : ∀ k, todaBond q k * (extendZero v (k - 1) - extendZero v k)
      = (if k = (i : ℕ) + 1 then todaBond q k else 0) - (if k = i then todaBond q k else 0) := by
    intro k
    rcases k with _ | k
    · simp [todaBond_zero]
    · rw [hext, hext, add_tsub_cancel_right, mul_sub, mul_ite, mul_ite, mul_one, mul_zero]
      simp only [Nat.add_right_cancel_iff]
  simp only [e, sum_sub_distrib, sum_ite_eq', mem_range, i.2, ite_true]
  have : (if (i : ℕ) + 1 < N then todaBond q (i + 1) else 0) = todaBond q (i + 1) := by
    split_ifs with h
    · rfl
    · rw [show (i : ℕ) + 1 = N by omega, todaBond_length]
  rw [this, neg_sub]

/-- **The equations of the open Toda chain**: `qᵢ' = pᵢ` and
`pᵢ' = e^{q_{i-1} - q_i} - e^{q_i - q_{i+1}}`, without the missing terms at the two ends. -/
structure IsTodaSolution (q p : ℝ → Fin N → ℝ) : Prop where
  /-- `q' = p`. -/
  velocity : ∀ t i, HasDerivAt (fun s => q s i) (p t i) t
  /-- Newton's law with the forces of the two neighbours. -/
  force : ∀ t i, HasDerivAt (fun s => p s i) (todaBond (q t) i - todaBond (q t) (i + 1)) t

/-- The Hamiltonian `½ ∑ pᵢ² + ∑ e^{qᵢ - qᵢ₊₁}` of the open Toda chain. -/
noncomputable def todaHamiltonian (N : ℕ) : Hamiltonian (Fin N → ℝ) :=
  unitMassHamiltonian todaPotential Set.univ isOpen_univ contDiff_todaPotential.contDiffOn

/-- **Hamilton's equations** of the Toda Hamiltonian are the equations of the chain. -/
theorem solvesHamilton_toda_iff (q : ℝ → Fin N → ℝ) (P : ℝ → StrongDual ℝ (Fin N → ℝ)) :
    SolvesHamilton (todaHamiltonian N) q P
      ↔ IsTodaSolution q fun t i => P t (Pi.single i 1) := by
  rw [todaHamiltonian, solvesHamilton_unitMass_iff]
  simp only [Set.mem_univ, implies_true, true_and, fderiv_todaPotential, neg_neg]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.velocity, h.force⟩⟩

/-! ### Flaschka's variables -/

/-- Flaschka's variable `a_k = ½ e^{(q_{k-1} - q_k)/2}`, which couples `k - 1` and `k`. -/
noncomputable def flaschkaA (q : Fin N → ℝ) (k : ℕ) : ℝ := √(todaBond q k) / 2

/-- Flaschka's variable `b_k = -p_k / 2`. -/
noncomputable def flaschkaB (p : Fin N → ℝ) (k : ℕ) : ℝ := -extendZero p k / 2

/-- The symmetric tridiagonal matrix `L` of the chain. -/
noncomputable def todaL (q p : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  tridiagonal N (flaschkaA q) (flaschkaB p)

/-- The antisymmetric matrix `B` of the chain. -/
noncomputable def todaB (q : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  skewTridiagonal N (flaschkaA q)

theorem flaschkaA_zero (q : Fin N → ℝ) : flaschkaA q 0 = 0 := by simp [flaschkaA, todaBond_zero]

theorem flaschkaA_length (q : Fin N → ℝ) : flaschkaA q N = 0 := by
  simp [flaschkaA, todaBond_length]

theorem sq_flaschkaA (q : Fin N → ℝ) (k : ℕ) : flaschkaA q k ^ 2 = todaBond q k / 4 := by
  rw [flaschkaA, div_pow, Real.sq_sqrt (todaBond_nonneg q k)]
  ring

theorem flaschkaA_pos (q : Fin N → ℝ) {k : ℕ} (h0 : 0 < k) (h : k < N) : 0 < flaschkaA q k := by
  rw [flaschkaA, todaBond_of_mem q h0 h]
  positivity

/-- `a_k' = a_k (b_k - b_{k-1})`. -/
theorem IsTodaSolution.hasDerivAt_flaschkaA {q p : ℝ → Fin N → ℝ} (h : IsTodaSolution q p)
    (k : ℕ) (t : ℝ) : HasDerivAt (fun s => flaschkaA (q s) k)
      (flaschkaA (q t) k * (flaschkaB (p t) k - flaschkaB (p t) (k - 1))) t := by
  by_cases hk : 0 < k ∧ k < N
  · have hb : 0 < todaBond (q t) k := by
      rw [todaBond_of_mem _ hk.1 hk.2]
      exact Real.exp_pos _
    refine (((hasDerivAt_todaBond (h.velocity t) k).sqrt hb.ne').div_const 2).congr_deriv ?_
    have hs : √(todaBond (q t) k) ≠ 0 := (Real.sqrt_pos.2 hb).ne'
    have hsq := Real.sq_sqrt hb.le
    rw [flaschkaA, flaschkaB, flaschkaB]
    field_simp
    rw [hsq]
    ring
  · have e : ∀ s, flaschkaA (q s) k = 0 := fun s => by
      rw [flaschkaA, todaBond, dite_eq_right hk, Real.sqrt_zero, zero_div]
    simpa only [e, zero_mul] using hasDerivAt_const t (0 : ℝ)

/-- `b_i' = 2 (a_{i+1}² - a_i²)`. -/
theorem IsTodaSolution.hasDerivAt_flaschkaB {q p : ℝ → Fin N → ℝ} (h : IsTodaSolution q p)
    {k : ℕ} (hk : k < N) (t : ℝ) : HasDerivAt (fun s => flaschkaB (p s) k)
      (2 * (flaschkaA (q t) (k + 1) ^ 2 - flaschkaA (q t) k ^ 2)) t := by
  have e : ∀ s, flaschkaB (p s) k = -p s ⟨k, hk⟩ / 2 := fun s => by
    simp [flaschkaB, extendZero, hk]
  simp only [e]
  refine ((h.force t ⟨k, hk⟩).fun_neg.div_const 2).congr_deriv ?_
  rw [sq_flaschkaA, sq_flaschkaA]
  ring

/-- **The Lax pair of the Toda chain**: `L' = [B, L]`. -/
theorem IsTodaSolution.isLaxPair {q p : ℝ → Fin N → ℝ} (h : IsTodaSolution q p) :
    IsLaxPair (fun t => todaL (q t) (p t)) (fun t => todaB (q t)) := by
  intro t i k
  simp only [todaL, todaB]
  rw [commutator_skew_tridiagonal (flaschkaA_zero _) (flaschkaA_length _)]
  simp only [tridiagonal, of_apply, tridiagonalEntry]
  split_ifs
  · exact h.hasDerivAt_flaschkaB i.2 t
  · exact h.hasDerivAt_flaschkaA _ t
  · exact h.hasDerivAt_flaschkaA _ t
  · exact hasDerivAt_const t (0 : ℝ)

/-! ### Constants of the motion -/

/-- `tr L = -P/2` with the total momentum `P`. -/
theorem trace_todaL (q p : Fin N → ℝ) : (todaL q p).trace = -(∑ i, p i) / 2 := by
  rw [todaL, trace_tridiagonal, ← Fin.sum_univ_eq_sum_range]
  simp only [flaschkaB, extendZero_fin, neg_div, sum_neg_distrib, ← sum_div]

/-- `tr L² = H/2`. -/
theorem trace_todaL_sq (q p : Fin N → ℝ) : (todaL q p ^ 2).trace = todaEnergy q p / 2 := by
  rw [todaL, trace_tridiagonal_sq (flaschkaA_zero q) (flaschkaA_length q), todaEnergy,
    todaPotential]
  have e : ∀ i, flaschkaB p i ^ 2 + 2 * flaschkaA q i ^ 2
      = extendZero p i ^ 2 / 4 + todaBond q i / 2 := fun i => by
    rw [sq_flaschkaA, flaschkaB]
    ring
  simp only [e, sum_add_distrib, ← sum_div]
  rw [← Fin.sum_univ_eq_sum_range (fun i => extendZero p i ^ 2)]
  simp only [extendZero_fin]
  ring

/-- **Hénon's third integral**:
`-(8/3) tr L³ = ∑ pᵢ³/3 + ∑ (pᵢ + pᵢ₊₁) e^{qᵢ - qᵢ₊₁}`. -/
theorem trace_todaL_cube (q p : Fin N → ℝ) :
    -(8 / 3) * (todaL q p ^ 3).trace
      = (∑ i, p i ^ 3) / 3
        + ∑ k ∈ range N, todaBond q k * (extendZero p (k - 1) + extendZero p k) := by
  rw [todaL, trace_tridiagonal_cube (flaschkaA_zero q) (flaschkaA_length q)]
  have e : ∀ i, flaschkaB p i ^ 3
        + 3 * flaschkaA q i ^ 2 * (flaschkaB p (i - 1) + flaschkaB p i)
      = -(extendZero p i ^ 3 / 8)
        - 3 / 8 * (todaBond q i * (extendZero p (i - 1) + extendZero p i)) := fun i => by
    rw [sq_flaschkaA, flaschkaB, flaschkaB]
    ring
  simp only [e, sum_sub_distrib, sum_neg_distrib, ← sum_div, ← mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i => extendZero p i ^ 3)]
  simp only [extendZero_fin]
  ring

/-- **The `N` constants of the motion** `tr L^n` of the open Toda chain. -/
theorem IsTodaSolution.trace_pow_eq {q p : ℝ → Fin N → ℝ} (h : IsTodaSolution q p) (n : ℕ)
    (t : ℝ) : (todaL (q t) (p t) ^ n).trace = (todaL (q 0) (p 0) ^ n).trace :=
  h.isLaxPair.trace_pow_eq n t

/-- The eigenvalues of `L` are constants of the motion. -/
theorem IsTodaSolution.charpoly_eq {q p : ℝ → Fin N → ℝ} (h : IsTodaSolution q p) (t : ℝ) :
    (todaL (q t) (p t)).charpoly = (todaL (q 0) (p 0)).charpoly :=
  h.isLaxPair.charpoly_eq t

/-- Conservation of energy. -/
theorem IsTodaSolution.energy_eq {q p : ℝ → Fin N → ℝ} (h : IsTodaSolution q p) (t : ℝ) :
    todaEnergy (q t) (p t) = todaEnergy (q 0) (p 0) := by
  have e := h.trace_pow_eq 2 t
  rw [trace_todaL_sq, trace_todaL_sq] at e
  linarith

/-- **The eigenvalues of `L` are simple.** -/
theorem roots_charpoly_todaL_nodup (q p : Fin N → ℝ) : (todaL q p).charpoly.roots.Nodup :=
  roots_charpoly_tridiagonal_nodup (flaschkaA_zero q) (flaschkaA_length q)
    fun _ h0 h => (flaschkaA_pos q h0 h).ne'

end PhysicsMath.ClassicalMechanics.Integrable
