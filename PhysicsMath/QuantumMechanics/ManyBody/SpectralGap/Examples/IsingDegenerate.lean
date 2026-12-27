module

public import PhysicsMath.QuantumMechanics.ManyBody.Examples.IsingChain
public import PhysicsMath.QuantumMechanics.ManyBody.SpectralGap.Examples.SpinStates

/-!
# Uniqueness of the ground state is needed

The Ising chain without a field, `H = -∑ σᶻ_i σᶻ_{i+1}` (`ising N 1 0`). Its interaction is local
with the same constants for every length `N` (`isLocal_ising`), and above its ground states there
is a gap of `2`, also independent of `N`. But the ground state is degenerate: "all up" and "all
down" have the same energy. In their superposition `(|↑…↑⟩ + |↓…↓⟩)/√2`, which is a ground state,

`⟨σᶻ_i σᶻ_j⟩ - ⟨σᶻ_i⟩ ⟨σᶻ_j⟩ = 1`

at every distance. So a gap above the ground states alone does not imply decay of correlations:
the uniqueness in `IsGappedGroundState` cannot be dropped in `norm_correlation_le_exp`.

## Main results
- `hamiltonian_catState`: the superposition has the lowest energy `E₀ = -(number of bonds)`
- `ising_energy_ge`, `ising_energy_ge_of_orthogonal`: no state is lower, and every state
  orthogonal to "all up" and "all down" is higher by at least `2`
- `correlation_catState`: the correlation is `1` for all `i`, `j`
- `not_isGappedGroundState_catState`: it is not a unique ground state, for any gap
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace PhysicsMath.QuantumMechanics.ManyBody.Examples

variable {N : ℕ}

/-- The configurations in which all spins are equal: "all up" and "all down". -/
def Uniform (σ : Config (Spins N)) : Prop := ∀ i j, σ i = σ j

instance : DecidablePred (Uniform (N := N)) := fun _ => by
  unfold Uniform
  infer_instance

/-- The superposition `(|↑…↑⟩ + |↓…↓⟩)/√2`. -/
noncomputable def catState (N : ℕ) : StateSpace (Spins N) := indicatorState Uniform

/-- The energy of the configuration `σ`: `-∑ σᶻσᶻ` over the bonds. -/
noncomputable def isingEnergy (σ : Config (Spins N)) : ℝ :=
  -∑ b : Bond N, if σ b.1.1 = σ b.1.2 then 1 else -1

/-- The lowest energy: minus the number of bonds. -/
noncomputable def isingGroundEnergy (N : ℕ) : ℝ := -(Fintype.card (Bond N) : ℝ)

/-- The Hamiltonian without a field is diagonal in the configuration basis. -/
theorem hamiltonian_ising_apply (v : StateSpace (Spins N)) (σ : Config (Spins N)) :
    toEuclideanCLM (𝕜 := ℂ) ((ising N 1 0).hamiltonian : Op (Spins N)) v σ
      = isingEnergy σ * v σ := by
  have h : ((ising N 1 0).hamiltonian : Op (Spins N))
      = diagonal fun σ => (isingEnergy σ : ℂ) := by
    rw [hamiltonian_ising, neg_zero, zero_smul, add_zero, neg_one_smul]
    simp only [sigmaZ_mul_eq_diagonal]
    have hz : ∀ a b : Fin 2, zSign a * zSign b = ((if a = b then 1 else -1 : ℝ) : ℂ) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [zSign]
    ext σ τ
    rw [Matrix.neg_apply, Matrix.sum_apply]
    rcases eq_or_ne σ τ with rfl | hne
    · simp only [diagonal_apply_eq, hz, isingEnergy, Complex.ofReal_neg, Complex.ofReal_sum]
    · simp [diagonal_apply_ne _ hne]
  rw [h, toEuclideanCLM_diagonal_apply]

/-- The expectation value of the energy. -/
theorem re_inner_ising (v : StateSpace (Spins N)) :
    (⟪v, toEuclideanCLM (𝕜 := ℂ) ((ising N 1 0).hamiltonian : Op (Spins N)) v⟫_ℂ).re
      = ∑ σ, isingEnergy σ * ‖v σ‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [hamiltonian_ising_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
    Complex.re_ofReal_mul]
  norm_cast

/-- No configuration has an energy below `-(number of bonds)`. -/
theorem isingGroundEnergy_le (σ : Config (Spins N)) : isingGroundEnergy N ≤ isingEnergy σ := by
  rw [isingGroundEnergy, isingEnergy, neg_le_neg_iff, Fintype.card_eq_sum_ones, Nat.cast_sum,
    Nat.cast_one]
  exact sum_le_sum fun b _ => by split_ifs <;> norm_num

/-- In a uniform configuration every bond is satisfied. -/
theorem isingEnergy_uniform {σ : Config (Spins N)} (h : Uniform σ) :
    isingEnergy σ = isingGroundEnergy N := by
  have h1 : ∀ b : Bond N, σ b.1.1 = σ b.1.2 := fun b => h _ _
  simp [isingEnergy, isingGroundEnergy, h1]

/-- A chain whose bonds are all satisfied is uniform. -/
theorem uniform_of_bonds {σ : Config (Spins N)} (h : ∀ b : Bond N, σ b.1.1 = σ b.1.2) :
    Uniform σ := by
  have key : ∀ (n : ℕ) (hn : n ∈ range N),
      σ ⟨n, hn⟩ = σ ⟨0, mem_range.2 ((Nat.zero_le n).trans_lt (mem_range.1 hn))⟩ := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn' : n ∈ range N := mem_range.2 ((Nat.lt_succ_self n).trans (mem_range.1 hn))
      rw [← ih hn']
      exact (h ⟨(⟨n, hn'⟩, ⟨n + 1, hn⟩), rfl⟩).symm
  exact fun i j => (key i.1 i.2).trans (key j.1 j.2).symm

/-- A configuration that is not uniform has a domain wall, which costs the energy `2`. -/
theorem isingGroundEnergy_add_two_le {σ : Config (Spins N)} (h : ¬Uniform σ) :
    isingGroundEnergy N + 2 ≤ isingEnergy σ := by
  obtain ⟨b, hb⟩ : ∃ b : Bond N, σ b.1.1 ≠ σ b.1.2 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact h (uniform_of_bonds hc)
  have h1 : ∑ b' : Bond N, (if σ b'.1.1 = σ b'.1.2 then (1 : ℝ) else -1)
      ≤ ∑ b' : Bond N, (1 - if b' = b then (2 : ℝ) else 0) := by
    refine sum_le_sum fun b' _ => ?_
    by_cases hb' : b' = b
    · subst hb'
      rw [ite_eq_right hb, ite_eq_left rfl]
      norm_num
    · rw [ite_eq_right hb', sub_zero]
      split_ifs <;> norm_num
  rw [sum_sub_distrib, sum_ite_eq' univ b, ite_eq_left (mem_univ _), sum_const, card_univ,
    nsmul_eq_mul, mul_one] at h1
  unfold isingGroundEnergy isingEnergy
  linarith

/-- **The ground state energy**: no state has a lower energy expectation. -/
theorem ising_energy_ge (v : StateSpace (Spins N)) :
    isingGroundEnergy N * ‖v‖ ^ 2
      ≤ (⟪v, toEuclideanCLM (𝕜 := ℂ) ((ising N 1 0).hamiltonian : Op (Spins N)) v⟫_ℂ).re := by
  rw [re_inner_ising, EuclideanSpace.norm_sq_eq, mul_sum]
  exact sum_le_sum fun σ _ =>
    mul_le_mul_of_nonneg_right (isingGroundEnergy_le σ) (sq_nonneg _)

/-- **The gap above the ground states**: a state with no component on the uniform configurations
has an energy of at least `E₀ + 2`, for every length. -/
theorem ising_energy_ge_of_orthogonal {v : StateSpace (Spins N)}
    (hv : ∀ σ, Uniform σ → v σ = 0) :
    (isingGroundEnergy N + 2) * ‖v‖ ^ 2
      ≤ (⟪v, toEuclideanCLM (𝕜 := ℂ) ((ising N 1 0).hamiltonian : Op (Spins N)) v⟫_ℂ).re := by
  rw [re_inner_ising, EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_le_sum fun σ _ => ?_
  by_cases h : Uniform σ
  · simp [hv σ h]
  · exact mul_le_mul_of_nonneg_right (isingGroundEnergy_add_two_le h) (sq_nonneg _)

/-- Some configuration is uniform. -/
theorem exists_uniform : ∃ σ : Config (Spins N), Uniform σ := ⟨fun _ => 0, fun _ _ => rfl⟩

/-- The superposition is normalized. -/
theorem norm_catState : ‖catState N‖ = 1 := norm_indicatorState exists_uniform

/-- **The superposition is a ground state.** -/
theorem hamiltonian_catState :
    toEuclideanCLM (𝕜 := ℂ) ((ising N 1 0).hamiltonian : Op (Spins N)) (catState N)
      = (isingGroundEnergy N : ℂ) • catState N := by
  refine PiLp.ext fun σ => ?_
  rw [hamiltonian_ising_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : catState N σ = 0
  · rw [h, mul_zero, mul_zero]
  rw [isingEnergy_uniform (of_indicatorState_ne_zero h)]

/-- **Long-range correlations**: `⟨σᶻ_i σᶻ_j⟩ - ⟨σᶻ_i⟩ ⟨σᶻ_j⟩ = 1` for all sites, however far
apart. -/
theorem correlation_catState (i j : Site N) :
    correlation (catState N) (sigmaZ i) (sigmaZ j) = 1 := by
  have h1 : mean (catState N) (sigmaZ i * sigmaZ j) = 1 := by
    rw [sigmaZ_mul_eq_diagonal]
    refine mean_diagonal_eq_one norm_catState fun σ hσ => ?_
    rw [of_indicatorState_ne_zero hσ i j, zSign_mul_self]
  have h2 : mean (catState N) (sigmaZ i) = 0 := by
    have hinv : Function.Involutive fun (σ : Config (Spins N)) x => (σ x).rev :=
      fun σ => funext fun x => Fin.rev_rev _
    rw [sigmaZ_eq_diagonal]
    refine mean_diagonal_eq_zero (hinv.toPerm _) (fun σ => ?_) fun σ => ?_
    · refine indicatorState_comp ?_
      simp only [Function.Involutive.coe_toPerm, Uniform, Fin.rev_inj]
    · rw [Function.Involutive.coe_toPerm, zSign_rev]
  rw [correlation, h1, h2, zero_mul, sub_zero]

/-- The superposition is not a unique ground state, whatever energy and gap one asks for. -/
theorem not_isGappedGroundState_catState (hN : 0 < N) (E γ : ℝ) :
    ¬IsGappedGroundState (ising N 1 0).hamiltonian E γ (catState N) := by
  intro hg
  obtain ⟨_, _, heig, huniq, _⟩ := (isGappedGroundState_iff_eigenvalues _ _ _ _).1 hg
  let i : Site N := ⟨0, mem_range.2 hN⟩
  let up : Config (Spins N) := fun _ => 0
  let down : Config (Spins N) := fun _ => 1
  have hup : Uniform up := fun _ _ => rfl
  have hdown : Uniform down := fun _ _ => rfl
  have hne : down ≠ up := fun h => absurd (congrFun h i) (show (1 : Fin 2) ≠ 0 by decide)
  have hE : E = isingGroundEnergy N := by
    rw [hamiltonian_catState] at heig
    have h := congrArg (fun w : StateSpace (Spins N) => w up) heig
    simp only [PiLp.smul_apply, smul_eq_mul] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ (indicatorState_ne_zero hup) h).symm
  -- "all up" alone is a second ground state
  set v : StateSpace (Spins N) := EuclideanSpace.single up 1 with hv
  obtain ⟨c, hc⟩ := huniq v (by
    refine PiLp.ext fun σ => ?_
    rw [hamiltonian_ising_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_ne σ up with rfl | h
    · rw [isingEnergy_uniform hup, hE]
    · simp [hv, h])
  have h1 := congrArg (fun w : StateSpace (Spins N) => w down) hc
  have h2 := congrArg (fun w : StateSpace (Spins N) => w up) hc
  simp only [hv, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_eq_right hne,
    ite_eq_left] at h1 h2
  have h3 : c = 0 := (mul_eq_zero.1 h1.symm).resolve_right (indicatorState_ne_zero hdown)
  rw [h3, zero_mul] at h2
  exact one_ne_zero h2

end PhysicsMath.QuantumMechanics.ManyBody.Examples
