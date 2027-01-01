module

public import PhysicsMath.CondensedMatter.TopologicalChains.Fermions
public import PhysicsMath.Mathematics.PerronGroundState
public import PhysicsMath.Mathematics.RealSymmetricSpectrum
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Transfer

/-!
# The transverse-field Ising chain

`H = -∑_j J_j σᶻ_j σᶻ_(j+1) - ∑_j h_j σˣ_j` for `N` spins one half. The sites are the numbers
modulo `N`, and `J_j` couples the sites `j` and `j + 1`. A constant `J_j = J` gives the ring;
setting the coupling of the last bond to zero gives the open chain with `N - 1` bonds. The matrix
is written in the basis in which all `σᶻ_j` are diagonal: a basis state is the set `T` of the
sites with spin down. There it is real and symmetric.

## Physical assumptions
None beyond quantum mechanics: the Hamiltonian is an input that describes the system. Energies are
its eigenvalues, ground states its eigenvectors of lowest energy (zero temperature).

## Main definitions
- `chainHamiltonian J h`, `openCouplings J`
- `chainGroundEnergy J h`: the lowest eigenvalue
- `IsChainGroundState J h φ`: `φ ≠ 0` is an eigenvector of the lowest eigenvalue
- `diagonalExpect φ f`: the expectation value `⟨f(σᶻ)⟩` in the state `φ`

## Main results
- `exists_pos_groundState`: for `h_j > 0` there is a positive ground state, and it is the only
  one up to a factor (Perron–Frobenius)
- `IsChainGroundState.compl`: it is invariant under the reversal of all spins

## References
- P. Pfeuty, *The one-dimensional Ising model with a transverse field*, Ann. Phys. **57**, 79 (1970)
- S. Sachdev, *Quantum Phase Transitions*
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset PhysicsMath.Mathematics PhysicsMath.Mathematics.PerronFrobenius
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.StatisticalMechanics.IsingModel

variable {N : ℕ} [NeZero N]

/-- The couplings of the **open chain**: `J` on the `N - 1` bonds inside the chain and zero on the
bond from the last site to the first one. -/
def openCouplings (J : ℝ) : Fin N → ℝ := fun j => if j + 1 = 0 then 0 else J

/-- The energy `-∑_j J_j s_j s_(j+1)` of the bonds in the configuration `T`. -/
def bondEnergy (J : Fin N → ℝ) (T : Finset (Fin N)) : ℝ :=
  -∑ j, J j * (rowSpin T j * rowSpin T (j + 1))

/-- The **Hamiltonian** `-∑ J_j σᶻ_j σᶻ_(j+1) - ∑ h_j σˣ_j` of the transverse-field Ising chain.
`σᶻ` is diagonal and `σˣ_j` reverses the spin `j`. -/
def chainHamiltonian (J h : Fin N → ℝ) : Matrix (Finset (Fin N)) (Finset (Fin N)) ℝ :=
  diagonal (bondEnergy J) - Matrix.of fun T U => ∑ j, if U = flipSite j T then h j else 0

/-- The lowest energy of the chain. -/
noncomputable def chainGroundEnergy (J h : Fin N → ℝ) : ℝ :=
  lowestEigenvalue (chainHamiltonian J h)

/-- `φ` is a **ground state**: a nonzero eigenvector of the Hamiltonian with the lowest energy. -/
structure IsChainGroundState (J h : Fin N → ℝ) (φ : Finset (Fin N) → ℝ) : Prop where
  /-- The state is not zero. -/
  ne_zero : φ ≠ 0
  /-- It solves the stationary Schrödinger equation with the lowest energy. -/
  eigen : chainHamiltonian J h *ᵥ φ = chainGroundEnergy J h • φ

/-- A ground state can be normalized: the sum of its squares is positive. -/
theorem IsChainGroundState.sum_sq_pos {J h : Fin N → ℝ} {φ : Finset (Fin N) → ℝ}
    (hφ : IsChainGroundState J h φ) : 0 < ∑ T, φ T ^ 2 := by
  obtain ⟨T, hT⟩ := Function.ne_iff.mp hφ.ne_zero
  exact (sq_pos_of_ne_zero hT).trans_le
    (single_le_sum (f := fun T => φ T ^ 2) (fun _ _ => sq_nonneg _) (mem_univ T))

/-- The expectation value `⟨f(σᶻ)⟩` of a function of the spins in the real state `φ`. -/
noncomputable def diagonalExpect (φ f : Finset (Fin N) → ℝ) : ℝ :=
  (∑ T, f T * φ T ^ 2) / ∑ T, φ T ^ 2

variable {J h : Fin N → ℝ}

/-- The action of the Hamiltonian on real or complex state vectors. -/
theorem chainHamiltonian_map_mulVec {R : Type*} [CommRing R] (f : ℝ →+* R)
    (g : Finset (Fin N) → R) (T : Finset (Fin N)) :
    ((chainHamiltonian J h).map f *ᵥ g) T
      = f (bondEnergy J T) * g T - ∑ j, f (h j) * g (flipSite j T) := by
  have hsplit : (chainHamiltonian J h).map f = diagonal (fun T => f (bondEnergy J T))
      - Matrix.of fun T U => ∑ j, if U = flipSite j T then f (h j) else 0 := by
    ext T U
    rw [chainHamiltonian, Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.sub_apply, of_apply,
      of_apply, map_sum]
    congr 1
    · by_cases hTU : T = U
      · subst hTU
        rw [diagonal_apply_eq, diagonal_apply_eq]
      · rw [diagonal_apply_ne _ hTU, diagonal_apply_ne _ hTU, map_zero]
    · refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
  rw [hsplit, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  congr 1
  simp only [mulVec, dotProduct, of_apply, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [Fintype.sum_ite_eq']

theorem chainHamiltonian_mulVec (g : Finset (Fin N) → ℝ) (T : Finset (Fin N)) :
    (chainHamiltonian J h *ᵥ g) T
      = bondEnergy J T * g T - ∑ j, h j * g (flipSite j T) := by
  have := chainHamiltonian_map_mulVec (J := J) (h := h) (RingHom.id ℝ) g T
  simpa using this

theorem isSymm_chainHamiltonian : (chainHamiltonian J h).IsSymm := by
  refine (isSymm_diagonal _).sub (IsSymm.ext fun T U => ?_)
  simp only [of_apply]
  refine sum_congr rfl fun j _ => ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  constructor <;> rintro rfl <;> rw [flipSite_flipSite]

private theorem isIrreducibleMetzler_neg (hh : ∀ j, 0 < h j) :
    IsIrreducibleMetzler (-chainHamiltonian J h) := by
  have hentry : ∀ T U, T ≠ U → (-chainHamiltonian J h) T U
      = ∑ j, if U = flipSite j T then h j else 0 := by
    intro T U hTU
    rw [Matrix.neg_apply, chainHamiltonian, Matrix.sub_apply, diagonal_apply_ne _ hTU, zero_sub,
      neg_neg, of_apply]
  have hnonneg : ∀ T U : Finset (Fin N), ∀ j,
      0 ≤ if U = flipSite j T then h j else 0 := by
    intro T U j
    split_ifs
    exacts [(hh j).le, le_rfl]
  have hstep : ∀ (T : Finset (Fin N)) (j : Fin N),
      T ≠ flipSite j T ∧ 0 < (-chainHamiltonian J h) T (flipSite j T) := by
    intro T j
    have hne : T ≠ flipSite j T := by
      intro e
      have := congrArg (fun A => j ∈ A) e
      simp [mem_flipSite] at this
    refine ⟨hne, ?_⟩
    rw [hentry _ _ hne]
    refine lt_of_lt_of_le (hh j) (le_trans (le_of_eq ?_)
      (single_le_sum (fun i _ => hnonneg T _ i) (mem_univ j)))
    rw [ite_eq_left rfl]
  set r : Finset (Fin N) → Finset (Fin N) → Prop :=
    fun a b => a ≠ b ∧ 0 < (-chainHamiltonian J h) a b
  have hdown : ∀ T : Finset (Fin N), Relation.ReflTransGen r T ∅ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact .refl
    | insert j T hj ih =>
      have hflip : flipSite j (insert j T) = T := by
        rw [flipSite, ite_eq_left (mem_insert_self _ _), erase_insert hj]
      have h1 := hstep (insert j T) j
      rw [hflip] at h1
      exact .head h1 ih
  have hup : ∀ T : Finset (Fin N), Relation.ReflTransGen r ∅ T := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact .refl
    | insert j T hj ih =>
      have hflip : flipSite j T = insert j T := by rw [flipSite, ite_eq_right hj]
      have h1 := hstep T j
      rw [hflip] at h1
      exact .tail ih h1
  refine ⟨fun T U hTU => ?_, fun T U => (hdown T).trans (hup U)⟩
  rw [hentry _ _ hTU]
  exact sum_nonneg fun j _ => hnonneg T U j

/-- **The ground state is positive and unique** if every field is positive. -/
theorem exists_pos_groundState (J : Fin N → ℝ) (hh : ∀ j, 0 < h j) :
    ∃ φ : Finset (Fin N) → ℝ, (∀ T, 0 < φ T) ∧ IsChainGroundState J h φ
      ∧ ∀ ψ, IsChainGroundState J h ψ → ∃ c : ℝ, ψ = c • φ := by
  obtain ⟨E, v, hv, hMv, -, huniq⟩ := exists_pos_eigenvector_smallest
    (isSymm_chainHamiltonian (J := J) (h := h)) (isIrreducibleMetzler_neg hh)
  have hv0 : v ≠ 0 := fun e => (hv ∅).ne' (congrFun e ∅)
  obtain ⟨w, hw0, hw⟩ := exists_eigenvector_lowestEigenvalue
    (isSymm_chainHamiltonian (J := J) (h := h))
  have hEle : lowestEigenvalue (chainHamiltonian J h) ≤ E :=
    lowestEigenvalue_le_of_mulVec isSymm_chainHamiltonian hv0 hMv
  -- the lowest eigenvalue has an eigenvector, which is not orthogonal to the positive one
  have hE : E = chainGroundEnergy J h := by
    have horth : w ⬝ᵥ v ≠ 0 → E = chainGroundEnergy J h := by
      intro h0
      have h1 : w ⬝ᵥ (chainHamiltonian J h *ᵥ v) = (chainHamiltonian J h *ᵥ w) ⬝ᵥ v := by
        rw [dotProduct_mulVec, ← mulVec_transpose, isSymm_chainHamiltonian.eq]
      rw [hMv, hw, dotProduct_smul, smul_dotProduct] at h1
      exact mul_right_cancel₀ h0 h1
    by_contra hne
    have habs : chainHamiltonian J h *ᵥ (fun T => |w T|)
        = chainGroundEnergy J h • fun T => |w T| := by
      -- the absolute value of a ground state has no larger energy
      set a : Finset (Fin N) → ℝ := fun T => |w T| with ha
      set M := chainHamiltonian J h - chainGroundEnergy J h • 1 with hM
      have hsemi : M.PosSemidef := by
        have hherm : M.IsHermitian :=
          (isHermitian_of_isSymm isSymm_chainHamiltonian).sub
            (isHermitian_one.smul (IsSelfAdjoint.all _))
        refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
        have := lowestEigenvalue_mul_dotProduct_le
          (isSymm_chainHamiltonian (J := J) (h := h)) x
        rw [star_trivial, hM, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
          dotProduct_smul, smul_eq_mul, chainGroundEnergy]
        linarith
      have hMw : M *ᵥ w = 0 := by
        rw [hM, sub_mulVec, smul_mulVec, one_mulVec, hw, chainGroundEnergy, sub_self]
      have hle : a ⬝ᵥ (M *ᵥ a) ≤ w ⬝ᵥ (M *ᵥ w) := by
        have hoff : ∀ x y, x ≠ y → M x y ≤ 0 := by
          intro x y hxy
          have := (isIrreducibleMetzler_neg (J := J) hh).offDiag_nonneg x y hxy
          rw [Matrix.neg_apply] at this
          rw [hM, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hxy, smul_zero, sub_zero]
          linarith
        simp only [dotProduct, mulVec, mul_sum]
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        by_cases hxy : x = y
        · subst hxy
          simp only [ha]
          rw [mul_left_comm, abs_mul_abs_self, mul_left_comm (w x)]
        · have h1 : w x * w y ≤ a x * a y := by
            rw [ha]
            exact (le_abs_self _).trans (abs_mul _ _).le
          have h2 := mul_le_mul_of_nonpos_left h1 (hoff x y hxy)
          linear_combination h2
      have h0 : a ⬝ᵥ (M *ᵥ a) = 0 := by
        refine le_antisymm (hle.trans_eq (by rw [hMw, dotProduct_zero])) ?_
        have := hsemi.dotProduct_mulVec_nonneg a
        rwa [star_trivial] at this
      have := hsemi.dotProduct_mulVec_zero_iff.mp (by rwa [star_trivial])
      rwa [hM, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this
    have hav : (fun T => |w T|) ⬝ᵥ v ≠ 0 := by
      obtain ⟨T, hT⟩ := Function.ne_iff.mp hw0
      refine (lt_of_lt_of_le (mul_pos (abs_pos.mpr hT) (hv T))
        (single_le_sum (f := fun T => |w T| * v T)
          (fun U _ => mul_nonneg (abs_nonneg _) (hv U).le) (mem_univ T))).ne'
    have h1 : (fun T => |w T|) ⬝ᵥ (chainHamiltonian J h *ᵥ v)
        = (chainHamiltonian J h *ᵥ fun T => |w T|) ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, isSymm_chainHamiltonian.eq]
    rw [hMv, habs, dotProduct_smul, smul_dotProduct] at h1
    exact hne (mul_right_cancel₀ hav h1)
  refine ⟨v, hv, ⟨hv0, hE ▸ hMv⟩, fun ψ hψ => ?_⟩
  obtain ⟨c, hc⟩ := huniq (fun T => (ψ T : ℂ)) (by
    funext T
    have := congrArg (fun x : ℝ => (x : ℂ)) (congrFun hψ.eigen T)
    rw [hE]
    simpa [mulVec, dotProduct] using this)
  refine ⟨c.re, funext fun T => ?_⟩
  have := congrArg Complex.re (congrFun hc T)
  simpa using this

/-- Reversing all spins commutes with the Hamiltonian. -/
theorem chainHamiltonian_mulVec_comp_compl (g : Finset (Fin N) → ℝ) :
    chainHamiltonian J h *ᵥ (fun T => g Tᶜ) = fun T => (chainHamiltonian J h *ᵥ g) Tᶜ := by
  funext T
  have hflip : ∀ j, (flipSite j T)ᶜ = flipSite j Tᶜ := by
    intro j
    ext i
    simp only [mem_compl, mem_flipSite]
    split_ifs <;> simp
  have hbond : bondEnergy J Tᶜ = bondEnergy J T := by
    simp only [bondEnergy, rowSpin_compl, neg_mul_neg]
  simp only [chainHamiltonian_mulVec, hbond, hflip]

/-- **The ground state is invariant under the reversal of all spins**: there is no spontaneous
magnetization in a finite chain with positive fields. -/
theorem IsChainGroundState.compl (hh : ∀ j, 0 < h j) {φ : Finset (Fin N) → ℝ}
    (hφ : IsChainGroundState J h φ) (T : Finset (Fin N)) : φ Tᶜ = φ T := by
  obtain ⟨v, hv, hvg, huniq⟩ := exists_pos_groundState J hh
  obtain ⟨c, hc⟩ := huniq φ hφ
  have hψ : IsChainGroundState J h (fun T => v Tᶜ) := by
    refine ⟨fun e => (hv ∅ᶜ).ne' (congrFun e ∅), ?_⟩
    rw [chainHamiltonian_mulVec_comp_compl, hvg.eigen]
    funext T
    simp only [Pi.smul_apply]
  obtain ⟨d, hd⟩ := huniq _ hψ
  -- `d v(T) = v(Tᶜ)` for all `T`, so `d² = 1` and `d > 0`
  have h1 : ∀ T, v Tᶜ = d * v T := fun T => congrFun hd T
  have h2 : d * d = 1 := by
    have h3 := h1 (∅ : Finset (Fin N))ᶜ
    rw [_root_.compl_compl, h1 ∅, ← mul_assoc] at h3
    exact mul_right_cancel₀ (hv ∅).ne' (h3.symm.trans (one_mul _).symm)
  have h4 : 0 < d := by
    have := hv (∅ : Finset (Fin N))ᶜ
    rw [h1] at this
    exact pos_of_mul_pos_left this (hv ∅).le
  have h5 : d = 1 := by
    rcases mul_self_eq_one_iff.mp h2 with h | h
    · exact h
    · linarith
  rw [hc, Pi.smul_apply, Pi.smul_apply, h1, h5, one_mul]

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
