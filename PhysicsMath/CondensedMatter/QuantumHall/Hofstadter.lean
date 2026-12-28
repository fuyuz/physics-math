module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PhysicsMath.CondensedMatter.ChernInsulators.HallConductance
public import PhysicsMath.Mathematics.ChernTwisted
public import PhysicsMath.Mathematics.SpectralProjectionConj

/-!
# Electrons on a square lattice in a magnetic field

Tight binding with the flux `p/n` of a flux quantum through every plaquette. Bloch waves of the
magnetic unit cell of `n` sites reduce the lattice problem to the `n × n` **Harper matrix**
`H(θ, k)`. Its translation symmetry `k ↦ k + 2πp/n` gives the Diophantine equation of Thouless,
Kohmoto, Nightingale and den Nijs for the Hall conductance in a gap.

## Physical assumptions
Non-interacting electrons hopping between nearest neighbours of a square lattice with the
amplitudes `t_x`, `t_y`, the Peierls phases of a uniform field (Landau gauge), no spin, no
disorder. The Fermi energy `μ` lies in a gap: that the Harper matrix has none at `μ` is a
hypothesis.

## Main results
- `harper_shift`: the translation `k ↦ k + 2π/n` is a unitary conjugation
- `exists_tknn`: **`σ = -(e²/h) C` with an integer `C` such that `n ∣ p C + r`**, `r` the number of
  filled bands
- `tknn_ne_zero`: hence `C ≠ 0` if `n` does not divide `r`

That `harper` describes the lattice, and an example with a gap, are in `HofstadterLattice.lean`.

## Not covered
Where the gaps of the Harper matrix are for general flux, irrational flux (the Cantor spectrum),
and which solution of the Diophantine equation is realised.

## References
- D. R. Hofstadter, Phys. Rev. B **14**, 2239 (1976)
- J. Zak, Phys. Rev. **134**, A1602 (1964)
- D. J. Thouless, M. Kohmoto, M. P. Nightingale, M. den Nijs, Phys. Rev. Lett. **49**, 405 (1982)
- I. Dana, J. E. Avron, J. Zak, J. Phys. C **18**, L679 (1985)
-/

@[expose] public section

open Matrix Complex
open scoped Real ContDiff Fin.NatCast

namespace PhysicsMath.CondensedMatter.QuantumHall

open Mathematics ChernInsulators

variable {n : ℕ} [NeZero n]

/-! ### The Harper matrix -/

/-- The phase of the bond that ends at the site `j`: `e^{iθ}` on the bond that leaves the magnetic
unit cell. -/
noncomputable def bondPhase (θ : ℝ) (j : Fin n) : ℂ := if j = 0 then exp (I * θ) else 1

/-- The hopping to the next site, `(T v)_i = v_{i+1}` with `v_n = e^{iθ} v_0`. -/
noncomputable def hopMatrix (n : ℕ) [NeZero n] (θ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j => if j = i + 1 then bondPhase θ j else 0

/-- The potential `2 cos (k + 2πpj/n)` that the hopping in the second direction gives. -/
noncomputable def harperPotential (n p : ℕ) (k : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun j => ((2 * Real.cos (k + 2 * π * p * (j : ℕ) / n) : ℝ) : ℂ)

/-- The **Harper matrix** `t_x (T + T†) + t_y diag (2 cos (k + 2πpj/n))` at the momentum
`(θ, k)`, where `θ` is the Bloch phase of the magnetic unit cell. -/
noncomputable def harper (n : ℕ) [NeZero n] (p : ℕ) (tx ty : ℝ) (k : ℝ × ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (tx : ℂ) • (hopMatrix n k.1 + (hopMatrix n k.1)ᴴ) + (ty : ℂ) • harperPotential n p k.2

theorem hopMatrix_mul_apply (θ : ℝ) {o : Type*} (M : Matrix (Fin n) o ℂ) (i : Fin n) (l : o) :
    (hopMatrix n θ * M) i l = bondPhase θ (i + 1) * M (i + 1) l := by
  simp [hopMatrix, Matrix.mul_apply, ite_mul]

theorem mul_hopMatrix_apply (θ : ℝ) {o : Type*} (M : Matrix o (Fin n) ℂ) (i : o) (l : Fin n) :
    (M * hopMatrix n θ) i l = M i (l - 1) * bondPhase θ l := by
  have h : ∀ x : Fin n, (l = x + 1) = (x = l - 1) := fun x => by
    rw [eq_iff_iff, eq_sub_iff_add_eq, eq_comm]
  simp [hopMatrix, Matrix.mul_apply, mul_ite, h]

theorem conj_bondPhase_mul (θ : ℝ) (j : Fin n) :
    (starRingEnd ℂ) (bondPhase θ j) * bondPhase θ j = 1 := by
  unfold bondPhase
  split_ifs
  · rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  · simp

theorem conjTranspose_hopMatrix_mul (θ : ℝ) :
    (hopMatrix n θ)ᴴ * hopMatrix n θ = 1 := by
  ext i j
  rw [mul_hopMatrix_apply, conjTranspose_apply, hopMatrix, of_apply, Matrix.one_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp [conj_bondPhase_mul]
  · rw [ite_eq_right_iff.2, star_zero, zero_mul, ite_eq_right hij]
    intro h
    rw [sub_add_cancel] at h
    exact absurd h hij

theorem hopMatrix_pow_apply (θ : ℝ) (l : ℕ) (i j : Fin n) :
    (hopMatrix n θ ^ l) i j
      = if j = i + (l : Fin n) then ∏ a ∈ Finset.range l, bondPhase θ (i + (a : Fin n) + 1)
        else 0 := by
  induction l generalizing i with
  | zero => simp [Matrix.one_apply, eq_comm]
  | succ l ih =>
    have e : ∀ a : ℕ, i + 1 + (a : Fin n) = i + ((a + 1 : ℕ) : Fin n) := fun a => by
      rw [Nat.cast_add_one, add_assoc, add_comm 1]
    rw [pow_succ', hopMatrix_mul_apply, ih, e, mul_ite, mul_zero, Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero, e, mul_comm (bondPhase θ (i + 1))]

/-- Translating by the whole magnetic unit cell multiplies by the Bloch phase. -/
theorem hopMatrix_pow (θ : ℝ) : hopMatrix n θ ^ n = exp (I * θ) • 1 := by
  ext i j
  have hprod : (∏ a ∈ Finset.range n, bondPhase θ (i + (a : Fin n) + 1)) = exp (I * θ) := by
    rw [← Fin.prod_univ_eq_prod_range fun a => bondPhase θ (i + (a : Fin n) + 1)]
    simp only [Fin.cast_val_eq_self]
    exact (Equiv.prod_comp ((Equiv.addLeft i).trans (Equiv.addRight 1)) (bondPhase θ)).trans
      (by simp [bondPhase])
  rw [hopMatrix_pow_apply, hprod, Fin.natCast_self, add_zero, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

private theorem cos_val_add_one (p : ℕ) (k : ℝ) (i : Fin n) :
    Real.cos (k + 2 * π * p * ((i + 1 : Fin n) : ℕ) / n)
      = Real.cos (k + 2 * π * p / n + 2 * π * p * (i : ℕ) / n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h : ((i + 1 : Fin n) : ℕ) + n * (((i : ℕ) + 1) / n) = (i : ℕ) + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_div]
  have h' : (((i + 1 : Fin n) : ℕ) : ℝ) = (i : ℕ) + 1 - n * (((i : ℕ) + 1) / n : ℕ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [← Real.cos_add_nat_mul_two_pi (k + 2 * π * p * ((i + 1 : Fin n) : ℕ) / n)
    (p * (((i : ℕ) + 1) / n)), h']
  congr 1
  generalize ((i : ℕ) + 1) / n = c
  push_cast
  field_simp
  ring

/-- **The symmetry of the Harper matrix**: one hop shifts `k` by `2πp/n`. -/
theorem hopMatrix_mul_potential (p : ℕ) (θ k : ℝ) :
    hopMatrix n θ * harperPotential n p k
      = harperPotential n p (k + 2 * π * p / n) * hopMatrix n θ := by
  ext i j
  rw [hopMatrix_mul_apply, harperPotential, harperPotential, diagonal_mul, diagonal_apply,
    hopMatrix, of_apply]
  rcases eq_or_ne j (i + 1) with rfl | h
  · rw [ite_eq_left rfl, ite_eq_left rfl, cos_val_add_one, mul_comm]
  · rw [ite_eq_right h.symm, ite_eq_right h, mul_zero, mul_zero]

theorem hopMatrix_pow_mul_potential (p m : ℕ) (θ k : ℝ) :
    hopMatrix n θ ^ m * harperPotential n p k
      = harperPotential n p (k + m * (2 * π * p / n)) * hopMatrix n θ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hopMatrix_mul_potential,
      Matrix.mul_assoc]
    have e : k + m * (2 * π * p / n) + 2 * π * p / n = k + (m + 1 : ℕ) * (2 * π * p / n) := by
      push_cast
      ring
    rw [e]

omit [NeZero n] in
theorem harperPotential_add_int (p : ℕ) (k : ℝ) (l : ℤ) :
    harperPotential n p (k + l * (2 * π)) = harperPotential n p k := by
  unfold harperPotential
  congr 1
  funext j
  rw [add_right_comm, Real.cos_add_int_mul_two_pi]

/-- If `p m ≡ 1 (mod n)`, then `m` hops shift `k` by `2π/n`. -/
theorem harper_shift {p m : ℕ} {l : ℤ} (h : (p : ℤ) * m = 1 + n * l) (tx ty x y : ℝ) :
    harper n p tx ty (x, y + 2 * π / n)
      = hopMatrix n x ^ m * harper n p tx ty (x, y) * (hopMatrix n x ^ m)ᴴ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  set T := hopMatrix n x with hT
  have hu : T ∈ unitaryGroup (Fin n) ℂ :=
    mem_unitaryGroup_iff'.2 (conjTranspose_hopMatrix_mul x)
  have hum : (T ^ m) * (T ^ m)ᴴ = 1 := mem_unitaryGroup_iff.1 (pow_mem hu m)
  have h1 : T ^ m * T = T * T ^ m := (pow_succ T m).symm.trans (pow_succ' T m)
  have h2 : T ^ m * Tᴴ = Tᴴ * T ^ m := by
    have ha : Tᴴ * T = 1 := conjTranspose_hopMatrix_mul x
    have hb : T * Tᴴ = 1 := mem_unitaryGroup_iff.1 hu
    calc T ^ m * Tᴴ = Tᴴ * T * (T ^ m * Tᴴ) := by rw [ha, Matrix.one_mul]
      _ = Tᴴ * (T * T ^ m) * Tᴴ := by simp only [Matrix.mul_assoc]
      _ = Tᴴ * T ^ m := by
        rw [← h1]
        simp only [Matrix.mul_assoc, hb, Matrix.mul_one]
  have h3 : T ^ m * harperPotential n p y
      = harperPotential n p (y + 2 * π / n) * T ^ m := by
    have e : y + m * (2 * π * p / n) = y + 2 * π / n + l * (2 * π) := by
      have h' : (p : ℝ) * m = 1 + n * l := by exact_mod_cast h
      field_simp
      linear_combination (2 * π) * h'
    rw [hT, hopMatrix_pow_mul_potential, e, harperPotential_add_int]
  have key : T ^ m * harper n p tx ty (x, y) = harper n p tx ty (x, y + 2 * π / n) * T ^ m := by
    simp only [harper, ← hT, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      h1, h2, h3]
  rw [key, Matrix.mul_assoc, hum, Matrix.mul_one]

theorem isHermitian_harper (p : ℕ) (tx ty : ℝ) (k : ℝ × ℝ) :
    (harper n p tx ty k).IsHermitian := by
  have h1 : (harperPotential n p k.2).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun j => conj_ofReal _)
  have h2 : ∀ (t : ℝ) (M : Matrix (Fin n) (Fin n) ℂ), M.IsHermitian →
      ((t : ℂ) • M).IsHermitian := fun t M hM => by
    change (_ • M)ᴴ = _
    rw [conjTranspose_smul, hM.eq, star_def, conj_ofReal]
  exact (h2 _ _ (isHermitian_add_transpose_self _)).add (h2 _ _ h1)

theorem smooth_hopMatrix (k : ℝ × ℝ) :
    SmoothMatrixAt 2 (fun k : ℝ × ℝ => hopMatrix n k.1) k := by
  intro i j
  simp only [hopMatrix, of_apply, bondPhase]
  split_ifs
  · exact (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp k contDiffAt_fst)).cexp
  · exact contDiffAt_const
  · exact contDiffAt_const

theorem smooth_harper (p : ℕ) (tx ty : ℝ) (k : ℝ × ℝ) :
    SmoothMatrixAt 2 (harper n p tx ty) k := by
  have h1 : SmoothMatrixAt 2 (fun k : ℝ × ℝ => harperPotential n p k.2) k := by
    intro i j
    simp only [harperPotential, diagonal_apply]
    split_ifs
    · exact ofRealCLM.contDiff.contDiffAt.comp k (contDiffAt_const.mul
        (Real.contDiff_cos.contDiffAt.comp k (contDiffAt_snd.add contDiffAt_const)))
    · exact contDiffAt_const
  intro i j
  exact (contDiffAt_const.mul ((smooth_hopMatrix k i j).add
    ((smooth_hopMatrix k).conjTranspose i j))).add (contDiffAt_const.mul (h1 i j))

theorem hopMatrix_add_two_pi (θ : ℝ) : hopMatrix n (θ + 2 * π) = hopMatrix n θ := by
  have h : ∀ j : Fin n, bondPhase (θ + 2 * π) j = bondPhase θ j := by
    intro j
    have e : I * ((θ + 2 * π : ℝ) : ℂ) = I * θ + 2 * π * I := by
      push_cast
      ring
    rw [bondPhase, bondPhase, e, exp_periodic]
  ext i j
  simp only [hopMatrix, of_apply, h]

/-! ### The Hall conductance -/

/-- A gap of the Harper matrix at `μ` makes it a gapped Bloch Hamiltonian. -/
theorem isGappedHamiltonian_harper {p : ℕ} {tx ty μ : ℝ}
    (gap : ∀ k, (harper n p tx ty k - (μ : ℂ) • 1).det ≠ 0) :
    IsGappedHamiltonian (harper n p tx ty) μ where
  smooth := smooth_harper p tx ty
  isHermitian := isHermitian_harper p tx ty
  periodic_fst k := by
    simp only [harper, Prod.fst_add, Prod.snd_add, add_zero, hopMatrix_add_two_pi]
  periodic_snd k := by
    have h := harperPotential_add_int (n := n) p k.2 1
    rw [Int.cast_one, one_mul] at h
    simp only [harper, Prod.fst_add, Prod.snd_add, add_zero, h]
  gap := gap

theorem trace_filledBand {m : Type*} [Fintype m] [DecidableEq m] {H : ℝ × ℝ → Matrix m m ℂ}
    {μ : ℝ} (hH : IsGappedHamiltonian H μ) (k : ℝ × ℝ) :
    (hH.filledBand k).trace = (hH.filled k).card := by
  have h := hH.isEigenbasis k
  rw [h.proj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h.unitary, Matrix.one_mul,
    trace_diagonal, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **The Diophantine equation of Thouless, Kohmoto, Nightingale and den Nijs.** For flux `p/n`
with `p`, `n` coprime and `r` filled bands, the Hall conductance is `σ = -(e²/h) C` with an integer
`C` such that `p C + r` is divisible by `n`. -/
theorem exists_tknn {p : ℕ} (hpn : p.Coprime n) {tx ty μ : ℝ}
    (gap : ∀ k, (harper n p tx ty k - (μ : ℂ) • 1).det ≠ 0) (e ħ : ℝ) {r : ℕ}
    (hr : ((isGappedHamiltonian_harper gap).filled 0).card = r) :
    let hH := isGappedHamiltonian_harper gap
    ∃ C : ℤ, hallConductivity e ħ (harper n p tx ty) hH.eigenvectors hH.energies hH.filled
        = -(e ^ 2 / (2 * π * ħ) : ℝ) * C ∧ (n : ℤ) ∣ p * C + r := by
  intro hH
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have htr : (hH.filledBand 0).trace = r := by rw [trace_filledBand, hr]
  -- `p m ≡ 1 (mod n)`
  obtain ⟨m, l, hm⟩ : ∃ (m : ℕ) (l : ℤ), (p : ℤ) * m = 1 + n * l := by
    rcases eq_or_ne n 1 with h1 | h1
    · exact ⟨0, -1, by simp [h1]⟩
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hpn (show 1 < n by omega)
    have h : p * m = 1 + n * (p * m / n) := by rw [← hm, Nat.mod_add_div]
    exact ⟨m, (p * m / n : ℕ), by exact_mod_cast h⟩
  set U : ℝ → Matrix (Fin n) (Fin n) ℂ := fun x => hopMatrix n x ^ m with hU
  have hu : ∀ x, hopMatrix n x ∈ unitaryGroup (Fin n) ℂ := fun x =>
    mem_unitaryGroup_iff'.2 (conjTranspose_hopMatrix_mul x)
  have hUU : ∀ x, (U x)ᴴ * U x = 1 := fun x => mem_unitaryGroup_iff'.1 (pow_mem (hu x) m)
  have hUs : ∀ x, SmoothMatrixAt 2 U x := by
    intro x
    have h : ∀ j : ℕ, SmoothMatrixAt 2 (fun x => hopMatrix n x ^ j) x := by
      intro j
      induction j with
      | zero => simpa using smoothMatrixAt_const (1 : Matrix (Fin n) (Fin n) ℂ)
      | succ j ih =>
        have h1 : SmoothMatrixAt 2 (fun x => hopMatrix n x) x := fun i l =>
          (smooth_hopMatrix (x, 0) i l).comp x (contDiffAt_id.prodMk contDiffAt_const)
        simpa only [pow_succ] using ih.mul h1
    exact h m
  have hshift : ∀ x y, hH.filledBand (x, y + 2 * π / n)
      = U x * hH.filledBand (x, y) * (U x)ᴴ := by
    intro x y
    have he := harper_shift (n := n) hm tx ty x y
    have hB : (U x * harper n p tx ty (x, y) * (U x)ᴴ).IsHermitian :=
      by
        rw [← he]
        exact hH.isHermitian _
    have key : ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
        A = B → spectralProjection A hA μ = spectralProjection B hB μ := by
      rintro A _ hA hB rfl
      rfl
    exact (key _ _ (hH.isHermitian _) hB he).trans
      (spectralProjection_unitary_conj (hH.isHermitian _) (hUU x) hB μ)
  obtain ⟨s, hs⟩ := hH.isBand.toIsPeriodicIdempotent.exists_chernIntegral_eq_of_twisted hn0
    (m := (m : ℤ)) hUs hUU
    (fun x => by simp only [hU, hopMatrix_add_two_pi])
    (fun x => by
      rw [hU, ← pow_mul, mul_comm, pow_mul, hopMatrix_pow, smul_pow, one_pow,
        ← Complex.exp_natCast_mul]
      congr 2
      push_cast
      ring)
    hshift htr
  refine ⟨n * s - m * r, ?_, ⟨p * s - l * r, ?_⟩⟩
  · rw [hH.hallConductivity_eq, show chernNumber hH.filledBand = _ from hs]
    push_cast
    ring
  · linear_combination (-(r : ℤ)) * hm

omit [NeZero n] in
/-- **The Hall conductance in a gap does not vanish** if `n` does not divide the number of filled
bands. -/
theorem tknn_ne_zero {p r : ℕ} {C : ℤ} (h : (n : ℤ) ∣ p * C + r) (hr : ¬ n ∣ r) : C ≠ 0 := by
  rintro rfl
  rw [mul_zero, zero_add] at h
  exact hr (by exact_mod_cast h)

end PhysicsMath.CondensedMatter.QuantumHall
