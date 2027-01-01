module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import PhysicsMath.CondensedMatter.QuantumHall.Hofstadter

/-!
# The lattice behind the Harper matrix, and the flux `1/3`

Bloch waves of the magnetic unit cell reduce the tight-binding Hamiltonian in a magnetic field to
the Harper matrix. At flux `1/3` there is a gap with one filled band.

## Physical assumptions
Those of `Hofstadter.lean`.

## Main results
- `latticeHamiltonian_blochWave`: Bloch waves reduce the lattice Hamiltonian to `harper`
- `magneticShift_comm`: the lattice magnetic translations commute up to the phase of one plaquette
- `exists_hofstadter_example`: at flux `1/3` with `t_x = t_y = 1` there is a gap with one filled
  band, and its Hall conductance is not zero

## References
- D. R. Hofstadter, *Energy levels and wave functions of Bloch electrons in rational and irrational
  magnetic fields*, Phys. Rev. B **14**, 2239 (1976)
- J. Zak, *Magnetic translation group*, Phys. Rev. **134**, A1602 (1964)
-/

@[expose] public section

open Matrix Complex
open scoped Real ContDiff Fin.NatCast

namespace PhysicsMath.CondensedMatter.QuantumHall

open Mathematics ChernInsulators

variable {n : ℕ} [NeZero n]

/-! ### The lattice -/

/-- The tight-binding Hamiltonian with `α` flux quanta per plaquette, in the Landau gauge. -/
noncomputable def latticeHamiltonian (tx ty α : ℝ) (ψ : ℤ × ℤ → ℂ) (s : ℤ × ℤ) : ℂ :=
  tx * (ψ (s.1 + 1, s.2) + ψ (s.1 - 1, s.2))
    + ty * (exp (2 * π * I * α * s.1) * ψ (s.1, s.2 + 1)
      + exp (-(2 * π * I * α * s.1)) * ψ (s.1, s.2 - 1))

/-- The **magnetic translation** by one site in the first direction. -/
noncomputable def magneticShiftX (α : ℝ) (ψ : ℤ × ℤ → ℂ) (s : ℤ × ℤ) : ℂ :=
  exp (2 * π * I * α * s.2) * ψ (s.1 + 1, s.2)

/-- The magnetic translation by one site in the second direction. -/
def magneticShiftY (ψ : ℤ × ℤ → ℂ) (s : ℤ × ℤ) : ℂ := ψ (s.1, s.2 + 1)

theorem latticeHamiltonian_magneticShiftX (tx ty α : ℝ) (ψ : ℤ × ℤ → ℂ) :
    latticeHamiltonian tx ty α (magneticShiftX α ψ)
      = magneticShiftX α (latticeHamiltonian tx ty α ψ) := by
  funext s
  have e1 : exp (2 * π * I * α * s.1) * exp (2 * π * I * α * (s.2 + 1 : ℤ))
      = exp (2 * π * I * α * s.2) * exp (2 * π * I * α * (s.1 + 1 : ℤ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : exp (-(2 * π * I * α * s.1)) * exp (2 * π * I * α * (s.2 - 1 : ℤ))
      = exp (2 * π * I * α * s.2) * exp (-(2 * π * I * α * (s.1 + 1 : ℤ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [latticeHamiltonian, magneticShiftX, sub_add_cancel, add_sub_cancel_right]
  linear_combination (ty : ℂ) * ψ (s.1 + 1, s.2 + 1) * e1
    + (ty : ℂ) * ψ (s.1 + 1, s.2 - 1) * e2

theorem latticeHamiltonian_magneticShiftY (tx ty α : ℝ) (ψ : ℤ × ℤ → ℂ) :
    latticeHamiltonian tx ty α (magneticShiftY ψ)
      = magneticShiftY (latticeHamiltonian tx ty α ψ) := by
  funext s
  simp only [latticeHamiltonian, magneticShiftY, sub_add_cancel, add_sub_cancel_right]

/-- **The magnetic translations commute up to the phase of the flux through one plaquette.** -/
theorem magneticShift_comm (α : ℝ) (ψ : ℤ × ℤ → ℂ) (s : ℤ × ℤ) :
    magneticShiftX α (magneticShiftY ψ) s
      = exp (-(2 * π * I * α)) * magneticShiftY (magneticShiftX α ψ) s := by
  simp only [magneticShiftX, magneticShiftY]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The Bloch wave with the momenta `(θ, k)` built from the amplitudes `v` in one magnetic unit
cell: `ψ(x, y) = e^{iky} e^{iθc} v_j` for `x = cn + j`. -/
noncomputable def blochWave (θ k : ℝ) (v : Fin n → ℂ) (s : ℤ × ℤ) : ℂ :=
  exp (I * k * s.2) * (exp (I * θ * (Int.divModEquiv n s.1).1) * v (Int.divModEquiv n s.1).2)

theorem blochWave_apply (θ k : ℝ) (v : Fin n → ℂ) (c y : ℤ) (j : Fin n) :
    blochWave θ k v ((Int.divModEquiv n).symm (c, j), y)
      = exp (I * k * y) * (exp (I * θ * c) * v j) := by
  rw [blochWave, Equiv.apply_symm_apply]

private theorem cell_add_one (c : ℤ) (j : Fin n) :
    (Int.divModEquiv n).symm (c, j) + 1
      = (Int.divModEquiv n).symm (c + if j + 1 = 0 then 1 else 0, j + 1) := by
  have h : ((j + 1 : Fin n) : ℕ) + n * (((j : ℕ) + 1) / n) = (j : ℕ) + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_div]
  have h0 : (((j : ℕ) + 1) / n : ℕ) = if j + 1 = 0 then 1 else 0 := by
    have hj := j.isLt
    split_ifs with h1
    · rw [h1, Fin.val_zero, zero_add] at h
      have : (j : ℕ) + 1 = n := by
        rcases Nat.lt_or_ge ((j : ℕ) + 1) n with h2 | h2
        · rw [Nat.div_eq_of_lt h2, mul_zero] at h
          omega
        · omega
      rw [this, Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne n))]
    · refine Nat.div_eq_of_lt (lt_of_le_of_ne hj fun h2 => h1 (Fin.ext ?_))
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Fin.val_zero]
      rw [h2]
      exact Nat.mod_self n
  have h' : (((j + 1 : Fin n) : ℕ) : ℤ) + n * (((j : ℕ) + 1) / n : ℕ) = (j : ℕ) + 1 := by
    exact_mod_cast h
  rw [h0, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h'
  simp only [Int.divModEquiv_symm_apply]
  linear_combination -h'

/-- **Bloch waves reduce the lattice Hamiltonian with flux `p/n` to the Harper matrix.** -/
theorem latticeHamiltonian_blochWave (p : ℕ) (tx ty θ k : ℝ) (v : Fin n → ℂ) :
    latticeHamiltonian tx ty (p / n) (blochWave θ k v)
      = blochWave θ k (harper n p tx ty (θ, k) *ᵥ v) := by
  funext ⟨x, y⟩
  obtain ⟨⟨c, j⟩, rfl⟩ := (Int.divModEquiv n).symm.surjective x
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  -- the neighbours in the first direction
  have hr : blochWave θ k v ((Int.divModEquiv n).symm (c, j) + 1, y)
      = exp (I * k * y) * (exp (I * θ * c) * (hopMatrix n θ *ᵥ v) j) := by
    have h : (hopMatrix n θ *ᵥ v) j = bondPhase θ (j + 1) * v (j + 1) := by
      simp [mulVec, dotProduct, hopMatrix, ite_mul]
    rw [cell_add_one, blochWave_apply, h, bondPhase]
    split_ifs
    · rw [Int.cast_add, Int.cast_one, mul_add, mul_one, Complex.exp_add]
      ring
    · rw [add_zero, one_mul]
  have hl : blochWave θ k v ((Int.divModEquiv n).symm (c, j) - 1, y)
      = exp (I * k * y) * (exp (I * θ * c) * ((hopMatrix n θ)ᴴ *ᵥ v) j) := by
    have h : ((hopMatrix n θ)ᴴ *ᵥ v) j
        = (starRingEnd ℂ) (bondPhase θ j) * v (j - 1) := by
      have e : ∀ l : Fin n, (j = l + 1) = (l = j - 1) := fun l => by
        rw [eq_iff_iff, eq_sub_iff_add_eq, eq_comm]
      simp [mulVec, dotProduct, hopMatrix, apply_ite, ite_mul, e]
    have e : (Int.divModEquiv n).symm (c, j) - 1
        = (Int.divModEquiv n).symm (c - if j = 0 then 1 else 0, j - 1) := by
      rw [sub_eq_iff_eq_add, cell_add_one]
      simp only [sub_add_cancel]
    rw [e, blochWave_apply, h, bondPhase]
    split_ifs
    · rw [Int.cast_sub, Int.cast_one, mul_sub, mul_one, sub_eq_add_neg, Complex.exp_add,
        ← Complex.exp_conj, map_mul, conj_I, conj_ofReal, neg_mul]
      ring
    · rw [sub_zero, map_one, one_mul]
  -- the neighbours in the second direction
  have hph : exp (2 * π * I * ((p / n : ℝ) : ℂ) * ((Int.divModEquiv n).symm (c, j) : ℤ))
      = exp (I * ((2 * π * p * (j : ℕ) / n : ℝ) : ℂ)) := by
    have e : 2 * π * I * ((p / n : ℝ) : ℂ) * ((Int.divModEquiv n).symm (c, j) : ℤ)
        = I * ((2 * π * p * (j : ℕ) / n : ℝ) : ℂ) + ((p : ℤ) * c : ℤ) * (2 * π * I) := by
      simp only [Int.divModEquiv_symm_apply]
      push_cast
      field_simp
      ring
    rw [e, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hpot : (harperPotential n p k *ᵥ v) j
      = (exp (I * ((2 * π * p * (j : ℕ) / n : ℝ) : ℂ)) * exp (I * k)
        + exp (-(I * ((2 * π * p * (j : ℕ) / n : ℝ) : ℂ))) * exp (-(I * k))) * v j := by
    rw [harperPotential, mulVec_diagonal, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [ofReal_mul, ofReal_cos, ofReal_ofNat, two_cos]
    congr 2 <;> push_cast <;> ring
  have hu : exp (I * k * ((y + 1 : ℤ) : ℂ)) = exp (I * k * y) * exp (I * k) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hd : exp (I * k * ((y - 1 : ℤ) : ℂ)) = exp (I * k * y) * exp (-(I * k)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  simp only [latticeHamiltonian, hr, hl, Complex.exp_neg (2 * π * I * _ * _), hph]
  simp only [blochWave_apply, harper, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hpot, hu, hd, ← Complex.exp_neg]
  ring

/-! ### The flux `1/3` -/

/-- The characteristic polynomial of the Harper matrix for flux `1/3` and `t_x = t_y = 1`. -/
theorem det_harper_three (μ : ℝ) (k : ℝ × ℝ) :
    (harper 3 1 1 1 k - (μ : ℂ) • 1).det
      = ((2 * Real.cos k.1 + 2 * Real.cos (3 * k.2) - μ ^ 3 + 6 * μ : ℝ) : ℂ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have c1 : Real.cos (k.2 + 2 * π / 3) = -(Real.cos k.2 / 2) - Real.sqrt 3 / 2 * Real.sin k.2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_add, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have c2 : Real.cos (k.2 + 4 * π / 3) = -(Real.cos k.2 / 2) + Real.sqrt 3 / 2 * Real.sin k.2 := by
    rw [show 4 * π / 3 = π / 3 + π by ring, ← add_assoc, Real.cos_add_pi, Real.cos_add,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have key : ∀ a b c t : ℝ, a + b + c = 0 → a * b + b * c + c * a = -3
      → a * b * c = 2 * Real.cos (3 * k.2)
      → (a - μ) * (b - μ) * (c - μ) - (a - μ) - (b - μ) - (c - μ) + 2 * Real.cos t
        = 2 * Real.cos t + 2 * Real.cos (3 * k.2) - μ ^ 3 + 6 * μ := by
    intro a b c t h1 h2 h4
    linear_combination (μ ^ 2 - 1) * h1 - μ * h2 + h4
  have hs := Real.sin_sq_add_cos_sq k.2
  have hk := key (2 * Real.cos k.2) (2 * Real.cos (k.2 + 2 * π / 3))
    (2 * Real.cos (k.2 + 4 * π / 3)) k.1 (by rw [c1, c2]; ring)
    (by rw [c1, c2]; linear_combination (-(Real.sin k.2) ^ 2) * h3 - 3 * hs)
    (by
      rw [c1, c2, Real.cos_three_mul]
      linear_combination (-2 * Real.cos k.2 * Real.sin k.2 ^ 2) * h3
        - 6 * Real.cos k.2 * hs)
  have he : exp (I * k.1) + exp (-(I * k.1)) = 2 * (Real.cos k.1 : ℂ) := by
    rw [ofReal_cos, two_cos]
    ring_nf
  have he1 : exp (I * k.1) * exp (-(I * k.1)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hc : (starRingEnd ℂ) (exp (I * k.1)) = exp (-(I * k.1)) := by
    rw [← Complex.exp_conj, map_mul, conj_I, conj_ofReal, neg_mul]
  have hT : hopMatrix 3 k.1 = !![0, 1, 0; 0, 0, 1; exp (I * k.1), 0, 0] := by
    ext i j
    have h1 : (1 : Fin 3) + 1 = 2 := by decide
    have h2 : (2 : Fin 3) + 1 = 0 := by decide
    fin_cases i <;> fin_cases j <;> simp [hopMatrix, bondPhase, h1, h2]
  have hV : harperPotential 3 1 k.2 = !![((2 * Real.cos k.2 : ℝ) : ℂ), 0, 0;
      0, ((2 * Real.cos (k.2 + 2 * π / 3) : ℝ) : ℂ), 0;
      0, 0, ((2 * Real.cos (k.2 + 4 * π / 3) : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [harperPotential]
    ring_nf
  rw [det_fin_three, harper, hT, hV]
  generalize 2 * Real.cos k.2 = a at hk ⊢
  generalize 2 * Real.cos (k.2 + 2 * π / 3) = b at hk ⊢
  generalize 2 * Real.cos (k.2 + 4 * π / 3) = d at hk ⊢
  generalize Real.cos (3 * k.2) = u at hk ⊢
  generalize Real.cos k.1 = t at hk he ⊢
  have hk' := congrArg (fun t : ℝ => (t : ℂ)) hk
  push_cast at hk' ⊢
  simp [hc]
  linear_combination hk' + he - ((b : ℂ) - μ) * he1

/-- The Harper matrix of flux `1/3` has a gap at `μ = -√2`. -/
theorem harper_three_gap (k : ℝ × ℝ) :
    (harper 3 1 1 1 k - ((-Real.sqrt 2 : ℝ) : ℂ) • 1).det ≠ 0 := by
  rw [det_harper_three, Ne, ofReal_eq_zero]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have e : (-Real.sqrt 2) ^ 3 = -(2 * Real.sqrt 2) := by
    linear_combination (-Real.sqrt 2) * h2
  have := Real.cos_le_one k.1
  have := Real.cos_le_one (3 * k.2)
  intro h
  rw [e] at h
  linarith

/-- At the Fermi energy `-√2` exactly one of the three bands of flux `1/3` is filled. -/
theorem card_filled_harper_three :
    ((isGappedHamiltonian_harper (p := 1) harper_three_gap).filled 0).card = 1 := by
  set hH := isGappedHamiltonian_harper (p := 1) harper_three_gap
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = -Real.sqrt 2 := ⟨_, rfl⟩
  have hμ0 : μ < 0 := hμ ▸ neg_neg_of_pos (by positivity)
  set A := harper 3 1 1 1 (0 : ℝ × ℝ) with hA
  have hAh : A.IsHermitian := isHermitian_harper 1 1 1 0
  set E := hH.energies 0 with hE
  have hEA : E = hAh.eigenvalues := rfl
  have hne : ∀ i, E i ≠ μ := fun i =>
    eigenvalues_ne_of_det_ne_zero hAh (hμ ▸ harper_three_gap 0) i
  set S := hH.filled 0 with hS
  have hmem : ∀ i, i ∈ S ↔ E i < μ := fun i => by simp [hS, IsGappedHamiltonian.filled, hE, hμ]
  -- the sign of `det (A - μ)`
  have hprod : (∏ i, (E i - μ)) < 0 := by
    have h1 : (A - (μ : ℂ) • 1).det = ((∏ i, (E i - μ) : ℝ) : ℂ) := by
      have h := congrArg (Polynomial.eval (μ : ℂ)) hAh.charpoly_eq
      rw [Matrix.eval_charpoly, Polynomial.eval_prod] at h
      have hn : A - (μ : ℂ) • 1 = -(scalar (Fin 3) (μ : ℂ) - A) := by
        rw [neg_sub, smul_one_eq_diagonal]
        rfl
      rw [hn, det_neg, h, hEA]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Fin.prod_univ_three,
        Fintype.card_fin, ofReal_mul, ofReal_sub, coe_algebraMap]
      ring
    rw [hA, det_harper_three, ofReal_inj] at h1
    rw [← h1]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    have e : μ ^ 3 = -(2 * Real.sqrt 2) := by
      rw [hμ]
      linear_combination (-Real.sqrt 2) * h2
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, Real.cos_zero, e]
    rw [hμ]
    linarith
  have htr : E 0 + E 1 + E 2 = 0 := by
    have h := hAh.trace_eq_sum_eigenvalues
    have h0 : A.trace = 0 := by
      have h3 := det_harper_three
      have hT : ∀ i : Fin 3, hopMatrix 3 0 i i = 0 := by
        intro i
        rw [hopMatrix, of_apply, ite_eq_right]
        revert i
        decide
      have c1 : Real.cos (2 * π / 3) = -(1 / 2) := by
        rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      have c2 : Real.cos (2 * π * 2 / 3) = -(1 / 2) := by
        rw [show 2 * π * 2 / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
      simp [hA, harper, Matrix.trace, Fin.sum_univ_three, harperPotential, hT, c1, c2,
        -ofReal_cos]
      norm_num
    rw [h0, Fin.sum_univ_three, ← hEA] at h
    have h' : ((E 0 + E 1 + E 2 : ℝ) : ℂ) = 0 := by
      rw [ofReal_add, ofReal_add]
      exact h.symm
    exact_mod_cast h'
  rw [Fin.prod_univ_three] at hprod
  have hlt : ∀ i, ¬E i < μ → 0 < E i - μ := fun i hi =>
    sub_pos.2 (lt_of_le_of_ne (not_lt.1 hi) (hne i).symm)
  have hS' : S = Finset.univ.filter fun i => E i < μ := by
    ext i
    simp [hmem]
  rw [hS', Finset.card_filter, Fin.sum_univ_three]
  by_cases h0 : E 0 < μ <;> by_cases h1 : E 1 < μ <;> by_cases h2 : E 2 < μ <;>
    simp only [h0, h1, h2, ite_true, ite_false]
  · linarith
  · exact absurd hprod (not_lt.2 (mul_pos (mul_pos_of_neg_of_neg (sub_neg.2 h0)
      (sub_neg.2 h1)) (hlt 2 h2)).le)
  · exact absurd hprod (not_lt.2 (mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (sub_neg.2 h0) (hlt 1 h1)) (sub_neg.2 h2)).le)
  · exact absurd hprod (not_lt.2 (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (hlt 0 h0) (sub_neg.2 h1)) (sub_neg.2 h2)).le)
  · exact absurd hprod (not_lt.2 (mul_pos (mul_pos (hlt 0 h0) (hlt 1 h1)) (hlt 2 h2)).le)

/-- **Flux `1/3` has a gap with exactly one filled band, and its Hall conductance is not zero.** -/
theorem exists_hofstadter_example (e ħ : ℝ) :
    let hH := isGappedHamiltonian_harper (p := 1) harper_three_gap
    (hH.filled 0).card = 1 ∧ ∃ C : ℤ, C ≠ 0 ∧ (3 : ℤ) ∣ C + 1
      ∧ hallConductivity e ħ (harper 3 1 1 1) hH.eigenvectors hH.energies hH.filled
        = -(e ^ 2 / (2 * π * ħ) : ℝ) * C := by
  intro hH
  have hcard : (hH.filled 0).card = 1 := card_filled_harper_three
  refine ⟨hcard, ?_⟩
  obtain ⟨C, h1, h2⟩ := exists_tknn (n := 3) (p := 1) (Nat.coprime_one_left 3)
    harper_three_gap e ħ hcard
  have h2 : (3 : ℤ) ∣ C + 1 := by simpa using h2
  exact ⟨C, fun h => by rw [h, zero_add] at h2; omega, h2, h1⟩

end PhysicsMath.CondensedMatter.QuantumHall
