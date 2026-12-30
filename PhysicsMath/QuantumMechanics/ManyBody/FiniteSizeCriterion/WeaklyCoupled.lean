module

public import PhysicsMath.Mathematics.HermitianLevels
public import PhysicsMath.QuantumMechanics.ManyBody.FiniteSizeCriterion.Criterion

/-!
# Chains of weakly coupled units

Let the term `D` of one unit have a simple lowest eigenvalue `0` and all others at least `Δ > 0`,
let the units have `d ≥ 2` states, and let the two bond terms have norms of at most `v`. Comparing
the rings of `2` and `4` units with uncoupled units gives the assumption of the finite size
criterion with `L₀ = 1` and `u = 16 β v + 8 (d-1) e^(-β Δ)`. Hence:

**If `v ≤ Δ / (3200 log (1600 (d-1)))`, every ring of `2L ≥ 4` units has a unique ground state and
a gap of at least `Δ · log 19 / log (1600 (d-1))`.**

The constants are poor, but they do not depend on the length of the ring.

## Physical assumptions
None beyond the postulates of quantum mechanics. The Hamiltonian describes the system.

## Main results
- `ReflectionBonds.exists_isGroundStateWithGap_of_weak`: a gap whenever
  `16 β v + 8 (d-1) e^(-β Δ) ≤ 1/100`
- `ReflectionBonds.exists_isGroundStateWithGap_of_coupling_le`: **a gap for weak coupling**

## References
- T. Grover, *Extensions of the Haldane gap proof: higher dimensions, near degeneracy, fermions
  and tensor-network states*, arXiv:2611.07400 (2026)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyBody.ReflectionBonds

open Matrix Finset Real PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

/-- The mean value of a matrix in a vector is bounded by its norm. -/
private theorem abs_re_form_le {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ)
    (x : m → ℂ) : |(star x ⬝ᵥ (M *ᵥ x)).re| ≤ ‖M‖ * (star x ⬝ᵥ x).re := by
  set y := WithLp.toLp 2 x with hy
  have h1 : star x ⬝ᵥ (M *ᵥ x) = inner ℂ y (toEuclideanCLM (𝕜 := ℂ) M y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have h2 : (star x ⬝ᵥ x).re = ‖y‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [h1, h2, sq, ← mul_assoc, l2_opNorm_toEuclideanCLM M |>.symm]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((toEuclideanCLM (𝕜 := ℂ) M).le_opNorm y) (norm_nonneg _)

variable {ι K K' : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype K']
  (B : ReflectionBonds ι K K') {L : ℕ} [NeZero L] {β Δ v : ℝ}

/-- The Hamiltonian of uncoupled units. -/
noncomputable def freeHamiltonian (L : ℕ) [NeZero L] : Op fun _ : ZMod L => ι × ι :=
  ∑ j, onSite (Q := fun _ => ι × ι) j B.pairOnSite

omit [Fintype K] [Fintype K'] in
/-- The Hamiltonian of uncoupled units is Hermitian. -/
theorem isHermitian_freeHamiltonian : (B.freeHamiltonian L).IsHermitian := by
  rw [IsHermitian, freeHamiltonian, conjTranspose_sum]
  exact sum_congr rfl fun j _ => by
    rw [← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose,
      B.isHermitian_pairOnSite.eq]

/-- The bond terms of the ring of `2L` units change the mean energy by at most `2 L v`. -/
private theorem abs_re_form_sub_le (hA : ‖B.evenBond‖ ≤ v) (hC : ‖B.oddBond‖ ≤ v)
    (x : (ZMod L → ι × ι) → ℂ) :
    |(star x ⬝ᵥ (B.hamiltonian L *ᵥ x)).re - (star x ⬝ᵥ (B.freeHamiltonian L *ᵥ x)).re|
      ≤ 2 * L * v * (star x ⬝ᵥ x).re := by
  have hx : 0 ≤ (star x ⬝ᵥ x).re :=
    (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg x)).1
  have hsum : ∀ V : Matrix (ι × ι) (ι × ι) ℂ, ‖V‖ ≤ v →
      ∀ y : (ZMod L → ι × ι) → ℂ,
      |(star y ⬝ᵥ ((∑ j : ZMod L, onSite (Q := fun _ => ι × ι) j V) *ᵥ y)).re|
        ≤ L * v * (star y ⬝ᵥ y).re := by
    intro V hV y
    refine (abs_re_form_le _ y).trans (mul_le_mul_of_nonneg_right ?_
      (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg y)).1)
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun j _ => ?_).trans_eq (by rw [sum_const, card_univ, ZMod.card,
      nsmul_eq_mul])
    exact (NonUnitalStarAlgHom.norm_apply_le (onSite (Q := fun _ => ι × ι) j) V).trans hV
  have hodd : |(star x ⬝ᵥ ((∑ j : ZMod L, onSite (Q := fun _ => ι × ι) j B.oddBond).submatrix
      oddPairs oddPairs *ᵥ x)).re| ≤ L * v * (star x ⬝ᵥ x).re := by
    set y := x ∘ (oddPairs (ι := ι) (L := L)).symm with hy
    have hstar : star x ∘ (oddPairs (ι := ι) (L := L)).symm = star y := rfl
    have h1 := hsum _ hC y
    have hnorm : star y ⬝ᵥ y = star x ⬝ᵥ x := by
      rw [← hstar, hy, comp_equiv_dotProduct_comp_equiv]
    rw [submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct, ← hy, hstar, ← hnorm]
    exact h1
  have h := abs_add_le (star x ⬝ᵥ ((∑ j : ZMod L, onSite (Q := fun _ => ι × ι) j B.evenBond)
      *ᵥ x)).re (star x ⬝ᵥ ((∑ j : ZMod L, onSite (Q := fun _ => ι × ι) j B.oddBond).submatrix
        oddPairs oddPairs *ᵥ x)).re
  have e : (star x ⬝ᵥ (B.hamiltonian L *ᵥ x)).re - (star x ⬝ᵥ (B.freeHamiltonian L *ᵥ x)).re
      = -((star x ⬝ᵥ ((∑ j : ZMod L, onSite (Q := fun _ => ι × ι) j B.evenBond) *ᵥ x)).re
        + (star x ⬝ᵥ ((∑ j : ZMod L, onSite (Q := fun _ => ι × ι) j B.oddBond).submatrix
          oddPairs oddPairs *ᵥ x)).re) := by
    rw [hamiltonian, freeHamiltonian, sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub,
      Complex.sub_re, Complex.sub_re]
    ring
  rw [e, abs_neg]
  refine h.trans ((add_le_add (hsum _ hA x) hodd).trans_eq ?_)
  ring

omit [Fintype K] [Fintype K'] in
/-- The partition function of uncoupled units: `(∑ e^(-β d))^(2L)`, with the eigenvalues `d` of
`D`. -/
private theorem partitionFunction_free (β : ℝ) :
    partitionFunction (B.isHermitian_freeHamiltonian (L := L)).eigenvalues β
      = partitionFunction B.isHermitian_D.eigenvalues β ^ (2 * L) := by
  set d := B.isHermitian_D.eigenvalues with hd
  set W : Matrix ι ι ℂ := (B.isHermitian_D.eigenvectorUnitary : Matrix ι ι ℂ) with hW
  have hWu : W ∈ unitaryGroup ι ℂ := B.isHermitian_D.eigenvectorUnitary.2
  have hD : B.D = W * diagonal (fun i => (d i : ℂ)) * star W := by
    have h := B.isHermitian_D.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at h
  have hstar : ∀ X : Matrix ι ι ℂ, mirror B.U (star X) = star (mirror B.U X) := fun X => by
    have h : (star X).map (starRingEnd ℂ) = star (X.map (starRingEnd ℂ)) := by
      ext i j
      simp
    rw [mirror_apply, mirror_apply, h]
    simp only [star_mul, star_star, Matrix.mul_assoc]
  set W' : Matrix ι ι ℂ := mirror B.U W * (B.U : Matrix ι ι ℂ) with hW'
  have hWm : mirror B.U W ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, ← hstar, ← map_mul, mem_unitaryGroup_iff.1 hWu, map_one]
  have hW'u : W' ∈ unitaryGroup ι ℂ := mul_mem hWm B.U.2
  have hdiag : (diagonal fun i => (d i : ℂ)).map (starRingEnd ℂ)
      = diagonal fun i => (d i : ℂ) := by
    rw [diagonal_map (map_zero _)]
    simp only [Complex.conj_ofReal]
  have hD' : mirror B.U B.D = W' * diagonal (fun i => (d i : ℂ)) * star W' := by
    conv_lhs => rw [hD]
    rw [map_mul, map_mul, hstar, mirror_apply (X := diagonal _), hdiag, hW']
    simp only [star_mul, Matrix.mul_assoc]
  have hkron : B.pairOnSite
      = (W ⊗ₖ W') * diagonal (fun p : ι × ι => ((d p.1 + d p.2 : ℝ) : ℂ))
        * star (W ⊗ₖ W') := by
    have h1 : diagonal (fun p : ι × ι => ((d p.1 + d p.2 : ℝ) : ℂ))
        = diagonal (fun i => (d i : ℂ)) ⊗ₖ 1 + 1 ⊗ₖ diagonal (fun i => (d i : ℂ)) := by
      rw [← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal, diagonal_add]
      simp only [mul_one, one_mul, Complex.ofReal_add]
    rw [h1, star_eq_conjTranspose, conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul]
    simp only [← mul_kronecker_mul, Matrix.mul_one, ← star_eq_conjTranspose]
    rw [mem_unitaryGroup_iff.1 hWu, mem_unitaryGroup_iff.1 hW'u, ← hD, ← hD', pairOnSite]
  have htr : (NormedSpace.exp ((-β : ℂ) • B.pairOnSite)).trace
      = ((partitionFunction d β ^ 2 : ℝ) : ℂ) := by
    have hU := kronecker_mem_unitary hWu hW'u
    rw [hkron, exp_conj_diagonal hU, trace_mul_cycle, Unitary.star_mul_self_of_mem hU, one_mul,
      trace_diagonal, partitionFunction, sq, sum_mul_sum, ← Fintype.sum_prod_type',
      Complex.ofReal_sum]
    exact sum_congr rfl fun p _ => by
      rw [← exp_add, mul_add]
  have hexp : NormedSpace.exp ((-β : ℂ) • B.freeHamiltonian L)
      = siteProduct fun _ : ZMod L => NormedSpace.exp ((-β : ℂ) • B.pairOnSite) := by
    rw [freeHamiltonian, smul_sum]
    simp only [← map_smul]
    exact exp_sum_onSite _
  have h := trace_exp_neg_smul (B.isHermitian_freeHamiltonian (L := L)) β
  rw [hexp, trace_siteProduct, prod_const, card_univ, ZMod.card, htr, ← Complex.ofReal_pow,
    ← pow_mul] at h
  exact (Complex.ofReal_injective h).symm

omit [Fintype K] [Fintype K'] in
/-- The partition function of `D` with the lowest eigenvalue `0` and the others at least `Δ`. -/
private theorem partitionFunction_D {ψ : ι → ℂ} (hD : IsGroundStateWithGap B.D 0 Δ ψ)
    (hΔ : 0 < Δ) (hβ : 0 ≤ β) :
    1 ≤ partitionFunction B.isHermitian_D.eigenvalues β
      ∧ partitionFunction B.isHermitian_D.eigenvalues β
        ≤ 1 + (Fintype.card ι - 1 : ℕ) * exp (-(β * Δ)) := by
  obtain ⟨i₀, h0, h⟩ := hD.exists_isolated B.isHermitian_D hΔ
  rw [partitionFunction, ← add_sum_erase univ _ (mem_univ i₀), h0, mul_zero, exp_zero]
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun i _ => (exp_pos _).le), add_le_add le_rfl ?_⟩
  refine (sum_le_card_nsmul _ _ (exp (-(β * Δ))) fun i hi => ?_).trans_eq ?_
  · rw [exp_le_exp, neg_mul, neg_le_neg_iff]
    have := h i (ne_of_mem_erase hi)
    rw [zero_add] at this
    exact mul_le_mul_of_nonneg_left this hβ
  · rw [card_erase_of_mem (mem_univ i₀), card_univ, nsmul_eq_mul]

/-- The partition function of the ring lies within `e^(∓2 L v β)` of that of uncoupled units. -/
private theorem partitionSum_bounds (hA : ‖B.evenBond‖ ≤ v) (hC : ‖B.oddBond‖ ≤ v)
    (hβ : 0 ≤ β) :
    exp (-(β * (2 * L * v))) * partitionFunction B.isHermitian_D.eigenvalues β ^ (2 * L)
        ≤ B.partitionSum β L
      ∧ B.partitionSum β L
        ≤ exp (β * (2 * L * v)) * partitionFunction B.isHermitian_D.eigenvalues β ^ (2 * L) := by
  have h := fun x => abs_le.1 (B.abs_re_form_sub_le (L := L) hA hC x)
  have h1 := sum_exp_eigenvalues_le (B.isHermitian_hamiltonian L) B.isHermitian_freeHamiltonian
    (c := 2 * L * v) hβ fun x => by linarith [(h x).2]
  have h2 := sum_exp_eigenvalues_le B.isHermitian_freeHamiltonian (B.isHermitian_hamiltonian L)
    (c := 2 * L * v) hβ fun x => by linarith [(h x).1]
  rw [← B.partitionFunction_free (L := L), B.partitionSum_eq]
  refine ⟨?_, h2⟩
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact h1

/-- **A gap for weakly coupled units**: if `16 β v + 8 (d-1) e^(-β Δ) ≤ u ≤ 1/100`, every ring of
`2L ≥ 4` units has a ground state with a gap of at least `β⁻¹ log ((1-5u)/(5u))`. -/
theorem exists_isGroundStateWithGap_of_weak {ψ : ι → ℂ} (hD : IsGroundStateWithGap B.D 0 Δ ψ)
    (hΔ : 0 < Δ) (hd : 1 < Fintype.card ι) (hA : ‖B.evenBond‖ ≤ v) (hC : ‖B.oddBond‖ ≤ v)
    (hβ : 0 < β) {u : ℝ}
    (hu : 16 * β * v + 8 * (Fintype.card ι - 1 : ℕ) * exp (-(β * Δ)) ≤ u) (hu1 : u ≤ 1 / 100)
    (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ∃ E₀ Ψ, IsGroundStateWithGap (B.hamiltonian L) E₀ (β⁻¹ * log ((1 - 5 * u) / (5 * u))) Ψ := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hv : 0 ≤ v := (norm_nonneg _).trans hA
  set q : ℝ := (Fintype.card ι - 1 : ℕ) * exp (-(β * Δ)) with hq
  have hq0 : 0 < q := mul_pos (Nat.cast_pos.2 (by omega)) (exp_pos _)
  set a : ℝ := 16 * β * v with ha
  have ha0 : 0 ≤ a := by positivity
  have hau : a + 8 * q ≤ u := by
    rw [hq, ← mul_assoc]
    exact hu
  set z := partitionFunction B.isHermitian_D.eigenvalues β with hz
  have hz1 := (B.partitionFunction_D hD hΔ hβ.le).1
  have hzq : z ≤ 1 + q := (B.partitionFunction_D hD hΔ hβ.le).2
  have hz2 : 1 ≤ partitionFunction B.isHermitian_D.eigenvalues (2 * β) :=
    (B.partitionFunction_D hD hΔ (by positivity)).1
  have hz0 : 0 ≤ z := zero_le_one.trans hz1
  have b1 := B.partitionSum_bounds (L := 1) hA hC hβ.le
  have b2 := B.partitionSum_bounds (L := 2) hA hC hβ.le
  have b3 := B.partitionSum_bounds (L := 2) hA hC (show (0 : ℝ) ≤ 2 * β by positivity)
  have hexp : ∀ x : ℝ, x ≤ a → 1 - u ≤ exp (-x) := fun x hx => by
    have := add_one_le_exp (-x)
    linarith
  refine B.exists_isGroundStateWithGap hβ (by linarith) hu1 le_rfl ?_ ?_ L (by omega)
  · rw [mul_one]
    have h1 : B.partitionSum β 1 ^ 2 ≤ (exp (β * (2 * v)) * z ^ 2) ^ 2 := by
      refine pow_le_pow_left₀ (B.partitionSum_pos β le_rfl).le ?_ 2
      simpa only [Nat.cast_one, mul_one, ← hz] using b1.2
    refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (le_trans ?_ b2.1)
    have h2 := hexp (β * (8 * v)) (by rw [ha]; nlinarith [mul_nonneg hβ.le hv])
    calc (1 - u) * (exp (β * (2 * v)) * z ^ 2) ^ 2
        ≤ exp (-(β * (8 * v))) * (exp (β * (2 * v)) * z ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = exp (-(β * (2 * (2 : ℕ) * v))) * z ^ (2 * 2) := by
          rw [mul_pow, ← mul_assoc, ← exp_natCast_mul, ← exp_add, ← pow_mul]
          congr 2
          push_cast
          ring
  · rw [mul_one]
    have h1 : B.partitionSum β 2 ^ 2 ≤ (exp (β * (4 * v)) * z ^ 4) ^ 2 := by
      refine pow_le_pow_left₀ (B.partitionSum_pos β one_le_two).le ?_ 2
      refine b2.2.trans_eq ?_
      congr 2
      push_cast
      ring
    refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (le_trans ?_ b3.1)
    -- `(1 - 8q) z^8 ≤ 1`
    have h8 : (1 - 8 * q) * z ^ 8 ≤ 1 := by
      have hb : 1 - 8 * q ≤ (1 - q) ^ 8 := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q by linarith) 8
        simpa only [Nat.cast_ofNat, mul_neg, ← sub_eq_add_neg] using this
      have hq1 : q ≤ 1 := by linarith
      calc (1 - 8 * q) * z ^ 8 ≤ (1 - q) ^ 8 * (1 + q) ^ 8 :=
            mul_le_mul hb (pow_le_pow_left₀ hz0 hzq 8) (pow_nonneg hz0 8)
              (pow_nonneg (by linarith) 8)
        _ = (1 - q ^ 2) ^ 8 := by rw [← mul_pow]; ring
        _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
    have h9 : (1 - u) * z ^ 8 ≤ exp (-a) := by
      have h10 : 1 - u ≤ (1 - a) * (1 - 8 * q) := by nlinarith [mul_nonneg ha0 hq0.le]
      have h11 : 1 - a ≤ exp (-a) := by
        have := add_one_le_exp (-a)
        linarith
      calc (1 - u) * z ^ 8 ≤ (1 - a) * (1 - 8 * q) * z ^ 8 :=
            mul_le_mul_of_nonneg_right h10 (pow_nonneg hz0 8)
        _ = (1 - a) * ((1 - 8 * q) * z ^ 8) := mul_assoc _ _ _
        _ ≤ (1 - a) * 1 := mul_le_mul_of_nonneg_left h8 (by linarith)
        _ ≤ exp (-a) := by rwa [mul_one]
    calc (1 - u) * (exp (β * (4 * v)) * z ^ 4) ^ 2
        = exp (β * (8 * v)) * ((1 - u) * z ^ 8) := by
          rw [mul_pow, ← exp_natCast_mul, ← pow_mul, mul_left_comm]
          congr 2
          push_cast
          ring
      _ ≤ exp (β * (8 * v)) * exp (-a) := mul_le_mul_of_nonneg_left h9 (exp_pos _).le
      _ = exp (-(2 * β * (2 * (2 : ℕ) * v))) * 1 := by
          rw [mul_one, ← exp_add, ha]
          congr 1
          push_cast
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hz2) (exp_pos _).le

/-- **Weakly coupled units have a gap**: if the bond terms have norms of at most
`v ≤ Δ / (3200 log (1600 (d-1)))`, every ring of `2L ≥ 4` units has a unique ground state and a gap
of at least `Δ log 19 / log (1600 (d-1))`. -/
theorem exists_isGroundStateWithGap_of_coupling_le {ψ : ι → ℂ}
    (hD : IsGroundStateWithGap B.D 0 Δ ψ) (hΔ : 0 < Δ) (hd : 1 < Fintype.card ι)
    (hA : ‖B.evenBond‖ ≤ v) (hC : ‖B.oddBond‖ ≤ v)
    (hv : v ≤ Δ / (3200 * log (1600 * (Fintype.card ι - 1 : ℕ))))
    (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ∃ E₀ Ψ, IsGroundStateWithGap (B.hamiltonian L) E₀
      (Δ * log 19 / log (1600 * (Fintype.card ι - 1 : ℕ))) Ψ := by
  set n : ℝ := ((Fintype.card ι - 1 : ℕ) : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast (show 1 ≤ Fintype.card ι - 1 by omega)
  set l := log (1600 * n) with hl
  have hl0 : 0 < l := log_pos (by linarith)
  have hexp : exp (-(l / Δ * Δ)) = (1600 * n)⁻¹ := by
    rw [div_mul_cancel₀ _ hΔ.ne', exp_neg, hl, exp_log (by positivity)]
  have hu : 16 * (l / Δ) * v + 8 * n * exp (-(l / Δ * Δ)) ≤ 1 / 100 := by
    have h1 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 16 * (l / Δ) by positivity)
    have h2 : 16 * (l / Δ) * (Δ / (3200 * l)) = 1 / 200 := by
      field_simp
      ring
    have h3 : 8 * n * (1600 * n)⁻¹ = 1 / 200 := by
      field_simp
      ring
    rw [hexp, h3]
    linarith
  have h := B.exists_isGroundStateWithGap_of_weak hD hΔ hd hA hC (div_pos hl0 hΔ) hu le_rfl L hL
  have e : (l / Δ)⁻¹ * log ((1 - 5 * (1 / 100)) / (5 * (1 / 100))) = Δ * log 19 / l := by
    rw [show ((1 : ℝ) - 5 * (1 / 100)) / (5 * (1 / 100)) = 19 by norm_num, inv_div,
      div_mul_eq_mul_div]
  rwa [e] at h

end PhysicsMath.QuantumMechanics.ManyBody.ReflectionBonds
