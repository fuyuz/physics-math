module

public import PhysicsMath.CondensedMatter.Superconductivity.BCS.MeanField

/-!
# The diagonalization of the mean-field Hamiltonian

With `E_k = √(ξ_k² + |Δ|²)`, `u_k² = (1 + ξ_k/E_k)/2` and `|v_k|² = (1 - ξ_k/E_k)/2` there is a
unitary `U`, a product of one rotation per pair, with

`U* H_Δ U = |Δ|²/G + ∑ (ξ_k - E_k + E_k (n_{k↑} + n_{k↓}))`.

So in every pair of states the energies are `ξ_k - E_k`, `ξ_k`, `ξ_k` and `ξ_k + E_k`. The
operators `γ = U c U*` are those of **Bogoliubov** and Valatin,
`γ_{k↑} = u_k c_{k↑} - v_k c_{k↓}*`, `γ_{k↓} = u_k c_{k↓} + v_k c_{k↑}*`: they satisfy the
anticommutation relations of fermions, and `[H_Δ, γ*] = E_k γ*`. A fermionic excitation costs at
least `|Δ|`: the **energy gap**. The ground state is `U|0⟩ = ∏ (u_k + v_k b_k*) |0⟩`.

## Physical assumptions
Those of `MeanField.lean`: everything here is about the mean-field Hamiltonian `H_Δ`, not about the
exact pairing Hamiltonian.

## Main definitions
- `quasiEnergy`, `uCoeff`, `vCoeff`
- `bogoliubovUnitary ξ Δ`, `quasiOp ξ Δ m`, `levelEnergy ξ G Δ S`

## Main results
- `meanFieldHamiltonian_eq_conj_diagonal`: the diagonalization
- `quasiOp_up`, `quasiOp_down`: the Bogoliubov operators
- `quasiOp_anticomm`, `quasiOp_anticomm_star`, `commutator_meanFieldHamiltonian_quasiOp`
- `norm_le_quasiEnergy`: the energy gap
- `meanFieldHamiltonian_mulVec_groundState`, `levelEnergy_empty_le`
- `groundState_eq_prod`: the form `∏ (u + v b*) |0⟩` of Bardeen, Cooper and Schrieffer

## References
- J. Bardeen, L. N. Cooper, J. R. Schrieffer, *Theory of superconductivity*, Phys. Rev. **108**
  (1957) 1175
- M. Tinkham, *Introduction to Superconductivity*, ch. 3
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains
open scoped ComplexConjugate

namespace PhysicsMath.CondensedMatter.Superconductivity.BCS

variable {n : ℕ} {ξ : Fin n → ℝ} {G ε : ℝ} {Δ : ℂ}

/-! ### The coefficients -/

/-- The **quasiparticle energy** `E = √(ξ² + |Δ|²)`. -/
noncomputable def quasiEnergy (ε : ℝ) (Δ : ℂ) : ℝ := √(ε ^ 2 + ‖Δ‖ ^ 2)

/-- `u = √((1 + ξ/E)/2)`. -/
noncomputable def uCoeff (ε : ℝ) (Δ : ℂ) : ℝ := √((1 + ε / quasiEnergy ε Δ) / 2)

/-- The phase of `Δ`, and `1` for `Δ = 0`. -/
noncomputable def gapPhase (Δ : ℂ) : ℂ := if Δ = 0 then 1 else Δ / ‖Δ‖

/-- `v`, of absolute value `√((1 - ξ/E)/2)` and with the phase of `Δ`. -/
noncomputable def vCoeff (ε : ℝ) (Δ : ℂ) : ℂ :=
  gapPhase Δ * √((1 - ε / quasiEnergy ε Δ) / 2)

theorem quasiEnergy_nonneg (ε : ℝ) (Δ : ℂ) : 0 ≤ quasiEnergy ε Δ := Real.sqrt_nonneg _

/-- **The energy gap**: a fermionic excitation costs at least `|Δ|`. -/
theorem norm_le_quasiEnergy (ε : ℝ) (Δ : ℂ) : ‖Δ‖ ≤ quasiEnergy ε Δ :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ε))

theorem abs_le_quasiEnergy (ε : ℝ) (Δ : ℂ) : |ε| ≤ quasiEnergy ε Δ :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private theorem abs_div_quasiEnergy_le (ε : ℝ) (Δ : ℂ) : |ε / quasiEnergy ε Δ| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (quasiEnergy_nonneg ε Δ)]
  exact div_le_one_of_le₀ (abs_le_quasiEnergy ε Δ) (quasiEnergy_nonneg ε Δ)

theorem uCoeff_sq (ε : ℝ) (Δ : ℂ) : uCoeff ε Δ ^ 2 = (1 + ε / quasiEnergy ε Δ) / 2 := by
  have := (abs_le.1 (abs_div_quasiEnergy_le ε Δ)).1
  exact Real.sq_sqrt (by linarith)

theorem norm_gapPhase (Δ : ℂ) : ‖gapPhase Δ‖ = 1 := by
  rw [gapPhase]
  split_ifs with h
  · exact norm_one
  · rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

theorem gapPhase_mul_norm (Δ : ℂ) : gapPhase Δ * ‖Δ‖ = Δ := by
  rw [gapPhase]
  split_ifs with h
  · simp [h]
  · rw [div_mul_cancel₀]
    exact ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)

theorem normSq_vCoeff (ε : ℝ) (Δ : ℂ) :
    normSq (vCoeff ε Δ) = (1 - ε / quasiEnergy ε Δ) / 2 := by
  have := (abs_le.1 (abs_div_quasiEnergy_le ε Δ)).2
  rw [vCoeff, normSq_mul, normSq_eq_norm_sq (gapPhase Δ), norm_gapPhase, one_pow, one_mul,
    normSq_ofReal, Real.mul_self_sqrt (by linarith)]

theorem uCoeff_sq_add_normSq_vCoeff (ε : ℝ) (Δ : ℂ) :
    uCoeff ε Δ ^ 2 + normSq (vCoeff ε Δ) = 1 := by
  rw [uCoeff_sq, normSq_vCoeff]
  ring

/-- `r √((1 - ξ/E)/2) = (E - ξ) √((1 + ξ/E)/2)` for `E = √(ξ² + r²)`. -/
private theorem mul_sqrt_eq {r e E : ℝ} (hr : 0 ≤ r) (hE : E = √(e ^ 2 + r ^ 2)) :
    r * √((1 - e / E) / 2) = (E - e) * √((1 + e / E) / 2) := by
  have hle : |e| ≤ E := hE ▸ Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hsq : r ^ 2 = E ^ 2 - e ^ 2 := by
    rw [hE, Real.sq_sqrt (by positivity)]
    ring
  rcases ((abs_nonneg e).trans hle).eq_or_lt with h0 | h0
  · have he : e = 0 := abs_nonpos_iff.1 (h0 ▸ hle)
    have hr0 : r = 0 := by
      rw [← h0, he] at hsq
      exact eq_zero_of_pow_eq_zero (n := 2) (by linarith)
    rw [hr0, ← h0, he]
    simp
  have h1 : e / E ≤ 1 := (div_le_one h0).2 ((le_abs_self e).trans hle)
  have h2 : -1 ≤ e / E := by
    rw [le_div_iff₀ h0]
    linarith [(abs_le.1 hle).1]
  have h3 : 0 ≤ E - e := by linarith [(le_abs_self e).trans hle]
  rw [← sq_eq_sq₀ (by positivity) (mul_nonneg h3 (Real.sqrt_nonneg _)), mul_pow, mul_pow,
    Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), hsq]
  field_simp
  ring

private theorem norm_mul_sqrt_v (ε : ℝ) (Δ : ℂ) :
    ‖Δ‖ * √((1 - ε / quasiEnergy ε Δ) / 2) = (quasiEnergy ε Δ - ε) * uCoeff ε Δ :=
  mul_sqrt_eq (norm_nonneg Δ) (by rw [quasiEnergy])

private theorem norm_mul_uCoeff (ε : ℝ) (Δ : ℂ) :
    ‖Δ‖ * uCoeff ε Δ = (quasiEnergy ε Δ + ε) * √((1 - ε / quasiEnergy ε Δ) / 2) := by
  have h := mul_sqrt_eq (e := -ε) (E := quasiEnergy ε Δ) (norm_nonneg Δ)
    (by rw [neg_sq, quasiEnergy])
  rwa [neg_div, sub_neg_eq_add, ← sub_eq_add_neg, sub_neg_eq_add] at h

/-- The first eigenvalue equation `ξ u + Δ̄ v = E u`. -/
theorem eigen_eq_fst (ε : ℝ) (Δ : ℂ) :
    (ε : ℂ) * uCoeff ε Δ + conj Δ * vCoeff ε Δ = quasiEnergy ε Δ * uCoeff ε Δ := by
  have h : conj Δ * gapPhase Δ = ‖Δ‖ := by
    conv_lhs => arg 1; rw [← gapPhase_mul_norm Δ]
    rw [map_mul, conj_ofReal, mul_right_comm, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq,
      norm_gapPhase, one_pow, ofReal_one, one_mul]
  rw [vCoeff, ← mul_assoc, h, ← ofReal_mul ‖Δ‖, norm_mul_sqrt_v]
  push_cast
  ring

/-- The second eigenvalue equation `Δ u = (ξ + E) v`. -/
theorem eigen_eq_snd (ε : ℝ) (Δ : ℂ) :
    Δ * uCoeff ε Δ = (ε + quasiEnergy ε Δ) * vCoeff ε Δ := by
  conv_lhs => arg 1; rw [← gapPhase_mul_norm Δ]
  rw [vCoeff, mul_assoc, ← ofReal_mul, norm_mul_uCoeff]
  push_cast
  ring

/-- `2 E u v = Δ`. -/
theorem two_mul_quasiEnergy_mul_uv (ε : ℝ) (Δ : ℂ) :
    2 * quasiEnergy ε Δ * uCoeff ε Δ * vCoeff ε Δ = Δ := by
  have h1 := eigen_eq_fst ε Δ
  have h2 := eigen_eq_snd ε Δ
  have h3 : (uCoeff ε Δ : ℂ) ^ 2 + vCoeff ε Δ * conj (vCoeff ε Δ) = 1 := by
    rw [mul_conj]
    exact_mod_cast uCoeff_sq_add_normSq_vCoeff ε Δ
  have h4 : conj Δ * vCoeff ε Δ = Δ * conj (vCoeff ε Δ) := by
    have h : conj Δ * gapPhase Δ = Δ * conj (gapPhase Δ) := by
      conv_lhs => arg 1; rw [← gapPhase_mul_norm Δ]
      conv_rhs => arg 1; rw [← gapPhase_mul_norm Δ]
      rw [map_mul, conj_ofReal]
      ring
    rw [vCoeff, ← mul_assoc, h, map_mul, conj_ofReal, mul_assoc]
  linear_combination (-(uCoeff ε Δ : ℂ)) * h2 - vCoeff ε Δ * h1 + Δ * h3
    + vCoeff ε Δ * h4

/-! ### The unitary transformation -/

/-- The rotation in the states of the pair `k`. -/
noncomputable def pairUnitary (ξ : Fin n → ℝ) (Δ : ℂ) (k : Fin n) : FockOp n :=
  pairRotation (pairOp k) (uCoeff (ξ k) Δ) (vCoeff (ξ k) Δ)

/-- What commutes with `b k` and `b k*` commutes with the rotation of the pair `k`. -/
theorem commute_pairUnitary {X : FockOp n} {k : Fin n} (h1 : Commute X (pairOp k))
    (h2 : Commute X (star (pairOp k))) (ξ : Fin n → ℝ) (Δ : ℂ) :
    Commute X (pairUnitary ξ Δ k) :=
  (((Commute.one_right X).add_right
    (((h2.mul_right h1).add_right (h1.mul_right h2)).smul_right _)).add_right
      (h2.smul_right _)).sub_right (h1.smul_right _)

theorem commute_pairOp_pairUnitary {j k : Fin n} (h : j ≠ k) (ξ : Fin n → ℝ) (Δ : ℂ) :
    Commute (pairOp j) (pairUnitary ξ Δ k) ∧ Commute (star (pairOp j)) (pairUnitary ξ Δ k) :=
  ⟨commute_pairUnitary (commute_pairOp j k) (commute_pairOp_star_pairOp h) ξ Δ,
    commute_pairUnitary (commute_pairOp_star_pairOp h.symm).symm
      (commute_pairOp j k).star_star ξ Δ⟩

theorem pairwise_commute_pairUnitary (ξ : Fin n → ℝ) (Δ : ℂ) (s : Set (Fin n)) :
    s.Pairwise (Function.onFun Commute (pairUnitary ξ Δ)) := fun _ _ _ _ h =>
  (commute_pairUnitary (commute_pairOp_pairUnitary h.symm ξ Δ).1.symm
    (commute_pairOp_pairUnitary h.symm ξ Δ).2.symm ξ Δ)

/-- The **Bogoliubov transformation**: the product of the rotations of all pairs. -/
noncomputable def bogoliubovUnitary (ξ : Fin n → ℝ) (Δ : ℂ) : FockOp n :=
  Finset.univ.noncommProd (pairUnitary ξ Δ) (pairwise_commute_pairUnitary ξ Δ _)

theorem pairUnitary_mem_unitary (ξ : Fin n → ℝ) (Δ : ℂ) (k : Fin n) :
    pairUnitary ξ Δ k ∈ unitary (FockOp n) :=
  pairRotation_mem_unitary (pairOp_mul_self k) (pairOp_mul_star_mul k)
    (uCoeff_sq_add_normSq_vCoeff _ _)

theorem bogoliubovUnitary_mem_unitary (ξ : Fin n → ℝ) (Δ : ℂ) :
    bogoliubovUnitary ξ Δ ∈ unitary (FockOp n) :=
  Submonoid.noncommProd_mem _ _ _ _ fun k _ => pairUnitary_mem_unitary ξ Δ k

/-- The rotation of the pair `k` and a rest that commutes with everything that belongs to the pair
`k`. -/
theorem exists_bogoliubovUnitary_eq_mul (ξ : Fin n → ℝ) (Δ : ℂ) (k : Fin n) :
    ∃ R : FockOp n, bogoliubovUnitary ξ Δ = pairUnitary ξ Δ k * R ∧
      ∀ X : FockOp n, (∀ j, j ≠ k → Commute X (pairUnitary ξ Δ j)) → Commute X R := by
  refine ⟨(Finset.univ.erase k).noncommProd (pairUnitary ξ Δ)
    (pairwise_commute_pairUnitary ξ Δ _), ?_, fun X hX => ?_⟩
  · exact (Finset.mul_noncommProd_erase _ (Finset.mem_univ k) _ _).symm
  · exact Finset.noncommProd_commute _ _ _ _ fun j hj => hX j (Finset.ne_of_mem_erase hj)

/-- An annihilation operator of another pair commutes with the rotation of the pair `j`. -/
private theorem commute_annihilate_pairUnitary {j k : Fin n} (h : j ≠ k) (σ : Fin 2)
    (ξ : Fin n → ℝ) (Δ : ℂ) : Commute (annihilate (mode k σ)) (pairUnitary ξ Δ j) :=
  commute_pairUnitary (commute_annihilate_pairOp _ _)
    (commute_annihilate_star_pairOp fun τ => by simp [mode_inj, h.symm]) ξ Δ

/-! ### The Bogoliubov operators -/

/-- The quasiparticle annihilation operator `γ = U c U*` of the state `m`. -/
noncomputable def quasiOp (ξ : Fin n → ℝ) (Δ : ℂ) (m : Fin (n * 2)) : FockOp n :=
  bogoliubovUnitary ξ Δ * annihilate m * star (bogoliubovUnitary ξ Δ)

/-- If the rotation of the pair `k` turns `c` into `γ`, then so does the whole transformation. -/
private theorem bogoliubovUnitary_conj {k : Fin n} {σ : Fin 2} {g : FockOp n}
    (hg : pairUnitary ξ Δ k * annihilate (mode k σ) = g * pairUnitary ξ Δ k) :
    quasiOp ξ Δ (mode k σ) = g := by
  obtain ⟨R, hR, hcomm⟩ := exists_bogoliubovUnitary_eq_mul ξ Δ k
  have hc : Commute (annihilate (mode k σ)) R :=
    hcomm _ fun j hj => commute_annihilate_pairUnitary hj σ ξ Δ
  have h : bogoliubovUnitary ξ Δ * annihilate (mode k σ) = g * bogoliubovUnitary ξ Δ := by
    rw [hR, mul_assoc, ← hc.eq, ← mul_assoc, hg, mul_assoc]
  rw [quasiOp, h, mul_assoc,
    Unitary.mul_star_self_of_mem (bogoliubovUnitary_mem_unitary ξ Δ), mul_one]

/-- `γ_{k↑} = u c_{k↑} - v c_{k↓}*`. -/
theorem quasiOp_up (ξ : Fin n → ℝ) (Δ : ℂ) (k : Fin n) :
    quasiOp ξ Δ (mode k 0)
      = (uCoeff (ξ k) Δ : ℂ) • upOp k - vCoeff (ξ k) Δ • star (downOp k) :=
  bogoliubovUnitary_conj ((isFermionPair k).pairRotation_mul_mode
    (uCoeff_sq_add_normSq_vCoeff _ _))

/-- `γ_{k↓} = u c_{k↓} + v c_{k↑}*`. -/
theorem quasiOp_down (ξ : Fin n → ℝ) (Δ : ℂ) (k : Fin n) :
    quasiOp ξ Δ (mode k 1)
      = (uCoeff (ξ k) Δ : ℂ) • downOp k + vCoeff (ξ k) Δ • star (upOp k) :=
  bogoliubovUnitary_conj ((isFermionPair k).pairRotation_mul_otherMode
    (uCoeff_sq_add_normSq_vCoeff _ _))

/-- Conjugation by the Bogoliubov transformation is multiplicative. -/
private theorem conj_mul_conj (X Y : FockOp n) :
    (bogoliubovUnitary ξ Δ * X * star (bogoliubovUnitary ξ Δ))
        * (bogoliubovUnitary ξ Δ * Y * star (bogoliubovUnitary ξ Δ))
      = bogoliubovUnitary ξ Δ * (X * Y) * star (bogoliubovUnitary ξ Δ) := by
  have h := Unitary.star_mul_self_of_mem (bogoliubovUnitary_mem_unitary ξ Δ)
  simp only [mul_assoc]
  rw [← mul_assoc (star (bogoliubovUnitary ξ Δ)) (bogoliubovUnitary ξ Δ), h, one_mul]

theorem star_quasiOp (ξ : Fin n → ℝ) (Δ : ℂ) (m : Fin (n * 2)) :
    star (quasiOp ξ Δ m)
      = bogoliubovUnitary ξ Δ * star (annihilate m) * star (bogoliubovUnitary ξ Δ) := by
  rw [quasiOp, star_mul, star_mul, star_star, mul_assoc]

/-- `{γ_l, γ_m} = 0`. -/
theorem quasiOp_anticomm (ξ : Fin n → ℝ) (Δ : ℂ) (l m : Fin (n * 2)) :
    quasiOp ξ Δ l * quasiOp ξ Δ m + quasiOp ξ Δ m * quasiOp ξ Δ l = 0 := by
  rw [quasiOp, quasiOp, conj_mul_conj, conj_mul_conj, ← add_mul, ← mul_add,
    annihilate_anticomm, mul_zero, zero_mul]

/-- `{γ_l, γ_m*} = δ_lm`. -/
theorem quasiOp_anticomm_star (ξ : Fin n → ℝ) (Δ : ℂ) (l m : Fin (n * 2)) :
    quasiOp ξ Δ l * star (quasiOp ξ Δ m) + star (quasiOp ξ Δ m) * quasiOp ξ Δ l
      = if l = m then 1 else 0 := by
  rw [star_quasiOp, quasiOp, conj_mul_conj, conj_mul_conj, ← add_mul, ← mul_add,
    star_eq_conjTranspose (annihilate m), annihilate_anticomm_create]
  split_ifs
  · rw [mul_one, Unitary.mul_star_self_of_mem (bogoliubovUnitary_mem_unitary ξ Δ)]
  · rw [mul_zero, zero_mul]

/-! ### The diagonalization -/

/-- The energy of the quasiparticle state with the occupied set `S`. -/
noncomputable def levelEnergy (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) (S : Finset (Fin (n * 2))) : ℝ :=
  ‖Δ‖ ^ 2 / G
    + ∑ k, (ξ k - quasiEnergy (ξ k) Δ + quasiEnergy (ξ k) Δ * pairNumber S k)

/-- The part `(ξ - E) + E (n↑ + n↓)` of the diagonal form that belongs to the pair `k`. -/
private noncomputable def diagonalPart (ξ : Fin n → ℝ) (Δ : ℂ) (k : Fin n) : FockOp n :=
  ((ξ k : ℂ) - quasiEnergy (ξ k) Δ) • 1 + (quasiEnergy (ξ k) Δ : ℂ) • occupation k

private theorem diagonal_levelEnergy (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) :
    diagonal (fun S => (levelEnergy ξ G Δ S : ℂ))
      = ∑ k, diagonalPart ξ Δ k + ((‖Δ‖ ^ 2 / G : ℝ) : ℂ) • 1 := by
  simp only [diagonalPart, occupation_eq_diagonal, ← diagonal_one, ← diagonal_smul,
    diagonal_add]
  ext S T
  rcases eq_or_ne S T with rfl | h
  · simp only [Matrix.add_apply, Matrix.sum_apply, diagonal_apply_eq, Pi.smul_apply,
      smul_eq_mul, mul_one, levelEnergy]
    push_cast
    ring
  · simp [Matrix.sum_apply, h]

/-- The pair `k`: `(ξ n - Δ̄ b - Δ b*) U = U ((ξ - E) + E n)`. -/
private theorem part_mul_bogoliubovUnitary (ξ : Fin n → ℝ) (Δ : ℂ) (k : Fin n) :
    ((ξ k : ℂ) • occupation k - (conj Δ • pairOp k + Δ • star (pairOp k)))
        * bogoliubovUnitary ξ Δ
      = bogoliubovUnitary ξ Δ * diagonalPart ξ Δ k := by
  obtain ⟨R, hR, hcomm⟩ := exists_bogoliubovUnitary_eq_mul ξ Δ k
  have hn : occupation k = 1 + (star (pairOp k) * pairOp k - pairOp k * star (pairOp k)) := by
    rw [star_pairOp_commutator, add_sub_cancel]
  have hrest : Commute (diagonalPart ξ Δ k) R := by
    refine hcomm _ fun j hj => ?_
    have hb := commute_pairOp_pairUnitary hj.symm ξ Δ
    have hocc : Commute (occupation k) (pairUnitary ξ Δ j) := by
      rw [hn]
      exact (Commute.one_left _).add_left ((hb.2.mul_left hb.1).sub_left (hb.1.mul_left hb.2))
    exact ((Commute.one_left _).smul_left _).add_left (hocc.smul_left _)
  have hrot : ((ξ k : ℂ) • occupation k - (conj Δ • pairOp k + Δ • star (pairOp k)))
        * pairUnitary ξ Δ k
      = pairUnitary ξ Δ k * diagonalPart ξ Δ k := by
    have h := mul_pairRotation (pairOp_mul_self k) (pairOp_mul_star_mul k)
      (eigen_eq_fst (ξ k) Δ) (eigen_eq_snd (ξ k) Δ)
    rw [← pairUnitary] at h
    have e1 : (ξ k : ℂ) • occupation k - (conj Δ • pairOp k + Δ • star (pairOp k))
        = (ξ k : ℂ) • 1 + ((ξ k : ℂ) • (star (pairOp k) * pairOp k - pairOp k * star (pairOp k))
          - conj Δ • pairOp k - Δ • star (pairOp k)) := by
      rw [hn]
      module
    have e2 : diagonalPart ξ Δ k = (ξ k : ℂ) • 1 + (quasiEnergy (ξ k) Δ : ℂ)
        • (star (pairOp k) * pairOp k - pairOp k * star (pairOp k)) := by
      rw [diagonalPart, hn]
      module
    rw [e1, e2, add_mul, mul_add, h]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [hR, ← mul_assoc, hrot, mul_assoc, hrest.eq, ← mul_assoc]

/-- **The diagonalization of the mean-field Hamiltonian**: `H_Δ = U D U*` with the energies
`levelEnergy`. -/
theorem meanFieldHamiltonian_eq_conj_diagonal (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) :
    meanFieldHamiltonian ξ G Δ
      = bogoliubovUnitary ξ Δ * diagonal (fun S => (levelEnergy ξ G Δ S : ℂ))
        * star (bogoliubovUnitary ξ Δ) := by
  have hsplit : meanFieldHamiltonian ξ G Δ
      = ∑ k, ((ξ k : ℂ) • occupation k - (conj Δ • pairOp k + Δ • star (pairOp k)))
        + ((‖Δ‖ ^ 2 / G : ℝ) : ℂ) • 1 := by
    rw [meanFieldHamiltonian, normSq_eq_norm_sq, kineticHamiltonian, totalPairOp, star_sum,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have h : meanFieldHamiltonian ξ G Δ * bogoliubovUnitary ξ Δ
      = bogoliubovUnitary ξ Δ * diagonal (fun S => (levelEnergy ξ G Δ S : ℂ)) := by
    rw [hsplit, diagonal_levelEnergy, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    simp only [part_mul_bogoliubovUnitary]
  rw [← h, mul_assoc, Unitary.mul_star_self_of_mem (bogoliubovUnitary_mem_unitary ξ Δ), mul_one]

/-- **`[H_Δ, γ*] = E γ*`**: `γ*` creates a quasiparticle of the energy `E_k`. -/
theorem commutator_meanFieldHamiltonian_quasiOp (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) (k : Fin n)
    (σ : Fin 2) :
    meanFieldHamiltonian ξ G Δ * star (quasiOp ξ Δ (mode k σ))
        - star (quasiOp ξ Δ (mode k σ)) * meanFieldHamiltonian ξ G Δ
      = (quasiEnergy (ξ k) Δ : ℂ) • star (quasiOp ξ Δ (mode k σ)) := by
  have h : diagonal (fun S => (levelEnergy ξ G Δ S : ℂ)) * star (annihilate (mode k σ))
        - star (annihilate (mode k σ)) * diagonal (fun S => (levelEnergy ξ G Δ S : ℂ))
      = (quasiEnergy (ξ k) Δ : ℂ) • star (annihilate (mode k σ)) := by
    ext S T
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      mul_comm (star (annihilate (mode k σ)) S T), ← sub_mul]
    by_cases h : mode k σ ∉ T ∧ S = insert (mode k σ) T
    · have hpair : ∀ j, pairNumber S j = pairNumber T j + if j = k then 1 else 0 := by
        intro j
        have hm : ∀ τ, (if mode j τ ∈ S then (1 : ℝ) else 0)
            = (if mode j τ ∈ T then 1 else 0) + if j = k ∧ τ = σ then 1 else 0 := by
          intro τ
          rw [h.2]
          by_cases hj : mode j τ = mode k σ
          · rw [ite_eq_left (Finset.mem_insert.2 (Or.inl hj)), ite_eq_right (hj ▸ h.1),
              ite_eq_left (mode_inj.1 hj), zero_add]
          · rw [ite_eq_right (mt mode_inj.2 hj), add_zero]
            simp only [Finset.mem_insert, hj, false_or]
        rw [pairNumber, pairNumber, hm, hm]
        by_cases hjk : j = k
        · subst hjk
          obtain rfl | rfl : σ = 0 ∨ σ = 1 := by omega
          all_goals
            simp
            ring
        · simp [hjk]
      have he : levelEnergy ξ G Δ S - levelEnergy ξ G Δ T = quasiEnergy (ξ k) Δ := by
        simp only [levelEnergy, hpair, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      rw [← ofReal_sub, he]
    · have h0 : star (annihilate (mode k σ) : FockOp n) S T = 0 := by
        rw [star_apply, annihilate, of_apply, ite_eq_right h, star_zero]
      rw [h0, mul_zero, mul_zero]
  rw [meanFieldHamiltonian_eq_conj_diagonal, star_quasiOp, conj_mul_conj, conj_mul_conj,
    ← sub_mul, ← mul_sub, h, mul_smul_comm, smul_mul_assoc]

/-! ### The ground state -/

/-- The **BCS ground state** `U |0⟩`. -/
noncomputable def groundState (ξ : Fin n → ℝ) (Δ : ℂ) : Finset (Fin (n * 2)) → ℂ :=
  bogoliubovUnitary ξ Δ *ᵥ Pi.single ∅ 1

/-- The ground state is an eigenvector of `H_Δ` with the energy `|Δ|²/G + ∑ (ξ - E)`. -/
theorem meanFieldHamiltonian_mulVec_groundState (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) :
    meanFieldHamiltonian ξ G Δ *ᵥ groundState ξ Δ
      = (levelEnergy ξ G Δ ∅ : ℂ) • groundState ξ Δ := by
  have h : meanFieldHamiltonian ξ G Δ * bogoliubovUnitary ξ Δ
      = bogoliubovUnitary ξ Δ * diagonal (fun S => (levelEnergy ξ G Δ S : ℂ)) := by
    rw [meanFieldHamiltonian_eq_conj_diagonal, mul_assoc,
      Unitary.star_mul_self_of_mem (bogoliubovUnitary_mem_unitary ξ Δ), mul_one]
  rw [groundState, mulVec_mulVec, h, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul,
    ← Pi.single_smul, smul_eq_mul]

theorem levelEnergy_empty (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) :
    levelEnergy ξ G Δ ∅ = ‖Δ‖ ^ 2 / G + ∑ k, (ξ k - quasiEnergy (ξ k) Δ) := by
  simp [levelEnergy, pairNumber]

/-- No level lies below that of the ground state. -/
theorem levelEnergy_empty_le (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) (S : Finset (Fin (n * 2))) :
    levelEnergy ξ G Δ ∅ ≤ levelEnergy ξ G Δ S := by
  rw [levelEnergy_empty, levelEnergy]
  gcongr with k
  refine le_add_of_nonneg_right (mul_nonneg (quasiEnergy_nonneg _ _) ?_)
  rw [pairNumber]
  positivity

/-- The factor `u + v b*` of one pair. -/
noncomputable def pairFactor (ξ : Fin n → ℝ) (Δ : ℂ) (k : Fin n) : FockOp n :=
  (uCoeff (ξ k) Δ : ℂ) • 1 + vCoeff (ξ k) Δ • star (pairOp k)

theorem pairwise_commute_pairFactor (ξ : Fin n → ℝ) (Δ : ℂ) (s : Set (Fin n)) :
    s.Pairwise (Function.onFun Commute (pairFactor ξ Δ)) := fun j _ k _ _ => by
  have h : Commute (star (pairOp j)) (star (pairOp k)) := (commute_pairOp j k).star_star
  exact (((Commute.one_left _).add_right ((Commute.one_left _).smul_right _)).smul_left _).add_left
    (((Commute.one_right _).smul_right _).add_right (h.smul_right _) |>.smul_left _)

/-- **The ground state of Bardeen, Cooper and Schrieffer**: `∏ (u_k + v_k b_k*) |0⟩`. -/
theorem groundState_eq_prod (ξ : Fin n → ℝ) (Δ : ℂ) :
    groundState ξ Δ
      = Finset.univ.noncommProd (pairFactor ξ Δ) (pairwise_commute_pairFactor ξ Δ _)
        *ᵥ Pi.single ∅ 1 := by
  set c : Fin n → FockOp n := pairFactor ξ Δ with hcdef
  have hc := pairwise_commute_pairFactor ξ Δ Set.univ
  set e : Finset (Fin (n * 2)) → ℂ := Pi.single ∅ 1 with he
  -- on the vacuum the rotation of a pair is `u + v b*`
  have hvac : ∀ k, pairUnitary ξ Δ k *ᵥ e = c k *ᵥ e := by
    intro k
    have hb : pairOp k *ᵥ e = 0 := by
      have h : upOp k *ᵥ e = 0 := by
        funext S
        rw [upOp, annihilate_mulVec, Pi.zero_apply]
        split_ifs with h
        · rfl
        · have hne : flipSite (mode k 0) S ≠ ∅ := by
            rw [flipSite, ite_eq_right h]
            exact (Finset.insert_nonempty _ _).ne_empty
          rw [he, Pi.single_eq_of_ne hne, mul_zero]
      rw [pairOp, ← mulVec_mulVec, h, mulVec_zero]
    have hocc : occupation k *ᵥ e = 0 := by
      rw [occupation_eq_diagonal, he, diagonal_mulVec_single]
      simp [pairNumber]
    have hbb : (pairOp k * star (pairOp k)) *ᵥ e = e := by
      have h := congrArg (· *ᵥ e) (star_pairOp_commutator k)
      simp only [sub_mulVec, ← mulVec_mulVec, hb, mulVec_zero, hocc, one_mulVec, zero_sub,
        neg_inj] at h
      rwa [← mulVec_mulVec]
    simp only [pairUnitary, pairRotation, hcdef, pairFactor, add_mulVec, sub_mulVec, smul_mulVec,
      one_mulVec, ← mulVec_mulVec, hb, mulVec_zero, smul_zero, sub_zero, zero_add]
    rw [mulVec_mulVec, hbb]
    module
  have hcU : ∀ j k, j ≠ k → Commute (pairUnitary ξ Δ j) (c k) := by
    intro j k h
    have hb := commute_pairOp_pairUnitary h.symm ξ Δ
    rw [hcdef]
    exact ((Commute.one_right _).smul_right _).add_right (hb.2.symm.smul_right _)
  have key : ∀ s : Finset (Fin n),
      s.noncommProd (pairUnitary ξ Δ) (pairwise_commute_pairUnitary ξ Δ _) *ᵥ e
        = s.noncommProd c (hc.mono (Set.subset_univ _)) *ᵥ e := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      have hcomm : Commute (pairUnitary ξ Δ k)
          (s.noncommProd c (hc.mono (Set.subset_univ _))) :=
        Finset.noncommProd_commute _ _ _ _ fun j hj => hcU k j fun h => hk (h ▸ hj)
      have hcomm' : Commute (c k) (s.noncommProd c (hc.mono (Set.subset_univ _))) :=
        Finset.noncommProd_commute _ _ _ _ fun j hj =>
          hc (Set.mem_univ k) (Set.mem_univ j) fun h => hk (h ▸ hj)
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hk,
        Finset.noncommProd_insert_of_notMem _ _ _ _ hk, ← mulVec_mulVec, ih, mulVec_mulVec,
        hcomm.eq, ← mulVec_mulVec, hvac, mulVec_mulVec, ← hcomm'.eq]
  exact key Finset.univ

end PhysicsMath.CondensedMatter.Superconductivity.BCS
