module

public import Mathlib.Analysis.RCLike.Basic
public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.Fermions
public import PhysicsMath.Mathematics.FermionSpectrum
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Spectrum

/-!
# The exact spectrum of the ring

The ring `H = -J ∑ σᶻ_j σᶻ_(j+1) - h ∑ σˣ_j` with `J > 0`, `h ≥ 0`. In the sector with closing
sign `(-1)^s` the fermion operators `α_k` of the momenta `q_k = (2k+s)π/N` satisfy
`[H_s, α_k] = -ε̃_k α_k` with `ε̃_k = ε(q_k) = 2 √(J² + h² - 2 J h cos q_k)`, except for `q = 0`,
where `ε̃ = 2 (h - J)` can be negative. The vacuum of the `α_k` is even for all `J` and `h`. Hence
the whole spectrum: for every set `S` of momenta there is an eigenstate of energy
`∑_(k ∈ S) ε̃_k - ∑_k ε̃_k / 2`, with the momenta of the sector `s = 1` for an even number of
particles and of the sector `s = 0` for an odd number.

## Physical assumptions
Those of `Chain`.

## Main definitions
- `isingDispersion J h q`: `ε(q)`
- `modeEnergy J h s N k`: `ε̃_k`
- `ringLevel J h N S`: the energy of the state with the particles `S`

## Main results
- `exists_fock_spectral_basis`: the spectrum of each quadratic Hamiltonian, with the parities
- `exists_ring_spectral_basis`: **the diagonalization of the ring**

## Not covered
Negative couplings, and `J = 0`.

## References
- E. Lieb, T. Schultz, D. Mattis, *Two soluble models of an antiferromagnetic chain*, Ann. Phys.
  **16**, 407 (1961)
- S. Katsura, *Statistical mechanics of the anisotropic linear Heisenberg model*, Phys. Rev.
  **127**, 1508 (1962)
- P. Pfeuty, *The one-dimensional Ising model with a transverse field*, Ann. Phys. **57**, 79 (1970)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset Complex PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.StatisticalMechanics.IsingModel
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N] {J h : ℝ}

/-- The **energy of a quasiparticle** of momentum `q`: `ε(q) = 2 √(J² + h² - 2 J h cos q)`. -/
noncomputable def isingDispersion (J h q : ℝ) : ℝ :=
  2 * √(J ^ 2 + h ^ 2 - 2 * J * h * Real.cos q)

/-- The signed energy `ε̃_k` of the momentum `q_k = (2k+s)π/N`: it is `ε(q_k)`, except that it is
`2 (h - J)` for `q_k = 0`. -/
noncomputable def modeEnergy (J h : ℝ) (s N : ℕ) (k : Fin N) : ℝ :=
  if closingPhase s N k = 1 then 2 * (h - J) else isingDispersion J h (closingMomentum s N k)

/-- The phase `φ` of the Bogoliubov transformation at the momentum with `z = e^(iq)`. -/
noncomputable def bogoliubovPhase (J h : ℝ) (z : ℂ) : ℂ :=
  if z = 1 ∨ (h : ℂ) - J * z = 0 then 1 else (h - J * z) / (‖(h : ℂ) - J * z‖ : ℂ)

/-- The coefficients of the annihilator `α_k = N^(-1/2) ∑_j z_k^j (a_j + i φ_k b_j) / 2`. -/
noncomputable def modeVec (J h : ℝ) (s : ℕ) (k : Fin N) : Fin N ⊕ Fin N → ℂ :=
  ((2 * √N : ℝ) : ℂ)⁻¹ •
    waveVec (closingPhase s N k) ![1, I * bogoliubovPhase J h (closingPhase s N k)]

/-- The annihilator `α_k` of a quasiparticle. -/
noncomputable def quasiParticle (J h : ℝ) (s : ℕ) (k : Fin N) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  majoranaLin majorana (modeVec J h s k)

omit [NeZero N] in
theorem norm_closingPhase (s : ℕ) (k : Fin N) : ‖closingPhase s N k‖ = 1 := by
  rw [closingPhase, norm_exp_ofReal_mul_I]

omit [NeZero N] in
theorem norm_sub_mul_closingPhase (J h : ℝ) (s : ℕ) (k : Fin N) :
    2 * ‖(h : ℂ) - J * closingPhase s N k‖ = isingDispersion J h (closingMomentum s N k) := by
  rw [isingDispersion, Complex.norm_def, normSq_apply]
  congr 2
  rw [closingPhase, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, ofReal_re, ofReal_im]
  linear_combination J ^ 2 * Real.sin_sq_add_cos_sq (closingMomentum s N k)

theorem norm_bogoliubovPhase (J h : ℝ) (z : ℂ) : ‖bogoliubovPhase J h z‖ = 1 := by
  unfold bogoliubovPhase
  split_ifs with h0
  · exact norm_one
  · rw [norm_div, norm_real, norm_norm, div_self]
    exact norm_ne_zero_iff.mpr (not_or.mp h0).2

theorem bogoliubovPhase_conj (J h : ℝ) (z : ℂ) :
    bogoliubovPhase J h (conj z) = conj (bogoliubovPhase J h z) := by
  have h1 : (h : ℂ) - J * conj z = conj ((h : ℂ) - J * z) := by
    rw [map_sub, map_mul, conj_ofReal, conj_ofReal]
  have h2 : conj z = 1 ↔ z = 1 :=
    ⟨fun e => by simpa using congrArg conj e, fun e => by rw [e, map_one]⟩
  unfold bogoliubovPhase
  simp only [h1, h2, map_eq_zero, norm_conj]
  split_ifs
  · rw [map_one]
  · rw [map_div₀, conj_ofReal]

omit [NeZero N] in
/-- `h - J z = ε̃ φ / 2`. -/
theorem sub_mul_eq_modeEnergy_mul_phase (J h : ℝ) (s : ℕ) (k : Fin N) :
    (h : ℂ) - J * closingPhase s N k
      = (modeEnergy J h s N k / 2 : ℝ) * bogoliubovPhase J h (closingPhase s N k) := by
  unfold modeEnergy bogoliubovPhase
  by_cases h1 : closingPhase s N k = 1
  · rw [ite_eq_left h1, ite_eq_left (Or.inl h1), h1]
    push_cast
    ring
  · rw [ite_eq_right h1, ← norm_sub_mul_closingPhase, mul_div_cancel_left₀ _ two_ne_zero]
    by_cases h0 : (h : ℂ) - J * closingPhase s N k = 0
    · rw [h0, norm_zero, ofReal_zero, zero_mul]
    · rw [ite_eq_right (not_or.mpr ⟨h1, h0⟩), mul_div_cancel₀]
      exact ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)

private theorem closingSign_mul_pow_sub_one {s : ℕ} (k j : Fin N) :
    (closingSign s (j - 1) : ℂ) * closingPhase s N k ^ ((j - 1 : Fin N) : ℕ)
      = conj (closingPhase s N k) * closingPhase s N k ^ (j : ℕ) := by
  set z := closingPhase s N k with hz
  have hzz : conj z * z = 1 := conj_closingPhase_mul_self s k
  have hstep : (closingSign s (j - 1) : ℂ) * z ^ ((j - 1 : Fin N) : ℕ) * z = z ^ (j : ℕ) := by
    obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne N)).symm⟩
    subst hn
    rw [closingSign, sub_add_cancel]
    by_cases hj : j = 0
    · subst hj
      have hval : ((0 - 1 : Fin (n + 1)) : ℕ) = n := by rw [Fin.coe_sub_one, ite_eq_left rfl]
      rw [ite_eq_left rfl, hval, mul_assoc, ← pow_succ, closingPhase_pow_card, Fin.val_zero,
        pow_zero]
      push_cast
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    · have h1 : ((j - 1 : Fin (n + 1)) : ℕ) + 1 = j := by
        rw [Fin.val_sub_one_of_ne_zero hj]
        have : 0 < (j : ℕ) := Fin.pos_iff_ne_zero.mpr hj
        omega
      rw [ite_eq_right hj, ofReal_one, one_mul, ← pow_succ, h1]
  rw [← hstep]
  linear_combination -((closingSign s (j - 1) : ℂ) * z ^ ((j - 1 : Fin N) : ℕ)) * hzz

private theorem modeMap_modeVec (J h : ℝ) {s : ℕ} (k : Fin N) :
    modeMap (fun _ => J) (fun _ => h) s (modeVec J h s k)
      = -(modeEnergy J h s N k : ℂ) • modeVec J h s k := by
  set z := closingPhase s N k with hz
  set φ := bogoliubovPhase J h z with hφ
  set e : ℝ := modeEnergy J h s N k with he
  set c : ℂ := ((2 * √N : ℝ) : ℂ)⁻¹ with hc
  have hw : (h : ℂ) - J * z = (e : ℂ) / 2 * φ := by
    rw [hφ, he, hz, sub_mul_eq_modeEnergy_mul_phase J h s k]
    push_cast
    ring
  have hφφ : conj φ * φ = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hφ, norm_bogoliubovPhase, one_pow, ofReal_one]
  have hw' : (h : ℂ) - J * conj z = (e : ℂ) / 2 * conj φ := by
    have := congrArg conj hw
    simpa only [map_sub, map_mul, map_div₀, conj_ofReal, map_ofNat] using this
  have hinl : ∀ j : Fin N, modeVec J h s k (.inl j) = c * z ^ (j : ℕ) := fun j => by
    simp only [modeVec, waveVec, Pi.smul_apply, Sum.elim_inl, cons_val_zero, smul_eq_mul,
      one_mul, ← hz, ← hc]
  have hinr : ∀ j : Fin N, modeVec J h s k (.inr j) = c * (I * φ * z ^ (j : ℕ)) := fun j => by
    simp only [modeVec, waveVec, Pi.smul_apply, Sum.elim_inr, cons_val_one, cons_val_fin_one,
      smul_eq_mul, ← hz, ← hφ, ← hc]
  have hshift : ∀ j : Fin N, (closingSign s j : ℂ) * z ^ ((j + 1 : Fin N) : ℕ)
      = z * z ^ (j : ℕ) := fun j => by
    have h1 := closingSign_mul_pow_sub_one (s := s) k (j + 1)
    rw [add_sub_cancel_right, ← hz] at h1
    have h2 : z * conj z = 1 := by rw [mul_comm]; exact conj_closingPhase_mul_self s k
    have h3 : (closingSign s j : ℂ) * closingSign s j = 1 := by
      exact_mod_cast closingSign_mul_self s j
    linear_combination z ^ (j : ℕ) * z * h3 - (closingSign s j : ℂ) * z * h1
      - (closingSign s j : ℂ) * z ^ ((j + 1 : Fin N) : ℕ) * h2
  funext x
  rcases x with j | j
  · have h1 := closingSign_mul_pow_sub_one (s := s) k j
    rw [← hz] at h1
    simp only [modeMap, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, hinr, hinl]
    linear_combination 2 * I ^ 2 * c * φ * z ^ (j : ℕ) * hw'
      - 2 * I ^ 2 * J * c * φ * h1 + (e : ℂ) * c * z ^ (j : ℕ) * (I ^ 2 * hφφ)
      + (e : ℂ) * c * z ^ (j : ℕ) * I_sq
  · simp only [modeMap, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hinr, hinl]
    linear_combination -2 * I * c * z ^ (j : ℕ) * hw + 2 * I * J * c * hshift j

/-- `[H_s, α_k] = -ε̃_k α_k`. -/
theorem fockHamiltonian_commutator_quasiParticle (J h : ℝ) {s : ℕ} (k : Fin N) :
    fockHamiltonian (fun _ => J) (fun _ => h) s * quasiParticle J h s k
        - quasiParticle J h s k * fockHamiltonian (fun _ => J) (fun _ => h) s
      = -((modeEnergy J h s N k : ℂ) • quasiParticle J h s k) := by
  rw [quasiParticle, fockHamiltonian_commutator, modeMap_modeVec]
  simp only [majoranaLin, Pi.smul_apply, smul_eq_mul, neg_mul, neg_smul, sum_neg_distrib,
    mul_smul, smul_sum]

/-- The momentum `-q_k`. -/
private def reflect (s : ℕ) (k : Fin N) : Fin N := if s = 1 then k.rev else -k

private theorem closingPhase_reflect {s : ℕ} (hs : s < 2) (k : Fin N) :
    closingPhase s N (reflect s k) = conj (closingPhase s N k) := by
  have hN : 2 * N ≠ 0 := by
    have := k.pos
    omega
  have hprod : closingPhase s N (reflect s k) * closingPhase s N k = 1 := by
    rw [closingPhase_eq_pow, closingPhase_eq_pow, ← pow_add]
    refine (IsPrimitiveRoot.pow_eq_one_iff_dvd (Complex.isPrimitiveRoot_exp _ hN) _).mpr ?_
    have hk := k.isLt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hs) with rfl | rfl
    · rw [reflect, ite_eq_right zero_ne_one, Fin.val_neg]
      split_ifs with h0
      · subst h0
        simp
      · exact ⟨1, by omega⟩
    · rw [reflect, ite_eq_left rfl, Fin.val_rev]
      exact ⟨1, by omega⟩
  have h1 := conj_closingPhase_mul_self s k
  linear_combination conj (closingPhase s N k) * hprod
    - closingPhase s N (reflect s k) * h1

omit [NeZero N] in
private theorem sum_modeVec_mul (J h : ℝ) (s : ℕ) (k : Fin N) (v : Fin N ⊕ Fin N → ℂ)
    (φ z : ℂ) (hv : v = ((2 * √N : ℝ) : ℂ)⁻¹ • waveVec z ![1, I * φ]) :
    ∑ x, modeVec J h s k x * v x
      = (((2 * √N : ℝ) : ℂ)⁻¹) ^ 2 * (1 - bogoliubovPhase J h (closingPhase s N k) * φ)
        * ∑ j : Fin N, closingPhase s N k ^ (j : ℕ) * z ^ (j : ℕ) := by
  rw [hv, Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [modeVec, waveVec, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr,
    cons_val_zero, cons_val_one, cons_val_fin_one]
  linear_combination (((2 * √N : ℝ) : ℂ)⁻¹) ^ 2 * bogoliubovPhase J h (closingPhase s N k) * φ
    * closingPhase s N k ^ (j : ℕ) * z ^ (j : ℕ) * I_sq

private theorem inv_two_sqrt_sq_mul :
    (((2 * √N : ℝ) : ℂ)⁻¹) ^ 2 * (N : ℂ) = 1 / 4 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : ((√N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N), ofReal_natCast]
  rw [inv_pow, ofReal_mul, mul_pow, h, ofReal_ofNat]
  field_simp
  norm_num

/-- **Canonical anticommutation relation** `{α_k, α_l} = 0`. -/
theorem quasiParticle_anticomm (J h : ℝ) {s : ℕ} (hs : s < 2) (k l : Fin N) :
    quasiParticle J h s k * quasiParticle J h s l
      + quasiParticle J h s l * quasiParticle J h s k = 0 := by
  rw [quasiParticle, quasiParticle, isCliffordFamily_majorana.majoranaLin_anticomm,
    sum_modeVec_mul J h s k (modeVec J h s l) (bogoliubovPhase J h (closingPhase s N l))
      (closingPhase s N l) rfl]
  have hl : closingPhase s N l = conj (closingPhase s N (reflect s l)) := by
    rw [closingPhase_reflect hs, conj_conj]
  suffices (1 - bogoliubovPhase J h (closingPhase s N k)
        * bogoliubovPhase J h (closingPhase s N l))
      * ∑ j : Fin N, closingPhase s N k ^ (j : ℕ) * closingPhase s N l ^ (j : ℕ) = 0 by
    rw [mul_assoc, this, mul_zero, mul_zero, zero_smul]
  by_cases hk : k = reflect s l
  · have hz : closingPhase s N l = conj (closingPhase s N k) := by rw [hl, hk]
    rw [hz, bogoliubovPhase_conj, mul_conj, normSq_eq_norm_sq, norm_bogoliubovPhase, one_pow,
      ofReal_one, sub_self, zero_mul]
  · rw [hl]
    simp only [← map_pow]
    rw [sum_closingPhase_pow_mul_conj hs hk, mul_zero]

/-- **Canonical anticommutation relation** `{α_k, α_l†} = δ_kl`. -/
theorem quasiParticle_anticomm_create (J h : ℝ) {s : ℕ} (hs : s < 2) (k l : Fin N) :
    quasiParticle J h s k * (quasiParticle J h s l)ᴴ
      + (quasiParticle J h s l)ᴴ * quasiParticle J h s k = if k = l then 1 else 0 := by
  have hstar : star (modeVec J h s l) = ((2 * √N : ℝ) : ℂ)⁻¹
      • waveVec (conj (closingPhase s N l))
        ![1, I * (-conj (bogoliubovPhase J h (closingPhase s N l)))] := by
    funext x
    rcases x with j | j <;>
      simp only [modeVec, waveVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl,
        Sum.elim_inr, cons_val_zero, cons_val_one, cons_val_fin_one, star_mul', star_inv₀,
        star_pow, Complex.star_def, conj_ofReal, conj_I, map_one, neg_mul, mul_neg]
  rw [quasiParticle, quasiParticle, isCliffordFamily_majorana.conjTranspose_majoranaLin,
    isCliffordFamily_majorana.majoranaLin_anticomm, sum_modeVec_mul J h s k _ _ _ hstar]
  simp only [← map_pow, mul_neg, sub_neg_eq_add]
  by_cases hkl : k = l
  · subst hkl
    have h1 : ∑ j : Fin N, closingPhase s N k ^ (j : ℕ) * conj (closingPhase s N k ^ (j : ℕ))
        = (N : ℂ) := by
      have : ∀ j : Fin N, closingPhase s N k ^ (j : ℕ) * conj (closingPhase s N k ^ (j : ℕ))
          = 1 := fun j => by
        rw [mul_conj, normSq_eq_norm_sq, norm_pow, norm_closingPhase, one_pow, one_pow,
          ofReal_one]
      rw [sum_congr rfl fun j _ => this j, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [ite_eq_left rfl, h1, mul_conj, normSq_eq_norm_sq, norm_bogoliubovPhase, one_pow,
      ofReal_one]
    have h2 := inv_two_sqrt_sq_mul (N := N)
    convert one_smul ℂ (1 : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ) using 2
    linear_combination 4 * h2
  · rw [ite_eq_right hkl, sum_closingPhase_pow_mul_conj hs hkl, mul_zero, mul_zero, zero_smul]

omit [NeZero N] in
theorem quasiParticle_mul_parity (J h : ℝ) (s : ℕ) (k : Fin N) :
    quasiParticle J h s k * parity N = -(parity N * quasiParticle J h s k) := by
  simp only [quasiParticle, majoranaLin, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, majorana_mul_parity, smul_neg, sum_neg_distrib]

/-- The diagonalization of one sector, up to the parity `σ` of the vacuum. -/
private theorem exists_fock_basis_parity (J h : ℝ) {s : ℕ} (hs : s < 2) :
    ∃ (b : Module.Basis (Finset (Fin N)) ℂ (Finset (Fin N) → ℂ)) (σ : ℝ), (σ = 1 ∨ σ = -1)
      ∧ (∀ S, fockHamiltonian (fun _ => J) (fun _ => h) s *ᵥ b S
          = ((∑ k ∈ S, modeEnergy J h s N k - (∑ k, modeEnergy J h s N k) / 2 : ℝ) : ℂ) • b S)
      ∧ (∀ S, parity N *ᵥ b S = ((σ * (-1) ^ S.card : ℝ) : ℂ) • b S)
      ∧ (parity N * vacuumProjector (quasiParticle (N := N) J h s)).trace = σ
      ∧ ∀ φ, (∀ k, quasiParticle J h s k *ᵥ φ = 0) → parity N *ᵥ φ = (σ : ℂ) • φ := by
  have hpar : (parity N).IsHermitian := by
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun S => ?_)
    simp
  exact exists_spectral_basis_of_ladder (quasiParticle_anticomm J h hs)
    (quasiParticle_anticomm_create J h hs) (isHermitian_fockHamiltonian s)
    (fockHamiltonian_commutator_quasiParticle J h) (trace_fockHamiltonian s)
    Fintype.card_finset hpar (parity_mul_self N) (quasiParticle_mul_parity J h s)

omit [NeZero N] in
/-- Without the couplings of the bonds the vacuum is the state without fermions. -/
private theorem quasiParticle_mulVec_single_empty (s : ℕ) (k : Fin N) :
    quasiParticle 0 1 s k *ᵥ Pi.single ∅ 1 = 0 := by
  have hφ : bogoliubovPhase 0 1 (closingPhase s N k) = 1 := by
    unfold bogoliubovPhase
    split_ifs
    · rfl
    · simp
  have hα : quasiParticle 0 1 s k
      = ∑ j : Fin N, (((2 * √N : ℝ) : ℂ)⁻¹ * closingPhase s N k ^ (j : ℕ) * 2)
          • annihilate j := by
    rw [quasiParticle, majoranaLin, Fintype.sum_sum_type, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [modeVec, waveVec, hφ, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, cons_val_zero,
      cons_val_one, cons_val_fin_one, smul_eq_mul, one_mul, mul_one]
    rw [annihilate_eq_majorana]
    module
  have h0 : ∀ j : Fin N, annihilate j *ᵥ Pi.single ∅ 1 = 0 := fun j => by
    funext S
    rw [annihilate_mulVec, Pi.zero_apply]
    split_ifs with hj
    · rfl
    · have : flipSite j S ≠ ∅ := by
        rw [flipSite, ite_eq_right hj]
        exact (insert_nonempty _ _).ne_empty
      rw [Pi.single_eq_of_ne this, mul_zero]
  simp only [hα, sum_mulVec, smul_mulVec, h0, smul_zero, sum_const_zero]

/-- **The vacuum is even** for all couplings: its parity is a continuous function of the couplings
with the values `±1`, and it is `1` without bonds. -/
private theorem trace_parity_vacuumProjector (hJ : 0 < J) (hh : 0 ≤ h) {s : ℕ} (hs : s < 2) :
    (parity N * vacuumProjector (quasiParticle (N := N) J h s)).trace = 1 := by
  set f : ℝ → ℝ := fun t =>
    (parity N * vacuumProjector (quasiParticle (N := N) (t * J) (1 - t + t * h) s)).trace.re
    with hf
  have hval : ∀ t, f t = 1 ∨ f t = -1 := by
    intro t
    obtain ⟨_, σ, hσ, _, _, htr, _⟩ := exists_fock_basis_parity (N := N) (t * J) (1 - t + t * h) hs
    simp only [hf, htr, ofReal_re]
    exact hσ
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    have hφ : ∀ k : Fin N, ContinuousOn
        (fun t : ℝ => bogoliubovPhase (t * J) (1 - t + t * h) (closingPhase s N k))
        (Set.Icc 0 1) := by
      intro k
      set z := closingPhase s N k with hz
      by_cases h1 : z = 1
      · simp only [bogoliubovPhase, h1, true_or, ite_true]
        exact continuousOn_const
      set w : ℝ → ℂ := fun t => ((1 - t + t * h : ℝ) : ℂ) - ((t * J : ℝ) : ℂ) * z with hw
      have hw0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ≠ 0 := by
        intro t ht h0
        have heq : ((1 - t + t * h : ℝ) : ℂ) = ((t * J : ℝ) : ℂ) * z := sub_eq_zero.mp h0
        have hb : 0 ≤ t * J := mul_nonneg ht.1 hJ.le
        have ha : 0 ≤ 1 - t + t * h := add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 hh)
        have hnorm := congrArg norm heq
        rw [norm_mul, hz, norm_closingPhase, mul_one, norm_real, norm_real,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hnorm
        by_cases hb0 : t * J = 0
        · have ht0 : t = 0 := (mul_eq_zero.mp hb0).resolve_right hJ.ne'
          rw [hb0, ht0] at hnorm
          simp at hnorm
        · rw [hnorm] at heq
          exact h1 (mul_left_cancel₀ (ofReal_ne_zero.mpr hb0) (heq.symm.trans (mul_one _).symm))
      have hwc : Continuous w := by
        rw [hw]
        fun_prop
      have heq : Set.EqOn (fun t : ℝ => bogoliubovPhase (t * J) (1 - t + t * h) z)
          (fun t => w t / (‖w t‖ : ℂ)) (Set.Icc 0 1) := fun t ht => by
        simp only [bogoliubovPhase]
        exact ite_eq_right (not_or.mpr ⟨h1, hw0 t ht⟩)
      refine ContinuousOn.congr ?_ heq
      exact hwc.continuousOn.div (continuous_ofReal.comp hwc.norm).continuousOn
        fun t ht => ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw0 t ht))
    have hα : ∀ k : Fin N, ContinuousOn
        (fun t : ℝ => quasiParticle (N := N) (t * J) (1 - t + t * h) s k) (Set.Icc 0 1) := by
      intro k
      simp only [quasiParticle, majoranaLin]
      refine continuousOn_finsetSum _ fun x _ => ContinuousOn.fun_smul ?_ continuousOn_const
      rcases x with j | j <;>
        simp only [modeVec, waveVec, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, cons_val_zero,
          cons_val_one, cons_val_fin_one, smul_eq_mul]
      · exact continuousOn_const
      · exact continuousOn_const.mul ((continuousOn_const.mul (hφ k)).mul continuousOn_const)
    have hQ : ContinuousOn (fun t : ℝ =>
        vacuumProjector (quasiParticle (N := N) (t * J) (1 - t + t * h) s)) (Set.Icc 0 1) := by
      unfold vacuumProjector
      refine continuousOn_list_prod _ fun k _ => ?_
      exact (hα k).mul (Continuous.comp_continuousOn (g := conjTranspose)
        continuous_id.matrix_conjTranspose (hα k))
    exact continuous_re.comp_continuousOn
      ((Continuous.matrix_trace continuous_id).comp_continuousOn (continuousOn_const.mul hQ))
  have h0 : f 0 = 1 := by
    obtain ⟨_, σ, _, _, _, htr, hvac⟩ := exists_fock_basis_parity (N := N) 0 1 hs
    have h1 := hvac _ (quasiParticle_mulVec_single_empty (N := N) s)
    have h2 := congrFun h1 ∅
    rw [parity_mulVec, card_empty, pow_zero, one_mul, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one] at h2
    simp only [hf, zero_mul, sub_zero, add_zero, htr, ofReal_re]
    exact_mod_cast h2.symm
  have h1 : f 1 = 1 := by
    refine (hval 1).resolve_right fun hneg => ?_
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hcont
      (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) by rw [h0, hneg]; norm_num)
    rcases hval t with h | h <;> rw [h] at ht0 <;> norm_num at ht0
  obtain ⟨_, σ, _, _, _, htr, _⟩ := exists_fock_basis_parity (N := N) J h hs
  simp only [hf, one_mul, sub_self, zero_add, htr, ofReal_re] at h1
  rw [htr, h1, ofReal_one]

/-- **The spectrum of the quadratic Hamiltonian** of either closing sign: a basis of states with
the particles `S`, of the energy `∑_(k ∈ S) ε̃_k - ∑_k ε̃_k / 2` and the fermion parity
`(-1)^|S|`. -/
theorem exists_fock_spectral_basis (hJ : 0 < J) (hh : 0 ≤ h) {s : ℕ} (hs : s < 2) :
    ∃ b : Module.Basis (Finset (Fin N)) ℂ (Finset (Fin N) → ℂ),
      (∀ S, fockHamiltonian (fun _ => J) (fun _ => h) s *ᵥ b S
          = ((∑ k ∈ S, modeEnergy J h s N k - (∑ k, modeEnergy J h s N k) / 2 : ℝ) : ℂ) • b S)
        ∧ ∀ S, parity N *ᵥ b S = (-1 : ℂ) ^ S.card • b S := by
  obtain ⟨b, σ, _, hH, hP, htr, _⟩ := exists_fock_basis_parity (N := N) J h hs
  have hσ : σ = 1 := by
    have := htr.symm.trans (trace_parity_vacuumProjector (N := N) hJ hh hs)
    exact_mod_cast this
  refine ⟨b, hH, fun S => ?_⟩
  rw [hP, hσ, one_mul, ofReal_pow, ofReal_neg, ofReal_one]

/-- The closing sign of the sector with the states `S`: antiperiodic momenta (`s = 1`) for an even
number of particles, periodic ones (`s = 0`) for an odd number. -/
def ringSector (S : Finset (Fin N)) : ℕ := if Even S.card then 1 else 0

/-- The energy `∑_(k ∈ S) ε̃_k - ∑_k ε̃_k / 2` of the ring, with the momenta of the sector of
`S`. -/
noncomputable def ringLevel (J h : ℝ) (N : ℕ) (S : Finset (Fin N)) : ℝ :=
  ∑ k ∈ S, modeEnergy J h (ringSector S) N k - (∑ k, modeEnergy J h (ringSector S) N k) / 2

/-- **The diagonalization of the ring**: a basis of eigenstates of
`-J ∑ σᶻσᶻ - h ∑ σˣ`, labelled by the sets `S` of momenta, with the energies `ringLevel` and the
value `(-1)^|S|` of the spin reversal. -/
theorem exists_ring_spectral_basis (hJ : 0 < J) (hh : 0 ≤ h) :
    ∃ b : Module.Basis (Finset (Fin N)) ℂ (Finset (Fin N) → ℂ),
      (∀ S, (chainHamiltonian (fun _ => J) (fun _ => h)).map Complex.ofReal *ᵥ b S
          = (ringLevel J h N S : ℂ) • b S)
        ∧ ∀ S T, b S Tᶜ = (-1) ^ S.card * b S T := by
  set W := charMatrix N with hW
  have hsec : ∀ S : Finset (Fin N), ringSector S < 2 := fun S => by
    unfold ringSector
    split_ifs <;> omega
  have hsign : ∀ S : Finset (Fin N), ((-1 : ℂ)) ^ (ringSector S + 1) = (-1) ^ S.card := by
    intro S
    unfold ringSector
    split_ifs with he
    · rw [he.neg_one_pow, one_add_one_eq_two, neg_one_sq]
    · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, zero_add, pow_one]
  choose F hF using fun s : Fin 2 =>
    exists_fock_spectral_basis (N := N) (s := (s : ℕ)) hJ hh s.isLt
  set ψ : Finset (Fin N) → (Finset (Fin N) → ℂ) := fun S => F ⟨ringSector S, hsec S⟩ S with hψ
  set g : Finset (Fin N) → (Finset (Fin N) → ℂ) := fun S => (2 ^ N : ℂ)⁻¹ • (W *ᵥ ψ S) with hg
  have hWg : ∀ S, W *ᵥ g S = ψ S := fun S => by
    simp only [hg, hW]
    rw [mulVec_smul, mulVec_mulVec, charMatrix_mul_self, smul_mulVec, one_mulVec,
      inv_smul_smul₀ (pow_ne_zero _ two_ne_zero)]
  have hpar : ∀ S T, g S Tᶜ = (-1) ^ S.card * g S T := by
    intro S T
    have hP : ∀ U : Finset (Fin N), (-1) ^ U.card * ψ S U = (-1) ^ S.card * ψ S U := fun U => by
      have := congrFun ((hF ⟨ringSector S, hsec S⟩).2 S) U
      simpa only [parity_mulVec, Pi.smul_apply, smul_eq_mul] using this
    simp only [hg, hW, Pi.smul_apply, charMatrix_mulVec_apply, smul_eq_mul]
    rw [mul_left_comm, mul_sum (a := (-1) ^ S.card)]
    congr 1
    refine sum_congr rfl fun U _ => ?_
    rw [rowChar_comm, rowChar_compl, rowChar_comm]
    push_cast
    linear_combination (rowChar T U : ℂ) * hP U
  have heig : ∀ S, (chainHamiltonian (fun _ : Fin N => J) (fun _ => h)).map Complex.ofReal *ᵥ g S
      = (ringLevel J h N S : ℂ) • g S := by
    intro S
    refine charMatrix_mulVec_injective N ?_
    have h1 := fockHamiltonian_mulVec_charMatrix (J := fun _ : Fin N => J) (h := fun _ => h)
      (ringSector S) (g := g S) (fun T => by rw [hsign, hpar])
    dsimp only
    rw [← hW] at h1 ⊢
    refine h1.symm.trans ?_
    rw [hWg, mulVec_smul, hWg]
    exact (hF ⟨ringSector S, hsec S⟩).1 S
  have hli : LinearIndependent ℂ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc S₀
    -- the states of even and of odd particle number are independent
    set part : ℕ → (Finset (Fin N) → ℂ) := fun s =>
      ∑ S ∈ univ.filter (fun S => ringSector S = s), c S • g S with hpart
    have hsum : part 1 + part 0 = 0 := by
      have h01 : (univ.filter fun S : Finset (Fin N) => ringSector S = 0)
          = univ.filter fun S : Finset (Fin N) => ¬ringSector S = 1 := by
        refine filter_congr fun S _ => ?_
        have := hsec S
        omega
      simp only [hpart]
      rw [h01, sum_filter_add_sum_filter_not, hc]
    have hpp : ∀ s < 2, ∀ T, part s Tᶜ = (-1) ^ (s + 1) * part s T := by
      intro s _ T
      simp only [hpart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [← (mem_filter.mp hS).2, hsign, hpar, mul_left_comm]
    have hzero : ∀ s < 2, part s = 0 := by
      have h10 : part 1 = 0 := by
        funext T
        have h1 := congrFun hsum T
        have h2 := congrFun hsum Tᶜ
        rw [Pi.add_apply, Pi.zero_apply] at h1 h2
        rw [hpp 1 one_lt_two, hpp 0 two_pos] at h2
        rw [Pi.zero_apply]
        linear_combination (h1 + h2) / 2
      intro s hs
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hs) with rfl | rfl
      · rwa [h10, zero_add] at hsum
      · exact h10
    have hsS := hsec S₀
    have h1 : ∑ S ∈ univ.filter (fun S => ringSector S = ringSector S₀),
        c S • F ⟨ringSector S₀, hsS⟩ S = 0 := by
      have := congrArg (fun v => W *ᵥ v) (hzero _ hsS)
      simp only [hpart, mulVec_sum, mulVec_smul, mulVec_zero] at this
      rw [← this]
      refine sum_congr rfl fun S hS => ?_
      rw [hWg, hψ]
      congr 3
      exact Fin.ext (mem_filter.mp hS).2.symm
    have h2 := linearIndependent_iff'.mp (F ⟨ringSector S₀, hsS⟩).linearIndependent
      (univ.filter fun S => ringSector S = ringSector S₀) c h1
    exact h2 S₀ (mem_filter.mpr ⟨mem_univ _, rfl⟩)
  have hfr : Fintype.card (Finset (Fin N)) = Module.finrank ℂ (Finset (Fin N) → ℂ) :=
    (Module.finrank_fintype_fun_eq_card ℂ).symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hfr, fun S => ?_, fun S T => ?_⟩
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact heig S
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact hpar S T

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
