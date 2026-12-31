module

public import PhysicsMath.NuclearPhysics.Pairing.Quasispin
public import PhysicsMath.QuantumMechanics.AngularMomentum.Spectrum

/-!
# The spectrum of the pairing force in one shell

Because the pairing Hamiltonian is made of the quasispin (`Pairing/Quasispin.lean`), **the energies
are `-(G/4)(N - ν)(2Ω - N - ν + 2)`** with the number `N` of nucleons and the seniority `ν`
(Racah), which is defined here through the length `(Ω - ν)/2` of the quasispin; the lowest state of
such a multiplet has `ν` nucleons and no pair that `S₋` could remove. The ground state has `ν = 0`
for even and `ν = 1` for odd `N`, the first excited state of an even nucleus lies `GΩ` higher, and
nuclei with even numbers of nucleons are more strongly bound.

## Physical assumptions
Those of `Pairing/Quasispin.lean`: fermions, and the model Hamiltonian `-G S₊ S₋` of one shell.

## Main definitions
- `seniorityEnergy Ω G n ν`

## Main results
- `exists_seniority_of_energy`: every energy is a seniority energy
- `exists_seniority_eigenstate`: each of these values occurs
- `ground_energy`, `first_excited_even`, `odd_even_staggering_even`, `odd_even_staggering_odd`

## Not covered
Several shells of different energies (the model of Richardson and Gaudin), other forces than
pairing, the degeneracies of the levels, and the approximation of Bardeen, Cooper and Schrieffer.

## References
- G. Racah, *Theory of Complex Spectra. III*, Phys. Rev. **63**, 367 (1943),
  doi 10.1103/PhysRev.63.367
- A. K. Kerman, *Pairing forces and nuclear collective motion*, Ann. Phys. **12**, 300 (1961),
  doi 10.1016/0003-4916(61)90008-2
-/

@[expose] public section

open Matrix Finset PhysicsMath.CondensedMatter.HubbardModel
  PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics
  PhysicsMath.QuantumMechanics.AngularMomentum

namespace PhysicsMath.NuclearPhysics

variable {Ω n ν : ℕ} {G : ℝ} {ψ : ModeSet Ω → ℂ}

/-- The eigenvalues of `S_z` on the Fock states are at most `Ω/2`. -/
private theorem le_of_third_eigenvalue {w : EuclideanSpace ℂ (ModeSet Ω)} {x : ℝ} (hw0 : w ≠ 0)
    (hw : (pairQuasispin Ω).J 2 w = (x : ℂ) • w) : x ≤ Ω / 2 := by
  have hw' : pairSz Ω *ᵥ (WithLp.ofLp w) = (x : ℂ) • WithLp.ofLp w := by
    have e := pairQuasispin_third (WithLp.ofLp w)
    rw [WithLp.toLp_ofLp, hw] at e
    exact (congrArg WithLp.ofLp e).symm
  obtain ⟨S, hS⟩ : ∃ S, WithLp.ofLp w S ≠ 0 :=
    Function.ne_iff.1 fun e => hw0 (WithLp.ofLp_injective 2 e)
  have e := congrFun hw' S
  rw [pairSz, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at e
  have e2 := mul_right_cancel₀ hS e
  have e3 : ((S.card : ℝ) - Ω) / 2 = x :=
    Complex.ofReal_injective (by push_cast at e2 ⊢; exact e2)
  have hcard : S.card ≤ Ω * 2 := card_le_univ S |>.trans_eq (Fintype.card_fin _)
  have : (S.card : ℝ) ≤ Ω * 2 := by exact_mod_cast hcard
  linarith

/-! ### The spectrum -/

/-- The energy `-(G/4)(n - ν)(2Ω - n - ν + 2)` of `n` nucleons with the seniority `ν`. -/
noncomputable def seniorityEnergy (Ω : ℕ) (G : ℝ) (n ν : ℕ) : ℝ :=
  -(G / 4) * ((n - ν) * (2 * Ω - n - ν + 2))

/-- **Every eigenvalue of `S₊ S₋`** on states with `n` nucleons is `(n - ν)(2Ω - n - ν + 2)/4`
with a seniority `ν ≤ min(n, 2Ω - n)` of the parity of `n`. -/
theorem exists_seniority_of_eigenvalue {c : ℂ} (h0 : ψ ≠ 0) (hn : HasNucleonNumber ψ n)
    (h : (pairRaise Ω * (pairRaise Ω)ᴴ) *ᵥ ψ = c • ψ) :
    ∃ ν : ℕ, ν ≤ n ∧ n + ν ≤ 2 * Ω ∧ Even (n - ν) ∧
      c = ((((n : ℝ) - ν) * (2 * Ω - n - ν + 2) / 4 : ℝ) : ℂ) := by
  set M : ℂ := (((n : ℝ) - Ω) / 2 : ℂ) with hM
  set v : EuclideanSpace ℂ (ModeSet Ω) := WithLp.toLp 2 ψ with hv
  have hv0 : v ≠ 0 := by simpa [hv] using h0
  have hz := pairSz_mulVec_eq hn
  have hsq : (pairQuasispin Ω).sq v = (c + M * M - M) • v := by
    rw [hv, pairQuasispin_sq, h, hz, mulVec_smul, hz, smul_smul, sub_smul, add_smul]
    rfl
  obtain ⟨m, hm⟩ := (pairQuasispin Ω).exists_sq_eq_casimir hv0 hsq
  have h3 : (pairQuasispin Ω).J 2 v = M • v := by
    rw [hv, pairQuasispin_third, hz]
    rfl
  obtain ⟨k, hk, hMk⟩ := ((pairQuasispin Ω).third_eigenvalue_iff ⟨v, hv0, hm ▸ hsq⟩ M).1
    ⟨v, hv0, hm ▸ hsq, h3⟩
  have hMr : ((n : ℝ) - Ω) / 2 = m / 2 - k := by
    have e : M = (((n : ℝ) - Ω) / 2 : ℝ) := by
      rw [hM]
      push_cast
      ring
    rw [e, one_mul] at hMk
    exact_mod_cast hMk
  -- the largest value of `S_z` shows that `j ≤ Ω/2`
  have hmΩ : m ≤ Ω := by
    obtain ⟨w, hw0, -, hw⟩ := ((pairQuasispin Ω).third_eigenvalue_iff (n := m) ⟨v, hv0, hm ▸ hsq⟩
      (((m : ℝ) / 2 : ℝ) : ℂ)).2 ⟨0, Nat.zero_le _, by simp⟩
    have := le_of_third_eigenvalue hw0 hw
    have : (m : ℝ) ≤ Ω := by linarith
    exact_mod_cast this
  have hnat : n + 2 * k = Ω + m := by
    have e : (n : ℝ) + 2 * k = Ω + m := by linarith
    exact_mod_cast e
  refine ⟨Ω - m, by omega, by omega, ⟨m - k, by omega⟩, ?_⟩
  have hc : c = (casimir 1 m) - M * M + M := by
    rw [← hm]
    ring
  rw [hc, casimir, hM, Nat.cast_sub hmΩ]
  have e : (n : ℝ) = Ω + m - 2 * k := by
    have : (n : ℝ) + 2 * k = Ω + m := by exact_mod_cast hnat
    linarith
  rw [e]
  push_cast
  ring

/-- A state of `ν` unpaired nucleons without pairs: the states `m` of the first `ν` places. -/
private theorem exists_unpaired_state (hν : ν ≤ Ω) :
    ∃ b : ModeSet Ω → ℂ, b ≠ 0 ∧ HasNucleonNumber b ν ∧ (pairRaise Ω)ᴴ *ᵥ b = 0 := by
  set B : ModeSet Ω := (univ.filter fun x : Fin Ω => (x : ℕ) < ν).image fun x => mode (x, 0)
    with hB
  have hBcard : B.card = ν := by
    rw [hB, card_image_of_injective _ fun a b h => (Prod.mk.inj (finProdFinEquiv.injective h)).1,
      Fin.card_filter_val_lt, min_eq_right hν]
  have hB1 : ∀ x : Fin Ω, mode (x, 1) ∉ B := by
    intro x hx
    obtain ⟨y, -, hy⟩ := mem_image.1 hx
    exact zero_ne_one (Prod.mk.inj (finProdFinEquiv.injective hy)).2
  refine ⟨occupationKet B, occupationKet_ne_zero B, fun S hS => ?_, ?_⟩
  · have : S = B := by
      by_contra h
      exact hS (Pi.single_eq_of_ne h _)
    rw [this, hBcard]
  · rw [pairRaise_eq_sum, conjTranspose_sum, sum_mulVec]
    refine sum_eq_zero fun x _ => ?_
    have hct : (pairCreate x)ᴴ = -(electron (x, 0) * electron (x, 1)) := by
      rw [pairCreate, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_conjTranspose]
      exact eq_neg_of_add_eq_zero_left (isAnticommuting_electron.anticomm _ _)
    rw [hct, neg_mulVec, ← mulVec_mulVec, electron_mulVec_ket (x, 1), ite_eq_right (hB1 x),
      mulVec_zero, neg_zero]

/-- The states `J₊^k v` over a lowest vector `v` of an angular momentum with `2j = d`. -/
private theorem raise_pow_lowest {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Triple 1 H) {v : H} {j : ℝ} {d k : ℕ} (hd : 2 * j = d) (hk : k ≤ d)
    (hv : v ≠ 0) (hlow : A.lower v = 0) (hsq0 : A.sq v = ((j * (j + 1) : ℝ) : ℂ) • v)
    (h30 : A.J 2 v = ((-j : ℝ) : ℂ) • v) :
    (A.raise ^ k) v ≠ 0 ∧ A.J 2 ((A.raise ^ k) v) = (((k : ℝ) - j : ℝ) : ℂ) • (A.raise ^ k) v
      ∧ A.raise (A.lower ((A.raise ^ k) v))
        = (((k : ℝ) * (2 * j - k + 1) : ℝ) : ℂ) • (A.raise ^ k) v := by
  set w : ℕ → H := fun i => (A.raise ^ i) v with hw
  have hraise : ∀ i, w (i + 1) = A.raise (w i) := fun i => by
    simp only [hw]
    rw [pow_succ', mul_apply_eq_comp]
  have h0 : w 0 = v := rfl
  change w k ≠ 0 ∧ A.J 2 (w k) = _ • w k ∧ A.raise (A.lower (w k)) = _ • w k
  have hsq : ∀ i, A.sq (w i) = ((j * (j + 1) : ℝ) : ℂ) • w i := by
    intro i
    induction i with
    | zero => exact hsq0
    | succ i ih =>
      rw [hraise, ← mul_apply_eq_comp, A.commute_sq_raise.eq, mul_apply_eq_comp, ih, map_smul]
  have h3 : ∀ i, A.J 2 (w i) = (((i : ℝ) - j : ℝ) : ℂ) • w i := by
    intro i
    induction i with
    | zero => simpa [h0] using h30
    | succ i ih =>
      rw [hraise, A.third_raise_apply, ih, map_smul, Complex.ofReal_one, one_smul]
      push_cast
      module
  have hld : ∀ i, A.lower (w (i + 1))
      = ((((i : ℝ) + 1) * (2 * j - i) : ℝ) : ℂ) • w i := by
    intro i
    rw [hraise, ← mul_apply_eq_comp, A.lower_mul_raise, sub_apply, sub_apply, mul_apply_eq_comp,
      smul_apply, hsq, h3, map_smul, h3, smul_smul, smul_smul, ← sub_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  have hne : ∀ i, i ≤ d → w i ≠ 0 := by
    intro i
    induction i with
    | zero => exact fun _ => hv
    | succ i ih =>
      intro hi hzero
      have h := hld i
      rw [hzero, map_zero] at h
      have hc : (((i : ℝ) + 1) * (2 * j - i) : ℝ) ≠ 0 := by
        have : (i : ℝ) < d := by exact_mod_cast hi
        rw [hd]
        exact mul_ne_zero (by positivity) (sub_pos.2 this).ne'
      exact ih (by omega) ((smul_eq_zero.1 h.symm).resolve_left (by exact_mod_cast hc))
  refine ⟨hne k hk, h3 k, ?_⟩
  cases k with
  | zero => rw [h0, hlow, map_zero]; simp
  | succ i =>
    rw [hld, map_smul, ← hraise]
    congr 1
    push_cast
    ring

/-- Each value of the seniority occurs. -/
private theorem exists_eigenstate_pairRaise (hν : ν ≤ n) (hνΩ : n + ν ≤ 2 * Ω)
    (he : Even (n - ν)) :
    ∃ ψ : ModeSet Ω → ℂ, ψ ≠ 0 ∧ HasNucleonNumber ψ n ∧
      (pairRaise Ω * (pairRaise Ω)ᴴ) *ᵥ ψ
        = ((((n : ℝ) - ν) * (2 * Ω - n - ν + 2) / 4 : ℝ) : ℂ) • ψ := by
  obtain ⟨k, hk⟩ := he
  have hνΩ' : ν ≤ Ω := by omega
  obtain ⟨b, hb0, hbn, hlow⟩ := exists_unpaired_state hνΩ'
  set j : ℝ := ((Ω : ℝ) - ν) / 2 with hj
  have h2j : 2 * j = ((Ω - ν : ℕ) : ℝ) := by
    rw [hj, Nat.cast_sub hνΩ']
    ring
  have hlow0 : (pairQuasispin Ω).lower (WithLp.toLp 2 b) = 0 := by
    rw [pairQuasispin_lower, toEuclideanCLM_toLp, hlow]
    rfl
  have hsq0 : (pairQuasispin Ω).sq (WithLp.toLp 2 b)
      = ((j * (j + 1) : ℝ) : ℂ) • WithLp.toLp 2 b := by
    rw [pairQuasispin_sq, ← mulVec_mulVec, hlow, mulVec_zero, zero_add, pairSz_mulVec_eq hbn,
      mulVec_smul, pairSz_mulVec_eq hbn, smul_smul, ← sub_smul, WithLp.toLp_smul]
    congr 1
    rw [hj]
    push_cast
    ring
  have h30 : (pairQuasispin Ω).J 2 (WithLp.toLp 2 b) = ((-j : ℝ) : ℂ) • WithLp.toLp 2 b := by
    rw [pairQuasispin_third, pairSz_mulVec_eq hbn, WithLp.toLp_smul]
    congr 1
    rw [hj]
    push_cast
    ring
  obtain ⟨hne, h3, key⟩ := raise_pow_lowest (pairQuasispin Ω) (k := k) h2j (by omega)
    (fun h => hb0 (congrArg WithLp.ofLp h)) hlow0 hsq0 h30
  set v := ((pairQuasispin Ω).raise ^ k) (WithLp.toLp 2 b) with hv
  set ψ : ModeSet Ω → ℂ := WithLp.ofLp v with hψ
  have hψv : WithLp.toLp 2 ψ = v := rfl
  refine ⟨ψ, fun h => hne (WithLp.ofLp_injective 2 h), fun S hS => ?_, ?_⟩
  · have e := pairQuasispin_third ψ
    rw [hψv, h3] at e
    have e2 := congrFun (congrArg WithLp.ofLp e) S
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, pairSz, mulVec_diagonal] at e2
    have e3 := mul_right_cancel₀ hS e2
    have e4 : (k : ℝ) - j = ((S.card : ℝ) - Ω) / 2 := by exact_mod_cast e3
    have : (S.card : ℝ) = ν + 2 * k := by
      rw [hj] at e4
      linarith
    have : S.card = ν + 2 * k := by exact_mod_cast this
    omega
  · have hn : (n : ℝ) = ν + 2 * k := by
      have : n = ν + 2 * k := by omega
      exact_mod_cast this
    have e : WithLp.toLp 2 ((pairRaise Ω * (pairRaise Ω)ᴴ) *ᵥ ψ)
        = (pairQuasispin Ω).raise ((pairQuasispin Ω).lower v) := by
      rw [pairQuasispin_raise, pairQuasispin_lower, ← hψv, toEuclideanCLM_toLp,
        toEuclideanCLM_toLp, mulVec_mulVec]
    rw [key] at e
    have e2 := congrArg WithLp.ofLp e
    rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, ← hψ] at e2
    rw [e2]
    congr 2
    rw [hj, hn]
    ring

/-- **The energies of the pairing Hamiltonian** (Racah): every energy of `n` nucleons is a
seniority energy. -/
theorem exists_seniority_of_energy {E : ℝ} (hG : G ≠ 0) (h0 : ψ ≠ 0) (hn : HasNucleonNumber ψ n)
    (h : pairingHamiltonian Ω G *ᵥ ψ = (E : ℂ) • ψ) :
    ∃ ν : ℕ, ν ≤ n ∧ n + ν ≤ 2 * Ω ∧ Even (n - ν) ∧ E = seniorityEnergy Ω G n ν := by
  have hG' : (-G : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hG)
  have h' : (pairRaise Ω * (pairRaise Ω)ᴴ) *ᵥ ψ = (((-E / G : ℝ)) : ℂ) • ψ := by
    rw [pairingHamiltonian, smul_mulVec] at h
    refine smul_right_injective _ hG' ?_
    simp only
    rw [h, smul_smul]
    congr 1
    have : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hG
    push_cast
    field_simp
  obtain ⟨ν, h1, h2, h3, h4⟩ := exists_seniority_of_eigenvalue h0 hn h'
  refine ⟨ν, h1, h2, h3, ?_⟩
  have h5 := Complex.ofReal_injective h4
  rw [div_eq_iff hG] at h5
  rw [seniorityEnergy]
  linear_combination -h5

/-- **Each seniority energy occurs.** -/
theorem exists_seniority_eigenstate (G : ℝ) (hν : ν ≤ n) (hνΩ : n + ν ≤ 2 * Ω)
    (he : Even (n - ν)) :
    ∃ ψ : ModeSet Ω → ℂ, ψ ≠ 0 ∧ HasNucleonNumber ψ n ∧
      pairingHamiltonian Ω G *ᵥ ψ = (seniorityEnergy Ω G n ν : ℂ) • ψ := by
  obtain ⟨ψ, h0, hn, h⟩ := exists_eigenstate_pairRaise hν hνΩ he
  refine ⟨ψ, h0, hn, ?_⟩
  rw [pairingHamiltonian, smul_mulVec, h, smul_smul, seniorityEnergy]
  congr 1
  push_cast
  ring

/-! ### Consequences -/

/-- The seniority energy increases with the seniority. -/
theorem seniorityEnergy_mono (hG : 0 ≤ G) {μ : ℕ} (hμν : μ ≤ ν) (hν : ν ≤ n)
    (hνΩ : n + ν ≤ 2 * Ω) : seniorityEnergy Ω G n μ ≤ seniorityEnergy Ω G n ν := by
  have h1 : (μ : ℝ) ≤ ν := by exact_mod_cast hμν
  have h2 : (ν : ℝ) ≤ n := by exact_mod_cast hν
  have h3 : (n : ℝ) + ν ≤ 2 * Ω := by exact_mod_cast hνΩ
  have key : 0 ≤ ((ν : ℝ) - μ) * (2 * Ω - μ - ν + 2) :=
    mul_nonneg (sub_nonneg.2 h1) (by linarith)
  have h4 := mul_nonneg hG key
  unfold seniorityEnergy
  linear_combination h4 / 4

/-- **The ground state** of `n` nucleons has the seniority `0` for even and `1` for odd `n`: its
energy occurs, and no energy is smaller. -/
theorem ground_energy (hG : 0 < G) (hn : n ≤ 2 * Ω) :
    (∃ ψ : ModeSet Ω → ℂ, ψ ≠ 0 ∧ HasNucleonNumber ψ n ∧
      pairingHamiltonian Ω G *ᵥ ψ = (seniorityEnergy Ω G n (n % 2) : ℂ) • ψ) ∧
    ∀ (E : ℝ) (ψ : ModeSet Ω → ℂ), ψ ≠ 0 → HasNucleonNumber ψ n →
      pairingHamiltonian Ω G *ᵥ ψ = (E : ℂ) • ψ → seniorityEnergy Ω G n (n % 2) ≤ E := by
  refine ⟨exists_seniority_eigenstate G (Nat.mod_le n 2) (by omega)
    ⟨n / 2, by omega⟩, fun E ψ h0 hN h => ?_⟩
  obtain ⟨ν, h1, h2, h3, rfl⟩ := exists_seniority_of_energy hG.ne' h0 hN h
  obtain ⟨k, hk⟩ := h3
  exact seniorityEnergy_mono hG.le (by omega) h1 h2

/-- **The gap of an even nucleus**: for even `n` with `0 < n < 2Ω` the first excited energy lies
`GΩ` above the ground state, whatever `n` is. -/
theorem first_excited_even (hG : 0 < G) (he : Even n) (h0 : 0 < n) (hn : n < 2 * Ω) :
    (∃ ψ : ModeSet Ω → ℂ, ψ ≠ 0 ∧ HasNucleonNumber ψ n ∧
      pairingHamiltonian Ω G *ᵥ ψ = ((seniorityEnergy Ω G n 0 + G * Ω : ℝ) : ℂ) • ψ) ∧
    ∀ (E : ℝ) (ψ : ModeSet Ω → ℂ), ψ ≠ 0 → HasNucleonNumber ψ n →
      pairingHamiltonian Ω G *ᵥ ψ = (E : ℂ) • ψ →
        E = seniorityEnergy Ω G n 0 ∨ seniorityEnergy Ω G n 0 + G * Ω ≤ E := by
  obtain ⟨m, hm⟩ := he
  have h2 : seniorityEnergy Ω G n 2 = seniorityEnergy Ω G n 0 + G * Ω := by
    simp only [seniorityEnergy, Nat.cast_zero, Nat.cast_ofNat]
    ring
  refine ⟨h2 ▸ exists_seniority_eigenstate G (by omega) (by omega) ⟨m - 1, by omega⟩,
    fun E ψ hψ hN h => ?_⟩
  obtain ⟨ν, h1, h3, ⟨k, hk⟩, rfl⟩ := exists_seniority_of_energy hG.ne' hψ hN h
  rcases Nat.eq_zero_or_pos ν with hν | hν
  · exact Or.inl (by rw [hν])
  · exact Or.inr (h2 ▸ seniorityEnergy_mono hG.le (by omega) h1 h3)

/-- **Odd-even staggering**, even `n`: `E(n+1) + E(n-1) - 2 E(n) = G (Ω + 1)` for the ground
state energies of `ground_energy`. -/
theorem odd_even_staggering_even (Ω : ℕ) (G : ℝ) (he : Even n) (h0 : 0 < n) :
    seniorityEnergy Ω G (n + 1) ((n + 1) % 2) + seniorityEnergy Ω G (n - 1) ((n - 1) % 2)
      - 2 * seniorityEnergy Ω G n (n % 2) = G * (Ω + 1) := by
  obtain ⟨m, hm⟩ := he
  have h1 : (n + 1) % 2 = 1 := by omega
  have h2 : (n - 1) % 2 = 1 := by omega
  have h3 : n % 2 = 0 := by omega
  simp only [h1, h2, h3, seniorityEnergy, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0.ne'),
    Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  ring

/-- **Odd-even staggering**, odd `n`: `E(n+1) + E(n-1) - 2 E(n) = -GΩ`. -/
theorem odd_even_staggering_odd (Ω : ℕ) (G : ℝ) (ho : Odd n) :
    seniorityEnergy Ω G (n + 1) ((n + 1) % 2) + seniorityEnergy Ω G (n - 1) ((n - 1) % 2)
      - 2 * seniorityEnergy Ω G n (n % 2) = -(G * Ω) := by
  obtain ⟨m, hm⟩ := ho
  have h1 : (n + 1) % 2 = 0 := by omega
  have h2 : (n - 1) % 2 = 0 := by omega
  have h3 : n % 2 = 1 := by omega
  simp only [h1, h2, h3, seniorityEnergy, Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  ring

end PhysicsMath.NuclearPhysics
