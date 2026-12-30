module

public import PhysicsMath.QuantumMechanics.ManyElectrons.HartreeFockEquation

/-!
# Lieb's variational principle

For a repulsion `W ≥ 0`, mixing does not help: for every Hermitian `γ` with `0 ≤ γ ≤ 1` and
`tr γ = N` there are `N` orthonormal orbitals with `ℰ(ΦΦᴴ) ≤ ℰ(γ)`. So one may minimize the
functional of Hartree and Fock over all such `γ`, and `ℰ(γ)` is still an upper bound for the ground
state energy, although `γ` need not come from a Slater determinant.

The reason: moving occupation from one eigenvector of `γ` to another, the energy is concave.

## Physical assumptions
Those of `HartreeFock.lean`, and the interaction is repulsive, `W ≥ 0`.

## Main results
- `exists_orbitals_hartreeFockEnergy_le`: **Lieb's variational principle**
- `IsHartreeFockMinimum.le_of_densityMatrix`, `groundEnergy_le_of_densityMatrix`

## References
- E. H. Lieb, *Variational Principle for Many-Fermion Systems*, Phys. Rev. Lett. 46, 457 (1981)
- V. Bach, E. H. Lieb, M. Loss, J. P. Solovej, *There are no unfilled shells in unrestricted
  Hartree-Fock theory*, Phys. Rev. Lett. 72, 2981 (1994)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open Finset Matrix
open scoped ComplexConjugate ComplexOrder

variable {N : ℕ} {X : Type*} [Fintype X] [DecidableEq X] {h γ U : Matrix X X ℂ} {W : X → X → ℝ}

/-- The density matrix with the eigenvectors `U` and the occupation numbers `n`. -/
private noncomputable def occupied (U : Matrix X X ℂ) (n : X → ℝ) : Matrix X X ℂ :=
  U * diagonal (fun a => (n a : ℂ)) * Uᴴ

private theorem occupied_add_smul (U : Matrix X X ℂ) (m k : X → ℝ) (r : ℝ) :
    occupied U (m + r • k) = occupied U m + (r : ℂ) • occupied U k := by
  have e : (diagonal fun c => (((m + r • k) c : ℝ) : ℂ))
      = diagonal (fun c => (m c : ℂ)) + (r : ℂ) • diagonal fun c => (k c : ℂ) := by
    rw [← diagonal_smul, diagonal_add]
    congr 1
    funext c
    simp
  rw [occupied, occupied, occupied, e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- The exchange of the change of density that moves occupation between two orbitals is not
negative, so that the second order term of the energy is not positive. -/
private theorem re_exchangeForm_move_nonpos (hW : ∀ x y, W x y = W y x) (h0 : ∀ x y, 0 ≤ W x y)
    (U : Matrix X X ℂ) (a b : X) :
    (exchangeForm W (occupied U (Pi.single a 1 - Pi.single b 1))
      (occupied U (Pi.single a 1 - Pi.single b 1))).re ≤ 0 := by
  set d : Matrix X X ℂ := occupied U (Pi.single a 1 - Pi.single b 1) with hd
  set P : X → Matrix X X ℂ := fun c => Matrix.of fun x y => U x c * conj (U y c) with hP
  have single : ∀ c, occupied U (Pi.single c 1) = P c := by
    intro c
    ext x y
    rw [occupied, Matrix.mul_apply]
    simp only [mul_diagonal, Pi.single_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true, conjTranspose_apply, hP, of_apply, Complex.star_def]
  have split : d = P a - P b := by
    have := occupied_add_smul U (Pi.single a 1) (Pi.single b 1) (-1)
    rw [neg_one_smul, ← sub_eq_add_neg, single, single] at this
    rw [hd, this]
    simp [sub_eq_add_neg]
  have self : ∀ c, exchangeForm W (P c) (P c) = 0 := by
    intro c
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    simp only [hP, of_apply]
    ring
  have cross : 0 ≤ (exchangeForm W (P a) (P b)).re := by
    have le := exchangeIntegral_le_coulombIntegral hW h0 (fun x => U x a) (fun x => U x b)
    have e : exchangeForm W (P a) (P b)
        = (coulombIntegral W (fun x => U x a) (fun x => U x b) : ℂ)
          - conj (exchangeIntegral W (fun x => U x a) (fun x => U x b) : ℂ) := by
      rw [coe_exchangeIntegral hW, coulombIntegral]
      simp only [exchangeForm, Complex.ofReal_sum, map_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [hP, of_apply, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.ofReal_mul,
        Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [e, Complex.conj_ofReal, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    exact sub_nonneg.2 le
  have e : exchangeForm W d d = exchangeForm W (P a) (P a) - exchangeForm W (P a) (P b)
      - exchangeForm W (P b) (P a) + exchangeForm W (P b) (P b) := by
    simp only [split, exchangeForm, Matrix.sub_apply, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e, self, self, exchangeForm_comm hW (P b), zero_sub, add_zero, Complex.sub_re,
    Complex.neg_re]
  linarith

/-- Moving occupation between two orbitals, the energy is concave. -/
private theorem energy_move_le (hW : ∀ x y, W x y = W y x) (h0 : ∀ x y, 0 ≤ W x y)
    (h : Matrix X X ℂ) (U : Matrix X X ℂ) (n : X → ℝ) (a b : X) {s t : ℝ} (hs : s < 0)
    (ht : 0 < t) :
    let n' : ℝ → X → ℝ := fun r => n + r • (Pi.single a 1 - Pi.single b 1)
    hartreeFockEnergy h W (occupied U (n' s)) ≤ hartreeFockEnergy h W (occupied U n)
      ∨ hartreeFockEnergy h W (occupied U (n' t)) ≤ hartreeFockEnergy h W (occupied U n) := by
  intro n'
  set d : Matrix X X ℂ := occupied U (Pi.single a 1 - Pi.single b 1) with hd
  have form : ∀ (r : ℝ) (A : Matrix X X ℂ),
      exchangeForm W ((r : ℂ) • A) ((r : ℂ) • A) = (r : ℂ) ^ 2 * exchangeForm W A A := by
    intro r A
    simp only [exchangeForm, Matrix.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have second : (exchangeForm W d d).re ≤ 0 := re_exchangeForm_move_nonpos hW h0 U a b
  set L : ℝ := (trace (fockMatrix h W (occupied U n) * d)).re with hL
  set c : ℝ := (exchangeForm W d d).re / 2 with hc
  have c0 : c ≤ 0 := by
    rw [hc]
    linarith
  have quad : ∀ r : ℝ, hartreeFockEnergy h W (occupied U (n' r))
      = hartreeFockEnergy h W (occupied U n) + r * L + r ^ 2 * c := by
    intro r
    simp only [n']
    rw [occupied_add_smul, ← hd, hartreeFockEnergy_add hW, form, Matrix.mul_smul, trace_smul,
      smul_eq_mul,
      Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul, hL, hc]
    ring
  rcases le_total L 0 with hl | hl
  · refine .inr ?_
    rw [quad]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hl,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) c0]
  · refine .inl ?_
    rw [quad]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hs.le hl,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) c0]

/-- If the occupation numbers add up to a whole number and one of them is fractional, then so is
a second one. -/
private theorem exists_second_fractional {n : X → ℝ} (hn : ∀ a, 0 ≤ n a ∧ n a ≤ 1)
    (hs : ∑ a, n a = N) {a : X} (a0 : n a ≠ 0) (a1 : n a ≠ 1) :
    ∃ b, b ≠ a ∧ n b ≠ 0 ∧ n b ≠ 1 := by
  by_contra! H
  have others : ∑ b ∈ univ.erase a, n b = #{b ∈ univ.erase a | n b = 1} := by
    rw [natCast_card_filter]
    refine sum_congr rfl fun b hb => ?_
    by_cases e : n b = 0
    · rw [e, ite_eq_right zero_ne_one]
    · have := H b (ne_of_mem_erase hb) e
      rw [ite_eq_left this, this]
  have total := add_sum_erase univ n (mem_univ a)
  rw [others, hs] at total
  set M := #{b ∈ univ.erase a | n b = 1} with hM
  have pos : 0 < n a := (hn a).1.lt_of_ne' a0
  have lt : n a < 1 := (hn a).2.lt_of_ne a1
  have l1 : M < N := by
    have : (M : ℝ) < N := by linarith
    exact_mod_cast this
  have l2 : N < M + 1 := by
    have : (N : ℝ) < M + 1 := by linarith
    exact_mod_cast this
  omega

/-- Moving the occupation `r` from the orbital `b` to the orbital `a`, both fractional, as far as
one of them becomes `0` or `1`, keeps the occupation numbers admissible and lowers the number of
fractional ones. -/
private theorem move_occupation {n : X → ℝ} (hn : ∀ a, 0 ≤ n a ∧ n a ≤ 1) (hs : ∑ a, n a = N)
    {a b : X} (hab : a ≠ b) (fa : n a ≠ 0 ∧ n a ≠ 1) (fb : n b ≠ 0 ∧ n b ≠ 1) {r : ℝ}
    (r3 : -n a ≤ r) (r4 : -(1 - n b) ≤ r) (r1 : r ≤ 1 - n a) (r2 : r ≤ n b) :
    let n' : X → ℝ := n + r • (Pi.single a 1 - Pi.single b 1)
    n' a = 0 ∨ n' a = 1 ∨ n' b = 0 ∨ n' b = 1 →
      (∀ c, 0 ≤ n' c ∧ n' c ≤ 1) ∧ ∑ c, n' c = N
        ∧ #{c | n' c ≠ 0 ∧ n' c ≠ 1} < #{c | n c ≠ 0 ∧ n c ≠ 1} := by
  intro n' ends
  have va : n' a = n a + r := by simp [n', hab]
  have vb : n' b = n b - r := by simp [n', hab.symm, sub_eq_add_neg]
  have vo : ∀ c, c ≠ a → c ≠ b → n' c = n c := fun c ca cb => by simp [n', ca, cb]
  refine ⟨fun c => ?_, ?_, card_lt_card ((ssubset_iff_of_subset fun c hc => ?_).2 ?_)⟩
  · by_cases ca : c = a
    · rw [ca, va]
      constructor <;> linarith
    by_cases cb : c = b
    · rw [cb, vb]
      constructor <;> linarith
    rw [vo c ca cb]
    exact hn c
  · simp only [n', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, sum_add_distrib, ← smul_sum,
      sum_sub_distrib, Fintype.sum_pi_single', sub_self, smul_zero, add_zero, hs]
  · simp only [mem_filter, mem_univ, true_and] at hc ⊢
    by_cases ca : c = a
    · exact ca ▸ fa
    by_cases cb : c = b
    · exact cb ▸ fb
    rwa [vo c ca cb] at hc
  · rcases ends with e | e | e | e
    · exact ⟨a, by simp [fa], by simp [e]⟩
    · exact ⟨a, by simp [fa], by simp [e]⟩
    · exact ⟨b, by simp [fb], by simp [e]⟩
    · exact ⟨b, by simp [fb], by simp [e]⟩

/-- The occupation numbers can be made `0` or `1` without raising the energy. -/
private theorem exists_integral_occupation (hW : ∀ x y, W x y = W y x) (h0 : ∀ x y, 0 ≤ W x y)
    (h U : Matrix X X ℂ) (n : X → ℝ) (hn : ∀ a, 0 ≤ n a ∧ n a ≤ 1) (hs : ∑ a, n a = N) :
    ∃ m : X → ℝ, (∀ a, m a = 0 ∨ m a = 1) ∧ ∑ a, m a = N
      ∧ hartreeFockEnergy h W (occupied U m) ≤ hartreeFockEnergy h W (occupied U n) := by
  induction hk : #{a | n a ≠ 0 ∧ n a ≠ 1} using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    by_cases int : ∀ a, n a = 0 ∨ n a = 1
    · exact ⟨n, int, hs, le_rfl⟩
    push Not at int
    obtain ⟨a, a0, a1⟩ := int
    obtain ⟨b, ba, b0, b1⟩ := exists_second_fractional hn hs a0 a1
    have pa : 0 < n a := (hn a).1.lt_of_ne' a0
    have qa : n a < 1 := (hn a).2.lt_of_ne a1
    have pb : 0 < n b := (hn b).1.lt_of_ne' b0
    have qb : n b < 1 := (hn b).2.lt_of_ne b1
    set t : ℝ := min (1 - n a) (n b) with ht
    set s : ℝ := -min (n a) (1 - n b) with hs'
    have t0 : 0 < t := lt_min (sub_pos.2 qa) pb
    have s0 : s < 0 := neg_neg_of_pos (lt_min pa (sub_pos.2 qb))
    set n' : ℝ → X → ℝ := fun r => n + r • (Pi.single a 1 - Pi.single b 1) with hn'
    have va : ∀ r, n' r a = n a + r := fun r => by
      simp [hn', ba.symm]
    have vb : ∀ r, n' r b = n b - r := fun r => by
      simp [hn', ba, sub_eq_add_neg]
    have vo : ∀ r c, c ≠ a → c ≠ b → n' r c = n c := fun r c ca cb => by
      simp [hn', ca, cb]
    -- a step to an end point lowers the number of fractional occupations
    have step : ∀ r, s ≤ r → r ≤ t → (n' r a = 0 ∨ n' r a = 1 ∨ n' r b = 0 ∨ n' r b = 1) →
        hartreeFockEnergy h W (occupied U (n' r)) ≤ hartreeFockEnergy h W (occupied U n) →
        ∃ m : X → ℝ, (∀ a, m a = 0 ∨ m a = 1) ∧ ∑ a, m a = N
          ∧ hartreeFockEnergy h W (occupied U m) ≤ hartreeFockEnergy h W (occupied U n) := by
      intro r sr rt ends le
      have r1 : r ≤ 1 - n a := rt.trans (min_le_left _ _)
      have r2 : r ≤ n b := rt.trans (min_le_right _ _)
      have r3 : -n a ≤ r := (neg_le_neg (min_le_left _ _)).trans sr
      have r4 : -(1 - n b) ≤ r := (neg_le_neg (min_le_right _ _)).trans sr
      obtain ⟨bounds, sum, fewer⟩ := move_occupation hn hs ba.symm ⟨a0, a1⟩ ⟨b0, b1⟩
        r3 r4 r1 r2 ends
      obtain ⟨m, m1, m2, m3⟩ := ih _ (hk ▸ fewer) (n' r) bounds sum rfl
      exact ⟨m, m1, m2, m3.trans le⟩
    rcases energy_move_le hW h0 h U n a b s0 t0 with le | le
    · refine step s le_rfl (s0.trans t0).le ?_ le
      rcases min_choice (n a) (1 - n b) with e | e
      · refine .inl ?_
        rw [va, hs', e, add_neg_cancel]
      · refine .inr (.inr (.inr ?_))
        rw [vb, hs', e]
        ring
    · refine step t (s0.trans t0).le le_rfl ?_ le
      rcases min_choice (1 - n a) (n b) with e | e
      · refine .inr (.inl ?_)
        rw [va, ht, e, add_sub_cancel]
      · refine .inr (.inr (.inl ?_))
        rw [vb, ht, e, sub_self]

/-- The spectral decomposition of a density matrix `0 ≤ γ ≤ 1` of `N` electrons. -/
private theorem exists_occupied_of_le_one (lower : γ.PosSemidef) (upper : (1 - γ).PosSemidef)
    (htr : trace γ = N) :
    ∃ (U : Matrix X X ℂ) (n : X → ℝ), Uᴴ * U = 1 ∧ γ = occupied U n
      ∧ (∀ a, 0 ≤ n a ∧ n a ≤ 1) ∧ ∑ a, n a = N := by
  have herm := lower.1
  set U : Matrix X X ℂ := (herm.eigenvectorUnitary : Matrix X X ℂ) with hU
  set n := herm.eigenvalues with hn
  have U1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 herm.eigenvectorUnitary.2
  have spec : γ = occupied U n := by
    have s := herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at s
    exact s
  have diag : Uᴴ * γ * U = diagonal fun a => (n a : ℂ) := by
    conv_lhs => rw [spec, occupied]
    simp only [Matrix.mul_assoc, U1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, U1, Matrix.one_mul]
  have bounds : ∀ a, 0 ≤ n a ∧ n a ≤ 1 := by
    intro a
    refine ⟨lower.eigenvalues_nonneg a, ?_⟩
    have p := (upper.conjTranspose_mul_mul_same U).diag_nonneg (i := a)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, U1, diag, Matrix.sub_apply, one_apply_eq,
      diagonal_apply_eq, sub_nonneg] at p
    exact_mod_cast p
  have total : ∑ a, n a = N := by
    have e := herm.trace_eq_sum_eigenvalues
    rw [htr] at e
    exact Complex.ofReal_injective (by
      rw [Complex.ofReal_sum, Complex.ofReal_natCast]
      exact e.symm)
  exact ⟨U, n, U1, spec, bounds, total⟩

/-- **Lieb's variational principle**: for a repulsion `W ≥ 0` and a density matrix `0 ≤ γ ≤ 1` of
`N` electrons there are `N` orthonormal orbitals whose energy is not higher. -/
theorem exists_orbitals_hartreeFockEnergy_le (hW : ∀ x y, W x y = W y x)
    (h0 : ∀ x y, 0 ≤ W x y) (h : Matrix X X ℂ) (lower : γ.PosSemidef) (upper : (1 - γ).PosSemidef)
    (htr : trace γ = N) :
    ∃ Φ : Matrix X (Fin N) ℂ, Φᴴ * Φ = 1
      ∧ hartreeFockEnergy h W (densityMatrix Φ) ≤ hartreeFockEnergy h W γ := by
  obtain ⟨U, n, U1, spec, bounds, total⟩ := exists_occupied_of_le_one lower upper htr
  obtain ⟨m, m01, ms, le⟩ := exists_integral_occupation hW h0 h U n bounds total
  have card : #{a | m a = 1} = N := by
    have : (#{a | m a = 1} : ℝ) = N := by
      rw [← ms, natCast_card_filter]
      refine sum_congr rfl fun a _ => ?_
      rcases m01 a with e | e
      · rw [e, ite_eq_right zero_ne_one]
      · rw [ite_eq_left e, e]
    exact_mod_cast this
  set f : Fin N → X := fun i => (equivFinOfCardEq card).symm i with hf
  have finj : Function.Injective f :=
    Subtype.val_injective.comp (equivFinOfCardEq card).symm.injective
  have orth : (U.submatrix id f)ᴴ * U.submatrix id f = 1 := by
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, U1,
      submatrix_one _ finj]
  have proj : densityMatrix (U.submatrix id f) = occupied U m := by
    ext x y
    rw [densityMatrix, occupied, Matrix.mul_apply, Matrix.mul_apply]
    simp only [submatrix_apply, id, conjTranspose_apply, mul_diagonal]
    have e : ∀ a, U x a * (m a : ℂ) * star (U y a)
        = if m a = 1 then U x a * star (U y a) else 0 := by
      intro a
      rcases m01 a with e | e
      · rw [e, ite_eq_right zero_ne_one, Complex.ofReal_zero, mul_zero, zero_mul]
      · rw [ite_eq_left e, e, Complex.ofReal_one, mul_one]
    simp only [e, ← sum_filter]
    rw [← sum_coe_sort (univ.filter fun a => m a = 1)]
    exact Equiv.sum_comp (equivFinOfCardEq card).symm fun a => U x a * star (U y a)
  refine ⟨U.submatrix id f, orth, ?_⟩
  rw [proj]
  exact le.trans_eq (by rw [← spec])

/-- **A minimum over Slater determinants is a minimum over all density matrices** `0 ≤ γ ≤ 1`. -/
theorem IsHartreeFockMinimum.le_of_densityMatrix (hW : ∀ x y, W x y = W y x)
    (h0 : ∀ x y, 0 ≤ W x y) {Φ : Matrix X (Fin N) ℂ} (hm : IsHartreeFockMinimum h W Φ)
    (lower : γ.PosSemidef) (upper : (1 - γ).PosSemidef) (htr : trace γ = N) :
    hartreeFockEnergy h W (densityMatrix Φ) ≤ hartreeFockEnergy h W γ := by
  obtain ⟨Ψ, o, le⟩ := exists_orbitals_hartreeFockEnergy_le hW h0 h lower upper htr
  exact (hm.le Ψ o).trans le

/-- **Every density matrix `0 ≤ γ ≤ 1` bounds the ground state energy from above.** -/
theorem groundEnergy_le_of_densityMatrix (hW : ∀ x y, W x y = W y x) (h0 : ∀ x y, 0 ≤ W x y)
    (lower : γ.PosSemidef) (upper : (1 - γ).PosSemidef) (htr : trace γ = N) :
    groundEnergy h W N ≤ hartreeFockEnergy h W γ := by
  obtain ⟨Ψ, o, le⟩ := exists_orbitals_hartreeFockEnergy_le hW h0 h lower upper htr
  exact (groundEnergy_le_hartreeFockEnergy o).trans le

end PhysicsMath.QuantumMechanics.ManyElectrons
