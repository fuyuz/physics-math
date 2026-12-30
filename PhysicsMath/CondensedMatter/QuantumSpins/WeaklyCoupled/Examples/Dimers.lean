module

public import PhysicsMath.CondensedMatter.QuantumSpins.WeaklyCoupled.Examples.Rung

/-!
# The chain with alternating bonds has a gap

The antiferromagnetic Heisenberg chain of spins ½ with bonds that are alternately strong, `J'`,
and weak, `J`: the dimerized chain of a spin-Peierls system. On a ring of `4L` spins,

`H = J' ∑_(x even) S_x · S_(x+1) + J ∑_(x odd) S_x · S_(x+1)`.

The units are the pairs on the strong bonds; their mirror is time reversal combined with the
exchange of the two spins of a pair.

**If `0 ≤ J ≤ J' / (2400 log 4800)`, every such ring of `4L ≥ 8` spins has a unique ground state
and a gap of at least `J' log 19 / log 4800`.** This does not contradict the theorem of Lieb,
Schultz and Mattis, which excludes a unique ground state with a gap for the uniform chain: the
weak bonds have to be weak.

## Physical assumptions
None beyond the postulates of quantum mechanics. The Hamiltonian describes the system.

## Main definitions
- `dimerCoupling J' J`: on the sites `(x, s)` of the dimers
- `alternatingCoupling J' J`: on the sites of the ring

## Main results
- `dimerized_chain_gap`

## Not covered
Rings whose number of spins is not divisible by `4`, open chains, weak bonds comparable with the
strong ones.

## References
- E. Dagotto, T. M. Rice, Science 271, 618 (1996)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpins

open Matrix Finset Complex PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody

variable {L : ℕ} [NeZero L]

/-- The couplings of the dimerized chain on the sites `(x, s)`, the spin `s` of the dimer `x`:
`J'` within a dimer, `J` between the second spin of a dimer and the first one of the next. -/
def dimerCoupling (J' J : ℝ) (x y : ZMod (2 * L) × Fin 2) : ℝ :=
  (if y = (x.1, 1) ∧ x.2 = 0 then J' else 0) + (if y = (x.1 + 1, 0) ∧ x.2 = 1 then J else 0)

/-- The alternating couplings on the ring of `N` sites: `J'` on the bonds that start at an even
site, `J` on the others. -/
def alternatingCoupling (J' J : ℝ) {N : ℕ} (x y : ZMod N) : ℝ :=
  if y = x + 1 then (if Even x.val then J' else J) else 0

/-- The Hamiltonian as a sum over the strong and the weak bonds. -/
theorem heisenberg_dimerCoupling (J' J : ℝ) :
    heisenberg 1 (dimerCoupling (L := L) J' J)
      = (J' : ℂ) • ∑ x : ZMod (2 * L), spinDot 1 (x, 0) (x, 1)
        + (J : ℂ) • ∑ x : ZMod (2 * L), spinDot 1 (x, 1) (x + 1, 0) := by
  have h : ∀ x : ZMod (2 * L) × Fin 2,
      ∑ y, (dimerCoupling J' J x y : ℂ) • spinDot 1 x y
        = (if x.2 = 0 then (J' : ℂ) • spinDot 1 x (x.1, 1) else 0)
          + (if x.2 = 1 then (J : ℂ) • spinDot 1 x (x.1 + 1, 0) else 0) := by
    intro x
    simp only [dimerCoupling, ofReal_add, add_smul, sum_add_distrib, ite_and, apply_ite ofReal,
      ofReal_zero, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  simp only [heisenberg, h, sum_add_distrib]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero,
    zero_ne_one, ite_false, add_zero, zero_add, smul_sum]

private theorem sum_weak_eq (J : ℝ) :
    (J : ℂ) • ∑ x : ZMod (2 * L), spinDot 1 (x, 1) (x + 1, 0)
      = (J : ℂ) • ∑ j : ZMod L, spinDot 1 (rungSites (j, 0, 1)) (rungSites (j, 1, 0))
        + (J : ℂ) • ∑ j : ZMod L, spinDot 1 (rungSites (j + 1, 0, 0)) (rungSites (j, 1, 1)) := by
  have h := sum_ringSites (L := L) fun x => spinDot 1 (x, (1 : Fin 2)) (x + 1, 0)
  have h0 : ∀ j : ZMod L, spinDot 1 (ringSites (j, 0), 1) (ringSites (j, 0) + 1, 0)
      = spinDot 1 (rungSites (j, 0, 1)) (rungSites (j, 1, 0)) := fun j => by
    rw [ringSites_add_one_left, rungSites_apply, rungSites_apply]
  have h1 : ∀ j : ZMod L, spinDot 1 (ringSites (j, 1), 1) (ringSites (j, 1) + 1, 0)
      = spinDot 1 (rungSites (j + 1, 0, 0)) (rungSites (j, 1, 1)) := fun j => by
    rw [ringSites_add_one_right, spinDot_comm, rungSites_apply, rungSites_apply]
  simp only [h0, h1] at h
  rw [h, smul_add]

private theorem sum_strong_eq (J' c : ℝ) (hc : c = J' * (3 / 2 * L)) :
    (J' : ℂ) • ∑ j : ZMod L, ∑ b : Fin 2,
        (spinDot 1 (rungSites (j, b, 0)) (rungSites (j, b, 1)) + (3 / 4 : ℂ) • 1)
      = (J' : ℂ) • ∑ x : ZMod (2 * L), spinDot 1 (x, 0) (x, 1) + (c : ℂ) • 1 := by
  have hconst : (J' : ℂ) • ∑ _j : ZMod L, ∑ _b : Fin 2,
        (3 / 4 : ℂ) • (1 : SpinOp (ZMod (2 * L) × Fin 2) 1) = (c : ℂ) • 1 := by
    simp only [sum_const, card_univ, ZMod.card, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    congr 1
    rw [hc]
    push_cast
    ring
  have h := sum_ringSites (L := L) fun x => spinDot 1 (x, (0 : Fin 2)) (x, 1)
  refine Eq.trans ?_ (congrArg (fun S => (J' : ℂ) • S + (c : ℂ) • 1) h.symm)
  rw [← hconst, ← smul_add]
  simp only [rungSites_apply, Fin.sum_univ_two (f := fun b : Fin 2 => _ + _),
    Fin.sum_univ_two (f := fun _ : Fin 2 => _), sum_add_distrib]
  congr 1
  abel

/-- The gap of the dimerized chain, with the sites labelled by dimer and spin. -/
theorem dimer_gap {J' J : ℝ} (hJ' : 0 < J') (hJ : 0 ≤ J)
    (hweak : J ≤ J' / (2400 * Real.log 4800)) (hL : 2 ≤ L) :
    ∃ E₀ ψ, IsGroundStateWithGap (heisenberg 1 (dimerCoupling (L := L) J' J)) E₀
      (J' * Real.log 19 / Real.log 4800) ψ := by
  set π : Equiv.Perm (Fin 2) := Equiv.swap 0 1 with hπ
  have h := rungBonds_hamiltonian_submatrix (L := L) J' π {1} {0} hJ
  have hw : J * (3 * (1 : ℕ) / 4) ≤ J' / (3200 * Real.log 4800) := by
    have e : J' / (3200 * Real.log 4800) = J' / (2400 * Real.log 4800) * (3 / 4) := by ring
    rw [e, Nat.cast_one, mul_one]
    exact mul_le_mul_of_nonneg_right hweak (by norm_num)
  obtain ⟨E₀, ψ, hg⟩ := exists_isGroundStateWithGap_rungBonds (L := L) hJ' hJ π
    (Se := {1}) (So := {0}) (m := 1) (card_singleton _).le (card_singleton _).le hw hL
  set c : ℝ := J' * (3 / 2 * L) with hc
  have e : ((spinBonds 1 (rungTerm J') (isHermitian_rungTerm J') π {1} {0}
        J).hamiltonian L).submatrix (pairConfig 1 rungSites) (pairConfig 1 rungSites)
      = heisenberg 1 (dimerCoupling (L := L) J' J) + (c : ℂ) • 1 := by
    have h0 : π 0 = 1 := Equiv.swap_apply_left _ _
    have h1 : π 1 = 0 := Equiv.swap_apply_right _ _
    rw [h, heisenberg_dimerCoupling, sum_strong_eq J' c rfl, sum_weak_eq]
    simp only [sum_singleton, h0, h1]
    abel
  rw [e] at hg
  have h' := hg.add_smul_one (-c)
  rw [ofReal_neg, neg_smul, add_neg_cancel_right] at h'
  exact ⟨_, _, h'⟩

/-! ### The ring -/

/-- Relabelling the sites relabels the couplings of a Heisenberg Hamiltonian. -/
private theorem heisenberg_submatrix_sites {Λ Λ' : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype Λ']
    [DecidableEq Λ'] (n : ℕ) (f : Λ ≃ Λ') (C : Λ' → Λ' → ℝ) :
    (heisenberg n C).submatrix (Equiv.arrowCongr f (Equiv.refl (Fin (n + 1))))
        (Equiv.arrowCongr f (Equiv.refl (Fin (n + 1))))
      = heisenberg n fun x y => C (f x) (f y) := by
  set e := Equiv.arrowCongr f (Equiv.refl (Fin (n + 1))) with he
  have happ : ∀ (c : Config fun _ : Λ => Fin (n + 1)) x, e c (f x) = c x := fun c x => by
    simp [he, Equiv.arrowCongr]
    exact congrArg c (f.symm_apply_apply x)
  have hspin : ∀ (x : Λ) (a : Fin 3), (spin n (f x) a).submatrix e e = spin n x a := by
    intro x a
    ext c d
    have h : (∀ y, y ≠ f x → e c y = e d y) ↔ ∀ y, y ≠ x → c y = d y := by
      refine ⟨fun h y hy => ?_, fun h y hy => ?_⟩
      · rw [← happ c, ← happ d]
        exact h _ fun he => hy (f.injective he)
      · obtain ⟨z, rfl⟩ := f.surjective y
        rw [happ, happ]
        exact h z fun he => hy (congrArg f he)
    simp only [submatrix_apply, spin, onSite_apply, h, happ]
  have hdot : ∀ x y : Λ, (spinDot n (f x) (f y)).submatrix e e = spinDot n x y := by
    intro x y
    have hmul : ∀ a, (spin n (f x) a * spin n (f y) a).submatrix e e
        = spin n x a * spin n y a := fun a => by
      rw [← submatrix_mul_equiv _ _ _ e, hspin, hspin]
    ext c d
    simp only [spinDot, submatrix_apply, Matrix.sum_apply]
    exact sum_congr rfl fun a _ => congrFun (congrFun (hmul a) c) d
  rw [heisenberg, heisenberg]
  conv_lhs => rw [← f.sum_comp]
  ext c d
  simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [← f.sum_comp]
  exact sum_congr rfl fun y _ => congrArg _ (congrFun (congrFun (hdot x y) c) d)

/-- **The dimerized chain has a gap**: for `0 ≤ J ≤ J' / (2400 log 4800)` every ring of `4L ≥ 8`
spins ½ with alternating bonds `J'`, `J` has a unique ground state and a gap of at least
`J' log 19 / log 4800`. -/
theorem dimerized_chain_gap {J' J : ℝ} (hJ' : 0 < J') (hJ : 0 ≤ J)
    (hweak : J ≤ J' / (2400 * Real.log 4800)) (hL : 2 ≤ L) :
    ∃ E₀ ψ, IsGroundStateWithGap
      (heisenberg 1 (alternatingCoupling (N := 2 * (2 * L)) J' J)) E₀
      (J' * Real.log 19 / Real.log 4800) ψ := by
  set f : ZMod (2 * L) × Fin 2 ≃ ZMod (2 * (2 * L)) := ringSites with hf
  have hC : (fun x y => alternatingCoupling J' J (f x) (f y)) = dimerCoupling (L := L) J' J := by
    have heven : ∀ x : ZMod (2 * L), Even (f (x, 0)).val ∧ ¬Even (f (x, 1)).val := by
      intro x
      have hx := x.val_lt
      rw [hf, ringSites_apply, ringSites_apply, ZMod.val_natCast_of_lt (by simp; omega),
        ZMod.val_natCast_of_lt (by simp; omega), Fin.val_zero, Fin.val_one, add_zero]
      exact ⟨even_two_mul _, Nat.not_even_two_mul_add_one _⟩
    funext ⟨x, s⟩ y
    fin_cases s
    · have h : f y = f (x, 0) + 1 ↔ y = (x, 1) := by
        rw [hf, ringSites_add_one_left, Equiv.apply_eq_iff_eq]
      simp only [alternatingCoupling, dimerCoupling, Fin.zero_eta, h, (heven x).1, ite_true,
        and_true, zero_ne_one, and_false, ite_false, add_zero]
    · have h : f y = f (x, 1) + 1 ↔ y = (x + 1, 0) := by
        rw [hf, ringSites_add_one_right, Equiv.apply_eq_iff_eq]
      simp only [alternatingCoupling, dimerCoupling, Fin.mk_one, h, (heven x).2, ite_false,
        and_true, one_ne_zero, and_false, zero_add]
  obtain ⟨E₀, ψ, hg⟩ := dimer_gap (L := L) hJ' hJ hweak hL
  set e := Equiv.arrowCongr f (Equiv.refl (Fin (1 + 1))) with he
  have h : (heisenberg 1 (alternatingCoupling (N := 2 * (2 * L)) J' J)).submatrix e e
      = heisenberg 1 (dimerCoupling (L := L) J' J) := by
    rw [he, heisenberg_submatrix_sites, hC]
  rw [← h] at hg
  have h' := hg.submatrix e.symm
  have e' : ((heisenberg 1 (alternatingCoupling (N := 2 * (2 * L)) J' J)).submatrix e e).submatrix
      e.symm e.symm = heisenberg 1 (alternatingCoupling J' J) := by
    rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rw [e'] at h'
  exact ⟨_, _, h'⟩

end PhysicsMath.CondensedMatter.QuantumSpins
