module

public import PhysicsMath.CondensedMatter.ValenceBonds.SquareDimers

/-!
# The winding numbers of dimers on the square lattice

On the torus `L₁ × L₂` (both even) the two winding numbers, `∑ (-1)^(x+y)` over the horizontal
dimers that start in one column (and the same for the vertical dimers of one row), do not depend on
the column and no move changes them. So the ground states at `V = t` fall into sectors: there are
at least `L₂ + 1` linearly independent ones.

## Physical assumptions
Those of `SquareDimers`.

## Main definitions
- `winding i a C`

## Main results
- `winding_eq`, `winding_flipCovering`
- `exists_staggered`
- `classState_dimer_orthogonal`, `le_finrank_ker_dimerHamiltonian`

## References
- D. S. Rokhsar, S. A. Kivelson, *Superconductivity and the quantum hard-core dimer gas*,
  Phys. Rev. Lett. **61**, 2376 (1988), doi 10.1103/PhysRevLett.61.2376
- C. L. Henley, *From classical to quantum dynamics at Rokhsar–Kivelson points*,
  J. Phys.: Condens. Matter **16**, S891 (2004), doi 10.1088/0953-8984/16/11/045
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ValenceBonds

open Matrix Finset
open ToricCode (torusStep)

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-! ### The winding numbers -/

section Winding

variable (h₁ : 2 ∣ L₁) (h₂ : 2 ∣ L₂)

/-- `(-1)^x` on a ring of even length. -/
def alternatingSign {L : ℕ} (h : 2 ∣ L) (x : ZMod L) : ℤ :=
  if ZMod.castHom h (ZMod 2) x = 0 then 1 else -1

theorem alternatingSign_add_one {L : ℕ} (h : 2 ∣ L) (x : ZMod L) :
    alternatingSign h (x + 1) = -alternatingSign h x := by
  have key : ∀ a : ZMod 2, (if a + 1 = 0 then (1 : ℤ) else -1) = -(if a = 0 then 1 else -1) := by
    decide
  rw [alternatingSign, alternatingSign, map_add, map_one]
  exact key _

/-- `(-1)^(x+y)`. -/
def checkerSign (v : ZMod L₁ × ZMod L₂) : ℤ := alternatingSign h₁ v.1 * alternatingSign h₂ v.2

omit [NeZero L₁] [NeZero L₂] in
private theorem checkerSign_add_step (v : ZMod L₁ × ZMod L₂) (j : Fin 2) :
    checkerSign h₁ h₂ (v + torusStep j) = -checkerSign h₁ h₂ v := by
  rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
    simp [checkerSign, torusStep, alternatingSign_add_one]

/-- The sites of the column (`i = 0`) or row (`i = 1`) through `a`. -/
def latticeLine (i : Fin 2) (a : ZMod L₁ × ZMod L₂) : Finset (ZMod L₁ × ZMod L₂) :=
  univ.filter fun v => if i = 0 then v.1 = a.1 else v.2 = a.2

/-- **The winding number**: `∑ (-1)^(x+y)` over the dimers in the direction `i` that start on the
line through `a`. -/
def winding (i : Fin 2) (a : ZMod L₁ × ZMod L₂) (C : Finset (Bond L₁ L₂)) : ℤ :=
  ∑ v ∈ latticeLine i a, if (v, i) ∈ C then checkerSign h₁ h₂ v else 0

private theorem mem_latticeLine_add {i j : Fin 2} (hij : j ≠ i) (a v : ZMod L₁ × ZMod L₂) :
    v + torusStep j ∈ latticeLine i a ↔ v ∈ latticeLine i a := by
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
    simp [latticeLine, torusStep] at hij ⊢

private theorem sum_latticeLine_add {i j : Fin 2} (hij : j ≠ i) (a : ZMod L₁ × ZMod L₂)
    (g : ZMod L₁ × ZMod L₂ → ℤ) :
    ∑ v ∈ latticeLine i a, g (v + torusStep j) = ∑ v ∈ latticeLine i a, g v :=
  sum_equiv (Equiv.addRight (torusStep j))
    (fun v => (mem_latticeLine_add hij a v).symm) fun _ _ => rfl

omit [NeZero L₁] [NeZero L₂] in
private theorem dimerCount_eq (C : Finset (Bond L₁ L₂)) (w : ZMod L₁ × ZMod L₂) :
    (dimerCount C w : ℤ) = ∑ j, ((if (w, j) ∈ C then 1 else 0)
      + if (w - torusStep j, j) ∈ C then 1 else 0) := by
  have key : ∀ e : Bond L₁ L₂, ((if e.1 = w then 1 else 0)
      + if e.1 + torusStep e.2 = w then 1 else 0 : ℤ)
      = ∑ j, ((if e = (w, j) then 1 else 0) + if e = (w - torusStep j, j) then 1 else 0) := by
    rintro ⟨u, k⟩
    have h1 : ∀ j, ((u, k) = (w, j)) = (k = j ∧ u = w) := fun j => by
      rw [Prod.mk.injEq, and_comm]
    have h2 : ∀ j, ((u, k) = (w - torusStep j, j)) = (k = j ∧ u + torusStep j = w) := fun j => by
      rw [Prod.mk.injEq, and_comm, eq_sub_iff_add_eq]
    simp only [h1, h2, ite_and, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [dimerCount]
  push_cast
  simp only [key]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_add_distrib, sum_ite_eq']

/-- **The winding number is the same for all columns** (and for all rows). -/
theorem winding_eq (C : DimerCovering L₁ L₂) (i : Fin 2) (a b : ZMod L₁ × ZMod L₂) :
    winding h₁ h₂ i a C.1 = winding h₁ h₂ i b C.1 := by
  have hj : ∀ i : Fin 2, i + 1 ≠ i := by decide
  have shift : ∀ a, winding h₁ h₂ i (a + torusStep i) C.1 = winding h₁ h₂ i a C.1 := by
    intro a
    set b := a + torusStep i with hb
    set χ := checkerSign h₁ h₂ with hχ
    set f : ZMod L₁ × ZMod L₂ → Fin 2 → ℤ := fun v j => if (v, j) ∈ C.1 then 1 else 0 with hf
    -- every site of the line carries one dimer
    have h0 : ∑ v ∈ latticeLine i b, χ v = 0 := by
      have h := sum_latticeLine_add (hj i) b χ
      simp only [hχ, checkerSign_add_step, sum_neg_distrib] at h ⊢
      omega
    have h1 : ∑ v ∈ latticeLine i b, χ v
        = ∑ v ∈ latticeLine i b, χ v * ((f v i + f (v - torusStep i) i)
          + (f v (i + 1) + f (v - torusStep (i + 1)) (i + 1))) := by
      refine sum_congr rfl fun v _ => ?_
      have h := dimerCount_eq C.1 v
      rw [C.2, Nat.cast_one] at h
      have e : ∀ g : Fin 2 → ℤ, ∑ j, g j = g i + g (i + 1) := fun g => by
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
        · exact Fin.sum_univ_two g
        · exact (Fin.sum_univ_two g).trans (add_comm _ _)
      rw [e] at h
      simp only [hf]
      rw [← h, mul_one]
    -- the dimers across the line cancel
    have h2 : ∑ v ∈ latticeLine i b, χ v * f (v - torusStep (i + 1)) (i + 1)
        = -∑ v ∈ latticeLine i b, χ v * f v (i + 1) := by
      rw [← sum_latticeLine_add (hj i), ← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [add_sub_cancel_right, hχ, checkerSign_add_step, neg_mul]
    -- the dimers that start one line before
    have h3 : ∑ v ∈ latticeLine i b, χ v * f (v - torusStep i) i
        = -∑ v ∈ latticeLine i a, χ v * f v i := by
      rw [← sum_neg_distrib]
      symm
      refine sum_equiv (Equiv.addRight (torusStep i)) (fun v => ?_) fun v _ => ?_
      · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp [latticeLine, torusStep, hb]
      · rw [Equiv.coe_addRight, add_sub_cancel_right, hχ, checkerSign_add_step, neg_mul]
    have hw : ∀ a, winding h₁ h₂ i a C.1 = ∑ v ∈ latticeLine i a, χ v * f v i := fun a =>
      sum_congr rfl fun v _ => by rw [hf, mul_ite, mul_one, mul_zero]
    simp only [mul_add, sum_add_distrib, h2, h3, h0] at h1
    rw [hw, hw]
    omega
  have iter : ∀ (n : ℕ) a, winding h₁ h₂ i (a + n • torusStep i) C.1 = winding h₁ h₂ i a C.1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro a
      rw [succ_nsmul, ← add_assoc, shift, ih]
  -- `b` lies on the same line as a translate of `a`
  have same : ∀ c d : ZMod L₁ × ZMod L₂, (if i = 0 then c.1 = d.1 else c.2 = d.2) →
      winding h₁ h₂ i c C.1 = winding h₁ h₂ i d C.1 := fun c d h => by
    refine sum_congr (filter_congr fun v _ => ?_) fun _ _ => rfl
    split_ifs at h ⊢ <;> rw [h]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, if i = 0 then (a + n • torusStep i).1 = b.1
      else (a + n • torusStep i).2 = b.2 := by
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · refine ⟨(b.1 - a.1).val, ?_⟩
      simp [torusStep]
    · refine ⟨(b.2 - a.2).val, ?_⟩
      simp [torusStep]
  rw [← iter n a]
  exact same _ _ hn

variable [Fact (1 < L₁)] [Fact (1 < L₂)]

/-- **No move changes a winding number.** -/
theorem winding_flipCovering (v a : ZMod L₁ × ZMod L₂) (i : Fin 2) (C : DimerCovering L₁ L₂) :
    winding h₁ h₂ i a (flipCovering v C).1 = winding h₁ h₂ i a C.1 := by
  by_cases hf : IsFlippable v C
  swap
  · rw [show flipCovering v C = C from dite_eq_right hf]
  set g : Bond L₁ L₂ → ℤ := fun e =>
    if e.2 = i ∧ e.1 ∈ latticeLine i a then checkerSign h₁ h₂ e.1 else 0 with hg
  have hw : ∀ D : Finset (Bond L₁ L₂), winding h₁ h₂ i a D = ∑ e ∈ D, g e := by
    intro D
    calc winding h₁ h₂ i a D
        = ∑ u, if (u, i) ∈ D then g (u, i) else 0 := by
          rw [winding, latticeLine, sum_filter]
          refine sum_congr rfl fun u _ => ?_
          simp only [hg, latticeLine, mem_filter, mem_univ, true_and]
          split_ifs <;> rfl
      _ = ∑ u, ∑ j, if (u, j) ∈ D then g (u, j) else 0 := by
          refine sum_congr rfl fun u _ => (sum_eq_single (f := fun j =>
            if (u, j) ∈ D then g (u, j) else 0) i (fun j _ hj => ?_)
            fun h => (h (mem_univ i)).elim).symm
          simp only [hg, hj, false_and, ite_false, ite_self]
      _ = ∑ e ∈ D, g e := by
          rw [← Fintype.sum_prod_type (f := fun e => if e ∈ D then g e else 0), sum_ite_mem,
            univ_inter]
  have pair : ∀ j, ∑ e ∈ squarePair v j, g e = 0 := by
    intro j
    rw [sum_squarePair]
    by_cases hj : j = i
    · subst hj
      have hne : ∀ j : Fin 2, j + 1 ≠ j := by decide
      have e : (v + torusStep (j + 1) ∈ latticeLine j a) = (v ∈ latticeLine j a) :=
        propext (mem_latticeLine_add (hne j) a v)
      simp only [hg, e, true_and, checkerSign_add_step]
      split_ifs <;> ring
    · simp only [hg, hj, false_and, ite_false, add_zero]
  obtain ⟨j, h⟩ : ∃ j, squarePair v j ⊆ C.1 := hf.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  have e : (flipCovering v C).1 = (C.1 \ squarePair v j) ∪ squarePair v (j + 1) := by
    rw [flipCovering, dite_eq_left hf]
    exact symmDiff_squarePair C v j h
  rw [hw, hw, e, sum_union ((disjoint_squarePair C v j h).mono_left sdiff_subset), pair,
    add_zero, ← sum_sdiff h, pair, add_zero]

/-! ### The sectors -/

/-- The horizontal dimers from `(x, y)` with `x ≡ p y` modulo two. -/
private def rowBonds (p : ZMod L₂ → ZMod 2) : Finset (Bond L₁ L₂) :=
  univ.filter fun e => e.2 = 0 ∧ ZMod.castHom h₁ (ZMod 2) e.1.1 = p e.1.2

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
private theorem dimerCount_rowBonds (p : ZMod L₂ → ZMod 2) (w : ZMod L₁ × ZMod L₂) :
    dimerCount (rowBonds h₁ p) w = 1 := by
  have h := dimerCount_eq (rowBonds h₁ p) w
  have key : ∀ a b : ZMod 2, ((if a = b then 1 else 0) + if a - 1 = b then 1 else 0 : ℤ) = 1 := by
    decide
  have e1 : (w - torusStep 0 : ZMod L₁ × ZMod L₂).1 = w.1 - 1 := by simp [torusStep]
  have e2 : (w - torusStep 0 : ZMod L₁ × ZMod L₂).2 = w.2 := by simp [torusStep]
  simp only [Fin.sum_univ_two, rowBonds, mem_filter, mem_univ, true_and, one_ne_zero, false_and,
    ite_false, add_zero, e1, e2, map_sub, map_one, key] at h
  exact_mod_cast h

private def rowCovering (p : ZMod L₂ → ZMod 2) : DimerCovering L₁ L₂ :=
  ⟨rowBonds h₁ p, dimerCount_rowBonds h₁ p⟩

include h₁ h₂ in
omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- **A staggered covering** has no move at all. -/
theorem exists_staggered : ∃ C : DimerCovering L₁ L₂, ∀ v, ¬IsFlippable v C := by
  refine ⟨rowCovering h₁ (ZMod.castHom h₂ (ZMod 2)), fun v hf => ?_⟩
  rcases hf with h | h
  · have a := h (mem_insert_self _ _)
    have b := h (mem_insert_of_mem (mem_singleton_self _))
    simp only [rowCovering, rowBonds, mem_filter, mem_univ, true_and] at a b
    have e1 : (v + torusStep (0 + 1) : ZMod L₁ × ZMod L₂).1 = v.1 := by simp [torusStep]
    have e2 : (v + torusStep (0 + 1) : ZMod L₁ × ZMod L₂).2 = v.2 + 1 := by simp [torusStep]
    rw [e1, e2, map_add, map_one, ← a] at b
    exact (by decide : ∀ x : ZMod 2, x ≠ x + 1) _ b
  · have a : (v, (1 : Fin 2)) ∈ rowBonds h₁ _ := h (mem_insert_self _ _)
    exact one_ne_zero (mem_filter.1 a).2.1

private theorem card_alternatingSign {L : ℕ} [NeZero L] (h : 2 ∣ L) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (univ.filter fun y : ZMod L => alternatingSign h y = s).card = L / 2 := by
  have eq : (univ.filter fun y : ZMod L => alternatingSign h y = 1).card
      = (univ.filter fun y : ZMod L => alternatingSign h y = -1).card := by
    refine card_equiv (Equiv.addRight 1) fun y => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, alternatingSign_add_one,
      neg_inj]
  have tot := card_filter_add_card_filter_not (s := univ)
    (fun y : ZMod L => alternatingSign h y = 1)
  have e : (univ.filter fun y : ZMod L => ¬alternatingSign h y = 1)
      = univ.filter fun y : ZMod L => alternatingSign h y = -1 := by
    refine filter_congr fun y _ => ?_
    unfold alternatingSign
    split_ifs <;> decide
  rw [e, ← eq, card_univ, ZMod.card] at tot
  rcases hs with rfl | rfl <;> omega

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- All winding numbers from `-L₂/2` to `L₂/2` occur. -/
private theorem exists_winding_eq {k : ℤ} (hk : k ∈ Icc (-(L₂ / 2 : ℕ) : ℤ) (L₂ / 2 : ℕ)) :
    ∃ C : DimerCovering L₁ L₂, winding h₁ h₂ 0 0 C.1 = k := by
  obtain ⟨s, hs, n, hn, rfl⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ n ≤ L₂ / 2, k = s * n := by
    rw [mem_Icc] at hk
    rcases le_total 0 k with h | h
    · exact ⟨1, Or.inl rfl, k.toNat, by omega, by omega⟩
    · exact ⟨-1, Or.inr rfl, (-k).toNat, by omega, by omega⟩
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq
    (hn.trans_eq (card_alternatingSign h₂ s hs).symm)
  refine ⟨rowCovering h₁ fun y => if y ∈ S then 0 else 1, ?_⟩
  have hline : latticeLine 0 (0 : ZMod L₁ × ZMod L₂) = univ.image fun y => (0, y) := by
    ext v
    simp only [latticeLine, ite_true, mem_filter, mem_univ, true_and, mem_image, Prod.fst_zero]
    exact ⟨fun h => ⟨v.2, Prod.ext h.symm rfl⟩, fun ⟨y, hy⟩ => by rw [← hy]⟩
  have hterm : ∀ y : ZMod L₂,
      (if (((0 : ZMod L₁), y), (0 : Fin 2)) ∈ (rowCovering h₁ fun y => if y ∈ S then 0 else 1).1
        then checkerSign h₁ h₂ (0, y) else 0) = if y ∈ S then s else 0 := fun y => by
    have hc : checkerSign h₁ h₂ (0, y) = alternatingSign h₂ y := by
      simp [checkerSign, alternatingSign]
    have hm : (((0 : ZMod L₁), y), (0 : Fin 2)) ∈ (rowCovering h₁ fun y => if y ∈ S then 0 else 1).1
        ↔ y ∈ S := by
      change (((0 : ZMod L₁), y), (0 : Fin 2)) ∈ rowBonds h₁ _ ↔ _
      simp only [rowBonds, mem_filter, mem_univ, true_and, map_zero]
      split_ifs with hy
      · exact iff_of_true rfl hy
      · exact iff_of_false zero_ne_one hy
    rw [if_congr hm hc rfl]
    split_ifs with hy
    · exact (mem_filter.1 (hS hy)).2
    · rfl
  rw [winding, hline, sum_image fun _ _ _ _ h => (Prod.ext_iff.1 h).2]
  simp only [hterm, sum_ite_mem, univ_inter, sum_const, hcard, nsmul_eq_mul, mul_comm]

include h₁ h₂ in
private theorem winding_eq_of_reachable {t : ℝ} {C C' : DimerCovering L₁ L₂}
    (h : (moveGraph (dimerWeight t)).Reachable C C') (i : Fin 2) (a : ZMod L₁ × ZMod L₂) :
    winding h₁ h₂ i a C.1 = winding h₁ h₂ i a C'.1 := by
  have adj : ∀ C C' : DimerCovering L₁ L₂, 0 < dimerWeight t C C' →
      winding h₁ h₂ i a C'.1 = winding h₁ h₂ i a C.1 := by
    intro C C' hw
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hw.ne')
    obtain ⟨⟨-, rfl⟩, -⟩ := ite_ne_right_iff.1 hv
    exact winding_flipCovering h₁ h₂ v a i C
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    refine Eq.trans ?_ ih
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hadj).2 with h | h
    · exact (adj _ _ h).symm
    · exact adj _ _ h

include h₁ h₂ in
/-- **Different winding numbers give orthogonal ground states**: the uniform superpositions of the
coverings that moves connect with `C` and with `C'`. -/
theorem classState_dimer_orthogonal {t : ℝ} {C C' : DimerCovering L₁ L₂} {i : Fin 2}
    {a : ZMod L₁ × ZMod L₂} (h : winding h₁ h₂ i a C.1 ≠ winding h₁ h₂ i a C'.1) :
    classState (dimerWeight t) ((moveGraph (dimerWeight t)).connectedComponentMk C)
      ⬝ᵥ classState (dimerWeight t) ((moveGraph (dimerWeight t)).connectedComponentMk C')
      = 0 := by
  classical
  rw [classState_dotProduct, ite_eq_right]
  exact fun e => h (winding_eq_of_reachable h₁ h₂ (SimpleGraph.ConnectedComponent.eq.1 e) i a)

include h₁ h₂ in
/-- **At `V = t > 0` there are at least `L₂ + 1` linearly independent ground states.** -/
theorem le_finrank_ker_dimerHamiltonian {t : ℝ} (ht : 0 < t) :
    L₂ + 1 ≤ Module.finrank ℝ (LinearMap.ker (toLin'
      (dimerHamiltonian (L₁ := L₁) (L₂ := L₂) t t))) := by
  classical
  have e : dimerHamiltonian (L₁ := L₁) (L₂ := L₂) t t = rkHamiltonian (dimerWeight t) := by
    rw [dimerHamiltonian_eq]
    simp only [sub_self, zero_mul, diagonal_zero, add_zero]
  rw [e, finrank_ker_rkHamiltonian (dimerWeight_nonneg ht.le), Nat.card_eq_fintype_card]
  set W : (moveGraph (dimerWeight (L₁ := L₁) (L₂ := L₂) t)).ConnectedComponent → ℤ :=
    SimpleGraph.ConnectedComponent.lift (fun C => winding h₁ h₂ 0 0 C.1)
      fun C C' p _ => winding_eq_of_reachable h₁ h₂ p.reachable 0 0 with hW
  have hsub : Icc (-(L₂ / 2 : ℕ) : ℤ) (L₂ / 2 : ℕ) ⊆ univ.image W := fun k hk => by
    obtain ⟨C, hC⟩ := exists_winding_eq h₁ h₂ hk
    exact mem_image.2 ⟨(moveGraph (dimerWeight t)).connectedComponentMk C, mem_univ _, hC⟩
  have h := (card_le_card hsub).trans card_image_le
  rw [Int.card_Icc, card_univ] at h
  obtain ⟨m, hm⟩ := h₂
  omega

end Winding

end PhysicsMath.CondensedMatter.ValenceBonds
