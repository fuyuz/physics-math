module

public import PhysicsMath.StatisticalMechanics.Canonical.Thermodynamics
public import PhysicsMath.StatisticalMechanics.IsingModel.InfiniteVolume
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.FreeEnergy

/-!
# Onsager's free energy for the boxes of the square lattice

The model of `IsingModel/Basic.lean` in the box `[-L, L]²` with all outside spins equal to `η`,
`|η| ≤ 1`, differs from the model on the torus of side `2L+1` only in the bonds at the boundary,
whose number is of order `L`. Hence its free energy per site has the same limit, for plus, minus
and free boundary conditions alike.

## Physical assumptions
The nearest-neighbour ferromagnetic Ising model with coupling `J > 0` at temperature `T > 0`;
its Gibbs state is the canonical distribution.

## Main results
- `abs_torusEnergy_sub_energy_le`: the energies differ by at most `6 J (2L+1)`
- `tendsto_log_partitionFunction_box`: `log Z / (2L+1)² → p(βJ, βJ)`
- `tendsto_freeEnergy_box`: the free energy per site tends to `-T p(J/T, J/T)`
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Real Finset Filter PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical
open scoped Topology

variable {L : ℕ}

/-- The site of the box `[-L, L]²` in row `i` and column `j`. -/
def torusSite (L : ℕ) (p : Fin (2 * L + 1) × Fin (2 * L + 1)) : Site 2 :=
  ![(p.1 : ℤ) - L, (p.2 : ℤ) - L]

theorem torusSite_mem (p : Fin (2 * L + 1) × Fin (2 * L + 1)) : torusSite L p ∈ box 2 L := by
  have h : ∀ i : Fin (2 * L + 1), |(i : ℤ) - L| ≤ L := fun i => by
    have := i.isLt
    rw [abs_le]
    omega
  rw [mem_box, Fin.forall_fin_two]
  exact ⟨h p.1, h p.2⟩

/-- The sites of the torus are the sites of the box. -/
noncomputable def torusSiteEquiv (L : ℕ) :
    Fin (2 * L + 1) × Fin (2 * L + 1) ≃ box 2 L :=
  Equiv.ofBijective (fun p => ⟨torusSite L p, torusSite_mem p⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p q h => ?_, ?_⟩
    · have h' := congrArg Subtype.val h
      have h0 := congrFun h' 0
      have h1 := congrFun h' 1
      simp only [torusSite, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_left_inj, Nat.cast_inj] at h0 h1
      exact Prod.ext (Fin.ext h0) (Fin.ext h1)
    · have hI : (Icc (-(L : ℤ)) L).card = 2 * L + 1 := by
        rw [Int.card_Icc]
        omega
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, box, Fintype.card_piFinset,
        Fin.prod_univ_two, hI]

/-- The neighbour of a site of the box in the direction `k`, with periodic boundaries. -/
def periodicHead (L : ℕ) (b : Bond 2) : Site 2 :=
  Function.update b.1 b.2 (if b.1 b.2 = L then -(L : ℤ) else b.1 b.2 + 1)

private theorem val_add_one_sub (i : Fin (2 * L + 1)) :
    ((i + 1 : Fin (2 * L + 1)) : ℤ) - L
      = if (i : ℤ) - L = L then -(L : ℤ) else (i : ℤ) - L + 1 := by
  rw [Fin.val_add_one]
  by_cases h : i = Fin.last (2 * L)
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (by rw [Fin.val_last]; omega), Nat.cast_zero, zero_sub]
  · have hi : (i : ℕ) ≠ 2 * L := fun h' => h (Fin.ext h')
    rw [ite_eq_right h, ite_eq_right (by omega)]
    push_cast
    ring

theorem periodicHead_torusSite_zero (i j : Fin (2 * L + 1)) :
    periodicHead L (torusSite L (i, j), 0) = torusSite L (i + 1, j) := by
  funext k
  fin_cases k
  · simp only [periodicHead, torusSite, Fin.zero_eta, Function.update_self,
      Matrix.cons_val_zero, val_add_one_sub]
    rfl
  · simp [periodicHead, torusSite]

theorem periodicHead_torusSite_one (i j : Fin (2 * L + 1)) :
    periodicHead L (torusSite L (i, j), 1) = torusSite L (i, j + 1) := by
  funext k
  fin_cases k
  · simp [periodicHead, torusSite]
  · simp only [periodicHead, torusSite, Fin.mk_one, Function.update_self, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, val_add_one_sub]

/-- The configurations of the torus are the configurations of the box. -/
noncomputable def torusConfigEquiv (L : ℕ) :
    (Fin (2 * L + 1) → Fin (2 * L + 1) → ℤˣ) ≃ Config (box 2 L) :=
  (Equiv.curry _ _ _).symm.trans ((torusSiteEquiv L).arrowCongr (Equiv.refl ℤˣ))

theorem spin_torusConfigEquiv (η : ℝ) (σ : Fin (2 * L + 1) → Fin (2 * L + 1) → ℤˣ)
    (p : Fin (2 * L + 1) × Fin (2 * L + 1)) :
    spin (box 2 L) η (torusConfigEquiv L σ) (torusSite L p) = signValue (σ p.1 p.2) := by
  have h : (⟨torusSite L p, torusSite_mem p⟩ : box 2 L) = torusSiteEquiv L p := rfl
  rw [spin, dite_eq_left (torusSite_mem p), h]
  simp [torusConfigEquiv, Equiv.arrowCongr, Function.uncurry]

/-- The energy of the torus as a sum over the sites of the box. -/
theorem torusEnergy_eq_sum_box (J η : ℝ) (σ : Fin (2 * L + 1) → Fin (2 * L + 1) → ℤˣ) :
    torusEnergy J J σ = -J * ∑ b ∈ box 2 L ×ˢ univ,
      spin (box 2 L) η (torusConfigEquiv L σ) b.1
        * spin (box 2 L) η (torusConfigEquiv L σ) (periodicHead L b) := by
  set s := spin (box 2 L) η (torusConfigEquiv L σ) with hs
  have hsum : ∑ b ∈ box 2 L ×ˢ univ, s b.1 * s (periodicHead L b)
      = ∑ i, ∑ j, (signValue (σ i j) * signValue (σ (i + 1) j)
          + signValue (σ i j) * signValue (σ i (j + 1))) := by
    rw [sum_product,
      ← sum_coe_sort (box 2 L) fun x => ∑ k, s x * s (periodicHead L (x, k)),
      ← (torusSiteEquiv L).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h : (torusSiteEquiv L (i, j) : Site 2) = torusSite L (i, j) := rfl
    rw [Fin.sum_univ_two, h, periodicHead_torusSite_zero, periodicHead_torusSite_one, hs,
      spin_torusConfigEquiv, spin_torusConfigEquiv, spin_torusConfigEquiv]
  rw [torusEnergy, hsum, neg_mul, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => (mul_add _ _ _).symm

/-- The box has `2L+1` sites on each of its faces. -/
private theorem card_face (k : Fin 2) (v : ℤ) (s : Finset (Site 2))
    (hs : ∀ x ∈ s, x ∈ box 2 L ∧ x k = v) : s.card ≤ 2 * L + 1 := by
  have h : s.card ≤ (Icc (-(L : ℤ)) L).card := by
    refine card_le_card_of_injOn (fun x => x k.rev) (fun x hx => ?_) fun x hx y hy hxy => ?_
    · exact mem_Icc.mpr (abs_le.mp (mem_box.mp (hs x hx).1 _))
    · funext i
      rcases (show ∀ i k : Fin 2, i = k ∨ i = k.rev by decide) i k with rfl | rfl
      · rw [(hs x hx).2, (hs y hy).2]
      · exact hxy
  refine h.trans_eq ?_
  rw [Int.card_Icc]
  omega

private theorem mem_box_update {x : Site 2} (hx : x ∈ box 2 L) (k : Fin 2) {v : ℤ}
    (hv : |v| ≤ L) : Function.update x k v ∈ box 2 L := by
  refine mem_box.mpr fun i => ?_
  by_cases h : i = k
  · subst h
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact mem_box.mp hx i

private theorem add_unitVec_eq (x : Site 2) (k : Fin 2) :
    x + unitVec k = Function.update x k (x k + 1) := by
  funext i
  by_cases h : i = k
  · subst h
    simp [unitVec]
  · simp [unitVec, h]

/-- At most `2L+1` bonds in each direction leave the box through its upper face. -/
private theorem card_outgoing_le :
    ((box 2 L ×ˢ (univ : Finset (Fin 2))).filter fun b => (Bond.head b) ∉ box 2 L).card
      ≤ 2 * (2 * L + 1) := by
  have h : ∀ k : Fin 2, (((box 2 L ×ˢ (univ : Finset (Fin 2))).filter
      fun b => (Bond.head b) ∉ box 2 L).filter fun b => b.2 = k).card ≤ 2 * L + 1 := by
    intro k
    rw [← card_image_of_injOn (f := Prod.fst)]
    · refine card_face k (L : ℤ) _ fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      simp only [mem_filter, mem_product, mem_univ, and_true] at hb
      obtain ⟨⟨hbox, hhead⟩, rfl⟩ := hb
      refine ⟨hbox, ?_⟩
      by_contra hne
      refine hhead ?_
      have hle := abs_le.mp (mem_box.mp hbox b.2)
      rw [Bond.head, add_unitVec_eq]
      exact mem_box_update hbox _ (abs_le.mpr (by omega))
    · intro a ha b hb hab
      rw [mem_coe, mem_filter] at ha hb
      exact Prod.ext hab (ha.2.trans hb.2.symm)
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
  refine (sum_le_card_nsmul _ _ _ fun k _ => h k).trans_eq ?_
  rw [card_univ, Fintype.card_fin, smul_eq_mul]

/-- At most `2L+1` bonds in each direction enter the box through its lower face. -/
private theorem card_incoming_le :
    (bonds (box 2 L) \ (box 2 L ×ˢ univ)).card ≤ 2 * (2 * L + 1) := by
  have hmem : ∀ b ∈ bonds (box 2 L) \ (box 2 L ×ˢ univ), b.1 ∉ box 2 L ∧ Bond.head b ∈ box 2 L := by
    intro b hb
    rw [Finset.mem_sdiff, mem_bonds, mem_product] at hb
    have h1 : b.1 ∉ box 2 L := fun h => hb.2 ⟨h, mem_univ _⟩
    exact ⟨h1, hb.1.resolve_left h1⟩
  have h : ∀ k : Fin 2, ((bonds (box 2 L) \ (box 2 L ×ˢ univ)).filter fun b => b.2 = k).card
      ≤ 2 * L + 1 := by
    intro k
    rw [← card_image_of_injOn (f := Bond.head)]
    · refine card_face k (-(L : ℤ)) _ fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      rw [mem_filter] at hb
      obtain ⟨hout, hin⟩ := hmem b hb.1
      obtain ⟨-, rfl⟩ := hb
      refine ⟨hin, ?_⟩
      by_contra hne
      refine hout ?_
      have hb1 : b.1 = Function.update (Bond.head b) b.2 ((Bond.head b) b.2 - 1) := by
        funext i
        by_cases hi : i = b.2
        · subst hi
          simp [Bond.head, unitVec]
        · simp [Bond.head, unitVec, hi]
      have hle := abs_le.mp (mem_box.mp hin b.2)
      rw [hb1]
      exact mem_box_update hin _ (abs_le.mpr (by omega))
    · intro a ha b hb hab
      rw [mem_coe, mem_filter] at ha hb
      have h2 : a.2 = b.2 := ha.2.trans hb.2.symm
      refine Prod.ext ?_ h2
      rw [Bond.head, Bond.head, h2] at hab
      exact add_right_cancel hab
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
  refine (sum_le_card_nsmul _ _ _ fun k _ => h k).trans_eq ?_
  rw [card_univ, Fintype.card_fin, smul_eq_mul]

/-- **The boundary costs an energy of order `L`.** -/
theorem abs_torusEnergy_sub_energy_le {J η : ℝ} (hJ : 0 ≤ J) (hη : |η| ≤ 1)
    (σ : Fin (2 * L + 1) → Fin (2 * L + 1) → ℤˣ) :
    |torusEnergy J J σ - energy (box 2 L) η J (torusConfigEquiv L σ)|
      ≤ J * (6 * (2 * L + 1)) := by
  set s := spin (box 2 L) η (torusConfigEquiv L σ) with hs
  have hs1 : ∀ x y, |s x * s y| ≤ 1 := by
    have h : ∀ x, |s x| ≤ 1 := fun x => by
      rw [hs, spin]
      split_ifs
      · rename_i hx
        rcases Int.units_eq_one_or (torusConfigEquiv L σ ⟨x, hx⟩) with h | h <;>
          simp [signValue, h]
      · exact hη
    intro x y
    rw [abs_mul]
    exact (mul_le_mul (h x) (h y) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  set A := box 2 L ×ˢ (univ : Finset (Fin 2)) with hA
  have hsub : A ⊆ bonds (box 2 L) := subset_union_left
  have hsame : ∀ b ∈ A, (Bond.head b) ∈ box 2 L → periodicHead L b = (Bond.head b) := by
    intro b hb hhead
    rw [hA, mem_product] at hb
    have h := abs_le.mp (mem_box.mp hhead b.2)
    rw [Bond.head, add_unitVec_eq, Function.update_self] at h
    rw [periodicHead, Bond.head, add_unitVec_eq, ite_eq_right (by omega)]
  have hsplit : ∑ b ∈ bonds (box 2 L), s b.1 * s (Bond.head b)
        - ∑ b ∈ A, s b.1 * s (periodicHead L b)
      = ∑ b ∈ bonds (box 2 L) \ A, s b.1 * s (Bond.head b)
        + ∑ b ∈ A.filter (fun b => (Bond.head b) ∉ box 2 L),
          (s b.1 * s (Bond.head b) - s b.1 * s (periodicHead L b)) := by
    have h : ∑ b ∈ A.filter (fun b => (Bond.head b) ∉ box 2 L),
          (s b.1 * s (Bond.head b) - s b.1 * s (periodicHead L b))
        = ∑ b ∈ A, (s b.1 * s (Bond.head b) - s b.1 * s (periodicHead L b)) := by
      refine sum_filter_of_ne fun b hb hne hhead => hne ?_
      rw [hsame b hb hhead, sub_self]
    rw [h, sum_sub_distrib, ← sum_sdiff hsub]
    ring
  have hin : |∑ b ∈ bonds (box 2 L) \ A, s b.1 * s (Bond.head b)| ≤ 2 * (2 * L + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun b _ => hs1 _ _).trans ?_)
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast card_incoming_le
  have hout : |∑ b ∈ A.filter (fun b => (Bond.head b) ∉ box 2 L),
      (s b.1 * s (Bond.head b) - s b.1 * s (periodicHead L b))| ≤ 4 * (2 * L + 1) := by
    have h2 : ∀ b ∈ A.filter (fun b => (Bond.head b) ∉ box 2 L),
        |s b.1 * s (Bond.head b) - s b.1 * s (periodicHead L b)| ≤ 2 := fun b _ =>
      (abs_sub _ _).trans ((add_le_add (hs1 _ _) (hs1 _ _)).trans_eq one_add_one_eq_two)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 2 h2).trans ?_)
    have hc : ((A.filter fun b => (Bond.head b) ∉ box 2 L).card : ℝ) ≤ 2 * (2 * L + 1) := by
      exact_mod_cast card_outgoing_le
    rw [nsmul_eq_mul]
    linarith
  have h : torusEnergy J J σ - energy (box 2 L) η J (torusConfigEquiv L σ)
      = J * (∑ b ∈ bonds (box 2 L), s b.1 * s (Bond.head b)
        - ∑ b ∈ A, s b.1 * s (periodicHead L b)) := by
    rw [torusEnergy_eq_sum_box J η σ, energy, ← hs, ← hA]
    ring
  rw [h, abs_mul, abs_of_nonneg hJ, hsplit]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hJ
  linarith

/-- The partition functions of the box and of the torus differ by a boundary term. -/
theorem abs_log_partitionFunction_box_sub_le {J η β : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (hη : |η| ≤ 1) (L : ℕ) :
    |log (partitionFunction (energy (box 2 L) η J) β)
        - log (torusPartitionFunction (2 * L + 1) (2 * L + 1) (β * J) (β * J))|
      ≤ β * J * (6 * (2 * L + 1)) := by
  set C := β * J * (6 * (2 * L + 1)) with hC
  have htorus : torusPartitionFunction (2 * L + 1) (2 * L + 1) (β * J) (β * J)
      = ∑ σ : Fin (2 * L + 1) → Fin (2 * L + 1) → ℤˣ, exp (-β * torusEnergy J J σ) := by
    refine sum_congr rfl fun σ _ => ?_
    congr 1
    simp only [torusEnergy, neg_mul, one_mul, mul_neg, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hbox : partitionFunction (energy (box 2 L) η J) β
      = ∑ σ, exp (-β * energy (box 2 L) η J (torusConfigEquiv L σ)) :=
    ((torusConfigEquiv L).sum_comp fun τ => exp (-β * energy (box 2 L) η J τ)).symm
  have hle : ∀ E F : (Fin (2 * L + 1) → Fin (2 * L + 1) → ℤˣ) → ℝ,
      (∀ σ, |E σ - F σ| ≤ J * (6 * (2 * L + 1))) →
      log (∑ σ, exp (-β * E σ)) ≤ C + log (∑ σ, exp (-β * F σ)) := by
    intro E F h
    have hpos : ∀ G : (Fin (2 * L + 1) → Fin (2 * L + 1) → ℤˣ) → ℝ,
        0 < ∑ σ, exp (-β * G σ) := fun G => sum_pos (fun _ _ => exp_pos _) univ_nonempty
    have hsum : ∑ σ, exp (-β * E σ) ≤ exp C * ∑ σ, exp (-β * F σ) := by
      rw [mul_sum]
      refine sum_le_sum fun σ _ => ?_
      rw [← exp_add, exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (h σ)).1 hβ
      rw [hC]
      linarith
    have := log_le_log (hpos E) hsum
    rwa [log_mul (exp_ne_zero _) (hpos F).ne', log_exp] at this
  have hE := fun σ => abs_torusEnergy_sub_energy_le (L := L) hJ hη σ
  have h1 := hle (fun σ => torusEnergy J J σ)
    (fun σ => energy (box 2 L) η J (torusConfigEquiv L σ)) hE
  have h2 := hle (fun σ => energy (box 2 L) η J (torusConfigEquiv L σ))
    (fun σ => torusEnergy J J σ) fun σ => by
      rw [abs_sub_comm]
      exact hE σ
  rw [htorus, hbox, abs_le]
  constructor <;> linarith

/-- **Onsager's free energy in the boxes** `[-L, L]²`, for every boundary spin `η ∈ [-1, 1]`. -/
theorem tendsto_log_partitionFunction_box {J η β : ℝ} (hJ : 0 < J) (hβ : 0 < β) (hη : |η| ≤ 1) :
    Tendsto (fun L : ℕ => log (partitionFunction (energy (box 2 L) η J) β)
        / ((2 * L + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 (onsagerFreeEntropy (β * J) (β * J))) := by
  have hK : 0 < β * J := mul_pos hβ hJ
  have hside : Tendsto (fun L : ℕ => (2 * L, 2 * L)) atTop atTop := by
    have h : Tendsto (fun L : ℕ => 2 * L) atTop atTop :=
      tendsto_atTop_mono (fun L => by rw [id]; omega) tendsto_id
    rw [← prod_atTop_atTop_eq]
    exact h.prodMk h
  have htorus := (tendsto_log_torusPartitionFunction hK hK.le).comp hside
  have herr : Tendsto (fun L : ℕ => β * J * 6 / ((2 * L + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat (β * J * 6)).comp ?_
    exact tendsto_atTop_mono (fun L => by rw [id]; omega) tendsto_id
  have hdiff : Tendsto (fun L : ℕ => (log (partitionFunction (energy (box 2 L) η J) β)
      - log (torusPartitionFunction (2 * L + 1) (2 * L + 1) (β * J) (β * J)))
        / ((2 * L + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun L => ?_) herr
    have hN : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
    have h := abs_log_partitionFunction_box_sub_le hJ.le hβ.le hη L
    rw [norm_eq_abs, abs_div, abs_of_pos (pow_pos hN 2), div_le_iff₀ (pow_pos hN 2)]
    refine h.trans_eq ?_
    push_cast at hN ⊢
    field_simp
  have h := hdiff.add htorus
  rw [zero_add] at h
  refine h.congr fun L => ?_
  simp only [Function.comp_apply]
  rw [sq, sub_div, sub_add_cancel]

/-- **The free energy per site** of the two-dimensional Ising model in the thermodynamic limit
is `-T p(J/T, J/T)`. -/
theorem tendsto_freeEnergy_box {J η T : ℝ} (hJ : 0 < J) (hT : 0 < T) (hη : |η| ≤ 1) :
    Tendsto (fun L : ℕ => freeEnergy (energy (box 2 L) η J) T / ((2 * L + 1 : ℕ) : ℝ) ^ 2) atTop
      (𝓝 (-T * onsagerFreeEntropy (J / T) (J / T))) := by
  have h := (tendsto_log_partitionFunction_box hJ (inv_pos.mpr hT) hη).const_mul (-T)
  rw [inv_mul_eq_div] at h
  refine h.congr fun L => ?_
  rw [freeEnergy, mul_div_assoc]

end PhysicsMath.StatisticalMechanics.IsingModel
