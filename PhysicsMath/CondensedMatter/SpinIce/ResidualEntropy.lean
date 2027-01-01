module

public import PhysicsMath.CondensedMatter.SpinIce.Tetrahedron
public import PhysicsMath.StatisticalMechanics.Canonical.Temperature
public import PhysicsMath.Mathematics.EulerianOrientations

/-!
# Spin ice: the number of ice states and the entropy at zero temperature

In ice every oxygen atom has two hydrogen atoms near and two far; in Ho₂Ti₂O₇ and Dy₂Ti₂O₇ two
spins of every tetrahedron point in and two out. The crystal is modelled as a finite graph whose
vertices `a : V` are the tetrahedra (oxygen atoms) and whose edges are the spins (hydrogen bonds).
Every vertex has four edge ends `(a, i)`, `i : Fin 4`, and `bond` joins them in pairs. Several
edges between the same two vertices are allowed (small periodic crystals have them). A state gives
every end `(a, i)` the direction of its spin as seen from `a`: `true` if it points in. The two
ends of an edge see opposite directions.

With `N` vertices there are `2N` spins. The number `W` of ice states obeys **Pauling's estimate as
a lower bound**, `W ≥ 2 (3/2)^N`, for every such graph; for a bipartite graph (the pyrochlore
lattice, whose tetrahedra have two orientations, or the square lattice) also `W² ≤ 6^N`. Hence the
entropy per spin lies between `½ log (3/2) = 0.203` and `¼ log 6 = 0.448`, and does not vanish in
the limit of a large crystal.

## Physical assumptions
- The model of `Tetrahedron.lean` on every tetrahedron: classical spins along fixed axes with an
  exchange between the four spins of a tetrahedron, no dipolar or further couplings.
- The canonical distribution (`StatisticalMechanics/Canonical/`) with `k_B = 1`.

## Main results
- `two_mul_pow_le_card_iceStates`: `2 (3/2)^N ≤ W`
- `card_iceStates_sq_le`: `W² ≤ 6^N` for a bipartite crystal
- `log_card_iceStates_mem_Icc`: the bounds on the entropy per spin
- `groundStates_energy_eq`: for `K > 0` the ground states are the ice states
- `tendsto_entropy_atTop`: as `T → 0` the entropy tends to `log W`
- `tendsto_entropy_zero`, `released_entropy_le`: the entropy released between zero and infinite
  temperature is `2N log 2 - log W ≤ 2N log 2 - N log (3/2) - log 2`, less than `log 2` per spin

## Not covered
Lieb's exact value `(4/3)^(3/2)` per vertex for the square lattice (1967) is not proved. It and
the numerical and measured values for ice and spin ice are close to Pauling's; Ramirez et al.
(1999) found that the integral of `C/T` in Dy₂Ti₂O₇ falls short of `R log 2` per mole of spins by
about Pauling's entropy. Nagle (1966) computed the entropy of three-dimensional ice by series.

## References
- J. D. Bernal, R. H. Fowler, *A theory of water and ionic solution, with particular reference to
  hydrogen and hydroxyl ions*, J. Chem. Phys. **1**, 515 (1933)
- L. Pauling, *The structure and entropy of ice and of other crystals with some randomness of
  atomic arrangement*, J. Am. Chem. Soc. **57**, 2680 (1935)
- P. W. Anderson, *Ordering and antiferromagnetism in ferrites*, Phys. Rev. **102**, 1008 (1956)
- J. F. Nagle, *Lattice statistics of hydrogen bonded crystals. I. The residual entropy of ice*,
  J. Math. Phys. **7**, 1484 (1966)
- E. H. Lieb, *Exact solution of the problem of the entropy of two-dimensional ice*,
  Phys. Rev. Lett. **18**, 692 (1967)
- A. Schrijver, *Bounds on the number of Eulerian orientations*, Combinatorica **3**, 375 (1983)
- A. P. Ramirez, A. Hayashi, R. J. Cava, R. Siddharthan, B. S. Shastry, *Zero-point entropy in
  'spin ice'*, Nature **399**, 333 (1999)
-/

@[expose] public section

open Real Finset Equiv Filter
open PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical
open scoped Topology Nat

namespace PhysicsMath.CondensedMatter.SpinIce

/-- A crystal of corner-sharing tetrahedra: the four edge ends of every vertex `a : V`, and the
pairs of ends which are the two ends of one spin. -/
structure Crystal (V : Type*) where
  /-- The involution which exchanges the two ends of every spin. -/
  bond : Perm (V × Fin 4)
  /-- Every end belongs to exactly one spin, which has two different ends. -/
  isPairing : IsPairing bond

variable {V : Type*} (C : Crystal V)

/-- A state of the crystal: the direction of every spin, seen from both of its ends. -/
abbrev Crystal.State : Type _ :=
  {s : V × Fin 4 → Bool // IsAlternating C.bond s}

/-- The four spins of the tetrahedron `a` in the state `s`. -/
def spinsAt (s : V × Fin 4 → Bool) (a : V) : TetraState :=
  fun i => s (a, i)

/-- The charge of the tetrahedron `a`: half of the number of its spins pointing in minus the number
pointing out. -/
def charge (s : V × Fin 4 → Bool) (a : V) : ℤ :=
  tetraCharge (spinsAt s a)

/-- A state obeys the ice rule if every tetrahedron has two spins in and two out. -/
def IsIce (s : V × Fin 4 → Bool) : Prop :=
  ∀ a, charge s a = 0

instance [Fintype V] : DecidablePred (IsIce (V := V)) :=
  fun _ => inferInstanceAs (Decidable (∀ _, _))

variable [Fintype V] [DecidableEq V]

noncomputable instance : Fintype C.State :=
  @Subtype.fintype _ _ (Classical.decPred _) _

/-- The net inflow of ingoing ends at a vertex is twice its charge. -/
theorem netInflow_eq_two_mul_charge (s : V × Fin 4 → Bool) (a : V) :
    netInflow Prod.fst s a = 2 * charge s a := by
  have h : netInflow Prod.fst s a = ∑ i, spinSign (spinsAt s a i) := by
    rw [netInflow, sum_filter, Fintype.sum_prod_type,
      Fintype.sum_eq_single a fun b hb => sum_eq_zero fun i _ => ite_eq_right hb]
    exact sum_congr rfl fun i _ => ite_eq_left rfl
  rw [h, sum_spinSign, charge]

/-- The ice states of the crystal. -/
noncomputable def iceStates : Finset C.State :=
  univ.filter fun s => IsIce s.1

theorem mem_iceStates {s : C.State} : s ∈ iceStates C ↔ IsIce s.1 := by
  simp [iceStates]

private theorem card_fibre (a : V) :
    Fintype.card {x : V × Fin 4 // x.1 = a} = 2 * 2 :=
  let e : {x : V × Fin 4 // x.1 = a} ≃ Fin 4 :=
    { toFun := fun x => x.1.2
      invFun := fun i => ⟨(a, i), rfl⟩
      left_inv := fun ⟨_, h⟩ => by subst h; rfl
      right_inv := fun _ => rfl }
  (Fintype.card_congr e).trans (Fintype.card_fin 4)

/-- The ice states are the Eulerian orientations of the graph. -/
theorem card_iceStates :
    (iceStates C).card = (eulerianOrientations C.bond Prod.fst).card := by
  refine card_bij (fun s _ => s.1) (fun s hs => ?_) (fun _ _ _ _ h => Subtype.ext h)
    (fun s hs => ?_)
  · refine mem_eulerianOrientations.2 ⟨s.2, fun a => ?_⟩
    rw [netInflow_eq_two_mul_charge, (mem_iceStates C).1 hs a, mul_zero]
  · obtain ⟨h1, h2⟩ := mem_eulerianOrientations.1 hs
    refine ⟨⟨s, h1⟩, (mem_iceStates C).2 fun a => ?_, rfl⟩
    have := h2 a
    rw [netInflow_eq_two_mul_charge] at this
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-- A crystal of `N` tetrahedra has `2^(2N)` states: it contains `2N` spins. -/
theorem card_state : Fintype.card C.State = 2 ^ (2 * Fintype.card V) := by
  rw [← card_orientations C.isPairing (m := 2 * Fintype.card V)]
  · exact Fintype.card_of_subtype _ fun s => mem_orientations
  · rw [Fintype.card_prod, Fintype.card_fin]
    ring

/-- **Pauling's number of ice states is a lower bound**: `W ≥ 2 (3/2)^N`. -/
theorem two_mul_pow_le_card_iceStates [Nonempty V] :
    2 * (3 / 2 : ℝ) ^ Fintype.card V ≤ (iceStates C).card := by
  have h := two_mul_prod_le_card_mul_prod (v := Prod.fst) (d := fun _ => 2) C.isPairing card_fibre
  rw [← card_iceStates, prod_const, prod_const, prod_const, card_univ, mul_assoc,
    ← mul_pow] at h
  have h' : (2 : ℝ) * 24 ^ Fintype.card V
      ≤ (iceStates C).card * 16 ^ Fintype.card V := by
    have e1 : (2 * 2)! = 24 := by decide
    have e2 : (2)! * (2 ^ 2 * (2)!) = 16 := by decide
    rw [e1, e2] at h
    exact_mod_cast h
  have e : (24 : ℝ) ^ Fintype.card V
      = (3 / 2) ^ Fintype.card V * 16 ^ Fintype.card V := by
    rw [← mul_pow]
    norm_num
  rw [e, ← mul_assoc] at h'
  exact le_of_mul_le_mul_right h' (by positivity)

theorem iceStates_nonempty : (iceStates C).Nonempty := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨⟨fun _ => false, fun x => (hV.false x.1).elim⟩, (mem_iceStates C).2 isEmptyElim⟩
  have h := two_mul_pow_le_card_iceStates C
  have h0 : (0 : ℝ) < (iceStates C).card := lt_of_lt_of_le (by positivity) h
  exact card_pos.1 (by exact_mod_cast h0)

/-- A crystal is bipartite if its tetrahedra fall into two classes such that every spin belongs to
one tetrahedron of each class. -/
def Crystal.IsBipartite (C : Crystal V) : Prop :=
  ∃ A : Finset V, ∀ x, x.1 ∈ A ↔ (C.bond x).1 ∉ A

/-- The smallest periodic crystal: two tetrahedra which share all four spins. -/
def Crystal.double : Crystal (Fin 2) where
  bond := Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl _)
  isPairing :=
    ⟨fun x => Prod.ext (Equiv.swap_apply_self _ _ _) rfl,
      fun x h => (by decide : ∀ a : Fin 2, Equiv.swap 0 1 a ≠ a) x.1 (congrArg Prod.fst h)⟩

theorem Crystal.isBipartite_double : Crystal.double.IsBipartite :=
  ⟨{0}, fun x => (by decide : ∀ a : Fin 2, a ∈ ({0} : Finset (Fin 2))
    ↔ Equiv.swap 0 1 a ∉ ({0} : Finset (Fin 2))) x.1⟩

/-- **Upper bound for a bipartite crystal**: the tetrahedra of one class contain every spin once,
hence `W ≤ 6^(N/2)`. -/
theorem card_iceStates_sq_le (hC : C.IsBipartite) :
    (iceStates C).card ^ 2 ≤ 6 ^ Fintype.card V := by
  obtain ⟨A, hA⟩ := hC
  -- the two classes have the same number of tetrahedra
  have h4 : (A ×ˢ (univ : Finset (Fin 4))).card = (Aᶜ ×ˢ (univ : Finset (Fin 4))).card := by
    refine card_nbij' C.bond C.bond (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => C.isPairing.apply_apply x) (fun x _ => C.isPairing.apply_apply x)
    · rw [mem_coe, mem_product] at hx ⊢
      exact ⟨mem_compl.2 ((hA x).1 hx.1), mem_univ _⟩
    · rw [mem_coe, mem_product] at hx ⊢
      refine ⟨not_not.1 fun h => mem_compl.1 hx.1 ((hA x).2 h), mem_univ _⟩
  rw [card_product, card_product, card_univ, Fintype.card_fin, card_compl] at h4
  have hN : Fintype.card V = A.card * 2 := by
    have := card_le_univ A
    omega
  have h := card_eulerian_le_prod_choose (v := Prod.fst) (d := fun _ => 2) A hA card_fibre
  have e6 : (2 * 2).choose 2 = 6 := by decide
  rw [← card_iceStates, prod_const, e6] at h
  rw [hN, pow_mul]
  exact Nat.pow_le_pow_left h 2

/-- **The entropy per spin of the ice states** of a bipartite crystal of `N` tetrahedra, with its
`2N` spins, lies between `½ log (3/2)` and `¼ log 6`. -/
theorem log_card_iceStates_mem_Icc [Nonempty V] (hC : C.IsBipartite) :
    log (iceStates C).card / (2 * Fintype.card V) ∈ Set.Icc (log (3 / 2) / 2) (log 6 / 4) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hW : (0 : ℝ) < (iceStates C).card := by exact_mod_cast (iceStates_nonempty C).card_pos
  have h1 := log_le_log (by positivity) (two_mul_pow_le_card_iceStates C)
  rw [log_mul two_ne_zero (by positivity), log_pow] at h1
  have h2 : ((iceStates C).card : ℝ) ^ 2 ≤ 6 ^ Fintype.card V := by
    exact_mod_cast card_iceStates_sq_le C hC
  have h3 := log_le_log (by positivity) h2
  rw [log_pow, log_pow] at h3
  have h4 : 0 ≤ log 2 := log_nonneg one_le_two
  push_cast at h3
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-! ### Energy and entropy -/

/-- The exchange energy of the crystal: the sum over the tetrahedra. -/
noncomputable def energy (K : ℝ) (s : C.State) : ℝ :=
  ∑ a, exchangeEnergy K (spinsAt s.1 a)

omit [DecidableEq V] in
/-- The energy is a constant plus `2K/3` times the sum of the squares of the charges. -/
theorem energy_eq (K : ℝ) (s : C.State) :
    energy C K s = 2 * K / 3 * ∑ a, (charge s.1 a : ℝ) ^ 2 - 2 * K / 3 * Fintype.card V := by
  simp only [energy, exchangeEnergy_eq, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one, mul_sub, charge]
  ring

omit [DecidableEq V] in
private theorem sum_charge_sq_eq_zero_iff (s : V × Fin 4 → Bool) :
    ∑ a, (charge s a : ℝ) ^ 2 = 0 ↔ IsIce s := by
  rw [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp [IsIce]

/-- **The ground states are the ice states** if the exchange is ferromagnetic. -/
theorem groundStates_energy_eq {K : ℝ} (hK : 0 < K) :
    groundStates (energy C K) = iceStates C := by
  have hK' : 0 < 2 * K / 3 := by positivity
  have h : ∀ s t, energy C K s ≤ energy C K t
      ↔ ∑ a, (charge s.1 a : ℝ) ^ 2 ≤ ∑ a, (charge t.1 a : ℝ) ^ 2 := fun s t => by
    rw [energy_eq, energy_eq, sub_le_sub_iff_right, mul_le_mul_iff_of_pos_left hK']
  ext s
  rw [mem_groundStates, mem_iceStates, ← sum_charge_sq_eq_zero_iff]
  simp only [h]
  constructor
  · intro hs
    obtain ⟨t, ht⟩ := iceStates_nonempty C
    have h0 := (sum_charge_sq_eq_zero_iff t.1).2 ((mem_iceStates C).1 ht)
    exact le_antisymm (h0 ▸ hs t) (sum_nonneg fun _ _ => sq_nonneg _)
  · intro hs t
    rw [hs]
    exact sum_nonneg fun _ _ => sq_nonneg _

theorem nonempty_state : Nonempty C.State :=
  let ⟨s, _⟩ := iceStates_nonempty C
  ⟨s⟩

/-- **The entropy at zero temperature** is the logarithm of the number of ice states. -/
theorem tendsto_entropy_atTop {K : ℝ} (hK : 0 < K) :
    Tendsto (fun β => entropy (canonical (energy C K) β)) atTop
      (𝓝 (log (iceStates C).card)) := by
  have := nonempty_state C
  rw [← groundStates_energy_eq C hK]
  exact tendsto_entropy_canonical_atTop _

/-- The entropy is continuous in the inverse temperature; at `β = 0` it is that of `2N` free
spins. -/
theorem tendsto_entropy_zero (K : ℝ) :
    Tendsto (fun β => entropy (canonical (energy C K) β)) (𝓝 0)
      (𝓝 (2 * Fintype.card V * log 2)) := by
  have := nonempty_state C
  have hcont : Continuous fun β => entropy (canonical (energy C K) β) := by
    refine continuous_finsetSum _ fun s _ => continuous_negMulLog.comp ?_
    refine Continuous.div (by fun_prop) ?_ fun β => ?_
    · exact continuous_finsetSum _ fun _ _ => by fun_prop
    · exact (sum_pos (fun _ _ => exp_pos _) univ_nonempty).ne'
  have h0 : entropy (canonical (energy C K) 0) = 2 * Fintype.card V * log 2 := by
    have hn : (Fintype.card C.State : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [entropy, sum_congr rfl fun s _ => congrArg negMulLog (canonical_zero (energy C K) s),
      sum_const, card_univ, nsmul_eq_mul, negMulLog, log_inv, neg_mul_neg,
      mul_inv_cancel_left₀ hn, card_state]
    push_cast [log_pow]
    ring
  exact h0 ▸ hcont.tendsto 0

/-- **The entropy released on heating** from zero to infinite temperature, `2N log 2 - log W`, falls
short of `log 2` per spin by at least Pauling's entropy. -/
theorem released_entropy_le [Nonempty V] :
    2 * Fintype.card V * log 2 - log (iceStates C).card
      ≤ 2 * Fintype.card V * log 2 - Fintype.card V * log (3 / 2) - log 2 := by
  have h := log_le_log (by positivity) (two_mul_pow_le_card_iceStates C)
  rw [log_mul two_ne_zero (by positivity), log_pow] at h
  linarith

end PhysicsMath.CondensedMatter.SpinIce
