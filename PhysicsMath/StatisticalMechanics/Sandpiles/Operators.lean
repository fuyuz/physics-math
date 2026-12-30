module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Int.Interval
public import PhysicsMath.StatisticalMechanics.Sandpiles.Abelian

/-!
# Adding grains: the operators of Dhar and the recurrent configurations

Adding a grain at the site `x` and letting the avalanche run maps the stable configurations to
themselves. These operators commute and satisfy one relation for every site. A stable
configuration is recurrent if it can be reached from every stable configuration by adding grains;
on the recurrent configurations every operator is a permutation.

## Physical assumptions
The rule of toppling of `Toppling.lean` and the assumption that an avalanche is over before the
next grain is added. Both are inputs that describe a model.

## Main definitions
- `StableConfig Δ`: the stable configurations with nonnegative numbers of grains
- `addGrains hΔ ξ`, `addGrain hΔ x`
- `IsRecurrent hΔ η`

## Main results
- `addGrains_addGrains`, `commute_addGrain`: the operators commute
- `addGrain_pow_diag`: `a_x ^ Δ x x = ∏_{y ≠ x} a_y ^ (-Δ x y)`
- `isRecurrent_maxConfig`, `bijOn_addGrain`, `eventually_isRecurrent_addGrains`

## References
- D. Dhar, *Self-organized critical state of sandpile automaton models*, Phys. Rev. Lett. **64**,
  1613 (1990)
- D. Dhar, *Theoretical studies of self-organized criticality*, Physica A **369**, 29 (2006)
- A. E. Holroyd, L. Levine, K. Mészáros, Y. Peres, J. Propp, D. B. Wilson, *Chip-Firing and
  Rotor-Routing on Directed Graphs*, Progress in Probability **60**, 331 (2008)
-/

@[expose] public section

open Finset Matrix

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : Matrix V V ℤ}

/-- The stable configurations with nonnegative numbers of grains. -/
def stableConfigs (Δ : Matrix V V ℤ) : Finset (V → ℤ) :=
  Fintype.piFinset fun x => Ico 0 (Δ x x)

/-- A stable configuration of the model. -/
abbrev StableConfig (Δ : Matrix V V ℤ) := ↥(stableConfigs Δ)

theorem mem_stableConfigs {η : V → ℤ} : η ∈ stableConfigs Δ ↔ 0 ≤ η ∧ IsStable Δ η := by
  simp [stableConfigs, Pi.le_def, IsStable, forall_and]

theorem StableConfig.nonneg (η : StableConfig Δ) : 0 ≤ (η : V → ℤ) :=
  (mem_stableConfigs.1 η.2).1

theorem StableConfig.isStable (η : StableConfig Δ) : IsStable Δ η :=
  (mem_stableConfigs.1 η.2).2

/-- Numbers of added grains, as integers. -/
def grains (ξ : V → ℕ) : V → ℤ := fun x => ξ x

omit [Fintype V] [DecidableEq V] in
theorem grains_nonneg (ξ : V → ℕ) : 0 ≤ grains ξ := fun x => Int.natCast_nonneg (ξ x)

omit [Fintype V] [DecidableEq V] in
theorem grains_add (ξ ζ : V → ℕ) : grains (ξ + ζ) = grains ξ + grains ζ := by
  funext x
  simp [grains]

/-- Add `ξ x` grains at every site `x` and let the avalanche run. -/
noncomputable def addGrains (hΔ : IsTopplingMatrix Δ) (ξ : V → ℕ) (η : StableConfig Δ) :
    StableConfig Δ :=
  ⟨stabilize Δ (η + grains ξ), mem_stableConfigs.2
    ⟨stabilize_nonneg hΔ (add_nonneg η.nonneg (grains_nonneg ξ)),
      isStable_stabilize hΔ (add_nonneg η.nonneg (grains_nonneg ξ))⟩⟩

variable {hΔ : IsTopplingMatrix Δ}

theorem coe_addGrains (ξ : V → ℕ) (η : StableConfig Δ) :
    (addGrains hΔ ξ η : V → ℤ) = stabilize Δ (η + grains ξ) := rfl

theorem addGrains_eq_of_stabilize {ξ ζ : V → ℕ} {η θ : StableConfig Δ}
    (h : stabilize Δ (η + grains ξ) = stabilize Δ (θ + grains ζ)) :
    addGrains hΔ ξ η = addGrains hΔ ζ θ := Subtype.ext h

/-- If the grains fit, nothing topples. -/
theorem coe_addGrains_of_isStable {ξ : V → ℕ} {η : StableConfig Δ}
    (h : IsStable Δ (η + grains ξ)) : (addGrains hΔ ξ η : V → ℤ) = η + grains ξ :=
  stabilize_of_isStable hΔ.offDiag_nonpos h

@[simp]
theorem addGrains_zero (η : StableConfig Δ) : addGrains hΔ 0 η = η := by
  have h : grains (0 : V → ℕ) = 0 := by
    funext x
    simp [grains]
  refine Subtype.ext ?_
  rw [coe_addGrains_of_isStable (by simpa [h] using η.isStable), h, add_zero]

/-- **Grains may be added in any order and in portions.** -/
theorem addGrains_addGrains (ξ ζ : V → ℕ) (η : StableConfig Δ) :
    addGrains hΔ ξ (addGrains hΔ ζ η) = addGrains hΔ (ζ + ξ) η := by
  refine Subtype.ext ?_
  rw [coe_addGrains, coe_addGrains, coe_addGrains, grains_add, ← add_assoc]
  exact stabilize_add hΔ (add_nonneg η.nonneg (grains_nonneg ζ)) (grains_nonneg ξ)

theorem addGrains_comm (ξ ζ : V → ℕ) (η : StableConfig Δ) :
    addGrains hΔ ξ (addGrains hΔ ζ η) = addGrains hΔ ζ (addGrains hΔ ξ η) := by
  rw [addGrains_addGrains, addGrains_addGrains, add_comm]

/-- The operator of Dhar: add one grain at `x` and let the avalanche run. -/
noncomputable def addGrain (hΔ : IsTopplingMatrix Δ) (x : V) : Function.End (StableConfig Δ) :=
  addGrains hΔ (Pi.single x 1)

/-- **The operators commute.** -/
theorem commute_addGrain (x y : V) : Commute (addGrain hΔ x) (addGrain hΔ y) :=
  funext fun η => addGrains_comm _ _ η

theorem addGrain_pow (x : V) (n : ℕ) : addGrain hΔ x ^ n = addGrains hΔ (Pi.single x n) := by
  induction n with
  | zero =>
    funext η
    rw [Pi.single_zero, addGrains_zero]
    rfl
  | succ n ih =>
    funext η
    rw [pow_succ', ih]
    change addGrains hΔ (Pi.single x 1) (addGrains hΔ (Pi.single x n) η) = _
    rw [addGrains_addGrains, ← Pi.single_add]

/-- `addGrains` as an element of the monoid of maps of the stable configurations. -/
noncomputable def addGrainsEnd (hΔ : IsTopplingMatrix Δ) (ξ : V → ℕ) :
    Function.End (StableConfig Δ) :=
  addGrains hΔ ξ

theorem noncommProd_addGrainsEnd (s : Finset V) (ξ : V → V → ℕ)
    (h : (s : Set V).Pairwise fun a b => Commute (addGrainsEnd hΔ (ξ a)) (addGrainsEnd hΔ (ξ b))) :
    s.noncommProd (fun y => addGrainsEnd hΔ (ξ y)) h = addGrainsEnd hΔ (∑ y ∈ s, ξ y) := by
  induction s using Finset.induction with
  | empty =>
    funext η
    rw [noncommProd_empty, sum_empty]
    exact (addGrains_zero η).symm
  | insert a s ha ih =>
    funext η
    rw [noncommProd_insert_of_notMem _ _ _ _ ha, ih, sum_insert ha, add_comm]
    exact addGrains_addGrains _ _ η

/-- One toppling of `x` turns `Δ x x` grains at `x` into `-Δ x y` grains at every other `y`. -/
theorem addGrains_diag (x : V) :
    addGrains hΔ (Pi.single x (Δ x x).toNat : V → ℕ)
      = addGrains hΔ (∑ y ∈ univ.erase x, (Pi.single y (-Δ x y).toNat : V → ℕ)) := by
  funext η
  refine Subtype.ext ?_
  set ξ : V → ℕ := Pi.single x (Δ x x).toNat with hξ
  have hd : ((Δ x x).toNat : ℤ) = Δ x x := Int.toNat_of_nonneg (hΔ.diag_pos x).le
  have hlegal : IsLegal Δ (η + grains ξ) [x] := by
    refine ⟨?_, trivial⟩
    have := η.nonneg x
    simp only [Pi.add_apply, grains, hξ, Pi.single_eq_same, hd, Pi.zero_apply] at this ⊢
    omega
  have e : topple Δ (η + grains ξ) (counts [x])
      = η + grains (∑ y ∈ univ.erase x, (Pi.single y (-Δ x y).toNat : V → ℕ)) := by
    rw [topple_counts_cons, counts_nil, topple_zero]
    funext z
    rcases eq_or_ne z x with rfl | hz
    · simp [grains, hξ, hd, Finset.sum_apply, Pi.single_apply]
    · have : ((-Δ x z).toNat : ℤ) = -Δ x z :=
        Int.toNat_of_nonneg (neg_nonneg.2 (hΔ.offDiag_nonpos x z hz.symm))
      simp [grains, hξ, hz, Finset.sum_apply, Pi.single_apply, this, sub_eq_add_neg]
  rw [coe_addGrains, coe_addGrains, hlegal.stabilize_eq hΔ
    (add_nonneg η.nonneg (grains_nonneg _)), e]

/-- **The relations of Dhar**: `a_x ^ Δ x x = ∏_{y ≠ x} a_y ^ (-Δ x y)`. -/
theorem addGrain_pow_diag (x : V) :
    addGrain hΔ x ^ (Δ x x).toNat
      = (univ.erase x).noncommProd (fun y => addGrain hΔ y ^ (-Δ x y).toNat)
          fun a _ b _ _ => (commute_addGrain a b).pow_pow _ _ := by
  have h : ∀ y n, addGrain hΔ y ^ n = addGrainsEnd hΔ (Pi.single y n) := addGrain_pow
  simp only [h]
  rw [noncommProd_addGrainsEnd]
  exact addGrains_diag x

/-- A property of numbers of grains that survives one more grain holds for all numbers. -/
theorem grains_induction {P : (V → ℕ) → Prop} (h0 : P 0)
    (h : ∀ ξ x, P ξ → P (ξ + Pi.single x 1)) (ξ : V → ℕ) : P ξ := by
  induction hn : ∑ x, ξ x generalizing ξ with
  | zero =>
    have : ξ = 0 := funext fun x => (sum_eq_zero_iff.1 hn) x (mem_univ x)
    exact this ▸ h0
  | succ n ih =>
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x, ξ x ≠ 0 by omega)
    have e : ξ = (ξ - Pi.single x 1) + Pi.single x 1 := by
      funext y
      rcases eq_or_ne y x with rfl | hy
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [hy]
    have hs : ∑ y, ξ y = ∑ y, (ξ - Pi.single x 1 : V → ℕ) y + 1 := by
      conv_lhs => rw [e]
      simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
    rw [e]
    exact h _ x (ih _ (by omega))

/-! ### Recurrent configurations -/

/-- A stable configuration is **recurrent** if it can be reached from every stable configuration
by adding grains. -/
def IsRecurrent (hΔ : IsTopplingMatrix Δ) (η : StableConfig Δ) : Prop :=
  ∀ ζ : StableConfig Δ, ∃ ξ, addGrains hΔ ξ ζ = η

/-- The full configuration, with `Δ x x - 1` grains at every site. -/
def maxConfig (hΔ : IsTopplingMatrix Δ) : StableConfig Δ :=
  ⟨fun x => Δ x x - 1, mem_stableConfigs.2
    ⟨fun x => Int.le_sub_one_of_lt (hΔ.diag_pos x), fun _ => sub_one_lt _⟩⟩

theorem coe_maxConfig (x : V) : (maxConfig hΔ : V → ℤ) x = Δ x x - 1 := rfl

/-- Any configuration that fits below the full one can be filled up. -/
theorem addGrains_toNat_maxConfig (ζ : StableConfig Δ) :
    addGrains hΔ (fun x => (Δ x x - 1 - (ζ : V → ℤ) x).toNat) ζ = maxConfig hΔ := by
  have e : (ζ : V → ℤ) + grains (fun x => (Δ x x - 1 - (ζ : V → ℤ) x).toNat) = maxConfig hΔ := by
    funext x
    have := ζ.isStable x
    simp only [Pi.add_apply, grains, coe_maxConfig]
    omega
  refine Subtype.ext ?_
  rw [coe_addGrains_of_isStable (e ▸ (maxConfig hΔ).isStable), e]

/-- **The full configuration is recurrent.** -/
theorem isRecurrent_maxConfig : IsRecurrent hΔ (maxConfig hΔ) := fun ζ =>
  ⟨_, addGrains_toNat_maxConfig ζ⟩

theorem IsRecurrent.addGrains {η : StableConfig Δ} (h : IsRecurrent hΔ η) (ξ : V → ℕ) :
    IsRecurrent hΔ (Sandpiles.addGrains hΔ ξ η) := fun ζ => by
  obtain ⟨ξ', h'⟩ := h ζ
  exact ⟨ξ' + ξ, by rw [← addGrains_addGrains, h']⟩

/-- The recurrent configurations are those that can be reached from the full one. -/
theorem isRecurrent_iff_exists_addGrains_maxConfig {η : StableConfig Δ} :
    IsRecurrent hΔ η ↔ ∃ ξ, addGrains hΔ ξ (maxConfig hΔ) = η :=
  ⟨fun h => h _, fun ⟨ξ, h⟩ => h ▸ isRecurrent_maxConfig.addGrains ξ⟩

open scoped Classical in
/-- The set of the recurrent configurations. -/
noncomputable def recurrentConfigs (hΔ : IsTopplingMatrix Δ) : Finset (StableConfig Δ) :=
  univ.filter (IsRecurrent hΔ)

theorem mem_recurrentConfigs {η : StableConfig Δ} :
    η ∈ recurrentConfigs hΔ ↔ IsRecurrent hΔ η := by
  simp [recurrentConfigs]

theorem recurrentConfigs_nonempty : (recurrentConfigs hΔ).Nonempty :=
  ⟨maxConfig hΔ, mem_recurrentConfigs.2 isRecurrent_maxConfig⟩

/-- **Adding grains permutes the recurrent configurations.** -/
theorem bijOn_addGrains (ξ : V → ℕ) :
    Set.BijOn (addGrains hΔ ξ) (recurrentConfigs hΔ) (recurrentConfigs hΔ) := by
  have hmaps : Set.MapsTo (addGrains hΔ ξ) (recurrentConfigs hΔ) (recurrentConfigs hΔ) :=
    fun η h => mem_recurrentConfigs.2 ((mem_recurrentConfigs.1 h).addGrains ξ)
  have hsurj : Set.SurjOn (addGrains hΔ ξ) (recurrentConfigs hΔ) (recurrentConfigs hΔ) := by
    intro η h
    rw [mem_coe, mem_recurrentConfigs] at h
    obtain ⟨ζ, hζ⟩ := h (addGrains hΔ ξ η)
    refine ⟨addGrains hΔ ζ η, mem_recurrentConfigs.2 (h.addGrains ζ), ?_⟩
    rw [addGrains_comm, hζ]
  exact ⟨hmaps, ((recurrentConfigs hΔ).finite_toSet.surjOn_iff_bijOn_of_mapsTo hmaps).1 hsurj
    |>.injOn, hsurj⟩

/-- **Every operator of Dhar permutes the recurrent configurations.** -/
theorem bijOn_addGrain (x : V) :
    Set.BijOn (addGrain hΔ x) (recurrentConfigs hΔ) (recurrentConfigs hΔ) :=
  bijOn_addGrains _

/-- **Additions at all sites lead into the recurrent configurations**: from every stable
configuration, adding `m` grains at every site gives a recurrent one if `m` is large. -/
theorem eventually_isRecurrent_addGrains (ζ : StableConfig Δ) :
    ∀ᶠ m : ℕ in Filter.atTop, IsRecurrent hΔ (addGrains hΔ (fun _ => m) ζ) := by
  refine Filter.eventually_atTop.2 ⟨∑ x, (Δ x x).toNat, fun m hm => ?_⟩
  have hle : ∀ x, (Δ x x - 1 - (ζ : V → ℤ) x).toNat ≤ m := fun x => by
    have h1 : (Δ x x).toNat ≤ m :=
      (single_le_sum (f := fun y => (Δ y y).toNat) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans hm
    have h2 : 0 ≤ (ζ : V → ℤ) x := ζ.nonneg x
    omega
  have h : (fun _ : V => m) = (fun x => (Δ x x - 1 - (ζ : V → ℤ) x).toNat)
      + fun x => m - (Δ x x - 1 - (ζ : V → ℤ) x).toNat :=
    funext fun x => (Nat.add_sub_cancel' (hle x)).symm
  rw [h, ← addGrains_addGrains, addGrains_toNat_maxConfig]
  exact isRecurrent_maxConfig.addGrains _

end PhysicsMath.StatisticalMechanics.Sandpiles
