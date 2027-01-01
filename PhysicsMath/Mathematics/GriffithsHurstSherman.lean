module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.RandomCurrents
public import PhysicsMath.Mathematics.SimonLieb

/-!
# The inequality of Griffiths, Hurst and Sherman

Sums over the clusters of a random current, and the sign of the third truncated correlation. A
boundary condition or a magnetic field is included by adding a vertex, the *ghost* `g`, whose spin
multiplies the fixed spins. No physical assumption is used.

## Main results
- `griffiths_hurst_sherman`: the third truncated correlation of three spins and the ghost is not
  positive

## References
- R. B. Griffiths, C. A. Hurst, S. Sherman, *Concavity of magnetization of an Ising ferromagnet in a
  positive external field*, J. Math. Phys. **11**, 790 (1970)
-/

@[expose] public section

open Finset Real
open scoped ENNReal NNReal symmDiff

namespace PhysicsMath.Mathematics

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {J : E → ℝ≥0}

/-! ### Sums over the clusters -/

/-- The indicator of a proposition is at most that of a proposition that follows from it. -/
theorem ite_one_zero_mono {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then 1 else 0 : ℝ≥0∞) ≤ if Q then 1 else 0 := by
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h h1) h2, zero_le, le_rfl]

omit [Fintype V] in
private theorem even_card_symmDiff_inter (A B C : Finset V) :
    Even ((A ∆ B) ∩ C).card ↔ (Even (A ∩ C).card ↔ Even (B ∩ C).card) := by
  have h : (A ∆ B) ∩ C = (A ∩ C) ∆ (B ∩ C) := by
    ext v; simp only [mem_inter, mem_symmDiff]; tauto
  have h1 : ((A ∩ C) ∆ (B ∩ C)).card + ((A ∩ C) ∩ (B ∩ C)).card
      = ((A ∩ C) ∪ (B ∩ C)).card := by
    rw [← card_union_of_disjoint (disjoint_symmDiff_inf _ _)]
    exact congrArg _ (symmDiff_sup_inf _ _)
  have h2 := card_union_add_card_inter (A ∩ C) (B ∩ C)
  rw [h, ← Nat.even_add]
  simp only [Nat.even_iff]
  lia

omit [Fintype V] in
private theorem even_card_singleton_inter (a : V) (C : Finset V) :
    Even ({a} ∩ C).card ↔ a ∉ C := by
  by_cases h : a ∈ C <;> simp [h]

omit [Fintype V] in
/-- The sources of two paths through `z` cancel at `z`. -/
theorem symmDiff_through (a g z : V) :
    (({a} : Finset V) ∆ {z}) ∆ ({z} ∆ {g}) = {a} ∆ {g} := by
  rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]

omit [DecidableEq E] in
open Classical in
/-- The sum over two currents whose cluster of `z` lies in `T`, cluster by cluster. -/
theorem pairSum_mem_cluster (J J' : E → ℝ≥0) (A B : Finset V) (z : V)
    (T : Finset (Finset V)) :
    pairSum ends J J' A B (fun N => if cluster ends N z ∈ T then 1 else 0)
      = ∑ C ∈ T, pairSum ends J J' A B (fun N => if cluster ends N z = C then 1 else 0) := by
  rw [← pairSum_finsetSum]
  exact pairSum_congr ends _ _ _ _ fun N _ => (sum_ite_eq T _ fun _ => (1 : ℝ≥0∞)).symm

/-- A correlation with the couplings of the edges inside `C` is at most the full correlation. -/
theorem currentCorr_inner_le (C A : Finset V) :
    currentCorr ends (innerCoupling ends C J) A ≤ currentCorr ends J A :=
  currentCorr_mono ends (fun e => by
    unfold innerCoupling restrictCoupling; split
    exacts [le_rfl, zero_le]) A

open Classical in
/-- Two vertices `x`, `x'` of the cluster `C` of `z`, two vertices `y`, `y'` outside: the sum over
two currents with the sources `{x} ∆ {x'} ∆ {y} ∆ {y'}` and none, restricted to this cluster, is
`⟨y y'⟩` outside `C` times the sum with the sources `{x} ∆ {x'}`. -/
theorem pairSum_cluster_split {C : Finset V} {z x x' y y' : V} (hz : z ∈ C) (hx : x ∈ C)
    (hx' : x' ∈ C) (hy : y ∉ C) (hy' : y' ∉ C) :
    pairSum ends J J (({x} ∆ {x'}) ∆ ({y} ∆ {y'})) ∅
        (fun N => if cluster ends N z = C then 1 else 0)
      = ENNReal.ofReal (currentCorr ends (innerCoupling ends Cᶜ J) ({y} ∆ {y'}))
        * pairSum ends J J ({x} ∆ {x'}) ∅ (fun N => if cluster ends N z = C then 1 else 0) := by
  have h1 : (({x} ∆ {x'} : Finset V) ∆ ({y} ∆ {y'})) ∩ C = {x} ∆ {x'} := by
    ext v; simp only [mem_inter, mem_symmDiff, mem_singleton]; grind
  have h2 : (({x} ∆ {x'} : Finset V) ∆ ({y} ∆ {y'})) \ C = {y} ∆ {y'} := by
    ext v; simp only [mem_sdiff, mem_symmDiff, mem_singleton]; grind
  have h3 : ({x} ∆ {x'} : Finset V) ∩ C = {x} ∆ {x'} := by
    ext v; simp only [mem_inter, mem_symmDiff, mem_singleton]; grind
  have h4 : ({x} ∆ {x'} : Finset V) \ C = ∅ := by
    ext v; simp only [mem_sdiff, mem_symmDiff, mem_singleton, notMem_empty]; grind
  rw [pairSum_cluster J _ _ hz, pairSum_cluster J _ _ hz, h1, h2, h3, h4, empty_inter,
    empty_sdiff, currentSum_eq_currentCorr ends (innerCoupling ends Cᶜ J) ({y} ∆ {y'})]
  ring

/-! ### The inequality of Griffiths, Hurst and Sherman -/

omit [DecidableEq E] in
private theorem mem_cluster_iff_of_sources {N : E → ℕ} {x y z g : V}
    (hN : sources ends N = ({x} ∆ {y}) ∆ ({z} ∆ {g})) (hg : g ∉ cluster ends N z) :
    x ∈ cluster ends N z ↔ y ∉ cluster ends N z := by
  classical
  have hz : z ∈ cluster ends N z := mem_cluster.mpr .refl
  have h : Even (sources ends N ∩ cluster ends N z).card := by
    convert even_card_sources_cluster (ends := ends) N z using 3
    ext v
    simp [mem_cluster]
  rw [hN] at h
  set C := cluster ends N z
  simp only [even_card_symmDiff_inter, even_card_singleton_inter, hz, hg, not_true_eq_false,
    not_false_eq_true, iff_true] at h
  tauto

open Classical in
/-- One of the two ways to pair the sources in the proof of the inequality of Griffiths, Hurst and
Sherman. -/
private theorem pairSum_ghs_le (x y z g : V) :
    pairSum ends J J (({x} ∆ {y}) ∆ ({z} ∆ {g})) ∅
        (fun N => if x ∈ cluster ends N z ∧ g ∉ cluster ends N z then 1 else 0)
      ≤ ENNReal.ofReal (currentCorr ends J ({y} ∆ {g}))
        * pairSum ends J J ({x} ∆ {z}) ∅ (fun N => if g ∉ cluster ends N z then 1 else 0) := by
  set T : Finset (Finset V) := univ.filter fun C => z ∈ C ∧ x ∈ C ∧ y ∉ C ∧ g ∉ C with hT
  have hsets : (({x} ∆ {y}) ∆ ({z} ∆ {g}) : Finset V) = ({x} ∆ {z}) ∆ ({y} ∆ {g}) :=
    symmDiff_symmDiff_symmDiff_comm _ _ _ _
  have h1 : pairSum ends J J (({x} ∆ {y}) ∆ ({z} ∆ {g})) ∅
        (fun N => if x ∈ cluster ends N z ∧ g ∉ cluster ends N z then 1 else 0)
      ≤ pairSum ends J J (({x} ∆ {y}) ∆ ({z} ∆ {g})) ∅
        (fun N => if cluster ends N z ∈ T then 1 else 0) := by
    refine pairSum_mono ends _ _ _ _ fun N hN => ?_
    rw [← bot_eq_empty, symmDiff_bot] at hN
    exact ite_one_zero_mono fun h => mem_filter.mpr ⟨mem_univ _, mem_cluster.mpr .refl, h.1,
      (mem_cluster_iff_of_sources hN h.2).mp h.1, h.2⟩
  refine h1.trans ?_
  have h2 : pairSum ends J J ({x} ∆ {z}) ∅ (fun N => if cluster ends N z ∈ T then 1 else 0)
      ≤ pairSum ends J J ({x} ∆ {z}) ∅ (fun N => if g ∉ cluster ends N z then 1 else 0) := by
    exact pairSum_mono ends _ _ _ _ fun N _ => ite_one_zero_mono fun h => (mem_filter.mp h).2.2.2.2
  refine le_trans ?_ (mul_le_mul_right h2 _)
  rw [pairSum_mem_cluster, pairSum_mem_cluster, mul_sum]
  refine sum_le_sum fun C hC => ?_
  obtain ⟨-, hz, hx, hy, hg⟩ := mem_filter.mp hC
  rw [hsets, pairSum_cluster_split hz hx hz hy hg]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (currentCorr_inner_le _ _)) _

omit [DecidableEq E] in
/-- **The inequality of Griffiths, Hurst and Sherman**: with a ghost vertex `g`,
`⟨x y z g⟩ - ⟨x y⟩ ⟨z g⟩ ≤ ⟨y g⟩ (⟨x z⟩ - ⟨x g⟩ ⟨z g⟩) + ⟨x g⟩ (⟨y z⟩ - ⟨y g⟩ ⟨z g⟩)`.
The difference of the two sides is the third derivative of the free energy with respect to the
fields at `x`, `y` and `z`, so that the magnetization is a concave function of the fields. -/
theorem griffiths_hurst_sherman (J : E → ℝ≥0) (x y z g : V) :
    currentCorr ends J (({x} ∆ {y}) ∆ ({z} ∆ {g}))
        - currentCorr ends J ({x} ∆ {y}) * currentCorr ends J ({z} ∆ {g})
      ≤ currentCorr ends J ({y} ∆ {g})
          * (currentCorr ends J ({x} ∆ {z})
            - currentCorr ends J ({x} ∆ {g}) * currentCorr ends J ({z} ∆ {g}))
        + currentCorr ends J ({x} ∆ {g})
          * (currentCorr ends J ({y} ∆ {z})
            - currentCorr ends J ({y} ∆ {g}) * currentCorr ends J ({z} ∆ {g})) := by
  classical
  classical
  set c : V → V → ℝ := fun a b => currentCorr ends J ({a} ∆ {b}) with hc
  set W := currentSum ends J ∅ * currentSum ends J ∅ with hW
  have hc0 : ∀ a b, 0 ≤ c a b := fun a b => currentCorr_nonneg ends _ _
  -- The sum over two sourceless-type currents in which `z` is not connected to `g`.
  set D : Finset V → ℝ≥0∞ := fun A =>
    pairSum ends J J A ∅ (fun N => if g ∉ cluster ends N z then 1 else 0) with hD
  set I : Finset V → ℝ≥0∞ := fun A =>
    pairSum ends J J A ∅ (fun N => if Connected ends univ N z g then 1 else 0) with hI
  have hsplit : ∀ A, pairSum ends J J A ∅ (fun _ => 1) = I A + D A := by
    intro A
    rw [hI, hD, ← pairSum_add]
    refine pairSum_congr ends _ _ _ _ fun N _ => ?_
    by_cases h : Connected ends univ N z g
    · rw [ite_eq_left h, ite_eq_right (not_not.mpr (mem_cluster.mpr h)), add_zero]
    · rw [ite_eq_right h, ite_eq_left (mt mem_cluster.mp h), zero_add]
  have hswitch : ∀ A, pairSum ends J J A ({z} ∆ {g}) (fun _ => 1) = I (A ∆ ({z} ∆ {g})) :=
    fun A => switching_pair J A z g _
  have hcorr : ∀ A, pairSum ends J J A ∅ (fun _ => 1)
      = ENNReal.ofReal (currentCorr ends J A) * W := fun A => by
    rw [pairSum_one_eq, currentCorr_empty, mul_one]
  have hprod : ∀ A, I (A ∆ ({z} ∆ {g}))
      = ENNReal.ofReal (currentCorr ends J A * c z g) * W := fun A => by
    rw [← hswitch, pairSum_one_eq]
  have hWne : W ≠ 0 := sum_mul_ne_zero J J
  have hWtop : W ≠ ⊤ := sum_mul_ne_top J J
  have htrunc : ∀ A B : Finset V, B = A ∆ ({z} ∆ {g}) →
      D A = ENNReal.ofReal (currentCorr ends J A - currentCorr ends J B * c z g) * W := by
    intro A B hB
    have hA : I A = ENNReal.ofReal (currentCorr ends J B * c z g) * W := by
      rw [← hprod, hB, symmDiff_symmDiff_cancel_right]
    have h := hsplit A
    rw [hcorr, hA] at h
    rw [ENNReal.ofReal_sub _ (mul_nonneg (currentCorr_nonneg ends _ _) (hc0 _ _)),
      ENNReal.sub_mul fun _ _ => hWtop]
    exact ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop)
      (by rw [add_comm]; exact h.symm)
  have hxz : ({x} ∆ {g} : Finset V) = ({x} ∆ {z}) ∆ ({z} ∆ {g}) :=
    (symmDiff_through _ _ _).symm
  have hyz : ({y} ∆ {g} : Finset V) = ({y} ∆ {z}) ∆ ({z} ∆ {g}) :=
    (symmDiff_through _ _ _).symm
  have hfour : ({x} ∆ {y} : Finset V) = (({x} ∆ {y}) ∆ ({z} ∆ {g})) ∆ ({z} ∆ {g}) :=
    (symmDiff_symmDiff_cancel_right _ _).symm
  -- The sources can be paired in two ways.
  have key : D (({x} ∆ {y}) ∆ ({z} ∆ {g}))
      ≤ ENNReal.ofReal (c y g) * D ({x} ∆ {z}) + ENNReal.ofReal (c x g) * D ({y} ∆ {z}) := by
    have h1 := pairSum_ghs_le (ends := ends) (J := J) x y z g
    have h2 := pairSum_ghs_le (ends := ends) (J := J) y x z g
    rw [symmDiff_comm ({y} : Finset V) {x}] at h2
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← pairSum_add]
    refine pairSum_mono ends _ _ _ _ fun N hN => ?_
    rw [← bot_eq_empty, symmDiff_bot] at hN
    by_cases hg : g ∈ cluster ends N z
    · simp [hg]
    have h := mem_cluster_iff_of_sources hN hg
    by_cases hx : x ∈ cluster ends N z
    · simp [hg, hx, h.mp hx]
    · have hy : y ∈ cluster ends N z := by tauto
      simp [hg, hx, hy]
  rw [htrunc _ _ hfour, htrunc _ _ hxz, htrunc _ _ hyz] at key
  clear_value W
  rw [← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (hc0 _ _), ← ENNReal.ofReal_mul (hc0 _ _), ← add_mul] at key
  -- The truncated correlations are nonnegative by the second Griffiths inequality.
  have htr : ∀ a b : V, c a g * c b g ≤ c a b := by
    intro a b
    have h := characterExpect_mul_le (K := fun e => (J e : ℝ))
      (χ := fun e => setChar (edgeSet ends e)) (fun e => (J e).2) (setChar ({a} ∆ {g}))
      (setChar ({b} ∆ {g}))
    have hmul : ∀ σ : V → ℤˣ, signValue (setChar ({a} ∆ {g}) σ) * signValue (setChar ({b} ∆ {g}) σ)
        = signValue (setChar ({a} ∆ {b}) σ) := fun σ => by
      rw [← map_mul, ← MonoidHom.mul_apply, setChar_mul]
      congr 3
      rw [symmDiff_comm ({b} : Finset V), symmDiff_through]
    simp only [hmul] at h
    exact h
  have hnonneg : ∀ a b : V, 0 ≤ c b g * (c a z - c a g * c z g) := fun a b =>
    mul_nonneg (hc0 _ _) (sub_nonneg.mpr (htr a z))
  rw [← ENNReal.ofReal_add (hnonneg x y) (hnonneg y x), ENNReal.mul_le_mul_iff_left hWne hWtop,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnonneg x y) (hnonneg y x))] at key
  exact key

end PhysicsMath.Mathematics
