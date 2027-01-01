module

public import PhysicsMath.StatisticalMechanics.GlassyDynamics.KineticConstraints.EastBisection
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.KineticConstraints.EastSlow

/-!
# The East model has no transition at a positive temperature

For every `q` in `(0, 1)` the spectral gap of the East chain is bounded below by a positive constant
that **does not depend on the length** (Aldous and Diaconis; the proof here is the bisection of
Cancrini, Martinelli, Roberto and Toninelli). Together with `EastSlow.lean`: the relaxation time is
finite for every temperature `T > 0` and grows faster than by Arrhenius' law for `T → 0`. The
slowing down is not a transition.

The bisection is in `EastBisection.lean`; here it is applied to the chain of `L` sites.

## Physical assumptions (inputs that describe the system)
The East model (`East.lean`), a model; see there about real liquids.

## Main results
- `weightedVariance_le_of_eastPoincare`: the chain of length `L` has the inequality of `(0, L]`
- `exists_le_spectralGap_eastRates`: the gap is bounded below uniformly in the length
- `exists_weightedVariance_le_exp_eastRates`: correlations decay exponentially, uniformly

## References
- D. Aldous, P. Diaconis, *The Asymmetric One-Dimensional Constrained Ising Model: Rigorous
  Results*, J. Stat. Phys. **107**, 945 (2002)
- N. Cancrini, F. Martinelli, C. Roberto, C. Toninelli, *Kinetically constrained spin models*,
  Probab. Theory Relat. Fields **140**, 459 (2008)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics StochasticThermodynamics

variable {q : ℝ} {L : ℕ}

/-! ### The chain of length `L` -/

/-- A sum over all configurations with the rates, symmetrized by detailed balance. -/
private theorem chainDirichletForm_eastRates (q : ℝ) (f : Finset (Fin L) → ℝ) :
    chainDirichletForm (eastRates q L) (productWeight q) f
      = ∑ x, ∑ A, if IsFree A x then
          productWeight q A * (q * (1 - q) * (f (flipSite A x) - f A) ^ 2) else 0 := by
  have h1 : ∀ A : Finset (Fin L), ∑ A', productWeight q A * eastRates q L A A'
        * (f A' - f A) ^ 2
      = ∑ x, if IsFree A x then productWeight q A * (if x ∈ A then 1 - q else q)
          * (f (flipSite A x) - f A) ^ 2 else 0 := fun A => by
    simp only [mul_assoc, ← mul_sum]
    rw [sum_eastRates_mul q A fun A' => (f A' - f A) ^ 2, mul_sum]
    exact sum_congr rfl fun x _ => by rw [mul_ite, mul_zero]
  rw [chainDirichletForm, sum_congr rfl fun A _ => h1 A, sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  -- add the sum to the one over the flipped configurations
  set g : Finset (Fin L) → ℝ := fun A => if IsFree A x then
    productWeight q A * (if x ∈ A then 1 - q else q) * (f (flipSite A x) - f A) ^ 2 else 0 with hg
  have hflip : ∑ A, g (flipSite A x) = ∑ A, g A :=
    Equiv.sum_comp (Function.Involutive.toPerm (fun A => flipSite A x)
      fun _ => flipSite_flipSite) g
  set d : Finset (Fin L) → ℝ := fun A => if IsFree A x then
    productWeight q A * (q * (1 - q) * (f (flipSite A x) - f A) ^ 2) else 0 with hd
  have hflipd : ∑ A, d (flipSite A x) = ∑ A, d A :=
    Equiv.sum_comp (Function.Involutive.toPerm (fun A => flipSite A x)
      fun _ => flipSite_flipSite) d
  have hpair : ∀ A, g A + g (flipSite A x) = 2 * (d A + d (flipSite A x)) := by
    intro A
    by_cases hf : IsFree A x
    swap
    · simp only [hg, hd, isFree_flipSite, ite_eq_right hf, add_zero, mul_zero]
    simp only [hg, hd, isFree_flipSite, ite_eq_left hf, flipSite_flipSite]
    have key : ∀ B : Finset (Fin L), x ∉ B →
        productWeight q (insert x B) * (1 - q) = productWeight q B * q := by
      intro B hx
      have h : #(insert x B) ≤ L := by simpa using card_le_univ (insert x B)
      rw [card_insert_of_notMem hx] at h
      rw [productWeight, productWeight, card_insert_of_notMem hx,
        show L - #B = L - (#B + 1) + 1 by omega, pow_succ, pow_succ]
      ring
    by_cases hx : x ∈ A
    · have h := key _ (notMem_erase x A)
      rw [insert_erase hx] at h
      rw [flipSite_of_mem hx, ite_eq_left hx, ite_eq_right (notMem_erase x A)]
      linear_combination ((f (A.erase x) - f A) ^ 2 * (1 - 2 * q)) * h
    · have h := key A hx
      rw [flipSite_of_notMem hx, ite_eq_right hx, ite_eq_left (mem_insert_self x A)]
      linear_combination ((f (insert x A) - f A) ^ 2 * (1 - 2 * q)) * h
  have h := sum_congr (s₁ := univ) rfl fun A _ => hpair A
  rw [sum_add_distrib, hflip, ← mul_sum, sum_add_distrib, hflipd] at h
  change (∑ A, g A) / 2 = ∑ A, d A
  linarith

/-- The average over the block `(0, L]` to the right of the empty site `0` is the equilibrium mean
of the chain of length `L`. -/
private theorem blockAverage_Ioc_eq_sum (q : ℝ) (L : ℕ) (G : Finset ℕ → ℝ) :
    blockAverage q (Ioc 0 L) G {0}
      = ∑ A : Finset (Fin L), productWeight q A * G (insert 0 (A.image fun x => x.val + 1)) := by
  set num : Fin L → ℕ := fun x => x.val + 1 with hnum
  have hinj : Function.Injective num := fun a b h => Fin.ext (Nat.add_right_cancel h)
  have h0 : ({0} : Finset ℕ) \ Ioc 0 L = {0} :=
    sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 (by simp))
  have hsub : ∀ A : Finset (Fin L), A.image num ⊆ Ioc 0 L := fun A a ha => by
    obtain ⟨x, _, rfl⟩ := mem_image.1 ha
    rw [mem_Ioc]
    have := x.isLt
    simp only [hnum]
    omega
  rw [blockAverage, h0]
  symm
  refine sum_bij' (fun A _ => A.image num) (fun T _ => univ.filter fun x => num x ∈ T)
    (fun A _ => mem_powerset.2 (hsub A)) (fun _ _ => mem_univ _) (fun A _ => ?_)
    (fun T hT => ?_) (fun A _ => ?_)
  · ext x
    simp [hinj.eq_iff]
  · rw [mem_powerset] at hT
    ext a
    simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun ha => ?_⟩
    have := mem_Ioc.1 (hT ha)
    have e : num ⟨a - 1, by omega⟩ = a := by
      simp only [hnum]
      omega
    exact ⟨⟨a - 1, by omega⟩, by rwa [e], e⟩
  · have hcard : #(A.image num) = #A := card_image_of_injective _ hinj
    rw [productWeight, blockWeight, hcard, Nat.card_Ioc, Nat.sub_zero, ← insert_eq]

/-- **Poincaré's inequality for the chain of length `L`** is the one of the interval `(0, L]` to the
right of an empty site. -/
theorem weightedVariance_le_of_eastPoincare {C : ℝ} (h : EastPoincare q L C)
    (f : Finset (Fin L) → ℝ) :
    weightedVariance (productWeight q) f
      ≤ C * chainDirichletForm (eastRates q L) (productWeight q) f := by
  -- the chain as the block `(0, L]` to the right of the empty site `0`
  set num : Fin L → ℕ := fun x => x.val + 1 with hnum
  have hinj : Function.Injective num := fun a b h => Fin.ext (Nat.add_right_cancel h)
  set Λ := Ioc 0 L with hΛ
  set F : Finset ℕ → ℝ := fun U => f (univ.filter fun x => num x ∈ U) with hF
  set conf : Finset (Fin L) → Finset ℕ := fun A => insert 0 (A.image num) with hconf
  have himage : ∀ (A : Finset (Fin L)) x, num x ∈ conf A ↔ x ∈ A := fun A x => by
    simp [hconf, hnum, Fin.val_inj]
  have hFconf : ∀ A, F (conf A) = f A := fun A => by
    refine congrArg f ?_
    ext x
    rw [mem_filter, himage]
    simp
  have havg : ∀ G : Finset ℕ → ℝ, blockAverage q Λ G {0}
      = ∑ A : Finset (Fin L), productWeight q A * G (conf A) := blockAverage_Ioc_eq_sum q L
  have hflip : ∀ (A : Finset (Fin L)) x,
      blockVariance q {num x} F (conf A) = q * (1 - q) * (f (flipSite A x) - f A) ^ 2 := by
    intro A x
    have hins : conf (insert x A) = insert (num x) (conf A) := by
      simp only [hconf, image_insert]
      exact Finset.insert_comm _ _ _
    have her : conf (A.erase x) = (conf A).erase (num x) := by
      simp only [hconf]
      rw [image_erase hinj, erase_insert_of_ne]
      simp [hnum]
    have hps : ({num x} : Finset ℕ).powerset = {∅, {num x}} := by
      rw [← insert_empty_eq, powerset_insert, powerset_empty]
      rfl
    have hne : (∅ : Finset ℕ) ≠ {num x} := (singleton_nonempty _).ne_empty.symm
    have havg1 : ∀ G : Finset ℕ → ℝ, blockAverage q {num x} G (conf A)
        = (1 - q) * G (conf (A.erase x)) + q * G (conf (insert x A)) := fun G => by
      rw [blockAverage, hps, sum_pair hne, union_empty, sdiff_singleton_eq_erase, ← her,
        union_comm, ← insert_eq]
      have e : insert (num x) (conf (A.erase x)) = conf (insert x A) := by
        rw [her, hins]
        ext a
        simp only [mem_insert, mem_erase]
        tauto
      rw [e]
      simp [blockWeight]
    rw [blockVariance, havg1, havg1, hFconf, hFconf]
    by_cases hx : x ∈ A
    · rw [flipSite_of_mem hx, insert_eq_of_mem hx]
      ring
    · rw [flipSite_of_notMem hx, erase_eq_of_notMem hx]
      ring
  have hfree : ∀ (A : Finset (Fin L)) x, (num x - 1 ∈ conf A ↔ IsFree A x) := by
    intro A x
    simp only [hconf, hnum, Nat.add_sub_cancel, mem_insert, mem_image, IsFree]
  have hV : weightedVariance (productWeight q) f = blockVariance q Λ F {0} := by
    have hm : blockAverage q Λ F {0} = weightedMean (productWeight q) f := by
      rw [havg, weightedMean]
      exact sum_congr rfl fun A _ => by rw [hFconf]
    rw [blockVariance, hm, havg, weightedVariance]
    exact sum_congr rfl fun A _ => by rw [hFconf]
  have hD : blockAverage q Λ (eastEnergy q Λ F) {0}
      = chainDirichletForm (eastRates q L) (productWeight q) f := by
    have hΛim : Λ = univ.image num := by
      ext a
      simp only [mem_image, mem_univ, true_and, hΛ, mem_Ioc, hnum]
      refine ⟨fun h => ⟨⟨a - 1, by omega⟩, by simp; omega⟩, fun ⟨x, hx⟩ => ?_⟩
      have := x.isLt
      omega
    rw [havg, chainDirichletForm_eastRates, sum_comm]
    refine sum_congr rfl fun A _ => ?_
    rw [eastEnergy, hΛim, sum_image hinj.injOn, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [eastTerm, hflip]
    simp only [hfree, mul_ite, mul_zero]
  rw [hV, ← hD]
  have key := h 0 F {0} (mem_singleton_self 0)
  rwa [zero_add, ← hΛ] at key

/-- **The East model has no transition at a positive temperature**: for `0 < q < 1` the spectral
gap is at least a positive constant that does not depend on the length. -/
theorem exists_le_spectralGap_eastRates (hq : 0 < q) (hq1 : q < 1) :
    ∃ γ > 0, ∀ L, 1 ≤ L → γ ≤ spectralGap (eastRates q L) (productWeight q) := by
  obtain ⟨C, hC, h⟩ := exists_eastPoincare hq hq1
  refine ⟨C⁻¹, inv_pos.2 hC, fun L hL => ?_⟩
  refine le_spectralGap (fun f => ?_) ?_
  swap
  · refine ⟨fun A => if A ∈ ({∅} : Finset (Finset (Fin L))) then 1 else 0, ?_⟩
    rw [weightedVariance_indicator (sum_productWeight q L), sum_singleton]
    have hw : productWeight q (∅ : Finset (Fin L)) = (1 - q) ^ L := by
      simp [productWeight]
    rw [hw]
    have h1 : (1 - q) ^ L < 1 := pow_lt_one₀ (sub_pos.2 hq1).le (by linarith) (by omega)
    exact mul_pos (pow_pos (sub_pos.2 hq1) _) (sub_pos.2 h1)
  rw [inv_mul_le_iff₀ hC]
  exact weightedVariance_le_of_eastPoincare (h L) f

/-- **Correlations decay exponentially, uniformly in the length**: along the solutions of
`u' = L u` the variance decays at least like `e^{-2γt}` with a `γ > 0` that does not depend on
`L`. -/
theorem exists_weightedVariance_le_exp_eastRates (hq : 0 < q) (hq1 : q < 1) :
    ∃ γ > 0, ∀ L, 1 ≤ L → ∀ u : ℝ → Finset (Fin L) → ℝ,
      (∀ t, 0 ≤ t → ∀ S, HasDerivWithinAt (fun s => u s S)
        (chainGenerator (eastRates q L) (u t) S) (Set.Ici 0) t) →
      ∀ t, 0 ≤ t → weightedVariance (productWeight q) (u t)
        ≤ Real.exp (-2 * γ * t) * weightedVariance (productWeight q) (u 0) := by
  obtain ⟨γ, hγ, h⟩ := exists_le_spectralGap_eastRates hq hq1
  refine ⟨γ, hγ, fun L hL u hu t ht => ?_⟩
  have hπ : ∀ S : Finset (Fin L), 0 ≤ productWeight q S := fun S =>
    (productWeight_pos hq hq1 S).le
  refine weightedVariance_le_exp (eastRates_reversible q) hu (sum_productWeight q L)
    (fun f => ?_) ht
  exact (mul_le_mul_of_nonneg_right (h L hL) (weightedVariance_nonneg hπ f)).trans
    (spectralGap_mul_variance_le hπ (fun S S' _ => eastRates_nonneg hq.le hq1.le S S') f)

end PhysicsMath.StatisticalMechanics.GlassyDynamics
