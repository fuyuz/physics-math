module

public import PhysicsMath.Thermodynamics.AdiabaticAccessibility.Concavity

/-!
# Each postulate is needed

For each postulate there is a relation that satisfies all the others and has no entropy, or has one
only on part of the states. All examples use one kind of matter.

## Main results
- `independent_comparison`: two quantities that both must not decrease
- `independent_stability`: two entropies ordered lexicographically
- `independent_consistency`: an entropy that is not additive
- `independent_scaling`: states compare only while the system is small
- `independent_transitivity`: a bounded decrease of one quantity is allowed in each process
- `independent_conservation`: everything is accessible from everything
- `independent_mixing`: a convex entropy satisfies everything but the convex combination axiom

Reflexivity is not a postulate, but holds in each example.
-/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace PhysicsMath.Thermodynamics.AdiabaticAccessibility

/-- All states belong to the same kind. -/
abbrev oneKind (Γ : Type*) : Γ → Unit := fun _ => ()

/-- The total amount of matter is the only amount. -/
theorem amounts_oneKind_eq_iff {n : ℕ} (X Y : Fin n →₀ ℝ≥0) :
    amounts (oneKind _) X = amounts (oneKind _) Y ↔ ∑ i, (X i : ℝ) = ∑ i, (Y i : ℝ) := by
  have key : ∀ Z : Fin n →₀ ℝ≥0, amounts (oneKind _) Z () = ∑ i, Z i := by
    intro Z
    classical
    rw [amounts, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [Finsupp.unique_ext_iff]
  change amounts (oneKind _) X () = amounts (oneKind _) Y () ↔ _
  rw [key, key, ← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_sum]

/-- A relation given by the same amounts and a closed condition on the amounts in each state is
stable. -/
theorem isStable_of_isClosed {n : ℕ} {R : (Fin n →₀ ℝ≥0) → (Fin n →₀ ℝ≥0) → Prop}
    (P : (Fin n → ℝ) → (Fin n → ℝ) → Prop)
    (hP : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | P p.1 p.2})
    (hR : ∀ X Y, R X Y ↔
      amounts (oneKind _) X = amounts (oneKind _) Y ∧ P (fun i => X i) (fun i => Y i)) :
    IsStable R := by
  intro X Y Z₀ Z₁ ε _ hε h
  have hε' : Tendsto (fun k => (ε k : ℝ)) atTop (𝓝 0) := by
    simpa using NNReal.tendsto_coe.mpr hε
  have lim : ∀ W Z : Fin n →₀ ℝ≥0,
      Tendsto (fun k (i : Fin n) => (((W + ε k • Z) i : ℝ≥0) : ℝ)) atTop (𝓝 fun i => W i) := by
    intro W Z
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa using (hε'.mul_const (Z i : ℝ)).const_add (W i : ℝ)
  refine (hR X Y).mpr ⟨?_, ?_⟩
  · rw [amounts_oneKind_eq_iff]
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp (lim X Z₀) i) ?_
    have : (fun k => ∑ i, (((X + ε k • Z₀) i : ℝ≥0) : ℝ))
        = fun k => ∑ i, (((Y + ε k • Z₁) i : ℝ≥0) : ℝ) :=
      funext fun k => (amounts_oneKind_eq_iff _ _).mp ((hR _ _).mp (h k)).1
    rw [this]
    exact tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp (lim Y Z₁) i
  · exact hP.mem_of_tendsto ((lim X Z₀).prodMk_nhds (lim Y Z₁))
      (Eventually.of_forall fun k => ((hR _ _).mp (h k)).2)

/-- Without comparison: two states, and the amount in each of them must not decrease. Together with
conservation this allows no change at all, but there is no entropy. -/
theorem independent_comparison :
    ∃ R : (Fin 2 →₀ ℝ≥0) → (Fin 2 →₀ ℝ≥0) → Prop,
      IsAdiabatic (oneKind _) R ∧ (∀ X, R X X) ∧ ¬HasComparison (oneKind _) R ∧
        ¬∃ S, IsEntropy (oneKind _) R S := by
  let R : (Fin 2 →₀ ℝ≥0) → (Fin 2 →₀ ℝ≥0) → Prop := fun X Y =>
    amounts (oneKind _) X = amounts (oneKind _) Y ∧ ∀ i, (X i : ℝ) ≤ Y i
  have hR : IsAdiabatic (oneKind (Fin 2)) R := by
    refine ⟨fun _ _ h => h.1, fun _ _ _ h h' => ⟨h.1.trans h'.1, fun i => (h.2 i).trans (h'.2 i)⟩,
      fun _ _ _ _ h h' => ?_, fun _ _ t _ h => ?_, ?_⟩
    · refine ⟨by rw [amounts_add, amounts_add, h.1, h'.1], fun i => ?_⟩
      simpa using add_le_add (h.2 i) (h'.2 i)
    · refine ⟨by rw [amounts_smul, amounts_smul, h.1], fun i => ?_⟩
      simpa using mul_le_mul_of_nonneg_left (h.2 i) t.2
    · refine isStable_of_isClosed (fun x y => ∀ i, x i ≤ y i) ?_ fun _ _ => Iff.rfl
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le
        ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd)
  have amt : amounts (oneKind (Fin 2)) (Finsupp.single 0 1)
      = amounts (oneKind (Fin 2)) (Finsupp.single 1 1) := by simp
  have h01 : ¬R (Finsupp.single 0 1) (Finsupp.single 1 1) := fun h => by
    have := h.2 0
    norm_num [Finsupp.single_apply] at this
  have h10 : ¬R (Finsupp.single 1 1) (Finsupp.single 0 1) := fun h => by
    have := h.2 1
    norm_num [Finsupp.single_apply] at this
  refine ⟨R, hR, fun X => ⟨rfl, fun _ => le_rfl⟩, fun h => (h _ _ amt).elim h01 h10, ?_⟩
  rintro ⟨S, hS⟩
  rcases le_total (entropy S (Finsupp.single 0 1)) (entropy S (Finsupp.single 1 1)) with h | h
  · exact h01 ((hS _ _ amt).mpr h)
  · exact h10 ((hS _ _ amt.symm).mpr h)

/-- Without stability: three states, ordered by the amount in the second one and, if that is equal,
by the amount in the third one. -/
theorem independent_stability :
    ∃ R : (Fin 3 →₀ ℝ≥0) → (Fin 3 →₀ ℝ≥0) → Prop,
      IsConserving (oneKind _) R ∧ IsTransitive R ∧ IsConsistent R ∧ IsScalable R ∧
        HasComparison (oneKind _) R ∧ ¬IsStable R ∧ ¬∃ S, IsEntropy (oneKind _) R S := by
  let R : (Fin 3 →₀ ℝ≥0) → (Fin 3 →₀ ℝ≥0) → Prop := fun X Y =>
    amounts (oneKind _) X = amounts (oneKind _) Y ∧ (X 1 < Y 1 ∨ X 1 = Y 1 ∧ X 2 ≤ Y 2)
  have trans : IsTransitive R := by
    refine fun X Y Z h h' => ⟨h.1.trans h'.1, ?_⟩
    rcases h.2 with h1 | ⟨h1, h2⟩ <;> rcases h'.2 with h1' | ⟨h1', h2'⟩
    · exact .inl (h1.trans h1')
    · exact .inl (h1' ▸ h1)
    · exact .inl (h1 ▸ h1')
    · exact .inr ⟨h1.trans h1', h2.trans h2'⟩
  have cons : IsConsistent R := by
    refine fun X X' Y Y' h h' => ⟨by rw [amounts_add, amounts_add, h.1, h'.1], ?_⟩
    simp only [add_apply]
    rcases h.2 with h1 | ⟨h1, h2⟩ <;> rcases h'.2 with h1' | ⟨h1', h2'⟩
    · exact .inl (add_lt_add h1 h1')
    · exact .inl (add_lt_add_of_lt_of_le h1 h1'.le)
    · exact .inl (add_lt_add_of_le_of_lt h1.le h1')
    · exact .inr ⟨by rw [h1, h1'], add_le_add h2 h2'⟩
  have scal : IsScalable R := by
    refine fun X Y t ht h => ⟨by rw [amounts_smul, amounts_smul, h.1], ?_⟩
    simp only [smul_apply, smul_eq_mul]
    rcases h.2 with h1 | ⟨h1, h2⟩
    · exact .inl (mul_lt_mul_of_pos_left h1 ht)
    · exact .inr ⟨by rw [h1], mul_le_mul_right h2 t⟩
  have comp : HasComparison (oneKind (Fin 3)) R := by
    intro X Y h
    rcases lt_trichotomy (X 1) (Y 1) with h1 | h1 | h1
    · exact .inl ⟨h, .inl h1⟩
    · exact (le_total (X 2) (Y 2)).imp (fun h2 => ⟨h, .inr ⟨h1, h2⟩⟩)
        fun h2 => ⟨h.symm, .inr ⟨h1.symm, h2⟩⟩
    · exact .inr ⟨h.symm, .inl h1⟩
  have unstable : ¬IsStable R := by
    intro hs
    have h : R (Finsupp.single 2 1) (Finsupp.single 0 1) := by
      refine hs _ _ (Finsupp.single 0 1) (Finsupp.single 1 1) (fun n => 1 / (n + 1))
        (fun n => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat fun n => ?_
      refine ⟨by simp [amounts_add], .inl ?_⟩
      simp
    rcases h.2 with h1 | ⟨-, h2⟩
    · simp at h1
    · norm_num [Finsupp.single_apply] at h2
  refine ⟨R, fun _ _ h => h.1, trans, cons, scal, comp, unstable, ?_⟩
  rintro ⟨S, hS⟩
  have hR : R = entropyOrder (oneKind _) S := hS.eq_entropyOrder fun _ _ h => h.1
  exact unstable (hR ▸ (isAdiabatic_entropyOrder _ S).stable)

/-- Without consistency: two states, ordered by the square of the difference of their amounts. This
is an entropy that is not additive. -/
theorem independent_consistency :
    ∃ R : (Fin 2 →₀ ℝ≥0) → (Fin 2 →₀ ℝ≥0) → Prop,
      IsConserving (oneKind _) R ∧ IsTransitive R ∧ IsScalable R ∧ IsStable R ∧
        HasComparison (oneKind _) R ∧ ¬IsConsistent R ∧ ¬∃ S, IsEntropy (oneKind _) R S := by
  let R : (Fin 2 →₀ ℝ≥0) → (Fin 2 →₀ ℝ≥0) → Prop := fun X Y =>
    amounts (oneKind _) X = amounts (oneKind _) Y ∧
      ((X 0 : ℝ) - X 1) ^ 2 ≤ ((Y 0 : ℝ) - Y 1) ^ 2
  have refl : ∀ X, R X X := fun X => ⟨rfl, le_rfl⟩
  have comp : HasComparison (oneKind (Fin 2)) R := fun X Y h =>
    (le_total (((X 0 : ℝ) - X 1) ^ 2) (((Y 0 : ℝ) - Y 1) ^ 2)).imp (fun hs => ⟨h, hs⟩)
      fun hs => ⟨h.symm, hs⟩
  have incons : ¬IsConsistent R := by
    intro h
    have h' : R (Finsupp.single 0 1) (Finsupp.single 1 1) :=
      ⟨by simp, by norm_num [Finsupp.single_apply]⟩
    have := (h _ _ _ _ h' (refl (Finsupp.single 0 1))).2
    norm_num [Finsupp.single_apply] at this
  refine ⟨R, fun _ _ h => h.1, fun _ _ _ h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩,
    fun X Y t _ h => ?_, ?_, comp, incons, ?_⟩
  · refine ⟨by rw [amounts_smul, amounts_smul, h.1], ?_⟩
    simp only [smul_apply, smul_eq_mul, NNReal.coe_mul, ← mul_sub, mul_pow]
    exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)
  · refine isStable_of_isClosed (fun x y => (x 0 - x 1) ^ 2 ≤ (y 0 - y 1) ^ 2) ?_
      fun _ _ => Iff.rfl
    exact isClosed_le (by fun_prop) (by fun_prop)
  · rintro ⟨S, hS⟩
    have hR : R = entropyOrder (oneKind _) S := hS.eq_entropyOrder fun _ _ h => h.1
    exact incons (hR ▸ (isAdiabatic_entropyOrder _ S).consistent)

/-- Without scaling: two states. While the total amount is less than `1`, the amount in the second
state must not decrease; larger systems can be changed freely. -/
theorem independent_scaling :
    ∃ R : (Fin 2 →₀ ℝ≥0) → (Fin 2 →₀ ℝ≥0) → Prop,
      IsConserving (oneKind _) R ∧ IsTransitive R ∧ IsConsistent R ∧ IsStable R ∧
        HasComparison (oneKind _) R ∧ ¬IsScalable R ∧ ¬∃ S, IsEntropy (oneKind _) R S := by
  let R : (Fin 2 →₀ ℝ≥0) → (Fin 2 →₀ ℝ≥0) → Prop := fun X Y =>
    amounts (oneKind _) X = amounts (oneKind _) Y ∧
      (1 ≤ (X 0 : ℝ) + X 1 ∨ (X 1 : ℝ) ≤ Y 1)
  have total : ∀ X Y : Fin 2 →₀ ℝ≥0, amounts (oneKind _) X = amounts (oneKind _) Y →
      (X 0 : ℝ) + X 1 = Y 0 + Y 1 := by
    intro X Y h
    simpa [Fin.sum_univ_two] using (amounts_oneKind_eq_iff X Y).mp h
  have comp : HasComparison (oneKind (Fin 2)) R := fun X Y h =>
    (le_total (X 1 : ℝ) (Y 1)).imp (fun hs => ⟨h, .inr hs⟩) fun hs => ⟨h.symm, .inr hs⟩
  have noscal : ¬IsScalable R := by
    intro h
    have h' : R (Finsupp.single 1 1) (Finsupp.single 0 1) :=
      ⟨by simp, .inl (by norm_num [Finsupp.single_apply])⟩
    have := (h _ _ 2⁻¹ (by positivity) h').2
    norm_num [Finsupp.single_apply] at this
  refine ⟨R, fun _ _ h => h.1, fun X Y Z h h' => ⟨h.1.trans h'.1, ?_⟩,
    fun X X' Y Y' h h' => ⟨by rw [amounts_add, amounts_add, h.1, h'.1], ?_⟩, ?_, comp, noscal, ?_⟩
  · have := total X Y h.1
    rcases h.2 with h1 | h1
    · exact .inl h1
    rcases h'.2 with h2 | h2
    · exact .inl (by linarith)
    · exact .inr (h1.trans h2)
  · simp only [add_apply, NNReal.coe_add]
    have h0 := (X 0).coe_nonneg
    have h1 := (X 1).coe_nonneg
    have h2 := (Y 0).coe_nonneg
    have h3 := (Y 1).coe_nonneg
    rcases h.2 with a | a
    · exact .inl (by linarith)
    rcases h'.2 with b | b
    · exact .inl (by linarith)
    · exact .inr (add_le_add a b)
  · refine isStable_of_isClosed (fun x y => 1 ≤ x 0 + x 1 ∨ x 1 ≤ y 1) ?_ fun _ _ => Iff.rfl
    have c : ∀ i : Fin 2, Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1 i) ∧
        Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2 i) :=
      fun i => ⟨by fun_prop, by fun_prop⟩
    exact (isClosed_le continuous_const ((c 0).1.add (c 1).1)).union
      (isClosed_le (c 1).1 (c 1).2)
  · rintro ⟨S, hS⟩
    have hR : R = entropyOrder (oneKind _) S := hS.eq_entropyOrder fun _ _ h => h.1
    exact noscal (hR ▸ (isAdiabatic_entropyOrder _ S).scalable)

/-- Without transitivity: two states. The amount in the second state may decrease in one process by
at most half of the total amount. -/
theorem independent_transitivity :
    ∃ R : (Fin 2 →₀ ℝ≥0) → (Fin 2 →₀ ℝ≥0) → Prop,
      IsConserving (oneKind _) R ∧ IsConsistent R ∧ IsScalable R ∧ IsStable R ∧
        HasComparison (oneKind _) R ∧ ¬IsTransitive R ∧ ¬∃ S, IsEntropy (oneKind _) R S := by
  let R : (Fin 2 →₀ ℝ≥0) → (Fin 2 →₀ ℝ≥0) → Prop := fun X Y =>
    amounts (oneKind _) X = amounts (oneKind _) Y ∧
      (X 1 : ℝ) - Y 1 ≤ ((X 0 : ℝ) + X 1) / 2
  have comp : HasComparison (oneKind (Fin 2)) R := by
    intro X Y h
    refine (le_total (X 1 : ℝ) (Y 1)).imp (fun hs => ⟨h, ?_⟩) fun hs => ⟨h.symm, ?_⟩
    · have := (X 0).coe_nonneg
      have := (X 1).coe_nonneg
      linarith
    · have := (Y 0).coe_nonneg
      have := (Y 1).coe_nonneg
      linarith
  have nontrans : ¬IsTransitive R := by
    intro h
    let half : Fin 2 →₀ ℝ≥0 := Finsupp.single 0 2⁻¹ + Finsupp.single 1 2⁻¹
    have amt : ∀ i : Fin 2, amounts (oneKind _) (Finsupp.single i 1)
        = amounts (oneKind _) half := by
      intro i
      have : (2⁻¹ + 2⁻¹ : ℝ≥0) = 1 := by rw [← two_mul, mul_inv_cancel₀ two_ne_zero]
      simp [half, amounts_add, ← Finsupp.single_add, this]
    have h1 : R (Finsupp.single 1 1) half :=
      ⟨amt 1, by norm_num [half, Finsupp.single_apply]⟩
    have h2 : R half (Finsupp.single 0 1) :=
      ⟨(amt 0).symm, by norm_num [half, Finsupp.single_apply]⟩
    have := (h _ _ _ h1 h2).2
    norm_num [Finsupp.single_apply] at this
  refine ⟨R, fun _ _ h => h.1,
    fun X X' Y Y' h h' => ⟨by rw [amounts_add, amounts_add, h.1, h'.1], ?_⟩,
    fun X Y t _ h => ⟨by rw [amounts_smul, amounts_smul, h.1], ?_⟩, ?_, comp, nontrans, ?_⟩
  · simp only [add_apply, NNReal.coe_add]
    linarith [h.2, h'.2]
  · simp only [smul_apply, smul_eq_mul, NNReal.coe_mul]
    rw [← mul_sub, ← mul_add, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h.2 t.coe_nonneg
  · refine isStable_of_isClosed (fun x y => x 1 - y 1 ≤ (x 0 + x 1) / 2) ?_ fun _ _ => Iff.rfl
    exact isClosed_le (by fun_prop) (by fun_prop)
  · rintro ⟨S, hS⟩
    have hR : R = entropyOrder (oneKind _) S := hS.eq_entropyOrder fun _ _ h => h.1
    exact nontrans (hR ▸ (isAdiabatic_entropyOrder _ S).transitive)

/-- Without conservation of matter: everything is accessible from everything. No entropy gives this
relation together with the amounts. -/
theorem independent_conservation :
    ∃ R : (Unit →₀ ℝ≥0) → (Unit →₀ ℝ≥0) → Prop,
      IsTransitive R ∧ IsConsistent R ∧ IsScalable R ∧ IsStable R ∧
        HasComparison (oneKind _) R ∧ ¬IsConserving (oneKind _) R ∧
          ¬∃ S, R = entropyOrder (oneKind _) S := by
  have noncons : ¬IsConserving (oneKind Unit) fun _ _ => True := by
    intro h
    have := h 0 (Finsupp.single () 1) trivial
    simp [amounts] at this
    exact Finsupp.single_ne_zero.mpr one_ne_zero this.symm
  refine ⟨fun _ _ => True, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ => .inl trivial,
    noncons, ?_⟩
  rintro ⟨S, hS⟩
  exact noncons (hS ▸ (isAdiabatic_entropyOrder _ S).conserving)

/-- Without convex combination: the entropy `x²` of a system with one extensive quantity `x`
satisfies all other postulates, but uniting two parts with `x = 1` and `x = -1` would lower it. -/
theorem independent_mixing :
    ∃ R : ((Set.univ : Set ℝ) →₀ ℝ≥0) → ((Set.univ : Set ℝ) →₀ ℝ≥0) → Prop,
      IsAdiabatic (fun _ => ()) R ∧ HasComparison (fun _ => ()) R ∧ ¬AllowsMixing R := by
  set S : ℝ → ℝ := fun x => x ^ 2 with hS
  refine ⟨entropyOrder (fun _ => ()) (fun x => S x), isAdiabatic_entropyOrder _ _,
    hasComparison_entropyOrder _ _, fun h => ?_⟩
  have hc := ((isEntropy_entropyOrder _ _).allowsMixing_iff_concaveOn convex_univ).mp h
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have := hc.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (-1 : ℝ)) half half (by norm_num)
  norm_num [hS] at this

end PhysicsMath.Thermodynamics.AdiabaticAccessibility
