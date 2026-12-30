module

public import PhysicsMath.Mathematics.AdjointExponential
public import PhysicsMath.QuantumMechanics.DrivenSystems.Prethermalization.Potential
public import PhysicsMath.QuantumMechanics.ManyBody.LiebRobinson

/-!
# The commutator of local potentials

The commutator of two potentials of a finite lattice system,

  `[A, Φ]_Z = ∑_{X ∪ Y = Z, X ∩ Y ≠ ∅} (A_X Φ_Y - Φ_Y A_X)`,

is a potential whose operator is the commutator of the operators: sets that do not meet do not
contribute, since their operators commute. Its strength is bounded at the price of a smaller weight.
All constants are **independent of the number of sites**. No physical assumption is used.

## Main definitions
- `LocalPotential.ad A Φ`: the commutator, a continuous bilinear map

## Main results
- `LocalPotential.total_ad`: the operator of the commutator is the commutator of the operators
- `LocalPotential.HasStrength.ad`: `‖[A, Φ]‖_κ' ≤ (4 / (e (κ - κ'))) ‖A‖_κ ‖Φ‖_κ`
- `LocalPotential.HasStrength.ad_pow`: `‖ad_A^k Φ‖_κ' ≤ k! (4 ‖A‖_κ / (κ - κ'))^k ‖Φ‖_κ`

## References
- D. A. Abanin, W. De Roeck, W. W. Ho, F. Huveneers, *A Rigorous Theory of Many-Body
  Prethermalization for Periodically Driven and Closed Quantum Systems*, Commun. Math. Phys.
  354, 809 (2017)
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator Nat

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

namespace LocalPotential

variable {Φ Ψ A : LocalPotential Q} {κ κ' c c' : ℝ}

/-- The term of `Z` of the commutator of two potentials. -/
noncomputable def bracketTerm (A Φ : LocalPotential Q) (Z : Finset Λ) : Op Q :=
  ∑ X, ∑ Y, if X ∪ Y = Z ∧ ¬Disjoint X Y then adOp (A.1 X) (Φ.1 Y) else 0

/-- The commutator of two potentials, before it is bundled as a continuous bilinear map. -/
noncomputable def bracket (A Φ : LocalPotential Q) : LocalPotential Q :=
  ⟨bracketTerm A Φ, fun Z => by
    refine .sum fun X _ => .sum fun Y _ => ?_
    split_ifs with h
    · have hX := (A.supported X).mono (h.1 ▸ subset_union_left)
      have hY := (Φ.supported Y).mono (h.1 ▸ subset_union_right)
      rw [adOp_apply, sub_eq_add_neg, ← neg_one_smul ℂ (Φ.1 Y * A.1 X)]
      exact (hX.mul hY).add ((hY.mul hX).smul _)
    · exact .zero, by
    refine sum_eq_zero fun X _ => sum_eq_zero fun Y _ => ite_eq_right fun h => h.2 ?_
    rw [union_eq_empty] at h
    simp [h.1.1]⟩

/-- The commutator of potentials as a bilinear map. -/
noncomputable def bracketₗ :
    LocalPotential Q →ₗ[ℂ] LocalPotential Q →ₗ[ℂ] LocalPotential Q :=
  have h1 : ∀ (A A' Φ : LocalPotential Q), bracket (A + A') Φ = bracket A Φ + bracket A' Φ := by
    intro A A' Φ
    refine Subtype.ext (funext fun Z => ?_)
    change bracketTerm _ _ Z = bracketTerm _ _ Z + bracketTerm _ _ Z
    simp only [bracketTerm, ← sum_add_distrib]
    refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
    rw [ite_add_ite, add_zero]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [Submodule.coe_add, Pi.add_apply, map_add, _root_.add_apply]
  have h2 : ∀ (c : ℂ) (A Φ : LocalPotential Q), bracket (c • A) Φ = c • bracket A Φ := by
    intro c A Φ
    refine Subtype.ext (funext fun Z => ?_)
    change bracketTerm _ _ Z = c • bracketTerm _ _ Z
    simp only [bracketTerm, smul_sum, smul_ite, smul_zero]
    refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ite_congr rfl (fun _ => ?_)
      fun _ => rfl
    rw [Submodule.coe_smul, Pi.smul_apply, map_smul, _root_.smul_apply]
  have h3 : ∀ (A Φ Ψ : LocalPotential Q), bracket A (Φ + Ψ) = bracket A Φ + bracket A Ψ := by
    intro A Φ Ψ
    refine Subtype.ext (funext fun Z => ?_)
    change bracketTerm _ _ Z = bracketTerm _ _ Z + bracketTerm _ _ Z
    simp only [bracketTerm, ← sum_add_distrib]
    refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
    rw [ite_add_ite, add_zero]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [Submodule.coe_add, Pi.add_apply, map_add]
  have h4 : ∀ (c : ℂ) (A Φ : LocalPotential Q), bracket A (c • Φ) = c • bracket A Φ := by
    intro c A Φ
    refine Subtype.ext (funext fun Z => ?_)
    change bracketTerm _ _ Z = c • bracketTerm _ _ Z
    simp only [bracketTerm, smul_sum, smul_ite, smul_zero]
    refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ite_congr rfl (fun _ => ?_)
      fun _ => rfl
    rw [Submodule.coe_smul, Pi.smul_apply, map_smul]
  LinearMap.mk₂ ℂ bracket h1 h2 h3 h4

/-- **The commutator of potentials**,
`[A, Φ]_Z = ∑_{X ∪ Y = Z, X ∩ Y ≠ ∅} (A_X Φ_Y - Φ_Y A_X)`, linear in both arguments. -/
noncomputable def ad : LocalPotential Q →L[ℂ] LocalPotential Q →L[ℂ] LocalPotential Q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.toContinuousLinearMap (bracketₗ A)
      map_add' := fun A A' => by rw [map_add, map_add]
      map_smul' := fun c A => by rw [map_smul, map_smul, RingHom.id_apply] }

theorem ad_apply (Z : Finset Λ) : (ad A Φ).1 Z
    = ∑ X, ∑ Y, if X ∪ Y = Z ∧ ¬Disjoint X Y then adOp (A.1 X) (Φ.1 Y) else 0 := by
  simp [ad, bracketₗ, bracket, bracketTerm]

/-- Summing over `Z` removes the condition `X ∪ Y = Z`. -/
private theorem sum_sum_sum_ite {M : Type*} [AddCommMonoid M] (s : Finset (Finset Λ))
    (f : Finset Λ → Finset Λ → Finset Λ → M) :
    ∑ Z ∈ s, ∑ X, ∑ Y, (if X ∪ Y = Z ∧ ¬Disjoint X Y then f X Y Z else 0)
      = ∑ X, ∑ Y, if X ∪ Y ∈ s ∧ ¬Disjoint X Y then f X Y (X ∪ Y) else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  simp only [ite_and]
  rw [sum_ite_eq]

/-- **The operator of the commutator** is the commutator of the operators. -/
theorem total_ad : total (ad A Φ) = adOp (total A) (total Φ) := by
  have h : adOp (total A) (total Φ) = ∑ X, ∑ Y, adOp (A.1 X) (Φ.1 Y) := by
    simp only [total_apply, map_sum, _root_.sum_apply]
    exact sum_comm
  rw [h, total_apply]
  simp only [ad_apply]
  rw [sum_sum_sum_ite univ fun X Y _ => adOp (A.1 X) (Φ.1 Y)]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  split_ifs with hd
  · rfl
  · rw [adOp_apply, ((A.supported X).commute (Φ.supported Y) (not_not.1 fun h =>
      hd ⟨mem_univ _, h⟩)).eq, sub_self]

/-- The adjoint of a commutator. -/
theorem adjoint_ad : adjoint (ad A Φ) = -ad (adjoint A) (adjoint Φ) := by
  refine Subtype.ext (funext fun Z => ?_)
  rw [adjoint_apply, Submodule.coe_neg, Pi.neg_apply]
  simp only [ad_apply, adjoint_apply, star_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  split_ifs
  · simp [star_sub, star_mul]
  · simp

/-- The sum over the sets that meet `X` is at most the sum over the sites of `X`. -/
private theorem sum_not_disjoint_le {f : Finset Λ → ℝ} (hf : ∀ Z, 0 ≤ f Z) (X : Finset Λ) :
    ∑ Y, (if ¬Disjoint X Y then f Y else 0) ≤ ∑ x ∈ X, ∑ Y with x ∈ Y, f Y := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun Y _ => ?_
  have h0 : ∀ x ∈ X, 0 ≤ if x ∈ Y then f Y else 0 := fun x _ => by
    split_ifs
    exacts [hf Y, le_rfl]
  split_ifs with h
  · exact sum_nonneg h0
  · obtain ⟨x, hxX, hxY⟩ := not_disjoint_iff.1 h
    refine le_trans ?_ (single_le_sum h0 hxX)
    rw [ite_eq_left hxY]

/-- One half of the bound of the commutator: the sets `X` that contain `x` and the sets `Y` that
meet `X`. -/
private theorem sum_half_le {a b δ : ℝ} (hδ : 0 < δ) (hκ : κ' + δ = κ)
    (hA : A.HasStrength κ a) (hΦ : Φ.HasStrength κ b) (x : Λ) :
    ∑ X, ∑ Y, (if x ∈ X ∧ ¬Disjoint X Y then
        Real.exp (κ' * X.card) * ‖A.1 X‖ * (Real.exp (κ' * Y.card) * ‖Φ.1 Y‖) else 0)
      ≤ a * b / (Real.exp 1 * δ) := by
  have hb := hΦ.nonneg x
  have hy : ∀ y, ∑ Y with y ∈ Y, Real.exp (κ' * Y.card) * ‖Φ.1 Y‖ ≤ b := fun y =>
    hΦ.mono (by linarith : κ' ≤ κ) le_rfl y
  have hm : ∀ m : ℕ, (m : ℝ) * Real.exp (κ' * m) ≤ Real.exp (κ * m) / (Real.exp 1 * δ) := by
    intro m
    have h := Real.add_one_le_exp (δ * m - 1)
    rw [sub_add_cancel, Real.exp_sub] at h
    have he := Real.exp_pos 1
    rw [le_div_iff₀ (mul_pos he hδ), ← hκ, add_mul, Real.exp_add]
    rw [le_div_iff₀ he] at h
    nlinarith [Real.exp_pos (κ' * m)]
  have h1 : ∀ X : Finset Λ, ∑ Y, (if x ∈ X ∧ ¬Disjoint X Y then
        Real.exp (κ' * X.card) * ‖A.1 X‖ * (Real.exp (κ' * Y.card) * ‖Φ.1 Y‖) else 0)
      ≤ if x ∈ X then Real.exp (κ * X.card) * ‖A.1 X‖ * (b / (Real.exp 1 * δ)) else 0 := by
    intro X
    by_cases hx : x ∈ X
    swap
    · simp [hx]
    simp only [hx, true_and, ite_true]
    have h2 : ∑ Y, (if ¬Disjoint X Y then Real.exp (κ' * Y.card) * ‖Φ.1 Y‖ else 0)
        ≤ X.card * b := by
      refine (sum_not_disjoint_le (fun _ => by positivity) X).trans ?_
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y _ => hy y
    have h3 := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ Real.exp (κ' * X.card) * ‖A.1 X‖ by positivity)
    simp only [mul_sum, mul_ite, mul_zero] at h3
    refine h3.trans ?_
    have h4 := mul_le_mul_of_nonneg_right (hm X.card) (mul_nonneg (norm_nonneg (A.1 X)) hb)
    refine le_trans (le_of_eq (by ring)) (h4.trans_eq (by ring))
  refine (sum_le_sum fun X _ => h1 X).trans ?_
  rw [← sum_filter, ← sum_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (hA x) (div_nonneg hb (by positivity))

/-- **The strength of a commutator**: for `0 ≤ κ' < κ`,
`‖[A, Φ]‖_κ' ≤ (4 / (e (κ - κ'))) ‖A‖_κ ‖Φ‖_κ`. -/
theorem HasStrength.ad {a b : ℝ} (hA : A.HasStrength κ a) (hΦ : Φ.HasStrength κ b)
    (hκ' : 0 ≤ κ') (hκ : κ' < κ) :
    (ad A Φ).HasStrength κ' (4 / (Real.exp 1 * (κ - κ')) * a * b) := by
  intro x
  set w : Finset Λ → ℝ := fun Z => Real.exp (κ' * Z.card) with hw
  set f : Finset Λ → Finset Λ → ℝ := fun X Y => w X * ‖A.1 X‖ * (w Y * ‖Φ.1 Y‖) with hf
  have hf0 : ∀ X Y, 0 ≤ f X Y := fun X Y => by positivity
  have h1 : ∀ Z : Finset Λ, w Z * ‖(LocalPotential.ad A Φ).1 Z‖
      ≤ ∑ X, ∑ Y, if X ∪ Y = Z ∧ ¬Disjoint X Y then
          w Z * (2 * ‖A.1 X‖ * ‖Φ.1 Y‖) else 0 := by
    intro Z
    rw [ad_apply]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun X _ => ?_
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun Y _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (norm_commutator_le _ _) (Real.exp_pos _).le
    · simp
  have h2 : ∀ X Y : Finset Λ,
      (if X ∪ Y ∈ univ.filter (fun Z => x ∈ Z) ∧ ¬Disjoint X Y then
          w (X ∪ Y) * (2 * ‖A.1 X‖ * ‖Φ.1 Y‖) else 0)
        ≤ 2 * ((if x ∈ X ∧ ¬Disjoint X Y then f X Y else 0)
          + if x ∈ Y ∧ ¬Disjoint X Y then f X Y else 0) := by
    intro X Y
    have hn : ∀ p : Prop, [Decidable p] → 0 ≤ if p then f X Y else 0 := fun p _ => by
      split_ifs
      exacts [hf0 X Y, le_rfl]
    split_ifs with h
    swap
    all_goals try exact mul_nonneg zero_le_two (add_nonneg le_rfl le_rfl)
    all_goals try exact mul_nonneg zero_le_two (add_nonneg (hf0 X Y) le_rfl)
    all_goals try exact mul_nonneg zero_le_two (add_nonneg le_rfl (hf0 X Y))
    all_goals try exact mul_nonneg zero_le_two (add_nonneg (hf0 X Y) (hf0 X Y))
    all_goals
      have hu : w (X ∪ Y) ≤ w X * w Y := by
        rw [hw]
        simp only [← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (by exact_mod_cast card_union_le X Y) hκ')
      have h3 : w (X ∪ Y) * (2 * ‖A.1 X‖ * ‖Φ.1 Y‖) ≤ 2 * f X Y := by
        refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
        rw [hf]
        ring
      have hx : x ∈ X ∨ x ∈ Y := mem_union.1 (mem_filter.1 h.1).2
    all_goals
      first
        | linarith [hf0 X Y]
        | exact absurd hx (not_or.2 ⟨fun hX => by tauto, fun hY => by tauto⟩)
  refine (sum_le_sum fun Z _ => h1 Z).trans ?_
  rw [sum_sum_sum_ite (univ.filter fun Z => x ∈ Z) fun X Y Z => w Z * (2 * ‖A.1 X‖ * ‖Φ.1 Y‖)]
  refine (sum_le_sum fun X _ => sum_le_sum fun Y _ => h2 X Y).trans ?_
  simp only [← mul_sum, sum_add_distrib]
  have hX := sum_half_le (κ' := κ') (κ := κ) (δ := κ - κ') (sub_pos.2 hκ) (by ring) hA hΦ x
  have hY := sum_half_le (κ' := κ') (κ := κ) (δ := κ - κ') (sub_pos.2 hκ) (by ring) hΦ hA x
  have hsym : ∑ X, ∑ Y, (if x ∈ Y ∧ ¬Disjoint X Y then f X Y else 0)
      = ∑ Y, ∑ X, (if x ∈ Y ∧ ¬Disjoint Y X then
          w Y * ‖Φ.1 Y‖ * (w X * ‖A.1 X‖) else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun Y _ => sum_congr rfl fun X _ => ?_
    simp only [disjoint_comm, hf, mul_comm (w X * ‖A.1 X‖)]
  rw [hsym]
  refine (mul_le_mul_of_nonneg_left (add_le_add hX hY) zero_le_two).trans_eq ?_
  ring

/-- **Nested commutators**: `‖ad_A^k Φ‖_κ' ≤ k! (4 ‖A‖_κ / (κ - κ'))^k ‖Φ‖_κ`, from `k` steps of
size `(κ - κ') / k`. -/
theorem HasStrength.ad_pow {a b : ℝ} (hA : A.HasStrength κ a) (hΦ : Φ.HasStrength κ b)
    (hκ' : 0 ≤ κ') (hκ : κ' < κ) (k : ℕ) :
    ((LocalPotential.ad A ^ k) Φ).HasStrength κ' (k ! * (4 * a / (κ - κ')) ^ k * b) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hΦ.mono hκ.le le_rfl
  intro x
  have ha := hA.nonneg x
  have hb := hΦ.nonneg x
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set δ := (κ - κ') / k with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.2 hκ) hk'
  have hkδ : (k : ℝ) * δ = κ - κ' := mul_div_cancel₀ _ hk'.ne'
  set q := 4 / (Real.exp 1 * δ) * a with hq
  have hstep : ∀ j ≤ k, ((LocalPotential.ad A ^ j) Φ).HasStrength (κ - j * δ) (q ^ j * b) := by
    intro j
    induction j with
    | zero => simpa using hΦ
    | succ j ih =>
      intro hj
      have hj' : ((j + 1 : ℕ) : ℝ) * δ ≤ κ - κ' :=
        hkδ ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) hδ0.le
      push_cast at hj' ⊢
      have h1 := ih (by omega)
      have h2 := HasStrength.ad (κ' := κ - (j + 1) * δ) (κ := κ - j * δ)
        (hA.mono (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hδ0.le]) le_rfl) h1
        (by linarith) (by linarith)
      rw [pow_succ', mul_apply_eq_comp]
      refine h2.mono le_rfl (le_of_eq ?_)
      have e : κ - j * δ - (κ - (j + 1) * δ) = δ := by ring
      rw [e, hq, pow_succ]
      ring
  have h := hstep k le_rfl
  rw [hkδ, sub_sub_cancel] at h
  refine (h x).trans (mul_le_mul_of_nonneg_right ?_ hb)
  have hkk : (k : ℝ) ^ k ≤ k ! * Real.exp 1 ^ k := by
    have h1 := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
    rw [div_le_iff₀ (by positivity), mul_comm] at h1
    rwa [← Real.exp_natCast_mul, mul_one]
  have e : q = k * (4 * a / (κ - κ')) / Real.exp 1 := by
    rw [hq, ← hkδ]
    field_simp
  rw [e, div_pow, mul_pow, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hkk (pow_nonneg
    (div_nonneg (by positivity) (sub_pos.2 hκ).le) _)).trans_eq ?_
  ring

end LocalPotential

end PhysicsMath.QuantumMechanics.DrivenSystems
