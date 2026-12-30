module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Mathematics.AdjointExponential
public import PhysicsMath.QuantumMechanics.ManyBody.Interaction
public import PhysicsMath.QuantumMechanics.ManyBody.LiebRobinson

/-!
# Local potentials and their strength

A *local potential* of a finite lattice system is a family of operators `Φ Z`, one for every set
`Z` of sites, with `Φ Z` supported on `Z` and `Φ ∅ = 0`; its operator is `∑ Z, Φ Z`. It is an
`Interaction` without the condition that the terms are self-adjoint, so that commutators and
antiderivatives of interactions are again potentials. It describes a particular system: it is an
input, not a physical law.

The *strength* of a potential with the weight `κ ≥ 0` is at most `c` if at every site `x`

  `∑_{Z ∋ x} e^{κ|Z|} ‖Φ Z‖ ≤ c`.

Below `‖Φ‖_κ ≤ c` means this. The content is that `κ` and `c` can be chosen **independently of the
number of sites**; all constants of this file are independent of it. Only the number of sites of a
term is weighted, not its diameter, so no distance on the lattice is needed.

## Main definitions
- `LocalPotential Q`: the potentials, a finite-dimensional normed space
- `LocalPotential.total`: the operator `∑ Z, Φ Z`
- `LocalPotential.HasStrength Φ κ c`: `‖Φ‖_κ ≤ c`
- `LocalPotential.adjoint`, `LocalPotential.IsHermitian`
- `LocalPotential.ad A Φ`: the commutator `[A, Φ]_Z = ∑_{X ∪ Y = Z, X ∩ Y ≠ ∅} [A_X, Φ_Y]`
- `LocalPotential.toInteraction`, `LocalPotential.ofInteraction`, `LocalPotential.ofTerms`

## Main results
- `LocalPotential.norm_total_le`: `‖∑ Z, Φ Z‖ ≤ |Λ| c`
- `LocalPotential.total_ad`: the operator of the commutator is the commutator of the operators
- `LocalPotential.HasStrength.ad`: `‖[A, Φ]‖_κ' ≤ (4 / (e (κ - κ'))) ‖A‖_κ ‖Φ‖_κ`
- `LocalPotential.HasStrength.ad_pow`: `‖ad_A^k Φ‖_κ' ≤ k! (4 ‖A‖_κ / (κ - κ'))^k ‖Φ‖_κ`

## References
- D. A. Abanin, W. De Roeck, W. W. Ho, F. Huveneers, *A Rigorous Theory of Many-Body
  Prethermalization for Periodically Driven and Closed Quantum Systems*, Commun. Math. Phys.
  354, 809 (2017)
-/

@[expose] public section

open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator Nat

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

variable (Q) in
/-- The families `Φ Z` with `Φ Z` supported on `Z` and `Φ ∅ = 0`, as a subspace. -/
def localPotentials : Submodule ℂ (Finset Λ → Op Q) where
  carrier := {Φ | (∀ Z, IsSupportedOn Z (Φ Z)) ∧ Φ ∅ = 0}
  add_mem' h h' := ⟨fun Z => (h.1 Z).add (h'.1 Z), by simp [h.2, h'.2]⟩
  zero_mem' := ⟨fun _ => .zero, rfl⟩
  smul_mem' c _ h := ⟨fun Z => (h.1 Z).smul c, by simp [h.2]⟩

variable (Q) in
/-- A **local potential**: an operator for every set of sites, supported on it. -/
abbrev LocalPotential := ↥(localPotentials Q)

namespace LocalPotential

/-- The potentials form a complete space. -/
instance : CompleteSpace (LocalPotential Q) := FiniteDimensional.completeSpace ℂ _

variable (Φ Ψ A : LocalPotential Q)

/-- The term of `Z` is supported on `Z`. -/
theorem supported (Z : Finset Λ) : IsSupportedOn Z (Φ.1 Z) := Φ.2.1 Z

/-- There is no constant term. -/
theorem apply_empty : Φ.1 ∅ = 0 := Φ.2.2

/-- The term of the set `Z` as a linear function of the potential. -/
noncomputable def termMap (Z : Finset Λ) : LocalPotential Q →L[ℂ] Op Q :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj Z).comp (localPotentials Q).subtype)

@[simp] theorem termMap_apply (Z : Finset Λ) : termMap Z Φ = Φ.1 Z := by simp [termMap]

/-- The **operator of a potential**, `∑ Z, Φ Z`. -/
noncomputable def total : LocalPotential Q →L[ℂ] Op Q := ∑ Z, termMap Z

theorem total_apply : total Φ = ∑ Z, Φ.1 Z := by simp [total]

/-! ### The strength -/

/-- **`‖Φ‖_κ ≤ c`**: at every site `x`, `∑_{Z ∋ x} e^{κ|Z|} ‖Φ Z‖ ≤ c`. -/
def HasStrength (κ c : ℝ) : Prop :=
  ∀ x, ∑ Z with x ∈ Z, Real.exp (κ * Z.card) * ‖Φ.1 Z‖ ≤ c

variable {Φ Ψ A} {κ κ' c c' : ℝ}

/-- A strength is not negative on a nonempty lattice. -/
theorem HasStrength.nonneg (h : Φ.HasStrength κ c) (x : Λ) : 0 ≤ c :=
  (sum_nonneg fun _ _ => by positivity).trans (h x)

/-- The strength is monotone in the weight and in the bound. -/
theorem HasStrength.mono (h : Φ.HasStrength κ c) (hκ : κ' ≤ κ) (hc : c ≤ c') :
    Φ.HasStrength κ' c' := fun x => by
  refine (sum_le_sum fun Z _ => ?_).trans ((h x).trans hc)
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _))) (norm_nonneg _)

theorem HasStrength.zero (hc : 0 ≤ c) : (0 : LocalPotential Q).HasStrength κ c := fun x => by
  simpa using hc

theorem HasStrength.add (h : Φ.HasStrength κ c) (h' : Ψ.HasStrength κ c') :
    (Φ + Ψ).HasStrength κ (c + c') := fun x => by
  refine le_trans ?_ (add_le_add (h x) (h' x))
  rw [← sum_add_distrib]
  refine sum_le_sum fun Z _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le

theorem HasStrength.smul (a : ℂ) (h : Φ.HasStrength κ c) : (a • Φ).HasStrength κ (‖a‖ * c) :=
  fun x => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h x) (norm_nonneg a))
    rw [mul_sum]
    refine sum_congr rfl fun Z _ => ?_
    rw [Submodule.coe_smul, Pi.smul_apply, norm_smul, mul_left_comm]

theorem HasStrength.neg (h : Φ.HasStrength κ c) : (-Φ).HasStrength κ c := fun x => by
  simpa using h x

theorem HasStrength.sub (h : Φ.HasStrength κ c) (h' : Ψ.HasStrength κ c') :
    (Φ - Ψ).HasStrength κ (c + c') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

/-- **The norm of the operator** is at most the number of sites times the strength. -/
theorem HasStrength.norm_total_le (h : Φ.HasStrength κ c) (hκ : 0 ≤ κ) :
    ‖total Φ‖ ≤ Fintype.card Λ * c := by
  have h1 : ∀ Z : Finset Λ, ‖Φ.1 Z‖
      ≤ ∑ x, if x ∈ Z then Real.exp (κ * Z.card) * ‖Φ.1 Z‖ else 0 := by
    intro Z
    rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [Φ.apply_empty]
    refine le_trans ?_ (single_le_sum (fun y _ => ?_) (mem_univ x))
    · rw [ite_eq_left hx]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
    · split_ifs
      exacts [by positivity, le_rfl]
  rw [total_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun Z _ => h1 Z).trans ?_)
  rw [sum_comm, ← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun x _ => ?_
  rw [← sum_filter]
  exact h x

/-- The strength of an integral is at most the integral of the strengths. -/
theorem hasStrength_integral {f : ℝ → LocalPotential Q} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : IntervalIntegrable g volume a b)
    (h : ∀ s ∈ Set.Icc a b, (f s).HasStrength κ (g s)) :
    (∫ s in a..b, f s).HasStrength κ (∫ s in a..b, g s) := by
  intro x
  have hfZ : ∀ Z : Finset Λ, Continuous fun s => (f s).1 Z := fun Z =>
    by simpa only [Function.comp_def, termMap_apply] using (termMap Z).continuous.comp hf
  have hint : ∀ Z : Finset Λ,
      IntervalIntegrable (fun s => Real.exp (κ * Z.card) * ‖(f s).1 Z‖) volume a b := fun Z =>
    (continuous_const.mul (hfZ Z).norm).intervalIntegrable _ _
  have h1 : ∀ Z : Finset Λ, Real.exp (κ * Z.card) * ‖(∫ s in a..b, f s).1 Z‖
      ≤ ∫ s in a..b, Real.exp (κ * Z.card) * ‖(f s).1 Z‖ := by
    intro Z
    have e : (∫ s in a..b, f s).1 Z = ∫ s in a..b, (f s).1 Z := by
      simpa only [termMap_apply] using
        ((termMap Z).intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) a b)).symm
    rw [e, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab)
      (Real.exp_pos _).le
  refine (sum_le_sum fun Z _ => h1 Z).trans ?_
  rw [← intervalIntegral.integral_finsetSum fun Z _ => hint Z]
  refine intervalIntegral.integral_mono_on hab ?_ hg fun s hs => h s hs x
  exact (continuous_finsetSum _ fun Z _ =>
    continuous_const.mul (hfZ Z).norm).intervalIntegrable _ _

/-- The strength of a convergent series is at most the sum of the strengths. -/
theorem hasStrength_hasSum {f : ℕ → LocalPotential Q} {g : ℕ → ℝ} {C : ℝ}
    (hf : HasSum f Φ) (hg : HasSum g C) (h : ∀ n, (f n).HasStrength κ (g n)) :
    Φ.HasStrength κ C := by
  intro x
  have hZ : ∀ Z : Finset Λ, HasSum (fun n => (f n).1 Z) (Φ.1 Z) := fun Z => by
    simpa only [termMap_apply] using hf.mapL (termMap Z)
  have hn : ∀ Z : Finset Λ, Summable fun n => ‖(f n).1 Z‖ := fun Z =>
    (hZ Z).summable.norm
  have h1 : ∀ Z : Finset Λ, Real.exp (κ * Z.card) * ‖Φ.1 Z‖
      ≤ ∑' n, Real.exp (κ * Z.card) * ‖(f n).1 Z‖ := by
    intro Z
    rw [tsum_mul_left, ← (hZ Z).tsum_eq]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hn Z)) (Real.exp_pos _).le
  refine (sum_le_sum fun Z _ => h1 Z).trans ?_
  have hs : ∀ Z : Finset Λ, Summable fun n => Real.exp (κ * Z.card) * ‖(f n).1 Z‖ := fun Z =>
    (hn Z).mul_left _
  rw [← Summable.tsum_finsetSum fun Z _ => hs Z]
  exact hasSum_le (fun n => h n x) (summable_sum fun Z _ => hs Z).hasSum hg

/-! ### The adjoint -/

/-- The adjoint of a potential, `(Φ†)_Z = (Φ_Z)†`, a continuous real-linear map. -/
noncomputable def adjoint : LocalPotential Q →L[ℝ] LocalPotential Q :=
  have : FiniteDimensional ℝ (LocalPotential Q) := Module.Finite.trans ℂ _
  LinearMap.toContinuousLinearMap
    { toFun := fun Φ => ⟨fun Z => star (Φ.1 Z), fun Z => (Φ.supported Z).star,
        by simp [Φ.apply_empty]⟩
      map_add' := fun Φ Ψ => Subtype.ext (funext fun Z => star_add _ _)
      map_smul' := fun c Φ => Subtype.ext (funext fun Z => by
        change star (c • Φ.1 Z) = c • star (Φ.1 Z)
        rw [star_smul, star_trivial]) }

@[simp] theorem adjoint_apply (Φ : LocalPotential Q) (Z : Finset Λ) :
    (adjoint Φ).1 Z = star (Φ.1 Z) := by simp [adjoint]

/-- Every term of the potential is self-adjoint. -/
def IsHermitian (Φ : LocalPotential Q) : Prop := adjoint Φ = Φ

theorem IsHermitian.isSelfAdjoint (h : Φ.IsHermitian) (Z : Finset Λ) : IsSelfAdjoint (Φ.1 Z) :=
  (adjoint_apply Φ Z).symm.trans (congrArg (fun Ψ : LocalPotential Q => Ψ.1 Z) h)

theorem isHermitian_of_isSelfAdjoint (h : ∀ Z, IsSelfAdjoint (Φ.1 Z)) : Φ.IsHermitian :=
  Subtype.ext (funext fun Z => (adjoint_apply Φ Z).trans (h Z))

theorem IsHermitian.isSelfAdjoint_total (h : Φ.IsHermitian) : IsSelfAdjoint (total Φ) := by
  rw [total_apply]
  exact isSelfAdjoint_sum _ fun Z _ => h.isSelfAdjoint Z

theorem IsHermitian.add (h : Φ.IsHermitian) (h' : Ψ.IsHermitian) : (Φ + Ψ).IsHermitian := by
  rw [IsHermitian, map_add, h, h']

theorem IsHermitian.sub (h : Φ.IsHermitian) (h' : Ψ.IsHermitian) : (Φ - Ψ).IsHermitian := by
  rw [IsHermitian, map_sub, h, h']

theorem IsHermitian.smul (r : ℝ) (h : Φ.IsHermitian) : (r • Φ).IsHermitian := by
  rw [IsHermitian, map_smul, h]

theorem IsHermitian.integral {f : ℝ → LocalPotential Q} (hf : Continuous f)
    (h : ∀ s, (f s).IsHermitian) (a b : ℝ) : (∫ s in a..b, f s).IsHermitian := by
  rw [IsHermitian, ← adjoint.intervalIntegral_comp_comm (hf.intervalIntegrable a b)]
  exact intervalIntegral.integral_congr fun s _ => h s

/-! ### Interactions -/

/-- A self-adjoint potential is an interaction. -/
def toInteraction (Φ : LocalPotential Q) (h : Φ.IsHermitian) : Interaction Q where
  term := Φ.1
  supported := Φ.supported
  isSelfAdjoint := h.isSelfAdjoint

theorem hamiltonian_toInteraction (h : Φ.IsHermitian) :
    ((Φ.toInteraction h).hamiltonian : Op Q) = total Φ := (total_apply Φ).symm

/-- The potential of an interaction. A constant term `Φ ∅` only shifts the energy; it is left
out. -/
def ofInteraction (Φ : Interaction Q) : LocalPotential Q :=
  ⟨Function.update Φ.term ∅ 0, fun Z => by
    rcases eq_or_ne Z ∅ with rfl | hZ
    · simp [IsSupportedOn.zero]
    · rw [Function.update_of_ne hZ]
      exact Φ.supported Z, Function.update_self ..⟩

theorem isHermitian_ofInteraction (Φ : Interaction Q) : (ofInteraction Φ).IsHermitian := by
  refine isHermitian_of_isSelfAdjoint fun Z => ?_
  rcases eq_or_ne Z ∅ with rfl | hZ
  · simp [ofInteraction]
  · simpa [ofInteraction, Function.update_of_ne hZ] using Φ.isSelfAdjoint Z

/-! ### Potentials given by local terms -/

section Terms

variable {K : Type*} [Fintype K] {supp : K → Finset Λ} {h : K → Op Q}

/-- The potential given by local terms `h k`, supported on the nonempty sets `supp k`. -/
noncomputable def ofTerms (supp : K → Finset Λ) (h : K → Op Q)
    (hs : ∀ k, IsSupportedOn (supp k) (h k)) (hne : ∀ k, (supp k).Nonempty) : LocalPotential Q :=
  ⟨fun Z => ∑ k with supp k = Z, h k,
    fun _ => .sum fun k hk => (mem_filter.1 hk).2 ▸ hs k,
    sum_eq_zero fun k hk => absurd (mem_filter.1 hk).2 (hne k).ne_empty⟩

variable {hs : ∀ k, IsSupportedOn (supp k) (h k)} {hne : ∀ k, (supp k).Nonempty}

theorem total_ofTerms : total (ofTerms supp h hs hne) = ∑ k, h k := by
  rw [total_apply]
  exact sum_fiberwise univ supp h

theorem isHermitian_ofTerms (hsa : ∀ k, IsSelfAdjoint (h k)) :
    (ofTerms supp h hs hne).IsHermitian :=
  isHermitian_of_isSelfAdjoint fun _ => isSelfAdjoint_sum _ fun k _ => hsa k

theorem hasStrength_ofTerms
    (hb : ∀ x, ∑ k with x ∈ supp k, Real.exp (κ * (supp k).card) * ‖h k‖ ≤ c) :
    (ofTerms supp h hs hne).HasStrength κ c := by
  intro x
  refine le_trans ?_ (hb x)
  rw [← sum_fiberwise_of_maps_to (t := univ.filter fun Z : Finset Λ => x ∈ Z) (g := supp)
    fun k hk => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2⟩]
  refine sum_le_sum fun Z hZ => ?_
  have hfil : (univ.filter fun k => x ∈ supp k).filter (fun k => supp k = Z)
      = univ.filter fun k => supp k = Z := by
    ext k
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hk => hk ▸ (mem_filter.1 hZ).2
  rw [hfil]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]

end Terms

/-! ### The commutator -/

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
