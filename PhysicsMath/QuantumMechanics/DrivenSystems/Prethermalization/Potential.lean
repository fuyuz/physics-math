module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.QuantumMechanics.ManyBody.Interaction

/-!
# Local potentials and their strength

A *local potential* of a finite lattice system is a family of operators `Φ Z`, one for every set
`Z` of sites, with `Φ Z` supported on `Z` and `Φ ∅ = 0`; its operator is `∑ Z, Φ Z`. It is an
`Interaction` without the condition that the terms are self-adjoint, so that commutators (see
`Commutator.lean`) and antiderivatives of interactions are again potentials. It describes a
particular system: it is an input, not a physical law.

The *strength* of a potential with the weight `κ ≥ 0` is at most `c` if at every site `x`

  `∑_{Z ∋ x} e^{κ|Z|} ‖Φ Z‖ ≤ c`.

Below `‖Φ‖_κ ≤ c` means this. The content is that `κ` and `c` can be chosen **independently of the
number of sites**; all constants of this file are independent of it. Only the number of sites of
a term is weighted, not its diameter, so no distance on the lattice is needed.

## Main definitions
- `LocalPotential Q`: the potentials, a finite-dimensional normed space
- `LocalPotential.total`: the operator `∑ Z, Φ Z`
- `LocalPotential.HasStrength Φ κ c`: `‖Φ‖_κ ≤ c`
- `LocalPotential.adjoint`, `LocalPotential.IsHermitian`
- `LocalPotential.toInteraction`, `LocalPotential.ofInteraction`, `LocalPotential.ofTerms`

## Main results
- `LocalPotential.norm_total_le`: `‖∑ Z, Φ Z‖ ≤ |Λ| c`

## References
- D. A. Abanin, W. De Roeck, W. W. Ho, F. Huveneers, *A Rigorous Theory of Many-Body
  Prethermalization for Periodically Driven and Closed Quantum Systems*, Commun. Math. Phys.
  354, 809 (2017)
-/

@[expose] public section

open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator Nat

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.ManyBody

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

/-- The norm of the subspace; named so that it is found before the norms of subalgebras. -/
noncomputable instance : NormedAddCommGroup (LocalPotential Q) :=
  (localPotentials Q).normedAddCommGroup

noncomputable instance : NormedSpace ℂ (LocalPotential Q) := (localPotentials Q).normedSpace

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

theorem HasStrength.rsmul (r : ℝ) (h : Φ.HasStrength κ c) : (r • Φ).HasStrength κ (|r| * c) :=
  fun x => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h x) (abs_nonneg r))
    rw [mul_sum]
    refine sum_congr rfl fun Z _ => ?_
    have e : (r • Φ).1 Z = r • Φ.1 Z := rfl
    rw [e, norm_smul, Real.norm_eq_abs, mul_left_comm]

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

end LocalPotential

end PhysicsMath.QuantumMechanics.DrivenSystems
