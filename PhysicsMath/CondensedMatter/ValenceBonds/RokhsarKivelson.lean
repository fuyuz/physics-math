module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PhysicsMath.Mathematics.MetzlerExponential
public import PhysicsMath.Mathematics.ReversibleChains

/-!
# Points of Rokhsar and Kivelson

For finitely many configurations `c` with rates `w c d ≥ 0` consider the Hamiltonian

`H = ½ ∑_(c, d) w(c,d) (|c⟩ - |d⟩) (⟨c| - ⟨d|)`,

a sum of projectors; every unordered pair of configurations is counted once if `w` is symmetric.
Its ground states are the functions that are constant on the classes of configurations connected
by moves with a positive rate: there are as many ground states as classes, and in the uniform
superposition of a class the correlations of all quantities that are functions of the
configuration are the averages over the class (Rokhsar and Kivelson).

For symmetric rates `-H` is the generator of a Markov process (`u' = -H u` is its master
equation), `e^(-tH)` is doubly stochastic, and the lowest energy above zero of a class is the rate
of relaxation in it. More generally a reversible process with the stationary weights `π > 0` gives
the Hamiltonian `H = -Π^(1/2) L Π^(-1/2)`, where `L f i = ∑ j, r i j (f j - f i)` acts on
observables (the backward generator), with the ground state `√π` (Henley; Castelnovo, Chamon,
Mudry and Pujol). With the forward generator `W = Lᵀ` of the distributions this is
`H = -Π^(-1/2) W Π^(1/2)`.

## Physical assumptions
None beyond the postulates of quantum mechanics. The Hamiltonian is a model, built from the rates,
which describe the system.

## Main definitions
- `rkHamiltonian w`, `moveGraph w`, `classState w K`
- `reversibleHamiltonian r π`

## Main results
- `posSemidef_rkHamiltonian`, `rkHamiltonian_mulVec_eq_zero_iff`
- `finrank_ker_rkHamiltonian`: **as many ground states as classes**
- `classState_expectation`: correlations are averages over the class
- `exp_rkHamiltonian_mem_doublyStochastic`, `hasDerivWithinAt_exp_rkHamiltonian`
- `preconnected_moveGraph_classRates`, `rkHamiltonian_mulVec_of_vanishes`: a class by itself
- `exists_gap_rkHamiltonian`: the lowest energy above zero is the spectral gap of the process and
  its rate of relaxation
- `isSymm_reversibleHamiltonian`, `posSemidef_reversibleHamiltonian`,
  `reversibleHamiltonian_mulVec_eq_zero_iff`, `reversibleHamiltonian_of_symm`

## References
- D. S. Rokhsar, S. A. Kivelson, *Superconductivity and the Quantum Hard-Core Dimer Gas*,
  Phys. Rev. Lett. **61**, 2376 (1988)
- C. L. Henley, *From classical to quantum dynamics at Rokhsar–Kivelson points*,
  J. Phys.: Condens. Matter **16**, S891 (2004)
- C. Castelnovo, C. Chamon, C. Mudry, P. Pujol, *From quantum mechanics to classical statistical
  physics: Generalized Rokhsar–Kivelson Hamiltonians and the "Stochastic Matrix Form"
  decomposition*, Ann. Phys. **318**, 316 (2005)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ValenceBonds

open Matrix Finset NormedSpace PhysicsMath.Mathematics
open scoped ComplexOrder

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The difference `|c⟩ - |d⟩` of two configurations. -/
def configDiff (c d : C) : C → ℝ := Pi.single c 1 - Pi.single d 1

/-- **The Hamiltonian of Rokhsar and Kivelson**,
`½ ∑ w(c,d) (|c⟩ - |d⟩) (⟨c| - ⟨d|)`. -/
noncomputable def rkHamiltonian (w : C → C → ℝ) : Matrix C C ℝ :=
  (2⁻¹ : ℝ) • ∑ c, ∑ d, w c d • vecMulVec (configDiff c d) (configDiff c d)

variable {w : C → C → ℝ}

theorem configDiff_dotProduct (c d : C) (ψ : C → ℝ) : configDiff c d ⬝ᵥ ψ = ψ c - ψ d := by
  simp [configDiff, sub_dotProduct]

theorem rkHamiltonian_mulVec_apply (ψ : C → ℝ) (x : C) :
    (rkHamiltonian w *ᵥ ψ) x = 2⁻¹ * ∑ c, ∑ d, w c d * ((ψ c - ψ d) * configDiff c d x) := by
  simp only [rkHamiltonian, smul_mulVec, sum_mulVec, vecMulVec_mulVec, configDiff_dotProduct,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  exact congrArg _ (sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring)

/-- The energy `⟨ψ, H ψ⟩ = ½ ∑ w(c,d) (ψ c - ψ d)²`. -/
theorem dotProduct_rkHamiltonian (ψ : C → ℝ) :
    ψ ⬝ᵥ rkHamiltonian w *ᵥ ψ = 2⁻¹ * ∑ c, ∑ d, w c d * (ψ c - ψ d) ^ 2 := by
  simp only [rkHamiltonian, smul_mulVec, sum_mulVec, vecMulVec_mulVec, configDiff_dotProduct,
    dotProduct_smul, dotProduct_sum, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  refine congrArg _ (sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_)
  rw [dotProduct_comm, configDiff_dotProduct, sq]

theorem isSymm_rkHamiltonian (w : C → C → ℝ) : (rkHamiltonian w).IsSymm := by
  simp only [IsSymm, rkHamiltonian, transpose_smul, transpose_sum, transpose_vecMulVec]

/-- **`H ≥ 0`.** -/
theorem posSemidef_rkHamiltonian (hw : ∀ c d, 0 ≤ w c d) : (rkHamiltonian w).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun ψ => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_rkHamiltonian w
  · rw [star_trivial, dotProduct_rkHamiltonian]
    exact mul_nonneg (by norm_num)
      (sum_nonneg fun c _ => sum_nonneg fun d _ => mul_nonneg (hw c d) (sq_nonneg _))

/-! ### Ground states and classes -/

/-- The configurations joined by moves with a positive rate. -/
def moveGraph (w : C → C → ℝ) : SimpleGraph C := SimpleGraph.fromRel fun c d => 0 < w c d

omit [Fintype C] [DecidableEq C] in
private theorem eq_of_reachable {ψ : C → ℝ} (h : ∀ c d, 0 < w c d → ψ c = ψ d) {c d : C}
    (hr : (moveGraph w).Reachable c d) : ψ c = ψ d := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    refine Eq.trans ?_ ih
    rcases hadj.2 with h' | h'
    · exact h _ _ h'
    · exact (h _ _ h').symm

/-- **The ground states**: `H ψ = 0` exactly if `ψ` is constant on every class. -/
theorem rkHamiltonian_mulVec_eq_zero_iff (hw : ∀ c d, 0 ≤ w c d) (ψ : C → ℝ) :
    rkHamiltonian w *ᵥ ψ = 0 ↔ ∀ c d, (moveGraph w).Reachable c d → ψ c = ψ d := by
  constructor
  · intro h c d hr
    refine eq_of_reachable (fun a b hab => ?_) hr
    have h0 := congrArg (ψ ⬝ᵥ ·) h
    simp only [dotProduct_rkHamiltonian, dotProduct_zero] at h0
    have h1 : ∑ c, ∑ d, w c d * (ψ c - ψ d) ^ 2 = 0 := by linarith
    have hn : ∀ c d : C, 0 ≤ w c d * (ψ c - ψ d) ^ 2 := fun c d =>
      mul_nonneg (hw c d) (sq_nonneg _)
    rw [sum_eq_zero_iff_of_nonneg fun c _ => sum_nonneg fun d _ => hn c d] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun d _ => hn a d).1 (h1 a (mem_univ _)) b (mem_univ _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h2).resolve_left hab.ne'))
  · intro h
    funext x
    have h0 : ∀ c d, w c d * ((ψ c - ψ d) * configDiff c d x) = 0 := by
      intro c d
      rcases (hw c d).eq_or_lt with e | e
      · rw [← e, zero_mul]
      · rcases eq_or_ne c d with rfl | hcd
        · rw [sub_self, zero_mul, mul_zero]
        · have : ψ c = ψ d := h c d (SimpleGraph.Adj.reachable ⟨hcd, Or.inl e⟩)
          rw [this, sub_self, zero_mul, mul_zero]
    simp [rkHamiltonian_mulVec_apply, h0]

/-- The ground states are the functions of the class. -/
noncomputable def groundSpaceEquiv (hw : ∀ c d, 0 ≤ w c d) [DecidableRel (moveGraph w).Adj] :
    ((moveGraph w).ConnectedComponent → ℝ) ≃ₗ[ℝ] LinearMap.ker (toLin' (rkHamiltonian w)) where
  toFun f := ⟨fun c => f ((moveGraph w).connectedComponentMk c), by
    rw [LinearMap.mem_ker, toLin'_apply', mulVecLin_apply, rkHamiltonian_mulVec_eq_zero_iff hw]
    exact fun c d h => congrArg f (SimpleGraph.ConnectedComponent.sound h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := SimpleGraph.ConnectedComponent.lift ψ.1 fun c d p _ =>
    (rkHamiltonian_mulVec_eq_zero_iff hw ψ.1).1 (LinearMap.mem_ker.1 ψ.2) c d p.reachable
  left_inv f := funext fun K => K.ind fun _ => rfl
  right_inv _ := rfl

/-- **As many ground states as classes.** -/
theorem finrank_ker_rkHamiltonian (hw : ∀ c d, 0 ≤ w c d) :
    Module.finrank ℝ (LinearMap.ker (toLin' (rkHamiltonian w)))
      = Nat.card (moveGraph w).ConnectedComponent := by
  classical
  rw [← (groundSpaceEquiv hw).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-! ### The uniform superposition of a class -/

/-- The configurations of the class `K`. -/
noncomputable def classFinset (w : C → C → ℝ) (K : (moveGraph w).ConnectedComponent) :
    Finset C := by
  classical exact univ.filter fun c => (moveGraph w).connectedComponentMk c = K

/-- **The uniform superposition** `|K|^(-1/2) ∑_(c ∈ K) |c⟩` of a class. -/
noncomputable def classState (w : C → C → ℝ) (K : (moveGraph w).ConnectedComponent) : C → ℝ :=
  fun c => if c ∈ classFinset w K then (√(classFinset w K).card)⁻¹ else 0

omit [DecidableEq C] in
theorem mem_classFinset {K : (moveGraph w).ConnectedComponent} {c : C} :
    c ∈ classFinset w K ↔ (moveGraph w).connectedComponentMk c = K := by
  classical
  simp [classFinset]

omit [DecidableEq C] in
theorem card_classFinset_pos (K : (moveGraph w).ConnectedComponent) :
    0 < (classFinset w K).card := by
  obtain ⟨c, rfl⟩ := K.exists_rep
  exact card_pos.2 ⟨c, mem_classFinset.2 rfl⟩

/-- The uniform superposition of a class is a ground state. -/
theorem rkHamiltonian_mulVec_classState (hw : ∀ c d, 0 ≤ w c d)
    (K : (moveGraph w).ConnectedComponent) : rkHamiltonian w *ᵥ classState w K = 0 := by
  rw [rkHamiltonian_mulVec_eq_zero_iff hw]
  intro c d h
  have h' : c ∈ classFinset w K ↔ d ∈ classFinset w K := by
    rw [mem_classFinset, mem_classFinset, SimpleGraph.ConnectedComponent.sound h]
  simp only [classState, h']

/-- **The correlations in the uniform superposition of a class are the averages over the class**,
for every function `f` of the configuration. -/
theorem classState_expectation (K : (moveGraph w).ConnectedComponent) (f : C → ℝ) :
    classState w K ⬝ᵥ diagonal f *ᵥ classState w K
      = (∑ c ∈ classFinset w K, f c) / (classFinset w K).card := by
  have hs : (√((classFinset w K).card : ℝ))⁻¹ * (√(classFinset w K).card)⁻¹
      = ((classFinset w K).card : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have h : ∀ c, classState w K c * (diagonal f *ᵥ classState w K) c
      = if c ∈ classFinset w K then f c * ((classFinset w K).card : ℝ)⁻¹ else 0 := by
    intro c
    rw [mulVec_diagonal, classState]
    split_ifs
    · rw [← hs]
      ring
    · rw [zero_mul]
  simp only [dotProduct, h, sum_ite_mem, univ_inter, div_eq_mul_inv, sum_mul]

/-- The uniform superpositions of different classes are orthonormal. -/
theorem classState_dotProduct (K K' : (moveGraph w).ConnectedComponent)
    [Decidable (K = K')] : classState w K ⬝ᵥ classState w K' = if K = K' then 1 else 0 := by
  split_ifs with h
  · subst h
    have h1 := classState_expectation (w := w) K 1
    rw [diagonal_one', one_mulVec] at h1
    rw [h1]
    simp only [Pi.one_apply, sum_const, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.2 (card_classFinset_pos K).ne')
  · refine sum_eq_zero fun c _ => ?_
    unfold classState
    split_ifs with h1 h2
    · exact absurd ((mem_classFinset.1 h1).symm.trans (mem_classFinset.1 h2)) h
    all_goals simp

/-! ### The Markov process -/

/-- For symmetric rates `-H` is the generator of the process with these rates. -/
theorem neg_rkHamiltonian_mulVec (hs : ∀ c d, w c d = w d c) (ψ : C → ℝ) :
    -(rkHamiltonian w *ᵥ ψ) = chainGenerator w ψ := by
  funext x
  have h : ∀ c d, w c d * ((ψ c - ψ d) * configDiff c d x)
      = (if c = x then w x d * (ψ x - ψ d) else 0)
        + (if d = x then w x c * (ψ x - ψ c) else 0) := by
    intro c d
    simp only [configDiff, Pi.sub_apply, Pi.single_apply, eq_comm (a := x)]
    by_cases h1 : c = x <;> by_cases h2 : d = x
    · simp [h1, h2]
    · subst h1
      simp [h2]
    · subst h2
      simp [h1, hs c d]
    · simp [h1, h2]
  have hr : ∑ d, w x d * (ψ x - ψ d) = -∑ d, w x d * (ψ d - ψ x) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun d _ => by ring
  simp only [Pi.neg_apply, rkHamiltonian_mulVec_apply, h, sum_add_distrib, sum_ite_irrel,
    sum_const_zero, sum_ite_eq', mem_univ, ite_true, chainGenerator]
  rw [hr]
  ring

private theorem rkHamiltonian_mulVec_one : rkHamiltonian w *ᵥ 1 = 0 := by
  funext x
  simp [rkHamiltonian_mulVec_apply]

private theorem rkHamiltonian_offDiag_nonpos (hw : ∀ c d, 0 ≤ w c d) {x y : C} (hxy : x ≠ y) :
    rkHamiltonian w x y ≤ 0 := by
  have h : rkHamiltonian w x y = (rkHamiltonian w *ᵥ Pi.single y 1) x := by
    rw [mulVec_single_one]
    rfl
  rw [h, rkHamiltonian_mulVec_apply]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (sum_nonpos fun c _ => sum_nonpos fun d _ => mul_nonpos_of_nonneg_of_nonpos (hw c d) ?_)
  simp only [configDiff, Pi.sub_apply, Pi.single_apply]
  by_cases h1 : x = c <;> by_cases h2 : x = d <;> by_cases h3 : c = y <;> by_cases h4 : d = y <;>
    simp_all

/-- **`e^(-tH)` is a stochastic matrix** for `t ≥ 0`: its entries are not negative, and its rows
and columns add up to one. -/
theorem exp_rkHamiltonian_mem_doublyStochastic (hw : ∀ c d, 0 ≤ w c d) {t : ℝ} (ht : 0 ≤ t) :
    exp (-t • rkHamiltonian w) ∈ doublyStochastic ℝ C := by
  have h1 : exp (-t • rkHamiltonian w) *ᵥ 1 = 1 :=
    exp_mulVec_eq_self_of_mulVec_eq_zero (by
      rw [smul_mulVec, rkHamiltonian_mulVec_one, smul_zero])
  have hsymm : (exp (-t • rkHamiltonian w))ᵀ = exp (-t • rkHamiltonian w) := by
    rw [← Matrix.exp_transpose, transpose_smul, (isSymm_rkHamiltonian w).eq]
  rw [mem_doublyStochastic]
  refine ⟨fun i j => exp_apply_nonneg_of_offDiag_nonneg (fun a b hab => ?_) i j, h1, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 ht) (rkHamiltonian_offDiag_nonpos hw hab)
  · rw [← hsymm, vecMul_transpose, h1]

open scoped Matrix.Norms.Operator in
/-- `u t = e^(-tH) u₀` solves the master equation `u' = L u` of the process. -/
theorem hasDerivWithinAt_exp_rkHamiltonian (hs : ∀ c d, w c d = w d c) (u₀ : C → ℝ) (t : ℝ)
    (i : C) :
    HasDerivWithinAt (fun s => (exp (-s • rkHamiltonian w) *ᵥ u₀) i)
      (chainGenerator w (exp (-t • rkHamiltonian w) *ᵥ u₀) i) (Set.Ici 0) t := by
  refine HasDerivAt.hasDerivWithinAt ?_
  have : NormedAlgebra ℚ (Matrix C C ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let f : Matrix C C ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (M *ᵥ u₀) i
      map_add' := fun M N => by simp [add_mulVec]
      map_smul' := fun a M => by simp [smul_mulVec] }
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-rkHamiltonian w) t)
  have h' := f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  simp only [smul_neg, ← neg_smul] at h'
  refine h'.congr_deriv ?_
  change ((-rkHamiltonian w * exp (-t • rkHamiltonian w)) *ᵥ u₀) i = _
  rw [← mulVec_mulVec, neg_mulVec, neg_rkHamiltonian_mulVec hs]

/-! ### One class by itself -/

/-- The rates between the configurations of the class `K`. -/
def classRates (w : C → C → ℝ) (K : (moveGraph w).ConnectedComponent) : K.supp → K.supp → ℝ :=
  fun c d => w c d

omit [Fintype C] [DecidableEq C] in
/-- The configurations of a class are connected among themselves. -/
theorem preconnected_moveGraph_classRates (K : (moveGraph w).ConnectedComponent) :
    (moveGraph (classRates w K)).Preconnected := by
  have h : moveGraph (classRates w K) = K.toSimpleGraph := by
    ext c d
    exact and_congr Subtype.coe_inj.not.symm Iff.rfl
  rw [h]
  exact K.connected_toSimpleGraph.preconnected

/-- **A class is a system of the same kind**: on the functions that vanish outside the class `K`
the Hamiltonian is that of the rates inside `K`, so `exists_gap_rkHamiltonian` holds in every
class with two or more configurations. -/
theorem rkHamiltonian_mulVec_of_vanishes (hw : ∀ c d, 0 ≤ w c d) (hs : ∀ c d, w c d = w d c)
    (K : (moveGraph w).ConnectedComponent) [Fintype K.supp] [DecidableEq K.supp] {ψ : C → ℝ}
    (hψ : ∀ c, c ∉ K.supp → ψ c = 0) :
    (∀ c : K.supp, (rkHamiltonian w *ᵥ ψ) c
        = (rkHamiltonian (classRates w K) *ᵥ fun d : K.supp => ψ d) c)
      ∧ ∀ c, c ∉ K.supp → (rkHamiltonian w *ᵥ ψ) c = 0 := by
  have hH : ∀ x, (rkHamiltonian w *ᵥ ψ) x = -∑ d, w x d * (ψ d - ψ x) := fun x => by
    rw [← chainGenerator, ← neg_rkHamiltonian_mulVec hs, Pi.neg_apply, neg_neg]
  -- a move with a positive rate stays in its class
  have hmove : ∀ x d, w x d ≠ 0 → (x ∈ K.supp ↔ d ∈ K.supp) := by
    intro x d h
    rcases eq_or_ne x d with rfl | hxd
    · exact Iff.rfl
    have hr : (moveGraph w).Reachable x d :=
      SimpleGraph.Adj.reachable ⟨hxd, Or.inl (lt_of_le_of_ne (hw x d) h.symm)⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.sound hr]
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · have h : (rkHamiltonian (classRates w K) *ᵥ fun d : K.supp => ψ d) c
        = -∑ d : K.supp, w c d * (ψ d - ψ c) := by
      have h' := congrFun (neg_rkHamiltonian_mulVec (w := classRates w K) (fun a b => hs a b)
        (fun d : K.supp => ψ d)) c
      rw [Pi.neg_apply, neg_eq_iff_eq_neg] at h'
      exact h'
    classical
    rw [hH, h, neg_inj, ← sum_subtype (univ.filter fun d => d ∈ K.supp)
      (fun d => by simp) fun d => w c d * (ψ d - ψ c)]
    refine (sum_filter_of_ne fun d _ hne => ?_).symm
    exact (hmove c d (left_ne_zero_of_mul hne)).1 c.2
  · rw [hH, neg_eq_zero]
    refine sum_eq_zero fun d _ => ?_
    by_cases h : w c d = 0
    · rw [h, zero_mul]
    · rw [hψ c hc, hψ d (mt (hmove c d h).2 hc), sub_self, mul_zero]

/-! ### The gap and the relaxation -/

private theorem exists_eigenvalue_gap (hw : ∀ c d, 0 ≤ w c d) [Nontrivial C]
    (hc : (moveGraph w).Preconnected) :
    ∃ γ : ℝ, 0 < γ ∧ (∃ ψ : C → ℝ, ψ ≠ 0 ∧ ∑ c, ψ c = 0 ∧ rkHamiltonian w *ᵥ ψ = γ • ψ)
      ∧ ∀ φ : C → ℝ, ∑ c, φ c = 0 → γ * (φ ⬝ᵥ φ) ≤ φ ⬝ᵥ rkHamiltonian w *ᵥ φ := by
  have hpsd := posSemidef_rkHamiltonian hw
  have hH : (rkHamiltonian w).IsHermitian := hpsd.1
  set b := hH.eigenvectorBasis with hb
  set ev := hH.eigenvalues with hev
  have heig : ∀ i, rkHamiltonian w *ᵥ ⇑(b i) = ev i • ⇑(b i) := fun i =>
    hH.mulVec_eigenvectorBasis i
  -- the eigenvectors of the eigenvalue zero are constant
  have hconst : ∀ i, ev i = 0 → ∀ c d, b i c = b i d := fun i hi c d =>
    (rkHamiltonian_mulVec_eq_zero_iff hw _).1 (by rw [heig, hi, zero_smul]) c d (hc c d)
  -- there is a positive eigenvalue
  have hpos : (univ.filter fun i => ev i ≠ 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have h0 : rkHamiltonian w = 0 := hH.eigenvalues_eq_zero_iff.1
      (funext fun i => not_not.1 (h (mem_univ i)))
    obtain ⟨c, d, hcd⟩ := exists_pair_ne C
    have h1 := (rkHamiltonian_mulVec_eq_zero_iff hw (Pi.single c 1)).1
      (by rw [h0, zero_mulVec]) c d (hc c d)
    simp [Pi.single_eq_of_ne hcd.symm] at h1
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image _ ev hpos
  have hne : ev i₀ ≠ 0 := (mem_filter.1 hi₀).2
  have hnn : ∀ i, 0 ≤ ev i := fun i => hpsd.eigenvalues_nonneg i
  -- eigenvectors of positive eigenvalues are orthogonal to the constants
  have hsum : ∀ i, ev i ≠ 0 → ∑ c, b i c = 0 := by
    intro i hi
    have h : (1 : C → ℝ) ⬝ᵥ rkHamiltonian w *ᵥ ⇑(b i) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_rkHamiltonian w).eq,
        rkHamiltonian_mulVec_one, zero_dotProduct]
    rw [heig, dotProduct_smul, one_dotProduct, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hi
  refine ⟨ev i₀, lt_of_le_of_ne (hnn i₀) hne.symm,
    ⟨b i₀, fun h => b.orthonormal.ne_zero i₀ (by ext c; exact congrFun h c), hsum i₀ hne,
      heig i₀⟩, fun φ hφ => ?_⟩
  -- expansion in the eigenbasis
  have hin : ∀ x y : C → ℝ, inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = x ⬝ᵥ y := fun x y => by
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have hpars : ∀ x y : C → ℝ, x ⬝ᵥ y = ∑ i, (x ⬝ᵥ ⇑(b i)) * (⇑(b i) ⬝ᵥ y) := fun x y => by
    rw [← hin, ← b.sum_inner_mul_inner]
    exact sum_congr rfl fun i _ => by rw [← hin, ← hin]
  have hH' : ∀ i, ⇑(b i) ⬝ᵥ rkHamiltonian w *ᵥ φ = ev i * (⇑(b i) ⬝ᵥ φ) := fun i => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_rkHamiltonian w).eq, heig,
      smul_dotProduct, smul_eq_mul]
  rw [hpars φ φ, hpars φ (_ *ᵥ φ), mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [hH', dotProduct_comm φ]
  by_cases hi : ev i = 0
  · have h0 : ⇑(b i) ⬝ᵥ φ = 0 := by
      obtain ⟨c₀⟩ := (inferInstance : Nonempty C)
      have : ∀ c, b i c * φ c = b i c₀ * φ c := fun c => by rw [hconst i hi c c₀]
      simp only [dotProduct, this, ← mul_sum, hφ, mul_zero]
    simp [h0]
  · have := hmin i (mem_filter.2 ⟨mem_univ _, hi⟩)
    nlinarith [mul_self_nonneg (⇑(b i) ⬝ᵥ φ)]

/-- **The lowest energy above zero is the rate of relaxation.** In a class (here: all
configurations are connected) there is a smallest energy `γ > 0` above the ground state. It is the
spectral gap of the Markov process; along every solution of its master equation the variance
decays at least like `e^(-2γt)`, and the solution `e^(-γt) ψ` of an eigenstate decays at exactly
this rate. -/
theorem exists_gap_rkHamiltonian (hw : ∀ c d, 0 ≤ w c d) (hs : ∀ c d, w c d = w d c)
    [Nontrivial C] (hc : (moveGraph w).Preconnected) :
    ∃ γ : ℝ, 0 < γ
      ∧ spectralGap w (fun _ => (Fintype.card C : ℝ)⁻¹) = γ
      ∧ (∃ ψ : C → ℝ, ψ ≠ 0 ∧ ∑ c, ψ c = 0 ∧ rkHamiltonian w *ᵥ ψ = γ • ψ
          ∧ ∀ (t : ℝ) (i : C), HasDerivAt (fun s => Real.exp (-γ * s) * ψ i)
              (chainGenerator w (fun c => Real.exp (-γ * t) * ψ c) i) t)
      ∧ ∀ u : ℝ → C → ℝ, (∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => u s i)
            (chainGenerator w (u t) i) (Set.Ici 0) t) →
          ∀ t, 0 ≤ t → weightedVariance (fun _ => (Fintype.card C : ℝ)⁻¹) (u t)
            ≤ Real.exp (-2 * γ * t)
              * weightedVariance (fun _ => (Fintype.card C : ℝ)⁻¹) (u 0) := by
  obtain ⟨γ, hγ, ⟨ψ, hψ0, hψs, hψ⟩, hgap⟩ := exists_eigenvalue_gap hw hc
  set π : C → ℝ := fun _ => (Fintype.card C : ℝ)⁻¹ with hπ
  have hN : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  have hπ0 : ∀ i, 0 ≤ π i := fun _ => by positivity
  have h1 : ∑ i, π i = 1 := by
    rw [hπ, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']
  have hD : ∀ f : C → ℝ, chainDirichletForm w π f
      = (Fintype.card C : ℝ)⁻¹ * (f ⬝ᵥ rkHamiltonian w *ᵥ f) := fun f => by
    have h : ∀ i j, π i * w i j * (f j - f i) ^ 2
        = (Fintype.card C : ℝ)⁻¹ * (w i j * (f i - f j) ^ 2) := fun i j => by
      rw [hπ]
      ring
    simp only [chainDirichletForm, dotProduct_rkHamiltonian, h, ← mul_sum]
    ring
  have hmean : ∀ f : C → ℝ, ∑ c, (f c - weightedMean π f) = 0 := fun f => by
    have h : weightedMean π f = (Fintype.card C : ℝ)⁻¹ * ∑ c, f c := by
      rw [weightedMean, mul_sum]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h, ← mul_assoc,
      mul_inv_cancel₀ hN.ne', one_mul, sub_self]
  have hV : ∀ f : C → ℝ, weightedVariance π f
      = (Fintype.card C : ℝ)⁻¹ * ((fun c => f c - weightedMean π f)
          ⬝ᵥ fun c => f c - weightedMean π f) := fun f => by
    simp only [weightedVariance, dotProduct, ← sq, hπ, ← mul_sum]
  have hpoin : ∀ f : C → ℝ, γ * weightedVariance π f ≤ chainDirichletForm w π f := by
    intro f
    set g : C → ℝ := fun c => f c - weightedMean π f with hg
    have hfg : f ⬝ᵥ rkHamiltonian w *ᵥ f = g ⬝ᵥ rkHamiltonian w *ᵥ g := by
      have : ∀ a b : C, g a - g b = f a - f b := fun a b => by
        rw [hg]
        ring
      simp only [dotProduct_rkHamiltonian, this]
    rw [hV, hD, hfg, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hgap g (hmean f)) (by positivity)
  have hψm : weightedMean π ψ = 0 := by
    rw [weightedMean, ← mul_sum, hψs, mul_zero]
  have hψψ : 0 < ψ ⬝ᵥ ψ := by
    obtain ⟨c, hc'⟩ := Function.ne_iff.1 hψ0
    exact sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨c, mem_univ _, mul_self_pos.2 hc'⟩
  have hψV : weightedVariance π ψ = (Fintype.card C : ℝ)⁻¹ * (ψ ⬝ᵥ ψ) := by
    rw [hV]
    simp only [hψm, sub_zero]
  have hψpos : 0 < weightedVariance π ψ := by
    rw [hψV]
    positivity
  refine ⟨γ, hγ, le_antisymm ?_ (le_spectralGap hpoin ⟨ψ, hψpos⟩), ⟨ψ, hψ0, hψs, hψ,
    fun t i => ?_⟩, fun u hu t ht => ?_⟩
  · refine (spectralGap_le_div hπ0 (fun i j _ => hw i j) hψpos).trans_eq ?_
    rw [div_eq_iff hψpos.ne', hD, hψ, dotProduct_smul, smul_eq_mul, hψV]
    ring
  · have h : chainGenerator w (fun c => Real.exp (-γ * t) * ψ c) i
        = Real.exp (-γ * t) * -(γ * ψ i) := by
      have hsm : (fun c => Real.exp (-γ * t) * ψ c) = Real.exp (-γ * t) • ψ := rfl
      rw [← neg_rkHamiltonian_mulVec hs, Pi.neg_apply, hsm, mulVec_smul, hψ]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    refine ((((hasDerivAt_id t).const_mul (-γ)).exp).mul_const (ψ i)).congr_deriv ?_
    simp only [id_eq]
    ring
  · exact weightedVariance_le_exp (fun i j => by rw [hπ, hs]) hu h1 hpoin ht

/-! ### Reversible processes -/

/-- **The Hamiltonian of a reversible process**, `H = -Π^(1/2) L Π^(-1/2)`, where
`L f i = ∑ j, r i j (f j - f i)`. -/
noncomputable def reversibleHamiltonian (r : C → C → ℝ) (π : C → ℝ) : Matrix C C ℝ :=
  Matrix.of fun i j => -(√(π i) * chainGenerator r (Pi.single j 1) i) / √(π j)

variable {r : C → C → ℝ} {π : C → ℝ}

/-- `H ψ = -√π L (ψ / √π)`. -/
theorem reversibleHamiltonian_mulVec_apply (ψ : C → ℝ) (i : C) :
    (reversibleHamiltonian r π *ᵥ ψ) i
      = -(√(π i) * chainGenerator r (fun j => ψ j / √(π j)) i) := by
  have hlin : chainGenerator r (fun j => ψ j / √(π j)) i
      = ∑ j, ψ j / √(π j) * chainGenerator r (Pi.single j 1) i := by
    have h : ∀ k, ψ k / √(π k) - ψ i / √(π i)
        = ∑ j, ψ j / √(π j) * ((Pi.single j 1 : C → ℝ) k - (Pi.single j 1 : C → ℝ) i) := by
      intro k
      simp only [mul_sub, sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
        sum_ite_eq, mem_univ, ite_true]
    simp only [chainGenerator, h, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [hlin, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [reversibleHamiltonian, of_apply]
  ring

variable (hrev : ∀ i j, π i * r i j = π j * r j i) (hπ : ∀ i, 0 < π i)
include hπ

/-- `⟨ψ, H ψ⟩` is the Dirichlet form of `ψ / √π`. -/
theorem dotProduct_reversibleHamiltonian (hrev : ∀ i j, π i * r i j = π j * r j i)
    (ψ : C → ℝ) :
    ψ ⬝ᵥ reversibleHamiltonian r π *ᵥ ψ = chainDirichletForm r π (fun j => ψ j / √(π j)) := by
  set f : C → ℝ := fun j => ψ j / √(π j) with hf
  have h : ∀ i, ψ i * (reversibleHamiltonian r π *ᵥ ψ) i = -(π i * f i * chainGenerator r f i) := by
    intro i
    have hs : √(π i) ≠ 0 := (Real.sqrt_pos.2 (hπ i)).ne'
    have hψ : ψ i = f i * √(π i) := by rw [hf, div_mul_cancel₀ _ hs]
    have hss : √(π i) * √(π i) = π i := Real.mul_self_sqrt (hπ i).le
    rw [reversibleHamiltonian_mulVec_apply, ← hf, hψ]
    linear_combination (-(f i * chainGenerator r f i)) * hss
  simp only [dotProduct, h, sum_neg_distrib, sum_mul_chainGenerator_self hrev, neg_neg]

include hrev

/-- **The Hamiltonian of a reversible process is symmetric.** -/
theorem isSymm_reversibleHamiltonian : (reversibleHamiltonian r π).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  rcases eq_or_ne i j with rfl | h
  · rfl
  have hoff : ∀ a b : C, a ≠ b → chainGenerator r (Pi.single b 1) a = r a b := fun a b hab => by
    simp only [chainGenerator, Pi.single_eq_of_ne hab, sub_zero, Pi.single_apply, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [reversibleHamiltonian, of_apply, hoff i j h, hoff j i h.symm]
  have si : √(π i) ≠ 0 := (Real.sqrt_pos.2 (hπ i)).ne'
  have sj : √(π j) ≠ 0 := (Real.sqrt_pos.2 (hπ j)).ne'
  have hi : √(π i) * √(π i) = π i := Real.mul_self_sqrt (hπ i).le
  have hj : √(π j) * √(π j) = π j := Real.mul_self_sqrt (hπ j).le
  rw [div_eq_div_iff si sj]
  linear_combination -(r j i) * hj + (r i j) * hi + hrev i j

/-- **`H ≥ 0`.** -/
theorem posSemidef_reversibleHamiltonian (hr : ∀ i j, i ≠ j → 0 ≤ r i j) :
    (reversibleHamiltonian r π).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun ψ => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_reversibleHamiltonian hrev hπ
  · rw [star_trivial, dotProduct_reversibleHamiltonian hπ hrev]
    exact chainDirichletForm_nonneg (fun i => (hπ i).le) hr _

omit hrev in
/-- **`√π` is a ground state.** -/
theorem reversibleHamiltonian_mulVec_sqrt :
    reversibleHamiltonian r π *ᵥ (fun i => √(π i)) = 0 := by
  funext i
  have h : (fun j => √(π j) / √(π j)) = fun _ => (1 : ℝ) :=
    funext fun j => div_self (Real.sqrt_pos.2 (hπ j)).ne'
  rw [reversibleHamiltonian_mulVec_apply, h]
  simp [chainGenerator]

/-- **The ground states of a reversible process**: `ψ / √π` is constant on every class. -/
theorem reversibleHamiltonian_mulVec_eq_zero_iff (hr : ∀ i j, i ≠ j → 0 ≤ r i j) (ψ : C → ℝ) :
    reversibleHamiltonian r π *ᵥ ψ = 0
      ↔ ∀ i j, i ≠ j → 0 < r i j → ψ i / √(π i) = ψ j / √(π j) := by
  set f : C → ℝ := fun j => ψ j / √(π j) with hf
  change _ ↔ ∀ i j, i ≠ j → 0 < r i j → f i = f j
  constructor
  · intro h i j hij hrij
    have h0 := dotProduct_reversibleHamiltonian hπ hrev ψ
    rw [h, dotProduct_zero, ← hf, chainDirichletForm] at h0
    have hn : ∀ a b : C, 0 ≤ π a * r a b * (f b - f a) ^ 2 := fun a b => by
      rcases eq_or_ne a b with rfl | hab
      · simp
      · exact mul_nonneg (mul_nonneg (hπ a).le (hr a b hab)) (sq_nonneg _)
    have h1 : ∑ a, ∑ b, π a * r a b * (f b - f a) ^ 2 = 0 := by linarith
    rw [sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => hn a b] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun b _ => hn i b).1 (h1 i (mem_univ _)) j (mem_univ _)
    exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h2).resolve_left (mul_pos (hπ i) hrij).ne'))).symm
  · intro h
    funext i
    have h0 : chainGenerator r f i = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rcases eq_or_ne i j with rfl | hij
      · rw [sub_self, mul_zero]
      rcases (hr i j hij).eq_or_lt with e | e
      · rw [← e, zero_mul]
      · rw [h i j hij e, sub_self, mul_zero]
    rw [reversibleHamiltonian_mulVec_apply, ← hf, h0, mul_zero, neg_zero, Pi.zero_apply]

omit hrev hπ in
/-- **Symmetric rates** have uniform stationary weights, and the Hamiltonian of the process is that
of Rokhsar and Kivelson. -/
theorem reversibleHamiltonian_of_symm (hs : ∀ c d, w c d = w d c) {p : ℝ} (hp : 0 < p) :
    reversibleHamiltonian w (fun _ => p) = rkHamiltonian w := by
  refine ext_of_mulVec_single fun j => funext fun i => ?_
  have h : ∀ x : C → ℝ, (reversibleHamiltonian w (fun _ => p) *ᵥ x) i
      = (rkHamiltonian w *ᵥ x) i := by
    intro x
    have hsp : √p ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    have hx : (fun k => x k / √p) = (√p)⁻¹ • x :=
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [reversibleHamiltonian_mulVec_apply, hx, ← neg_rkHamiltonian_mulVec hs, Pi.neg_apply,
      mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_neg, neg_neg, mul_inv_cancel_left₀ hsp]
  exact h _

end PhysicsMath.CondensedMatter.ValenceBonds
