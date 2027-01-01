module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Sequences
public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.Chain
public import PhysicsMath.Mathematics.PositivePowers
public import PhysicsMath.StatisticalMechanics.IsingModel.Ferromagnet

/-!
# Griffiths' second inequality for the ground state of the chain

For couplings `J_j ≥ 0` and fields `h_j > 0` every correlation `⟨σᶻ_A⟩` in the ground state of the
chain increases with every coupling `J_j`. The matrix `e^(τB/2) e^(τ h σˣ) e^(τB/2)`, with `B` the
bond term, is the transfer matrix of a ferromagnetic Ising model on the sites times the time steps;
Griffiths' inequality holds for that model, for its limit of many time steps, which is the
expectation value in the positive eigenvector of the matrix, and for the limit `τ → 0`, in which
this eigenvector becomes the ground state.

## Physical assumptions
Those of `Chain`, with ferromagnetic couplings `J_j ≥ 0` and fields `h_j > 0`.

## Main definitions
- `isingStep J h τ`: the matrix of a time step `τ`

## Main results
- `correlation_chain_mono`: `⟨σᶻ_A⟩` increases with the couplings

## References
- M. Suzuki, *Relationship between d-dimensional quantal spin systems and (d+1)-dimensional Ising
  systems*, Prog. Theor. Phys. **46**, 1337 (1971)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset Real Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PerronFrobenius
open PhysicsMath.StatisticalMechanics PhysicsMath.StatisticalMechanics.IsingModel
open PhysicsMath.CondensedMatter.TopologicalChains
open scoped Topology

variable {N : ℕ} [NeZero N] {J J' h : Fin N → ℝ} {τ : ℝ}

/-- The factor of the spin `j` in the matrix element of `e^(τ h σˣ)`. -/
noncomputable def flipWeight (a : ℝ) (S U : Finset (Fin N)) (j : Fin N) : ℝ :=
  if (j ∈ S ↔ j ∈ U) then cosh a else sinh a

/-- The matrix `e^(τB/2) e^(τ ∑ h σˣ) e^(τB/2)` of a time step, `B` being the bond term. -/
noncomputable def isingStep (J h : Fin N → ℝ) (τ : ℝ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℝ :=
  Matrix.of fun S U => exp (-(τ / 2) * bondEnergy J S) * (∏ j, flipWeight (τ * h j) S U j)
    * exp (-(τ / 2) * bondEnergy J U)

omit [NeZero N] in
private theorem flipWeight_comm (a : ℝ) (S U : Finset (Fin N)) (j : Fin N) :
    flipWeight a S U j = flipWeight a U S j := by
  simp only [flipWeight, Iff.comm]

theorem isSymm_isingStep (J h : Fin N → ℝ) (τ : ℝ) : (isingStep J h τ).IsSymm := by
  refine IsSymm.ext fun S U => ?_
  simp only [isingStep, of_apply, flipWeight_comm _ U S]
  ring

theorem isingStep_pos (hh : ∀ j, 0 < h j) (hτ : 0 < τ) (S U : Finset (Fin N)) :
    0 < isingStep J h τ S U := by
  refine mul_pos (mul_pos (exp_pos _) (prod_pos fun j _ => ?_)) (exp_pos _)
  unfold flipWeight
  split_ifs
  exacts [cosh_pos _, sinh_pos_iff.mpr (mul_pos hτ (hh j))]

/-- The matrix of a time step has a normalized positive eigenvector. -/
theorem exists_isingStep_eigenvector (J : Fin N → ℝ) (hh : ∀ j, 0 < h j) (hτ : 0 < τ) :
    ∃ (μ : ℝ) (v : Finset (Fin N) → ℝ), (∀ S, 0 < v S) ∧ v ⬝ᵥ v = 1
      ∧ isingStep J h τ *ᵥ v = μ • v := by
  have hIrr : IsIrreducibleMetzler (isingStep J h τ) := by
    refine ⟨fun x y _ => (isingStep_pos hh hτ x y).le, fun x y => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      exact .refl
    · exact .single ⟨hxy, isingStep_pos hh hτ x y⟩
  obtain ⟨v, hv, h1⟩ := exists_pos_eigenvector hIrr
  have hvv : 0 < v ⬝ᵥ v := sum_pos (fun x _ => mul_pos (hv x) (hv x)) univ_nonempty
  refine ⟨perronRoot (isingStep J h τ), (√(v ⬝ᵥ v))⁻¹ • v, fun S => ?_, ?_, ?_⟩
  · exact mul_pos (inv_pos.mpr (sqrt_pos.mpr hvv)) (hv S)
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      mul_self_sqrt hvv.le, inv_mul_cancel₀ hvv.ne']
  · rw [mulVec_smul, h1, smul_comm]

/-! ### The ferromagnet on sites times time steps -/

/-- The couplings of the ferromagnet: `τ J_j` between neighbouring sites at equal times and
`-log (tanh (τ h_j)) / 2` between neighbouring times. -/
private noncomputable def latticeCoupling (J h : Fin N → ℝ) (τ : ℝ) (M : ℕ) [NeZero M]
    (x y : Fin N × Fin M) : ℝ :=
  (if y = (x.1 + 1, x.2) then τ * J x.1 else 0)
    + (if y = (x.1, x.2 + 1) then -log (tanh (τ * h x.1)) / 2 else 0)

private theorem tanh_coupling_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ -log (tanh a) / 2 := by
  have h1 : 0 < tanh a := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr ha) (cosh_pos a)
  have h2 := log_nonpos h1.le (tanh_lt_one a).le
  linarith

/-- `cosh a` and `sinh a` as one exponential of the product of the two spins. -/
private theorem cosh_sinh_eq {a : ℝ} (ha : 0 < a) {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) :
    (if s = t then cosh a else sinh a)
      = √(cosh a * sinh a) * exp (-log (tanh a) / 2 * (s * t)) := by
  have hc := cosh_pos a
  have hsh := sinh_pos_iff.mpr ha
  have ht0 : 0 < tanh a := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos hsh hc
  have hexp : exp (-log (tanh a) / 2) = (√(tanh a))⁻¹ := by
    rw [neg_div, exp_neg, ← log_sqrt ht0.le, exp_log (sqrt_pos.mpr ht0)]
  have h1 : √(cosh a * sinh a) * (√(tanh a))⁻¹ = cosh a := by
    rw [← sqrt_inv, ← sqrt_mul (mul_pos hc hsh).le, tanh_eq_sinh_div_cosh, inv_div,
      show cosh a * sinh a * (cosh a / sinh a) = cosh a ^ 2 by
        have := hsh.ne'
        field_simp,
      sqrt_sq hc.le]
  have h2 : √(cosh a * sinh a) * √(tanh a) = sinh a := by
    rw [← sqrt_mul (mul_pos hc hsh).le, tanh_eq_sinh_div_cosh,
      show cosh a * sinh a * (sinh a / cosh a) = sinh a ^ 2 by
        have := hc.ne'
        field_simp,
      sqrt_sq hsh.le]
  have h3 : (-1 : ℝ) ≠ 1 := by norm_num
  have hexp' : exp (-(-log (tanh a) / 2)) = √(tanh a) := by
    rw [exp_neg, hexp, inv_inv]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp only [ite_true, ite_eq_right h3, ite_eq_right h3.symm, mul_one,
      mul_neg, neg_neg, hexp, hexp', h1, h2]

omit [NeZero N] in
private theorem flipWeight_eq {a : ℝ} (ha : 0 < a) (S U : Finset (Fin N)) (j : Fin N) :
    flipWeight a S U j
      = √(cosh a * sinh a) * exp (-log (tanh a) / 2 * (rowSpin S j * rowSpin U j)) := by
  have hs : ∀ T : Finset (Fin N), rowSpin T j = 1 ∨ rowSpin T j = -1 := fun T => by
    unfold rowSpin
    split_ifs <;> simp
  rw [← cosh_sinh_eq ha (hs S) (hs U), flipWeight]
  have h3 : (-1 : ℝ) ≠ 1 := by norm_num
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  unfold rowSpin
  by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ U <;> simp [h1, h2, h3, h3.symm]

/-- The correlation of the ferromagnet at time zero is a weighted trace of the time step. -/
private theorem correlation_lattice (J : Fin N → ℝ) (hh : ∀ j, 0 < h j) (hτ : 0 < τ) (M : ℕ)
    [NeZero M] (A : Finset (Fin N)) :
    correlation (latticeCoupling J h τ M) (fun _ => 0) 1 (A ×ˢ {0})
      = (∑ S, (∏ j ∈ A, rowSpin S j) * (isingStep J h τ ^ M) S S)
        / ∑ S, (isingStep J h τ ^ M) S S := by
  set e : (Fin M → Finset (Fin N)) ≃ (Fin N × Fin M → ℤˣ) :=
    (Equiv.piCongrRight fun _ => rowEquiv N).trans
      ((Equiv.piComm fun _ _ => ℤˣ).trans (Equiv.curry (Fin N) (Fin M) ℤˣ).symm) with he
  have hsign : ∀ c j t, signValue (e c (j, t)) = rowSpin (c t) j :=
    fun c j t => signValue_rowEquiv (c t) j
  set C : ℝ := (∏ j, √(cosh (τ * h j) * sinh (τ * h j))) ^ M with hC
  have hC0 : 0 < C := by
    refine pow_pos (prod_pos fun j _ => sqrt_pos.mpr (mul_pos (cosh_pos _) ?_)) _
    exact sinh_pos_iff.mpr (mul_pos hτ (hh j))
  have hweight : ∀ c : Fin M → Finset (Fin N),
      ∏ t, isingStep J h τ (c t) (c (t + 1))
        = C * exp (-1 * ferromagnetEnergy (latticeCoupling J h τ M) (fun _ => 0) (e c)) := by
    intro c
    set B : Fin M → ℝ := fun t => -(τ / 2) * bondEnergy J (c t) with hB
    set K : Fin M → ℝ := fun t => ∑ j, -log (tanh (τ * h j)) / 2
      * (rowSpin (c t) j * rowSpin (c (t + 1)) j) with hK
    have hstep : ∀ t, isingStep J h τ (c t) (c (t + 1))
        = (∏ j, √(cosh (τ * h j) * sinh (τ * h j))) * exp (B t + K t + B (t + 1)) := by
      intro t
      rw [isingStep, of_apply,
        prod_congr rfl fun j _ => flipWeight_eq (mul_pos hτ (hh j)) (c t) (c (t + 1)) j,
        prod_mul_distrib, ← exp_sum, exp_add, exp_add]
      simp only [hB, hK]
      ring
    have hE : -1 * ferromagnetEnergy (latticeCoupling J h τ M) (fun _ => 0) (e c)
        = ∑ t, (B t + K t + B (t + 1)) := by
      have hshift : ∑ t, B (t + 1) = ∑ t, B t := Equiv.sum_comp (Equiv.addRight (1 : Fin M)) B
      have h1 : ∀ t, B t + B t = ∑ j, τ * J j * (rowSpin (c t) j * rowSpin (c t) (j + 1)) := by
        intro t
        simp only [hB, bondEnergy]
        rw [show -(τ / 2) * -∑ j, J j * (rowSpin (c t) j * rowSpin (c t) (j + 1))
            + -(τ / 2) * -∑ j, J j * (rowSpin (c t) j * rowSpin (c t) (j + 1))
          = τ * ∑ j, J j * (rowSpin (c t) j * rowSpin (c t) (j + 1)) by ring, mul_sum]
        exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      rw [sum_add_distrib, sum_add_distrib, hshift, add_right_comm, ← sum_add_distrib]
      simp only [h1, hK]
      simp only [ferromagnetEnergy, zero_mul, sum_const_zero, sub_zero, neg_one_mul, neg_neg,
        latticeCoupling, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
        Finset.mem_univ, ite_true, hsign]
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    rw [prod_congr rfl fun t _ => hstep t, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, ← exp_sum, hE]
  have hchar : ∀ c, signValue (setChar (A ×ˢ {0}) (e c)) = ∏ j ∈ A, rowSpin (c 0) j := by
    intro c
    rw [setChar_apply, map_prod, prod_product]
    simp only [prod_singleton, hsign]
  have hsum : ∀ f : Finset (Fin N) → ℝ,
      ∑ σ, exp (-1 * ferromagnetEnergy (latticeCoupling J h τ M) (fun _ => 0) σ)
          * f ((e.symm σ) 0)
        = C⁻¹ * ∑ S, f S * (isingStep J h τ ^ M) S S := by
    intro f
    rw [← sum_cycles_weighted, mul_sum, ← e.sum_comp]
    refine sum_congr rfl fun c _ => ?_
    rw [e.symm_apply_apply, hweight]
    have := hC0.ne'
    field_simp
  have hnum : ∑ σ, exp (-1 * ferromagnetEnergy (latticeCoupling J h τ M) (fun _ => 0) σ)
        * signValue (setChar (A ×ˢ {0}) σ)
      = C⁻¹ * ∑ S, (∏ j ∈ A, rowSpin S j) * (isingStep J h τ ^ M) S S := by
    rw [← hsum fun S => ∏ j ∈ A, rowSpin S j]
    refine sum_congr rfl fun σ _ => ?_
    conv_lhs => enter [2]; rw [← e.apply_symm_apply σ, hchar]
  have hden : ∑ σ, exp (-1 * ferromagnetEnergy (latticeCoupling J h τ M) (fun _ => 0) σ)
      = C⁻¹ * ∑ S, (isingStep J h τ ^ M) S S := by
    have := hsum fun _ => 1
    simpa only [mul_one, one_mul] using this
  simp only [correlation, Canonical.canonical, Canonical.partitionFunction, div_mul_eq_mul_div,
    ← sum_div]
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hC0.ne')]

/-- The expectation value in the positive eigenvector of a time step increases with the
couplings. -/
private theorem expect_isingStep_mono (hJ : ∀ j, 0 ≤ J j) (hJJ : ∀ j, J j ≤ J' j)
    (hh : ∀ j, 0 < h j) (hτ : 0 < τ) {μ μ' : ℝ} {v v' : Finset (Fin N) → ℝ}
    (hv : ∀ S, 0 < v S) (hTv : isingStep J h τ *ᵥ v = μ • v) (hv' : ∀ S, 0 < v' S)
    (hTv' : isingStep J' h τ *ᵥ v' = μ' • v') (A : Finset (Fin N)) :
    diagonalExpect v (fun S => ∏ j ∈ A, rowSpin S j)
      ≤ diagonalExpect v' (fun S => ∏ j ∈ A, rowSpin S j) := by
  have h1 := tendsto_weighted_trace_pow (isSymm_isingStep J h τ) (isingStep_pos hh hτ) hv hTv
    (fun S => ∏ j ∈ A, rowSpin S j)
  have h2 := tendsto_weighted_trace_pow (isSymm_isingStep J' h τ) (isingStep_pos hh hτ) hv' hTv'
    (fun S => ∏ j ∈ A, rowSpin S j)
  refine le_of_tendsto_of_tendsto h1 h2 (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have : NeZero (2 * n) := ⟨by omega⟩
  dsimp only
  rw [← correlation_lattice J hh hτ, ← correlation_lattice J' hh hτ]
  have hK : ∀ x : Fin N, 0 ≤ -log (tanh (τ * h x)) / 2 :=
    fun x => tanh_coupling_nonneg (mul_pos hτ (hh x))
  have hite : ∀ (p : Prop) [Decidable p] (a : ℝ), 0 ≤ a → 0 ≤ if p then a else 0 := by
    intro p _ a ha
    split_ifs
    exacts [ha, le_rfl]
  refine correlation_mono (fun x y => ?_) (fun _ => le_rfl) zero_le_one (fun x y => ?_)
    (fun _ => le_rfl) _
  · exact add_nonneg (hite _ _ (mul_nonneg hτ.le (hJ _))) (hite _ _ (hK _))
  · refine add_le_add ?_ le_rfl
    split_ifs
    exacts [mul_le_mul_of_nonneg_left (hJJ _) hτ.le, le_rfl]

/-! ### The limit of small time steps -/

omit [NeZero N] in
private theorem prod_flipWeight_zero (S U : Finset (Fin N)) (s : Finset (Fin N))
    (hs : ∀ j, j ∉ s → (j ∈ S ↔ j ∈ U)) :
    ∏ j ∈ s, flipWeight 0 S U j = if S = U then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun j _ => by simp [flipWeight, h]
  · obtain ⟨j, hj⟩ : ∃ j, ¬(j ∈ S ↔ j ∈ U) := by
      by_contra hc
      exact h (Finset.ext fun j => by_contra fun hj => hc ⟨j, hj⟩)
    have hjs : j ∈ s := by_contra fun h' => hj (hs j h')
    exact prod_eq_zero hjs (by simp [flipWeight, hj])

/-- The derivative of the time step at `τ = 0` is minus the Hamiltonian. -/
private theorem hasDerivAt_isingStep (J h : Fin N → ℝ) (S U : Finset (Fin N)) :
    HasDerivAt (fun τ => isingStep J h τ S U) (-chainHamiltonian J h S U) 0 := by
  have hexp : ∀ T : Finset (Fin N), HasDerivAt (fun τ => exp (-(τ / 2) * bondEnergy J T))
      (-(bondEnergy J T) / 2) 0 := fun T => by
    have := (((hasDerivAt_id (0 : ℝ)).div_const 2).neg.mul_const (bondEnergy J T)).exp
    simp only [id_eq, Pi.neg_apply, zero_div, neg_zero, zero_mul, exp_zero, one_mul] at this
    exact this.congr_deriv (by ring)
  have hw : ∀ j, HasDerivAt (fun τ => flipWeight (τ * h j) S U j)
      (if (j ∈ S ↔ j ∈ U) then 0 else h j) 0 := by
    intro j
    have h0 : HasDerivAt (fun τ => τ * h j) (h j) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (h j)
    unfold flipWeight
    split_ifs
    · simpa using h0.cosh
    · simpa using h0.sinh
  have hprod := HasDerivAt.fun_finsetProd (u := univ) fun j _ => hw j
  have hflip : ∀ j : Fin N,
      (∏ i ∈ univ.erase j, flipWeight (0 * h i) S U i) * (if (j ∈ S ↔ j ∈ U) then 0 else h j)
        = if U = flipSite j S then h j else 0 := by
    intro j
    simp only [zero_mul]
    have hmem : ∀ i, i ∈ flipSite j S ↔ if i = j then j ∉ S else i ∈ S :=
      fun i => mem_flipSite i j S
    by_cases hj : (j ∈ S ↔ j ∈ U)
    · rw [ite_eq_left hj, mul_zero, ite_eq_right]
      intro h1
      have := hmem j
      rw [← h1, ite_eq_left rfl] at this
      tauto
    · rw [ite_eq_right hj]
      by_cases h1 : U = flipSite j S
      · rw [ite_eq_left h1, prod_eq_one, one_mul]
        intro i hi
        have h2 : (i ∈ S ↔ i ∈ U) := by
          rw [h1, hmem, ite_eq_right (Finset.ne_of_mem_erase hi)]
        rw [flipWeight, ite_eq_left h2, cosh_zero]
      · rw [ite_eq_right h1]
        obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ U ↔ i ∈ flipSite j S) := by
          by_contra hc
          exact h1 (Finset.ext fun i => by_contra fun hi => hc ⟨i, hi⟩)
        rw [hmem] at hi
        have hij : i ≠ j := by
          intro e
          rw [e, ite_eq_left rfl] at hi
          tauto
        rw [ite_eq_right hij] at hi
        rw [prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩), zero_mul]
        rw [flipWeight, ite_eq_right (fun h3 => hi h3.symm), sinh_zero]
  have h := ((hexp S).mul hprod).mul (hexp U)
  refine h.congr_deriv ?_
  simp only [smul_eq_mul]
  rw [sum_congr rfl fun j _ => hflip j]
  simp only [Pi.mul_apply, zero_div, zero_mul, neg_zero, exp_zero, one_mul, mul_one]
  have h0 : ∏ j, flipWeight 0 S U j = if S = U then 1 else 0 :=
    prod_flipWeight_zero S U univ fun j hj => (hj (Finset.mem_univ j)).elim
  rw [h0, chainHamiltonian, Matrix.sub_apply, of_apply, neg_sub]
  by_cases hSU : S = U
  · subst hSU
    rw [diagonal_apply_eq, ite_eq_left rfl]
    ring
  · rw [diagonal_apply_ne _ hSU, ite_eq_right hSU]
    ring

/-- The positive eigenvectors of the time steps tend to the ground state. -/
private theorem tendsto_expect_isingStep (hh : ∀ j, 0 < h j) {φ : Finset (Fin N) → ℝ}
    (hφ : IsChainGroundState J h φ) (f : Finset (Fin N) → ℝ) {τ μ : ℕ → ℝ}
    {v : ℕ → Finset (Fin N) → ℝ} (hτ : ∀ n, 0 < τ n) (hτ0 : Tendsto τ atTop (𝓝 0))
    (hv : ∀ n S, 0 < v n S) (hvv : ∀ n, v n ⬝ᵥ v n = 1)
    (hTv : ∀ n, isingStep J h (τ n) *ᵥ v n = μ n • v n) :
    Tendsto (fun n => diagonalExpect (v n) f) atTop (𝓝 (diagonalExpect φ f)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hsum : ∀ n, ∑ S, v n S ^ 2 = 1 := fun n => by
    simpa only [dotProduct, ← sq] using hvv n
  have hbox : ∀ n, v n ∈ Set.pi Set.univ fun _ : Finset (Fin N) => Set.Icc (0 : ℝ) 1 := by
    intro n S _
    refine ⟨(hv n S).le, ?_⟩
    have h1 : v n S ^ 2 ≤ 1 := by
      rw [← hsum n]
      exact single_le_sum (f := fun S => v n S ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ S)
    nlinarith [hv n S]
  obtain ⟨w, hw, ms, hms, hlim⟩ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq fun n => hbox (ns n)
  refine ⟨ms, ?_⟩
  set k := fun n => ns (ms n) with hk
  have hk' : Tendsto k atTop atTop := hns.comp hms.tendsto_atTop
  have hvlim : ∀ S, Tendsto (fun n => v (k n) S) atTop (𝓝 (w S)) := fun S =>
    tendsto_pi_nhds.mp hlim S
  have hww : ∑ S, w S ^ 2 = 1 :=
    tendsto_nhds_unique (tendsto_finsetSum _ fun S _ => (hvlim S).pow 2)
      (by simp only [hsum, tendsto_const_nhds])
  have hτk : Tendsto (fun n => τ (k n)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ0.comp hk', Eventually.of_forall fun n => (hτ _).ne'⟩
  have hD : ∀ S U, Tendsto (fun n => (τ (k n))⁻¹
        * (isingStep J h (τ (k n)) S U - if S = U then 1 else 0)) atTop
      (𝓝 (-chainHamiltonian J h S U)) := by
    intro S U
    have h1 := (hasDerivAt_isingStep J h S U).tendsto_slope_zero.comp hτk
    have h0 : isingStep J h 0 S U = if S = U then 1 else 0 := by
      have h2 : ∏ j, flipWeight 0 S U j = if S = U then 1 else 0 :=
        prod_flipWeight_zero S U univ fun j hj => (hj (Finset.mem_univ j)).elim
      simp only [isingStep, of_apply, zero_div, neg_zero, zero_mul, exp_zero, one_mul, mul_one, h2]
    refine h1.congr fun n => ?_
    rw [Function.comp_apply, zero_add, smul_eq_mul, h0]
  have hDv : ∀ S, Tendsto (fun n => (τ (k n))⁻¹ * (μ (k n) - 1) * v (k n) S) atTop
      (𝓝 (((-chainHamiltonian J h) *ᵥ w) S)) := by
    intro S
    have h1 := tendsto_finsetSum univ fun U _ => (hD S U).mul (hvlim U)
    refine h1.congr fun n => ?_
    have h2 : ∑ U, isingStep J h (τ (k n)) S U * v (k n) U = μ (k n) * v (k n) S :=
      congrFun (hTv (k n)) S
    simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, Finset.mem_univ, ite_true, h2]
  set E : ℝ := w ⬝ᵥ ((-chainHamiltonian J h) *ᵥ w) with hE
  have hrate : Tendsto (fun n => (τ (k n))⁻¹ * (μ (k n) - 1)) atTop (𝓝 E) := by
    have h1 := tendsto_finsetSum univ fun S _ => (hvlim S).mul (hDv S)
    refine h1.congr fun n => ?_
    simp only [mul_left_comm (v (k n) _), ← mul_sum, ← sq, hsum, mul_one]
  have hHw : (-chainHamiltonian J h) *ᵥ w = E • w :=
    funext fun S => tendsto_nhds_unique (hDv S) (hrate.mul (hvlim S))
  rw [neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at hHw
  have hw0 : w ≠ 0 := fun e => by
    rw [e] at hww
    simp at hww
  obtain ⟨ψ, hψ, hψg, huniq⟩ := exists_pos_groundState J hh
  have hEg : -E = chainGroundEnergy J h := by
    have h1 : ψ ⬝ᵥ (chainHamiltonian J h *ᵥ w) = (chainHamiltonian J h *ᵥ ψ) ⬝ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose, isSymm_chainHamiltonian.eq]
    rw [hHw, hψg.eigen, dotProduct_smul, smul_dotProduct] at h1
    have hψw : 0 < ψ ⬝ᵥ w := by
      obtain ⟨S, hS⟩ := Function.ne_iff.mp hw0
      have hw1 : ∀ S, 0 ≤ w S := fun S => (hw S (Set.mem_univ S)).1
      exact sum_pos' (fun S _ => mul_nonneg (hψ S).le (hw1 S))
        ⟨S, Finset.mem_univ S, mul_pos (hψ S) ((hw1 S).lt_of_ne' hS)⟩
    exact mul_right_cancel₀ hψw.ne' h1
  have hwg : IsChainGroundState J h w := ⟨hw0, by rw [hHw, hEg]⟩
  obtain ⟨c, hc⟩ := huniq w hwg
  obtain ⟨d, hd⟩ := huniq φ hφ
  have hc0 : c ≠ 0 := fun e => hw0 (by rw [hc, e, zero_smul])
  have hd0 : d ≠ 0 := fun e => hφ.ne_zero (by rw [hd, e, zero_smul])
  have hscale : ∀ a : ℝ, a ≠ 0 → diagonalExpect (a • ψ) f = diagonalExpect ψ f := by
    intro a ha
    simp only [diagonalExpect, Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm (f _),
      ← mul_sum]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 ha)]
  have hval : diagonalExpect w f = diagonalExpect φ f := by
    rw [hc, hd, hscale c hc0, hscale d hd0]
  rw [← hval]
  refine Tendsto.div (tendsto_finsetSum _ fun S _ => ((hvlim S).pow 2).const_mul _)
    (tendsto_finsetSum _ fun S _ => (hvlim S).pow 2) ?_
  rw [hww]
  exact one_ne_zero

/-- **Griffiths' second inequality for the ground state**: every correlation `⟨σᶻ_A⟩` increases
with the couplings. -/
theorem correlation_chain_mono (hJ : ∀ j, 0 ≤ J j) (hJJ : ∀ j, J j ≤ J' j) (hh : ∀ j, 0 < h j)
    {φ φ' : Finset (Fin N) → ℝ} (hφ : IsChainGroundState J h φ)
    (hφ' : IsChainGroundState J' h φ') (A : Finset (Fin N)) :
    diagonalExpect φ (fun S => ∏ j ∈ A, rowSpin S j)
      ≤ diagonalExpect φ' (fun S => ∏ j ∈ A, rowSpin S j) := by
  set τ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hτd
  have hτ : ∀ n, 0 < τ n := fun n => Nat.one_div_pos_of_nat
  have hτ0 : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose μ v hv hvv hTv using fun n => exists_isingStep_eigenvector J hh (hτ n)
  choose μ' v' hv' hvv' hTv' using fun n => exists_isingStep_eigenvector J' hh (hτ n)
  exact le_of_tendsto_of_tendsto'
    (tendsto_expect_isingStep hh hφ _ hτ hτ0 hv hvv hTv)
    (tendsto_expect_isingStep hh hφ' _ hτ hτ0 hv' hvv' hTv')
    fun n => expect_isingStep_mono hJ hJJ hh (hτ n) (hv n) (hTv n) (hv' n) (hTv' n) A

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
