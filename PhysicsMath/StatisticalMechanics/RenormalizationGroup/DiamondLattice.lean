module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators
public import PhysicsMath.StatisticalMechanics.RenormalizationGroup.Chain

/-!
# The Ising model on the diamond hierarchical lattice

Begin with one bond between two end sites. In every step each bond `(x, y)` is replaced by two
parallel branches `x — m — y` of two bonds in series, with a new site `m` on each. On the lattice
of step `n` this is an ordinary finite Ising model with `4^n` bonds and the weight
`exp (K ∑ s_x s_y)`, `K = β J`, `k_B = 1`. The sum over the sites that were added last can be done
exactly and leaves the Ising model of step `n` with the coupling `K' = log (cosh 2K)`
(Migdal–Kadanoff renormalization, exact on this lattice, Berker and Ostlund). Hence the
correlation of the two end sites after `n` steps is the `n`-fold iterate of
`t ↦ 2t² / (1 + t⁴)` at `t = tanh K`, and the free energy per bond is a convergent series.

## Physical assumptions
The energy of the Ising model on this graph is an input that describes the system. The weights are
those of Boltzmann (`Canonical/`); only the sums over configurations are used here.

## Main definitions
- `DiamondSite n`, `DiamondBond n`, `bondEnds n`, `endSite n`: the lattice of step `n`
- `diamondWeight`, `diamondPartition`, `diamondCorrelation`: the Ising model on it
- `diamondCoupling K = log (cosh 2K)`, `diamondMap t = 2t² / (1 + t⁴)`
- `diamondFreeEnergy K`: the limit of `log Z_n / 4^n`

## Main results
- `sum_diamondWeight_succ`: the exact decimation of the sites added last
- `diamondCorrelation_eq_iterate`: the correlation of the end sites is `diamondMap^[n] (tanh K)`
- `tendsto_log_diamondPartition`: `log Z_n / 4^n` tends to the series `diamondFreeEnergy K`
- `diamondFreeEnergy_eq`: `f(K) = g(K) + ¼ f(K')`

## References
- A. N. Berker, S. Ostlund, *Renormalisation-group calculations of finite systems: order
  parameter and specific heat for epitaxial ordering*, J. Phys. C: Solid State Phys. 12, 4961
  (1979)
- R. B. Griffiths, M. Kaufman, *Spin systems on hierarchical lattices. Introduction and
  thermodynamic limit*, Phys. Rev. B 26, 5022 (1982)
-/

@[expose] public section

open Real Finset Filter Function PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.RenormalizationGroup

/-! ### The lattice -/

/-- The bonds of the lattice of step `n`: a bond of step `n + 1` is given by the bond of step `n`
that it replaces, the branch, and which half of the branch it is. -/
def DiamondBond : ℕ → Type
  | 0 => Unit
  | n + 1 => DiamondBond n × Bool × Bool

/-- The sites of the lattice of step `n`: those of the step before, and one new site on each of
the two branches that replace a bond. -/
def DiamondSite : ℕ → Type
  | 0 => Bool
  | n + 1 => DiamondSite n ⊕ (DiamondBond n × Bool)

instance instFintypeDiamondBond : ∀ n, Fintype (DiamondBond n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    have := instFintypeDiamondBond n
    inferInstanceAs (Fintype (DiamondBond n × Bool × Bool))

instance instDecidableEqDiamondBond : ∀ n, DecidableEq (DiamondBond n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 =>
    have := instDecidableEqDiamondBond n
    inferInstanceAs (DecidableEq (DiamondBond n × Bool × Bool))

instance instFintypeDiamondSite : ∀ n, Fintype (DiamondSite n)
  | 0 => inferInstanceAs (Fintype Bool)
  | n + 1 =>
    have := instFintypeDiamondSite n
    inferInstanceAs (Fintype (DiamondSite n ⊕ (DiamondBond n × Bool)))

instance instDecidableEqDiamondSite : ∀ n, DecidableEq (DiamondSite n)
  | 0 => inferInstanceAs (DecidableEq Bool)
  | n + 1 =>
    have := instDecidableEqDiamondSite n
    inferInstanceAs (DecidableEq (DiamondSite n ⊕ (DiamondBond n × Bool)))

/-- The two end sites of the lattice. -/
def endSite : (n : ℕ) → Bool → DiamondSite n
  | 0, e => e
  | n + 1, e => Sum.inl (endSite n e)

/-- The two sites that a bond joins. -/
def bondEnds : (n : ℕ) → DiamondBond n → DiamondSite n × DiamondSite n
  | 0, _ => (false, true)
  | n + 1, (b, c, false) => (Sum.inl (bondEnds n b).1, Sum.inr (b, c))
  | n + 1, (b, c, true) => (Sum.inr (b, c), Sum.inl (bondEnds n b).2)

/-- The lattice of step `n` has `4^n` bonds. -/
theorem card_diamondBond (n : ℕ) : Fintype.card (DiamondBond n) = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : Fintype.card (DiamondBond (n + 1)) = Fintype.card (DiamondBond n × Bool × Bool) :=
      Fintype.card_congr (Equiv.refl _)
    rw [h, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ih, pow_succ]

/-! ### The Ising model on it -/

/-- The Boltzmann weight `exp (K ∑ s_x s_y)` of a configuration, the sum over all bonds. -/
noncomputable def diamondWeight (n : ℕ) (K : ℝ) (σ : DiamondSite n → ℤˣ) : ℝ :=
  exp (K * ∑ b, signValue (σ (bondEnds n b).1) * signValue (σ (bondEnds n b).2))

/-- The partition function of the lattice of step `n`. -/
noncomputable def diamondPartition (n : ℕ) (K : ℝ) : ℝ := ∑ σ, diamondWeight n K σ

/-- The correlation `⟨s_A s_B⟩` of the two end sites. -/
noncomputable def diamondCorrelation (n : ℕ) (K : ℝ) : ℝ :=
  (∑ σ, signValue (σ (endSite n false)) * signValue (σ (endSite n true)) * diamondWeight n K σ)
    / diamondPartition n K

theorem diamondPartition_pos (n : ℕ) (K : ℝ) : 0 < diamondPartition n K :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

/-! ### The decimation -/

/-- The renormalized coupling `K' = log (cosh 2K)`. -/
noncomputable def diamondCoupling (K : ℝ) : ℝ := log (cosh (2 * K))

/-- The factor `4 cosh 2K` that each replaced bond contributes. -/
noncomputable def diamondFactor (K : ℝ) : ℝ := 4 * cosh (2 * K)

/-- The sum over the two new sites on the branches of one bond. -/
private theorem sum_branches (K : ℝ) (x y : ℤˣ) :
    (∑ m : ℤˣ, exp (K * (signValue m * (signValue x + signValue y)))) ^ 2
      = diamondFactor K * exp (diamondCoupling K * (signValue x * signValue y)) := by
  have hc := cosh_pos (2 * K)
  have h2 : exp (K * 2) + exp (-(K * 2)) = 2 * cosh (2 * K) := by
    rw [cosh_eq, mul_comm K]; ring
  rw [sum_units_int]
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    simp only [signValue_one, signValue_neg_one, diamondFactor, diamondCoupling]
  · rw [show K * (1 * (1 + 1)) = K * 2 by ring, show K * (-1 * (1 + 1)) = -(K * 2) by ring, h2,
      mul_one, mul_one, exp_log hc]
    ring
  · rw [show K * (1 * (1 + -1)) = 0 by ring, show K * (-1 * (1 + -1)) = 0 by ring, exp_zero,
      one_mul, mul_neg_one, exp_neg, exp_log hc]
    field_simp
    ring
  · rw [show K * (1 * (-1 + 1)) = 0 by ring, show K * (-1 * (-1 + 1)) = 0 by ring, exp_zero,
      mul_one, mul_neg_one, exp_neg, exp_log hc]
    field_simp
    ring
  · rw [show K * (1 * (-1 + -1)) = -(K * 2) by ring, show K * (-1 * (-1 + -1)) = K * 2 by ring,
      add_comm, h2, neg_mul_neg, mul_one, mul_one, exp_log hc]
    ring

/-- The sum over all new sites, for given spins on the old ones. -/
private theorem sum_new_sites (n : ℕ) (K : ℝ) (τ : DiamondSite n → ℤˣ) :
    ∑ μ : DiamondBond n × Bool → ℤˣ, diamondWeight (n + 1) K (Sum.elim τ μ)
      = diamondFactor K ^ Fintype.card (DiamondBond n)
        * diamondWeight n (diamondCoupling K) τ := by
  set g : DiamondBond n × Bool → ℤˣ → ℝ := fun p m =>
    exp (K * (signValue m
      * (signValue (τ (bondEnds n p.1).1) + signValue (τ (bondEnds n p.1).2)))) with hg
  have hw : ∀ μ : DiamondBond n × Bool → ℤˣ,
      diamondWeight (n + 1) K (Sum.elim τ μ) = ∏ p, g p (μ p) := by
    intro μ
    simp only [hg, diamondWeight, ← exp_sum, ← mul_sum]
    congr 2
    have h : ∑ b : DiamondBond (n + 1), signValue (Sum.elim τ μ (bondEnds (n + 1) b).1)
          * signValue (Sum.elim τ μ (bondEnds (n + 1) b).2)
        = ∑ p : DiamondBond n × Bool × Bool,
          signValue (Sum.elim τ μ (bondEnds (n + 1) p).1)
            * signValue (Sum.elim τ μ (bondEnds (n + 1) p).2) :=
      Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
    rw [h, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_bool]
    simp only [bondEnds, Sum.elim_inl, Sum.elim_inr]
    ring
  simp_rw [hw]
  rw [← Fintype.prod_sum g, Fintype.prod_prod_type]
  have hb : ∀ b : DiamondBond n, ∏ c : Bool, ∑ m, g (b, c) m
      = diamondFactor K * exp (diamondCoupling K
        * (signValue (τ (bondEnds n b).1) * signValue (τ (bondEnds n b).2))) := fun b => by
    rw [Fintype.prod_bool, ← sq]
    exact sum_branches K _ _
  simp_rw [hb]
  rw [prod_mul_distrib, prod_const, card_univ, ← exp_sum, ← mul_sum, diamondWeight]

/-- **The exact decimation**: summing over the sites added last leaves the Ising model of the step
before, with the coupling `K' = log (cosh 2K)`, for every observable of the remaining spins. -/
theorem sum_diamondWeight_succ (n : ℕ) (K : ℝ) (f : (DiamondSite n → ℤˣ) → ℝ) :
    ∑ σ : DiamondSite (n + 1) → ℤˣ, f (fun x => σ (Sum.inl x)) * diamondWeight (n + 1) K σ
      = diamondFactor K ^ 4 ^ n * ∑ τ, f τ * diamondWeight n (diamondCoupling K) τ := by
  have h : ∑ σ : DiamondSite (n + 1) → ℤˣ, f (fun x => σ (Sum.inl x)) * diamondWeight (n + 1) K σ
      = ∑ p : (DiamondSite n → ℤˣ) × (DiamondBond n × Bool → ℤˣ),
        f p.1 * diamondWeight (n + 1) K (Sum.elim p.1 p.2) :=
    Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun σ => by
      have : Sum.elim (fun x => σ (Sum.inl x)) (fun x => σ (Sum.inr x)) = σ :=
        Sum.elim_comp_inl_inr σ
      exact congrArg (f (fun x => σ (Sum.inl x)) * diamondWeight (n + 1) K ·) this.symm
  rw [h, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  dsimp only
  rw [← mul_sum, sum_new_sites, card_diamondBond]
  ring

/-- `Z_{n+1}(K) = (4 cosh 2K)^{4^n} Z_n(K')`. -/
theorem diamondPartition_succ (n : ℕ) (K : ℝ) :
    diamondPartition (n + 1) K
      = diamondFactor K ^ 4 ^ n * diamondPartition n (diamondCoupling K) := by
  simpa [diamondPartition] using sum_diamondWeight_succ n K fun _ => 1

theorem diamondFactor_pos (K : ℝ) : 0 < diamondFactor K := mul_pos (by norm_num) (cosh_pos _)

/-- The correlation of the end sites of step `n + 1` is that of step `n` at the coupling `K'`. -/
theorem diamondCorrelation_succ (n : ℕ) (K : ℝ) :
    diamondCorrelation (n + 1) K = diamondCorrelation n (diamondCoupling K) := by
  have h := sum_diamondWeight_succ n K fun τ =>
    signValue (τ (endSite n false)) * signValue (τ (endSite n true))
  unfold diamondCorrelation
  rw [diamondPartition_succ]
  simp only [endSite]
  rw [h, mul_div_mul_left _ _ (pow_pos (diamondFactor_pos K) _).ne']

private theorem diamond_zero (K : ℝ) (f : ℤˣ → ℤˣ → ℝ) :
    ∑ σ : DiamondSite 0 → ℤˣ, f (σ (endSite 0 false)) (σ (endSite 0 true)) * diamondWeight 0 K σ
      = ∑ x : ℤˣ, ∑ y : ℤˣ, f x y * exp (K * (signValue x * signValue y)) := by
  have h : ∑ σ : DiamondSite 0 → ℤˣ,
        f (σ (endSite 0 false)) (σ (endSite 0 true)) * diamondWeight 0 K σ
      = ∑ p : ℤˣ × ℤˣ, f p.1 p.2 * exp (K * (signValue p.1 * signValue p.2)) :=
    Fintype.sum_equiv (Equiv.boolArrowEquivProd ℤˣ) _ _ fun σ => by
      have hu : ∑ b : DiamondBond 0, signValue (σ (bondEnds 0 b).1)
            * signValue (σ (bondEnds 0 b).2)
          = ∑ _u : Unit, signValue (σ (endSite 0 false)) * signValue (σ (endSite 0 true)) :=
        Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => by
          simp only [bondEnds, endSite]
      unfold diamondWeight
      rw [hu, Fintype.sum_unique]
      simp only [endSite, Equiv.boolArrowEquivProd_apply]
  rw [h, Fintype.sum_prod_type]

theorem diamondPartition_zero (K : ℝ) : diamondPartition 0 K = 4 * cosh K := by
  have h := diamond_zero K fun _ _ => 1
  simp only [one_mul] at h
  rw [diamondPartition, h]
  simp only [sum_units_int, signValue_one, signValue_neg_one, mul_one, mul_neg, neg_neg]
  rw [cosh_eq]
  ring

theorem diamondCorrelation_zero (K : ℝ) : diamondCorrelation 0 K = tanh K := by
  have h := diamond_zero K fun x y => signValue x * signValue y
  rw [diamondCorrelation, h, diamondPartition_zero]
  simp only [sum_units_int, signValue_one, signValue_neg_one, mul_one, mul_neg, neg_neg]
  rw [tanh_eq_sinh_div_cosh, sinh_eq]
  have := cosh_pos K
  field_simp
  ring

/-- The correlation of the end sites is that of a single bond with the `n` times renormalized
coupling. -/
theorem diamondCorrelation_eq_tanh (n : ℕ) (K : ℝ) :
    diamondCorrelation n K = tanh (diamondCoupling^[n] K) := by
  induction n generalizing K with
  | zero => exact diamondCorrelation_zero K
  | succ n ih => rw [diamondCorrelation_succ, ih, iterate_succ_apply]

/-- The renormalization map for `t = tanh K`. -/
noncomputable def diamondMap (t : ℝ) : ℝ := 2 * t ^ 2 / (1 + t ^ 4)

/-- `tanh K' = 2t² / (1 + t⁴)` at `t = tanh K`. -/
theorem tanh_diamondCoupling (K : ℝ) : tanh (diamondCoupling K) = diamondMap (tanh K) := by
  have hc := cosh_pos (2 * K)
  have hK := cosh_pos K
  have h1 : tanh (diamondCoupling K)
      = (cosh (2 * K) ^ 2 - 1) / (cosh (2 * K) ^ 2 + 1) := by
    rw [diamondCoupling, tanh_eq, exp_neg, exp_log hc]
    field_simp
  have h2 : cosh (2 * K) = (1 + tanh K ^ 2) / (1 - tanh K ^ 2) := by
    have h : 1 - tanh K ^ 2 = 1 / cosh K ^ 2 := by
      rw [tanh_eq_sinh_div_cosh, div_pow, sinh_sq]
      field_simp
      ring
    rw [h, tanh_eq_sinh_div_cosh, div_pow, cosh_two_mul]
    field_simp
  have h3 : 0 < 1 - tanh K ^ 2 :=
    sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (abs_tanh_lt_one K))
  rw [h1, h2, diamondMap]
  have h4 : 0 < 1 + tanh K ^ 4 := by positivity
  field_simp
  ring

/-- **The correlation of the end sites after `n` steps** is the `n`-fold iterate of
`t ↦ 2t² / (1 + t⁴)` at `t = tanh K`. -/
theorem diamondCorrelation_eq_iterate (n : ℕ) (K : ℝ) :
    diamondCorrelation n K = diamondMap^[n] (tanh K) := by
  have h : Semiconj tanh diamondCoupling diamondMap := tanh_diamondCoupling
  rw [diamondCorrelation_eq_tanh, h.iterate_right n K]

/-! ### The free energy -/

/-- The limit of `log Z_n / 4^n`, that is, `-β F` per bond, as the series of the contributions of
the successive decimations. -/
noncomputable def diamondFreeEnergy (K : ℝ) : ℝ :=
  ∑' k : ℕ, log (diamondFactor (diamondCoupling^[k] K)) / 4 ^ (k + 1)

private theorem log_cosh_nonneg_le (x : ℝ) : 0 ≤ log (cosh x) ∧ log (cosh x) ≤ |x| := by
  refine ⟨log_nonneg (one_le_cosh x), (log_le_log (cosh_pos x) ?_).trans_eq (log_exp _)⟩
  have h1 := exp_le_exp.2 (le_abs_self x)
  have h2 := exp_le_exp.2 (neg_le_abs x)
  rw [cosh_eq]; linarith

private theorem abs_iterate_diamondCoupling_le (k : ℕ) (K : ℝ) :
    |diamondCoupling^[k] K| ≤ 2 ^ k * |K| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', diamondCoupling, abs_of_nonneg (log_cosh_nonneg_le _).1]
    refine (log_cosh_nonneg_le _).2.trans ?_
    rw [abs_mul, abs_two, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih two_pos.le

private theorem log_four_mul_cosh_bounds (x : ℝ) :
    0 ≤ log (4 * cosh x) ∧ log (4 * cosh x) ≤ log 4 + |x| := by
  have h := log_cosh_nonneg_le x
  rw [log_mul four_ne_zero (cosh_pos x).ne']
  exact ⟨add_nonneg (log_nonneg (by norm_num)) h.1, by linarith [h.2]⟩

private theorem summable_diamondFreeEnergy (K : ℝ) :
    Summable fun k : ℕ => log (diamondFactor (diamondCoupling^[k] K)) / 4 ^ (k + 1) := by
  have hb : Summable fun k : ℕ => log 4 / 4 * (1 / 4) ^ k + |K| / 2 * (1 / 2) ^ k :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).add
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  refine hb.of_nonneg_of_le (fun k => div_nonneg (log_four_mul_cosh_bounds _).1 (by positivity))
    fun k => ?_
  have h := (log_four_mul_cosh_bounds (2 * diamondCoupling^[k] K)).2
  rw [abs_mul, abs_two] at h
  have h' := abs_iterate_diamondCoupling_le k K
  rw [diamondFactor, div_le_iff₀ (by positivity)]
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have e : (log 4 / 4 * (1 / 4) ^ k + |K| / 2 * (1 / 2) ^ k) * 4 ^ (k + 1)
      = log 4 + 2 * (2 ^ k * |K|) := by
    rw [div_pow, div_pow, one_pow, pow_succ, h4]
    field_simp
    ring
  rw [e]
  linarith

/-- **The free energy per bond is a convergent series**: `log Z_n / 4^n` tends to it. -/
theorem tendsto_log_diamondPartition (K : ℝ) :
    Tendsto (fun n => log (diamondPartition n K) / 4 ^ n) atTop (𝓝 (diamondFreeEnergy K)) := by
  have hsplit : ∀ (n : ℕ) (K : ℝ), log (diamondPartition n K) / 4 ^ n
      = (∑ k ∈ range n, log (diamondFactor (diamondCoupling^[k] K)) / 4 ^ (k + 1))
        + log (4 * cosh (diamondCoupling^[n] K)) / 4 ^ n := by
    intro n
    induction n with
    | zero => simp [diamondPartition_zero]
    | succ n ih =>
      intro K
      have h : log (diamondPartition (n + 1) K) / 4 ^ (n + 1)
          = log (diamondFactor K) / 4
            + log (diamondPartition n (diamondCoupling K)) / 4 ^ n / 4 := by
        rw [diamondPartition_succ, log_mul (pow_pos (diamondFactor_pos K) _).ne'
          (diamondPartition_pos _ _).ne', log_pow, pow_succ]
        push_cast
        field_simp
      have hs : ∑ k ∈ range n,
            log (diamondFactor (diamondCoupling^[k + 1] K)) / 4 ^ (k + 1 + 1)
          = (∑ k ∈ range n,
              log (diamondFactor (diamondCoupling^[k] (diamondCoupling K))) / 4 ^ (k + 1)) / 4 := by
        rw [sum_div]
        refine sum_congr rfl fun k _ => ?_
        rw [iterate_succ_apply, pow_succ (4 : ℝ) (k + 1), div_div]
      rw [h, ih, sum_range_succ', hs, iterate_succ_apply diamondCoupling n, iterate_zero_apply,
        zero_add, pow_one, pow_succ (4 : ℝ) n]
      ring
  have hrest : Tendsto (fun n => log (4 * cosh (diamondCoupling^[n] K)) / 4 ^ n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => log 4 * (1 / 4) ^ n + |K| * (1 / 2) ^ n) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (log 4)
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul |K|
      simpa using h1.add h2
    refine squeeze_zero (fun n => div_nonneg (log_four_mul_cosh_bounds _).1 (by positivity))
      (fun n => ?_) h0
    have h := (log_four_mul_cosh_bounds (diamondCoupling^[n] K)).2
    have h' := abs_iterate_diamondCoupling_le n K
    rw [div_le_iff₀ (by positivity)]
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    have e : (log 4 * (1 / 4) ^ n + |K| * (1 / 2) ^ n) * 4 ^ n = log 4 + 2 ^ n * |K| := by
      rw [div_pow, div_pow, one_pow, h4]
      field_simp
    rw [e]
    linarith
  have h := (summable_diamondFreeEnergy K).hasSum.tendsto_sum_nat.add hrest
  rw [add_zero] at h
  exact h.congr fun n => (hsplit n K).symm

/-- **The recursion of the free energy**, `f(K) = g(K) + ¼ f(K')` with `g = ¼ log (4 cosh 2K)`. -/
theorem diamondFreeEnergy_eq (K : ℝ) :
    diamondFreeEnergy K
      = log (diamondFactor K) / 4 + diamondFreeEnergy (diamondCoupling K) / 4 := by
  rw [diamondFreeEnergy, (summable_diamondFreeEnergy K).tsum_eq_zero_add, diamondFreeEnergy,
    ← tsum_div_const]
  simp only [iterate_zero_apply, zero_add, pow_one]
  refine congrArg _ (tsum_congr fun k => ?_)
  rw [iterate_succ_apply, pow_succ (4 : ℝ) (k + 1), div_div]

end PhysicsMath.StatisticalMechanics.RenormalizationGroup
