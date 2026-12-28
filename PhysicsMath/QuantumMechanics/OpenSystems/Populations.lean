module

public import PhysicsMath.QuantumMechanics.Entropy.Gibbs
public import PhysicsMath.QuantumMechanics.OpenSystems.LindbladForm
public import PhysicsMath.QuantumMechanics.OpenSystems.MasterConvergence

/-!
# Jumps between levels: the classical master equation inside quantum mechanics

Let `K = ∑ i, E i |i⟩⟨i|` in an orthonormal basis and let the jump operators be
`L i j = c i j |j⟩⟨i|`. Then the diagonal elements of the density operator, the populations, obey
the master equation of stochastic thermodynamics with the rates `r i j = |c i j|²`, and every off-
diagonal element evolves by itself and decays. The jumps with `i = j` only destroy coherences
(dephasing). The system is an input: that the jumps have this form is what is assumed about the
coupling to the surroundings. The energies `E i` need not be different.

## Main results
- `solvesMasterEquation_populations`: **the populations obey the master equation**
- `IsGenerator.coherence`: the off-diagonal elements, explicitly
- `apply_diagonal_of_isStationaryDistribution`: stationary states
- `tendsto_of_isIrreducible`: **with irreducible rates every initial state converges** to the
  stationary state
- `tendsto_gibbsState`: with detailed balance, to the Gibbs state

## References
- E. B. Davies, Commun. Math. Phys. 39, 91 (1974)
- H. Spohn, J. Math. Phys. 19, 1227 (1978)
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems* (2002), §3.4
-/

@[expose] public section

open NormedSpace Filter Set InnerProductSpace
open scoped Topology NNReal InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.OpenSystems

open Foundations MixedStates MixedStates.DensityOperator Channels Entropy Mathematics
  StatisticalMechanics.Canonical StatisticalMechanics.StochasticThermodynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f : ℝ≥0 → DensityOperator H → DensityOperator H}
variable (b : OrthonormalBasis ι ℂ H) (E : ι → ℝ) (c : ι → ι → ℂ)

/-- The Hamiltonian `∑ i, E i |i⟩⟨i|` with the levels `E i`. -/
noncomputable def levelHamiltonian : Observable H :=
  ⟨∑ i, (E i : ℂ) • rankOne ℂ (b i) (b i), by
    refine selfAdjoint.mem_iff.mpr ?_
    simp only [star_sum, star_smul, Complex.star_def, Complex.conj_ofReal,
      (isPositive_rankOne_self _).isSelfAdjoint.star_eq]⟩

/-- The jump operators `c i j |j⟩⟨i|`, one for every ordered pair of levels. -/
noncomputable def levelJumps (p : ι × ι) : Op H := c p.1 p.2 • rankOne ℂ (b p.2) (b p.1)

/-- The rate `|c i j|²` of the jumps from the level `i` to the level `j`. -/
noncomputable def levelRates (i j : ι) : ℝ := ‖c i j‖ ^ 2

/-- The total rate `∑ j, |c i j|²` of the jumps out of the level `i`. -/
noncomputable def escapeRate (i : ι) : ℝ := ∑ j, levelRates c i j

/-- The generator with the levels `E` and the jumps `c`. -/
noncomputable def levelGenerator : SuperOp H H :=
  lindbladian (levelHamiltonian b E : Op H) (levelJumps b c)

/-- The population of the level `i`. -/
noncomputable def population (ρ : DensityOperator H) (i : ι) : ℝ := (⟪b i, ρ.op (b i)⟫_ℂ).re

omit [Fintype ι] [DecidableEq ι] in
theorem isRateMatrix_levelRates : IsRateMatrix (levelRates c) := fun _ _ _ => sq_nonneg _

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
private theorem inner_sum_rankOne (w : ι → ℂ) (a : ι) (v : H) :
    ⟪b a, (∑ i, w i • rankOne ℂ (b i) (b i) : Op H) v⟫_ℂ = w a * ⟪b a, v⟫_ℂ := by
  simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, inner_sum, inner_smul_right,
    b.inner_eq_ite]
  simp

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
private theorem sum_rankOne_basis (w : ι → ℂ) (a : ι) :
    (∑ i, w i • rankOne ℂ (b i) (b i) : Op H) (b a) = w a • b a := by
  simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, b.inner_eq_ite]
  simp

omit [FiniteDimensional ℂ H] in
/-- **The matrix elements of the generator.** -/
theorem inner_levelGenerator (X : Op H) (a d : ι) :
    ⟪b a, levelGenerator b E c X (b d)⟫_ℂ
      = (-Complex.I * (E a - E d) - (escapeRate c a + escapeRate c d) / 2)
          * ⟪b a, X (b d)⟫_ℂ
        + if a = d then ∑ i, (levelRates c i a : ℂ) * ⟪b i, X (b i)⟫_ℂ else 0 := by
  set K : Op H := (levelHamiltonian b E : Op H) with hKdef
  have hK : K = ∑ i, (E i : ℂ) • rankOne ℂ (b i) (b i) := rfl
  have hcc : ∀ i j, conj (c i j) * c i j = (levelRates c i j : ℂ) := fun i j => by
    rw [RCLike.conj_mul, levelRates]
    push_cast
    rfl
  have hstar : ∀ p, star (levelJumps b c p) = conj (c p.1 p.2) • rankOne ℂ (b p.1) (b p.2) :=
    fun p => by
      rw [levelJumps, star_smul, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]
      rfl
  have hW : ∑ p, star (levelJumps b c p) * levelJumps b c p
      = ∑ i, (escapeRate c i : ℂ) • rankOne ℂ (b i) (b i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [escapeRate, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hstar, levelJumps, smul_mul_smul_comm, hcc, ContinuousLinearMap.mul_def,
      rankOne_comp_rankOne, b.inner_eq_ite, ite_eq_left rfl, one_smul]
  have hJ : ∑ p, levelJumps b c p * X * star (levelJumps b c p)
      = ∑ j, (∑ i, (levelRates c i j : ℂ) * ⟪b i, X (b i)⟫_ℂ) • rankOne ℂ (b j) (b j) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : rankOne ℂ (b j) (b i) * X * rankOne ℂ (b i) (b j)
        = ⟪b i, X (b i)⟫_ℂ • rankOne ℂ (b j) (b j) := by
      refine ContinuousLinearMap.ext fun x => ?_
      simp only [mul_apply_eq_comp, rankOne_apply, map_smul, _root_.smul_apply, smul_smul,
        mul_comm]
    rw [hstar, levelJumps, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, h,
      smul_smul, mul_comm (c i j), hcc]
  have h1 : ⟪b a, (K * X) (b d)⟫_ℂ = E a * ⟪b a, X (b d)⟫_ℂ := by
    rw [mul_apply_eq_comp, hK, inner_sum_rankOne]
  have h2 : ⟪b a, (X * K) (b d)⟫_ℂ = E d * ⟪b a, X (b d)⟫_ℂ := by
    rw [mul_apply_eq_comp, hK, sum_rankOne_basis, map_smul, inner_smul_right]
  have h3 : ⟪b a, ((∑ i, (escapeRate c i : ℂ) • rankOne ℂ (b i) (b i)) * X : Op H) (b d)⟫_ℂ
      = escapeRate c a * ⟪b a, X (b d)⟫_ℂ := by
    rw [mul_apply_eq_comp, inner_sum_rankOne]
  have h4 : ⟪b a, (X * ∑ i, (escapeRate c i : ℂ) • rankOne ℂ (b i) (b i) : Op H) (b d)⟫_ℂ
      = escapeRate c d * ⟪b a, X (b d)⟫_ℂ := by
    rw [mul_apply_eq_comp, sum_rankOne_basis, map_smul, inner_smul_right]
  have h5 : ⟪b a, (∑ j, (∑ i, (levelRates c i j : ℂ) * ⟪b i, X (b i)⟫_ℂ)
      • rankOne ℂ (b j) (b j) : Op H) (b d)⟫_ℂ
      = if a = d then ∑ i, (levelRates c i a : ℂ) * ⟪b i, X (b i)⟫_ℂ else 0 := by
    rw [inner_sum_rankOne, b.inner_eq_ite, mul_ite, mul_one, mul_zero]
  rw [levelGenerator, lindbladian_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hW, hJ, ← hKdef]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, inner_add_right,
    inner_sub_right, inner_smul_right, h1, h2, h3, h4, h5]
  ring

/-- **The populations obey the master equation** of stochastic thermodynamics with the rates
`|c i j|²`. -/
theorem solvesMasterEquation_populations (h : IsGenerator f (levelGenerator b E c))
    (ρ : DensityOperator H) :
    SolvesMasterEquation (fun _ => levelRates c)
      (fun t i => population b (f t.toNNReal ρ) i) (Ici 0) := fun t ht a => by
  have hd := h.hasDerivWithinAt ρ ht
  let φ : Op H →L[ℂ] ℂ := (innerSL ℂ (b a)).comp (ContinuousLinearMap.apply ℂ H (b a))
  have h1 := (Complex.reCLM.comp (φ.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hd
  refine h1.congr_deriv ?_
  set X := (f t.toNNReal ρ).op with hX
  have h2 := inner_levelGenerator b E c X a a
  rw [ite_eq_left rfl, sub_self, mul_zero, zero_sub] at h2
  change (⟪b a, levelGenerator b E c X (b a)⟫_ℂ).re = _
  have hre : ∀ (s : ℝ) (z : ℂ), (-((s + s) / 2 : ℂ) * z).re = -(s * z.re) := fun s z => by
    rw [show ((s : ℂ) + s) / 2 = (s : ℂ) by ring, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
  rw [h2, Complex.add_re, hre, Complex.re_sum]
  have h3 : masterRHS (levelRates c) (fun i => population b (f t.toNNReal ρ) i) a
      = ∑ i, (population b (f t.toNNReal ρ) i * levelRates c i a
        - population b (f t.toNNReal ρ) a * levelRates c a i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold flux
    by_cases hi : i = a
    · simp [hi]
    · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi)]
  rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, ← escapeRate]
  simp only [Complex.re_ofReal_mul]
  rw [neg_add_eq_sub, mul_comm (escapeRate c a)]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- **The coherences**: every off-diagonal element evolves by itself, rotating with the energy
difference and decaying at the mean of the two escape rates. -/
theorem IsGenerator.coherence (h : IsGenerator f (levelGenerator b E c)) (ρ : DensityOperator H)
    {a d : ι} (had : a ≠ d) (t : ℝ≥0) :
    ⟪b a, (f t ρ).op (b d)⟫_ℂ
      = Complex.exp (t * (-Complex.I * (E a - E d) - (escapeRate c a + escapeRate c d) / 2))
        * ⟪b a, ρ.op (b d)⟫_ℂ := by
  set z : ℂ := -Complex.I * (E a - E d) - (escapeRate c a + escapeRate c d) / 2 with hz
  let φ : Op H →L[ℂ] ℂ := (innerSL ℂ (b a)).comp (ContinuousLinearMap.apply ℂ H (b d))
  set u : ℝ → ℂ := fun s => φ (expMap (levelGenerator b E c) s ρ.op) with hu
  have hud : ∀ s, HasDerivAt u (z * u s) s := fun s => by
    have h1 := (φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_expMap (levelGenerator b E c) ρ.op s)
    refine h1.congr_deriv ?_
    have h2 := inner_levelGenerator b E c (expMap (levelGenerator b E c) s ρ.op) a d
    rw [ite_eq_right had, add_zero] at h2
    exact h2
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-(s * z)) * u s) 0 s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp (-(s * z)))
        (Complex.exp (-(s * z)) * -z) s := by
      have h := ((hasDerivAt_id (s : ℂ)).mul_const z).neg.cexp.comp_ofReal
      simpa using h
    exact (h1.mul (hud s)).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) (t : ℝ) 0
  have h0 : u 0 = ⟪b a, ρ.op (b d)⟫_ℂ := by
    simp only [hu, expMap_zero]
    rfl
  rw [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, h0] at hc
  have h1 : ⟪b a, (f t ρ).op (b d)⟫_ℂ = u t := by
    rw [h]
    rfl
  rw [h1, ← hc, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- **A stationary distribution of the rates gives a stationary state**, diagonal in the basis of
the levels. -/
theorem apply_diagonal_of_isStationaryDistribution (h : IsGenerator f (levelGenerator b E c))
    {π : ι → ℝ} (hd : IsDistribution π) (hπ : IsStationaryDistribution (levelRates c) π)
    (t : ℝ≥0) : f t (diagonal b π hd) = diagonal b π hd := by
  set σ := diagonal b π hd with hσ
  have h0 : levelGenerator b E c σ.op = 0 := by
    refine op_eq_of_apply b fun d => ?_
    refine b.repr.injective (PiLp.ext fun a => ?_)
    have hσb : ∀ i j, ⟪b i, σ.op (b j)⟫_ℂ = if i = j then (π j : ℂ) else 0 := fun i j => by
      rw [hσ, diagonal_apply, inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero]
    rw [b.repr_apply_apply, inner_levelGenerator, zero_apply, map_zero, PiLp.zero_apply,
      hσb]
    split_ifs with had
    swap
    · rw [mul_zero, add_zero]
    subst had
    have h1 : masterRHS (levelRates c) π a = ∑ i, π i * levelRates c i a
        - π a * escapeRate c a := by
      rw [escapeRate, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold flux
      by_cases hi : i = a
      · simp [hi]
      · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi)]
    have h2 := congrArg (fun x : ℝ => (x : ℂ)) (h1.symm.trans (hπ a))
    push_cast at h2
    simp only [hσb, ite_true, sub_self, mul_zero, zero_sub]
    rw [← h2, show ((escapeRate c a : ℂ) + escapeRate c a) / 2 = escapeRate c a by ring]
    have h3 : ∑ i, (levelRates c i a : ℂ) * π i = ∑ i, (π i : ℂ) * levelRates c i a :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h3]
    ring
  exact DensityOperator.ext (by rw [h, expMap_apply_of_eq_zero h0])

/-- **With irreducible rates every state converges** to the stationary one. -/
theorem tendsto_of_isIrreducible (h : IsGenerator f (levelGenerator b E c))
    (hirr : StatisticalMechanics.StochasticThermodynamics.IsIrreducible (levelRates c))
    {π : ι → ℝ} (hd : IsDistribution π) (hπ : IsStationaryDistribution (levelRates c) π)
    (ρ : DensityOperator H) :
    Tendsto (fun t => (f t ρ).op) atTop (𝓝 (diagonal b π hd).op) := by
  have hpop : ∑ i, population b ρ i = 1 := by
    have h1 := congrArg Complex.re ρ.tr_op
    rwa [tr, LinearMap.trace_eq_sum_inner _ b, Complex.re_sum, Complex.one_re] at h1
  have hf0 : f 0 ρ = ρ := DensityOperator.ext (by rw [h, NNReal.coe_zero, expMap_zero])
  -- the populations
  have hdiag : ∀ a, Tendsto (fun t : ℝ≥0 => ⟪b a, (f t ρ).op (b a)⟫_ℂ) atTop (𝓝 (π a)) := by
    intro a
    have h1 := (tendsto_of_solvesMasterEquation (isRateMatrix_levelRates c) hirr hd hπ
      (solvesMasterEquation_populations b E c h ρ) (by simpa [hf0] using hpop) a).comp
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
    refine h2.congr fun t => ?_
    simp only [Function.comp_apply, id_eq, Real.toNNReal_coe, population]
    exact (f t ρ).isPositive.isSymmetric.coe_re_inner_self_apply (b a)
  -- the coherences
  have hoff : ∀ a d, a ≠ d →
      Tendsto (fun t : ℝ≥0 => ⟪b a, (f t ρ).op (b d)⟫_ℂ) atTop (𝓝 0) := by
    intro a d had
    have hpos : 0 < escapeRate c a := by
      rcases (hirr a d).cases_head with h1 | ⟨k, ⟨_, hk⟩, -⟩
      · exact absurd h1 had
      · exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨k, Finset.mem_univ k, hk⟩
    have hrate : 0 < (escapeRate c a + escapeRate c d) / 2 := by
      have : 0 ≤ escapeRate c d := Finset.sum_nonneg fun j _ => sq_nonneg _
      positivity
    have h1 : Tendsto (fun t : ℝ≥0 => Real.exp (-((escapeRate c a + escapeRate c d) / 2 * t))
        * ‖⟪b a, ρ.op (b d)⟫_ℂ‖) atTop (𝓝 0) := by
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hrate)
      simpa [Function.comp_def] using h2.mul_const ‖⟪b a, ρ.op (b d)⟫_ℂ‖
    refine squeeze_zero_norm (fun t => le_of_eq ?_) h1
    rw [h.coherence b E c ρ had, norm_mul, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
    ring
  -- an operator is the sum of its matrix elements
  have hsum : ∀ X : Op H, X = ∑ d, ∑ a, ⟪b a, X (b d)⟫_ℂ • rankOne ℂ (b a) (b d) := fun X => by
    conv_lhs => rw [← sum_rankOne_apply b X]
    refine Finset.sum_congr rfl fun d _ => ContinuousLinearMap.ext fun x => ?_
    conv_lhs => rw [rankOne_apply, ← b.sum_repr' (X (b d)), Finset.smul_sum]
    simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
  have hlim : ∀ a d, Tendsto (fun t : ℝ≥0 => ⟪b a, (f t ρ).op (b d)⟫_ℂ) atTop
      (𝓝 ⟪b a, (diagonal b π hd).op (b d)⟫_ℂ) := fun a d => by
    rw [diagonal_apply, inner_smul_right, b.inner_eq_ite]
    split_ifs with had
    · subst had
      rw [mul_one]
      exact hdiag a
    · rw [mul_zero]
      exact hoff a d had
  rw [hsum (diagonal b π hd).op]
  refine Tendsto.congr (fun t => (hsum (f t ρ).op).symm) ?_
  exact tendsto_finsetSum _ fun d _ => tendsto_finsetSum _ fun a _ => (hlim a d).smul_const _

/-! ### Detailed balance -/

omit [DecidableEq ι] in
/-- The Gibbs state of the levels is diagonal with the canonical probabilities. -/
theorem gibbsState_levelHamiltonian [Nonempty ι] [Nontrivial H] (β : ℝ) :
    gibbsState (levelHamiltonian b E) β
      = diagonal b (canonical E β) (isDistribution_canonical E β) := by
  classical
  set Ham := levelHamiltonian b E with hHam
  have hHb : ∀ i, (Ham : Op H) (b i) = (E i : ℂ) • b i := fun i =>
    sum_rankOne_basis b (fun i => (E i : ℂ)) i
  set Z : ℂ := (partitionFunction (energies Ham) β : ℂ) with hZ
  have hg : ∀ i, (gibbsState Ham β).op (b i) = (Z⁻¹ * (Real.exp (-β * E i) : ℂ)) • b i := by
    intro i
    have h1 : ((-β : ℂ) • (Ham : Op H)) (b i) = ((-β * E i : ℝ) : ℂ) • b i := by
      rw [_root_.smul_apply, hHb, smul_smul]
      push_cast
      rfl
    rw [gibbsState_op_eq_exp, _root_.smul_apply, exp_apply_of_apply_eq_smul h1, ← hZ, smul_smul,
      ← Complex.ofReal_exp]
  have htr : Z⁻¹ * (partitionFunction E β : ℂ) = 1 := by
    have h1 := (gibbsState Ham β).tr_op
    rw [tr, LinearMap.trace_eq_sum_inner _ b] at h1
    simp only [ContinuousLinearMap.coe_coe, hg, inner_smul_right, b.inner_eq_ite, ite_true,
      mul_one] at h1
    rw [partitionFunction, Complex.ofReal_sum, Finset.mul_sum]
    exact h1
  have hZE : Z = partitionFunction E β := by
    have h0 : Z ≠ 0 := fun h => by simp [h] at htr
    exact ((inv_mul_eq_one₀ h0).mp htr)
  refine DensityOperator.ext (op_eq_of_apply b fun i => ?_)
  rw [hg, diagonal_apply, canonical, hZE, Complex.ofReal_div, inv_mul_eq_div]

omit [DecidableEq ι] in
/-- Detailed balance with respect to the levels makes the canonical distribution stationary. -/
theorem isStationaryDistribution_canonical [DecidableEq ι] {r : ι → ι → ℝ} {β : ℝ}
    (hdb : ∀ i j, Real.exp (-β * E i) * r i j = Real.exp (-β * E j) * r j i) :
    IsStationaryDistribution r (canonical E β) := fun i => by
  refine Finset.sum_eq_zero fun j _ => sub_eq_zero.mpr ?_
  unfold flux canonical
  by_cases h : i = j
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), div_mul_eq_mul_div, div_mul_eq_mul_div,
      hdb j i]

/-- **Detailed balance**: if the rates obey `e^{-βE i} r i j = e^{-βE j} r j i` and connect all
levels, then every state converges to the Gibbs state. -/
theorem tendsto_gibbsState [Nonempty ι] [Nontrivial H]
    (h : IsGenerator f (levelGenerator b E c))
    (hirr : StatisticalMechanics.StochasticThermodynamics.IsIrreducible (levelRates c)) {β : ℝ}
    (hdb : ∀ i j, Real.exp (-β * E i) * levelRates c i j
      = Real.exp (-β * E j) * levelRates c j i) (ρ : DensityOperator H) :
    Tendsto (fun t => (f t ρ).op) atTop (𝓝 (gibbsState (levelHamiltonian b E) β).op) := by
  rw [gibbsState_levelHamiltonian]
  exact tendsto_of_isIrreducible b E c h hirr (isDistribution_canonical E β)
    (isStationaryDistribution_canonical E hdb) ρ

/-- With detailed balance the Gibbs state is stationary. -/
theorem apply_gibbsState [Nonempty ι] [Nontrivial H] (h : IsGenerator f (levelGenerator b E c))
    {β : ℝ} (hdb : ∀ i j, Real.exp (-β * E i) * levelRates c i j
      = Real.exp (-β * E j) * levelRates c j i) (t : ℝ≥0) :
    f t (gibbsState (levelHamiltonian b E) β) = gibbsState (levelHamiltonian b E) β := by
  rw [gibbsState_levelHamiltonian]
  exact apply_diagonal_of_isStationaryDistribution b E c h (isDistribution_canonical E β)
    (isStationaryDistribution_canonical E hdb) t

end PhysicsMath.QuantumMechanics.OpenSystems
