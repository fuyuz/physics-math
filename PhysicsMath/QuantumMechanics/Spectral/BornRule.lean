module

public import PhysicsMath.Mathematics.SpectralGroup
public import PhysicsMath.QuantumMechanics.Foundations.BornRule
public import PhysicsMath.QuantumMechanics.Spectral.Postulates
public import PhysicsMath.QuantumMechanics.Unbounded.DiagonalMeasurement
public import PhysicsMath.QuantumMechanics.Unbounded.Bounded

/-!
# Consequences of the Born rule for self-adjoint observables

The distribution of `Spectral/Postulates.lean` exists, is unique and is `⟪ψ, E(B) ψ⟫` for the
spectral measure `E` of the observable. Its mean is `⟪ψ, A ψ⟫` and its variance is
`‖(A - ⟨A⟩) ψ‖²`. For observables with a complete orthonormal system of eigenvectors and for
bounded observables with finitely many values it is the distribution of the Born rules of
`Unbounded` and `Foundations`, which are therefore theorems.

## Main results
- `IsSpectralBornDistribution.isProbabilityMeasure`: the total probability is one
- `isSpectralBornDistribution_iff`: the distribution is the spectral measure `μ_ψ`
- `existsUnique_isSpectralBornDistribution`
- `isSpectralBornDistribution_iff_proj`: `P(B) = ⟪ψ, E(B) ψ⟫`
- `mem_domain_iff_integrable`, `integral_eq_expectation`, `integral_sq_eq_variance`
- `eq_sum_of_discrete`: reduction to the Born rule for a complete system of eigenvectors
- `eq_sum_of_finite`: reduction to the Born rule for finitely many outcomes
- `eq_diagonal_of_eigenvectors`: an observable with a complete orthonormal system of eigenvectors
  is diagonal

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.3
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace PhysicsMath.QuantumMechanics.Spectral

open Mathematics Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : UnboundedObservable H} {ψ : Foundations.State H} {P : Measure ℝ}

/-- The spectral measure of an observable. -/
noncomputable abbrev observableMeasure (A : UnboundedObservable H) :
    ProjectionValuedMeasure ℝ H := spectralMeasure A.2

/-- The characteristic function of `μ_ψ` is `⟪ψ, e^{itA} ψ⟫`. -/
theorem charFun_measure (A : UnboundedObservable H) (v : H) {G : UnitaryGroup H}
    (hG : G.generator = A.1) (t : ℝ) :
    charFun ((observableMeasure A).measure v) t = ⟪v, G.U (-t) v⟫_ℂ := by
  rw [unitaryGroup_eq_integral A.2 hG, (observableMeasure A).inner_integral_self
    (isBddMeasurable_phase _), charFun_apply_real]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change Complex.exp (t * x * Complex.I) = phase (-t) x
  rw [phase, neg_mul, neg_neg, Complex.ofReal_mul]

/-- **Existence**: the spectral measure `μ_ψ` satisfies the Born rule. -/
theorem isSpectralBornDistribution_measure (A : UnboundedObservable H)
    (ψ : Foundations.State H) :
    IsSpectralBornDistribution A ψ ((observableMeasure A).measure ψ.vec) :=
  ⟨fun _ hG t => charFun_measure A ψ.vec hG t⟩

/-- **The probabilities add up to one**: this is the Born rule at `t = 0`. -/
theorem IsSpectralBornDistribution.isProbabilityMeasure (h : IsSpectralBornDistribution A ψ P) :
    IsProbabilityMeasure P := by
  obtain ⟨G, hG⟩ := exists_unitaryGroup_generator_eq A.2
  have h0 := h.born G hG 0
  rw [charFun_zero, neg_zero, G.zero_apply, inner_self_eq_norm_sq_to_K, ψ.norm_vec,
    RCLike.ofReal_one, one_pow, Complex.ofReal_eq_one] at h0
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h0⟩

/-- **The Born rule** holds exactly for the spectral measure `μ_ψ(B) = ⟪ψ, E(B) ψ⟫`. -/
theorem isSpectralBornDistribution_iff :
    IsSpectralBornDistribution A ψ P ↔ P = (observableMeasure A).measure ψ.vec := by
  constructor
  · intro h
    obtain ⟨G, hG⟩ := exists_unitaryGroup_generator_eq A.2
    have := h.isProbabilityMeasure
    refine Measure.ext_of_charFun ?_
    funext t
    rw [h.born G hG, charFun_measure A ψ.vec hG]
  · rintro rfl
    exact isSpectralBornDistribution_measure A ψ

/-- **Existence and uniqueness** of the distribution of an observable in a state. -/
theorem existsUnique_isSpectralBornDistribution (A : UnboundedObservable H)
    (ψ : Foundations.State H) : ∃! P : Measure ℝ, IsSpectralBornDistribution A ψ P :=
  ⟨_, isSpectralBornDistribution_measure A ψ, fun _ h => isSpectralBornDistribution_iff.mp h⟩

/-- **The equivalent form of the Born rule**: the probability of a value in `B` is
`⟪ψ, E(B) ψ⟫`. -/
theorem isSpectralBornDistribution_iff_proj :
    IsSpectralBornDistribution A ψ P ↔
      ∀ s, MeasurableSet s → (P.real s : ℂ) = ⟪ψ.vec, (observableMeasure A).proj s ψ.vec⟫_ℂ := by
  rw [isSpectralBornDistribution_iff]
  constructor
  · rintro rfl s hs
    exact ((observableMeasure A).inner_proj_eq_measure ψ.vec hs).symm
  · intro h
    have key : ∀ s, MeasurableSet s → P.real s = ((observableMeasure A).measure ψ.vec).real s := by
      intro s hs
      have := h s hs
      rwa [(observableMeasure A).inner_proj_eq_measure ψ.vec hs, Complex.ofReal_inj] at this
    have := (observableMeasure A).isProbabilityMeasure_measure ψ.norm_vec
    have hP : IsProbabilityMeasure P := ⟨(ENNReal.toReal_eq_one_iff _).mp <| by
      rw [← measureReal_def, key _ MeasurableSet.univ, probReal_univ]⟩
    refine Measure.ext fun s hs => ?_
    rw [← ofReal_measureReal (μ := P), key s hs, ofReal_measureReal]

namespace IsSpectralBornDistribution

/-- The state is in the domain of the observable exactly if the outcomes have a finite second
moment. -/
theorem mem_domain_iff_integrable (h : IsSpectralBornDistribution A ψ P) :
    ψ.vec ∈ A.1.domain ↔ Integrable (fun x => x ^ 2) P := by
  rw [isSpectralBornDistribution_iff.mp h]
  exact mem_domain_iff_integrable_sq A.2 ψ.vec

/-- The outcomes have a finite mean for a state in the domain. -/
theorem integrable_id (h : IsSpectralBornDistribution A ψ P) (hψ : ψ.vec ∈ A.1.domain) :
    Integrable (fun x => x) P := by
  have := h.isProbabilityMeasure
  have h2 := h.mem_domain_iff_integrable.mp hψ
  exact ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr h2).integrable one_le_two

/-- **The mean** of the outcomes is the expectation value `⟪ψ, A ψ⟫`. -/
theorem integral_eq_expectation (h : IsSpectralBornDistribution A ψ P)
    (hψ : ψ.vec ∈ A.1.domain) : ∫ x, x ∂P = expectation A.1 ⟨ψ.vec, hψ⟩ := by
  rw [isSpectralBornDistribution_iff.mp h, expectation,
    inner_apply_eq_integral A.2 ⟨ψ.vec, hψ⟩, Complex.ofReal_re]

/-- **The variance** of the outcomes is `‖(A - ⟨A⟩) ψ‖²`. -/
theorem integral_sq_eq_variance (h : IsSpectralBornDistribution A ψ P)
    (hψ : ψ.vec ∈ A.1.domain) :
    ∫ x, (x - expectation A.1 ⟨ψ.vec, hψ⟩) ^ 2 ∂P = variance A.1 ⟨ψ.vec, hψ⟩ := by
  have := h.isProbabilityMeasure
  have h1 := h.integrable_id hψ
  have h2 := h.mem_domain_iff_integrable.mp hψ
  have hm := h.integral_eq_expectation hψ
  have hsq : ∫ x, x ^ 2 ∂P = ‖A.1 ⟨ψ.vec, hψ⟩‖ ^ 2 := by
    rw [isSpectralBornDistribution_iff.mp h, norm_sq_apply_eq_integral A.2 ⟨ψ.vec, hψ⟩]
  rw [variance_eq A.isSymmetricOp _ ψ.norm_vec]
  set m := expectation A.1 ⟨ψ.vec, hψ⟩ with hmdef
  have e : (fun x : ℝ => (x - m) ^ 2) = fun x => x ^ 2 - 2 * m * x + m ^ 2 := by
    funext x
    ring
  have i1 : Integrable (fun x => 2 * m * x) P := h1.const_mul _
  have i2 : Integrable (fun x => x ^ 2 - 2 * m * x) P := h2.sub i1
  rw [e, integral_add i2 (integrable_const _), integral_sub h2 i1, integral_const_mul, hm, hsq,
    integral_const, probReal_univ, one_smul]
  ring

end IsSpectralBornDistribution

/-! ### Reduction to the Born rules for discrete outcomes -/

/-- `e^{itA} v = e^{itλ} v` for an eigenvector `v`. -/
theorem unitaryGroup_apply_eigenvector (A : UnboundedObservable H) {G : UnitaryGroup H}
    (hG : G.generator = A.1) (v : A.1.domain) {l : ℝ} (hv : A.1 v = (l : ℂ) • (v : H)) (t : ℝ) :
    G.U t v = phase t l • (v : H) := by
  rw [unitaryGroup_eq_integral A.2 hG, integral_eigenvector A.2 v hv (isBddMeasurable_phase t)]

/-- The characteristic function of a distribution on countably many values. -/
theorem charFun_sum_dirac {ι : Type*} (p E : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (t : ℝ) :
    IsProbabilityMeasure (Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac (E i))
      ∧ HasSum (fun i => (p i : ℂ) * phase (-t) (E i))
        (charFun (Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac (E i)) t) := by
  set μ := Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac (E i) with hμ
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp hs.summable, hs.tsum_eq, ENNReal.ofReal_one]
  refine ⟨hprob, ?_⟩
  have hint : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real]
  have h := hasSum_integral_measure (μ := fun i => ENNReal.ofReal (p i) • Measure.dirac (E i))
    hint
  convert! h using 1
  funext i
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp i), Complex.real_smul,
    phase, neg_mul, neg_neg, Complex.ofReal_mul]

/-- **Reduction to the Born rule for a complete system of eigenvectors**: if `A bᵢ = Eᵢ bᵢ` for a
Hilbert basis, the distribution of `A` consists of the values `Eᵢ` with the probabilities of
`Unbounded.IsDiscreteBornDistribution`. -/
theorem IsSpectralBornDistribution.eq_sum_of_discrete {ι : Type*} {b : HilbertBasis ι ℂ H}
    {E : ι → ℝ} (h : IsSpectralBornDistribution (diagonal b E) ψ P) {p : ι → ℝ}
    (hp : IsDiscreteBornDistribution (basisMeasurement b) ψ p) :
    P = Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac (E i) := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => by
    rw [hp.born i]
    exact sq_nonneg _
  have := h.isProbabilityMeasure
  have := (charFun_sum_dirac p E hp0 hp.hasSum_one 0).1
  obtain ⟨G, hG⟩ := exists_unitaryGroup_generator_eq (diagonal b E).2
  refine Measure.ext_of_charFun ?_
  funext t
  have h2 := (charFun_sum_dirac p E hp0 hp.hasSum_one t).2
  have h1 := ((b.hasSum_repr ψ.vec).mapL
    ((G.U (-t)).toContinuousLinearEquiv : H →L[ℂ] H)).mapL (innerSL ℂ ψ.vec)
  have e : ∀ i, innerSL ℂ ψ.vec (((G.U (-t)).toContinuousLinearEquiv : H →L[ℂ] H)
      (b.repr ψ.vec i • b i)) = (p i : ℂ) * phase (-t) (E i) := by
    intro i
    have hb := unitaryGroup_apply_eigenvector (diagonal b E) hG
      ⟨b i, basis_mem_domain b E i⟩ (diagonal_apply_basis b E i) (-t)
    change ⟪ψ.vec, G.U (-t) (b.repr ψ.vec i • b i)⟫_ℂ = _
    rw [map_smul, hb, inner_smul_right, inner_smul_right, born_basis b hp, b.repr_apply_apply,
      Complex.ofReal_pow, ← Complex.conj_mul', inner_conj_symm]
    ring
  simp only [e] at h1
  rw [h.born G hG]
  exact h1.unique h2

/-- An observable with `A bᵢ = Eᵢ bᵢ` for a Hilbert basis is the diagonal observable. -/
theorem eq_diagonal_of_eigenvectors {ι : Type*} (b : HilbertBasis ι ℂ H) (E : ι → ℝ)
    (A : UnboundedObservable H) (hmem : ∀ i, b i ∈ A.1.domain)
    (heig : ∀ i, A.1 ⟨b i, hmem i⟩ = (E i : ℂ) • b i) : A = diagonal b E := by
  have key : ∀ x : A.1.domain, ∃ h : (x : H) ∈ (diagonal b E).1.domain,
      (diagonal b E).1 ⟨x, h⟩ = A.1 x := by
    intro x
    refine mem_domain_diagonal_of_inner b E fun i => ?_
    have h := A.isSymmetricOp ⟨b i, hmem i⟩ x
    rw [heig, inner_smul_left, Complex.conj_ofReal] at h
    exact h.symm
  refine Subtype.ext (eq_of_le_of_isSelfAdjoint A.2 (diagonal b E).2
    ⟨fun x hx => (key ⟨x, hx⟩).1, fun x y hxy => ?_⟩)
  obtain ⟨h, e⟩ := key x
  rw [← e]
  exact congrArg _ (Subtype.ext hxy)

/-- **Reduction to the Born rule for finitely many outcomes**: the distribution of the bounded
observable `∑ aᵢ Pᵢ` consists of the values `aᵢ` with the probabilities of
`Foundations.IsBornDistribution`. -/
theorem IsSpectralBornDistribution.eq_sum_of_finite {ι : Type*} [Fintype ι]
    {M : Foundations.ProjectiveMeasurement H ι} {a : ι → ℝ}
    (h : IsSpectralBornDistribution (ofBounded (M.observable a)) ψ P) {p : ι → ℝ}
    (hp : Foundations.IsBornDistribution M ψ p) :
    P = Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac (a i) := by
  have hp0 := hp.nonneg
  have hs : HasSum p 1 := hp.sum_eq_one ▸ hasSum_fintype p
  have := h.isProbabilityMeasure
  have := (charFun_sum_dirac p a hp0 hs 0).1
  obtain ⟨G, hG⟩ := exists_unitaryGroup_generator_eq (ofBounded (M.observable a)).2
  refine Measure.ext_of_charFun ?_
  funext t
  have h2 := (charFun_sum_dirac p a hp0 hs t).2
  have heig : ∀ i, (ofBounded (M.observable a)).1
      ⟨M.proj i ψ.vec, mem_domain_ofBounded _ _⟩ = (a i : ℂ) • M.proj i ψ.vec := by
    classical
    intro i
    rw [ofBounded_apply, M.observable_apply, Finset.sum_eq_single i]
    · rw [← mul_apply_eq_comp, (M.isStarProjection i).isIdempotentElem.eq]
    · intro j _ hji
      rw [M.proj_apply_proj_of_ne hji, smul_zero]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  have e : ⟪ψ.vec, G.U (-t) ψ.vec⟫_ℂ = ∑ i, (p i : ℂ) * phase (-t) (a i) := by
    rw [show G.U (-t) ψ.vec = ∑ i, G.U (-t) (M.proj i ψ.vec) by
      rw [← map_sum, M.sum_proj_apply], inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [unitaryGroup_apply_eigenvector _ hG ⟨_, mem_domain_ofBounded _ _⟩ (heig i),
      inner_smul_right,
      hp.born, M.norm_sq_proj, mul_comm]
    congr 1
    exact Foundations.inner_apply_eq_expectation
      ⟨M.proj i, (M.isStarProjection i).isSelfAdjoint⟩ ψ.vec
  rw [h.born G hG, e]
  exact (hasSum_fintype _).unique h2

end PhysicsMath.QuantumMechanics.Spectral
