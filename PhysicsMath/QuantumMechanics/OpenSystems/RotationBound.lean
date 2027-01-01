module

public import PhysicsMath.QuantumMechanics.OpenSystems.TwoLevel

/-!
# The bound `T₂ ≤ 2 T₁`

Let an evolution without memory of a two-level system commute with a quarter turn about the axis of
the two levels, `R = |0⟩⟨0| + i |1⟩⟨1|`; in particular with all rotations about this axis. Then the
populations relax at a rate `a + b = 1/T₁`, the coherence decays at a rate `γ = 1/T₂`, and
`γ ≥ (a + b)/2`. Nothing else is assumed about the coupling to the surroundings.

The bound is a consequence of complete positivity. Positivity alone does not give it: there are
evolutions of positive, trace-preserving linear maps without memory that commute with the rotation,
relax the populations and keep the coherence for ever. They satisfy all of the postulate except
that the operations can be applied to a part of a larger system.

## Main results
- `IsMemorylessEvolution.coherence_decay_bound`: **`T₂ ≤ 2 T₁`**
- `exists_positive_evolution`: positivity alone allows `T₂ = ∞`

## References
- V. Gorini, A. Kossakowski, E. C. G. Sudarshan, *Completely positive dynamical semigroups of
  N-level systems*, J. Math. Phys. 17, 821 (1976), for the restrictions that complete positivity
  puts on the relaxation times
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems* (2002), §3.4
-/

@[expose] public section

open NormedSpace Filter Set InnerProductSpace
open scoped Topology NNReal InnerProductSpace ComplexConjugate ComplexOrder

namespace PhysicsMath.QuantumMechanics.OpenSystems

open Foundations MixedStates MixedStates.DensityOperator Channels Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {f : ℝ≥0 → DensityOperator H → DensityOperator H}
variable (b : OrthonormalBasis (Fin 2) ℂ H)

/-- The quarter turn `|0⟩⟨0| + i |1⟩⟨1|`. -/
noncomputable def quarterTurn : Op H :=
  rankOne ℂ (b 0) (b 0) + Complex.I • rankOne ℂ (b 1) (b 1)

/-- The phases of the quarter turn. -/
private def phase : Fin 2 → ℂ := ![1, Complex.I]

omit [FiniteDimensional ℂ H] in
private theorem star_quarterTurn_apply (i : Fin 2) :
    star (quarterTurn b) (b i) = conj (phase i) • b i := by
  rw [quarterTurn, star_add, star_smul,
    (isPositive_rankOne_self _).isSelfAdjoint.star_eq,
    (isPositive_rankOne_self _).isSelfAdjoint.star_eq]
  fin_cases i <;> simp [phase, rankOne_apply, b.inner_eq_ite]

omit [FiniteDimensional ℂ H] in
private theorem inner_conj_quarterTurn (X : Op H) (i j : Fin 2) :
    ⟪b i, (quarterTurn b * X * star (quarterTurn b)) (b j)⟫_ℂ
      = phase i * conj (phase j) * ⟪b i, X (b j)⟫_ℂ := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, star_quarterTurn_apply, map_smul, map_smul,
    inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, star_quarterTurn_apply, inner_smul_left,
    Complex.conj_conj]
  ring

omit [FiniteDimensional ℂ H] in
private theorem conj_quarterTurn_rankOne (i j : Fin 2) :
    quarterTurn b * rankOne ℂ (b i) (b j) * star (quarterTurn b)
      = (phase i * conj (phase j)) • rankOne ℂ (b i) (b j) := by
  refine op_ext_basis b fun k l => ?_
  rw [inner_conj_quarterTurn, _root_.smul_apply, inner_smul_right]
  simp only [rankOne_apply, inner_smul_right, b.inner_eq_ite]
  split_ifs with h1 h2 <;> simp_all

/-- The matrix elements of a channel obey `|Φ(|i⟩⟨j|)_ij|² ≤ Φ(|i⟩⟨i|)_ii Φ(|j⟩⟨j|)_jj`. -/
private theorem sq_norm_apply_le {Φ : SuperOp H H} (hΦ : IsChannel Φ) (i j : Fin 2) :
    ‖⟪b i, Φ (rankOne ℂ (b i) (b j)) (b j)⟫_ℂ‖ ^ 2
      ≤ (⟪b i, Φ (rankOne ℂ (b i) (b i)) (b i)⟫_ℂ).re
        * (⟪b j, Φ (rankOne ℂ (b j) (b j)) (b j)⟫_ℂ).re := by
  obtain ⟨n, V, -, rfl⟩ := (isChannel_iff_kraus Φ).mp hΦ
  have h : ∀ i j : Fin 2, ⟪b i, krausMap V (rankOne ℂ (b i) (b j)) (b j)⟫_ℂ
      = ∑ k, ⟪b i, V k (b i)⟫_ℂ * conj ⟪b j, V k (b j)⟫_ℂ := fun i j => by
    simp only [krausMap_apply, _root_.sum_apply, inner_sum, ContinuousLinearMap.comp_apply,
      rankOne_apply, map_smul, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hd : ∀ i : Fin 2, (⟪b i, krausMap V (rankOne ℂ (b i) (b i)) (b i)⟫_ℂ).re
      = ∑ k, ‖⟪b i, V k (b i)⟫_ℂ‖ ^ 2 := fun i => by
    rw [h, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.mul_conj]
    norm_cast
  rw [h, hd, hd]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
  exact Finset.sum_congr rfl fun k _ => by rw [norm_mul, RCLike.norm_conj]

private theorem isTracePreserving_sandwich_quarterTurn :
    IsPositiveMap (sandwich (quarterTurn b) (quarterTurn b)) ∧
      IsTracePreserving (sandwich (quarterTurn b) (quarterTurn b)) := by
  have e : sandwich (quarterTurn b) (quarterTurn b) = krausMap fun _ : Unit => quarterTurn b :=
    LinearMap.ext fun X => by simp [krausMap_apply_mul]
  refine ⟨e ▸ isPositiveMap_krausMap _, e ▸ (isTracePreserving_krausMap_iff _).mpr ?_⟩
  have hR : star (quarterTurn b) * quarterTurn b = 1 := by
    have hRb : ∀ i : Fin 2, quarterTurn b (b i) = phase i • b i := fun i => by
      fin_cases i <;> simp [quarterTurn, phase, rankOne_apply, b.inner_eq_ite]
    refine op_ext_basis b fun k l => ?_
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self, hRb, hRb, inner_smul_left,
      inner_smul_right, b.inner_eq_ite]
    fin_cases k <;> fin_cases l <;> simp [phase]
  simpa [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def] using hR

/-- The generator commutes with the quarter turn. -/
private theorem generator_comm_quarterTurn {L : SuperOp H H} (hL : IsGenerator f L)
    (hrot : ∀ t (ρ ρ' : DensityOperator H),
      ρ'.op = quarterTurn b * ρ.op * star (quarterTurn b) →
        (f t ρ').op = quarterTurn b * (f t ρ).op * star (quarterTurn b))
    (X : Op H) :
    L (quarterTurn b * X * star (quarterTurn b))
      = quarterTurn b * L X * star (quarterTurn b) := by
  set C : SuperOp H H := sandwich (quarterTurn b) (quarterTurn b) with hC
  have hC' := isTracePreserving_sandwich_quarterTurn b
  have h1 : ∀ t : ℝ, 0 ≤ t → expMap L t ∘ₗ C = C ∘ₗ expMap L t := fun t ht => by
    refine ext_densityOperator fun ρ => ?_
    have h2 := hrot t.toNNReal ρ (applyMap C hC'.1 hC'.2 ρ) rfl
    rw [hL, hL, Real.coe_toNNReal t ht] at h2
    exact h2
  have hd : ∀ Y : Op H, HasDerivWithinAt (fun t => expMap L t Y) (L Y) (Ici 0) 0 := fun Y => by
    have h := (hasDerivAt_expMap L Y 0).hasDerivWithinAt (s := Ici 0)
    rwa [expMap_zero] at h
  have h2 := ((LinearMap.toContinuousLinearMap C).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) (hd X)
  refine (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hd (C X)) (h2.congr (fun t ht => ?_) ?_)
  · exact LinearMap.congr_fun (h1 t ht) X
  · exact LinearMap.congr_fun (h1 0 le_rfl) X

omit [FiniteDimensional ℂ H] in
/-- A map that commutes with the quarter turn keeps the phases, so most of its matrix elements
vanish. -/
private theorem inner_apply_rankOne_eq_zero {L : SuperOp H H}
    (hcov : ∀ X : Op H, L (quarterTurn b * X * star (quarterTurn b))
      = quarterTurn b * L X * star (quarterTurn b))
    {i j k l : Fin 2} (hne : phase i * conj (phase j) ≠ phase k * conj (phase l)) :
    ⟪b k, L (rankOne ℂ (b i) (b j)) (b l)⟫_ℂ = 0 := by
  have h := congrArg (fun T : Op H => ⟪b k, T (b l)⟫_ℂ) (hcov (rankOne ℂ (b i) (b j)))
  simp only [conj_quarterTurn_rankOne, inner_conj_quarterTurn, map_smul, _root_.smul_apply,
    inner_smul_right] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left hne

private theorem hasDerivWithinAt_inner_expMap (L : SuperOp H H) (X : Op H) (k l : Fin 2) :
    HasDerivWithinAt (fun t => ⟪b k, expMap L t X (b l)⟫_ℂ) ⟪b k, L X (b l)⟫_ℂ (Ici 0) 0 := by
  let φ : Op H →L[ℂ] ℂ := (innerSL ℂ (b k)).comp (ContinuousLinearMap.apply ℂ H (b l))
  have h := (φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_expMap L X 0)
  rw [expMap_zero] at h
  exact h.hasDerivWithinAt

/-- The transition rates of a generator of channels are real and nonnegative. -/
private theorem rate_nonneg {L : SuperOp H H} (hchan : ∀ t : ℝ, 0 ≤ t → IsChannel (expMap L t))
    {i k : Fin 2} (hik : i ≠ k) : 0 ≤ ⟪b k, L (rankOne ℂ (b i) (b i)) (b k)⟫_ℂ := by
  set E := rankOne ℂ (b i) (b i) with hE
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ ⟪b k, expMap L t E (b k)⟫_ℂ := fun t ht =>
    ((hchan t ht).completelyPositive.isPositiveMap _
      (isPositive_rankOne_self (b i))).inner_nonneg_right (b k)
  have h0 : ⟪b k, expMap L 0 E (b k)⟫_ℂ = 0 := by
    simp [hE, rankOne_apply, b.inner_eq_ite, hik]
  have hder := hasDerivWithinAt_inner_expMap b L E k k
  have hre : 0 ≤ (⟪b k, L E (b k)⟫_ℂ).re := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hder
    exact le_deriv_of_nonneg_on_Ici h (by simp only [Function.comp_apply, h0, map_zero])
      fun t ht => (Complex.nonneg_iff.mp (hpos t ht)).1
  have him : (⟪b k, L E (b k)⟫_ℂ).im = 0 := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hder
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr
        (fun t ht => (Complex.nonneg_iff.mp (hpos t ht)).2.symm)
        (Complex.nonneg_iff.mp (hpos 0 le_rfl)).2.symm)
  exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-- The bound on the rates from complete positivity. -/
private theorem rate_le_of_isChannel {L : SuperOp H H}
    (hchan : ∀ t : ℝ, 0 ≤ t → IsChannel (expMap L t)) {down up : ℝ} {z : ℂ}
    (h11 : ⟪b 1, L (rankOne ℂ (b 1) (b 1)) (b 1)⟫_ℂ = -down)
    (h00 : ⟪b 0, L (rankOne ℂ (b 0) (b 0)) (b 0)⟫_ℂ = -up)
    (hz : ∀ t : ℝ, expMap L t (rankOne ℂ (b 1) (b 0))
      = Complex.exp (t * z) • rankOne ℂ (b 1) (b 0)) : (down + up) / 2 ≤ -z.re := by
  set P := fun (i : Fin 2) (t : ℝ) => (⟪b i, expMap L t (rankOne ℂ (b i) (b i)) (b i)⟫_ℂ).re
    with hP
  have hPd : ∀ i, HasDerivWithinAt (P i)
      (⟪b i, L (rankOne ℂ (b i) (b i)) (b i)⟫_ℂ).re (Ici 0) 0 := fun i =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
      (hasDerivWithinAt_inner_expMap b L _ i i)
  have hP0 : ∀ i, P i 0 = 1 := fun i => by
    simp [hP, rankOne_apply]
  have he : HasDerivWithinAt (fun t : ℝ => Real.exp (2 * z.re * t)) (2 * z.re) (Ici 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * z.re)).exp.hasDerivWithinAt (s := Ici 0)
    simpa using h
  have h := le_deriv_of_nonneg_on_Ici (((hPd 1).mul (hPd 0)).sub he)
    (by simp [hP0]) fun t ht => by
      have h1 := sq_norm_apply_le b (hchan t ht) 1 0
      have h2 : ‖⟪b 1, expMap L t (rankOne ℂ (b 1) (b 0)) (b 0)⟫_ℂ‖ ^ 2
          = Real.exp (2 * z.re * t) := by
        rw [hz, _root_.smul_apply, inner_smul_right]
        simp only [rankOne_apply, inner_smul_right, b.inner_eq_ite, ite_true, mul_one,
          Complex.norm_exp, Complex.re_ofReal_mul]
        rw [← Real.exp_natCast_mul]
        push_cast
        ring_nf
      rw [h2] at h1
      exact sub_nonneg.mpr h1
  rw [hP0, hP0, h11, h00] at h
  simp only [Complex.neg_re, Complex.ofReal_re] at h
  linarith

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
private theorem inner_apply_eq_sum (L : SuperOp H H) (X : Op H) (k l : Fin 2) :
    ⟪b k, L X (b l)⟫_ℂ
      = ∑ j, ∑ i, ⟪b i, X (b j)⟫_ℂ * ⟪b k, L (rankOne ℂ (b i) (b j)) (b l)⟫_ℂ := by
  conv_lhs => rw [eq_sum_inner_smul_rankOne b X]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, inner_sum,
    inner_smul_right]

/-- The excited population, from the matrix elements of the generator. -/
private theorem population_of_generator {L : SuperOp H H} (hL : IsGenerator f L) {down up : ℝ}
    (h00 : ⟪b 1, L (rankOne ℂ (b 0) (b 0)) (b 1)⟫_ℂ = up)
    (h11 : ⟪b 1, L (rankOne ℂ (b 1) (b 1)) (b 1)⟫_ℂ = -down)
    (h01 : ⟪b 1, L (rankOne ℂ (b 0) (b 1)) (b 1)⟫_ℂ = 0)
    (h10 : ⟪b 1, L (rankOne ℂ (b 1) (b 0)) (b 1)⟫_ℂ = 0) (ρ : DensityOperator H) (t : ℝ≥0)
    (hq : up = (down + up) * (up / (down + up)) := by
      by_cases h : down + up = 0
      · rw [h, zero_mul]
        linarith
      · rw [mul_div_cancel₀ _ h]) :
    population b (f t ρ) 1 = up / (down + up)
      + (population b ρ 1 - up / (down + up)) * Real.exp (-((down + up) * t)) := by
  set p : ℝ → ℝ := fun s => population b (f s.toNNReal ρ) 1 with hp
  have hode : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt p (up - (down + up) * p s) (Ici 0) s := fun s hs => by
    let φ : Op H →L[ℂ] ℂ := (innerSL ℂ (b 1)).comp (ContinuousLinearMap.apply ℂ H (b 1))
    have h := (Complex.reCLM.comp (φ.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
      (hL.hasDerivWithinAt ρ hs)
    refine h.congr_deriv ?_
    set X := (f s.toNNReal ρ).op with hX
    have hre : ∀ i, ⟪b i, X (b i)⟫_ℂ = population b (f s.toNNReal ρ) i := fun i =>
      Complex.eq_re_of_ofReal_le (r := 0) (by
        simpa using (f s.toNNReal ρ).isPositive.inner_nonneg_right (b i))
    change (⟪b 1, L X (b 1)⟫_ℂ).re = _
    rw [inner_apply_eq_sum b]
    simp only [Fin.sum_univ_two, h00, h01, h10, h11, mul_zero, zero_add, add_zero, hre]
    have h0 : population b (f s.toNNReal ρ) 0 = 1 - p s := by
      have := population_zero_add_one b (f s.toNNReal ρ)
      simp only [hp]
      linarith
    rw [h0]
    simp only [hp, mul_neg, Complex.add_re, Complex.neg_re, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  have h0 : p 0 = population b ρ 1 := by
    have : f 0 ρ = ρ := DensityOperator.ext (by rw [hL, NNReal.coe_zero, expMap_zero])
    simp only [hp, Real.toNNReal_zero, this]
  have h1 := eq_of_hasDerivWithinAt_affine hq hode t.coe_nonneg
  rw [h0] at h1
  simpa only [hp, Real.toNNReal_coe] using h1

/-- The coherence, from the matrix elements of the generator. -/
private theorem coherence_of_generator {L : SuperOp H H} (hL : IsGenerator f L) {z : ℂ}
    (h10 : ⟪b 1, L (rankOne ℂ (b 1) (b 0)) (b 0)⟫_ℂ = z)
    (h00 : ⟪b 1, L (rankOne ℂ (b 0) (b 0)) (b 0)⟫_ℂ = 0)
    (h11 : ⟪b 1, L (rankOne ℂ (b 1) (b 1)) (b 0)⟫_ℂ = 0)
    (h01 : ⟪b 1, L (rankOne ℂ (b 0) (b 1)) (b 0)⟫_ℂ = 0) (ρ : DensityOperator H) (t : ℝ≥0) :
    ⟪b 1, (f t ρ).op (b 0)⟫_ℂ = Complex.exp (t * z) * ⟪b 1, ρ.op (b 0)⟫_ℂ := by
  set φ : Op H →L[ℂ] ℂ := (innerSL ℂ (b 1)).comp (ContinuousLinearMap.apply ℂ H (b 0)) with hφ
  set u : ℝ → ℂ := fun s => φ (expMap L s ρ.op) with hu
  have hud : ∀ s, HasDerivAt u (z * u s) s := fun s => by
    have h := (φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_expMap L ρ.op s)
    refine h.congr_deriv ?_
    set X := expMap L s ρ.op with hX
    change ⟪b 1, L X (b 0)⟫_ℂ = z * ⟪b 1, X (b 0)⟫_ℂ
    rw [inner_apply_eq_sum b]
    simp only [Fin.sum_univ_two, h00, h11, h01, h10]
    ring
  have h1 : ⟪b 1, (f t ρ).op (b 0)⟫_ℂ = u t := by
    rw [hL]
    rfl
  have h0 : u 0 = ⟪b 1, ρ.op (b 0)⟫_ℂ := by
    simp only [hu, expMap_zero]
    rfl
  rw [h1, eq_cexp_mul_of_hasDerivAt hud, h0]

/-- **`T₂ ≤ 2 T₁`**: for an evolution without memory of a two-level system that commutes with the
quarter turn, the excited population relaxes to `up/(down + up)` at the rate `down + up`, the
coherence decays at the rate `γ` and rotates with the frequency `ω`, and `γ ≥ (down + up)/2`. -/
theorem IsMemorylessEvolution.coherence_decay_bound (hf : IsMemorylessEvolution f)
    (hrot : ∀ t (ρ ρ' : DensityOperator H),
      ρ'.op = quarterTurn b * ρ.op * star (quarterTurn b) →
        (f t ρ').op = quarterTurn b * (f t ρ).op * star (quarterTurn b)) :
    ∃ down up γ ω : ℝ, 0 ≤ down ∧ 0 ≤ up ∧ (down + up) / 2 ≤ γ ∧
      (∀ ρ t, population b (f t ρ) 1 = up / (down + up)
        + (population b ρ 1 - up / (down + up)) * Real.exp (-((down + up) * t))) ∧
      ∀ ρ (t : ℝ≥0), ⟪b 1, (f t ρ).op (b 0)⟫_ℂ
        = Complex.exp (t * (-γ + Complex.I * ω)) * ⟪b 1, ρ.op (b 0)⟫_ℂ := by
  have : Nontrivial H := ⟨⟨b 0, 0, b.toBasis.ne_zero 0 ∘ by simp⟩⟩
  obtain ⟨L, hL, -⟩ := hf.existsUnique_generator
  have hchan : ∀ t : ℝ, 0 ≤ t → IsChannel (expMap L t) := fun t ht => by
    obtain ⟨Φ, hΦ, hf'⟩ := (isPhysicalOperation_iff _).mp (hf.physical t.toNNReal)
    have e : Φ = expMap L t :=
      ext_densityOperator fun ρ => by rw [← hf', hL, Real.coe_toNNReal t ht]
    exact e ▸ hΦ
  have hcov := generator_comm_quarterTurn b hL hrot
  -- which matrix elements of `L` can differ from `0`
  have hsel : ∀ i j k l : Fin 2, phase i * conj (phase j) ≠ phase k * conj (phase l) →
      ⟪b k, L (rankOne ℂ (b i) (b j)) (b l)⟫_ℂ = 0 := fun _ _ _ _ =>
    inner_apply_rankOne_eq_zero b hcov
  have hI : (1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.im h
  have hI' : (1 : ℂ) ≠ -Complex.I := fun h => by simpa using congrArg Complex.im h
  have hII : Complex.I ≠ -Complex.I := fun h => by
    have := congrArg Complex.im h
    norm_num at this
  set E := fun i j : Fin 2 => rankOne ℂ (b i) (b j) with hE
  have htr : ∀ X : Op H, ⟪b 0, L X (b 0)⟫_ℂ + ⟪b 1, L X (b 1)⟫_ℂ = 0 := fun X => by
    have h1 := (traceCLM.restrictScalars ℝ :
      Op H →L[ℝ] ℂ)
      |>.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_expMap L X 0)
    rw [expMap_zero] at h1
    have h2 : tr (L X) = 0 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1.hasDerivWithinAt
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (tr X)).congr
        (fun t ht => (hchan t ht).tracePreserving X) ((hchan 0 le_rfl).tracePreserving X))
    rwa [tr, LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two] at h2
  have hrate : ∀ i k : Fin 2, i ≠ k → 0 ≤ ⟪b k, L (E i i) (b k)⟫_ℂ := fun _ _ =>
    rate_nonneg b hchan
  set down := (⟪b 0, L (E 1 1) (b 0)⟫_ℂ).re with hdown
  set up := (⟪b 1, L (E 0 0) (b 1)⟫_ℂ).re with hup
  set z := ⟪b 1, L (E 1 0) (b 0)⟫_ℂ with hz
  have hdown' : ⟪b 0, L (E 1 1) (b 0)⟫_ℂ = down :=
    Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hrate 1 0 one_ne_zero)
  have hup' : ⟪b 1, L (E 0 0) (b 1)⟫_ℂ = up :=
    Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hrate 0 1 zero_ne_one)
  have h11 : ⟪b 1, L (E 1 1) (b 1)⟫_ℂ = -down := by
    rw [← hdown']
    exact eq_neg_of_add_eq_zero_right (htr _)
  have h00 : ⟪b 0, L (E 0 0) (b 0)⟫_ℂ = -up := by
    rw [← hup']
    exact eq_neg_of_add_eq_zero_left (htr _)
  have hdn : 0 ≤ down := (Complex.nonneg_iff.mp (hrate 1 0 one_ne_zero)).1
  have hun : 0 ≤ up := (Complex.nonneg_iff.mp (hrate 0 1 zero_ne_one)).1
  -- the coherence
  have hLz : L (E 1 0) = z • E 1 0 := by
    refine op_ext_basis b fun k l => ?_
    by_cases hkl : k = 1 ∧ l = 0
    · obtain ⟨rfl, rfl⟩ := hkl
      have h1 : ⟪b 1, E 1 0 (b 0)⟫_ℂ = 1 := by
        simp only [hE, rankOne_apply, inner_smul_right, b.inner_eq_ite, ite_true, mul_one]
      rw [_root_.smul_apply, inner_smul_right, h1, mul_one]
    have h0 : ⟪b k, E 1 0 (b l)⟫_ℂ = 0 := by
      simp only [hE, rankOne_apply, inner_smul_right, b.inner_eq_ite]
      rcases not_and_or.mp hkl with h | h
      · simp only [ite_eq_right h, mul_zero]
      · simp only [ite_eq_right (Ne.symm h), zero_mul]
    rw [_root_.smul_apply, inner_smul_right, h0, mul_zero]
    refine hsel 1 0 k l ?_
    fin_cases k <;> fin_cases l
    · simpa [phase] using hI.symm
    · simpa [phase] using hII
    · exact absurd ⟨rfl, rfl⟩ hkl
    · simpa [phase] using hI.symm
  have hexpz : ∀ t : ℝ, expMap L t (E 1 0) = Complex.exp (t * z) • E 1 0 := fun t => by
    have h : ((t : ℂ) • toCLM L) (E 1 0) = (t * z) • E 1 0 := by
      rw [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap', hLz, smul_smul]
    rw [expMap_apply, exp_apply_of_apply_eq_smul h]
  have hbound : (down + up) / 2 ≤ -z.re := rate_le_of_isChannel b hchan h11 h00 hexpz
  have hsel' : ∀ i j k l : Fin 2, phase i * conj (phase j) ≠ phase k * conj (phase l) →
      ⟪b k, L (E i j) (b l)⟫_ℂ = 0 := hsel
  refine ⟨down, up, -z.re, z.im, hdn, hun, hbound, fun ρ t => ?_, fun ρ t => ?_⟩
  · exact population_of_generator b hL hup' h11 (hsel' 0 1 1 1 (by simpa [phase] using hI'.symm))
      (hsel' 1 0 1 1 (by simpa [phase] using hI.symm)) ρ t
  · have e : -((-z.re : ℝ) : ℂ) + Complex.I * z.im = z := by
      rw [Complex.ofReal_neg, neg_neg, mul_comm, Complex.re_add_im]
    rw [e]
    exact coherence_of_generator b hL rfl (hsel' 0 0 1 0 (by simpa [phase] using hI))
      (hsel' 1 1 1 0 (by simpa [phase] using hI))
      (hsel' 0 1 1 0 (by simpa [phase] using hII.symm)) ρ t

/-! ### Positivity alone is not enough -/

/-- Transposition in the basis `b` followed by the exchange of the two levels. -/
private noncomputable def flip : SuperOp H H :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    ((innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ H (b j))).toLinearMap.smulRight
      (rankOne ℂ (b j.rev) (b i.rev))

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
private theorem flip_apply (X : Op H) :
    flip b X = ∑ i, ∑ j, ⟪b i, X (b j)⟫_ℂ • rankOne ℂ (b j.rev) (b i.rev) := by
  simp only [flip, LinearMap.sum_apply]
  rfl

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
private theorem inner_flip (X : Op H) (k l : Fin 2) :
    ⟪b k, flip b X (b l)⟫_ℂ = ⟪b l.rev, X (b k.rev)⟫_ℂ := by
  rw [flip_apply]
  fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_two, rankOne_apply, inner_add_right, inner_smul_right, b.inner_eq_ite]

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
private theorem flip_flip (X : Op H) : flip b (flip b X) = X :=
  op_ext_basis b fun k l => by rw [inner_flip, inner_flip, Fin.rev_rev, Fin.rev_rev]

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
private theorem tr_flip (X : Op H) : tr (flip b X) = tr X := by
  simp only [tr, LinearMap.trace_eq_sum_inner _ b, ContinuousLinearMap.coe_coe, inner_flip,
    Fin.sum_univ_two]
  exact add_comm _ _

omit [FiniteDimensional ℂ H] in
private theorem isPositiveMap_flip : IsPositiveMap (flip b) := fun X hX => by
  have hsymm : (flip b X : H →ₗ[ℂ] H).IsSymmetric := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (ContinuousLinearMap.isSelfAdjoint_iff'.mpr (op_ext_basis b fun k l => ?_))
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_flip, inner_flip,
      inner_conj_symm]
    exact hX.isSymmetric _ _
  refine (ContinuousLinearMap.isPositive_def' ..).mpr
    ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsymm, fun v => ?_⟩
  set u : H := ∑ j : Fin 2, ⟪v, b j.rev⟫_ℂ • b j with hu
  have h : ⟪v, flip b X v⟫_ℂ = ⟪u, X u⟫_ℂ := by
    simp only [flip_apply, hu, Fin.sum_univ_two, _root_.add_apply, _root_.smul_apply,
      rankOne_apply, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_conj_symm]
    ring
  have h0 := hX.inner_nonneg_right u
  rw [← h] at h0
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
  exact (Complex.nonneg_iff.mp h0).1

/-- The maps `(1 + e^{-t})/2 · X + (1 - e^{-t})/2 · flip X`. -/
private noncomputable def positiveMap (t : ℝ) : SuperOp H H :=
  (((1 + Real.exp (-t)) / 2 : ℝ) : ℂ) • LinearMap.id
    + (((1 - Real.exp (-t)) / 2 : ℝ) : ℂ) • flip b

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
private theorem positiveMap_apply (t : ℝ) (X : Op H) :
    positiveMap b t X = (((1 + Real.exp (-t)) / 2 : ℝ) : ℂ) • X
      + (((1 - Real.exp (-t)) / 2 : ℝ) : ℂ) • flip b X := rfl

omit [FiniteDimensional ℂ H] in
private theorem isPositiveMap_positiveMap {t : ℝ} (ht : 0 ≤ t) :
    IsPositiveMap (positiveMap b t) := fun X hX => by
  have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h0 := Real.exp_pos (-t)
  rw [positiveMap_apply]
  exact (hX.smul_of_nonneg (Complex.zero_le_real.mpr (by linarith))).add
    ((isPositiveMap_flip b X hX).smul_of_nonneg (Complex.zero_le_real.mpr (by linarith)))

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
private theorem isTracePreserving_positiveMap (t : ℝ) :
    IsTracePreserving (positiveMap b t) := fun X => by
  have h : tr (positiveMap b t X) = (((1 + Real.exp (-t)) / 2 : ℝ) : ℂ) * tr X
      + (((1 - Real.exp (-t)) / 2 : ℝ) : ℂ) * tr X := by
    simp only [positiveMap_apply, tr, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul]
    rw [show LinearMap.trace ℂ H (flip b X) = LinearMap.trace ℂ H X from tr_flip b X]
  rw [h]
  push_cast
  ring

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
private theorem positiveMap_add (s t : ℝ) (X : Op H) :
    positiveMap b (s + t) X = positiveMap b s (positiveMap b t X) := by
  simp only [positiveMap_apply, map_add, map_smul, flip_flip, neg_add, Real.exp_add]
  push_cast
  module

/-- **Positivity alone would allow `T₂ = ∞`**: there is an evolution without memory by positive,
trace-preserving linear maps which commutes with the quarter turn, relaxes the populations at the
rate `1` and keeps the coherence for ever. Its maps are not physical operations. -/
theorem exists_positive_evolution :
    ∃ g : ℝ≥0 → DensityOperator H → DensityOperator H,
      (∀ t, ∃ Φ : SuperOp H H, IsPositiveMap Φ ∧ IsTracePreserving Φ ∧
        ∀ ρ, (g t ρ).op = Φ ρ.op) ∧
      (∀ s t ρ, g (s + t) ρ = g s (g t ρ)) ∧
      (∀ ρ, Tendsto (fun t => (g t ρ).op) (𝓝 0) (𝓝 ρ.op)) ∧
      (∀ t (ρ ρ' : DensityOperator H),
        ρ'.op = quarterTurn b * ρ.op * star (quarterTurn b) →
          (g t ρ').op = quarterTurn b * (g t ρ).op * star (quarterTurn b)) ∧
      (∀ ρ t, population b (g t ρ) 1
        = 1 / 2 + (population b ρ 1 - 1 / 2) * Real.exp (-t)) ∧
      (∀ ρ t, ⟪b 1, (g t ρ).op (b 0)⟫_ℂ = ⟪b 1, ρ.op (b 0)⟫_ℂ) ∧
      ∀ t, 0 < t → ¬IsPhysicalOperation (g t) := by
  set g : ℝ≥0 → DensityOperator H → DensityOperator H := fun t =>
    applyMap (positiveMap b t) (isPositiveMap_positiveMap b t.coe_nonneg)
      (isTracePreserving_positiveMap b t) with hg
  have hop : ∀ t ρ, (g t ρ).op = positiveMap b (t : ℝ) ρ.op := fun _ _ => rfl
  refine ⟨g, fun t => ⟨_, isPositiveMap_positiveMap b t.coe_nonneg,
    isTracePreserving_positiveMap b t, hop t⟩, fun s t ρ => ?_, fun ρ => ?_,
    fun t ρ ρ' h => ?_, fun ρ t => ?_, fun ρ t => ?_, fun t ht hphys => ?_⟩
  · refine DensityOperator.ext ?_
    rw [hop, hop, hop, NNReal.coe_add, positiveMap_add]
  · have hc : Continuous fun t : ℝ≥0 => positiveMap b (t : ℝ) ρ.op := by
      simp only [positiveMap_apply]
      fun_prop
    have h0 : positiveMap b ((0 : ℝ≥0) : ℝ) ρ.op = ρ.op := by
      simp [positiveMap_apply]
    simpa only [hop, h0] using hc.tendsto 0
  · have hflip : ∀ X : Op H, flip b (quarterTurn b * X * star (quarterTurn b))
        = quarterTurn b * flip b X * star (quarterTurn b) := fun X => by
      refine op_ext_basis b fun k l => ?_
      rw [inner_flip, inner_conj_quarterTurn, inner_conj_quarterTurn, inner_flip]
      congr 1
      fin_cases k <;> fin_cases l <;> simp [phase]
    rw [hop, hop, h, positiveMap_apply, positiveMap_apply, hflip]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  · have h1 := population_zero_add_one b ρ
    have h0 : population b ρ 0 = 1 - population b ρ 1 := by linarith
    have h2 : population b (g t ρ) 1 = (1 + Real.exp (-t)) / 2 * population b ρ 1
        + (1 - Real.exp (-t)) / 2 * population b ρ 0 := by
      simp only [population, hop, positiveMap_apply, _root_.add_apply, _root_.smul_apply,
        inner_add_right, inner_smul_right, inner_flip, Complex.add_re, Complex.re_ofReal_mul]
      rfl
    rw [h2, h0]
    ring
  · rw [hop, positiveMap_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      inner_add_right, inner_smul_right, inner_smul_right, inner_flip,
      show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl, ← add_mul]
    push_cast
    ring
  · obtain ⟨Φ, hΦ, hg'⟩ := (isPhysicalOperation_iff _).mp hphys
    have : Nontrivial H := ⟨⟨b 0, 0, b.toBasis.ne_zero 0 ∘ by simp⟩⟩
    have e : positiveMap b t = Φ := ext_densityOperator fun ρ => by rw [← hg', hop]
    have h := sq_norm_apply_le b (e ▸ hΦ) 1 0
    have hE : ∀ i j k l : Fin 2, ⟪b k, rankOne ℂ (b i) (b j) (b l)⟫_ℂ
        = (if j = l then 1 else 0) * (if k = i then 1 else 0) := fun i j k l => by
      rw [rankOne_apply, inner_smul_right, b.inner_eq_ite, b.inner_eq_ite]
    have hc : ⟪b 1, positiveMap b t (rankOne ℂ (b 1) (b 0)) (b 0)⟫_ℂ = 1 := by
      simp only [positiveMap_apply, _root_.add_apply, _root_.smul_apply, inner_add_right,
        inner_smul_right, inner_flip, show (0 : Fin 2).rev = 1 from rfl,
        show (1 : Fin 2).rev = 0 from rfl, hE, ite_true, mul_one]
      push_cast
      ring
    have hd : ∀ i : Fin 2, ⟪b i, positiveMap b t (rankOne ℂ (b i) (b i)) (b i)⟫_ℂ
        = (((1 + Real.exp (-t)) / 2 : ℝ) : ℂ) := fun i => by
      have hi : i.rev ≠ i := by fin_cases i <;> decide
      simp only [positiveMap_apply, _root_.add_apply, _root_.smul_apply, inner_add_right,
        inner_smul_right, inner_flip, hE, ite_true, ite_eq_right hi,
        ite_eq_right hi.symm, mul_one, mul_zero, add_zero]
    rw [hc, hd, hd, norm_one, one_pow, Complex.ofReal_re] at h
    have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (NNReal.coe_pos.mpr ht))
    have h0 := Real.exp_pos (-t)
    nlinarith

end PhysicsMath.QuantumMechanics.OpenSystems
